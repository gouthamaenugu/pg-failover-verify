/-
  Main.lean (`pg_failover_verify_lean`)
  CLI entry point supporting:
  1. Bundle directory mode (S1-CLI byte-for-byte parity): `<bundle_dir>` containing
     `source.jsonl`, `sink_commits.jsonl`, `kafka_offsets.json`, `boundaries.json`.
  2. Single JSON file or `-` / stdin fallback mode for `EvidenceBundle` using `PgFailoverVerify.reconcile`.
-/
import PgFailoverVerify.Spec
import PgFailoverVerify.Protocol

namespace Cli

open PgFailoverVerify

/-! ## Generic Helpers -/

private partial def msort {α : Type} (lt : α → α → Bool) : List α → List α
  | [] => []
  | [x] => [x]
  | xs =>
    let rec split (a b : List α) : List α → List α × List α
      | [] => (a, b)
      | [x] => (x :: a, b)
      | x :: y :: rest => split (x :: a) (y :: b) rest
    let rec merge (acc : List α) : List α → List α → List α
      | [], ys => acc.reverse ++ ys
      | xs, [] => acc.reverse ++ xs
      | x :: xs', y :: ys' =>
        if lt y x then merge (y :: acc) (x :: xs') ys'
        else merge (x :: acc) xs' (y :: ys')
    let (l, r) := split [] [] xs
    merge [] (msort lt l) (msort lt r)

private def hexDigitLower (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def hex4Escape (n : Nat) : String :=
  "\\u" ++ String.ofList [
    hexDigitLower ((n >>> 12) &&& 0xF),
    hexDigitLower ((n >>> 8) &&& 0xF),
    hexDigitLower ((n >>> 4) &&& 0xF),
    hexDigitLower (n &&& 0xF)
  ]

private def u32ToHex (x : UInt32) : String :=
  let rec go (i : Nat) (acc : List Char) : List Char :=
    if i < 8 then
      let nib := ((x >>> UInt32.ofNat ((7 - i) * 4)) &&& 0xF).toNat
      go (i + 1) (hexDigitLower nib :: acc)
    else acc.reverse
  String.ofList (go 0 [])

/-! ## Pure Lean 4 SHA-256 (FIPS 180-4) -/

private def shaK : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def rotr (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def padPushZeros : Nat → ByteArray → ByteArray
  | 0, ba => ba
  | n + 1, ba => padPushZeros n (ba.push 0x00)

private def padPushLen (i : Nat) (bits : UInt64) (ba : ByteArray) : ByteArray :=
  if i < 8 then
    padPushLen (i + 1) bits (ba.push ((bits >>> UInt64.ofNat ((7 - i) * 8)).toUInt8))
  else ba

private def shaLoadW (base i : Nat) (padded : ByteArray) (w : Array UInt32) : Array UInt32 :=
  if i < 16 then
    let off := base + i * 4
    let word :=
      (padded[off]!.toUInt32 <<< 24) |||
      (padded[off + 1]!.toUInt32 <<< 16) |||
      (padded[off + 2]!.toUInt32 <<< 8) |||
      padded[off + 3]!.toUInt32
    shaLoadW base (i + 1) padded (w.push word)
  else w

private def shaExpandW (i : Nat) (w : Array UInt32) : Array UInt32 :=
  if i < 64 then
    let w15 := w[i - 15]!
    let w2 := w[i - 2]!
    let s0 := rotr w15 7 ^^^ rotr w15 18 ^^^ (w15 >>> 3)
    let s1 := rotr w2 17 ^^^ rotr w2 19 ^^^ (w2 >>> 10)
    shaExpandW (i + 1) (w.push (w[i - 16]! + s0 + w[i - 7]! + s1))
  else w

private def shaRound (i : Nat) (w : Array UInt32)
    (a b c d e f g hh h0 h1 h2 h3 h4 h5 h6 h7 : UInt32) :
    UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 :=
  if i < 64 then
    let s1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let temp1 := hh + s1 + ch + shaK[i]! + w[i]!
    let s0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let temp2 := s0 + maj
    shaRound (i + 1) w (temp1 + temp2) a b c (d + temp1) e f g h0 h1 h2 h3 h4 h5 h6 h7
  else (h0 + a, h1 + b, h2 + c, h3 + d, h4 + e, h5 + f, h6 + g, h7 + hh)

private def shaBlocks (bi blocks : Nat) (padded : ByteArray)
    (h0 h1 h2 h3 h4 h5 h6 h7 : UInt32) : String :=
  if bi < blocks then
    let w := shaExpandW 16 (shaLoadW (bi * 64) 0 padded (Array.mkEmpty 64))
    let (n0, n1, n2, n3, n4, n5, n6, n7) :=
      shaRound 0 w h0 h1 h2 h3 h4 h5 h6 h7 h0 h1 h2 h3 h4 h5 h6 h7
    shaBlocks (bi + 1) blocks padded n0 n1 n2 n3 n4 n5 n6 n7
  else
    u32ToHex h0 ++ u32ToHex h1 ++ u32ToHex h2 ++ u32ToHex h3 ++
    u32ToHex h4 ++ u32ToHex h5 ++ u32ToHex h6 ++ u32ToHex h7

private def sha256 (data : ByteArray) : String :=
  let origBits : UInt64 := data.size.toUInt64 * 8
  let rem := (data.size + 1) % 64
  let zeros := if rem <= 56 then 56 - rem else 120 - rem
  let padded := padPushLen 0 origBits (padPushZeros zeros (data.push 0x80))
  shaBlocks 0 (padded.size / 64) padded
    0x6a09e667 0xbb67ae85 0x3c6ef372 0xa54ff53a
    0x510e527f 0x9b05688c 0x1f83d9ab 0x5be0cd19

/-! ## Strict UTF-8 Decoder & Canonical JSON -/

inductive JVal where
  | null
  | bool (v : Bool)
  | int (v : Int)
  | floatNum
  | str (v : String)
  | arr (v : List JVal)
  | obj (v : List (String × JVal))

private def isCont (b : UInt8) : Bool := (b &&& 0xC0) == 0x80

private partial def decodeUtf8Loop (raw : ByteArray) (i : Nat) (acc : List Char) :
    Except String String :=
  if i >= raw.size then .ok (String.ofList acc.reverse)
  else
    let b0 := raw[i]!
    if b0 < 0x80 then
      decodeUtf8Loop raw (i + 1) (Char.ofNat b0.toNat :: acc)
    else if (b0 &&& 0xE0) == 0xC0 then
      if i + 1 >= raw.size then .error "invalid UTF-8"
      else
        let b1 := raw[i + 1]!
        if b0 < 0xC2 || !isCont b1 then .error "invalid UTF-8"
        else
          let cp := ((b0 &&& 0x1F).toNat <<< 6) ||| (b1 &&& 0x3F).toNat
          decodeUtf8Loop raw (i + 2) (Char.ofNat cp :: acc)
    else if (b0 &&& 0xF0) == 0xE0 then
      if i + 2 >= raw.size then .error "invalid UTF-8"
      else
        let b1 := raw[i + 1]!; let b2 := raw[i + 2]!
        if !isCont b1 || !isCont b2 || (b0 == 0xE0 && b1 < 0xA0) || (b0 == 0xED && b1 >= 0xA0) then
          .error "invalid UTF-8"
        else
          let cp := ((b0 &&& 0x0F).toNat <<< 12) ||| ((b1 &&& 0x3F).toNat <<< 6) ||| (b2 &&& 0x3F).toNat
          decodeUtf8Loop raw (i + 3) (Char.ofNat cp :: acc)
    else if (b0 &&& 0xF8) == 0xF0 then
      if i + 3 >= raw.size then .error "invalid UTF-8"
      else
        let b1 := raw[i + 1]!; let b2 := raw[i + 2]!; let b3 := raw[i + 3]!
        if !isCont b1 || !isCont b2 || !isCont b3 ||
           (b0 == 0xF0 && b1 < 0x90) || b0 > 0xF4 || (b0 == 0xF4 && b1 >= 0x90) then
          .error "invalid UTF-8"
        else
          let cp := ((b0 &&& 0x07).toNat <<< 18) ||| ((b1 &&& 0x3F).toNat <<< 12) |||
                    ((b2 &&& 0x3F).toNat <<< 6) ||| (b3 &&& 0x3F).toNat
          decodeUtf8Loop raw (i + 4) (Char.ofNat cp :: acc)
    else .error "invalid UTF-8"

private def decodeUtf8Strict (raw : ByteArray) : Except String String :=
  decodeUtf8Loop raw 0 []

private def escapeChars (acc : String) : List Char → String
  | [] => acc ++ "\""
  | c :: rest =>
    let cp := c.toNat
    let piece :=
      if c == '"' then "\\\""
      else if c == '\\' then "\\\\"
      else if cp == 0x08 then "\\b"
      else if cp == 0x0C then "\\f"
      else if cp == 0x0A then "\\n"
      else if cp == 0x0D then "\\r"
      else if cp == 0x09 then "\\t"
      else if cp < 0x20 then hex4Escape cp
      else if cp < 0x80 then String.singleton c
      else if cp <= 0xFFFF then hex4Escape cp
      else
        let v := cp - 0x10000
        hex4Escape (0xD800 + (v >>> 10)) ++ hex4Escape (0xDC00 + (v &&& 0x3FF))
    escapeChars (acc ++ piece) rest

private def escapeJsonString (s : String) : String :=
  escapeChars "\"" s.toList

private partial def canonicalJsonStr : JVal → String
  | .null => "null"
  | .bool true => "true"
  | .bool false => "false"
  | .int v => toString v
  | .floatNum => "0.0"
  | .str s => escapeJsonString s
  | .arr xs => "[" ++ String.intercalate "," (xs.map canonicalJsonStr) ++ "]"
  | .obj kvs =>
    let sorted := msort (fun a b => a.1 < b.1) kvs
    let parts := sorted.map (fun (k, v) => escapeJsonString k ++ ":" ++ canonicalJsonStr v)
    "{" ++ String.intercalate "," parts ++ "}"

private def sha256Json (v : JVal) : String :=
  sha256 (canonicalJsonStr v).toUTF8

/-! ## Strict JSON Parser over Validated UTF-8 `ByteArray` -/

private def parseHexDigit (b : UInt8) : Option Nat :=
  if 48 <= b && b <= 57 then some (b.toNat - 48)
  else if 65 <= b && b <= 70 then some (b.toNat - 55)
  else if 97 <= b && b <= 102 then some (b.toNat - 87)
  else none

private def parseHex4 (bs : ByteArray) (p : Nat) : Except String (Nat × Nat) :=
  if p + 4 > bs.size then .error "unterminated unicode escape"
  else match parseHexDigit bs[p]!, parseHexDigit bs[p + 1]!, parseHexDigit bs[p + 2]!, parseHexDigit bs[p + 3]! with
    | some d0, some d1, some d2, some d3 =>
      .ok (((d0 * 16 + d1) * 16 + d2) * 16 + d3, p + 4)
    | _, _, _, _ => .error "invalid unicode escape"

private partial def skipWs (bs : ByteArray) (i : Nat) : Nat :=
  if i < bs.size then
    let b := bs[i]!
    if b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D then skipWs bs (i + 1) else i
  else i

private partial def parseJsonStrLoop (bs : ByteArray) (i : Nat) (raw : ByteArray) (acc : String) :
    Except String (String × Nat) :=
  if i >= bs.size then .error "unterminated JSON string"
  else
    let b := bs[i]!
    if b == 0x22 then
      if raw.isEmpty then .ok (acc, i + 1)
      else match decodeUtf8Strict raw with
        | .ok s => .ok (acc ++ s, i + 1)
        | .error e => .error e
    else if b < 0x20 then .error "control character in JSON string"
    else if b == 0x5C then do
      let acc' ← if raw.isEmpty then .ok acc else do pure (acc ++ (← decodeUtf8Strict raw))
      let i1 := i + 1
      if i1 >= bs.size then throw "unterminated escape"
      let esc := bs[i1]!
      let i2 := i1 + 1
      if esc == 0x22 then parseJsonStrLoop bs i2 ByteArray.empty (acc'.push '"')
      else if esc == 0x5C then parseJsonStrLoop bs i2 ByteArray.empty (acc'.push '\\')
      else if esc == 0x2F then parseJsonStrLoop bs i2 ByteArray.empty (acc'.push '/')
      else if esc == 0x62 then parseJsonStrLoop bs i2 ByteArray.empty (acc'.push (Char.ofNat 0x08))
      else if esc == 0x66 then parseJsonStrLoop bs i2 ByteArray.empty (acc'.push (Char.ofNat 0x0C))
      else if esc == 0x6E then parseJsonStrLoop bs i2 ByteArray.empty (acc'.push '\n')
      else if esc == 0x72 then parseJsonStrLoop bs i2 ByteArray.empty (acc'.push '\r')
      else if esc == 0x74 then parseJsonStrLoop bs i2 ByteArray.empty (acc'.push '\t')
      else if esc == 0x75 then
        let (u1, p1) ← parseHex4 bs i2
        if 0xD800 <= u1 && u1 <= 0xDBFF then
          if p1 + 2 > bs.size || bs[p1]! != 0x5C || bs[p1 + 1]! != 0x75 then
            throw "unpaired surrogate"
          let (u2, p2) ← parseHex4 bs (p1 + 2)
          if !(0xDC00 <= u2 && u2 <= 0xDFFF) then throw "unpaired surrogate"
          let cp := 0x10000 + ((u1 - 0xD800) <<< 10) + (u2 - 0xDC00)
          parseJsonStrLoop bs p2 ByteArray.empty (acc'.push (Char.ofNat cp))
        else if 0xDC00 <= u1 && u1 <= 0xDFFF then
          throw "unpaired surrogate"
        else
          parseJsonStrLoop bs p1 ByteArray.empty (acc'.push (Char.ofNat u1))
      else throw "invalid JSON escape"
    else
      parseJsonStrLoop bs (i + 1) (raw.push b) acc

private def parseJsonStr (bs : ByteArray) (p0 : Nat) : Except String (String × Nat) :=
  if p0 >= bs.size || bs[p0]! != 0x22 then .error "expected string"
  else parseJsonStrLoop bs (p0 + 1) ByteArray.empty ""

private def isDigitByte (b : UInt8) : Bool := 48 <= b && b <= 57

private partial def scanDigits (bs : ByteArray) (i acc : Nat) : Nat × Nat :=
  if i < bs.size && isDigitByte bs[i]! then
    scanDigits bs (i + 1) (acc * 10 + (bs[i]!.toNat - 48))
  else (i, acc)

private def matchBytesAt (bs : ByteArray) (p : Nat) (lit : ByteArray) : Bool :=
  let rec go (i : Nat) : Bool :=
    if i < lit.size then if bs[p + i]! == lit[i]! then go (i + 1) else false
    else true
  p + lit.size <= bs.size && go 0

private def parseJsonNum (bs : ByteArray) (p0 : Nat) : Except String (JVal × Nat) := do
  let neg := p0 < bs.size && bs[p0]! == 0x2D
  let i0 := if neg then p0 + 1 else p0
  if i0 >= bs.size then throw "invalid JSON number"
  let b0 := bs[i0]!
  if b0 == 0x4E || b0 == 0x49 then throw "non-finite JSON number"
  let (i1, acc) ←
    if b0 == 0x30 then
      if i0 + 1 < bs.size && isDigitByte bs[i0 + 1]! then throw "leading zero in JSON number"
      else .ok (i0 + 1, 0)
    else if 49 <= b0 && b0 <= 57 then
      .ok (scanDigits bs i0 0)
    else
      throw "invalid JSON number"
  let (i2, isFloat1) ←
    if i1 < bs.size && bs[i1]! == 0x2E then
      if i1 + 1 >= bs.size || !isDigitByte bs[i1 + 1]! then throw "invalid JSON fraction"
      else .ok ((scanDigits bs (i1 + 1) 0).1, true)
    else .ok (i1, false)
  let (i3, isFloat2) ←
    if i2 < bs.size && (bs[i2]! == 0x65 || bs[i2]! == 0x45) then
      let ie := if i2 + 1 < bs.size && (bs[i2 + 1]! == 0x2B || bs[i2 + 1]! == 0x2D) then i2 + 2 else i2 + 1
      if ie >= bs.size || !isDigitByte bs[ie]! then throw "invalid JSON exponent"
      else .ok ((scanDigits bs ie 0).1, true)
    else .ok (i2, false)
  if isFloat1 || isFloat2 then return (.floatNum, i3)
  return (.int (if neg then -(Int.ofNat acc) else Int.ofNat acc), i3)

private partial def parseJsonVal (bs : ByteArray) (p0 : Nat) : Except String (JVal × Nat) := do
  let p := skipWs bs p0
  if p >= bs.size then throw "unexpected end of JSON"
  let b := bs[p]!
  if b == 0x7B then
    let p1 := skipWs bs (p + 1)
    if p1 < bs.size && bs[p1]! == 0x7D then return (.obj [], p1 + 1)
    parseObj bs p1 []
  else if b == 0x5B then
    let p1 := skipWs bs (p + 1)
    if p1 < bs.size && bs[p1]! == 0x5D then return (.arr [], p1 + 1)
    parseArr bs p1 []
  else if b == 0x22 then
    let (s, p1) ← parseJsonStr bs p
    return (.str s, p1)
  else if b == 0x74 && matchBytesAt bs p "true".toUTF8 then return (.bool true, p + 4)
  else if b == 0x66 && matchBytesAt bs p "false".toUTF8 then return (.bool false, p + 5)
  else if b == 0x6E && matchBytesAt bs p "null".toUTF8 then return (.null, p + 4)
  else if matchBytesAt bs p "NaN".toUTF8 || matchBytesAt bs p "Infinity".toUTF8 then
    throw "non-finite JSON number"
  else
    parseJsonNum bs p
where
  parseObj (bs : ByteArray) (i : Nat) (acc : List (String × JVal)) : Except String (JVal × Nat) := do
    let (k, p1) ← parseJsonStr bs (skipWs bs i)
    if acc.any (fun (ek, _) => ek == k) then throw "duplicate JSON object member"
    let p2 := skipWs bs p1
    if p2 >= bs.size || bs[p2]! != 0x3A then throw "expected ':'"
    let (v, p3) ← parseJsonVal bs (p2 + 1)
    let acc' := (k, v) :: acc
    let p4 := skipWs bs p3
    if p4 >= bs.size then throw "unterminated object"
    if bs[p4]! == 0x7D then return (.obj acc'.reverse, p4 + 1)
    if bs[p4]! != 0x2C then throw "expected ',' or '}'"
    parseObj bs (skipWs bs (p4 + 1)) acc'
  parseArr (bs : ByteArray) (i : Nat) (acc : List JVal) : Except String (JVal × Nat) := do
    let (v, p1) ← parseJsonVal bs i
    let acc' := v :: acc
    let p2 := skipWs bs p1
    if p2 >= bs.size then throw "unterminated array"
    if bs[p2]! == 0x5D then return (.arr acc'.reverse, p2 + 1)
    if bs[p2]! != 0x2C then throw "expected ',' or ']'"
    parseArr bs (skipWs bs (p2 + 1)) acc'

private def readJson (raw : ByteArray) : Except String JVal := do
  let _ ← decodeUtf8Strict raw
  let (v, p) ← parseJsonVal raw 0
  if skipWs raw p != raw.size then throw "trailing data in JSON"
  return v

/-! ## Directory Bundle Parity Verifier (`S1-CLI`) -/

private def objGet? (pairs : List (String × JVal)) (k : String) : Option JVal :=
  (pairs.find? (fun (ek, _) => ek == k)).map (·.2)

private def objGetReq (pairs : List (String × JVal)) (k : String) : Except String JVal :=
  match objGet? pairs k with | some v => .ok v | none => .error s!"missing field: {k}"

private def asMapping : JVal → Except String (List (String × JVal))
  | .obj pairs => .ok pairs
  | _ => .error "expected object"

private def asArray : JVal → Except String (List JVal)
  | .arr xs => .ok xs
  | _ => .error "expected array"

private def asNonemptyStr : JVal → Except String String
  | .str s =>
    if s == "" then .error "expected nonempty string"
    else if s.toList.any (· == '\x00') then .error "NUL in string"
    else .ok s
  | _ => .error "expected nonempty string"

private def asIntRange (v : JVal) (minV : Int := 0) (maxV : Int := 9223372036854775807) :
    Except String Int :=
  match v with
  | .int n => if minV <= n && n <= maxV then .ok n else .error "invalid integer"
  | _ => .error "invalid integer"

private def asNatRange (v : JVal) (minN : Nat := 0) (maxN : Nat := 9223372036854775807) :
    Except String Nat := do
  let n ← asIntRange v (Int.ofNat minN) (Int.ofNat maxN)
  return n.toNat

private def asTimeline (v : JVal) : Except String Nat := asNatRange v 1 4294967295

private def asBool : JVal → Except String Bool
  | .bool b => .ok b
  | _ => .error "expected boolean"

private def objGetStr (pairs : List (String × JVal)) (k : String) : Except String String := do
  match ← objGetReq pairs k with | .str s => .ok s | _ => .error s!"invalid {k}"

private def parseHexNat (s : String) : Option Nat :=
  let rec go (acc : Nat) : List Char → Option Nat
    | [] => some acc
    | c :: cs =>
      let d? :=
        if '0' <= c && c <= '9' then some (c.toNat - 48)
        else if 'a' <= c && c <= 'f' then some (c.toNat - 87)
        else if 'A' <= c && c <= 'F' then some (c.toNat - 55)
        else none
      match d? with | some d => go (acc * 16 + d) cs | none => none
  if s.isEmpty then none else go 0 s.toList

private def parseDecPos (s : String) (maxLen : Nat) : Option Nat :=
  let rec go (acc : Nat) : List Char → Option Nat
    | [] => some acc
    | c :: cs =>
      if '0' <= c && c <= '9' then go (acc * 10 + (c.toNat - 48)) cs else none
  match s.toList with
  | [] => none
  | c :: cs =>
    if cs.length + 1 > maxLen || c < '1' || c > '9' then none
    else go (c.toNat - 48) cs

private def parseLsnPos (v : JVal) : Except String Nat := do
  let pos ← match v with
    | .int n =>
      if 0 <= n && n < (18446744073709551616 : Int) then .ok n.toNat else .error "invalid LSN"
    | .str s =>
      match s.splitOn "/" with
      | [hiS, loS] =>
        if hiS.length < 1 || hiS.length > 8 || loS.length < 1 || loS.length > 8 then .error "invalid LSN"
        else match parseHexNat hiS, parseHexNat loS with
          | some hi, some lo => .ok ((hi <<< 32) ||| lo)
          | _, _ => .error "invalid LSN"
      | _ => .error "invalid LSN"
    | _ => .error "invalid LSN"
  if pos == 0 then .error "zero commit or drain LSN" else .ok pos

private def asDigest (v : JVal) : Except String String := do
  let s ← asNonemptyStr v
  let ok := s.length == 64 && s.toList.all (fun c => ('0' <= c && c <= '9') || ('a' <= c && c <= 'f'))
  if !ok then .error "invalid SHA-256" else .ok s

private structure CliReceipt where
  sysid : String
  originTli : Nat
  commitLsn : Nat
  ordinal : Nat
  deriving BEq, Inhabited

private def cliReceiptLt (a b : CliReceipt) : Bool :=
  if a.sysid != b.sysid then a.sysid < b.sysid
  else if a.originTli != b.originTli then a.originTli < b.originTli
  else if a.commitLsn != b.commitLsn then a.commitLsn < b.commitLsn
  else a.ordinal < b.ordinal

private def cliReceiptJson (r : CliReceipt) : JVal :=
  .arr [.str r.sysid, .int (Int.ofNat r.originTli), .int (Int.ofNat r.commitLsn), .int (Int.ofNat r.ordinal)]

private structure CliTopology where
  sysid : String
  active : Nat
  forkEntries : List ForkEntry
  forkMap : ForkMap

private def parseTopology (pairs : List (String × JVal)) : Except String CliTopology := do
  let sysid ← asNonemptyStr (← objGetReq pairs "sysid")
  match parseDecPos sysid 20 with
  | some n => if n >= 18446744073709551616 then throw "invalid system ID"
  | none => throw "invalid system ID"
  let active ← asTimeline (← objGetReq pairs "active_tli")
  let forksPairs ← asMapping (← objGetReq pairs "forks")
  let entries ← forksPairs.mapM fun (childTxt, edgeVal) => do
    let some child := parseDecPos childTxt 10 | throw "invalid timeline history key"
    if child < 1 || child > 4294967295 then throw "invalid integer"
    let edge ← asMapping edgeVal
    let parent ← asTimeline (← objGetReq edge "parent_tli")
    let forkAt ← parseLsnPos (← objGetReq edge "fork_lsn")
    pure ({ timeline := child, parentTimeline := parent, forkLsn := forkAt } : ForkEntry)
  if active != 1 && !(entries.any (·.timeline == active)) then
    throw "missing active timeline history"
  let _ ← entries.mapM fun e => do
    if !(e.parentTimeline < e.timeline && (e.parentTimeline == 1 || entries.any (·.timeline == e.parentTimeline))) then
      throw "broken timeline history"
    match entries.find? (·.timeline == e.parentTimeline) with
    | some pe => if pe.forkLsn > e.forkLsn then throw "regressing fork LSN"
    | none => pure ()
  return { sysid, active, forkEntries := entries, forkMap := forkMapOfList entries }

private def topoReceiptWithObs (topo : CliTopology) (v : JVal) : Except String (Nat × CliReceipt) := do
  let row ← asMapping v
  let observed ← asTimeline (← objGetReq row "conn_tli")
  if observed != 1 && !(topo.forkEntries.any (·.timeline == observed)) then
    throw "missing observed timeline history"
  let commit ← parseLsnPos (← objGetReq row "commit_lsn")
  let ord ← asNatRange (← objGetReq row "ordinal")
  return (observed, { sysid := topo.sysid, originTli := originTimeline topo.forkMap observed commit, commitLsn := commit, ordinal := ord })

private def topoSurvives (topo : CliTopology) (r : CliReceipt) : Bool :=
  r.originTli == originTimeline topo.forkMap topo.active r.commitLsn

private structure CliEffect where
  obsTli : Nat
  receipt : CliReceipt
  key : Option String
  payloadSha256 : String
  deriving BEq, Inhabited

private def parseEffects (rows : List JVal) (topo : CliTopology) (member : String) :
    Except String (List CliEffect) :=
  let rec go (acc : List CliEffect) : List JVal → Except String (List CliEffect)
    | [] => .ok acc.reverse
    | rowVal :: rest => do
      let (obsTli, receipt) ← topoReceiptWithObs topo rowVal
      let row ← asMapping rowVal
      let key ← match ← objGetReq row "correlation_key" with
        | .null => pure none
        | v => pure (some (← asNonemptyStr v))
      let sha ← asDigest (← objGetReq row "payload_sha256")
      let eff : CliEffect := { obsTli, receipt, key, payloadSha256 := sha }
      match acc.find? (·.receipt == receipt) with
      | some prev =>
        if prev.key != eff.key || prev.payloadSha256 != eff.payloadSha256 then
          throw s!"conflicting canonical WAL receipt in {member}"
        else
          go acc rest
      | none => go (eff :: acc) rest
  go [] rows

private def splitJsonl (raw : ByteArray) : Except String (List JVal) :=
  let isWs (b : UInt8) : Bool := b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D || b == 0x0B || b == 0x0C
  let rec hasNonWs (bs : ByteArray) (j : Nat) : Bool :=
    if j < bs.size then if !isWs bs[j]! then true else hasNonWs bs (j + 1) else false
  let rec go (i start : Nat) (acc : List JVal) : Except String (List JVal) := do
    if i >= raw.size then
      if start < raw.size then
        let line := raw.extract start raw.size
        if hasNonWs line 0 then return ((← readJson line) :: acc).reverse else return acc.reverse
      else return acc.reverse
    else if raw[i]! == 0x0A then
      let line := raw.extract start i
      if hasNonWs line 0 then go (i + 1) (i + 1) ((← readJson line) :: acc)
      else go (i + 1) (i + 1) acc
    else go (i + 1) start acc
  go 0 0 []

private def runLink? (boundary : List (String × JVal)) (field : String) (runId : String) :
    Except String (Option (List (String × JVal))) := do
  match objGet? boundary field with
  | none | some .null => return none
  | some v =>
    let link ← asMapping v
    if (← asNonemptyStr (← objGetReq link "run_id")) == runId then return some link else return none

private def verdictStr (code : Nat) : String :=
  if code == 0 then "AGREE" else if code == 1 then "VIOLATION"
  else if code == 2 then "UNKNOWN" else "INVALID_INPUT"

private def sortByCanonicalJson (xs : List JVal) : List JVal :=
  (msort (fun a b => a.1 < b.1) (xs.map (fun x => (canonicalJsonStr x, x)))).map (·.2)

private def sortDedupStrings (xs : List String) : List String :=
  let rec dedup (prev? : Option String) (acc : List String) : List String → List String
    | [] => acc.reverse
    | x :: rest =>
      if prev? == some x then dedup prev? acc rest else dedup (some x) (x :: acc) rest
  dedup none [] (msort (fun a b => a < b) xs)

private def buildReport (inputsSha? runId? : Option String) (code : Nat)
    (violations : List JVal) (reasons : List String) (sealed : Bool)
    (divergence : List JVal) (rowCounts? : Option JVal)
    (multiset : List JVal) (errors : List String) : JVal :=
  let sortedViols := sortByCanonicalJson violations
  let orphans := sortedViols.filter (fun v =>
    match v with
    | .obj kvs => match objGet? kvs "kind" with | some (.str "orphanSinkEffect") => true | _ => false
    | _ => false)
  let basePairs : List (String × JVal) := [
    ("inputs_sha256", match inputsSha? with | some s => .str s | none => .null),
    ("run_id", match runId? with | some s => .str s | none => .null),
    ("exit_code", .int (Int.ofNat code)),
    ("verdict", .str (verdictStr code)),
    ("sealed", .bool sealed),
    ("violations", .arr sortedViols),
    ("unknown_reasons", .arr ((sortDedupStrings reasons).map .str)),
    ("input_errors", .arr ((msort (fun a b => a < b) errors).map .str)),
    ("divergence", .obj [
      ("clientAckDivergence", .arr (sortByCanonicalJson divergence)),
      ("orphanSinkEffects", .arr orphans)
    ]),
    ("row_counts", match rowCounts? with | some rc => rc | none => .null),
    ("payload_multiset", .arr (sortByCanonicalJson multiset))
  ]
  let repSha := sha256Json (.obj basePairs)
  .obj (basePairs ++ [("report_sha256", .str repSha)])

private def countPayloads (effs : List CliEffect) : List (String × Nat) :=
  let rec inc (p : String) : List (String × Nat) → List (String × Nat)
    | [] => [(p, 1)]
    | (gp, n) :: rest => if gp == p then (gp, n + 1) :: rest else (gp, n) :: inc p rest
  effs.foldl (fun acc e => inc e.payloadSha256 acc) []

private def findCount (cs : List (String × Nat)) (p : String) : Nat :=
  match cs.find? (·.1 == p) with | some (_, n) => n | none => 0

private def readMembers (dir : System.FilePath) : List String → List (String × ByteArray) →
    IO (Except String (List (String × ByteArray)))
  | [], acc => pure (.ok acc.reverse)
  | name :: rest, acc => do
    try
      let bytes ← IO.FS.readBinFile (dir / name)
      readMembers dir rest ((name, bytes) :: acc)
    catch _ =>
      pure (.error s!"cannot read {name}")

private def dedupAddReceipt (r : CliReceipt) : List CliReceipt → List CliReceipt
  | [] => [r]
  | x :: xs => if x == r then x :: xs else x :: dedupAddReceipt r xs

private def mergeDistinctStrings (xs ys : List String) : List String :=
  ys.foldl (fun acc y => if acc.contains y then acc else acc ++ [y]) xs

private def cliUnknownReasonStr : UnknownReason → String
  | .unattributable => "ambiguousPayloadAttribution"
  | .invalidAncestry => "ancestryUnverified"
  | .missingSourceCapture => "sourceCaptureIncomplete"
  | .missingSourceTerminalMarker => "sourceTerminalMissing"
  | .missingKafkaPartitionSeal _ => "kafkaTerminalsIncomplete"
  | .missingSinkBarrier => "sinkBarrierUnbound"
  | .missingConsumerOffset _ => "sinkCheckpointIncomplete"
  | .missingSinkCapture => "sinkWalIncomplete"
  | .sinkDrainLag => "sinkWalIncomplete"

private def specSinkReceiptJson (r : WalReceiptId) : JVal :=
  .arr [.str r.sinkSystemId, .int (Int.ofNat r.sinkTimeline), .int (Int.ofNat r.sinkCommitLsn), .int (Int.ofNat r.ordinal)]

private def parseKafkaSeals (runId topic : String) (partitions : List Nat) (rows : List JVal) :
    Except String (List PartitionTerminalReceipt) := do
  let mut acc : List PartitionTerminalReceipt := []
  for mkVal in rows do
    let mk ← asMapping mkVal
    if (← asNonemptyStr (← objGetReq mk "run_id")) == runId then
      if (← asNonemptyStr (← objGetReq mk "topic")) != topic then
        throw "wrong topic for current run terminal"
      let part ← asNatRange (← objGetReq mk "partition") 0 2147483647
      if !(partitions.contains part) then
        throw "unexpected partition for current run terminal"
      let atOff ← asNatRange (← objGetReq mk "terminal_offset") 0 9223372036854775806
      let nextOff ← asNatRange (← objGetReq mk "next_offset")
      if nextOff != atOff + 1 then
        throw "Kafka terminal next offset is not exclusive"
      let stLsn ← parseLsnPos (← objGetReq mk "source_terminal_lsn")
      let newSeal : PartitionTerminalReceipt := {
        runId := runId, partition := part, sourceTerminalLsn := stLsn,
        terminalOffset := atOff, terminalNextOffset := nextOff, producerAcked := true
      }
      match acc.find? (·.partition == part) with
      | some prev =>
        if prev.terminalOffset != atOff || prev.sourceTerminalLsn != stLsn then
          throw "conflicting current run Kafka terminals"
      | none => acc := acc ++ [newSeal]
  return acc

private def internKeys (effs : List CliEffect) (acc : List (String × Nat)) : List (String × Nat) :=
  effs.foldl (fun tbl e =>
    match e.key with
    | none => tbl
    | some k => if tbl.any (·.1 == k) then tbl else tbl ++ [(k, tbl.length)]) acc

private def lookupKeyId (tbl : List (String × Nat)) (k : Option String) : Option Nat :=
  k.bind fun s => (tbl.find? (·.1 == s)).map (·.2)

private def lookupKeyStr (tbl : List (String × Nat)) (id : Nat) : String :=
  (tbl.find? (·.2 == id)).map (·.1) |>.getD ""

private def parseBundleDirEvidence (boundary kafka : List (String × JVal)) (runId : String)
    (ancestryValid sourceComplete uniqueKeys : Bool) (srcTopo sinkTopo : CliTopology)
    (srcEffects sinkEffects : List CliEffect) :
    Except String (EvidenceBundle × List CliEffect × List CliEffect × List (String × Nat) × List (Nat × CliReceipt) × List CliReceipt) := do
  let source := srcEffects.filter (fun eff => topoSurvives srcTopo eff.receipt)
  let sink := sinkEffects.filter (fun eff => topoSurvives sinkTopo eff.receipt)

  let acksArr ← match objGet? boundary "client_acks" with | some v => asArray v | none => pure []
  let mut acks : List CliReceipt := []
  let mut divObs : List (CliReceipt × Nat × Bool) := []
  for av in acksArr do
    let (obsTli, rcpt) ← topoReceiptWithObs srcTopo av
    let ackObj ← asMapping av
    let srcKey? := (srcEffects.find? (·.receipt == rcpt)).bind (·.key)
    let key? ← match objGet? ackObj "correlation_key" with
      | some .null => pure none
      | some v => pure (some (← asNonemptyStr v))
      | none => pure srcKey?
    if ancestryValid && !(topoSurvives srcTopo rcpt) then
      if key?.isNone then
        divObs := match divObs.find? (fun (r, _, _) => r == rcpt) with
          | some _ => divObs.map (fun (r, t, u) => if r == rcpt then (r, t, true) else (r, t, u))
          | none => divObs ++ [(rcpt, obsTli, true)]
      else
        acks := dedupAddReceipt rcpt acks
        divObs := match divObs.find? (fun (r, _, _) => r == rcpt) with
          | some _ => divObs
          | none => divObs ++ [(rcpt, obsTli, false)]

  let sortedAcks := msort cliReceiptLt acks
  let topic ← asNonemptyStr (← objGetReq boundary "topic")
  let partArr ← asArray (← objGetReq boundary "partitions")
  let partitions ← partArr.foldlM (fun acc pv => do
    let p ← asNatRange pv 0 2147483647
    if acc.contains p then throw "invalid partition list" else pure (acc ++ [p])) []
  if partitions.isEmpty then throw "invalid partition list"

  let srcTerm? ← runLink? boundary "source_terminal" runId
  let barrier? ← runLink? boundary "sink_barrier" runId
  let drain? ← runLink? boundary "sink_wal" runId

  let stm? ← match srcTerm? with
    | none => pure none
    | some st =>
      let mseq ← asNatRange (← objGetReq st "marker_seq") 1
      let tl ← parseLsnPos (← objGetReq st "commit_lsn")
      pure (some ({ runId := runId, markerSeq := mseq, terminalLsn := tl } : SourceTerminalMarker))

  let kseals ← parseKafkaSeals runId topic partitions (← asArray (← objGetReq kafka "terminals"))

  let checkpoint ← match objGet? kafka "committed_offsets" with | some v => asMapping v | none => pure []
  let termLsn? := stm?.map (·.terminalLsn)
  let terminalsBound :=
    kseals.length == partitions.length &&
    partitions.all (fun p => kseals.any (·.partition == p)) &&
    kseals.all (fun r => some r.sourceTerminalLsn == termLsn?)

  let sb? ← match barrier? with
    | none => pure none
    | some bObj =>
      let bLsn ← parseLsnPos (← objGetReq bObj "commit_lsn")
      let bDig ← asDigest (← objGetReq bObj "terminal_offsets_digest")
      let expectedDigest := sha256Json (.arr ((msort (fun a b => a.partition < b.partition) kseals).map fun r =>
        .arr [.int (Int.ofNat r.partition), .int (Int.ofNat r.terminalOffset)]))
      let preBarrierBound := bDig == expectedDigest && sink.all (·.receipt.commitLsn < bLsn)
      let cos ← if terminalsBound && preBarrierBound then
        kseals.foldlM (fun acc r => do
          let comm ← match objGet? checkpoint (toString r.partition) with
            | some cv => asIntRange cv (-1)
            | none => pure (-1)
          if comm >= 0 then
            pure (acc ++ [{ partition := r.partition, committedOffset := comm.toNat }])
          else pure acc) []
      else pure []
      pure (some ({
        runId := runId, terminalOffsetsDigest := bDig,
        barrierCommitLsn := bLsn, consumerOffsets := cos
      } : SinkBarrierReceipt))

  let sinkWal? : Option SinkWalReceipt ← match drain? with
    | some d =>
      let dl ← parseLsnPos (← objGetReq d "drained_lsn")
      pure (some { runId := runId, drainedLsn := dl })
    | none => pure none
  let sinkComplete ← match drain? with
    | some d => asBool (← objGetReq d "sink_capture_complete")
    | none => pure false

  let keyTable := internKeys sink (internKeys source [])
  let ackBase := keyTable.length
  let srcSpec : List SourceEvent := source.map fun eff => {
    systemId := eff.receipt.sysid, branchTli := eff.obsTli,
    commitLsn := eff.receipt.commitLsn, ordinal := eff.receipt.ordinal,
    correlationKey := lookupKeyId keyTable eff.key, digest := eff.payloadSha256,
    clientAcked := false
  }
  let (divSpec, ackTable) := divObs.foldl (fun (evs, tbl) (rcpt, obsTli, isUnk) =>
    if isUnk then
      let ev : SourceEvent := {
        systemId := rcpt.sysid, branchTli := obsTli,
        commitLsn := rcpt.commitLsn, ordinal := rcpt.ordinal,
        correlationKey := none, digest := "", clientAcked := true
      }
      (evs ++ [ev], tbl)
    else
      let ackId := ackBase + tbl.length
      let ev : SourceEvent := {
        systemId := rcpt.sysid, branchTli := obsTli,
        commitLsn := rcpt.commitLsn, ordinal := rcpt.ordinal,
        correlationKey := some ackId, digest := "", clientAcked := true
      }
      (evs ++ [ev], tbl ++ [(ackId, rcpt)])) ([], [])
  let sinkSpec : List SinkCommit := sink.map fun eff => {
    receiptId := {
      sinkSystemId := eff.receipt.sysid, sinkTimeline := eff.receipt.originTli,
      sinkCommitLsn := eff.receipt.commitLsn, ordinal := eff.receipt.ordinal
    },
    correlationKey := lookupKeyId keyTable eff.key, digest := eff.payloadSha256
  }
  let bundle : EvidenceBundle := {
    runId := runId, systemId := srcTopo.sysid, promotedTli := srcTopo.active,
    forksList := srcTopo.forkEntries, sourceEvents := srcSpec ++ divSpec,
    sinkCommits := sinkSpec, sourceCaptureComplete := sourceComplete,
    sinkCaptureComplete := sinkComplete, ancestryValid := ancestryValid,
    uniqueWorkloadKeys := uniqueKeys, partitionSet := partitions,
    sourceTerminalMarker := stm?, kafkaPartitionSeals := kseals,
    sinkBarrier := sb?, sinkWalDrain := sinkWal?
  }
  return (bundle, source, sink, keyTable, ackTable, sortedAcks)

private def translateBundleViolation (bundle : EvidenceBundle) (keyTable : List (String × Nat))
    (ackTable : List (Nat × CliReceipt)) : ViolationWitness → List JVal
  | .missingEffect k =>
    [.obj [("kind", .str "missingEffect"), ("correlation_key", .str (lookupKeyStr keyTable k))]]
  | .duplicateEffect k =>
    let observed := sinkCommitsForKey bundle k
    [.obj [("kind", .str "duplicateEffect"), ("correlation_key", .str (lookupKeyStr keyTable k)),
      ("at_least", .int (Int.ofNat observed.length))]]
  | .digestMismatch k =>
    let ks := lookupKeyStr keyTable k
    match (survivingSrcForKey bundle k).head? with
    | none => []
    | some expected =>
      (sinkCommitsForKey bundle k).filterMap fun row =>
        if row.digest != expected.digest then
          some (.obj [
            ("kind", .str "digestMismatch"), ("correlation_key", .str ks),
            ("receipt", specSinkReceiptJson row.receiptId),
            ("expected", .str expected.digest), ("observed", .str row.digest)
          ])
        else none
  | .orphanSinkEffect k =>
    let ks := lookupKeyStr keyTable k
    (sinkCommitsForKey bundle k).map fun row =>
      .obj [("kind", .str "orphanSinkEffect"), ("correlation_key", .str ks),
        ("receipt", specSinkReceiptJson row.receiptId)]
  | .clientAckDivergence ackId =>
    match ackTable.find? (·.1 == ackId) with
    | some (_, rcpt) => [.obj [("kind", .str "clientAckDivergence"), ("receipt", cliReceiptJson rcpt)]]
    | none => []

private def runBundleDir (dir : System.FilePath) : IO (UInt32 × JVal) := do
  let members := ["source.jsonl", "sink_commits.jsonl", "kafka_offsets.json", "boundaries.json"]
  match ← readMembers dir members [] with
  | .error msg => return (3, buildReport none none 3 [] [] false [] none [] [msg])
  | .ok rawMap =>
    let sortedMembers := msort (fun a b => a.1 < b.1) rawMap
    let inputsSha := sha256Json (.arr (sortedMembers.map fun (nm, bs) =>
      .arr [.str nm, .str (sha256 bs)]))
    let getM (nm : String) : ByteArray := (rawMap.find? (·.1 == nm)).map (·.2) |>.getD ByteArray.empty
    let evRes : Except String (JVal × UInt32) := do
      let boundary ← asMapping (← readJson (getM "boundaries.json"))
      let kafka ← asMapping (← readJson (getM "kafka_offsets.json"))
      let runId ← asNonemptyStr (← objGetReq boundary "run_id")
      let ancestryValid ← asBool (← objGetReq boundary "ancestry_valid")
      let sourceComplete ← asBool (← objGetReq boundary "source_capture_complete")
      let uniqueKeys ← match objGet? boundary "unique_correlation_keys" with | some v => asBool v | none => pure false
      let srcTopo ← parseTopology (← asMapping (← objGetReq boundary "source_wal"))
      let sinkTopo ← parseTopology (← asMapping (← objGetReq boundary "sink_topology"))
      let srcEffects ← parseEffects (← splitJsonl (getM "source.jsonl")) srcTopo "source.jsonl"
      let sinkEffects ← parseEffects (← splitJsonl (getM "sink_commits.jsonl")) sinkTopo "sink_commits.jsonl"
      let (bundle, source, sink, keyTable, ackTable, sortedAcks) ←
        parseBundleDirEvidence boundary kafka runId ancestryValid sourceComplete uniqueKeys
          srcTopo sinkTopo srcEffects sinkEffects

      let verdict := reconcile bundle
      let code := verdictExitCode verdict
      let sealed := isSealedBool bundle
      let reasons := (collectUnknownReasons bundle).map cliUnknownReasonStr
      let divergence := sortedAcks.map (fun r => .obj [("receipt", cliReceiptJson r)])
      let srcLen := (survivingSrcDedup bundle).length
      let sinkLen := (sinkCommitsDedup bundle).length
      let mkRowCounts (evc : Nat) : JVal := .obj [
        ("source_count", .int (Int.ofNat srcLen)),
        ("sink_count", .int (Int.ofNat sinkLen)),
        ("counts_equal", .bool (srcLen == sinkLen)),
        ("exact_violation_count", .int (Int.ofNat evc))
      ]
      let multiset :=
        if checkAttributableBool bundle then []
        else
          let scs := countPayloads source
          let kcs := countPayloads sink
          let payloads := mergeDistinctStrings (scs.map (·.1)) (kcs.map (·.1))
          payloads.filterMap fun p =>
            let sc := findCount scs p; let kc := findCount kcs p
            if sc != kc then some (.obj [
              ("payload_sha256", .str p), ("source_count", .int (Int.ofNat sc)), ("sink_count", .int (Int.ofNat kc))])
            else none
      match verdict with
      | .invalidInput msg =>
        return (buildReport (some inputsSha) none 3 [] [] false [] none [] [msg], 3)
      | .agree =>
        return (buildReport (some inputsSha) (some runId) 0 [] [] true [] (some (mkRowCounts 0)) [] [], 0)
      | .unknown _ =>
        return (buildReport (some inputsSha) (some runId) 2 [] reasons sealed
          divergence (some (mkRowCounts 0)) multiset [], code)
      | .violation ws =>
        let viols := ws.foldl (fun acc w => acc ++ translateBundleViolation bundle keyTable ackTable w) []
        return (buildReport (some inputsSha) (some runId) 1 viols reasons sealed
          divergence (some (mkRowCounts viols.length)) multiset [], code)
    match evRes with
    | .ok (rep, code) => return (code, rep)
    | .error msg => return (3, buildReport (some inputsSha) none 3 [] [] false [] none [] [msg])

/-! ## Single-File / Stdin `EvidenceBundle` JSON Fallback Mode (`Protocol.reconcile`) -/

private def unknownReasonJson : UnknownReason → JVal
  | .unattributable => .str "ambiguousPayloadAttribution"
  | .invalidAncestry => .str "ancestryUnverified"
  | .missingSourceCapture => .str "sourceCaptureIncomplete"
  | .missingSourceTerminalMarker => .str "sourceTerminalMissing"
  | .missingKafkaPartitionSeal p => .str s!"kafkaTerminalsIncomplete:partition:{p}"
  | .missingSinkBarrier => .str "sinkBarrierUnbound"
  | .missingConsumerOffset p => .str s!"sinkCheckpointIncomplete:partition:{p}"
  | .missingSinkCapture => .str "sinkWalIncomplete"
  | .sinkDrainLag => .str "sinkDrainLag"

private def violationJson : ViolationWitness → JVal
  | .missingEffect k => .obj [("kind", .str "missingEffect"), ("correlation_key", .int (Int.ofNat k))]
  | .duplicateEffect k => .obj [("kind", .str "duplicateEffect"), ("correlation_key", .int (Int.ofNat k))]
  | .digestMismatch k => .obj [("kind", .str "digestMismatch"), ("correlation_key", .int (Int.ofNat k))]
  | .orphanSinkEffect k => .obj [("kind", .str "orphanSinkEffect"), ("correlation_key", .int (Int.ofNat k))]
  | .clientAckDivergence k => .obj [("kind", .str "clientAckDivergence"), ("correlation_key", .int (Int.ofNat k))]

private def runSingleJson (raw : ByteArray) : IO (UInt32 × JVal) := do
  let parsed : Except String EvidenceBundle := do
    let obj ← asMapping (← readJson raw)
    let optBool (k : String) (d : Bool) : Except String Bool :=
      match objGet? obj k with | some v => asBool v | none => pure d
    let parseOptKey (v? : Option JVal) : Except String (Option Nat) := do
      match v? with
      | none | some .null => pure none
      | some v =>
        let k ← asNatRange v
        pure (some k)
    let forks ← match objGet? obj "forks" with
      | some v => (← asArray v).mapM fun ev => do
          let e ← asMapping ev
          pure ({ timeline := ← asNatRange (← objGetReq e "timeline"),
                  parentTimeline := ← asNatRange (← objGetReq e "parent_timeline"),
                  forkLsn := ← asNatRange (← objGetReq e "fork_lsn") } : ForkEntry)
      | none => pure []
    let src ← match objGet? obj "source_events" with
      | some v => (← asArray v).mapM fun ev => do
          let e ← asMapping ev
          pure ({ systemId := ← objGetStr e "system_id",
                  branchTli := ← asNatRange (← objGetReq e "branch_tli"),
                  commitLsn := ← asNatRange (← objGetReq e "commit_lsn"),
                  ordinal := ← asNatRange (← objGetReq e "ordinal"),
                  correlationKey := ← parseOptKey (objGet? e "correlation_key"),
                  digest := ← objGetStr e "digest",
                  clientAcked := ← match objGet? e "client_acked" with | some bv => asBool bv | none => pure true } : SourceEvent)
      | none => pure []
    let sink ← match objGet? obj "sink_commits" with
      | some v => (← asArray v).mapM fun ev => do
          let e ← asMapping ev; let r ← asMapping (← objGetReq e "receipt_id")
          pure ({ receiptId := {
                    sinkSystemId := ← objGetStr r "sink_system_id",
                    sinkTimeline := ← asNatRange (← objGetReq r "sink_timeline"),
                    sinkCommitLsn := ← asNatRange (← objGetReq r "sink_commit_lsn"),
                    ordinal := ← asNatRange (← objGetReq r "ordinal") },
                  correlationKey := ← parseOptKey (objGet? e "correlation_key"),
                  digest := ← objGetStr e "digest" } : SinkCommit)
      | none => pure []
    let parts ← match objGet? obj "partition_set" with
      | some v => (← asArray v).mapM (fun pv => asNatRange pv) | none => pure []
    let stm ← match objGet? obj "source_terminal_marker" with
      | none | some .null => pure none
      | some v =>
        let m ← asMapping v
        pure (some ({ runId := ← objGetStr m "run_id",
                      markerSeq := ← asNatRange (← objGetReq m "marker_seq"),
                      terminalLsn := ← asNatRange (← objGetReq m "terminal_lsn") } : SourceTerminalMarker))
    let kseals ← match objGet? obj "kafka_partition_seals" with
      | some v => (← asArray v).mapM fun kv => do
          let r ← asMapping kv
          pure ({ runId := ← objGetStr r "run_id",
                  partition := ← asNatRange (← objGetReq r "partition"),
                  sourceTerminalLsn := ← asNatRange (← objGetReq r "source_terminal_lsn"),
                  terminalOffset := ← asNatRange (← objGetReq r "terminal_offset"),
                  terminalNextOffset := ← asNatRange (← objGetReq r "terminal_next_offset"),
                  producerAcked := ← asBool (← objGetReq r "producer_acked") } : PartitionTerminalReceipt)
      | none => pure []
    let sb ← match objGet? obj "sink_barrier" with
      | none | some .null => pure none
      | some v =>
        let sbo ← asMapping v
        let cos ← match objGet? sbo "consumer_offsets" with
          | some cv => (← asArray cv).mapM fun cov => do
              let co ← asMapping cov
              pure ({ partition := ← asNatRange (← objGetReq co "partition"),
                      committedOffset := ← asNatRange (← objGetReq co "committed_offset") } : PartitionConsumerOffset)
          | none => pure []
        pure (some ({ runId := ← objGetStr sbo "run_id",
                      terminalOffsetsDigest := ← objGetStr sbo "terminal_offsets_digest",
                      barrierCommitLsn := ← asNatRange (← objGetReq sbo "barrier_commit_lsn"),
                      consumerOffsets := cos } : SinkBarrierReceipt))
    let bundleRunId ← objGetStr obj "run_id"
    let parseNatOrLsn (v : JVal) : Except String Nat :=
      match v with
      | .str _ => parseLsnPos v
      | _ => asNatRange v
    let parseSinkWalObj (swVal : JVal) : Except String (Option SinkWalReceipt × Option Bool) := do
      match swVal with
      | .null => pure (none, none)
      | .obj swPairs =>
        let swRun ← objGetStr swPairs "run_id"
        let swLsn ← parseNatOrLsn (← objGetReq swPairs "drained_lsn")
        let swC? ← match objGet? swPairs "sink_capture_complete" with
          | some bv => pure (some (← asBool bv))
          | none => pure none
        pure (some ({ runId := swRun, drainedLsn := swLsn } : SinkWalReceipt), swC?)
      | _ => throw "invalid sink_wal"
    let (drain, swCap?) ← match objGet? obj "sink_wal", objGet? obj "sink_wal_drain" with
      | some v, _ => parseSinkWalObj v
      | none, some v => parseSinkWalObj v
      | none, none =>
        match objGet? obj "sink_wal_drain_lsn" with
        | none | some .null => pure (none, none)
        | some v =>
          let dl ← parseNatOrLsn v
          match objGet? obj "sink_wal_drain_run_id" with
          | none | some .null => pure (none, none)
          | some sv =>
            let dlRun ← asNonemptyStr sv
            pure (some ({ runId := dlRun, drainedLsn := dl } : SinkWalReceipt), none)
    let sinkCap :=
      match (← match objGet? obj "sink_capture_complete" with
        | some bv => pure (some (← asBool bv))
        | none => pure none), swCap? with
      | some b1, some b2 => b1 && b2
      | some b1, none => b1
      | none, some b2 => b2
      | none, none => false
    pure {
      runId := bundleRunId, systemId := ← objGetStr obj "system_id",
      promotedTli := ← asNatRange (← objGetReq obj "promoted_tli"),
      forksList := forks, sourceEvents := src, sinkCommits := sink,
      sourceCaptureComplete := ← optBool "source_capture_complete" false,
      sinkCaptureComplete := sinkCap,
      ancestryValid := ← optBool "ancestry_valid" false,
      uniqueWorkloadKeys := ← optBool "unique_workload_keys" false,
      partitionSet := parts, sourceTerminalMarker := stm,
      kafkaPartitionSeals := kseals, sinkBarrier := sb, sinkWalDrain := drain
    }
  match parsed with
  | .error msg =>
    return (3, buildReport (some (sha256 raw)) none 3 [] [] false [] none [] [msg])
  | .ok bundle =>
    let v := reconcile bundle
    let code := verdictExitCode v
    let sha := sha256 raw
    let srcLen := (survivingSrcDedup bundle).length
    let sinkLen := (sinkCommitsDedup bundle).length
    let mkRc (evc : Nat) : JVal := .obj [
      ("source_count", .int (Int.ofNat srcLen)),
      ("sink_count", .int (Int.ofNat sinkLen)),
      ("counts_equal", .bool (srcLen == sinkLen)),
      ("exact_violation_count", .int (Int.ofNat evc))
    ]
    match v with
    | .agree =>
      return (code, buildReport (some sha) (some bundle.runId) 0 [] [] true [] (some (mkRc 0)) [] [])
    | .violation ws =>
      let div := computeDivergenceReport bundle
      let ackJson := div.clientAckDivergence.map (fun k => .obj [("correlation_key", .int (Int.ofNat k))])
      return (code, buildReport (some sha) (some bundle.runId) 1 (ws.map violationJson) []
        (isSealedBool bundle) ackJson (some (mkRc ws.length)) [] [])
    | .unknown rs =>
      let rStrs := rs.map (fun r => match unknownReasonJson r with | .str s => s | _ => "unknown")
      return (code, buildReport (some sha) (some bundle.runId) 2 [] rStrs
        (isSealedBool bundle) [] (some (mkRc 0)) [] [])
    | .invalidInput msg =>
      return (code, buildReport (some sha) none 3 [] [] false [] none [] [msg])

private partial def readStdinAll (acc : ByteArray) : IO ByteArray := do
  let stdin ← IO.getStdin
  let chunk ← stdin.read 4096
  if chunk.isEmpty then return acc else readStdinAll (acc ++ chunk)

end Cli

def main (args : List String) : IO UInt32 := do
  let (code, rep) ← match args with
    | [] | ["-"] =>
      let bytes ← Cli.readStdinAll ByteArray.empty
      Cli.runSingleJson bytes
    | arg :: _ =>
      let p : System.FilePath := arg
      if !(← p.isDir) && (arg.endsWith ".json") && (← p.pathExists) then
        let bytes ← IO.FS.readBinFile p
        Cli.runSingleJson bytes
      else
        Cli.runBundleDir p
  IO.println (Cli.canonicalJsonStr rep)
  return code
