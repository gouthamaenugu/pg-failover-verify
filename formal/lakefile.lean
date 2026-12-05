import Lake
open Lake DSL

package PgFailoverVerify where
  moreLeancArgs := #["-Os"]

@[default_target]
lean_lib PgFailoverVerify where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_exe pg_failover_verify_lean where
  root := `Main
  moreLeanArgs := #["-DwarningAsError=true"]
  moreLinkArgs :=
    if System.Platform.isOSX then #["-Wl,-S,-x,-dead_strip"]
    else #[]
