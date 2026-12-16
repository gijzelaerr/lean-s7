import LeanS7.SessionFuzz

def main (args : List String) : IO Unit := do
  unless args.isEmpty do throw <| IO.userError "usage: s7-lean-fuzz (JSON fixture batches on stdin)"
  LeanS7.SessionFuzz.run
