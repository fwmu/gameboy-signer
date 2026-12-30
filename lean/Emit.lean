import Skip

/-- Prints the bytes of `skip` in hex. test/test_lean.py checks that the ROM has just these. -/
def main : IO Unit :=
  IO.println (String.join (skipBytes.map (·.toHex)))
