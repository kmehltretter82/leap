import Std.Tactic.BVDecide.LRAT.Parser
open Std.Tactic.BVDecide.LRAT

def inspectProof (bytes : ByteArray) : IO Unit := do
  match parseLRATProof bytes with
  | .error msg => IO.println s!"error {repr msg}"
  | .ok actions => IO.println s!"ok {repr actions} {repr (lratProofToString actions)}"

def probe : IO Unit := do
  let proof : Array IntAction := #[
    .del #[], .del #[1, 63, 64, 8191, 8192, 2147483647],
    .addRup 12 #[1, -2, 3] #[9, 10],
    .addRat 13 #[-4, -1] (4, false) #[] #[],
    .addRat 14 #[5, -2] (5, true) #[2] #[(3, #[1, 2]), (7, #[])],
    .addEmpty 15 #[12, 14]]
  for s in #["", "c\n", "c only\r\n", "c no newline", "1 d 0\r\n", "1 0 0", "1 0 -7 0\n",
      "1 1 0 0\n", "01 2 0 3 0\n", "0 0 0\n", "1 1 0  0\n", "1 d 3 0\n2 -5 0 0\n",
      "184467440737095516161 -9999999999999999999999999 0 3 0\n"] do
    inspectProof s.toUTF8
  for a in [#[97, 2, 1, 0, 0], #[100, 1, 0], #[97, 0], #[97, 128, 0], #[100, 128, 128, 128, 128, 16, 0],
      #[100, 254, 255, 255, 255, 15, 0], #[97, 2, 0, 3, 0], #[100, 0, 255]] do
    inspectProof ⟨a⟩
  for buf in [lratProofToBinary proof, (lratProofToString proof).toUTF8] do
    inspectProof buf
    for i in [:buf.size] do
      inspectProof (buf.extract 0 i)
      for b in [0, 1, 10, 13, 32, 45, 48, 57, 97, 100, 127, 128, 255] do
        inspectProof (buf.set! i b)
#eval probe
