import OMAReductions.R_Hadamard_HadamardConjecture_R2_H2_R1_H2_R1_H1_R1_H1_R1

-- The four signs are the order 1132 rows of Alpöge, Voinov and Reynolds-Haertle.
-- Normalize each row by its first sign, then set bit i iff sign i is negative.
-- Each block is checked by the kernel. The range identity covers every shift,
-- including zero and the final short block.
-- Credit: @dronhond
-- Source: https://arxiv.org/abs/2610.27175 (Table 1)
-- Source: https://github.com/sagemath/sage/blob/develop/src/sage/combinat/matrices/hadamard_matrix_data.py

private def checkShift (a b c d : ℕ) (k : ℕ) : Bool :=
      (((List.range 283).map fun i =>
        (if a.testBit i == a.testBit ((i + k) % 283) then 0 else 1) +
        (if b.testBit i == b.testBit ((i + k) % 283) then 0 else 1) +
        (if c.testBit i == c.testBit ((i + k) % 283) then 0 else 1) +
        (if d.testBit i == d.testBit ((i + k) % 283) then 0 else 1) : List ℕ).sum ==
          if k == 0 then 0 else 2 * 283)

private def goodShift := checkShift
  325523446211326156419489625010620100589580396355361460567266188259971628731016655604
  13815120609604876628946879303572167607975877978985670830943649047939899633270793806156
  7391408481129092583893681762379826598131008293605376428521594411791869610080864596570
  2332659098970366560840405082930486699930118334777732504501459667152185784169727396750

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block_0 : (List.range' 0 16).all goodShift = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block_16 : (List.range' 16 16).all goodShift = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block_32 : (List.range' 32 16).all goodShift = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block_48 : (List.range' 48 16).all goodShift = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block_64 : (List.range' 64 16).all goodShift = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block_80 : (List.range' 80 16).all goodShift = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block_96 : (List.range' 96 16).all goodShift = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block_112 : (List.range' 112 16).all goodShift = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block_128 : (List.range' 128 16).all goodShift = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block_144 : (List.range' 144 16).all goodShift = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block_160 : (List.range' 160 16).all goodShift = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block_176 : (List.range' 176 16).all goodShift = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block_192 : (List.range' 192 16).all goodShift = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block_208 : (List.range' 208 16).all goodShift = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block_224 : (List.range' 224 16).all goodShift = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block_240 : (List.range' 240 16).all goodShift = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block_256 : (List.range' 256 16).all goodShift = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block_272 : (List.range' 272 11).all goodShift = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Hadamard_HadamardConjecture_R2_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  refine ⟨325523446211326156419489625010620100589580396355361460567266188259971628731016655604, 13815120609604876628946879303572167607975877978985670830943649047939899633270793806156, 7391408481129092583893681762379826598131008293605376428521594411791869610080864596570, 2332659098970366560840405082930486699930118334777732504501459667152185784169727396750, ?_⟩
  change (List.range 283).all goodShift = true
  have chunks : List.range 283 =
      List.range' 0 16 ++
      List.range' 16 16 ++
      List.range' 32 16 ++
      List.range' 48 16 ++
      List.range' 64 16 ++
      List.range' 80 16 ++
      List.range' 96 16 ++
      List.range' 112 16 ++
      List.range' 128 16 ++
      List.range' 144 16 ++
      List.range' 160 16 ++
      List.range' 176 16 ++
      List.range' 192 16 ++
      List.range' 208 16 ++
      List.range' 224 16 ++
      List.range' 240 16 ++
      List.range' 256 16 ++
      List.range' 272 11 := by decide +kernel
  rw [chunks]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨block_0, block_16⟩, block_32⟩, block_48⟩, block_64⟩, block_80⟩, block_96⟩, block_112⟩, block_128⟩, block_144⟩, block_160⟩, block_176⟩, block_192⟩, block_208⟩, block_224⟩, block_240⟩, block_256⟩, block_272⟩
