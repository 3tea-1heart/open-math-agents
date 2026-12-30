import OMAReductions.R_mo_191889_R3_H4_R1_H2_R1
import Mathlib

open private OMA.R_mo_191889_R3_H4_R1.atShape
  OMA.R_mo_191889_R3_H4_R1.block
  OMA.R_mo_191889_R3_H4_R1.block_sound
  from OMAReductions.R_mo_191889_R3_H4_R1

private abbrev B := OMA.R_mo_191889_R3_H4_R1.block OMA.R_mo_191889_R3_H4_R1.atShape
private abbrev R (l h : ℕ) := ∀ i : ℕ, l ≤ i → i < h → OMA.R_mo_191889_R3_H4_R1.atShape i = true
private theorem seg {l n : ℕ} (h : B l n = true) : R l (l+2^n) :=
  fun _ lo hi => OMA.R_mo_191889_R3_H4_R1.block_sound h lo hi
private theorem joinSeg {l m h : ℕ} (a : R l m) (b : R m h) : R l h := by
  intro i il ih
  rcases lt_or_ge i m with e|e
  · exact a i il e
  · exact b i e ih

private theorem c0 : B 0 4 = true := by decide +kernel
private theorem c1 : B 16 4 = true := by decide +kernel
private theorem c2 : B 32 4 = true := by decide +kernel
private theorem c3 : B 48 4 = true := by decide +kernel
private theorem c4 : B 64 4 = true := by decide +kernel
private theorem c5 : B 80 4 = true := by decide +kernel
private theorem c6 : B 96 4 = true := by decide +kernel
private theorem c7 : B 112 4 = true := by decide +kernel
private theorem c8 : B 128 4 = true := by decide +kernel
private theorem c9 : B 144 4 = true := by decide +kernel
private theorem c10 : B 160 4 = true := by decide +kernel
private theorem c11 : B 176 4 = true := by decide +kernel
private theorem c12 : B 192 4 = true := by decide +kernel
private theorem c13 : B 208 4 = true := by decide +kernel
private theorem c14 : B 224 4 = true := by decide +kernel
private theorem c15 : B 240 4 = true := by decide +kernel
private theorem c16 : B 256 4 = true := by decide +kernel
private theorem c17 : B 272 4 = true := by decide +kernel
private theorem c18 : B 288 4 = true := by decide +kernel
private theorem c19 : B 304 4 = true := by decide +kernel
private theorem c20 : B 320 4 = true := by decide +kernel
private theorem c21 : B 336 4 = true := by decide +kernel
private theorem c22 : B 352 4 = true := by decide +kernel
private theorem c23 : B 368 4 = true := by decide +kernel
private theorem c24 : B 384 4 = true := by decide +kernel
private theorem c25 : B 400 5 = true := by decide +kernel
private theorem c26 : B 432 5 = true := by decide +kernel
private theorem c27 : B 464 5 = true := by decide +kernel
private theorem c28 : B 496 5 = true := by decide +kernel
private theorem c29 : B 528 5 = true := by decide +kernel
private theorem c30 : B 560 5 = true := by decide +kernel
private theorem c31 : B 592 5 = true := by decide +kernel
private theorem c32 : B 624 5 = true := by decide +kernel
private theorem c33 : B 656 5 = true := by decide +kernel
private theorem c34 : B 688 5 = true := by decide +kernel
private theorem c35 : B 720 5 = true := by decide +kernel
private theorem c36 : B 752 5 = true := by decide +kernel
private theorem c37 : B 784 5 = true := by decide +kernel
private theorem c38 : B 816 5 = true := by decide +kernel
private theorem c39 : B 848 4 = true := by decide +kernel
private theorem c40 : B 864 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H4_R1_H2_R1.H1 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (seg c6)) (joinSeg (seg c7) (joinSeg (seg c8) (seg c9))))) (joinSeg (joinSeg (joinSeg (seg c10) (seg c11)) (joinSeg (seg c12) (joinSeg (seg c13) (seg c14)))) (joinSeg (joinSeg (seg c15) (seg c16)) (joinSeg (seg c17) (joinSeg (seg c18) (seg c19)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c20) (seg c21)) (joinSeg (seg c22) (joinSeg (seg c23) (seg c24)))) (joinSeg (joinSeg (seg c25) (seg c26)) (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))))) (joinSeg (joinSeg (joinSeg (seg c30) (seg c31)) (joinSeg (seg c32) (joinSeg (seg c33) (seg c34)))) (joinSeg (joinSeg (seg c35) (joinSeg (seg c36) (seg c37))) (joinSeg (seg c38) (joinSeg (seg c39) (seg c40)))))))
