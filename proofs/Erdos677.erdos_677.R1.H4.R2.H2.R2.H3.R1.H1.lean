import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H3_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
Write the two left endpoints as 8q + i and 8(q+3) + j.
Since neither interval changes its quotient by eight, both offsets
are strictly below 8-k. This leaves 256 (9+4+1) triples of offsets
and lengths to test, with a short list of possible witnesses.
-/

private def choices : List (ℕ × ℕ) :=
  [(17,1),(3,2),(19,1),(11,1),(7,1),(13,1),(29,1),(113,1),
   (73,1),(43,1),(47,1),(37,1)]

private def distinguishes (n m k : ℕ) (u : ℕ × ℕ) : Bool :=
  let b := u.1 ^ u.2
  decide (n / b < (n+k) / b ↔ ¬ m / b < (m+k) / b)

set_option maxHeartbeats 4000000 in
private theorem checkCells :
    (List.range 256).all (fun q => [5,6,7].all fun k =>
      (List.range (8-k)).all fun i => (List.range (8-k)).all fun j =>
        choices.any (distinguishes (8*q+i) (8*(q+3)+j) k)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H3_R1.H1 := by
  intro n m k lo hi bound _ _ _ left right last
  have valid : choices.all (fun u => decide (u.1.Prime ∧ u.1 ≠ 2)) = true := by
    decide +kernel
  have cases := checkCells
  simp only [List.all_eq_true, List.mem_range, List.any_eq_true] at cases
  have hk : k ∈ ([5,6,7] : List ℕ) := by simp; omega
  obtain ⟨u,hu,h⟩ := cases (n/8) (by omega) k hk (n%8) (by omega) (m%8) (by omega)
  have good := of_decide_eq_true (List.all_eq_true.mp valid u hu)
  rw [show 8*(n/8)+n%8 = n by omega, show 8*(n/8+3)+m%8 = m by omega] at h
  exact ⟨u.1, u.2, good.1, good.2, of_decide_eq_true h⟩
