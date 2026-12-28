import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
The intervals cross a multiple of eight without crossing a multiple
of sixteen. In each block of sixteen the possible left endpoints
are the k positions immediately before its midpoint. Index these
positions backwards and test the 32 pairs of blocks.
-/

private def choices : List (ℕ × ℕ) :=
  [(13,1),(11,1),(19,1),(5,2),(3,2),(41,1),(23,1),(31,1),(43,1),(47,1)]

private def distinguishes (n m k : ℕ) (u : ℕ × ℕ) : Bool :=
  let b := u.1 ^ u.2
  decide (n / b < (n+k) / b ↔ ¬ m / b < (m+k) / b)

set_option maxHeartbeats 4000000 in
private theorem checkCells :
    (List.range 32).all (fun t => [5,6,7].all fun k =>
      (List.range k).all fun i => (List.range k).all fun j =>
        choices.any (distinguishes (16*(32+t)+7-i) (16*(34+t)+7-j) k)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H2_R1.H2 := by
  intro n m k lo hi lower upper _ l r same gap last
  have valid : choices.all (fun u => decide (u.1.Prime ∧ u.1 ≠ 2)) = true := by
    decide +kernel
  have cases := checkCells
  simp only [List.all_eq_true, List.mem_range, List.any_eq_true] at cases
  have hk : k ∈ ([5,6,7] : List ℕ) := by simp; omega
  let t := n / 16 - 32
  have hq : 32 + t = n / 16 := by unfold t; omega
  have ln : n ≤ 16 * (32 + t) + 7 := by omega
  have lm : m ≤ 16 * (34 + t) + 7 := by omega
  obtain ⟨u,hu,h⟩ := cases t (by omega) k hk (16*(32+t)+7-n) (by omega)
    (16*(34+t)+7-m) (by omega)
  have good := of_decide_eq_true (List.all_eq_true.mp valid u hu)
  rw [Nat.sub_sub_self ln, Nat.sub_sub_self lm] at h
  exact ⟨u.1, u.2, good.1, good.2, of_decide_eq_true h⟩
