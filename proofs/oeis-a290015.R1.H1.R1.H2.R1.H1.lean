import OMAReductions.R_oeis_a290015_R1_H1_R1_H2_R1
import Mathlib

/- OEIS A290015. Classify the intersection with three-digit repunits
   through 8191, including both exceptional values. Neither primality
   assumption is needed. -/
open Finset

private def rep (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => rep c n + c^n

private lemma rep_sum (c n : ℕ) : rep c n = ∑ i ∈ range n, c^i := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep, ih, sum_range_succ]

-- A three-digit repunit p in base b has 4p-3 = (2b+1)^2.
set_option maxHeartbeats 800000 in
private lemma square_test : ∀ c : Fin 8, ∀ l : Fin 9,
    let p := rep (c.val+2) (l.val+5)
    p ≤ 8191 → (Nat.sqrt (4*p-3))^2 = 4*p-3 → p = 31 ∨ p = 8191 := by
  decide +kernel

private lemma classify {p b c l : ℕ} (hp : p ≤ 8191) (hc : 2 ≤ c) (hl : 5 ≤ l)
    (hb : p = ∑ i ∈ range 3, b^i) (he : p = ∑ i ∈ range l, c^i) :
    p = 31 ∨ p = 8191 := by
  have bound (i : ℕ) (hi : i < l) : c^i ≤ 8191 := by
    apply le_trans _ hp
    rw [he]
    exact single_le_sum (f := fun j => c^j) (fun j _ => Nat.zero_le _) (mem_range.mpr hi)
  have clt : c < 10 := by
    by_contra! h
    have bad : 10^4 ≤ (8191 : ℕ) := (Nat.pow_le_pow_left h 4).trans (bound 4 hl)
    contradiction
  have llt : l < 14 := by
    by_contra! h
    have bad : 2^13 ≤ (8191 : ℕ) := (Nat.pow_le_pow_left hc 13).trans (bound 13 h)
    contradiction
  have sq : 4*p-3 = (2*b+1)^2 := by
    simp [sum_range_succ] at hb
    rw [hb, Nat.sub_eq_of_eq_add (show 4 * (1+b+b^2) = (2*b+1)^2 + 3 by ring)]
  have h := square_test ⟨c-2, by omega⟩ ⟨l-5, by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel hc, Nat.sub_add_cancel hl, rep_sum, ← he] at h
  exact h hp (by rw [sq, Nat.sqrt_eq'])

theorem OMA.solution : OMA.R_oeis_a290015_R1_H1_R1_H2_R1.H1 := by
  intro p b c l _ hp _ _ hc _ hl hb he
  exact classify (by omega) hc hl hb he
