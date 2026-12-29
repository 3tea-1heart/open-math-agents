import OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set

theorem OMA.solution : OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  rintro T ⟨r, p, d, hd, small, step⟩
  let M := {A : Set ℝ // A.Countable ∧ A ⊆ T}
  let J (A B : M) : M :=
    ⟨A.val ∪ B.val, A.property.1.union B.property.1, union_subset A.property.2 B.property.2⟩
  let G (n : ℕ) (A B : M) := ((small A (2^n*n + d A (J A B) n + d (J A B) B n)).union
    ((step A (J A B) (Or.inl subset_union_left)).union
      (step (J A B) B (Or.inr subset_union_right)))).toFinset
  refine ⟨fun n A B => if a : A.Countable ∧ A ⊆ T then
    if b : B.Countable ∧ B ⊆ T then G n ⟨A,a⟩ ⟨B,b⟩ else ∅ else ∅, ?_⟩
  intro A hc hs x hx
  let P (i : ℕ) : M := ⟨A i, hc i, hs i⟩
  by_contra! miss
  have bound (n : ℕ) (hn : p x ≤ n) :
      2^n*n < r (P n) x ∧ r (P (n+1)) x ≤ 2 * r (P n) x := by
    let W := J (P n) (P (n+1))
    have hw : x ∈ W.val := Or.inl (hx n)
    have h : x ∉ G n (P n) (P (n+1)) := by
      simpa only [dif_pos (And.intro (hc _) (hs _)), P] using miss n
    have h₁ := hd (P n) W hn
    have h₂ := hd W (P (n+1)) hn
    simp only [G, Finite.mem_toFinset, mem_union, mem_setOf_eq, not_or] at h
    have a : 2^n*n + d (P n) W n + d W (P (n+1)) n < r (P n) x :=
      lt_of_not_ge fun e => h.1 ⟨hx n, e⟩
    have b : r W x ≤ r (P n) x + d (P n) W (p x) :=
      le_of_not_gt fun e => h.2.1 ⟨hx n, hw, e⟩
    have c : r (P (n+1)) x ≤ r W x + d W (P (n+1)) (p x) :=
      le_of_not_gt fun e => h.2.2 ⟨hw, hx (n+1), e⟩
    omega
  let C := r (P (p x)) x
  have growth (n : ℕ) (hn : p x ≤ n) : r (P n) x ≤ 2^n*C := by
    induction n, hn using Nat.le_induction with
    | base => exact Nat.le_mul_of_pos_left C (by positivity)
    | succ n hn ih =>
      rw [pow_succ', mul_assoc]
      exact (bound n hn).2.trans (Nat.mul_le_mul_left _ ih)
  exact (bound (p x+C) (by omega)).1.not_ge
    ((growth (p x+C) (by omega)).trans (Nat.mul_le_mul_left _ (by omega)))
