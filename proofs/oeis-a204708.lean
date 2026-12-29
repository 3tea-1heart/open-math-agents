import OMAStatements.S_oeis_a204708
-- Credit: @LordMike. Shortened from the proof by @ivillar.

namespace OMAA204708Helpers
open OMA.S_oeis_a204708 Finset
abbrev R := Fin 4 → Fin 2
instance (k : ℕ) (u v : R) : Decidable (BlockP k u v) := by unfold BlockP; infer_instance
abbrev Edge (u v : R) := BlockP 1 u v
abbrev Walk {n : ℕ} (x : Fin (n+1) → R) : Prop := ∀ i : Fin n, Edge (x i.castSucc) (x i.succ)

-- Count walks with a weight at the first column.
def count (n : ℕ) (f : R → ℕ) :=
  ∑ x : Fin (n+1) → R, if Walk x then f (x 0) else 0

def push (f : R → ℕ) (v : R) := ∑ u, if Edge u v then f u else 0

lemma count_succ (n : ℕ) (f : R → ℕ) : count (n+1) f = count n (push f) := by
  unfold count
  rw [← (Fin.consEquiv (fun _ : Fin (n+2) => R)).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  unfold push
  change (∑ r : R, if Walk (Fin.cons r x : Fin (n+2) → R) then f r else 0) = _
  have e (r : R) : Walk (Fin.cons r x : Fin (n+2) → R) ↔ Edge r (x 0) ∧ Walk x := by
    simp only [Walk, Fin.forall_fin_succ (n := n), Fin.cons_zero, Fin.castSucc_zero,
      ← Fin.succ_castSucc, Fin.cons_succ]
  by_cases h : Walk x
  · simp only [e, iff_true_intro h, and_true, if_true]
  · simp only [e, h, and_false, if_false, sum_const_zero]

theorem C2 (m : ℕ) : Nat.card {x : Fin (m + 2) → Fin 4 → Fin 2 // ∀ i : Fin (m + 1), BlockP 2 (x i.castSucc) (x i.succ)} = 1 := by
  have k : ∀ u v : Fin 4 → Fin 2, BlockP 2 u v → u = 1 ∧ v = 1 := by decide +kernel
  have e : ∀ x : Fin (m + 2) → Fin 4 → Fin 2, (∀ i : Fin (m + 1), BlockP 2 (x i.castSucc) (x i.succ)) → ∀ i, x i = 1 := fun x h i => by
    induction i using Fin.lastCases with
    | last => exact (k _ _ (h (Fin.last m))).2
    | cast j => exact (k _ _ (h j)).1
  exact Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Subtype.ext (funext fun i => (e _ a.2 i).trans (e _ b.2 i).symm)⟩, ⟨⟨fun _ => 1, fun _ _ => rfl⟩⟩⟩

theorem perm_le : ∀ p q r s : Fin 2, perm p q r s ≤ 2 := by decide

theorem good_iff (m : ℕ) (x : Fin (m + 2) → Fin 4 → Fin 2) :
    Good x ↔ (∀ i : Fin (m + 1), BlockP 1 (x i.castSucc) (x i.succ)) ∨
      (∀ i : Fin (m + 1), BlockP 2 (x i.castSucc) (x i.succ)) := by
  constructor
  · rintro ⟨k, hk, h⟩
    have h0 := h 0 0
    have hle := perm_le (x (0 : Fin (m + 1)).castSucc (0 : Fin 3).castSucc)
      (x (0 : Fin (m + 1)).castSucc (0 : Fin 3).succ) (x (0 : Fin (m + 1)).succ (0 : Fin 3).castSucc)
      (x (0 : Fin (m + 1)).succ (0 : Fin 3).succ)
    rw [h0] at hle
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨1, one_ne_zero, h⟩
    · exact ⟨2, two_ne_zero, h⟩

theorem a_eq (m : ℕ) : a (m+1) = count (m+1) (fun _ => 1) + 1 := by
  unfold a
  rw [Nat.card_congr (Equiv.subtypeEquivRight (good_iff m)), Nat.card_eq_fintype_card,
    Fintype.card_subtype_or_disjoint]
  · rw [← Nat.card_eq_fintype_card (α := {x : Fin (m+2) → R //
        ∀ i : Fin (m+1), BlockP 2 (x i.castSucc) (x i.succ)}),C2,Fintype.card_subtype]
    unfold count
    rw [← card_filter]
  · rw [Pi.disjoint_iff]
    intro x
    simp only [Prop.disjoint_iff]
    rintro ⟨h1, h2⟩
    have := (h1 0 0).symm.trans (h2 0 0)
    omega

-- Weights after successively prepending columns.
def tab : ℕ → R → ℕ
  | 0 => fun _ => 1
  | i+1 => push (tab i)


lemma tally (i m : ℕ) : a (m+i+1) = count (m+1) (tab i) + 1 := by
  induction i generalizing m with
  | zero => exact a_eq m
  | succ i ih => rw [show m+i.succ+1=m+1+i+1 by omega,ih,count_succ,tab]

lemma small (i : ℕ) : a (i+1) = (∑ r, tab (i+1) r) + 1 := by
  have h := tally i 0
  rw [Nat.zero_add] at h
  rw [h,count_succ,count,← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp only [Walk, IsEmpty.forall_iff, if_true, Equiv.funUnique_symm_apply]
  rfl

lemma rel : ∀ r, tab 3 r = 2*tab 2 r + 4*tab 1 r := by decide +kernel

lemma a_rec2 (m : ℕ) : a (m+3) + 5 = 2*a (m+2) + 4*a (m+1) := by
  have h : count (m+1) (tab 2) = 2 * count (m+1) (tab 1) + 4 * count (m+1) (tab 0) := by
    rw [count_succ, count_succ, count_succ]
    simp only [count, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl (fun _ _ => ?_)
    split_ifs
    · exact rel _
    · simp
  rw [tally 2 m,tally 1 m,show a (m+1) = _ from tally 0 m]
  omega

lemma recA (m : ℕ) : (a (m+4) : ℤ) = 3*a (m+3) + 2*a (m+2) - 4*a (m+1) := by
  have h := a_rec2 (m+1)
  have g := a_rec2 m
  simp [Nat.add_assoc] at h
  omega

lemma a1 : a 1 = 25 := (small 0).trans (by decide +kernel)
lemma a2 : a 2 = 81 := (small 1).trans (by decide +kernel)
lemma a3 : a 3 = 257 := (small 2).trans (by decide +kernel)

theorem closedT (k : ℕ) :
    5 * ((a (k + 1) : ℝ) - 1) = (20 - 8 * Real.sqrt 5) * (1 - Real.sqrt 5) ^ (k + 1) +
      4 * (1 + Real.sqrt 5) ^ (k + 1) * (5 + 2 * Real.sqrt 5) ∧
    5 * ((a (k + 2) : ℝ) - 1) = (20 - 8 * Real.sqrt 5) * (1 - Real.sqrt 5) ^ (k + 2) +
      4 * (1 + Real.sqrt 5) ^ (k + 2) * (5 + 2 * Real.sqrt 5) := by
  have hs : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have r1 : (1 + Real.sqrt 5) ^ 2 = 2 * (1 + Real.sqrt 5) + 4 := by linear_combination hs
  have r2 : (1 - Real.sqrt 5) ^ 2 = 2 * (1 - Real.sqrt 5) + 4 := by linear_combination hs
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [a1]; push_cast; linear_combination (-16 : ℝ) * hs
    · rw [a2]; push_cast; linear_combination (-72 : ℝ) * hs
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have h : ((a (k + 3) : ℕ) : ℝ) + 5 = 2 * a (k + 2) + 4 * a (k + 1) := by exact_mod_cast a_rec2 k
    have e : (a (k + 1 + 2) : ℝ) = 2 * a (k + 2) + 4 * a (k + 1) - 5 := by
      show (a (k + 3) : ℝ) = _
      linarith
    rw [e]
    obtain ⟨h1, h2⟩ := ih
    linear_combination (2 : ℝ) * h2 + (4 : ℝ) * h1 -
      (20 - 8 * Real.sqrt 5) * (1 - Real.sqrt 5) ^ (k + 1) * r2 -
      4 * (1 + Real.sqrt 5) ^ (k + 1) * (5 + 2 * Real.sqrt 5) * r1

end OMAA204708Helpers

open OMA.S_oeis_a204708 OMAA204708Helpers

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a204708.main := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|_|_|_|k) h <;> try omega
    simpa using recA k
  · rw [G,eq_mul_inv_iff_mul_eq (by simp)]
    ext (_|_|_|_|m) <;>
      simp [a1,a2,a3,pow_succ,mul_add,mul_sub,sub_mul,← mul_assoc,coeff_succ_mul_X,
        coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> try norm_num
    have h := recA m
    qify at h
    linear_combination h
  · intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
    linear_combination (1 / 5 : ℝ) * (closedT k).1
