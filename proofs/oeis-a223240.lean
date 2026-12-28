import OMAStatements.S_oeis_a223240

namespace OMAA223240Helpers
open OMA.S_oeis_a223240 Finset
abbrev R := Fin 1 → Fin 7

instance : DecidableRel edge := fun u v => by unfold edge; infer_instance
abbrev Edge (u v : R) := edge (u 0) (v 0)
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

theorem edge_symm : ∀ u v : Fin 7, edge u v → edge v u := by decide

theorem good_iff (n : ℕ) (x : Fin (n + 1) → R) : Good x ↔ Walk x := by
  constructor
  · intro h i
    have := h (i.castSucc, 0) (i.succ, 0)
      (Or.inr ⟨rfl, Or.inr (by simp only [Fin.val_castSucc, Fin.val_succ])⟩)
    exact this
  · rintro hc p q hpq
    have hp2 : p.2 = 0 := Subsingleton.elim _ _
    have hq2 : q.2 = 0 := Subsingleton.elim _ _
    rcases hpq with ⟨-, h | h⟩ | ⟨-, h | h⟩
    · rw [hp2, hq2] at h; simp at h
    · rw [hp2, hq2] at h; simp at h
    · have hlt : (q.1 : ℕ) < n := by have := p.1.isLt; omega
      have e1 : (⟨q.1, hlt⟩ : Fin n).castSucc = q.1 := Fin.ext rfl
      have e2 : (⟨q.1, hlt⟩ : Fin n).succ = p.1 := Fin.ext (by simp; omega)
      have := hc ⟨q.1, hlt⟩
      simp only [Edge, e1, e2] at this
      rw [hp2, hq2]
      exact edge_symm _ _ this
    · have hlt : (p.1 : ℕ) < n := by have := q.1.isLt; omega
      have e1 : (⟨p.1, hlt⟩ : Fin n).castSucc = p.1 := Fin.ext rfl
      have e2 : (⟨p.1, hlt⟩ : Fin n).succ = q.1 := Fin.ext (by simp; omega)
      have := hc ⟨p.1, hlt⟩
      simp only [Edge, e1, e2] at this
      rw [hp2, hq2]
      exact this

lemma start (n : ℕ) : a (n+1) = count n (fun _ => 1) := by
  have e : {x : Fin (n+1) → R // Good x} ≃ {x : Fin (n+1) → R // Walk x} :=
    (Equiv.refl _).subtypeEquiv (good_iff n)
  unfold a count
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

-- Weights after successively prepending columns.
def tab : ℕ → R → ℕ
  | 0 => fun _ => 1
  | i+1 => push (tab i)

lemma tally (i n : ℕ) : a (n+1+i) = count n (tab i) := by
  induction i generalizing n with
  | zero => exact start n
  | succ i ih =>
    rw [show n+1+i.succ = n+1+1+i by omega, ih, count_succ, tab]

lemma small (i : ℕ) : a (1+i) = ∑ r, tab i r := by
  have h := tally i 0

  rw [h, count, ← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp only [Walk, IsEmpty.forall_iff, if_true, Equiv.funUnique_symm_apply]
  rfl

lemma rel : ∀ r : R, tab 2 r = tab 1 r + 6 * tab 0 r := by decide +kernel

lemma a_rec (n : ℕ) : a (n+3) = a (n+2) + 6 * a (n+1) := by
  rw [tally 2 n, tally 1 n, tally 0 n]
  simp only [count, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  split_ifs
  · exact rel _
  · simp

lemma a_one : a 1 = 7 := (small 0).trans (by decide +kernel)
lemma a_two : a 2 = 18 := (small 1).trans (by decide +kernel)

theorem closed (k : ℕ) : (a (k + 1) : ℚ) = (64 * 3 ^ (k + 1) - 9 * (-2) ^ (k + 1)) / 30 ∧
    (a (k + 2) : ℚ) = (64 * 3 ^ (k + 2) - 9 * (-2) ^ (k + 2)) / 30 := by
  induction k with
  | zero => refine ⟨?_, ?_⟩ <;> norm_num [a_one, a_two]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have h : ((a (k + 3) : ℕ) : ℚ) = ((a (k + 2) + 6 * a (k + 1) : ℕ) : ℚ) := by rw [a_rec]
    push_cast at h
    rw [show k + 1 + 2 = k + 3 from rfl, h, ih.1, ih.2]
    ring

end OMAA223240Helpers

open OMA.S_oeis_a223240 OMAA223240Helpers

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a223240.main := by
  refine ⟨fun n hn => ?_, ?_, fun n hn => ?_⟩
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact a_rec k
  · rw [G, eq_mul_inv_iff_mul_eq (by simp)]
    ext (_|_|_|n) <;>
      simp [a_one,a_two,mul_add,mul_sub,← mul_assoc,coeff_succ_mul_X,coeff_X,
        coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> try norm_num
    have h := a_rec n
    qify at h
    linear_combination h
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact (closed k).1
