import OMAStatements.S_mo_258258_c2

namespace OMA.P_mo_258258_c2
open Finset Function

/-- Weighted count of injective words. -/
noncomputable def a {X : Type} [Fintype X] (w : Set X → ℤ) (r : ℕ) : ℤ := by
  classical exact ∑ f : Fin r → X, if Injective f then w (Set.range f) else 0

/-- Weighted count of all words. -/
noncomputable def b {X : Type} [Fintype X] (w : Set X → ℤ) (r : ℕ) : ℤ :=
  ∑ f : Fin r → X, w (Set.range f)

lemma sum_cons {X : Type} [Fintype X] (r : ℕ) (g : (Fin (r + 1) → X) → ℤ) :
    ∑ f, g f = ∑ f : Fin r → X, ∑ x : X, g (Fin.cons x f) := by
  rw [← (Fin.consEquiv (fun _ : Fin (r + 1) => X)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  rfl

lemma b_succ {X : Type} [Fintype X] (w : Set X → ℤ) (r : ℕ) :
    b w (r + 1) = b (fun S => ∑ x, w (insert x S)) r := by
  unfold b
  rw [sum_cons]
  simp only [Fin.range_cons]

lemma a_succ {X : Type} [Fintype X] (w : Set X → ℤ) (r : ℕ) :
    a w (r + 1) = a (fun S => ∑ x, w (insert x S)) r - r * a w r := by
  classical
  unfold a
  rw [sum_cons, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hf : Injective f
  · have h1 : ∑ x : X, (if x ∈ Set.range f then w (insert x (Set.range f)) else 0)
        = r * w (Set.range f) := by
      rw [← Finset.sum_filter]
      have : (Finset.univ.filter fun x => x ∈ Set.range f) = Finset.univ.image f := by
        ext x; simp
      rw [this, Finset.sum_image (fun _ _ _ _ h => hf h)]
      simp
    simp only [Fin.cons_injective_iff, hf, Fin.range_cons, and_true, if_true]
    rw [← h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ Set.range f <;> simp only [hx, not_true, not_false_iff, if_true, if_false] <;>
      ring
  · simp [Fin.cons_injective_iff, hf]

lemma key {X : Type} [Fintype X] (r : ℕ) : ∀ w : Set X → ℤ,
    a w r = ∑ i ∈ range (r + 1), (-1) ^ (r + i) * (r.stirlingFirst i : ℤ) * b w i := by
  induction r with
  | zero =>
    intro w
    simp [a, b, Function.injective_of_subsingleton]
  | succ r ih =>
    intro w
    rw [a_succ, ih, ih, Finset.sum_range_succ' _ (r + 1)]
    simp only [← b_succ, Nat.stirlingFirst_succ_zero, Nat.stirlingFirst_succ_succ]
    have e : ∑ i ∈ range (r + 1), (-1 : ℤ) ^ (r + i) * (r.stirlingFirst i : ℤ) * b w i
        = ∑ i ∈ range (r + 1), (-1 : ℤ) ^ (r + (i + 1)) * (r.stirlingFirst (i + 1) : ℤ) * b w (i + 1)
          + (-1 : ℤ) ^ r * (r.stirlingFirst 0 : ℤ) * b w 0 := by
      rw [Finset.sum_range_succ' _ r, Finset.sum_range_succ _ r,
        Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self r)]
      simp
    have z : (r : ℤ) * (r.stirlingFirst 0 : ℤ) = 0 := by
      cases r <;> simp
    rw [e, mul_add, Finset.mul_sum]
    have z' : (r : ℤ) * ((-1 : ℤ) ^ r * (r.stirlingFirst 0 : ℤ) * b w 0) = 0 := by
      linear_combination (-1 : ℤ) ^ r * b w 0 * z
    rw [z', add_zero, ← Finset.sum_sub_distrib]
    push_cast
    simp only [mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

lemma card_inj (X : Type) [Fintype X] (c : ℕ) :
    Nat.card {f : Fin c → X // Injective f} = (Fintype.card X).descFactorial c := by
  classical
  rw [Nat.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin c) X), Nat.card_eq_fintype_card,
    Fintype.card_embedding_eq, Fintype.card_fin]

lemma a_one (X : Type) [Fintype X] (c : ℕ) :
    a (fun _ : Set X => 1) c = ((Fintype.card X).descFactorial c : ℤ) := by
  classical
  rw [← card_inj, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [a]

lemma desc (n c : ℕ) : (n.descFactorial c : ℤ) =
    ∑ j ∈ range (c + 1), (-1) ^ (c + j) * (c.stirlingFirst j : ℤ) * (n : ℤ) ^ j := by
  have h := key c (fun _ : Set (Fin n) => 1)
  rw [a_one, Fintype.card_fin] at h
  rw [h]
  simp [b]

/-- The columns of the words with letters in the set `S` of rows are distinct. -/
noncomputable def wt (c : ℕ) (S : Set (Fin c → Fin 2)) : ℤ := by
  classical exact if ∀ j k : Fin c, (∀ x ∈ S, x j = x k) → j = k then 1 else 0

lemma wt_range {c r : ℕ} (f : Fin r → Fin c → Fin 2) [Decidable (Injective fun j i => f i j)] :
    wt c (Set.range f) = if Injective (fun j i => f i j) then 1 else 0 := by
  unfold wt
  have h : (∀ j k : Fin c, (∀ x ∈ Set.range f, x j = x k) → j = k) ↔
      Injective (fun j i => f i j) := by
    simp only [Set.forall_mem_range]
    exact ⟨fun H j k e => H j k fun i => congrFun e i, fun H j k e => H (funext e)⟩
  simp only [h]

lemma count_eq (r c : ℕ) : (OMA.S_mo_258258_c2.count r c : ℤ) = a (wt c) r := by
  classical
  unfold OMA.S_mo_258258_c2.count a
  simp only [wt_range]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← ite_and]
  rfl

lemma b_wt (r c : ℕ) : b (wt c) r = ((2 ^ r).descFactorial c : ℤ) := by
  classical
  have h := card_inj (Fin r → Fin 2) c
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  rw [← h, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  unfold b
  simp only [wt_range]
  push_cast
  exact (Equiv.piComm (fun (_ : Fin r) (_ : Fin c) => Fin 2)).sum_comp
    (fun g => if Injective g then (1 : ℤ) else 0)

end OMA.P_mo_258258_c2

open OMA.P_mo_258258_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_258258_c2.main := by
  intro r c
  rw [count_eq, key]
  simp only [b_wt]
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [desc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rw [pow_mul]
    ring
