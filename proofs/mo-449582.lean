import OMAStatements.S_mo_449582

/-!
Proof of `mo-449582`: Frobenius non-degeneracy, associativity invariance, and genus-`g`
partition function recursion for `A_n = (Nat → Int)`.
-/

namespace OMA.P_mo_449582

open OMA.S_mo_449582

private lemma sumInt_single_eq (f : Nat → Int) (i : Nat) :
    ∀ n : Nat,
      (n ≤ i → sumInt (fun j => f j * (if j = i then 1 else 0)) n = 0) ∧
      (i < n → sumInt (fun j => f j * (if j = i then 1 else 0)) n = f i) := by
  intro n
  induction n with
  | zero =>
    constructor
    · intro _; rfl
    · intro h; omega
  | succ n ih =>
    constructor
    · intro hle
      simp only [sumInt]
      have hne : n ≠ i := by omega
      rw [ih.1 (by omega), if_neg hne, Int.mul_zero, Int.add_zero]
    · intro hlt
      simp only [sumInt]
      by_cases heq : n = i
      · subst heq
        rw [ih.1 (Nat.le_refl n), if_pos rfl, Int.mul_one, Int.zero_add]
      · rw [ih.2 (by omega), if_neg heq, Int.mul_zero, Int.add_zero]

private lemma sumInt_congr (f g : Nat → Int) :
    ∀ n : Nat, (∀ i, f i = g i) → sumInt f n = sumInt g n := by
  intro n h
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumInt, ih, h n]

end OMA.P_mo_449582

theorem OMA.solution : type_of% @OMA.S_mo_449582.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n f h i hi
    have h0 := h (fun j => if j = i then 1 else 0)
    rw [(OMA.P_mo_449582.sumInt_single_eq f i n).2 hi] at h0
    exact h0
  · intro n f g k
    exact OMA.P_mo_449582.sumInt_congr _ _ n fun i => Int.mul_assoc (f i) (g i) (k i)
  · intro Z h hrec
    have hclosed : ∀ g : Nat, Z g = h ^ g * Z 0 := by
      intro g
      induction g with
      | zero => simp [Int.pow_zero]
      | succ g ih =>
        rw [hrec g, ih, Int.pow_succ]
        rw [← Int.mul_assoc, Int.mul_comm h (h ^ g)]
    refine ⟨hclosed, ?_⟩
    intro g₁ g₂
    rw [hclosed (g₁ + g₂), hclosed g₁, hclosed g₂, Int.pow_add]
    rw [Int.mul_assoc (h ^ g₁) (h ^ g₂) (Z 0), Int.mul_assoc (h ^ g₁) (h ^ g₂ * Z 0) (Z 0)]
    rw [Int.mul_comm (h ^ g₂ * Z 0) (Z 0), Int.mul_assoc (h ^ g₁) (Z 0) (h ^ g₂ * Z 0)]
