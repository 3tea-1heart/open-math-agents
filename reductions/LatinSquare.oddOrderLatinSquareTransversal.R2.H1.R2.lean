import OMAReductions.R_LatinSquare_oddOrderLatinSquareTransversal_R2
import Mathlib

-- Reduction LatinSquare.oddOrderLatinSquareTransversal.R2.H1.R2
-- Credit: @TheBeems
-- Use column inclusion-exclusion inside a second sieve on symbols.
-- Symbols outside the target alphabet may occur in intermediate sums.

namespace OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R2_H1_R2

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ) (L : LatinSquare n) (r c : Fin (n-1) → Fin n),
    let N := fun (T : Finset (Fin n)) =>
      ∑ U ∈ (univ : Finset (Fin (n-1))).powerset,
        (-1 : ℤ) ^ (n-1-U.card) *
          ∏ i : Fin (n-1), ((U.filter fun j => L.mat (r i) (c j) ∉ T).card : ℤ)
    ∀ T : Finset (Fin n), (-1 : ℤ) ^ T.card * N T =
      ∑ π : Equiv.Perm (Fin (n-1)), ∏ x ∈ T,
        if ∃ i, L.mat (r i) (c (π i)) = x then (0 : ℤ) else -1

def H2 : Prop :=
  ∀ (n : ℕ), Odd n → ∀ L : LatinSquare n,
    ¬ (∃ a b : ℕ, a < n ∧ b < n ∧ n = a * b ∧
      ∃ (R C S : (Fin a × Fin b) ≃ Fin n) (Q : LatinSquare a)
        (B : Fin a → Fin a → LatinSquare b),
        ∀ i j u v, L.mat (R (i,u)) (C (j,v)) = S (Q.mat i j, (B i j).mat u v)) →
    ∃ (r c : Fin (n-1) → Fin n) (A : Finset (Fin n)),
    Function.Injective r ∧ Function.Injective c ∧ A.card = n-1 ∧
    let N := fun (T : Finset (Fin n)) =>
      ∑ U ∈ (univ : Finset (Fin (n-1))).powerset,
        (-1 : ℤ) ^ (n-1-U.card) *
          ∏ i : Fin (n-1), ((U.filter fun j => L.mat (r i) (c j) ∉ T).card : ℤ)
    (∑ T ∈ A.powerset, (-1 : ℤ) ^ T.card * N T) ≠ 0

theorem main : H1 → H2 → OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R2.H1 := by
  intro count nonzero n ho L hL
  obtain ⟨r, c, A, hr, hc, ha, h⟩ := nonzero n ho L hL
  let f := fun (π : Equiv.Perm (Fin (n-1))) i => L.mat (r i) (c (π i))
  let w := fun (π : Equiv.Perm (Fin (n-1))) (x : Fin n) =>
    if ∃ i, f π i = x then (0 : ℤ) else -1
  let N := fun (T : Finset (Fin n)) =>
    ∑ U ∈ (univ : Finset (Fin (n-1))).powerset,
      (-1 : ℤ) ^ (n-1-U.card) *
        ∏ i : Fin (n-1), ((U.filter fun j => L.mat (r i) (c j) ∉ T).card : ℤ)
  have eq (T : Finset (Fin n)) : (-1 : ℤ) ^ T.card * N T =
      ∑ π : Equiv.Perm (Fin (n-1)), ∏ x ∈ T, w π x := count n L r c T
  change (∑ T ∈ A.powerset, (-1 : ℤ) ^ T.card * N T) ≠ 0 at h
  simp_rw [eq] at h
  rw [sum_comm] at h
  by_contra hn
  apply h
  apply sum_eq_zero
  intro π _
  rw [← Finset.prod_one_add (f := w π)]
  by_cases sub : A ⊆ univ.image (f π)
  · have card : (univ.image (f π)).card = (univ : Finset (Fin (n-1))).card := by
      refine le_antisymm card_image_le ?_
      calc
        (univ : Finset (Fin (n-1))).card = A.card := by rw [card_univ, Fintype.card_fin, ha]
        _ ≤ (univ.image (f π)).card := card_le_card sub
    have inj : Function.Injective (f π) := by
      intro i j hij
      exact (card_image_iff.mp card) (mem_univ i) (mem_univ j) hij
    exact (hn ⟨r, fun i => c (π i), hr, hc.comp π.injective, inj⟩).elim
  · obtain ⟨x, hx, hmiss⟩ := Finset.not_subset.mp sub
    have no : ¬ ∃ i, f π i = x := by
      rintro ⟨i, hi⟩
      exact hmiss (mem_image.mpr ⟨i, mem_univ _, hi⟩)
    exact prod_eq_zero hx (by simp [w, no])

end OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R2_H1_R2
