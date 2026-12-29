import OMAStatements.S_surjective_ca_dense_periodic

/-!
Reduction of `surjective-ca-dense-periodic` handling the injective, unary-alphabet, and
radius-zero cases directly:
- `H1`: (a) Every injective 1D cellular automaton over a finite alphabet has dense temporally
  periodic points (via finite spatially periodic configurations); (b) every surjective map with
  `n = 1` or radius `0` is automatically injective.
- `H2`: the remaining open case: `n ≥ 2`, radius `r ≥ 1`, surjective, and non-injective.
-/

namespace OMA.R_surjective_ca_dense_periodic_R1

open OMA.S_surjective_ca_dense_periodic

def H1 : Prop :=
  (∀ (n : ℕ) (F : (Int → Fin n) → (Int → Fin n)), 0 < n → IsCA F → Function.Injective F →
    ∀ (x : Int → Fin n) (m : ℕ), ∃ (y : Int → Fin n) (p : ℕ), 0 < p ∧ F^[p] y = y ∧
      ∀ i : Int, i.natAbs ≤ m → y i = x i) ∧
  (∀ (n : ℕ) (F : (Int → Fin n) → (Int → Fin n)), 0 < n → Function.Surjective F →
    (n = 1 ∨ ∃ f : (Fin 1 → Fin n) → Fin n, ∀ x i, F x i = f (fun _ => x i)) →
    Function.Injective F)

def H2 : Prop :=
  ∀ (n : ℕ) (F : (Int → Fin n) → (Int → Fin n)), 2 ≤ n →
    (∃ (r : ℕ) (f : (Fin (2 * r + 1) → Fin n) → Fin n), 1 ≤ r ∧
      ∀ x i, F x i = f (fun j => x (i - r + j))) →
    Function.Surjective F → ¬ Function.Injective F →
    ∀ (x : Int → Fin n) (m : ℕ), ∃ (y : Int → Fin n) (p : ℕ), 0 < p ∧ F^[p] y = y ∧
      ∀ i : Int, i.natAbs ≤ m → y i = x i

theorem main : H1 → H2 → type_of% @OMA.S_surjective_ca_dense_periodic.main := by
  rintro ⟨hinj_per, htrivial_inj⟩ h2 n F hn hca hsurj x m
  by_cases hinj : Function.Injective F
  · exact hinj_per n F hn hca hinj x m
  · have hn2 : 2 ≤ n := by
      by_contra hlt
      have hn1 : n = 1 := by omega
      exact hinj (htrivial_inj n F hn hsurj (Or.inl hn1))
    obtain ⟨r, f, hf⟩ := hca
    have hr1 : 1 ≤ r := by
      by_contra hlt
      have hr0 : r = 0 := by omega
      subst hr0
      refine hinj (htrivial_inj n F hn hsurj (Or.inr ⟨f, fun z i => ?_⟩))
      rw [hf z i]
      congr 1
      funext j
      have hj : (j : ℕ) = 0 := by omega
      simp [hj]
    exact h2 n F hn2 ⟨r, f, hr1, hf⟩ hsurj hinj x m

end OMA.R_surjective_ca_dense_periodic_R1
