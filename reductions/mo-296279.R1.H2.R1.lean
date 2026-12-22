import OMAReductions.R_mo_296279_R1

/-!
# Reduction of mo-296279.R1.H2 to Strictly Non-Constant Backward Orbits

Along any compatible backward orbit `∀ i, f (a (i + 1)) = a i` of a `k`-algebra endomorphism `f`,
one has `(⇑f)^[i] (a i) = a 0` for all `i : ℕ`; hence if `a i ∈ Set.range C` for any `i`, then
`a 0 ∈ Set.range C` immediately.
-/

namespace OMA.R_mo_296279_R1_H2_R1

open MvPolynomial OMA.S_mo_296279

/-- Iterated forward identity `(⇑f)^[i] (a i) = a 0` and closure of `a 0 ∈ range C` from any constant orbit term. -/
def H1 : Prop :=
  ∀ {k : Type} [Field k] (f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k)
    (a : ℕ → MvPolynomial (Fin 3) k),
    (∀ i : ℕ, f (a (i + 1)) = a i) →
    (∀ i : ℕ, (⇑f)^[i] (a i) = a 0) ∧
      ((∃ i : ℕ, a i ∈ Set.range (C : k → MvPolynomial (Fin 3) k)) →
        a 0 ∈ Set.range (C : k → MvPolynomial (Fin 3) k))

/-- Three-dimensional Keller backward-orbit conjecture restricted to orbits avoiding constants at every depth. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k],
    JacobianConjecture k 2 →
      ∀ (f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k),
        HasInvertibleJacobian f → Function.Injective f → ¬ Function.Surjective f →
          ∀ a : ℕ → MvPolynomial (Fin 3) k,
            (∀ i : ℕ, f (a (i + 1)) = a i) →
            (∀ i : ℕ, (⇑f)^[i] (a i) = a 0) →
            (∀ i : ℕ, a i ∉ Set.range (C : k → MvPolynomial (Fin 3) k)) →
            False

theorem main : H1 → H2 → OMA.R_mo_296279_R1.H2 := by
  intro h1 h2 k _ _ hplane f hj hinj hnsurj a hcompat
  obtain ⟨hiter, hconst⟩ := h1 f a hcompat
  by_cases hex : ∃ i : ℕ, a i ∈ Set.range (C : k → MvPolynomial (Fin 3) k)
  · exact hconst hex
  · push_neg at hex
    exact (h2 k hplane f hj hinj hnsurj a hcompat hiter hex).elim

end OMA.R_mo_296279_R1_H2_R1
