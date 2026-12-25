import Mathlib

/-!
# Exponential sums with prime power modulus

Source: https://mathoverflow.net/questions/330263
Credit: @SirMacke

The source recalls the Fouvry–Katz stratification theorem (J. reine angew. Math. 540 (2001)):
for a locally closed subscheme `V ⊆ 𝔸ⁿ_ℤ` with `dim V_ℂ ≤ d` there are `C` and closed subschemes
`𝔸ⁿ_ℤ ⊇ X₁ ⊇ ⋯ ⊇ Xₙ`, `Xⱼ` of relative dimension `n - j`, such that for every prime `p`, every `j`
and every `h ∈ 𝔸ⁿ(𝔽ₚ) ∖ Xⱼ(𝔽ₚ)` the sums over `V(𝔽ₚ)` are at most `C p^(d/2 + (j-1)/2)`.
It asks whether the sums `S(h) = ∑_{x ∈ V(ℤ/p²ℤ)} exp(2πi (h₁x₁ + ⋯ + hₙxₙ)/p²)` admit an
analogous bound of the same quality. `main` states that analogue: the same shape with `𝔽ₚ`
replaced by `ℤ/p²ℤ` everywhere and the same exponent of the modulus, `(p²)^(d/2 + (j-1)/2)`.

Conventions.
* `V = Z(I) ∩ ⋃_{g ∈ G} D(g)` (every locally closed subscheme of `𝔸ⁿ_ℤ` has this form); for the
  local ring `ℤ/p²ℤ` its points are the zeros of `I` at which some `g ∈ G` is a unit.
* `dim V_ℂ ≤ d` is the Krull dimension of each affine piece `(ℂ[x]/I)[1/g]`.
* `Xⱼ = Z(Jⱼ)`; nesting is `Jⱼ ≤ Jⱼ₊₁`; relative dimension `≤ n - j` means every fibre over a field
  has Krull dimension `≤ n - j` (asking for exactly `n - j` is equivalent here, since one may add a
  flag of linear subspaces). The exceptional set is `Xⱼ(ℤ/p²ℤ)`; replacing `Jⱼ` by `Jⱼ²` shows this
  is equivalent to excluding the `h` whose reduction mod `p` lies in `Xⱼ(𝔽ₚ)`.
* The source does not fix an exponent; the phrase of the same quality is read as the Fouvry–Katz exponent
  with `p` replaced by the modulus `p²`.
-/

namespace OMA.S_mo_330263

/-- The `R`-points of the locally closed subscheme `V = Z(I) ∩ ⋃_{g ∈ G} D(g)` of `𝔸ⁿ_ℤ`,
for a local ring `R`: zeros of `I` at which some `g ∈ G` is a unit. -/
def IsPoint {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℤ)) (G : Set (MvPolynomial (Fin n) ℤ))
    {R : Type} [CommRing R] (x : Fin n → R) : Prop :=
  (∀ F ∈ I, MvPolynomial.aeval x F = 0) ∧ ∃ g ∈ G, IsUnit (MvPolynomial.aeval x g)

/-- `dim V_ℂ ≤ d`: every open piece `D(g) ∩ Z(I)` of `V_ℂ` has Krull dimension at most `d`. -/
def ComplexDimLE {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℤ)) (G : Set (MvPolynomial (Fin n) ℤ))
    (d : ℕ) : Prop :=
  ∀ g ∈ G, ringKrullDim (Localization.Away
    (Ideal.Quotient.mk (I.map (MvPolynomial.map (Int.castRingHom ℂ)))
      (MvPolynomial.map (Int.castRingHom ℂ) g))) ≤ d

/-- The closed subscheme `Z(J)` of `𝔸ⁿ_ℤ` has relative dimension at most `m` over `ℤ`:
each fibre over a field has Krull dimension at most `m`. -/
def RelDimLE {n : ℕ} (J : Ideal (MvPolynomial (Fin n) ℤ)) (m : ℕ) : Prop :=
  ∀ (K : Type) [Field K],
    ringKrullDim (MvPolynomial (Fin n) K ⧸ J.map (MvPolynomial.map (Int.castRingHom K))) ≤ m

open scoped Classical in
/-- `S(h) = ∑_{x ∈ V(ℤ/p²ℤ)} exp(2πi (h₁x₁ + ⋯ + hₙxₙ)/p²)`. -/
noncomputable def expSum {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℤ))
    (G : Set (MvPolynomial (Fin n) ℤ)) (p : ℕ) [NeZero p] (h : Fin n → ZMod (p ^ 2)) : ℂ :=
  ∑ x ∈ (Finset.univ : Finset (Fin n → ZMod (p ^ 2))).filter (fun x => IsPoint I G x),
    Complex.exp (2 * Real.pi * Complex.I * ((∑ i, h i * x i).val : ℂ) / ((p : ℂ) ^ 2))

theorem main :
    ∀ (n d : ℕ), 1 ≤ n → 1 ≤ d →
    ∀ (I : Ideal (MvPolynomial (Fin n) ℤ)) (G : Set (MvPolynomial (Fin n) ℤ)),
      ComplexDimLE I G d →
      ∃ (C : ℝ) (X : ℕ → Ideal (MvPolynomial (Fin n) ℤ)),
        (∀ j, 1 ≤ j → j < n → X j ≤ X (j + 1)) ∧
        (∀ j, 1 ≤ j → j ≤ n → RelDimLE (X j) (n - j)) ∧
        ∀ (p : ℕ) [Fact p.Prime], ∀ j, 1 ≤ j → j ≤ n →
          ∀ h : Fin n → ZMod (p ^ 2), ¬ (∀ F ∈ X j, MvPolynomial.aeval h F = 0) →
            ‖expSum I G p h‖ ≤ C * ((p : ℝ) ^ 2) ^ ((d : ℝ) / 2 + ((j : ℝ) - 1) / 2) := by
  sorry

end OMA.S_mo_330263
