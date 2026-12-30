-- corrects: arxiv-2509.20144
import Mathlib

/-!
# The finite-level criterion for the Hilbert 90 property in the totally real case (Conjecture 5.4)

**Correction (second reading).** The previous version stated the Gross–Kuz'min conjecture for all
number fields and all primes. The question is Conjecture 5.4 of the paper: for a totally real
number field `K`, the paper's criterion (Theorem B: `τ^𝔭` is surjective for some place `𝔭` above
`p`) holds for all but finitely many primes `p`. This version states it, with new definitions built
on Mathlib's number fields and completions in place of the factor model of the old version.

Source: Julian Feuerpfeil, *A Hilbert 90 Property for S-Class Groups and Applications to the
Gross–Kuz'min Conjecture*, https://arxiv.org/abs/2509.20144v3, Theorem B and Conjecture 5.4: "Let `K`
be a totally real number field. There are at most finitely many primes `p`, unramified in `K/ℚ` for
which the map `τ^𝔭` is not surjective for all `𝔭` above `p`."

Notes.
* For a place `𝔭` above `p`, `τ^𝔭 : E^𝔭 → ⨁_{𝔮 ∣ p, 𝔮 ≠ 𝔭} U_𝔮 / U_𝔮^p` sends `α` to its classes,
  where `E^𝔭` is the group of `α ∈ K^×` with `v(α) = 0` for every finite `v ≠ 𝔭`, and `U_𝔮` is the
  unit group of the completion `K_𝔮`.
* "Not surjective for all `𝔭`" is read as "for every `𝔭`, not surjective", the failure of the
  criterion of Theorem B, which asks for one `𝔭`. The abstract ("this criterion is satisfied for all
  but finitely many primes") and Theorem 5.3 ("the conditions of Theorem B are not satisfied") fix
  this reading.
* If only one place lies above `p`, the target of `τ^𝔭` is trivial and the criterion holds. So `K = ℚ`
  is an easy case; for `K` real quadratic and `p` split it is a condition of Wieferich type.
* `p` is unramified in `K` when no `𝔮` above `p` has `p ∈ 𝔮²`. Only finitely many primes ramify.
* `K : Type` loses nothing, since number fields are countable.
-/

namespace OMA.S_arxiv_2509_20144_c2

open NumberField IsDedekindDomain

/-- The finite place `v` of `K` lies above `p`. -/
def LiesAbove {K : Type} [Field K] (p : ℕ) (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  (p : 𝓞 K) ∈ v.asIdeal

/-- `p` is unramified in `K/ℚ`. -/
def IsUnramifiedIn (K : Type) [Field K] (p : ℕ) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K), LiesAbove p v → (p : 𝓞 K) ∉ v.asIdeal ^ 2

/-- The map `τ^P` is surjective: any choice of local units `u v` at the places `v ≠ P` above `p`
agrees, up to `p`-th powers of local units, with one `x ∈ K^×` that is a unit at every finite place
other than `P`. -/
def TauSurjective {K : Type} [Field K] [NumberField K] (p : ℕ)
    (P : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ u : (v : HeightOneSpectrum (𝓞 K)) → v.adicCompletion K,
    (∀ v, Valued.v (u v) = 1) →
    ∃ x : K, x ≠ 0 ∧ (∀ v : HeightOneSpectrum (𝓞 K), v ≠ P → v.valuation K x = 1) ∧
      ∀ v : HeightOneSpectrum (𝓞 K), LiesAbove p v → v ≠ P →
        ∃ w : v.adicCompletion K, Valued.v w = 1 ∧
          algebraMap K (v.adicCompletion K) x = u v * w ^ p

/-- Conjecture 5.4: for a totally real number field, only finitely many unramified primes `p` fail
the criterion that `τ^P` is surjective for some place `P` above `p`. -/
theorem main :
    ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K],
      {p : ℕ | p.Prime ∧ IsUnramifiedIn K p ∧
        ∀ P : HeightOneSpectrum (𝓞 K), LiesAbove p P → ¬ TauSurjective p P}.Finite := by
  sorry

end OMA.S_arxiv_2509_20144_c2
