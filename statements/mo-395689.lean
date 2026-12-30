import Mathlib

namespace OMA.S_mo_395689

open NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors Real

variable {K : Type} [Field K] [NumberField K]

/-- Each supplied unit contracts at every infinite place except possibly its own. -/
def Contracts (u : InfinitePlace K → (𝓞 K)ˣ) : Prop :=
  ∀ w v : InfinitePlace K, v ≠ w → v (u w) < 1

/-- Search region for a generator of an ideal of absolute norm n. -/
def searchBox (u : InfinitePlace K → (𝓞 K)ˣ) (n : ℕ) : Set (𝓞 K) :=
  {x | ∀ v : InfinitePlace K, v x ^ Module.finrank ℚ K ≤
    (n : ℝ) * ∏ w : InfinitePlace K, w (u w) ^ mult w}

/-- The unconditional Minkowski bound on the norm of a representative. -/
noncomputable def normBound (K : Type) [Field K] [NumberField K] : ℝ :=
  (4 / π) ^ nrComplexPlaces K * ((Nat.factorial (Module.finrank ℚ K) : ℝ) /
    (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K * √|discr K|)

def smallPrimes (K : Type) [Field K] [NumberField K] : Set (Ideal (𝓞 K))⁰ :=
  {P | P.val.IsPrime ∧ (Ideal.absNorm P.val : ℝ) ≤ normBound K}

/-- A positive witness consists of two nonzero integral scaling factors. -/
def Scaling (A B : (Ideal (𝓞 K))⁰) : Prop :=
  ∃ a b : 𝓞 K, a ≠ 0 ∧ b ≠ 0 ∧ Ideal.span {a} * A.val = Ideal.span {b} * B.val

/-- Exact certification of a proposed list of ideal representatives.
Only rows indexed by generators S need multiplication witnesses. The negative
tests need only meet each subgroup of prime order away from the identity. -/
theorem main :
    ∀ (K : Type) [Field K] [NumberField K],
      (∃ u : InfinitePlace K → (𝓞 K)ˣ, Contracts u) ∧
      (smallPrimes K).Finite ∧
      ∀ u : InfinitePlace K → (𝓞 K)ˣ, Contracts u →
        (∀ n : ℕ, (searchBox u n).Finite) ∧
        ∀ (G : Type) [Group G] [Finite G] (I : G → (Ideal (𝓞 K))⁰) (S T : Finset G),
          Submonoid.closure (S : Set G) = ⊤ →
          1 ∉ T →
          (∀ g : G, (orderOf g).Prime → ∃ j < orderOf g, g ^ j ∈ T) →
          ((∃ e : G ≃* ClassGroup (𝓞 K), ∀ g, e g = ClassGroup.mk0 (I g)) ↔
            Scaling (I 1) 1 ∧
            (∀ s ∈ S, ∀ g, Scaling (I (s * g)) (I s * I g)) ∧
            (∀ P ∈ smallPrimes K, ∃ g, Scaling P (I g)) ∧
            (∀ t ∈ T, ∀ x ∈ searchBox u (Ideal.absNorm (I t).val),
              Ideal.span {x} ≠ (I t).val)) := by sorry

end OMA.S_mo_395689
