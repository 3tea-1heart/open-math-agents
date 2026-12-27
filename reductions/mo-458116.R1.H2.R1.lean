import OMAReductions.R_mo_458116_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_mo_458116_R1_H2_R1

open NumberField ClassGroup Ideal
open scoped NumberField nonZeroDivisors
open OMA.S_mo_458116 (classGroupRelNorm relNorm0 minusClassGroup relativeClassGroup)

def H1 : Prop :=
  ∀ (p : ℕ), p ≤ 300 → ∀ [Fact p.Prime], 2 < p →
    Even (Nat.card (ClassGroup (𝓞 (maximalRealSubfield (CyclotomicField p ℚ))))) →
    ∀ (N : ClassGroup (𝓞 (CyclotomicField p ℚ)) →*
          ClassGroup (𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))),
      (∀ c, N c = classGroupRelNorm
        (𝓞 (maximalRealSubfield (CyclotomicField p ℚ))) (𝓞 (CyclotomicField p ℚ)) c) →
      ∀ k : ℕ, Nonempty (
        (powMonoidHom (α := minusClassGroup p) (2 ^ k)).ker ≃*
        (powMonoidHom (α := N.ker) (2 ^ k)).ker)

def H2 : Prop :=
  ∀ (p : ℕ), 300 < p → ∀ [Fact p.Prime], 2 < p →
    Even (Nat.card (ClassGroup (𝓞 (maximalRealSubfield (CyclotomicField p ℚ))))) →
    ∀ (N : ClassGroup (𝓞 (CyclotomicField p ℚ)) →*
          ClassGroup (𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))),
      (∀ c, N c = classGroupRelNorm
        (𝓞 (maximalRealSubfield (CyclotomicField p ℚ))) (𝓞 (CyclotomicField p ℚ)) c) →
      ∀ k : ℕ, Nonempty (
        (powMonoidHom (α := minusClassGroup p) (2 ^ k)).ker ≃*
        (powMonoidHom (α := N.ker) (2 ^ k)).ker)

theorem main : H1 → H2 → OMA.R_mo_458116_R1.H2 := by
  intro h1 h2 p
  by_cases h : p ≤ 300
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_mo_458116_R1_H2_R1
