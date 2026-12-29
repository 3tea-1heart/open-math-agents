import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @drdedge

/-!
# Exact Frobenius from cyclic character sums

Pass to the fixed field of the specified element. The reciprocal sum over
all prime ideals diverges. Bounded sums for the nontrivial characters of
the relative cyclic Galois group therefore force divergence in each
individual fibre by finite Fourier inversion. Primes of higher residue
degree have summable weights and cannot account for this divergence.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1

open NumberField
open scoped Classical

def H1 : Prop :=
  ∀ (D E : Type) [Field D] [NumberField D] [Field E] [NumberField E]
    [Algebra D E] [IsGalois D E] [IsCyclic Gal(E/D)]
    (a : Ideal (𝓞 D) → Gal(E/D)),
    (∀ P : Ideal (𝓞 D), Prime P → ∃ Q : Ideal (𝓞 E),
        Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 E, a P • x - x ^ P.absNorm ∈ Q) →
    ∀ χ : AddChar (Additive Gal(E/D)) ℂ, χ ≠ 0 →
      ∃ C : ℝ, ∀ n : ℕ,
        ‖∑ P ∈ ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset.filter Prime),
          χ (Additive.ofMul (a P)) * (((P.absNorm : ℝ)⁻¹ : ℝ) : ℂ)‖ ≤ C

def H2 : Prop :=
  ∀ (D : Type) [Field D] [NumberField D] (C : ℝ),
    ∃ n : ℕ, C < ∑ P ∈ ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset.filter Prime),
      (P.absNorm : ℝ)⁻¹

def H3 : Prop :=
  ∀ (G I : Type) [AddCommGroup G] [Finite G] (s : ℕ → Finset I)
    (w : I → ℝ) (a : I → G),
    (∀ C : ℝ, ∃ n : ℕ, C < ∑ i ∈ s n, w i) →
    (∀ χ : AddChar G ℂ, χ ≠ 0 → ∃ C : ℝ, ∀ n : ℕ,
      ‖∑ i ∈ s n, χ (a i) * (w i : ℂ)‖ ≤ C) →
    ∀ g : G, ∀ C : ℝ, ∃ n : ℕ, C < ∑ i ∈ s n with a i = g, w i

def H4 : Prop :=
  ∀ (D E : Type) [Field D] [NumberField D] [Field E] [NumberField E]
    [Algebra D E] [IsGalois D E],
    ∃ a : Ideal (𝓞 D) → Gal(E/D),
      (∀ P : Ideal (𝓞 D), Prime P → ∃ Q : Ideal (𝓞 E),
        Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 E, a P • x - x ^ P.absNorm ∈ Q) ∧
      ∀ g : Gal(E/D),
        (∀ C : ℝ, ∃ n : ℕ,
          C < ∑ P ∈ ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset.filter Prime)
            with a P = g, (P.absNorm : ℝ)⁻¹) →
        ∀ B : ℕ, ∃ p : ℕ, p.Prime ∧ B < p ∧
          ∃ Q : Ideal (𝓞 E), Q.IsMaximal ∧ Q.LiesOver (Ideal.span {(p : ℤ)}) ∧
            ∀ x : 𝓞 E, g • x - x ^ p ∈ Q

theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro hcancel primes fourier liftPrime E _ _ _ σ B
  let C := Subgroup.zpowers σ
  let D := IntermediateField.fixedField C
  let e := IntermediateField.subgroupEquivAlgEquiv C
  let u : C := ⟨σ, Subgroup.mem_zpowers σ⟩
  let g : Gal(E/D) := e u
  have hgen (s : Gal(E/D)) : s ∈ Subgroup.zpowers g := by
    obtain ⟨v, rfl⟩ := e.surjective s
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp v.property
    apply Subgroup.mem_zpowers_iff.mpr
    refine ⟨n, ?_⟩
    change e u ^ n = e v
    rw [← map_zpow]
    exact congrArg e (Subtype.ext hn)
  letI : IsCyclic Gal(E/D) := isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨g, (Subgroup.eq_top_iff' _).mpr hgen⟩
  letI : CommGroup Gal(E/D) := IsCyclic.commGroup
  obtain ⟨a, ha, hlarge⟩ := liftPrime D E
  let S := fun n : ℕ => ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset.filter Prime)
  have h := fourier (Additive Gal(E/D)) (Ideal (𝓞 D)) S
    (fun P => (P.absNorm : ℝ)⁻¹) (fun P => Additive.ofMul (a P))
    (primes D) (hcancel D E a ha) (Additive.ofMul g)
  obtain ⟨p, hp, hB, Q, hQ, hover, hres⟩ := hlarge g h B
  refine ⟨p, hp, hB, Q, hQ, hover, ?_⟩
  intro x
  change σ • x - x ^ Nat.card (ℤ ⧸ Q.under ℤ) ∈ Q
  rw [← Q.over_def (Ideal.span {(p : ℤ)}), Int.card_ideal_quot]
  exact hres x

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
