import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# Relative prime symbols and quadratic splitting

Use the signed reciprocity law only for products of relative symbols on
principal ideals. Extend the symbols multiplicatively and discard the
finite exceptional set. Relative Frobenius agrees with rational Frobenius
at split primes and with its square at inert primes.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Ideal (absNorm span)
open UniqueFactorizationMonoid
open scoped Classical NumberField

def H1 : Prop :=
  ∀ (L : Subfield ℂ) [NumberField L] [IsGalois ℚ L]
    (H : Subgroup (L ≃ₐ[ℚ] L)) [H.Normal] (r : L ≃ₐ[ℚ] L) (χ : H →* ℂ),
    H.index = 2 → r ∉ H →
    (∀ h : H, (∀ z : L, ((h : L ≃ₐ[ℚ] L) z : ℂ) = star (z : ℂ)) →
      χ h * χ (MulAut.conjNormal r h) = -1) →
    let K := IntermediateField.fixedField H
    ∀ B : ℕ, 0 < B →
    ∃ (N : ℕ) (f : Ideal (𝓞 K) → H), 1 < N ∧ 3 ∣ N ∧ B ∣ N ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ N →
        ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})],
        let J := Q.under (𝓞 K)
        ∀ h : H, (∀ x : 𝓞 L, h.val • x - x ^ absNorm J ∈ Q) →
          χ (f J) = χ h) ∧
      ∃ ν : (K →+* ℝ) → Bool, Function.Injective ν ∧
        ∀ a : 𝓞 K, a ≠ 0 → (N : 𝓞 K) ∣ a - 1 →
          ((normalizedFactors (span {a})).map (fun J => χ (f J))).prod =
            if ∃ e : K →+* ℝ, ν e = true ∧ e (a : K) < 0 then -1 else 1

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (G : Type) [Group G] [Finite G]
    (f : Ideal (𝓞 K) → G) (χ : G →* ℂ) (N : ℕ), 1 < N →
    ∃ ψ : Ideal (𝓞 K) →* ℂ,
      (∀ I, ψ I = 0 ↔ ¬ (absNorm I).Coprime N) ∧
      (∃ m : ℕ, 0 < m ∧ ∀ I, ψ I = 0 ∨ ψ I ^ m = 1) ∧
      (∀ a : 𝓞 K, a ≠ 0 → (N : 𝓞 K) ∣ a - 1 →
        ψ (span {a}) = ((normalizedFactors (span {a})).map (fun J => χ (f J))).prod) ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ N →
      ∀ (J : Ideal (𝓞 K)) [J.IsPrime] [J.LiesOver (span {(p : ℤ)})], ψ J = χ (f J)

def H3 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (H : Subgroup (L ≃ₐ[ℚ] L)) [H.Normal] (r : L ≃ₐ[ℚ] L) (χ : H →* ℂ),
    H.index = 2 → r ∉ H →
    let K := IntermediateField.fixedField H
    Module.finrank ℚ K = 2 → ∀ (p : ℕ), p.Prime →
    ∀ ψ : Ideal (𝓞 K) →* ℂ,
      (∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})],
        let J := Q.under (𝓞 K)
        ∀ h : H, (∀ x : 𝓞 L, h.val • x - x ^ absNorm J ∈ Q) →
          ψ J = χ h) →
      ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})],
        Q.inertia (L ≃ₐ[ℚ] L) = ⊥ →
        ∀ σ : L ≃ₐ[ℚ] L, IsArithFrobAt ℤ σ Q →
        let D := span {(p : 𝓞 K)}
        if h : σ ∈ H then
          ∃ A B : Ideal (𝓞 K), A ≠ B ∧ absNorm A = p ∧ absNorm B = p ∧ A*B = D ∧
            ψ A = χ ⟨σ,h⟩ ∧ ψ B = χ (MulAut.conjNormal r (⟨σ,h⟩ : H))
        else D.IsPrime ∧ ∃ k : σ*σ ∈ H, ψ D = χ ⟨σ*σ,k⟩

def H4 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (H : Subgroup (L ≃ₐ[ℚ] L)), H.index = 2 →
    Module.finrank ℚ (IntermediateField.fixedField H) = 2 ∧
    ∃ B : ℕ, 0 < B ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ B →
      ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})],
        Q.inertia (L ≃ₐ[ℚ] L) = ⊥

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro recip extend splitprime exceptional L _ _ H _ r χ hi hr hs F
  letI : NumberField L := NumberField.of_module_finite ℚ L
  let K := IntermediateField.fixedField H
  obtain ⟨hK, B, hB, unram⟩ := exceptional L H hi
  obtain ⟨N, f, hN, h3, hBN, hsym, ν, hinj, hsign⟩ := recip L H r χ hi hr hs B hB
  obtain ⟨ψ, hzero, hord, hprod, hprime⟩ := extend K H f χ N hN
  refine ⟨K, inferInstance, inferInstance, hK, N, ψ, hN, h3, hzero, hord,
    ⟨ν, hinj, fun a ha hd => (hprod a ha hd).trans (hsign a ha hd)⟩, ?_⟩
  intro p hp hpN σ hf
  obtain ⟨P, hm, hmem, hf⟩ := hf
  let Q : Ideal (𝓞 L) := P
  letI hQ : Q.IsPrime := hm.isPrime
  haveI hq : Q.LiesOver (span {(p : ℤ)}) := by
    have hmax : (span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
    have hq' : (Q.under ℤ).IsPrime := inferInstance
    refine ⟨hmax.eq_of_le hq'.ne_top ?_⟩
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_under]
    exact hmem
  have hfrob : IsArithFrobAt ℤ σ Q := by
    have hcard : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
      rw [← Q.over_def (span {(p : ℤ)}),
        Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
    intro x
    obtain ⟨y, hy, he⟩ := hf x
    rw [hcard]
    change σ • x - x ^ p ∈ Q
    have eq : σ • x = (show 𝓞 L from y) := Subtype.ext hy.symm
    rw [eq]
    exact he
  refine splitprime L H r χ hi hr hK p hp ψ ?_ Q
    (unram p hp (fun h => hpN (h.trans hBN)) Q) σ hfrob
  intro T hT ht J h hh
  haveI : J.IsPrime := inferInstanceAs ((T.under (𝓞 K)).IsPrime)
  haveI : J.LiesOver (span {(p : ℤ)}) := Ideal.LiesOver.tower_bot T J _
  exact (hprime p hp hpN J).trans (hsym p hp hpN T h hh)

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
