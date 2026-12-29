import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# Separating quadratic reciprocity data from the trace and determinant

A signed ideal character with the correct prime symbols suffices. Use cyclic
Frobenius density for the split prime distinguishing the two characters.
The determinant fixes the signs at infinity and the central character.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Ideal (absNorm span)
open scoped Classical NumberField

def H1 : Prop :=
  ∀ (L : Subfield ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (H : Subgroup (L ≃ₐ[ℚ] L)) [H.Normal] (r : L ≃ₐ[ℚ] L) (χ : H →* ℂ),
    H.index = 2 → r ∉ H →
    (∀ h : H, (∀ z : L, ((h : L ≃ₐ[ℚ] L) z : ℂ) = star (z : ℂ)) →
      χ h * χ (MulAut.conjNormal r h) = -1) →
    let F := fun (p : ℕ) (σ : L ≃ₐ[ℚ] L) =>
      ∃ P : Ideal (integralClosure ℤ L), P.IsMaximal ∧ ((p : ℤ) : integralClosure ℤ L) ∈ P ∧
        ∀ x : integralClosure ℤ L,
          ∃ y : integralClosure ℤ L, (y : L) = σ (x : L) ∧ y - x ^ p ∈ P
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), Module.finrank ℚ K = 2 ∧
    ∃ (N : ℕ) (ψ : Ideal (𝓞 K) →* ℂ),
      1 < N ∧ 3 ∣ N ∧
      (∀ I, ψ I = 0 ↔ ¬ (absNorm I).Coprime N) ∧
      (∃ m : ℕ, 0 < m ∧ ∀ I, ψ I = 0 ∨ ψ I ^ m = 1) ∧
      (∃ ν : (K →+* ℝ) → Bool, Function.Injective ν ∧
        ∀ a : 𝓞 K, a ≠ 0 → (N : 𝓞 K) ∣ a - 1 →
          ψ (span {a}) = if ∃ e : K →+* ℝ, ν e = true ∧ e (a : K) < 0 then -1 else 1) ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ σ : L ≃ₐ[ℚ] L, F p σ →
        let D := span {(p : 𝓞 K)}
        if h : σ ∈ H then
          ∃ A B : Ideal (𝓞 K), A ≠ B ∧ absNorm A = p ∧ absNorm B = p ∧ A*B = D ∧
            ψ A = χ ⟨σ,h⟩ ∧ ψ B = χ (MulAut.conjNormal r (⟨σ,h⟩ : H))
        else D.IsPrime ∧ ∃ k : σ*σ ∈ H, ψ D = χ ⟨σ*σ,k⟩

def H2 : Prop :=
  ∀ (L : Subfield ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (H : Subgroup (L ≃ₐ[ℚ] L)) [H.Normal] (r : L ≃ₐ[ℚ] L) (χ : H →* ℂ),
    H.index = 2 → r ∉ H →
    (∃ h : H, χ h ≠ χ (MulAut.conjNormal r h)) →
    let F := fun (p : ℕ) (σ : L ≃ₐ[ℚ] L) =>
      ∃ P : Ideal (integralClosure ℤ L), P.IsMaximal ∧ ((p : ℤ) : integralClosure ℤ L) ∈ P ∧
        ∀ x : integralClosure ℤ L,
          ∃ y : integralClosure ℤ L, (y : L) = σ (x : L) ∧ y - x ^ p ∈ P
    (∀ p : ℕ, p.Prime → ∃ σ : L ≃ₐ[ℚ] L, F p σ) ∧
    ∀ N : ℕ, 0 < N → ∃ p : ℕ, p.Prime ∧ ¬ p ∣ N ∧
      ∃ h : H, F p h.val ∧ χ h ≠ χ (MulAut.conjNormal r h)

def H3 : Prop :=
  ∀ (L : Subfield ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (H : Subgroup (L ≃ₐ[ℚ] L)) [H.Normal] (r : L ≃ₐ[ℚ] L) (χ : H →* ℂ),
    H.index = 2 → r ∉ H →
    let t := fun g : L ≃ₐ[ℚ] L =>
      if e : g ∈ H then χ ⟨g,e⟩ + χ (MulAut.conjNormal r (⟨g,e⟩ : H)) else 0
    let w := Complex.I * (Real.sqrt 3 : ℂ)
    (∃ e : w ∈ L, ∀ g : L ≃ₐ[ℚ] L, 2 * (g ⟨w,e⟩ : ℂ) = (t g ^ 2 - t (g*g)) * w) →
    let F := fun (p : ℕ) (σ : L ≃ₐ[ℚ] L) =>
      ∃ P : Ideal (integralClosure ℤ L), P.IsMaximal ∧ ((p : ℤ) : integralClosure ℤ L) ∈ P ∧
        ∀ x : integralClosure ℤ L,
          ∃ y : integralClosure ℤ L, (y : L) = σ (x : L) ∧ y - x ^ p ∈ P
    (∀ h : H, (∀ z : L, ((h : L ≃ₐ[ℚ] L) z : ℂ) = star (z : ℂ)) →
      χ h * χ (MulAut.conjNormal r h) = -1) ∧
    ∀ p : ℕ, p.Prime → p ≠ 3 → ∀ σ : L ≃ₐ[ℚ] L, F p σ →
      let d := if p % 3 = 1 then (1 : ℂ) else -1
      if h : σ ∈ H then χ ⟨σ,h⟩ * χ (MulAut.conjNormal r (⟨σ,h⟩ : H)) = d
      else ∃ k : σ*σ ∈ H, χ ⟨σ*σ,k⟩ = -d

def H4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
    ∀ (ψ : Ideal (𝓞 K) →* ℂ) (p : ℕ), p.Prime →
      let D := span {(p : 𝓞 K)}
      let s := ∑ᶠ I ∈ {J : Ideal (𝓞 K) | absNorm J = p}, ψ I
      (D.IsPrime → s = 0) ∧
      ∀ A B : Ideal (𝓞 K), A ≠ B → absNorm A = p → absNorm B = p → A*B = D → s = ψ A + ψ B

set_option maxHeartbeats 1300000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro symbols density det fibre L _ _ H _ r χ hidx hr hχ t w hdet
  obtain ⟨hsign, hlaw⟩ := det L H r χ hidx hr hdet
  obtain ⟨K, hK, hNF, hk, N, ψ, hN, h3, hz, ho, hν, symb⟩ := symbols L H r χ hidx hr hsign
  obtain ⟨existF, witness⟩ := density L H r χ hidx hr hχ
  refine ⟨K, hK, hNF, hk, N, ψ, hN, h3, hz, ho, hν, ?_, ?_, ?_⟩
  · obtain ⟨p, hp, hpN, h, hf, hne⟩ := witness N (by omega)
    have hs := symb p hp hpN h.val hf
    dsimp only at hs
    rw [dif_pos h.property] at hs
    obtain ⟨A, B, _, hA, hB, _, ha, hb⟩ := hs
    refine ⟨p, hp, hpN, A, B, hA, hB, ?_⟩
    rw [ha, hb]
    exact hne
  · intro p hp hpN D d
    obtain ⟨σ, hf⟩ := existF p hp
    have hp3 : p ≠ 3 := fun he => hpN (he.symm ▸ h3)
    have hs := symb p hp hpN σ hf
    have hd := hlaw p hp hp3 σ hf
    dsimp only at hs hd
    by_cases h : σ ∈ H
    · rw [dif_pos h] at hs hd
      obtain ⟨A, B, hn, hA, hB, hab, ha, hb⟩ := hs
      right
      refine ⟨?_, A, B, hn, hA, hB, hab⟩
      exact (congrArg ψ hab.symm).trans ((map_mul ψ A B).trans
        ((congrArg₂ (· * ·) ha hb).trans hd))
    · rw [dif_neg h] at hs hd
      obtain ⟨hi, _, he⟩ := hs
      obtain ⟨_, hv⟩ := hd
      exact Or.inl ⟨hi, he.trans hv⟩
  · intro p hp hpN P hm hmem σ hf
    have hs := symb p hp hpN σ ⟨P, hm, hmem, hf⟩
    dsimp only at hs
    obtain ⟨hi, hsplit⟩ := fibre K hk ψ p hp
    dsimp only [t]
    by_cases h : σ ∈ H
    · rw [dif_pos h] at hs ⊢
      obtain ⟨A, B, hn, hA, hB, hab, ha, hb⟩ := hs
      rw [hsplit A B hn hA hB hab, ha, hb]
    · rw [dif_neg h] at hs ⊢
      exact hi hs.1

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
