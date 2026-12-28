import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open NumberField Ideal UniqueFactorizationMonoid
open scoped Classical

def H1 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] [IsCyclic Gal(L/K)]
    (a : Ideal (𝓞 K) → Gal(L/K)),
  (∀ P : Ideal (𝓞 K), Prime P → ∃ Q : Ideal (𝓞 L),
      Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 L, a P • x - x ^ P.absNorm ∈ Q) →
  ∀ θ : Gal(L/K) →* ℂ, ∃ m : ℕ, 0 < m ∧
    ∀ x : 𝓞 K, x ≠ 0 → (m : 𝓞 K) ∣ x - 1 → (∀ e : K →+* ℝ, 0 < e (x : K)) →
      ((normalizedFactors (span {x})).map (fun P => θ (a P))).prod = 1

def H2 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (χ : Gal(L/K) →* ℂ)
    (a : Ideal (𝓞 K) → Gal(L/K)),
  (∀ P : Ideal (𝓞 K), Prime P → ∃ Q : Ideal (𝓞 L),
      Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 L, a P • x - x ^ P.absNorm ∈ Q) →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra K E)
    (_ : IsGalois K E) (_ : IsCyclic Gal(E/K)) (θ : Gal(E/K) →* ℂ) (b : Ideal (𝓞 K) → Gal(E/K)),
    (∀ P, θ (b P) = χ (a P)) ∧
    ∀ P : Ideal (𝓞 K), Prime P → ∃ Q : Ideal (𝓞 E),
      Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 E, b P • x - x ^ P.absNorm ∈ Q

def H3 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (χ : Gal(L/K) →* ℂ),
  ∃ (M : ℕ) (a : Ideal (𝓞 K) → Gal(L/K)), 0 < M ∧
    (∀ P : Ideal (𝓞 K), Prime P → ∃ Q : Ideal (𝓞 L),
      Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 L, a P • x - x ^ P.absNorm ∈ Q) ∧
    ∀ p : ℕ, p.Prime → ¬ p ∣ M →
      ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})],
      let J := Q.under (𝓞 K)
      ∀ h : Gal(L/K), (∀ x : 𝓞 L, h • x - x ^ absNorm J ∈ Q) →
        χ (a J) = χ h

theorem main : H1 → H2 → H3 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro law quotient pick K L _ _ _ _ _ _ χ B hB
  obtain ⟨M, a, hM, ha, hchoice⟩ := pick K L χ
  obtain ⟨E, fld, nf, alg, gal, cyc, θ, b, hχ, hb⟩ := quotient K L χ a ha
  obtain ⟨m, hm, hprod⟩ := law K E b hb θ
  let N := 3 * (B * (M * m))
  have h3 : 3 ∣ N := dvd_mul_right _ _
  have hn : B * (M * m) ∣ N := dvd_mul_left _ _
  have hbn : B ∣ N := (dvd_mul_right _ _).trans hn
  have hmn : M * m ∣ N := (dvd_mul_left _ _).trans hn
  have hMN : M ∣ N := (dvd_mul_right _ _).trans hmn
  have hsmall : m ∣ N := (dvd_mul_left _ _).trans hmn
  have hnpos : 0 < N := by unfold N; positivity
  refine ⟨N, a, lt_of_lt_of_le (by decide : 1 < 3) (Nat.le_of_dvd hnpos h3), h3, hbn, ?_, ?_⟩
  · intro p hp hpN
    exact hchoice p hp (fun h => hpN (h.trans hMN))
  · intro x hx hxd he
    have h : (m : 𝓞 K) ∣ (N : 𝓞 K) := Nat.cast_dvd_cast hsmall
    simpa only [hχ] using hprod x hx (h.trans hxd) he

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
