import OMAReductions.R_wp_green_s_conjecture_R1

namespace OMA.R_wp_green_s_conjecture_R1_H2_R1

open AlgebraicGeometry OMA.S_wp_green_s_conjecture

/-- Green–Lazarsfeld non-vanishing direction for canonical curves of genus `g ≥ 10`: vanishing of
Koszul cohomology up to `p` implies `p < c`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (C : Scheme) [IsIntegral C] [IsLocallyNoetherian C] (f : C ⟶ FieldSpec K),
    Smooth f → IsProjectiveOver f → topologicalKrullDim C = 1 →
    IsNonhyperelliptic f →
    ∀ canonical : C →₀ ℤ, IsCanonical f canonical →
    10 ≤ sectionRank f canonical →
    (∀ D : C →₀ ℤ, IsDivisor D →
      IsDivisor (canonical - D) ∧ degree (canonical - D) = degree canonical - degree D) →
    (∀ c₁ c₂ : ℤ, IsCliffordIndex f canonical c₁ → IsCliffordIndex f canonical c₂ → c₁ = c₂) →
    (∀ p q : ℕ, KoszulExact f canonical (p + 1) q ↔
      ∀ z : KoszulSpace f canonical (p + 1) (q + 1),
        (z, 0) ∈ koszulGraph f canonical p (q + 1) →
        ∃ y : KoszulSpace f canonical (p + 2) q, (y, z) ∈ koszulGraph f canonical (p + 1) q) →
    ∀ c : ℤ, IsCliffordIndex f canonical c →
    ∀ p : ℕ, (∀ i ≤ p, ∀ q ≥ 1, KoszulExact f canonical i q) → (p : ℤ) < c

/-- Green's vanishing direction for canonical curves of genus `g ≥ 10`: `p < c` implies Koszul
exactness for all `i ≤ p` and `q ≥ 1`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (C : Scheme) [IsIntegral C] [IsLocallyNoetherian C] (f : C ⟶ FieldSpec K),
    Smooth f → IsProjectiveOver f → topologicalKrullDim C = 1 →
    IsNonhyperelliptic f →
    ∀ canonical : C →₀ ℤ, IsCanonical f canonical →
    10 ≤ sectionRank f canonical →
    (∀ D : C →₀ ℤ, IsDivisor D →
      IsDivisor (canonical - D) ∧ degree (canonical - D) = degree canonical - degree D) →
    (∀ c₁ c₂ : ℤ, IsCliffordIndex f canonical c₁ → IsCliffordIndex f canonical c₂ → c₁ = c₂) →
    (∀ p q : ℕ, KoszulExact f canonical (p + 1) q ↔
      ∀ z : KoszulSpace f canonical (p + 1) (q + 1),
        (z, 0) ∈ koszulGraph f canonical p (q + 1) →
        ∃ y : KoszulSpace f canonical (p + 2) q, (y, z) ∈ koszulGraph f canonical (p + 1) q) →
    ∀ c : ℤ, IsCliffordIndex f canonical c →
    ∀ p : ℕ, (p : ℤ) < c → ∀ i ≤ p, ∀ q ≥ 1, KoszulExact f canonical i q

theorem main : H1 → H2 → OMA.R_wp_green_s_conjecture_R1.H2 := by
  intro hGL hVan K _ _ _ C _ _ f hsm hproj hdim hnh canonical hcan hg10 hsub huniq hkos c hc p
  exact ⟨hGL K C f hsm hproj hdim hnh canonical hcan hg10 hsub huniq hkos c hc p,
    hVan K C f hsm hproj hdim hnh canonical hcan hg10 hsub huniq hkos c hc p⟩

end OMA.R_wp_green_s_conjecture_R1_H2_R1
