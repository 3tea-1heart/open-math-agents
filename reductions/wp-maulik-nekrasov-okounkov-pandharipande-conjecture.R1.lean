import OMAStatements.S_wp_maulik_nekrasov_okounkov_pandharipande_conjecture

namespace OMA.R_wp_maulik_nekrasov_okounkov_pandharipande_conjecture_R1

open OMA.S_wp_maulik_nekrasov_okounkov_pandharipande_conjecture

/-- Calabi–Yau curve classes (`d = 0`, i.e., `c_1(X) · β = 0`): the primary GW/DT correspondence
for curve classes of zero anticanonical degree. -/
def H1 : Prop :=
  ∀ (X : Base), Variety X 3 →
  ∀ (K : Character) (TX : Space X), Bundle TX 3 → Tangent TX →
  ∀ (β : Chain X 2), Cycle 2 β → ¬ Homologous β 0 →
  pair (K.ch TX) β = (0 : ℚ) →
  ∀ (γ : List (Form X)), Matches 0 γ →
  ∀ (gw dt dtZero : ℤ → ℚ),
    (∀ g, GWCount K TX β γ g (gw g)) →
    (∀ n, DTCount K TX β γ n (dt n)) →
    (∀ n, DTCount K TX 0 [] n (dtZero n)) →
    PrimaryIdentity 0 gw dt dtZero

/-- Non-Calabi–Yau curve classes (`d ≠ 0`, i.e., `c_1(X) · β ≠ 0`): the primary GW/DT
correspondence for curve classes of nonzero anticanonical degree. -/
def H2 : Prop :=
  ∀ (X : Base), Variety X 3 →
  ∀ (K : Character) (TX : Space X), Bundle TX 3 → Tangent TX →
  ∀ (β : Chain X 2), Cycle 2 β → ¬ Homologous β 0 →
  ∀ (d : ℤ), d ≠ 0 → pair (K.ch TX) β = (d : ℚ) →
  ∀ (γ : List (Form X)), Matches d γ →
  ∀ (gw dt dtZero : ℤ → ℚ),
    (∀ g, GWCount K TX β γ g (gw g)) →
    (∀ n, DTCount K TX β γ n (dt n)) →
    (∀ n, DTCount K TX 0 [] n (dtZero n)) →
    PrimaryIdentity d gw dt dtZero

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_maulik_nekrasov_okounkov_pandharipande_conjecture.main := by
  intro hCY hNonCY X hV K TX hB hTan β hCyc hHom d hd γ hMat gw dt dt0 hgw hdt hdt0
  by_cases hd0 : d = 0
  · subst hd0
    exact hCY X hV K TX hB hTan β hCyc hHom (by simpa using hd) γ hMat gw dt dt0 hgw hdt hdt0
  · exact hNonCY X hV K TX hB hTan β hCyc hHom d hd0 hd γ hMat gw dt dt0 hgw hdt hdt0

end OMA.R_wp_maulik_nekrasov_okounkov_pandharipande_conjecture_R1
