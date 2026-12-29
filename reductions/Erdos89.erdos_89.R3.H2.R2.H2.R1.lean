import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2
import Mathlib

/-!
从数域次数和差集界出发，先限制整数坐标在所有嵌入下的高度，再得到初始盒子。
参照 Liam Price 的 DegreeBound、FirstDoubling、HeightPass 和 FirstBox。
https://github.com/Leeham06972452/erdos-89
-/

open Filter Finset EuclideanGeometry NumberField
open scoped Classical Topology ComplexConjugate nonZeroDivisors Pointwise

namespace OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1

/-- 用数域容纳相似像，控制其在有理数域上的次数。 -/
def H1 : Prop :=
  let L := fun n : ℕ => Real.log (2 * (n : ℝ))
  let W := fun n : ℕ => Real.log (L n)
  let ratio := fun P : Finset ℂ => (distinctDistances P : ℝ) * Real.sqrt (L P.card) / P.card
  let field := fun (P : Finset ℂ) (d : ℝ) =>
    ∃ K : Subfield ℂ, NumberField K ∧ (∀ z ∈ K, conj z ∈ K) ∧
      (Module.finrank ℚ K : ℝ) ≤ d ∧ ∃ u v : ℂ, u ≠ 0 ∧ ∀ z ∈ P, u*z+v ∈ K
  (∃ C : ℝ, 1 ≤ C ∧ ∀ P : Finset ℂ, ∀ E ⊆ P ×ˢ P,
    ∀ (G : Finset (ℂ × ℂ)) (t N : ℝ), 2 ≤ t → t ≤ N → P.card ≤ N*t → E.card ≤ N^2 →
    (∀ g ∈ G, ‖g.1‖ = 1) →
    (∀ g ∈ G, t ≤ ((E.filter fun p => g.1*p.1+g.2 = p.2).card : ℝ)) →
    (G.card:ℝ)*t^2 ≤ C*N*E.card) →
  ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1 → field P (100*W n^2)

/-- 在低次数数域中，删除少量点后控制差集。 -/
def H2 : Prop :=
  let L := fun n : ℕ => Real.log (2 * (n : ℝ))
  let W := fun n : ℕ => Real.log (L n)
  let ratio := fun P : Finset ℂ => (distinctDistances P : ℝ) * Real.sqrt (L P.card) / P.card
  let field := fun (P : Finset ℂ) (d : ℝ) =>
    ∃ K : Subfield ℂ, NumberField K ∧ (∀ z ∈ K, conj z ∈ K) ∧
      (Module.finrank ℚ K : ℝ) ≤ d ∧ ∃ u v : ℂ, u ≠ 0 ∧ ∀ z ∈ P, u*z+v ∈ K
  (∃ C : ℝ, 1 ≤ C ∧ ∀ P : Finset ℂ, ∀ E ⊆ P ×ˢ P,
    ∀ (G : Finset (ℂ × ℂ)) (t N : ℝ), 2 ≤ t → t ≤ N → P.card ≤ N*t → E.card ≤ N^2 →
    (∀ g ∈ G, ‖g.1‖ = 1) →
    (∀ g ∈ G, t ≤ ((E.filter fun p => g.1*p.1+g.2 = p.2).card : ℝ)) →
    (G.card:ℝ)*t^2 ≤ C*N*E.card) →
  ∀ b : ℝ, 0 < b → ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ,
    P.card = n → ratio P ≤ 1 → field P (100*W n^3) →
    ∃ V ⊆ P, ((P \ V).card:ℝ) ≤ Real.exp (-d*W n)*n ∧
      ((V-V).card:ℝ) ≤ n * Real.exp (Real.exp (b*W n))

/-- 从次数和差集界求出代数整数坐标及其高度界。 -/
def H3 : Prop :=
  let L := fun n : ℕ => Real.log (2 * (n : ℝ))
  let W := fun n : ℕ => Real.log (L n)
  let ratio := fun P : Finset ℂ => (distinctDistances P : ℝ) * Real.sqrt (L P.card) / P.card
  let field := fun (P : Finset ℂ) (d : ℝ) =>
    ∃ K : Subfield ℂ, NumberField K ∧ (∀ z ∈ K, conj z ∈ K) ∧
      (Module.finrank ℚ K : ℝ) ≤ d ∧ ∃ u v : ℂ, u ≠ 0 ∧ ∀ z ∈ P, u*z+v ∈ K
  (∃ C : ℝ, 1 ≤ C ∧ ∀ P : Finset ℂ, ∀ E ⊆ P ×ˢ P,
    ∀ (G : Finset (ℂ × ℂ)) (t N : ℝ), 2 ≤ t → t ≤ N → P.card ≤ N*t → E.card ≤ N^2 →
    (∀ g ∈ G, ‖g.1‖ = 1) →
    (∀ g ∈ G, t ≤ ((E.filter fun p => g.1*p.1+g.2 = p.2).card : ℝ)) →
    (G.card:ℝ)*t^2 ≤ C*N*E.card) →
  (∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1 → field P (100*W n^2)) →
  (∀ b : ℝ, 0 < b → ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ,
    P.card = n → ratio P ≤ 1 → field P (100*W n^3) →
    ∃ V ⊆ P, ((P \ V).card:ℝ) ≤ Real.exp (-d*W n)*n ∧
      ((V-V).card:ℝ) ≤ n * Real.exp (Real.exp (b*W n))) →
  ∀ b ρ : ℝ, 0 < b → b < 0.001 → 200*b < ρ → ∀ᶠ n : ℕ in atTop,
    ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1/4 →
    ∃ Q ⊆ P, n ≤ 4*Q.card ∧ ratio Q ≤ 4*ratio P ∧
      ((Q-Q).card:ℝ) ≤ n * Real.exp (Real.exp (b*W n)) ∧
      ∃ (K : Subfield ℂ) (_ : NumberField K) (u v : ℂ), u ≠ 0 ∧
        (∀ z ∈ K, conj z ∈ K) ∧ (Module.finrank ℚ K:ℝ) ≤ 100*W Q.card^2 ∧
        (∀ E : Subfield ℂ, (∃ a c : ℂ, a ≠ 0 ∧ ∀ x ∈ Q, a*x+c ∈ E) → K ≤ E) ∧
        ∀ x ∈ Q, IsIntegral ℤ (u*x+v) ∧ ∃ z : K, (z:ℂ) = u*x+v ∧
          ∀ σ : K →+* ℂ, ‖σ z‖ ≤ Real.exp (Real.exp (Real.exp (ρ*W n)))

/-- 利用低高度表示和小差集构造分式理想盒子。 -/
def H4 : Prop :=
  let L := fun n : ℕ => Real.log (2 * (n : ℝ))
  let W := fun n : ℕ => Real.log (L n)
  let ratio := fun P : Finset ℂ => (distinctDistances P : ℝ) * Real.sqrt (L P.card) / P.card
  let box := fun (P : Finset ℂ) (T d : ℝ) =>
    ∃ (K : Subfield ℂ) (_nf : NumberField K), (∀ z ∈ K, conj z ∈ K) ∧
      (Module.finrank ℚ K : ℝ) ≤ d ∧ ∃ (u v : ℂ) (_hu : u ≠ 0) (h : ∀ z ∈ P, u*z+v ∈ K)
      (I : FractionalIdeal (𝓞 K)⁰ K) (R : (K →+* ℂ) → ℝ),
      I ≠ 0 ∧ (∀ σ, 0 < R σ) ∧ (∀ σ τ, (∀ z, τ z = conj (σ z)) → R σ = R τ) ∧
      Real.log |(NumberField.discr K : ℝ)| ≤ T ∧
      (∏ σ, R σ) ≤ (P.card : ℝ) * Real.exp T * (FractionalIdeal.absNorm I : ℝ) ∧
      (∀ z (hz : z ∈ P) (σ : K →+* ℂ), ‖σ ⟨u*z+v, h z hz⟩‖ ≤ R σ) ∧
      (∀ z (hz : z ∈ P), ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ Real.exp T ∧
        (m : K) * (⟨u*z+v, h z hz⟩ : K) ∈ I)
  (∃ C : ℝ, 1 ≤ C ∧ ∀ P : Finset ℂ, ∀ E ⊆ P ×ˢ P,
    ∀ (G : Finset (ℂ × ℂ)) (t N : ℝ), 2 ≤ t → t ≤ N → P.card ≤ N*t → E.card ≤ N^2 →
    (∀ g ∈ G, ‖g.1‖ = 1) →
    (∀ g ∈ G, t ≤ ((E.filter fun p => g.1*p.1+g.2 = p.2).card : ℝ)) →
    (G.card:ℝ)*t^2 ≤ C*N*E.card) →
  (∀ b ρ : ℝ, 0 < b → b < 0.001 → 200*b < ρ → ∀ᶠ n : ℕ in atTop,
    ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1/4 →
    ∃ Q ⊆ P, n ≤ 4*Q.card ∧ ratio Q ≤ 4*ratio P ∧
      ((Q-Q).card:ℝ) ≤ n * Real.exp (Real.exp (b*W n)) ∧
      ∃ (K : Subfield ℂ) (_ : NumberField K) (u v : ℂ), u ≠ 0 ∧
        (∀ z ∈ K, conj z ∈ K) ∧ (Module.finrank ℚ K:ℝ) ≤ 100*W Q.card^2 ∧
        (∀ E : Subfield ℂ, (∃ a c : ℂ, a ≠ 0 ∧ ∀ x ∈ Q, a*x+c ∈ E) → K ≤ E) ∧
        ∀ x ∈ Q, IsIntegral ℤ (u*x+v) ∧ ∃ z : K, (z:ℂ) = u*x+v ∧
          ∀ σ : K →+* ℂ, ‖σ z‖ ≤ Real.exp (Real.exp (Real.exp (ρ*W n)))) →
  ∀ δ : ℝ, 0 < δ → δ ≤ 0.01 → ∀ᶠ n : ℕ in atTop,
    ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1/4 →
    ∃ Q ⊆ P, (1/80:ℝ)*n ≤ Q.card ∧ box Q (Real.exp (δ*W n)) (100*W n^2)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos89_erdos_89_R3_H2_R2.H2 := by
  intro hd hD hh hb hs
  exact hb hs (hh hs (hd hs) (hD hs))

end OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1
