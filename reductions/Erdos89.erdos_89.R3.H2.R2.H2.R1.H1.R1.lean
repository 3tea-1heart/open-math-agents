import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H2_R1
import Mathlib

/-!
归一化复坐标，分开小圆盘与斜率的计数估计和数域次数障碍。
按 Liam Price 的 Normalization 和 DegreeBound 改编。
https://github.com/Leeham06972452/erdos-89
-/
open Filter Finset Real EuclideanGeometry
open scoped Classical ComplexConjugate

namespace OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H1_R1

/-- 删去少量点后，同一组相似坐标在各中间尺度都满足圆盘和斜率估计。 -/
def H1 : Prop :=
  let L := fun n : ℕ => Real.log (2 * (n : ℝ))
  let W := fun n : ℕ => Real.log (L n)
  let ratio := fun P : Finset ℂ => (distinctDistances P : ℝ) * Real.sqrt (L P.card) / P.card
  (∃ C : ℝ, 1 ≤ C ∧ ∀ P : Finset ℂ, ∀ E ⊆ P ×ˢ P,
    ∀ (G : Finset (ℂ × ℂ)) (t N : ℝ), 2 ≤ t → t ≤ N → P.card ≤ N*t → E.card ≤ N^2 →
    (∀ g ∈ G, ‖g.1‖ = 1) →
    (∀ g ∈ G, t ≤ ((E.filter fun p => g.1*p.1+g.2 = p.2).card : ℝ)) →
    (G.card:ℝ)*t^2 ≤ C*N*E.card) →
  ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1 →
    let q := W n / 100
    let k := (100*q)^3
    let H := exp (exp (8*q))
    let act (g : ℂ × ℂ) (x : ℂ) := g.1*x+g.2
    let m (S : Finset ℂ) (g : ℂ × ℂ) : ℝ := (S.filter fun x => act g x ∈ S).card
    ∀ (a : ℂ → ℂ) (s : ℂ × ℂ → ℂ), Set.InjOn a ↑P →
    (∀ g, ∀ x ∈ P, act g x ∈ P → ∀ y ∈ P, act g y ∈ P →
      a (act g x)-a (act g y) = s g*(a x-a y)) →
    ∃ S ⊆ P, ((P \ S).card:ℝ) ≤ exp (-6*q)*n ∧ ∃ r : ℝ, 0 < r ∧ ∃ c : ℂ,
    let b (x : ℂ) := (a x-c)/r
    (∀ x ∈ S, ‖b x‖ ≤ exp (400*k)) ∧
    ∀ y, k ≤ y → y ≤ exp q →
      (∀ z : ℂ, ((S.filter fun x => exp (400*y)*‖b x-z‖ ≤ 1).card:ℝ) < exp (-y)*n) ∧
      ∀ u : ℂ, u ≠ 0 → ∀ G : Finset (ℂ × ℂ),
        (∀ g ∈ G, (‖g.1‖ = 1 ∧ H^2 ≤ m P g ∧ m P g ≤ n/H^2) ∧
          32*(⌈exp (300*y)⌉₊:ℝ)*‖s g/u-1‖ ≤ 1) →
        ∑ g ∈ G, m S g^2 ≤ exp (-100*y)*n^3

/-- 用归一化估计排除无法嵌入低次数数域的情形。 -/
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
  (∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1 →
    let q := W n / 100
    let k := (100*q)^3
    let H := exp (exp (8*q))
    let act (g : ℂ × ℂ) (x : ℂ) := g.1*x+g.2
    let m (S : Finset ℂ) (g : ℂ × ℂ) : ℝ := (S.filter fun x => act g x ∈ S).card
    ∀ (a : ℂ → ℂ) (s : ℂ × ℂ → ℂ), Set.InjOn a ↑P →
    (∀ g, ∀ x ∈ P, act g x ∈ P → ∀ y ∈ P, act g y ∈ P →
      a (act g x)-a (act g y) = s g*(a x-a y)) →
    ∃ S ⊆ P, ((P \ S).card:ℝ) ≤ exp (-6*q)*n ∧ ∃ r : ℝ, 0 < r ∧ ∃ c : ℂ,
    let b (x : ℂ) := (a x-c)/r
    (∀ x ∈ S, ‖b x‖ ≤ exp (400*k)) ∧
    ∀ y, k ≤ y → y ≤ exp q →
      (∀ z : ℂ, ((S.filter fun x => exp (400*y)*‖b x-z‖ ≤ 1).card:ℝ) < exp (-y)*n) ∧
      ∀ u : ℂ, u ≠ 0 → ∀ G : Finset (ℂ × ℂ),
        (∀ g ∈ G, (‖g.1‖ = 1 ∧ H^2 ≤ m P g ∧ m P g ≤ n/H^2) ∧
          32*(⌈exp (300*y)⌉₊:ℝ)*‖s g/u-1‖ ≤ 1) →
        ∑ g ∈ G, m S g^2 ≤ exp (-100*y)*n^3) →
  ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1 → field P (100*W n^2)

theorem main : H1 → H2 → OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1.H1 := by
  intro hn hf hs
  exact hf hs (hn hs)

end OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H1_R1
