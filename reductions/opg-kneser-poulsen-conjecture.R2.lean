import OMAStatements.S_opg_kneser_poulsen_conjecture
-- Source: https://github.com/hengmamath/Proj_Kneser-Poulsen (752f5bf)
-- On the Kneser–Poulsen Conjecture via Spherical Caps, ChatGPT directed by Heng Ma

namespace OMA.R_opg_kneser_poulsen_conjecture_R2
open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff

-- 零维与一维的非空球族。
def H1 : Prop :=
  ∀ n m : ℕ, n ≤ 1 → 1 ≤ m → ∀ (p q : Fin m → EuclideanSpace ℝ (Fin n)),
      (∀ i j, dist (p i) (p j) ≤ dist (q i) (q j)) →
      volume (⋃ i, closedBall (p i) 1) ≤ volume (⋃ i, closedBall (q i) 1)

-- 光滑支撑函数的球冠面积比较。
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    let E := EuclideanSpace ℝ (Fin (n+1))
    let S := Metric.sphere (0 : E) 1
    let A : Measure S := (volume : Measure E).toSphere
    ∀ f : S → S, (∃ F : E → E, ∀ x : S, ContDiffAt ℝ ∞ F x.val ∧ F x.val = (f x).val) →
      LipschitzWith 1 f → ∀ u : E → ℝ,
      (∀ {t : ℝ}, 0 ≤ t → ∀ x, u (t • x) = t * u x) →
      (∀ x, x ≠ 0 → ContDiffAt ℝ ∞ u x) →
      (∃ η : ℝ, 0 < η ∧ ConvexOn ℝ Set.univ (fun x => u x - η * ‖x‖)) →
      LipschitzWith 1 u →
      (∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, ‖x‖ = 1 → g x = 1 - u x) ∧
        ∀ x, ‖x‖ = 1 → u x = 1 → ∀ k : ℕ, iteratedFDeriv ℝ k g x = 0) →
      (∃ x : E, ‖x‖ < 1 ∧ ∃ r : ℝ, 0 < r ∧ ∀ θ : S, ⟪x, θ.val⟫ + r ≤ u θ.val) →
      ∀ (ι : Type) [Fintype ι] [Nonempty ι] (p : ι → S), (∀ i, u (p i).val < 1) →
      A (⋃ i, {w : S | u (p i).val < ⟪(f (p i)).val, w.val⟫}) ≤ A {θ : S | u θ.val < 1}

-- 从支撑函数逼近、球面延拓和扇形体积极限推出欧氏结论。
def H3 : Prop :=
  (∀ (n : ℕ), 2 ≤ n →
    let E := EuclideanSpace ℝ (Fin (n+1))
    let S := Metric.sphere (0 : E) 1
    let A : Measure S := (volume : Measure E).toSphere
    ∀ f : S → S, (∃ F : E → E, ∀ x : S, ContDiffAt ℝ ∞ F x.val ∧ F x.val = (f x).val) →
      LipschitzWith 1 f → ∀ u : E → ℝ,
      (∀ {t : ℝ}, 0 ≤ t → ∀ x, u (t • x) = t * u x) →
      (∀ x, x ≠ 0 → ContDiffAt ℝ ∞ u x) →
      (∃ η : ℝ, 0 < η ∧ ConvexOn ℝ Set.univ (fun x => u x - η * ‖x‖)) →
      LipschitzWith 1 u →
      (∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, ‖x‖ = 1 → g x = 1 - u x) ∧
        ∀ x, ‖x‖ = 1 → u x = 1 → ∀ k : ℕ, iteratedFDeriv ℝ k g x = 0) →
      (∃ x : E, ‖x‖ < 1 ∧ ∃ r : ℝ, 0 < r ∧ ∀ θ : S, ⟪x, θ.val⟫ + r ≤ u θ.val) →
      ∀ (ι : Type) [Fintype ι] [Nonempty ι] (p : ι → S), (∀ i, u (p i).val < 1) →
      A (⋃ i, {w : S | u (p i).val < ⟪(f (p i)).val, w.val⟫}) ≤ A {θ : S | u θ.val < 1}) →
  ∀ n m : ℕ, 2 ≤ n → 1 ≤ m → ∀ (p q : Fin m → EuclideanSpace ℝ (Fin n)),
      (∀ i j, dist (p i) (p j) ≤ dist (q i) (q j)) →
      volume (⋃ i, closedBall (p i) 1) ≤ volume (⋃ i, closedBall (q i) 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_kneser_poulsen_conjecture.main := by
  intro h₁ h₂ h₃ n m p q hpq
  cases m with
  | zero => simp
  | succ m =>
    rcases le_or_gt n 1 with h | h
    · exact h₁ n _ h (Nat.succ_pos m) p q hpq
    · exact h₃ h₂ n _ h (Nat.succ_pos m) p q hpq
end OMA.R_opg_kneser_poulsen_conjecture_R2
