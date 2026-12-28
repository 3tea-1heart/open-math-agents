import Mathlib

namespace OMA.S_mo_50635

open scoped ComplexOrder

/-- Wu–Yau–Zheng 正规坐标公式 (4.6) 的等 Ricci 情形。
在背景酉标架下，a 为 G 的特征值的倒数，R 为背景双截曲率，
D 为对角化处的度量一阶导数。对 R 要求的是二次型非负。 -/
def TraceData {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (S lapS : ℝ) : Prop :=
  ∃ h : G.PosDef,
    let a := fun i => (h.isHermitian.eigenvalues i)⁻¹
    S = ∑ i, a i ∧
    ∃ (R : Fin n → Fin n → ℝ) (D : Fin n → Fin n → Fin n → ℂ),
      (∀ i j, R i j = R j i) ∧
      (∀ b : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, R i j * (b i - b j) ^ 2) ∧
      lapS = (∑ i, (∑ j, R i j) * a i ^ 2) - (∑ i, ∑ j, R i j * a i * a j) +
        ∑ i, ∑ j, ∑ k, ‖D i j k‖ ^ 2 * a i ^ 2 * a j * a k

/-- 复 Monge–Ampère 路径的条件性刚性定理。V 表示光滑实函数空间，
L 为随参数变化的 Laplacian，势函数在 o 处归零。假设紧致情形的最大值原理、
线性化方程 (4.3) 及正规坐标数据，则势函数随参数线性变化，
端点具有半正定代表，且满足端点行列式方程，包括 γ 1 = 0 的情形。 -/
theorem main :
    ∀ (X : Type) (o : X) (n : ℕ) (V : Submodule ℝ (X → ℝ))
      (Φ : X → Matrix (Fin n) (Fin n) ℂ)
      (ddc : X → V →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
      (L : ℝ → V →ₗ[ℝ] (X → ℝ)) (v dv S : ℝ → V) (γ : ℝ → ℝ),
    ContinuousAt γ 1 →
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ f : V, 0 ≤ L t f → ∀ x, f.val x = f.val o) →
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, (v t).val o = 0 ∧
      ∀ x, HasDerivAt (fun s => (v s).val x) ((dv t).val x) t) →
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x,
      L t (v t - t • dv t) x = (n - t * deriv γ t / γ t) - (S t).val x) →
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x,
      let G := 1 + t • Φ x + ddc x (v t)
      G.det = (γ t : ℂ) ∧ TraceData G ((S t).val x) (L t (S t) x)) →
    ∃ h : V, (∀ t ∈ Set.Ioo (0 : ℝ) 1,
      v t = t • h ∧ ∀ x, (S t).val x = n - t * deriv γ t / γ t) ∧
      ∀ x, (1 + Φ x + ddc x h).PosSemidef ∧ (1 + Φ x + ddc x h).det = (γ 1 : ℂ) := by sorry

end OMA.S_mo_50635
