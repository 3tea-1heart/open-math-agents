import Mathlib

namespace OMA.S_mo_142716

/-- 按块编号 `b` 取上三角抛物子代数的矩阵单位。 -/
abbrev Entries {n : ℕ} (b : Fin n → ℕ) :=
  {p : Fin n × Fin n // b p.1 ≤ b p.2}

/-- 在上述基中，对角元 `t` 以共轭作用于抛物子代数的矩阵。 -/
def parabolicAd {n : ℕ} {K : Type} [Field K] (b : Fin n → ℕ) (t : Fin n → Kˣ) :
    Matrix (Entries b) (Entries b) K :=
  Matrix.of fun p q =>
    (Matrix.diagonal (fun i => (t i : K)) *
      Matrix.single q.val.1 q.val.2 (1 : K) *
      Matrix.diagonal (fun i => ((t i)⁻¹ : Kˣ).val)) p.val.1 p.val.2

/-- 第 i 行与第 i 列中允许的矩阵单位数之差，同块项相消。 -/
def twiceRho {n : ℕ} (b : Fin n → ℕ) (i : Fin n) : ℤ :=
  ((Finset.univ.filter fun j => b i ≤ b j).card : ℤ) -
    ((Finset.univ.filter fun j => b j ≤ b i).card : ℤ)

/-- 含 i 的块的大小，故对 i 求平方和得到各块大小的立方和。 -/
def blockSize {n : ℕ} (b : Fin n → ℕ) (i : Fin n) : ℤ :=
  (Finset.univ.filter fun j => b i = b j).card

/-- Gaitsgory §6.4.8 中 Property Ei 的两个扭曲在 GLₙ 对角环面上的数值数据。
第一式用伴随行列式刻画谱侧特征的权 w，第二式沿余特征 (g−1)w−μ
取幂指数，刻画自守侧在分量 μ 上的移位 s。μ 为分量在对角环面上的提升。
GL₂ 上三角 Borel 的权为 (1,−1)，故特征为 t₁/t₂，移位为 2(g−1)−μ₁+μ₂。 -/
theorem main :
    ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (b : Fin n → ℕ)
      (g : ℕ) (μ w : Fin n → ℤ) (s : ℤ),
      ((∀ t : Fin n → Kˣ, (parabolicAd b t).det = ((∏ i, t i ^ w i : Kˣ) : K)) ∧
        (∀ z : Kˣ, (parabolicAd b (fun i => z ^ (((g : ℤ) - 1) * w i - μ i))).det =
          ((z ^ s : Kˣ) : K))) ↔
      (w = twiceRho b ∧
        s = ((g : ℤ) - 1) * (((n : ℤ) ^ 3 - ∑ i, blockSize b i ^ 2) / 3) -
          ∑ i, twiceRho b i * μ i) := by sorry

end OMA.S_mo_142716
