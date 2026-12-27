import OMAStatements.S_mse_470527

/-
Copyright 2026 OpenAI. Apache-2.0.
https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/PiExponent
沿用 lefttosolve2/open-math-agents 在 f69eacf417e77c42f18472fdb33070a247ef58db
的 FlintCooksonHills.flint_hills_series_converges.R2 所用的插值库和分析估计。
本题改用 11/4 次权重，按正切比较、整数间距和行列式估计重新分步。
-/
namespace OMA.R_mse_470527_R2

/- 由倍角公式比较正切与偶数项上的正弦倒数，再转回从 1 开始的部分和。 -/
open Filter Topology

theorem sin_nat_ne_zero {n : ℕ} (hn : 0 < n) : Real.sin (n : ℝ) ≠ 0 := by
  rw [Real.sin_ne_zero_iff]
  intro k
  by_cases hk : k = 0
  · simpa only [hk, Int.cast_zero, zero_mul, ne_eq, eq_comm, Nat.cast_eq_zero] using hn.ne'
  · simpa only [Int.cast_natCast] using (irrational_pi.intCast_mul hk).ne_int (n : ℤ)

def H1 : Prop :=
  Summable (fun n : ℕ => 1 / ((n : ℝ)^2 * |Real.sin n|))

def H2 : Prop :=
  ∀ n : ℕ, 0 < n →
    ‖Real.tan n / (n : ℝ) ^ 2‖ ≤
      8 * (1 / (((2*n : ℕ) : ℝ) ^ 2 * |Real.sin ((2*n : ℕ) : ℝ)|))

theorem main : H1 → H2 → type_of% @OMA.S_mse_470527.main := by
  intro h tan_bound
  have hg : Summable (fun n : ℕ => 1 / ((n : ℝ)^2 * |Real.sin n|)) := h
  let f (n : ℕ) := Real.tan n / (n : ℝ) ^ 2
  have hf : Summable f := by
    refine Summable.of_norm_bounded
      ((hg.comp_injective (show Function.Injective (fun n : ℕ => 2*n) from
        fun i j hij => by dsimp at hij; omega)).mul_left 8) ?_
    intro n
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [f]
    exact tan_bound n hn
  refine ⟨∑' n, f n, ?_⟩
  have ht := hf.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  apply ht.congr'
  filter_upwards with N
  change ∑ n ∈ Finset.range (N+1), f n = ∑ n ∈ Finset.Icc 1 N, f n
  rw [show Finset.Icc 1 N = Finset.Ico 1 (N+1) by ext; simp,
    Finset.sum_Ico_eq_sub f (by omega : 1 ≤ N+1)]
  simp [f]

end OMA.R_mse_470527_R2
