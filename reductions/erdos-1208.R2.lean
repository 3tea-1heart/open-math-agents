import OMAStatements.S_erdos_1208

/-!
# Log-Ratio Limit Reformulation and Planar (`d = 2`) vs. Higher-Dimensional (`d ≥ 3`) Split for Erdős Problem 1208

Unconditionally proves that every `n ≥ 2` point set in `ℝ^d` contains a 2-point distinct-distance
subset (establishing `2 ≤ F d n` for all `n ≥ 2`) and converts the `n^(α ± ε)` power sandwich into
the clean logarithmic-ratio limit `Tendsto (fun n => log (F d n) / log n) atTop (𝓝 α)`. Splits
Erdős Problem 1208 into:
- `H1`: planar dimension `d = 2`;
- `H2`: higher Euclidean dimensions `3 ≤ d`.
-/

open Filter Topology
open OMA.S_erdos_1208

namespace OMA.R_erdos_1208_R2

private lemma hasDistinctDistances_pair {d : ℕ} {a b : EuclideanSpace ℝ (Fin d)} (hab : a ≠ b) :
    HasDistinctDistances ({a, b} : Finset (EuclideanSpace ℝ (Fin d))) := by
  classical
  unfold HasDistinctDistances
  have hcard : ({a, b} : Finset (EuclideanSpace ℝ (Fin d))).card = 2 := Finset.card_pair hab
  rw [hcard]
  have himg : ({a, b} : Finset (EuclideanSpace ℝ (Fin d))).offDiag.image (fun p => dist p.1 p.2) =
      {dist a b} := by
    ext r
    simp only [Finset.mem_image, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩
      dsimp only at hx hy hxy ⊢
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · rfl
      · exact dist_comm _ _
      · exact absurd rfl hxy
    · rintro rfl
      exact ⟨(a, b), ⟨Or.inl rfl, Or.inr rfl, hab⟩, rfl⟩
  rw [himg, Finset.card_singleton]
  decide

private lemma two_le_F {d n : ℕ} (hn : 2 ≤ n) : 2 ≤ F d n := by
  unfold F
  have hbdd : BddAbove {k : ℕ | k ≤ n ∧ ∀ A : Finset (EuclideanSpace ℝ (Fin d)), A.card = n →
      ∃ B : Finset (EuclideanSpace ℝ (Fin d)), B ⊆ A ∧ B.card = k ∧ HasDistinctDistances B} :=
    ⟨n, fun _ hk => hk.1⟩
  apply le_csSup hbdd
  refine ⟨hn, fun A hA => ?_⟩
  have hlt : 1 < A.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlt
  refine ⟨{a, b}, ?_, Finset.card_pair hab, hasDistinctDistances_pair hab⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ha
  · exact hb

private lemma power_sandwich_of_tendsto_log_ratio {d : ℕ} {α : ℝ}
    (htend : Tendsto (fun n : ℕ => Real.log (F d n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 α)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (α - ε) ≤ (F d n : ℝ) ∧ (F d n : ℝ) ≤ (n : ℝ) ^ (α + ε) := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend ε hε
  rw [Filter.eventually_atTop]
  refine ⟨max 2 N₀, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left 2 N₀) hn
  have hnN0 : N₀ ≤ n := le_trans (le_max_right 2 N₀) hn
  have hdist := hN₀ n hnN0
  rw [Real.dist_eq, abs_lt] at hdist
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hF2 : 2 ≤ F d n := two_le_F hn2
  have hF_pos : (0 : ℝ) < (F d n : ℝ) := by exact_mod_cast (by omega : 0 < F d n)
  have hlo_div : α - ε ≤ Real.log (F d n : ℝ) / Real.log (n : ℝ) := by linarith
  have hhi_div : Real.log (F d n : ℝ) / Real.log (n : ℝ) ≤ α + ε := by linarith
  have hlo_log : Real.log (n : ℝ) * (α - ε) ≤ Real.log (F d n : ℝ) := by
    have := (le_div_iff₀ hlog_pos).mp hlo_div
    linarith
  have hhi_log : Real.log (F d n : ℝ) ≤ Real.log (n : ℝ) * (α + ε) := by
    have := (div_le_iff₀ hlog_pos).mp hhi_div
    linarith
  constructor
  · rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_log hF_pos]
    exact Real.exp_le_exp.mpr hlo_log
  · rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_log hF_pos]
    exact Real.exp_le_exp.mpr hhi_log

/-- Planar logarithmic growth exponent (`d = 2`) for Erdős Problem 1208. -/
def H1 : Prop :=
  ∃ α : ℝ, Tendsto (fun n : ℕ => Real.log (F 2 n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 α)

/-- Higher-dimensional logarithmic growth exponents (`3 ≤ d`) for Erdős Problem 1208. -/
def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d →
    ∃ α : ℝ, Tendsto (fun n : ℕ => Real.log (F d n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 α)

theorem main : H1 → H2 → type_of% @OMA.S_erdos_1208.main := by
  intro h1 h2 d hd
  by_cases hd2 : d = 2
  · subst hd2
    obtain ⟨α, hα⟩ := h1
    exact ⟨α, power_sandwich_of_tendsto_log_ratio hα⟩
  · obtain ⟨α, hα⟩ := h2 d (by omega)
    exact ⟨α, power_sandwich_of_tendsto_log_ratio hα⟩

end OMA.R_erdos_1208_R2
