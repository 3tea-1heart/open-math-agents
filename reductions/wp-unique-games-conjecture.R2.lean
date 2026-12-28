import OMAStatements.S_wp_unique_games_conjecture

/-!
# Monotonicity and Dyadic Gap-Amplification Reduction for the Unique Games Conjecture

Unconditionally proves monotonicity of `GapNPHard k c s` in the completeness/soundness thresholds
(`c₁ ≤ c₂` and `s₂ ≤ s₁` imply `GapNPHard k c₂ s₂ → GapNPHard k c₁ s₁`), reducing the
two-parameter continuous quantifier `∀ ε δ ∈ (0, ε₀)` to a single discrete dyadic parameter
`m ≥ 2` with symmetric gap `(1 - 2⁻ᵐ, 2⁻ᵐ)`, and decomposes the Unique Games Conjecture into:
- `H1`: base symmetric-gap NP-hardness at `(3/4, 1/4)` (`m = 2`);
- `H2`: inductive dyadic gap amplification from `(1 - 2⁻ᵐ, 2⁻ᵐ)` to `(1 - 2⁻⁽ᵐ⁺¹⁾, 2⁻⁽ᵐ⁺¹⁾)`.
-/

namespace OMA.R_wp_unique_games_conjecture_R2

open OMA.S_wp_unique_games_conjecture

private lemma gapNPHard_mono {k : ℕ} {c₁ c₂ s₁ s₂ : ℝ}
    (hc : c₁ ≤ c₂) (hs : s₂ ≤ s₁) (h : GapNPHard k c₂ s₂) :
    GapNPHard k c₁ s₁ := by
  intro L hL
  obtain ⟨f, hpoly, hgap⟩ := h L hL
  refine ⟨f, hpoly, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    obtain ⟨a, ha⟩ := (hgap x).1 hx
    exact ⟨a, le_trans hc ha⟩
  · intro hnx a
    exact le_trans ((hgap x).2 hnx a) hs

/-- Base symmetric-gap NP-hardness: `(3/4, 1/4)`-gap Unique Games is NP-hard for some alphabet size `k`. -/
def H1 : Prop :=
  ∃ k : ℕ, GapNPHard k ((3 : ℝ) / 4) ((1 : ℝ) / 4)

/-- Dyadic gap amplification step: NP-hardness at symmetric gap `(1 - 2⁻ᵐ, 2⁻ᵐ)` implies
NP-hardness at `(1 - 2⁻⁽ᵐ⁺¹⁾, 2⁻⁽ᵐ⁺¹⁾)` for every `m ≥ 2`. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (∃ k : ℕ, GapNPHard k (1 - 1 / (2 : ℝ) ^ m) (1 / (2 : ℝ) ^ m)) →
    (∃ k' : ℕ, GapNPHard k' (1 - 1 / (2 : ℝ) ^ (m + 1)) (1 / (2 : ℝ) ^ (m + 1)))

theorem main : H1 → H2 → type_of% @OMA.S_wp_unique_games_conjecture.main := by
  intro h1 h2
  have hdyadic : ∀ m : ℕ, 2 ≤ m →
      ∃ k : ℕ, GapNPHard k (1 - 1 / (2 : ℝ) ^ m) (1 / (2 : ℝ) ^ m) := by
    intro m hm
    induction m with
    | zero => omega
    | succ n ih =>
      by_cases hn : n = 1
      · subst hn
        obtain ⟨k, hk⟩ := h1
        refine ⟨k, ?_⟩
        convert hk using 1 <;> norm_num
      · have hn2 : 2 ≤ n := by omega
        exact h2 n hn2 (ih hn2)
  refine ⟨(1 : ℝ) / 4, by norm_num, ?_⟩
  intro ε δ hε _ hδ _
  set η : ℝ := min ε δ
  have hη_pos : 0 < η := lt_min hε hδ
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hη_pos (show ((1 : ℝ) / 2) < 1 by norm_num)
  let m : ℕ := max 2 r
  have hm2 : 2 ≤ m := le_max_left 2 r
  have hmr : r ≤ m := le_max_right 2 r
  have hpow_le : (1 : ℝ) / (2 : ℝ) ^ m ≤ η := by
    have h1' : (1 : ℝ) / (2 : ℝ) ^ m = ((1 : ℝ) / 2) ^ m := by
      rw [one_div_pow]
    have h2' : ((1 : ℝ) / 2) ^ m ≤ ((1 : ℝ) / 2) ^ r :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hmr
    linarith
  have hε_ge : (1 : ℝ) / (2 : ℝ) ^ m ≤ ε := le_trans hpow_le (min_le_left ε δ)
  have hδ_ge : (1 : ℝ) / (2 : ℝ) ^ m ≤ δ := le_trans hpow_le (min_le_right ε δ)
  obtain ⟨k, hk⟩ := hdyadic m hm2
  exact ⟨k, gapNPHard_mono (by linarith) hε_ge hk⟩

end OMA.R_wp_unique_games_conjecture_R2
