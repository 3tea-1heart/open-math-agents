import OMAStatements.S_arxiv_2410_16830

-- Reduction arxiv-2410.16830.R3 of Random spanning trees in random environment
-- Credit: @PythonProgrammer77
-- See the proof manuscript for the kernel construction and the conditional tree law.
-- https://gist.github.com/PythonProgrammer77/200723c0bc1ba7a6a54d897e3cbfe576

namespace OMA.R_arxiv_2410_16830_R3

open Filter MeasureTheory
open scoped Topology Classical

/-- Deterministic weighted-tree estimate (Section 2.1). A graph on about n^z
vertices with the specified cut and degree bounds has a tree diameter near n^(z/2).
There is no disorder average in this step. -/
def H1 : Prop :=
  let law := fun (m : ℕ) (c : Sym2 (Fin m) → ℝ) (P : ℕ → Prop) =>
    let trees := (Finset.univ : Finset (SimpleGraph (Fin m))).filter SimpleGraph.IsTree
    let wt := fun (T : SimpleGraph (Fin m)) =>
      ∏ e ∈ (Finset.univ : Finset (Sym2 (Fin m))).filter (· ∈ T.edgeSet), c e
    (∑ T ∈ trees.filter (fun T => P T.diam), wt T) / (∑ T ∈ trees, wt T)
  let good := fun (n : ℕ) (z e a : ℝ) (m : ℕ) (c : Sym2 (Fin m) → ℝ) =>
    0 < m ∧ m ≤ n ∧ (n : ℝ) ^ (z - e) ≤ m ∧ (m : ℝ) ≤ (n : ℝ) ^ (z + e) ∧
    (∀ p, 0 ≤ c p) ∧
    (∀ i : Fin m, (∑ j : Fin m, c s(i,j)) ≤ (n : ℝ) ^ a) ∧
    (∀ S : Finset (Fin m), 2 * S.card ≤ m →
      (S.card : ℝ) * (n : ℝ) ^ (-a) ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, c s(i,j))
  ∀ z : ℝ, 0 < z → z ≤ 1 → ∀ e : ℝ, 0 < e → 8 * e < z →
    ∃ a : ℝ, 0 < a ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    ∀ (m : ℕ) (c : Sym2 (Fin m) → ℝ), good n z e a m c →
      1 - δ ≤ law m c (fun k =>
        (n : ℝ) ^ (z / 2 - e) ≤ k ∧ (k : ℝ) ≤ (n : ℝ) ^ (z / 2 + e))

/-- Transfer through the conditioned network (Sections 3 through 7).
Test any diameter event P. The comparison event on the smaller network requires
P throughout the possible range after chain lengths are restored. The network
may depend on P, so the statement also applies to mixtures of networks. -/
def H2 : Prop :=
  let avg := fun (n : ℕ) (b : ℝ) (P : ℕ → Prop) =>
    let trees := (Finset.univ : Finset (SimpleGraph (Fin n))).filter SimpleGraph.IsTree
    let w := fun (ω : Sym2 (Fin n) → ℝ) (T : SimpleGraph (Fin n)) =>
      Real.exp (-b * ∑ e ∈ (Finset.univ : Finset (Sym2 (Fin n))).filter (· ∈ T.edgeSet), ω e)
    ∫ ω in {ω : Sym2 (Fin n) → ℝ | ∀ e, ω e ∈ Set.Icc (0 : ℝ) 1},
      (∑ T ∈ trees.filter (fun T => P T.diam), w ω T) / (∑ T ∈ trees, w ω T)
  let law := fun (m : ℕ) (c : Sym2 (Fin m) → ℝ) (P : ℕ → Prop) =>
    let trees := (Finset.univ : Finset (SimpleGraph (Fin m))).filter SimpleGraph.IsTree
    let wt := fun (T : SimpleGraph (Fin m)) =>
      ∏ e ∈ (Finset.univ : Finset (Sym2 (Fin m))).filter (· ∈ T.edgeSet), c e
    (∑ T ∈ trees.filter (fun T => P T.diam), wt T) / (∑ T ∈ trees, wt T)
  let good := fun (n : ℕ) (z e a : ℝ) (m : ℕ) (c : Sym2 (Fin m) → ℝ) =>
    0 < m ∧ m ≤ n ∧ (n : ℝ) ^ (z - e) ≤ m ∧ (m : ℝ) ≤ (n : ℝ) ^ (z + e) ∧
    (∀ p, 0 ≤ c p) ∧
    (∀ i : Fin m, (∑ j : Fin m, c s(i,j)) ≤ (n : ℝ) ^ a) ∧
    (∀ S : Finset (Fin m), 2 * S.card ≤ m →
      (S.card : ℝ) * (n : ℝ) ^ (-a) ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, c s(i,j))
  ∀ (β : ℕ → ℝ), (∀ n, 0 ≤ β n) →
  ∀ γ : ℝ, 0 ≤ γ → γ < 1 / 3 →
    (γ = 0 ∨ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 + γ - ε) ≤ β n) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, β n ≤ (n : ℝ) ^ (1 + γ + ε)) →
    let z := 1 - 3 * γ
    ∀ e : ℝ, 0 < e → 8 * e < z → ∀ a : ℝ, 0 < a → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop, ∀ P : ℕ → Prop,
      ∃ (m : ℕ) (c : Sym2 (Fin m) → ℝ), good n z e a m c ∧
        law m c (fun k => (n : ℝ) ^ (z / 4) ≤ k ∧
          ∀ d : ℕ, (n : ℝ) ^ (γ - e) * k ≤ d →
            (d : ℝ) ≤ (n : ℝ) ^ (γ + e) * k → P d) - δ ≤ avg n (β n) P ∧
        avg n (β n) P ≤ 1

/-- Uniform tail bound above a threshold just below the high endpoint
(Section 7.1, use s = n^(-1/3 + 2ρ)). -/
def H3 : Prop :=
  let avg := fun (n : ℕ) (b : ℝ) (P : ℕ → Prop) =>
    let trees := (Finset.univ : Finset (SimpleGraph (Fin n))).filter SimpleGraph.IsTree
    let w := fun (ω : Sym2 (Fin n) → ℝ) (T : SimpleGraph (Fin n)) =>
      Real.exp (-b * ∑ e ∈ (Finset.univ : Finset (Sym2 (Fin n))).filter (· ∈ T.edgeSet), ω e)
    ∫ ω in {ω : Sym2 (Fin n) → ℝ | ∀ e, ω e ∈ Set.Icc (0 : ℝ) 1},
      (∑ T ∈ trees.filter (fun T => P T.diam), w ω T) / (∑ T ∈ trees, w ω T)
  ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, (n : ℝ) ^ (4 / 3 - ρ) ≤ b →
      |avg n b (fun k => (n : ℝ) ^ (1 / 3 - ε) ≤ k ∧
        (k : ℝ) ≤ (n : ℝ) ^ (1 / 3 + ε)) - 1| ≤ δ

lemma law_mono :
    let law := fun (m : ℕ) (c : Sym2 (Fin m) → ℝ) (P : ℕ → Prop) =>
      let trees := (Finset.univ : Finset (SimpleGraph (Fin m))).filter SimpleGraph.IsTree
      let wt := fun (T : SimpleGraph (Fin m)) =>
        ∏ e ∈ (Finset.univ : Finset (Sym2 (Fin m))).filter (· ∈ T.edgeSet), c e
      (∑ T ∈ trees.filter (fun T => P T.diam), wt T) / (∑ T ∈ trees, wt T)
    ∀ (m : ℕ) (c : Sym2 (Fin m) → ℝ), (∀ p, 0 ≤ c p) →
    ∀ P Q : ℕ → Prop, (∀ k, P k → Q k) → law m c P ≤ law m c Q := by
  intro law m c hc P Q h
  dsimp only [law]
  apply div_le_div_of_nonneg_right
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro T ht
      obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨ht1, h T.diam ht2⟩
    · exact fun _ _ _ => Finset.prod_nonneg fun p _ => hc p
  · exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun p _ => hc p

lemma lift_window {x γ z e ε : ℝ} (hx : 1 ≤ x) (hz : z = 1 - 3 * γ)
    (he0 : 0 < e) (he : 8 * e < z) (he' : 2 * e ≤ ε) (k : ℕ)
    (hk : x ^ (z / 2 - e) ≤ k ∧ (k : ℝ) ≤ x ^ (z / 2 + e)) :
    x ^ (z / 4) ≤ k ∧ ∀ d : ℕ, x ^ (γ - e) * k ≤ d → (d : ℝ) ≤ x ^ (γ + e) * k →
      x ^ (1 / 2 - γ / 2 - ε) ≤ d ∧ (d : ℝ) ≤ x ^ (1 / 2 - γ / 2 + ε) := by
  have hx' : 0 < x := by linarith
  refine ⟨(Real.rpow_le_rpow_of_exponent_le hx ?_).trans hk.1, ?_⟩
  · linarith
  intro d h₁ h₂
  constructor
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_left hk.1
        (Real.rpow_nonneg hx'.le (γ - e))).trans h₁)
    rw [← Real.rpow_add hx']
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  · refine le_trans (h₂.trans (mul_le_mul_of_nonneg_left hk.2
        (Real.rpow_nonneg hx'.le (γ + e)))) ?_
    rw [← Real.rpow_add hx']
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)

set_option maxHeartbeats 1200000 in
lemma below_transition (h₁ : H1) (h₂ : H2) :
    let avg := fun (n : ℕ) (b : ℝ) (P : ℕ → Prop) =>
      let trees := (Finset.univ : Finset (SimpleGraph (Fin n))).filter SimpleGraph.IsTree
      let w := fun (ω : Sym2 (Fin n) → ℝ) (T : SimpleGraph (Fin n)) =>
        Real.exp (-b * ∑ e ∈ (Finset.univ : Finset (Sym2 (Fin n))).filter (· ∈ T.edgeSet), ω e)
      ∫ ω in {ω : Sym2 (Fin n) → ℝ | ∀ e, ω e ∈ Set.Icc (0 : ℝ) 1},
        (∑ T ∈ trees.filter (fun T => P T.diam), w ω T) / (∑ T ∈ trees, w ω T)
    ∀ (β : ℕ → ℝ), (∀ n, 0 ≤ β n) →
    ∀ γ : ℝ, 0 ≤ γ → γ < 1 / 3 →
    (γ = 0 ∨ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 + γ - ε) ≤ β n) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, β n ≤ (n : ℝ) ^ (1 + γ + ε)) →
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => avg n (β n) (fun k =>
      (n : ℝ) ^ (1 / 2 - γ / 2 - ε) ≤ k ∧
      (k : ℝ) ≤ (n : ℝ) ^ (1 / 2 - γ / 2 + ε))) atTop (𝓝 1) := by
  intro avg β hβ γ hg hg' hlo hhi ε hε
  let z := 1 - 3 * γ
  have hz : 0 < z := by dsimp [z]; linarith
  have hz' : z ≤ 1 := by dsimp [z]; linarith
  let e := min (z / 16) (ε / 4)
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have he1 : 8 * e < z := by
    have : e ≤ z / 16 := min_le_left _ _
    linarith
  have he2 : 2 * e ≤ ε := by
    have : e ≤ ε / 4 := min_le_right _ _
    linarith
  obtain ⟨a, ha, hm⟩ := h₁ z hz hz' e he he1
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have hd : 0 < δ / 3 := by positivity
  filter_upwards [hm _ hd, h₂ β hβ γ hg hg' hlo hhi e he he1 a ha _ hd,
    eventually_ge_atTop (1 : ℕ)] with n hsmall htransfer hn
  let P := fun k : ℕ => (n : ℝ) ^ (1 / 2 - γ / 2 - ε) ≤ k ∧
    (k : ℝ) ≤ (n : ℝ) ^ (1 / 2 - γ / 2 + ε)
  obtain ⟨m, c, hgood, hlow, hupp⟩ := htransfer P
  have hl := (hsmall m c hgood).trans
    (law_mono m c hgood.2.2.2.2.1 _ _
      (lift_window (x := (n : ℝ)) (γ := γ) (by exact_mod_cast hn) rfl he he1 he2))
  change dist (avg n (β n) P) 1 < δ
  rw [Real.dist_eq, abs_lt]
  have lower : 1 - δ / 3 - δ / 3 ≤ avg n (β n) P :=
    (sub_le_sub hl (le_refl _)).trans hlow
  constructor <;> linarith only [lower, hupp, hδ]

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2410_16830.main := by
  intro h₁ h₂ h₃ β hβ
  refine ⟨?_, ?_, ?_⟩
  · intro hup ε hε
    have h := below_transition h₁ h₂ β hβ 0 (by norm_num) (by norm_num)
      (Or.inl rfl) (by intro η hη; rw [add_zero]; exact hup η hη) ε hε
    rw [show (1/2:ℝ) - 0/2 = 1/2 by norm_num] at h
    exact h
  · intro γ hg hg' ha hb ε hε
    exact below_transition h₁ h₂ β hβ γ hg.le hg' (Or.inr ha) hb ε hε
  · intro ha ε hε
    obtain ⟨ρ, hρ, hh⟩ := h₃ ε hε
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [hh (δ / 2) (by positivity), ha ρ hρ] with n ht hn
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (ht (β n) hn) (by linarith)

end OMA.R_arxiv_2410_16830_R3
