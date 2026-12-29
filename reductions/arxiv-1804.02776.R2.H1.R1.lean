import OMAReductions.R_arxiv_1804_02776_R2

/-! Remove holding mass, normalize the walk, and pass from tests to infima. -/
namespace OMA.R_arxiv_1804_02776_R2_H1_R1
open OMA.S_arxiv_1804_02776

/-- Nonemptiness of the two unit test spaces. -/
def H1 : Prop :=
  ∀ k n : ℕ, 4 ≤ k → k + 2 ≤ n →
    (∃ f : Permutation n → ℝ, (∑ g, f g ^ 2) = 1 ∧
      (∑ g, f g) = 0 ∧ (∑ g, permutationSign g * f g) = 0) ∧
    (∃ u : OrderedTuple k n → ℝ, (∑ v, u v ^ 2) = 1 ∧ (∑ v, u v) = 0)

/-- Compare individual tests only for symmetric probability measures without holding. -/
def H2 : Prop :=
  ∃ k : ℕ, k % 2 = 0 ∧ ∃ (c : ℝ) (N : ℕ), 4 ≤ k ∧ 0 < c ∧ c < 1 ∧ k + 2 ≤ N ∧
    ∀ n ≥ N, ∀ p : Permutation n → ℝ, (∀ σ, 0 ≤ p σ) → (∀ σ, p σ = p σ⁻¹) →
    p 1 = 0 → (∑ σ, p σ) = 1 →
    ∀ f : Permutation n → ℝ, (∑ g, f g ^ 2) = 1 → (∑ g, f g) = 0 →
    (∑ g, permutationSign g * f g) = 0 →
    ∃ (b : Bool) (u : OrderedTuple k n → ℝ), (∑ v, u v ^ 2) = 1 ∧ (∑ v, u v) = 0 ∧
      c * (∑ σ, p σ * ∑ v, (u (tupleAction σ v) -
        (if b then permutationSign σ else 1) * u v) ^ 2) ≤
      ∑ σ, p σ * ∑ g, (f (g * σ) - f g) ^ 2

theorem main : H1 → H2 → OMA.R_arxiv_1804_02776_R2.H1 := by
  classical
  rintro tests ⟨k, even, c, N, hk, hc, hc1, hN, compare⟩
  refine ⟨k, even, c, N, hk, hc, hc1, hN, ?_⟩
  intro n hn w hw sym
  obtain ⟨⟨f₀, norm₀, adm₀⟩, ⟨u₀, un₀, uz₀⟩⟩ := tests k n hk (hN.trans hn)
  unfold regularGap gap
  refine le_csInf ⟨_, f₀, norm₀, adm₀, rfl⟩ ?_
  rintro _ ⟨f, norm, ⟨mean, sign⟩, rfl⟩
  let R := fun σ : Permutation n => ∑ g, (f (g * σ) - f g) ^ 2
  let T := fun (b : Bool) (u : OrderedTuple k n → ℝ) (σ : Permutation n) =>
    ∑ v, (u (tupleAction σ v) - (if b then permutationSign σ else 1) * u v) ^ 2
  have rid : R 1 = 0 := by simp [R]
  have tid (b u) : T b u 1 = 0 := by
    have fixed (v : OrderedTuple k n) : tupleAction 1 v = v := by ext; rfl
    simp [T, fixed, permutationSign]
  let z := fun σ : Permutation n => if σ = 1 then (0 : ℝ) else w σ
  have hz (σ) : 0 ≤ z σ := by unfold z; split; exact le_rfl; exact hw _
  let t := ∑ σ, z σ
  have strip (a : Permutation n → ℝ) (ha : a 1 = 0) :
      (∑ σ, w σ * a σ) = ∑ σ, z σ * a σ := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h : σ = 1
    · simp [h, ha, z]
    · simp [z, h]
  have transfer : ∃ (b : Bool) (u : OrderedTuple k n → ℝ),
      (∑ v, u v ^ 2) = 1 ∧ (∑ v, u v) = 0 ∧
      c * (∑ σ, w σ * T b u σ) ≤ ∑ σ, w σ * R σ := by
    by_cases ht : t = 0
    · have zero := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
          (f := z) (fun σ _ => hz σ)).mp ht
      have allZ (σ) := zero σ (Finset.mem_univ σ)
      refine ⟨false, u₀, un₀, uz₀, ?_⟩
      rw [strip _ (tid _ _), strip _ rid]
      simp [allZ]
    have pos : 0 < t := lt_of_le_of_ne (Finset.sum_nonneg fun σ _ => hz σ) (Ne.symm ht)
    let p := fun σ => z σ / t
    have ps (σ) : p σ = p σ⁻¹ := by
      by_cases h : σ = 1
      · simp [h]
      · simp only [p, z, inv_eq_one, if_neg h, sym σ]
    have total : ∑ σ, p σ = 1 := by
      unfold p
      rw [← Finset.sum_div]
      exact div_self ht
    obtain ⟨b, u, hu, hz', h⟩ := compare n hn p (fun σ => div_nonneg (hz σ) pos.le)
      ps (by simp [p, z]) total f norm mean sign
    have scale (a : Permutation n → ℝ) (ha : a 1 = 0) :
        (∑ σ, w σ * a σ) = t * ∑ σ, p σ * a σ := by
      rw [strip a ha, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← mul_assoc, show t * p σ = z σ by unfold p; field_simp]
    refine ⟨b, u, hu, hz', ?_⟩
    rw [scale _ (tid _ _), scale _ rid, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h pos.le
  obtain ⟨b,u,hu,hu0,he⟩ := transfer
  have upper : tupleGap k w b ≤ (∑ σ, w σ * T b u σ) / 2 := by
    unfold tupleGap gap
    refine csInf_le ?_ ⟨u, hu, hu0, rfl⟩
    refine ⟨0, ?_⟩
    rintro _ ⟨v, _, _, rfl⟩
    exact div_nonneg (Finset.sum_nonneg fun σ _ =>
      mul_nonneg (hw σ) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by norm_num)
  have pick : min (tupleGap k w false) (tupleGap k w true) ≤ tupleGap k w b := by
    cases b
    · exact min_le_left _ _
    · exact min_le_right _ _
  refine le_trans (mul_le_mul_of_nonneg_left (pick.trans upper) hc.le) ?_
  simp only [one_mul, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right he (by norm_num)

end OMA.R_arxiv_1804_02776_R2_H1_R1
