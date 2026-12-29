import OMAStatements.S_arxiv_2411_06953

-- Reduction arxiv-2411.06953.R3 of Almost Regular Closedness of the Connectedness Locus for Pairs of Affine Maps on $\mathbb{R}^2$
-- Credit: @SirMacke
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The helpers in the first `LocusApproximation` sections (continuity, single-coefficient edits, the
diagonal case, good edits, non-isolated zeros) are taken from the reduction arxiv-2411.06953.R2 by
@rothsa, which in turn builds on arxiv-2411.06953.R1 by @romechenko and on Rosler,
arXiv:2411.06953, Section 6.

New here, for the same-sign case that is still open in R1 and R2:
* every pair with `|s t| > 1/2` is in the locus (pigeonhole on `{0,1}`-words and compactness), so
  no pair with `1/2 ≤ |s t|` is isolated;
* for `0 < s < t < 1` and `s t < 1/2`, an `ℓ²` form of Jensen's inequality at radius `√(4/5)`,
  sharpened by the first coefficient, shows that no witness touches zero at the smaller root `s`,
  and that a witness touching zero at `t` forces `7/10 < t`;
* hence a remaining witness changes sign at `s`, touches zero at `t` with a prescribed sign, and
  has a constant tail, so `s` and `t` are roots of an integer polynomial. This is `H1`.
`H2` is the opposite-sign case, word for word hypothesis H2 of arxiv-2411.06953.R2, whose proof
is already on main (@longvvy, @sobrien032). It is not new and only appears because proofs cannot
be imported here.
-/

open Filter Set
open scoped Topology

namespace LocusApproximation

section

variable (series : (ℕ → ℤ) → ℝ → ℝ)

private theorem norm_coefficient (a : ℕ → ℤ) (ha : (∀ n, -1 ≤ a n ∧ a n ≤ 1)) (n : ℕ) :
    |(a n : ℝ)| ≤ 1 := by
  apply abs_le.mpr
  exact ⟨by exact_mod_cast (ha n).1, by exact_mod_cast (ha n).2⟩

private theorem term_bound (a : ℕ → ℤ) (ha : (∀ n, -1 ≤ a n ∧ a n ≤ 1)) (x R : ℝ)
    (h : |x| ≤ R) (n : ℕ) : ‖(a n : ℝ) * x ^ (n + 1)‖ ≤ R ^ (n + 1) := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc
    _ ≤ 1 * |x| ^ (n + 1) := mul_le_mul_of_nonneg_right (norm_coefficient a ha n) (by positivity)
    _ ≤ _ := by simpa using pow_le_pow_left₀ (abs_nonneg x) h (n+1)

private theorem powers_summable {R : ℝ} (hR : 0 ≤ R) (hR' : R < 1) :
    Summable (fun n : ℕ => R ^ (n + 1)) := by
  simpa only [pow_succ'] using (summable_geometric_of_lt_one hR hR').mul_left R

private theorem terms_summable (a : ℕ → ℤ) (ha : (∀ n, -1 ≤ a n ∧ a n ≤ 1)) (x : ℝ) (hx : |x| < 1) :
    Summable (fun n : ℕ => (a n : ℝ) * x ^ (n + 1)) :=
  (powers_summable (abs_nonneg _) hx).of_norm_bounded (term_bound a ha x |x| le_rfl)

private theorem continuousOn_series
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) (a : ℕ → ℤ) (ha : (∀ n, -1 ≤ a n ∧ a n ≤ 1)) (l r : ℝ)
    (hl : |l| < 1) (hr : |r| < 1) : ContinuousOn (series a) (Icc l r) := by
  let R := max |l| |r|
  have hR : 0 ≤ R := (abs_nonneg l).trans (le_max_left ..)
  have hR' : R < 1 := max_lt hl hr
  have hBound (x : ℝ) (hx : x ∈ Icc l r) : |x| ≤ R := by
    apply abs_le.mpr
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le l).trans hx.1),
      hx.2.trans ((le_abs_self r).trans (le_max_right _ _))⟩
  have he : series a = _ := funext (series_eq a)
  rw [he]
  apply continuousOn_const.add
  apply continuousOn_tsum (u := fun n => R ^ (n + 1))
  · intro i
    exact ((continuous_const : Continuous fun _ : ℝ => (a i : ℝ)).mul
      (continuous_id.pow (i+1))).continuousOn
  · exact powers_summable hR hR'
  · exact fun n x hx => term_bound a ha x R (hBound x hx) n

private theorem edit_series
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) (a b : ℕ → ℤ)
    (ha : ∀ i, -1 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, -1 ≤ b i ∧ b i ≤ 1)
    (n : ℕ) (hab : ∀ i, i ≠ n → b i = a i) (x : ℝ) (hx : |x| < 1) :
    series b x - series a x = ((b n : ℝ) - a n) * x ^ (n + 1) := by
  have hsum := (terms_summable b hb x hx).tsum_sub (terms_summable a ha x hx)
  rw [tsum_eq_single n] at hsum
  · simp only [series_eq]
    calc
      _ = (∑' i, (b i : ℝ) * x^(i+1)) - (∑' i, (a i : ℝ) * x^(i+1)) := by ring
      _ = _ := by rw [← hsum]; ring
  · intro i hi
    rw [hab i hi, sub_self]

private theorem edits_small
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) (a : ℕ → ℤ) (ha : ∀ i, -1 ≤ a i ∧ a i ≤ 1)
    (x : ℝ) (hx : |x| < 1) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ → ℤ, (∀ i, -1 ≤ b i ∧ b i ≤ 1) →
      (∀ i, i ≠ n → b i = a i) → |series b x - series a x| < η := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg x) hx).eventually
    (gt_mem_nhds (show 0 < η / 2 by positivity))
  filter_upwards [h] with n hn b hb hab
  rw [edit_series series series_eq a b ha hb n hab x hx, abs_mul, abs_pow, pow_succ]
  have hn' : |x|^n < η/2 := hn
  have hd : |(b n : ℝ) - a n| ≤ 2 := by
    calc
      _ ≤ |(b n : ℝ)| + |(a n : ℝ)| := abs_sub _ _
      _ ≤ 2 := by linarith [norm_coefficient b hb n, norm_coefficient a ha n]
  calc
    _ ≤ 2 * |x|^n := by
      gcongr
      exact mul_le_of_le_one_right (by positivity) hx.le
    _ < η := by linarith

private theorem sign_preserved {x y : ℝ} (h : |y-x| < |x|) :
    (0 < x → 0 < y) ∧ (x < 0 → y < 0) := by
  constructor
  · intro hx
    rw [abs_of_pos hx, abs_lt] at h
    linarith
  · intro hx
    rw [abs_of_neg hx, abs_lt] at h
    linarith

end

end LocusApproximation

namespace LocusApproximation

private theorem digit_expansion {r : ℝ} (hr : 1/2 ≤ r) (hr₁ : r < 1) :
    ∃ digits : ℕ → ℤ, (∀ n, digits n = 0 ∨ digits n = 1) ∧
      (∑' n : ℕ, (digits n : ℝ) * r ^ (n + 1)) = 1 := by
  classical
  let pick (z : ℝ) : ℤ := if r ≤ z then 1 else 0
  let carry : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) (1 : ℝ) (fun _ z => z / r - (pick z : ℝ))
  let digits (n : ℕ) := pick (carry n)
  have digits_cases (n : ℕ) : digits n = 0 ∨ digits n = 1 := by
    rcases le_or_gt r (carry n) with h | h
    · exact Or.inr (by simp [digits,pick,h])
    · exact Or.inl (by simp [digits,pick,not_le_of_gt h])
  have carry_bounds (n : ℕ) : 0 ≤ carry n ∧ carry n ≤ r / (1-r) := by
    let M := r / (1-r)
    have hpos : 0 < r := by linarith
    have hden : 0 < 1-r := by linarith
    have hM : 1 ≤ M := (le_div_iff₀ hden).mpr (by linarith)
    have he : M / r = M+1 := by
      dsimp only [M]
      field_simp
      ring
    induction n with
    | zero => exact ⟨zero_le_one,hM⟩
    | succ n ih =>
      rw [show carry (n+1) = carry n / r - (pick (carry n) : ℝ) from rfl]
      rcases le_or_gt r (carry n) with h | h
      · simp only [pick, if_pos h, Int.cast_one]
        exact ⟨sub_nonneg.mpr ((le_div_iff₀ hpos).mpr (by simpa using h)), by
          have hb := div_le_div_of_nonneg_right ih.2 hpos.le
          rw [he] at hb
          linarith⟩
      · simp only [pick, if_neg (not_le_of_gt h), Int.cast_zero, sub_zero]
        exact ⟨div_nonneg ih.1 hpos.le,
          ((div_lt_iff₀ hpos).mpr (by simpa using h)).le.trans hM⟩
  have hr₀ : 0 < r := by linarith
  have carry_identity (n : ℕ) :
      (∑ k ∈ Finset.range n, (digits k : ℝ) * r ^ (k + 1)) + carry n * r ^ n = 1 := by
    induction n with
    | zero => simp [carry]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hstep : ((carry n / r - (digits n : ℝ)) * r ^ (n+1)) =
          carry n * r ^ n - (digits n : ℝ) * r ^ (n+1) := by
        rw [sub_mul]
        have he : (carry n / r) * r^(n+1) = carry n * r^n := by
          rw [pow_succ']
          field_simp
        rw [he]
      change (∑ k ∈ Finset.range n, (digits k : ℝ) * r ^ (k+1)) +
        (digits n : ℝ) * r ^ (n+1) +
        (carry n / r - (digits n : ℝ)) * r ^ (n+1) = 1
      rw [hstep]
      linarith
  have hs := terms_summable digits (fun i => by
    rcases digits_cases i with h | h <;> rw [h] <;> decide) r
    (by rwa [abs_of_pos hr₀])
  have hu : Tendsto (fun n : ℕ => (r / (1-r)) * r^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀.le hr₁).const_mul (r / (1-r))
  have hc : Tendsto (fun n : ℕ => carry n * r^n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    · exact fun n => mul_nonneg (carry_bounds n).1 (pow_nonneg hr₀.le n)
    · exact fun n => mul_le_mul_of_nonneg_right (carry_bounds n).2 (pow_nonneg hr₀.le n)
  have h := hs.hasSum.tendsto_sum_nat.add hc
  have he : (fun n : ℕ => (∑ k ∈ Finset.range n, (digits k : ℝ) * r^(k+1)) +
      carry n * r^n) = fun _ => 1 := funext (carry_identity)
  rw [he, add_zero] at h
  exact ⟨digits, digits_cases, tendsto_nhds_unique h tendsto_const_nhds⟩


section

variable (series : (ℕ → ℤ) → ℝ → ℝ)

private theorem root_lower_bound
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) (a : ℕ → ℤ) (ha : (∀ n, -1 ≤ a n ∧ a n ≤ 1)) (x : ℝ)
    (hx : |x| < 1) (hzero : series a x = 0) : 1/2 ≤ |x| := by
  have hnorm : ‖∑' n : ℕ, (a n : ℝ) * x^(n+1)‖ = 1 := by
    have hsum : (∑' n : ℕ, (a n : ℝ) * x^(n+1)) = -1 := by
      rw [series_eq] at hzero
      linarith
    rw [hsum, norm_neg, norm_one]
  have hgeom : (∑' n : ℕ, |x|^(n+1)) = |x| / (1-|x|) := by
    simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_lt_one (abs_nonneg _) hx, div_eq_mul_inv]
  have h := tsum_of_norm_bounded
    ((powers_summable (abs_nonneg _) hx).hasSum) (term_bound a ha x |x| le_rfl)
  rw [hnorm,hgeom] at h
  linarith [(le_div_iff₀ (sub_pos.mpr hx)).mp h]

private theorem diagonal_member
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) {x : ℝ} (hx₁ : 1/2 ≤ |x|) (hx₂ : |x| < 1) :
    ∃ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) ∧ series a x = 0 := by
  obtain ⟨digits,digits_cases,hExpansion⟩ := digit_expansion hx₁ hx₂
  let a : ℕ → ℤ := fun n => if 0 ≤ x then -digits n else -digits n * (-1)^(n+1)
  have ha : (∀ n, -1 ≤ a n ∧ a n ≤ 1) := by
    intro n
    rcases digits_cases n with h | h
    · simp [a,h]
    · by_cases hx : 0 ≤ x
      · simp [a,h,hx]
      · simp only [a,h,if_neg hx]
        rcases neg_one_pow_eq_or ℤ (n+1) with hp | hp <;> rw [hp] <;> decide
  have hterm (n : ℕ) :
      (a n : ℝ) * x^(n+1) = -((digits n : ℝ) * |x|^(n+1)) := by
    by_cases hx : 0 ≤ x
    · simp [a,hx,abs_of_nonneg hx]
    · have hab : x = -|x| := by rw [abs_of_neg (lt_of_not_ge hx),neg_neg]
      calc
        _ = -((digits n : ℝ) * (((-1 : ℝ) * x)^(n+1))) := by
          simp only [a,if_neg hx,Int.cast_mul,Int.cast_neg,Int.cast_pow,Int.cast_one,mul_pow]
          ring
        _ = _ := by rw [neg_one_mul, abs_of_neg (lt_of_not_ge hx)]
  have hz : series a x = 0 := by
    rw [series_eq]
    simp_rw [hterm]
    rw [tsum_neg, hExpansion]
    norm_num
  exact ⟨a,ha,hz⟩

theorem diagonal_accumulation
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) (x : ℝ) (hx : |x| < 1)
    (a : ℕ → ℤ) (ha : ∀ n, -1 ≤ a n ∧ a n ≤ 1) (hz : series a x = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y : ℝ, y ≠ x ∧ dist y x < ε ∧ |y| < 1 ∧
      ∃ b : ℕ → ℤ, (∀ n, -1 ≤ b n ∧ b n ≤ 1) ∧ series b y = 0 := by
  have hl := root_lower_bound series series_eq a ha x hx hz
  let δ := min ε (1-|x|) / 2
  have hδ : 0 < δ := div_pos (lt_min hε (sub_pos.mpr hx)) (by norm_num)
  have hδ₁ : δ < ε := by dsimp [δ]; linarith [min_le_left ε (1-|x|)]
  have hδ₂ : δ < 1-|x| := by dsimp [δ]; linarith [min_le_right ε (1-|x|)]
  let y := if 0 ≤ x then x + δ else x - δ
  have hy : |y| = |x| + δ := by
    by_cases hx' : 0 ≤ x
    · rw [show y = x+δ from if_pos hx', abs_of_nonneg (by linarith), abs_of_nonneg hx']
    · have hx'' := lt_of_not_ge hx'
      rw [show y = x-δ from if_neg hx', abs_of_neg (by linarith), abs_of_neg hx'']
      ring
  have hy' : |y| < 1 := by rw [hy]; linarith
  refine ⟨y,?_,?_,hy',diagonal_member series series_eq (by rw [hy]; linarith) hy'⟩
  · intro h
    rw [h] at hy
    linarith
  · rw [Real.dist_eq]
    by_cases hx' : 0 ≤ x
    · simpa [y,hx',abs_of_pos hδ] using hδ₁
    · simp only [y,if_neg hx']
      rw [show x-δ-x = -δ by ring, abs_neg, abs_of_pos hδ]
      exact hδ₁

end

end LocusApproximation


namespace LocusApproximation

section

variable (series : (ℕ → ℤ) → ℝ → ℝ)

theorem series_zero
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) (a : ℕ → ℤ) :
    series a 0 = 1 := by
  simp [series_eq]

theorem root_ne_zero
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) {a : ℕ → ℤ}
    {x : ℝ} (h : series a x = 0) : x ≠ 0 := by
  rintro rfl
  rw [series_zero series series_eq] at h
  exact one_ne_zero h

/-- Intermediate value theorem for the series between two points of the open unit interval. -/
theorem root_between
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) {b : ℕ → ℤ}
    (hb : ∀ n, -1 ≤ b n ∧ b n ≤ 1) {z w : ℝ} (hz : |z| < 1) (hw : |w| < 1)
    (h : series b z * series b w < 0) : ∃ z' ∈ Set.uIcc z w, series b z' = 0 := by
  have hc : ContinuousOn (series b) (Set.uIcc z w) := by
    rcases le_total z w with hzw | hzw
    · rw [Set.uIcc_of_le hzw]
      exact continuousOn_series series series_eq b hb z w hz hw
    · rw [Set.uIcc_of_ge hzw]
      exact continuousOn_series series series_eq b hb w z hw hz
  have h0 : (0 : ℝ) ∈ Set.uIcc (series b z) (series b w) := by
    rw [Set.mem_uIcc]
    rcases mul_neg_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inr ⟨h₂.le, h₁.le⟩
    · exact Or.inl ⟨h₁.le, h₂.le⟩
  obtain ⟨z', hz', hz0⟩ := intermediate_value_uIcc hc h0
  exact ⟨z', hz', hz0⟩

/-- Sign preservation at a fixed point under late single-coefficient edits. -/
theorem sign_kept
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) (a : ℕ → ℤ)
    (ha : ∀ n, -1 ≤ a n ∧ a n ≤ 1) {w : ℝ} (hw : |w| < 1) (hne : series a w ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ → ℤ, (∀ i, -1 ≤ b i ∧ b i ≤ 1) → (∀ i, i ≠ n → b i = a i) →
      0 < series a w * series b w := by
  filter_upwards [edits_small series series_eq a ha w hw _ (abs_pos.mpr hne)]
    with n hn b hb hab
  have h := hn b hb hab
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [abs_of_neg hneg, abs_lt] at h
    nlinarith
  · rw [abs_of_pos hpos, abs_lt] at h
    nlinarith

/-- A root of the edited series appears near `z` whenever the edited value at `z` is opposite
in sign to the original series at some nearby point. -/
theorem root_persist
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) (a : ℕ → ℤ)
    (ha : ∀ n, -1 ≤ a n ∧ a n ≤ 1) (z : ℝ) (η : ℝ) (hη : 0 < η) (hηz : η ≤ 1 - |z|) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ → ℤ, (∀ i, -1 ≤ b i ∧ b i ≤ 1) → (∀ i, i ≠ n → b i = a i) →
      (∃ w, |w - z| < η ∧ series a w * series b z < 0) →
      ∃ z', |z' - z| < η ∧ |z'| < 1 ∧ z' ≠ z ∧ series b z' = 0 := by
  classical
  have hnorm : ∀ w : ℝ, |w - z| < η → |w| < 1 := by
    intro w hw
    calc |w| = |(w - z) + z| := by ring_nf
      _ ≤ |w - z| + |z| := abs_add_le _ _
      _ < 1 := by linarith
  have hz : |z| < 1 := by linarith
  have EP : ∀ᶠ n : ℕ in atTop, ∀ b : ℕ → ℤ, (∀ i, -1 ≤ b i ∧ b i ≤ 1) →
      (∀ i, i ≠ n → b i = a i) →
      (∃ w, |w - z| < η ∧ 0 < series a w) → ∃ w, |w - z| < η ∧ 0 < series b w := by
    by_cases hP : ∃ w, |w - z| < η ∧ 0 < series a w
    · obtain ⟨w, hw, hpos⟩ := hP
      filter_upwards [sign_kept series series_eq a ha (hnorm w hw) hpos.ne'] with n hn b hb hab _
      exact ⟨w, hw, pos_of_mul_pos_right (hn b hb hab) hpos.le⟩
    · exact Eventually.of_forall fun n b _ _ h => absurd h hP
  have EN : ∀ᶠ n : ℕ in atTop, ∀ b : ℕ → ℤ, (∀ i, -1 ≤ b i ∧ b i ≤ 1) →
      (∀ i, i ≠ n → b i = a i) →
      (∃ w, |w - z| < η ∧ series a w < 0) → ∃ w, |w - z| < η ∧ series b w < 0 := by
    by_cases hN : ∃ w, |w - z| < η ∧ series a w < 0
    · obtain ⟨w, hw, hneg⟩ := hN
      filter_upwards [sign_kept series series_eq a ha (hnorm w hw) hneg.ne] with n hn b hb hab _
      refine ⟨w, hw, ?_⟩
      have := hn b hb hab
      nlinarith
    · exact Eventually.of_forall fun n b _ _ h => absurd h hN
  filter_upwards [EP, EN] with n hP hN b hb hab hex
  obtain ⟨w, hw, hprod⟩ := hex
  have hbz : series b z ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    exact lt_irrefl _ hprod
  have finish : ∀ w', |w' - z| < η → series b z * series b w' < 0 →
      ∃ z', |z' - z| < η ∧ |z'| < 1 ∧ z' ≠ z ∧ series b z' = 0 := by
    intro w' hw' hneg
    obtain ⟨z', hz', hz'0⟩ := root_between series series_eq hb hz (hnorm w' hw') hneg
    have hd : |z' - z| < η := lt_of_le_of_lt (Set.abs_sub_left_of_mem_uIcc hz') hw'
    refine ⟨z', hd, hnorm z' hd, ?_, hz'0⟩
    rintro rfl
    exact hbz hz'0
  rcases lt_or_gt_of_ne hbz with hneg | hpos
  · have hwpos : 0 < series a w := by nlinarith
    obtain ⟨w', hw', hpos'⟩ := hP b hb hab ⟨w, hw, hwpos⟩
    exact finish w' hw' (mul_neg_of_neg_of_pos hneg hpos')
  · have hwneg : series a w < 0 := by nlinarith
    obtain ⟨w', hw', hneg'⟩ := hN b hb hab ⟨w, hw, hwneg⟩
    exact finish w' hw' (mul_neg_of_pos_of_neg hpos hneg')

/-- A witness admitting infinitely many single-coefficient edits that cross zero at both roots
gives distinct nearby points of the locus. -/
theorem good_accumulation
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1))
    (p : ℝ × ℝ) (hp₁ : |p.1| < 1) (hp₂ : |p.2| < 1)
    (a : ℕ → ℤ) (ha : ∀ n, -1 ≤ a n ∧ a n ≤ 1)
    (hgood : ∃ᶠ n in atTop, ∃ b : ℕ → ℤ, ((∀ i, -1 ≤ b i ∧ b i ≤ 1) ∧ ∀ i, i ≠ n → b i = a i) ∧
      (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - p.1| < η ∧ series a w * series b p.1 < 0) ∧
      (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - p.2| < η ∧ series a w * series b p.2 < 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℝ × ℝ, q ≠ p ∧ dist q p < ε ∧ |q.1| < 1 ∧ |q.2| < 1 ∧
      ∃ b : ℕ → ℤ, (∀ i, -1 ≤ b i ∧ b i ≤ 1) ∧ series b q.1 = 0 ∧ series b q.2 = 0 := by
  set η := min ε (min (1 - |p.1|) (1 - |p.2|)) with hηdef
  have hη : 0 < η := lt_min hε (lt_min (sub_pos.mpr hp₁) (sub_pos.mpr hp₂))
  have hη₁ : η ≤ 1 - |p.1| := (min_le_right _ _).trans (min_le_left _ _)
  have hη₂ : η ≤ 1 - |p.2| := (min_le_right _ _).trans (min_le_right _ _)
  have h₁ := root_persist series series_eq a ha p.1 η hη hη₁
  have h₂ := root_persist series series_eq a ha p.2 η hη hη₂
  obtain ⟨n, ⟨b, ⟨hb, hab⟩, ho₁, ho₂⟩, hn₁, hn₂⟩ := (hgood.and_eventually (h₁.and h₂)).exists
  obtain ⟨x, hx, hx1, hxne, hx0⟩ := hn₁ b hb hab (ho₁ η hη)
  obtain ⟨y, hy, hy1, _, hy0⟩ := hn₂ b hb hab (ho₂ η hη)
  refine ⟨(x, y), ?_, ?_, hx1, hy1, b, hb, hx0, hy0⟩
  · intro h
    exact hxne (congrArg Prod.fst h)
  · rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨hx.trans_le (min_le_left _ _), hy.trans_le (min_le_left _ _)⟩

/-- If a root is not an isolated zero of some witness, nearby zeros of that witness give
distinct nearby points of the locus. -/
theorem nonisolated_accumulation
    (p : ℝ × ℝ) (hp₁ : |p.1| < 1) (hp₂ : |p.2| < 1)
    (a : ℕ → ℤ) (ha : ∀ n, -1 ≤ a n ∧ a n ≤ 1) (h₁ : series a p.1 = 0) (h₂ : series a p.2 = 0)
    (hiso : ¬ ∃ η : ℝ, 0 < η ∧ ∀ z : ℝ,
      (0 < |z - p.1| → |z - p.1| < η → series a z ≠ 0) ∧
      (0 < |z - p.2| → |z - p.2| < η → series a z ≠ 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℝ × ℝ, q ≠ p ∧ dist q p < ε ∧ |q.1| < 1 ∧ |q.2| < 1 ∧
      ∃ b : ℕ → ℤ, (∀ i, -1 ≤ b i ∧ b i ≤ 1) ∧ series b q.1 = 0 ∧ series b q.2 = 0 := by
  set η := min ε (min (1 - |p.1|) (1 - |p.2|)) with hηdef
  have hη : 0 < η := lt_min hε (lt_min (sub_pos.mpr hp₁) (sub_pos.mpr hp₂))
  have hη₁ : η ≤ 1 - |p.1| := (min_le_right _ _).trans (min_le_left _ _)
  have hη₂ : η ≤ 1 - |p.2| := (min_le_right _ _).trans (min_le_right _ _)
  have hηε : η ≤ ε := min_le_left _ _
  have hnorm : ∀ z w : ℝ, |w - z| < η → η ≤ 1 - |z| → |w| < 1 := by
    intro z w hw hz
    calc |w| = |(w - z) + z| := by ring_nf
      _ ≤ |w - z| + |z| := abs_add_le _ _
      _ < 1 := by linarith
  push Not at hiso
  obtain ⟨z, hz⟩ := hiso η hη
  by_cases hA : 0 < |z - p.1| ∧ |z - p.1| < η ∧ series a z = 0
  · obtain ⟨hpos, hlt, hz0⟩ := hA
    refine ⟨(z, p.2), ?_, ?_, hnorm p.1 z hlt hη₁, hp₂, a, ha, hz0, h₂⟩
    · intro h
      have : z = p.1 := congrArg Prod.fst h
      rw [this, sub_self, abs_zero] at hpos
      exact lt_irrefl _ hpos
    · rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨hlt.trans_le hηε, by simpa using hε⟩
  · have hB : 0 < |z - p.2| ∧ |z - p.2| < η ∧ series a z = 0 :=
      hz fun h1 h2 h3 => hA ⟨h1, h2, h3⟩
    obtain ⟨hpos, hlt, hz0⟩ := hB
    refine ⟨(p.1, z), ?_, ?_, hp₁, hnorm p.2 z hlt hη₂, a, ha, h₁, hz0⟩
    · intro h
      have : z = p.2 := congrArg Prod.snd h
      rw [this, sub_self, abs_zero] at hpos
      exact lt_irrefl _ hpos
    · rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨by simpa using hε, hlt.trans_le hηε⟩

end

end LocusApproximation

namespace AreaRegion

theorem mem_Dig {a : ℕ → ℤ} : a ∈ (Set.pi Set.univ fun _ => Set.Icc (-1) 1 : Set (ℕ → ℤ)) ↔ ∀ n, -1 ≤ a n ∧ a n ≤ 1 := by
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]

theorem isCompact_Dig : IsCompact (Set.pi Set.univ fun _ => Set.Icc (-1) 1 : Set (ℕ → ℤ)) :=
  isCompact_univ_pi fun _ => (Set.finite_Icc (-1 : ℤ) 1).isCompact

theorem continuousOn_ser {x : ℝ} (hx : |x| < 1) : ContinuousOn (fun a => (fun (a : ℕ → ℤ) (x : ℝ) => (1 : ℝ) + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) a x) (Set.pi Set.univ fun _ => Set.Icc (-1) 1 : Set (ℕ → ℤ)) := by
  beta_reduce
  apply continuousOn_const.add
  apply continuousOn_tsum (u := fun n => |x| ^ (n + 1))
  · intro n
    have h1 : Continuous fun a : ℕ → ℤ => ((a n : ℤ) : ℝ) :=
      continuous_of_discreteTopology.comp (continuous_apply n)
    exact (h1.mul continuous_const).continuousOn
  · simpa only [pow_succ] using
      (summable_geometric_of_lt_one (abs_nonneg x) hx).mul_right |x|
  · intro n a ha
    have h := mem_Dig.mp ha n
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have h1 : |(a n : ℝ)| ≤ 1 := abs_le.mpr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    exact mul_le_of_le_one_left (by positivity) h1

/-- If the two series can be made simultaneously small, they have a common zero. -/
theorem exact_of_small {s t : ℝ} (hs : |s| < 1) (ht : |t| < 1)
    (h : ∀ η : ℝ, 0 < η → ∃ a ∈ (Set.pi Set.univ fun _ => Set.Icc (-1) 1 : Set (ℕ → ℤ)), |(fun (a : ℕ → ℤ) (x : ℝ) => (1 : ℝ) + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) a s| ≤ η ∧ |(fun (a : ℕ → ℤ) (x : ℝ) => (1 : ℝ) + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) a t| ≤ η) :
    ∃ a ∈ (Set.pi Set.univ fun _ => Set.Icc (-1) 1 : Set (ℕ → ℤ)), (fun (a : ℕ → ℤ) (x : ℝ) => (1 : ℝ) + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) a s = 0 ∧ (fun (a : ℕ → ℤ) (x : ℝ) => (1 : ℝ) + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) a t = 0 := by
  have hc : ContinuousOn (fun a => |(fun (a : ℕ → ℤ) (x : ℝ) => (1 : ℝ) + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) a s| + |(fun (a : ℕ → ℤ) (x : ℝ) => (1 : ℝ) + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) a t|) (Set.pi Set.univ fun _ => Set.Icc (-1) 1 : Set (ℕ → ℤ)) :=
    (continuousOn_ser hs).abs.add (continuousOn_ser ht).abs
  obtain ⟨a, ha, hmin⟩ := isCompact_Dig.exists_isMinOn ⟨fun _ => 0, mem_Dig.mpr (by simp)⟩ hc
  have h0 : |(fun (a : ℕ → ℤ) (x : ℝ) => (1 : ℝ) + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) a s| + |(fun (a : ℕ → ℤ) (x : ℝ) => (1 : ℝ) + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) a t| ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨b, hb, h1, h2⟩ := h (ε / 2) (by positivity)
    have := hmin hb
    change |(fun (a : ℕ → ℤ) (x : ℝ) => (1 : ℝ) + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) a s| + |(fun (a : ℕ → ℤ) (x : ℝ) => (1 : ℝ) + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) a t| ≤ |(fun (a : ℕ → ℤ) (x : ℝ) => (1 : ℝ) + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) b s| + |(fun (a : ℕ → ℤ) (x : ℝ) => (1 : ℝ) + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) b t| at this
    linarith
  have h1 := abs_nonneg ((fun (a : ℕ → ℤ) (x : ℝ) => (1 : ℝ) + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) a s)
  have h2 := abs_nonneg ((fun (a : ℕ → ℤ) (x : ℝ) => (1 : ℝ) + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) a t)
  exact ⟨a, ha, abs_eq_zero.mp (by linarith), abs_eq_zero.mp (by linarith)⟩

theorem psum_bound (n : ℕ) (b : Fin n → Bool) {x : ℝ} (hx : |x| < 1) :
    |(fun (n : ℕ) (b : Fin n → Bool) (x : ℝ) =>
        ∑ i : Fin n, (if b i then (1 : ℝ) else 0) * x ^ (i : ℕ)) n b x| ≤ 1 / (1 - |x|) := by
  beta_reduce
  calc |∑ i : Fin n, (if b i then (1 : ℝ) else 0) * x ^ (i : ℕ)|
      ≤ ∑ i : Fin n, |x| ^ (i : ℕ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul, abs_pow]
        refine mul_le_of_le_one_left (by positivity) ?_
        split_ifs <;> simp
    _ = ∑ i ∈ Finset.range n, |x| ^ i := Fin.sum_univ_eq_sum_range (fun i => |x| ^ i) n
    _ ≤ ∑' i : ℕ, |x| ^ i :=
        (summable_geometric_of_lt_one (abs_nonneg x) hx).sum_le_tsum _ (fun _ _ => by positivity)
    _ = 1 / (1 - |x|) := by rw [tsum_geometric_of_lt_one (abs_nonneg x) hx, one_div]

/-- Two different finite `{0,1}` words give, after factoring out the first difference,
an element of the digit family whose series is the rescaled difference. -/
theorem diff_word (n : ℕ) (b c : Fin n → Bool) (hbc : b ≠ c) :
    ∃ a ∈ (Set.pi Set.univ fun _ => Set.Icc (-1) 1 : Set (ℕ → ℤ)), ∃ i : ℕ, i < n ∧ ∀ x : ℝ, |x| < 1 →
      |(fun (a : ℕ → ℤ) (x : ℝ) => (1 : ℝ) + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) a x| * |x| ^ i = |(fun (n : ℕ) (b : Fin n → Bool) (x : ℝ) =>
        ∑ i : Fin n, (if b i then (1 : ℝ) else 0) * x ^ (i : ℕ)) n b x - (fun (n : ℕ) (b : Fin n → Bool) (x : ℝ) =>
        ∑ i : Fin n, (if b i then (1 : ℝ) else 0) * x ^ (i : ℕ)) n c x| := by
  classical
  let d : ℕ → ℤ := fun k => if h : k < n then
    (if b ⟨k, h⟩ then 1 else 0) - (if c ⟨k, h⟩ then 1 else 0) else 0
  have hd (k : ℕ) : -1 ≤ d k ∧ d k ≤ 1 := by
    simp only [d]; split_ifs <;> simp
  have hex : ∃ k, d k ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hbc
    refine ⟨j, ?_⟩
    simp only [d, j.isLt, dif_pos, Fin.eta]
    cases hb : b j <;> cases hc : c j <;> simp_all
  have hzero (k : ℕ) (hk : n ≤ k) : d k = 0 := by simp only [d, dif_neg (not_lt.mpr hk)]
  have hval (j : Fin n) : (d j : ℝ) = (if b j then (1 : ℝ) else 0) - (if c j then 1 else 0) := by
    simp only [d, j.isLt, dif_pos, Fin.eta]
    push_cast
    rfl
  clear_value d
  let i := Nat.find hex
  have hi : d i ≠ 0 := Nat.find_spec hex
  have hlt (k : ℕ) (hk : k < i) : d k = 0 := not_not.mp (Nat.find_min hex hk)
  have hin : i < n := by
    by_contra h
    exact hi (hzero i (not_lt.mp h))
  clear_value i
  have hsq : d i * d i = 1 := by
    rcases hd i with ⟨h1, h2⟩
    have : d i = -1 ∨ d i = 1 := by omega
    rcases this with h | h <;> rw [h] <;> norm_num
  refine ⟨fun k => d i * d (i + (k + 1)), mem_Dig.mpr fun k => ?_, i, hin, fun x hx => ?_⟩
  · have h1 := hd i
    have h2 := hd (i + (k + 1))
    have : d i = -1 ∨ d i = 1 := by omega
    rcases this with h | h <;> rw [h] <;> constructor <;> linarith
  · have hdiff : (fun (n : ℕ) (b : Fin n → Bool) (x : ℝ) =>
        ∑ i : Fin n, (if b i then (1 : ℝ) else 0) * x ^ (i : ℕ)) n b x - (fun (n : ℕ) (b : Fin n → Bool) (x : ℝ) =>
        ∑ i : Fin n, (if b i then (1 : ℝ) else 0) * x ^ (i : ℕ)) n c x = ∑' k : ℕ, (d k : ℝ) * x ^ k := by
      rw [tsum_eq_sum (s := Finset.range n) (fun k hk => by
        rw [hzero k (by simpa using hk)]; simp)]
      rw [← Fin.sum_univ_eq_sum_range (fun k => (d k : ℝ) * x ^ k) n]
      beta_reduce
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hval j, sub_mul]
    have hsum : Summable fun k : ℕ => (d k : ℝ) * x ^ k :=
      summable_of_ne_finset_zero (s := Finset.range n) fun k hk => by
        rw [hzero k (by simpa using hk)]; simp
    have hshift : ∑' k : ℕ, (d k : ℝ) * x ^ k = ∑' k : ℕ, (d (k + i) : ℝ) * x ^ (k + i) := by
      rw [← hsum.sum_add_tsum_nat_add i]
      rw [Finset.sum_eq_zero (fun k hk => by rw [hlt k (by simpa using hk)]; simp), zero_add]
    have hsum' : Summable fun k : ℕ => (d (k + i) : ℝ) * x ^ (k + i) :=
      (summable_nat_add_iff i).mpr hsum
    have hkey : (fun (a : ℕ → ℤ) (x : ℝ) => (1 : ℝ) + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) (fun k => d i * d (i + (k + 1))) x * x ^ i =
        (d i : ℝ) * ((fun (n : ℕ) (b : Fin n → Bool) (x : ℝ) =>
        ∑ i : Fin n, (if b i then (1 : ℝ) else 0) * x ^ (i : ℕ)) n b x - (fun (n : ℕ) (b : Fin n → Bool) (x : ℝ) =>
        ∑ i : Fin n, (if b i then (1 : ℝ) else 0) * x ^ (i : ℕ)) n c x) := by
      rw [hdiff, hshift, hsum'.tsum_eq_zero_add]
      beta_reduce
      rw [add_mul, ← tsum_mul_right, mul_add, ← tsum_mul_left]
      congr 1
      · have : (d i : ℝ) * d i = 1 := by exact_mod_cast hsq
        simp only [zero_add]
        rw [← mul_assoc, this]
      · refine tsum_congr fun k => ?_
        push_cast
        rw [show i + (k + 1) = k + 1 + i by ring]
        ring
    have habs : |(d i : ℝ)| = 1 := by
      have h : (d i : ℝ) * d i = 1 := by exact_mod_cast hsq
      have h2 : |(d i : ℝ)| * |(d i : ℝ)| = 1 := by rw [← abs_mul, h, abs_one]
      nlinarith [abs_nonneg (d i : ℝ)]
    calc |(fun (a : ℕ → ℤ) (x : ℝ) => (1 : ℝ) + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) _ x| * |x| ^ i = |(fun (a : ℕ → ℤ) (x : ℝ) => (1 : ℝ) + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) (fun k => d i * d (i + (k + 1))) x * x ^ i| := by
          rw [abs_mul, abs_pow]
      _ = _ := by rw [hkey, abs_mul, habs, one_mul]


/-- Area argument: if `|s t| > 1/2`, the series are simultaneously small. -/
theorem small_of_area {s t : ℝ} (hs : |s| < 1) (ht : |t| < 1) (hst : 1 / 2 < |s| * |t|)
    (η : ℝ) (hη : 0 < η) : ∃ a ∈ (Set.pi Set.univ fun _ => Set.Icc (-1) 1 : Set (ℕ → ℤ)), |(fun (a : ℕ → ℤ) (x : ℝ) => (1 : ℝ) + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) a s| ≤ η ∧ |(fun (a : ℕ → ℤ) (x : ℝ) => (1 : ℝ) + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) a t| ≤ η := by
  classical
  have hs0 : 0 < |s| := by
    by_contra h
    have : |s| = 0 := le_antisymm (not_lt.mp h) (abs_nonneg s)
    rw [this, zero_mul] at hst; norm_num at hst
  have ht0 : 0 < |t| := by
    by_contra h
    have : |t| = 0 := le_antisymm (not_lt.mp h) (abs_nonneg t)
    rw [this, mul_zero] at hst; norm_num at hst
  let A := 1 / (1 - |s|)
  let B := 1 / (1 - |t|)
  have hA : 0 < A := one_div_pos.mpr (by linarith)
  have hB : 0 < B := one_div_pos.mpr (by linarith)
  -- the count of cells, `(2 ⌈A/(η|s|^n)⌉₊ + 1)(2 ⌈B/(η|t|^n)⌉₊ + 1) < 2^n`
  have hgrow : ∃ n : ℕ, (2 * A / η + 3) * (2 * B / η + 3) < (2 * (|s| * |t|)) ^ n :=
    pow_unbounded_of_one_lt _ (by linarith)
  obtain ⟨n, hn⟩ := hgrow
  let es := η * |s| ^ n
  let et := η * |t| ^ n
  have hes : 0 < es := by positivity
  have het : 0 < et := by positivity
  let N := ⌈A / es⌉₊
  let M := ⌈B / et⌉₊
  let cell : (Fin n → Bool) → ℤ × ℤ := fun b => (⌊(fun (n : ℕ) (b : Fin n → Bool) (x : ℝ) =>
        ∑ i : Fin n, (if b i then (1 : ℝ) else 0) * x ^ (i : ℕ)) n b s / es⌋, ⌊(fun (n : ℕ) (b : Fin n → Bool) (x : ℝ) =>
        ∑ i : Fin n, (if b i then (1 : ℝ) else 0) * x ^ (i : ℕ)) n b t / et⌋)
  let box : Finset (ℤ × ℤ) := Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(M : ℤ)) M
  have hfl : ∀ (v C e : ℝ), 0 < e → |v| ≤ C →
      ⌊v / e⌋ ∈ Finset.Icc (-((⌈C / e⌉₊ : ℕ) : ℤ)) ((⌈C / e⌉₊ : ℕ) : ℤ) := by
    intro v C e he hv
    have h1 := abs_le.mp hv
    have hc : C / e ≤ (⌈C / e⌉₊ : ℝ) := Nat.le_ceil _
    rw [Finset.mem_Icc]
    constructor
    · rw [Int.le_floor]
      push_cast
      have : -(C / e) ≤ v / e := by
        rw [← neg_div]; exact div_le_div_of_nonneg_right h1.1 he.le
      linarith
    · have : (⌊v / e⌋ : ℝ) ≤ (⌈C / e⌉₊ : ℝ) :=
        (Int.floor_le _).trans ((div_le_div_of_nonneg_right h1.2 he.le).trans hc)
      exact_mod_cast this
  have hmaps : ∀ b ∈ (Finset.univ : Finset (Fin n → Bool)), cell b ∈ box := by
    intro b _
    exact Finset.mem_product.mpr
      ⟨hfl _ A es hes (psum_bound n b hs), hfl _ B et het (psum_bound n b ht)⟩
  have hcard : box.card < (Finset.univ : Finset (Fin n → Bool)).card := by
    have h1 : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
    have h2 : box.card = (2 * N + 1) * (2 * M + 1) := by
      simp only [box, Finset.card_product, Int.card_Icc]
      congr 1 <;> omega
    rw [h1, h2]
    have hsn : |s| ^ n ≤ 1 := pow_le_one₀ hs0.le hs.le
    have htn : |t| ^ n ≤ 1 := pow_le_one₀ ht0.le ht.le
    have hsn0 : 0 < |s| ^ n := by positivity
    have htn0 : 0 < |t| ^ n := by positivity
    have hN : (2 * (N : ℝ) + 1) * |s| ^ n ≤ 2 * A / η + 3 := by
      have : (N : ℝ) < A / es + 1 := Nat.ceil_lt_add_one (by positivity)
      have h3 : A / es * |s| ^ n = A / η := by
        simp only [es]; field_simp
      have h4 : (N : ℝ) * |s| ^ n ≤ A / η + |s| ^ n := by
        calc (N : ℝ) * |s| ^ n ≤ (A / es + 1) * |s| ^ n := by gcongr
          _ = _ := by rw [add_mul, h3, one_mul]
      have h5 : 2 * A / η = 2 * (A / η) := by ring
      rw [h5]; linarith
    have hM : (2 * (M : ℝ) + 1) * |t| ^ n ≤ 2 * B / η + 3 := by
      have : (M : ℝ) < B / et + 1 := Nat.ceil_lt_add_one (by positivity)
      have h3 : B / et * |t| ^ n = B / η := by
        simp only [et]; field_simp
      have h4 : (M : ℝ) * |t| ^ n ≤ B / η + |t| ^ n := by
        calc (M : ℝ) * |t| ^ n ≤ (B / et + 1) * |t| ^ n := by gcongr
          _ = _ := by rw [add_mul, h3, one_mul]
      have h5 : 2 * B / η = 2 * (B / η) := by ring
      rw [h5]; linarith
    have hprod : ((2 * (N : ℝ) + 1) * (2 * M + 1)) * (|s| ^ n * |t| ^ n) <
        2 ^ n * (|s| ^ n * |t| ^ n) := by
      calc _ = ((2 * (N : ℝ) + 1) * |s| ^ n) * ((2 * M + 1) * |t| ^ n) := by ring
        _ ≤ (2 * A / η + 3) * (2 * B / η + 3) := by gcongr
        _ < _ := hn
        _ = _ := by rw [mul_pow, mul_pow]
    have := lt_of_mul_lt_mul_right hprod (by positivity)
    exact_mod_cast this
  obtain ⟨b, _, c, _, hbc, hcell⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  obtain ⟨a, ha, i, hi, hv⟩ := diff_word n b c hbc
  have hclose : ∀ (u v e : ℝ), 0 < e → ⌊u / e⌋ = ⌊v / e⌋ → |u - v| ≤ e := by
    intro u v e he h
    have := Int.abs_sub_lt_one_of_floor_eq_floor h
    rw [← sub_div, abs_div, abs_of_pos he, div_lt_one he] at this
    exact this.le
  have hfin : ∀ x : ℝ, |x| < 1 → 0 < |x| →
      |(fun (n : ℕ) (b : Fin n → Bool) (x : ℝ) =>
        ∑ i : Fin n, (if b i then (1 : ℝ) else 0) * x ^ (i : ℕ)) n b x - (fun (n : ℕ) (b : Fin n → Bool) (x : ℝ) =>
        ∑ i : Fin n, (if b i then (1 : ℝ) else 0) * x ^ (i : ℕ)) n c x| ≤ η * |x| ^ n → |(fun (a : ℕ → ℤ) (x : ℝ) => (1 : ℝ) + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) a x| ≤ η := by
    intro x hx hx0 h
    rw [← hv x hx] at h
    have hp : |x| ^ n ≤ |x| ^ i := pow_le_pow_of_le_one hx0.le hx.le hi.le
    have hpi : 0 < |x| ^ i := by positivity
    have : |(fun (a : ℕ → ℤ) (x : ℝ) => (1 : ℝ) + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) a x| * |x| ^ i ≤ η * |x| ^ i := h.trans (by gcongr)
    exact le_of_mul_le_mul_right this hpi
  refine ⟨a, ha, hfin s hs hs0 ?_, hfin t ht ht0 ?_⟩
  · exact hclose _ _ _ hes (congrArg Prod.fst hcell)
  · exact hclose _ _ _ het (congrArg Prod.snd hcell)

theorem mem_of_area {s t : ℝ} (hs : |s| < 1) (ht : |t| < 1) (hst : 1 / 2 < |s| * |t|) :
    ∃ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) ∧ (fun (a : ℕ → ℤ) (x : ℝ) => (1 : ℝ) + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) a s = 0 ∧ (fun (a : ℕ → ℤ) (x : ℝ) => (1 : ℝ) + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) a t = 0 := by
  obtain ⟨a, ha, h1, h2⟩ := exact_of_small hs ht (small_of_area hs ht hst)
  exact ⟨a, mem_Dig.mp ha, h1, h2⟩

end AreaRegion

namespace JensenStep

/-- For a bounded sequence the power series converges on `(-1,1)`. -/
theorem summable_bdd {c : ℕ → ℝ} {C : ℝ} (hc : ∀ n, |c n| ≤ C) {z : ℝ} (hz : |z| < 1) :
    Summable fun n => c n * z ^ n := by
  refine ((summable_geometric_of_lt_one (abs_nonneg z) hz).mul_left C).of_norm_bounded fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right (hc n) (by positivity)

theorem summable_sq {c : ℕ → ℝ} {C : ℝ} (hc : ∀ n, |c n| ≤ C) :
    Summable fun n => c n ^ 2 * (4 / 5 : ℝ) ^ n := by
  have h : ∀ n, |c n ^ 2| ≤ C ^ 2 := fun n => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hc n) 2
  exact summable_bdd h (by rw [abs_of_pos] <;> norm_num)

/-- Multiplying by `1 - β z`. -/
theorem mul_linear {g u : ℕ → ℝ} {D β : ℝ} (hg : ∀ n, |g n| ≤ D) (h0 : u 0 = g 0)
    (hs : ∀ n, u (n + 1) = g (n + 1) - β * g n) {z : ℝ} (hz : |z| < 1) :
    (∑' n, u n * z ^ n) = (1 - β * z) * ∑' n, g n * z ^ n := by
  have hG := summable_bdd hg hz
  have hG1 : Summable fun n => g (n + 1) * z ^ (n + 1) :=
    (summable_nat_add_iff (f := fun n => g n * z ^ n) 1).mpr hG
  have hU1 : Summable fun n => u (n + 1) * z ^ (n + 1) := by
    refine (hG1.sub (hG.mul_left (β * z))).congr fun n => ?_
    rw [hs]; ring
  have hU : Summable fun n => u n * z ^ n :=
    (summable_nat_add_iff (f := fun n => u n * z ^ n) 1).mp hU1
  have e1 : (∑' n, u (n + 1) * z ^ (n + 1)) =
      (∑' n, g (n + 1) * z ^ (n + 1)) - β * z * ∑' n, g n * z ^ n := by
    rw [← tsum_mul_left, ← hG1.tsum_sub (hG.mul_left (β * z))]
    refine tsum_congr fun n => ?_
    rw [hs]; ring
  have e2 := hG.tsum_eq_zero_add
  rw [hU.tsum_eq_zero_add, e1, h0]
  linear_combination -e2

/-- One division step. `g` is the quotient of `c` by `1 - z/x`, and `h = (1 - x z / R) g`
with `R = 4/5`; the weighted square sums of `c` and `h` differ by the factor `R / x^2`. -/
theorem step {c : ℕ → ℝ} {C : ℝ} (hc : ∀ n, |c n| ≤ C) {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (h0 : ∑' n, c n * x ^ n = 0) :
    ∃ g h : ℕ → ℝ, ∃ D : ℝ, (∀ n, |g n| ≤ D) ∧ (∀ n, |h n| ≤ D) ∧ h 0 = c 0 ∧
      h 1 = c 1 + (1 / x - x / (4 / 5)) * c 0 ∧
      (∑' n, c n ^ 2 * (4 / 5 : ℝ) ^ n) * x ^ 2 = 4 / 5 * ∑' n, h n ^ 2 * (4 / 5 : ℝ) ^ n ∧
      ∀ z : ℝ, |z| < 1 →
        (∑' n, c n * z ^ n) = (1 - z / x) * ∑' n, g n * z ^ n ∧
        (∑' n, h n * z ^ n) = (1 - x * z / (4 / 5)) * ∑' n, g n * z ^ n := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hc 0)
  have hax : |x| < 1 := by rwa [abs_of_pos hx]
  have hS := summable_bdd hc hax
  let g : ℕ → ℝ := fun n => (∑ k ∈ Finset.range (n + 1), c k * x ^ k) / x ^ n
  have hg0 : g 0 = c 0 := by simp [g]
  have hgs (n : ℕ) : g (n + 1) = c (n + 1) + g n / x := by
    simp only [g]
    rw [Finset.sum_range_succ _ (n + 1)]
    have : x ^ (n + 1) ≠ 0 := by positivity
    field_simp
    ring
  have hgb (n : ℕ) : |g n| ≤ C / (1 - x) := by
    have h1 : (∑ k ∈ Finset.range (n + 1), c k * x ^ k) = -∑' k, c (k + (n + 1)) * x ^ (k + (n + 1)) := by
      have := hS.sum_add_tsum_nat_add (n + 1)
      rw [h0] at this
      linarith
    have h2 : |∑' k, c (k + (n + 1)) * x ^ (k + (n + 1))| ≤ C / (1 - x) * x ^ n := by
      have hb : ∀ k, |c (k + (n + 1)) * x ^ (n + 1)| ≤ C * x ^ (n + 1) := fun k => by
        rw [abs_mul, abs_of_pos (pow_pos hx _)]
        exact mul_le_mul_of_nonneg_right (hc _) (by positivity)
      have he : (fun k => c (k + (n + 1)) * x ^ (k + (n + 1))) =
          fun k => c (k + (n + 1)) * x ^ (n + 1) * x ^ k := by
        funext k; rw [pow_add]; ring
      rw [he]
      have hg := (summable_geometric_of_lt_one hx.le hx1).mul_left (C * x ^ (n + 1))
      have h3 := tsum_of_norm_bounded (hg.hasSum) (f := fun k => c (k + (n + 1)) * x ^ (n + 1) * x ^ k)
        (fun k => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hx k)]
          exact mul_le_mul_of_nonneg_right (hb k) (by positivity))
      rw [Real.norm_eq_abs, tsum_mul_left, tsum_geometric_of_lt_one hx.le hx1] at h3
      refine h3.trans ?_
      have : C * x ^ (n + 1) * (1 - x)⁻¹ = C / (1 - x) * x ^ n * x := by
        rw [pow_succ]; ring
      rw [this]
      have h1x : 0 < 1 - x := by linarith
      exact mul_le_of_le_one_right (by positivity) hx1.le
    simp only [g]
    rw [h1, abs_div, abs_neg, abs_of_pos (pow_pos hx n), div_le_iff₀ (pow_pos hx n)]
    exact h2
  clear_value g
  have h1x : 0 < 1 - x := by linarith
  have hE : 0 ≤ C / (1 - x) := by positivity
  let h : ℕ → ℝ := fun n => Nat.casesOn n (g 0) (fun k => g (k + 1) - x / (4 / 5) * g k)
  have hh0 : h 0 = g 0 := rfl
  have hhs (n : ℕ) : h (n + 1) = g (n + 1) - x / (4 / 5) * g n := rfl
  clear_value h
  have hcs (n : ℕ) : c (n + 1) = g (n + 1) - 1 / x * g n := by rw [hgs]; ring
  have hhb (n : ℕ) : |h n| ≤ 3 * (C / (1 - x)) := by
    cases n with
    | zero => rw [hh0]; linarith [hgb 0]
    | succ n =>
      rw [hhs]
      have h1 := hgb (n + 1)
      have h2 := hgb n
      have h3 : |x / (4 / 5) * g n| ≤ 2 * (C / (1 - x)) := by
        rw [abs_mul, abs_of_pos (by positivity)]
        exact mul_le_mul (by linarith) h2 (abs_nonneg _) (by norm_num)
      calc |g (n + 1) - x / (4 / 5) * g n| ≤ |g (n + 1)| + |x / (4 / 5) * g n| := abs_sub _ _
        _ ≤ _ := by linarith
  refine ⟨g, h, 3 * (C / (1 - x)), fun n => (hgb n).trans (by linarith), hhb, by rw [hh0, hg0],
    by rw [hhs 0, hgs 0, hg0]; ring, ?_, ?_⟩
  · have hpart (N : ℕ) : (∑ n ∈ Finset.range (N + 1), c n ^ 2 * (4 / 5 : ℝ) ^ n) * x ^ 2 -
        4 / 5 * ∑ n ∈ Finset.range (N + 1), h n ^ 2 * (4 / 5 : ℝ) ^ n =
        (x ^ 2 - 4 / 5) * (g N ^ 2 * (4 / 5 : ℝ) ^ N) := by
      induction N with
      | zero => simp [hh0, ← hg0]; ring
      | succ N ih =>
        rw [Finset.sum_range_succ _ (N + 1), Finset.sum_range_succ _ (N + 1), hcs, hhs]
        have hxx : x ≠ 0 := hx.ne'
        have key : (g (N + 1) - 1 / x * g N) ^ 2 * x ^ 2 = (g (N + 1) * x - g N) ^ 2 := by
          field_simp
        rw [pow_succ (4 / 5 : ℝ) N]
        linear_combination ih + (4 / 5 : ℝ) ^ N * (4 / 5) * key
    have hc2 := (summable_sq hc).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hh2 := (summable_sq hhb).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hz := (summable_sq hgb).tendsto_atTop_zero.const_mul (x ^ 2 - 4 / 5)
    have hl := (hc2.mul_const (x ^ 2)).sub (hh2.const_mul (4 / 5))
    have he := tendsto_nhds_unique (hl.congr hpart) hz
    linarith
  · intro z hz
    constructor
    · rw [mul_linear hgb hg0.symm hcs hz]; ring
    · rw [mul_linear hgb hh0 hhs hz]; ring


theorem continuousAt_series {g : ℕ → ℝ} {D : ℝ} (hg : ∀ n, |g n| ≤ D) {x : ℝ} (hx : |x| < 1) :
    ContinuousAt (fun z => ∑' n, g n * z ^ n) x := by
  obtain ⟨ρ, h1, h2⟩ := exists_between hx
  have hρ : 0 ≤ ρ := (abs_nonneg x).trans h1.le
  have hD : 0 ≤ D := (abs_nonneg _).trans (hg 0)
  have hc : ContinuousOn (fun z => ∑' n, g n * z ^ n) (Icc (-ρ) ρ) := by
    apply continuousOn_tsum (u := fun n => D * ρ ^ n)
    · exact fun n => (continuous_const.mul (continuous_id.pow n)).continuousOn
    · exact (summable_geometric_of_lt_one hρ h2).mul_left D
    · intro n z hz
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul (hg n) (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hz) n)
        (by positivity) hD
  exact hc.continuousAt (Icc_mem_nhds (abs_lt.mp h1).1 (abs_lt.mp h1).2)

/-- One division step, with what it does to the other zeros and to touching zeros. -/
theorem step_zeros {c : ℕ → ℝ} {C : ℝ} (hc : ∀ n, |c n| ≤ C) {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (h0 : ∑' n, c n * x ^ n = 0) :
    ∃ h : ℕ → ℝ, ∃ D : ℝ, (∀ n, |h n| ≤ D) ∧ h 0 = c 0 ∧
      h 1 = c 1 + (1 / x - x / (4 / 5)) * c 0 ∧
      (∑' n, c n ^ 2 * (4 / 5 : ℝ) ^ n) * x ^ 2 = 4 / 5 * ∑' n, h n ^ 2 * (4 / 5 : ℝ) ^ n ∧
      (∀ y : ℝ, |y| < 1 → y ≠ x → (∑' n, c n * y ^ n) = 0 → (∑' n, h n * y ^ n) = 0) ∧
      ((∃ τ : ℝ, τ ≠ 0 ∧ ∀ᶠ z in 𝓝 x, 0 ≤ τ * ∑' n, c n * z ^ n) → (∑' n, h n * x ^ n) = 0) := by
  obtain ⟨g, h, D, hg, hh, hh0, hh1, hsq, hF⟩ := step hc hx hx1 h0
  refine ⟨h, D, hh, hh0, hh1, hsq, ?_, ?_⟩
  · intro y hy hyx hy0
    obtain ⟨e1, e2⟩ := hF y hy
    rw [hy0] at e1
    have hne : 1 - y / x ≠ 0 := by
      intro hh
      apply hyx
      have : y / x = 1 := by linarith
      rwa [div_eq_one_iff_eq hx.ne'] at this
    rw [e2, (mul_eq_zero.mp e1.symm).resolve_left hne, mul_zero]
  · rintro ⟨τ, hτ, hev⟩
    have hax : |x| < 1 := by rwa [abs_of_pos hx]
    rw [(hF x hax).2]
    suffices hG : (∑' n, g n * x ^ n) = 0 by rw [hG, mul_zero]
    have hcont := (continuousAt_series hg hax).const_mul τ
    by_contra hne
    have hev1 : ∀ᶠ z in 𝓝 x, |z| < 1 := (continuous_abs.tendsto x).eventually_lt_const hax
    rcases lt_or_gt_of_ne (mul_ne_zero hτ hne) with hneg | hpos
    · have h3 := (hev.and (hev1.and (hcont.eventually_lt_const hneg)))
      obtain ⟨z, ⟨ha, hb, hd⟩, hz⟩ := ((h3.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : ∀ᶠ z in 𝓝[<] x, z ∈ Iio x)).exists
      rw [(hF z hb).1] at ha
      have hz' : z < x := hz
      have : 0 < 1 - z / x := by rw [sub_pos, div_lt_one hx]; exact hz'
      nlinarith
    · have h3 := (hev.and (hev1.and (hcont.eventually_const_lt hpos)))
      obtain ⟨z, ⟨ha, hb, hd⟩, hz⟩ := ((h3.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : ∀ᶠ z in 𝓝[>] x, z ∈ Ioi x)).exists
      rw [(hF z hb).1] at ha
      have hz' : x < z := hz
      have : 1 - z / x < 0 := by rw [sub_neg, one_lt_div hx]; exact hz'
      nlinarith

theorem sq_ge {h : ℕ → ℝ} {D : ℝ} (hh : ∀ n, |h n| ≤ D) (h0 : h 0 = 1) :
    1 + 4 / 5 * h 1 ^ 2 ≤ ∑' n, h n ^ 2 * (4 / 5 : ℝ) ^ n := by
  have := (summable_sq hh).sum_le_tsum (Finset.range 2) (fun n _ => by positivity)
  rw [Finset.sum_range_succ, Finset.sum_range_one, h0] at this
  linarith

theorem sq_le {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1) : ∑' n, c n ^ 2 * (4 / 5 : ℝ) ^ n ≤ 5 := by
  have hg : Summable fun n : ℕ => (4 / 5 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  calc _ ≤ ∑' n : ℕ, (4 / 5 : ℝ) ^ n := by
        refine (summable_sq hc).tsum_le_tsum (fun n => ?_) hg
        refine mul_le_of_le_one_left (by positivity) ?_
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (hc n)
    _ = 5 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

/-- A touching root `x` and a further root `y` of a series with coefficients in `[-1,1]` and
constant term `1`: Jensen's inequality for the three zeros `x, x, y`, with one extra term. -/
theorem touch_and_one {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1) (c0 : c 0 = 1) {x y : ℝ}
    (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1) (hxy : y ≠ x)
    (zx : ∑' n, c n * x ^ n = 0) (zy : ∑' n, c n * y ^ n = 0)
    (tx : ∃ τ : ℝ, τ ≠ 0 ∧ ∀ᶠ z in 𝓝 x, 0 ≤ τ * ∑' n, c n * z ^ n) :
    (4 / 5 : ℝ) ^ 3 * (1 + 4 / 5 *
      (c 1 + 2 * (1 / x - x / (4 / 5)) + (1 / y - y / (4 / 5))) ^ 2) ≤ 5 * (x * x * y) ^ 2 := by
  have hay : |y| < 1 := by rwa [abs_of_pos hy]
  obtain ⟨h1, D1, b1, i1, j1, s1, z1, d1⟩ := step_zeros hc hx hx1 zx
  obtain ⟨h2, D2, b2, i2, j2, s2, z2, d2⟩ := step_zeros b1 hx hx1 (d1 tx)
  obtain ⟨h3, D3, b3, i3, j3, s3, z3, d3⟩ := step_zeros b2 hy hy1 (z2 y hay hxy (z1 y hay hxy zy))
  have hge := sq_ge b3 (by rw [i3, i2, i1, c0])
  have hle := sq_le hc
  have e : h3 1 = c 1 + 2 * (1 / x - x / (4 / 5)) + (1 / y - y / (4 / 5)) := by
    rw [j3, j2, j1, i2, i1, c0]; ring
  rw [e] at hge
  generalize (∑' n, c n ^ 2 * (4 / 5 : ℝ) ^ n) = S at *
  generalize (∑' n, h1 n ^ 2 * (4 / 5 : ℝ) ^ n) = S1 at *
  generalize (∑' n, h2 n ^ 2 * (4 / 5 : ℝ) ^ n) = S2 at *
  generalize (∑' n, h3 n ^ 2 * (4 / 5 : ℝ) ^ n) = S3 at *
  have h : S * (x * x * y) ^ 2 = (4 / 5) ^ 3 * S3 := by
    linear_combination x ^ 2 * y ^ 2 * s1 + 4 / 5 * y ^ 2 * s2 + (4 / 5) ^ 2 * s3
  calc _ ≤ (4 / 5 : ℝ) ^ 3 * S3 := by gcongr
    _ = S * (x * x * y) ^ 2 := h.symm
    _ ≤ _ := by gcongr

/-- If the other root is `y` and `x y < 1/2`, a touching root `x` exceeds `7/10`, and it exceeds `y`. -/
theorem touch_large {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1) (c0 : c 0 = 1) {x y : ℝ}
    (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1) (hxy : y ≠ x) (hp : x * y < 1 / 2)
    (zx : ∑' n, c n * x ^ n = 0) (zy : ∑' n, c n * y ^ n = 0)
    (tx : ∃ τ : ℝ, τ ≠ 0 ∧ ∀ᶠ z in 𝓝 x, 0 ≤ τ * ∑' n, c n * z ^ n) :
    7 / 10 < x ∧ y < x := by
  have key := touch_and_one hc c0 hx hx1 hy hy1 hxy zx zy tx
  have hc1 := (abs_le.mp (hc 1)).1
  have main : 1 / 2 < x ^ 2 := by
    by_contra hcon
    rw [not_lt] at hcon
    have hx' : x ≤ 5 / 7 := by nlinarith
    -- lower bound for the first coefficient
    have hyb : y < 1 / (2 * x) := by rw [lt_div_iff₀ (by positivity)]; linarith
    have h1y : 2 * x < 1 / y := by rw [lt_div_iff₀ hy]; linarith
    have h1x : 7 / 5 ≤ 1 / x := by rw [le_div_iff₀ hx]; linarith
    have hyx : 1 / (2 * x) = 1 / x / 2 := by field_simp
    rw [hyx] at hyb
    have hlow : 11 / 20 ≤ c 1 + 2 * (1 / x - x / (4 / 5)) + (1 / y - y / (4 / 5)) := by linarith
    have hsq : (11 / 20 : ℝ) ^ 2 ≤
        (c 1 + 2 * (1 / x - x / (4 / 5)) + (1 / y - y / (4 / 5))) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hlow 2
    have hP : (x * x * y) ^ 2 < 1 / 8 := by
      have e : (x * x * y) ^ 2 = x ^ 2 * (x * y) ^ 2 := by ring
      have h2 : (x * y) ^ 2 < 1 / 4 := by nlinarith [mul_pos hx hy]
      rw [e]
      nlinarith [sq_nonneg (x * y), pow_pos hx 2]
    norm_num at hsq key
    linarith
  constructor
  · nlinarith
  · by_contra h
    rw [not_lt] at h
    nlinarith

end JensenStep

namespace LocusApproximation

section

variable (series : (ℕ → ℤ) → ℝ → ℝ)

/-- The witness series as an ordinary power series with constant coefficient `1`. -/
theorem as_power_series
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) (a : ℕ → ℤ)
    (ha : ∀ n, -1 ≤ a n ∧ a n ≤ 1) :
    ∃ c : ℕ → ℝ, (∀ n, |c n| ≤ 1) ∧ c 0 = 1 ∧
      ∀ z : ℝ, |z| < 1 → (∑' n, c n * z ^ n) = series a z := by
  let c : ℕ → ℝ := fun n => Nat.casesOn n 1 (fun k => (a k : ℝ))
  have h0 : c 0 = 1 := rfl
  have hs (n : ℕ) : c (n + 1) = a n := rfl
  clear_value c
  have hb : ∀ n, |c n| ≤ 1 := by
    intro n
    cases n with
    | zero => rw [h0]; simp
    | succ n => rw [hs]; exact norm_coefficient a ha n
  refine ⟨c, hb, h0, fun z hz => ?_⟩
  rw [(JensenStep.summable_bdd hb hz).tsum_eq_zero_add, series_eq, h0]
  simp [hs]

/-- Region `1/2 ≤ |p.1 p.2|`: enlarge the first coordinate a little. -/
theorem area_accumulation
    (area : ∀ s t : ℝ, |s| < 1 → |t| < 1 → 1 / 2 < |s| * |t| →
      ∃ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) ∧ series a s = 0 ∧ series a t = 0)
    (p : ℝ × ℝ) (hp₁ : |p.1| < 1) (hp₂ : |p.2| < 1) (hp : 1 / 2 ≤ |p.1| * |p.2|)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℝ × ℝ, q ≠ p ∧ dist q p < ε ∧ |q.1| < 1 ∧ |q.2| < 1 ∧
      ∃ b : ℕ → ℤ, (∀ i, -1 ≤ b i ∧ b i ≤ 1) ∧ series b q.1 = 0 ∧ series b q.2 = 0 := by
  have h20 : 0 < |p.2| := by
    rcases (abs_nonneg p.2).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hp; norm_num at hp
  obtain ⟨δ, hδ0, hδ⟩ := exists_between (lt_min hε (sub_pos.mpr hp₁))
  have hδ1 := hδ.trans_le (min_le_left _ _)
  have hδ2 := hδ.trans_le (min_le_right _ _)
  have key : ∃ x : ℝ, |x| = |p.1| + δ ∧ |x - p.1| = δ := by
    rcases le_total 0 p.1 with h | h
    · refine ⟨p.1 + δ, ?_, ?_⟩
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg h]
      · rw [add_sub_cancel_left, abs_of_pos hδ0]
    · refine ⟨p.1 - δ, ?_, ?_⟩
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos h]; ring
      · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ0]
  obtain ⟨x, hx, hxd⟩ := key
  have hx1 : |x| < 1 := by rw [hx]; linarith
  refine ⟨(x, p.2), ?_, ?_, hx1, hp₂, area x p.2 hx1 hp₂ ?_⟩
  · intro h
    have : x = p.1 := congrArg Prod.fst h
    rw [this, sub_self, abs_zero] at hxd
    linarith
  · rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨by simpa [hxd] using hδ1, by simpa using hε⟩
  · rw [hx]; nlinarith

/-- Classification of a bad witness at a pair `0 < s < t < 1` with `s t < 1/2`: up to the
good edits of R2, the smaller root is crossed, the larger one is touched, the tail is constant. -/
theorem classify
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1))
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < 1) (hp : s * t < 1 / 2)
    (a : ℕ → ℤ) (ha : ∀ n, -1 ≤ a n ∧ a n ≤ 1) (h₁ : series a s = 0) (h₂ : series a t = 0)
    (hiso : ∃ η : ℝ, 0 < η ∧ ∀ z : ℝ,
      (0 < |z - s| → |z - s| < η → series a z ≠ 0) ∧
      (0 < |z - t| → |z - t| < η → series a z ≠ 0))
    (hbad : ¬ (∃ᶠ n in atTop, ∃ b : ℕ → ℤ,
      ((∀ i, -1 ≤ b i ∧ b i ≤ 1) ∧ ∀ i, i ≠ n → b i = a i) ∧
      (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - s| < η ∧ series a w * series b s < 0) ∧
      (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - t| < η ∧ series a w * series b t < 0))) :
    7 / 10 < t ∧
    (∀ δ : ℝ, 0 < δ → ∃ l r : ℝ, |l - s| < δ ∧ |r - s| < δ ∧ series a l < 0 ∧ 0 < series a r) ∧
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ (∃ N : ℕ, ∀ n, N ≤ n → a n = σ) ∧
      ∃ η : ℝ, 0 < η ∧ ∀ z : ℝ, |z - t| < η → (σ : ℝ) * series a z ≤ 0 := by
  classical
  have ht0 : 0 < t := hs.trans hst
  have hs1 : s < 1 := hst.trans ht
  have has : |s| < 1 := by rwa [abs_of_pos hs]
  have hat : |t| < 1 := by rwa [abs_of_pos ht0]
  obtain ⟨η₀, hη₀, hη⟩ := hiso
  -- a root is crossed, or touched with a sign `τ`
  have dich : ∀ x : ℝ, (∀ τ : ℝ, (τ = 1 ∨ τ = -1) → ∀ η : ℝ, 0 < η →
        ∃ w, |w - x| < η ∧ 0 < τ * series a w) ∨
      ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ ∃ η : ℝ, 0 < η ∧ ∀ z, |z - x| < η → 0 ≤ (τ : ℝ) * series a z := by
    intro x
    by_cases h : ∀ τ : ℝ, (τ = 1 ∨ τ = -1) → ∀ η : ℝ, 0 < η →
        ∃ w, |w - x| < η ∧ 0 < τ * series a w
    · exact Or.inl h
    · right
      push Not at h
      obtain ⟨τ, hτ, η, hη, hw⟩ := h
      rcases hτ with rfl | rfl
      · exact ⟨-1, Or.inr rfl, η, hη, fun z hz => by have := hw z hz; push_cast; linarith⟩
      · exact ⟨1, Or.inl rfl, η, hη, fun z hz => by have := hw z hz; push_cast; linarith⟩
  -- a touched root still has nearby points of the touching sign
  have near : ∀ x : ℝ, (∀ z, 0 < |z - x| → |z - x| < η₀ → series a z ≠ 0) → ∀ τ : ℝ, τ ≠ 0 →
      (∃ η : ℝ, 0 < η ∧ ∀ z, |z - x| < η → 0 ≤ τ * series a z) →
      ∀ η : ℝ, 0 < η → ∃ w, |w - x| < η ∧ 0 < τ * series a w := by
    rintro x hx τ hτ ⟨η₁, hη₁, hz⟩ η hη'
    obtain ⟨δ, hδ0, hδ⟩ := exists_between (lt_min hη' (lt_min hη₀ hη₁))
    have h1 := hδ.trans_le (min_le_left _ _)
    have h2 := hδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h3 := hδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hd : |x + δ - x| = δ := by rw [add_sub_cancel_left, abs_of_pos hδ0]
    refine ⟨x + δ, by rwa [hd], lt_of_le_of_ne (hz _ (by rwa [hd])) (Ne.symm ?_)⟩
    exact mul_ne_zero hτ (hx _ (by rwa [hd]) (by rwa [hd]))
  -- an edit lowering `τ * a n` by one
  have edit : ∀ τ : ℤ, (τ = 1 ∨ τ = -1) → ∀ n, a n ≠ -τ → ∃ b : ℕ → ℤ,
      ((∀ i, -1 ≤ b i ∧ b i ≤ 1) ∧ ∀ i, i ≠ n → b i = a i) ∧
      ∀ x : ℝ, 0 < x → x < 1 → series a x = 0 → (τ : ℝ) * series b x < 0 := by
    intro τ hτ n hn
    let b (i : ℕ) : ℤ := if i = n then a n - τ else a i
    have hb : ∀ i, -1 ≤ b i ∧ b i ≤ 1 := by
      intro i
      by_cases hi : i = n
      · simp only [b, if_pos hi]
        have := ha n
        rcases hτ with rfl | rfl <;> omega
      · simpa [b, hi] using ha i
    have hab (i : ℕ) (hi : i ≠ n) : b i = a i := if_neg hi
    refine ⟨b, ⟨hb, hab⟩, fun x hx hx1 hx0 => ?_⟩
    have he := edit_series series series_eq a b ha hb n hab x (by rwa [abs_of_pos hx])
    have hbn : (b n : ℝ) = a n - τ := by simp [b]
    rw [hx0, sub_zero, hbn] at he
    have hττ : (τ : ℝ) * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
    have hpw := pow_pos hx (n + 1)
    rw [he]
    nlinarith
  -- eventual saturation
  have sat : ∀ τ : ℤ, (τ = 1 ∨ τ = -1) →
      (∀ η : ℝ, 0 < η → ∃ w, |w - s| < η ∧ 0 < (τ : ℝ) * series a w) →
      (∀ η : ℝ, 0 < η → ∃ w, |w - t| < η ∧ 0 < (τ : ℝ) * series a w) →
      ∃ N : ℕ, ∀ n, N ≤ n → a n = -τ := by
    intro τ hτ hs' ht'
    by_contra hcon
    push Not at hcon
    apply hbad
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn, hne⟩ := hcon N
    obtain ⟨b, hb, hval⟩ := edit τ hτ n hne
    have hττ : (τ : ℝ) * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
    have opp : ∀ u v : ℝ, 0 < (τ : ℝ) * u → (τ : ℝ) * v < 0 → u * v < 0 := by
      intro u v hu hv
      have h := mul_neg_of_pos_of_neg hu hv
      have : (τ : ℝ) * u * (τ * v) = u * v := by linear_combination u * v * hττ
      rwa [this] at h
    refine ⟨n, hn, b, hb, fun η hη => ?_, fun η hη => ?_⟩
    · obtain ⟨w, hw, hpos⟩ := hs' η hη
      exact ⟨w, hw, opp _ _ hpos (hval s hs hs1 h₁)⟩
    · obtain ⟨w, hw, hpos⟩ := ht' η hη
      exact ⟨w, hw, opp _ _ hpos (hval t ht0 ht h₂)⟩
  obtain ⟨c, hc, hc0, hcs⟩ := as_power_series series series_eq a ha
  have ev : ∀ x : ℝ, |x| < 1 → ∀ τ : ℤ, (τ = 1 ∨ τ = -1) →
      (∃ η : ℝ, 0 < η ∧ ∀ z, |z - x| < η → 0 ≤ (τ : ℝ) * series a z) →
      ∃ τ : ℝ, τ ≠ 0 ∧ ∀ᶠ z in 𝓝 x, 0 ≤ τ * ∑' n, c n * z ^ n := by
    rintro x hx τ hτ ⟨η, hη, hz⟩
    refine ⟨τ, by rcases hτ with rfl | rfl <;> norm_num, ?_⟩
    have h1 : ∀ᶠ z in 𝓝 x, |z| < 1 := (continuous_abs.tendsto x).eventually_lt_const hx
    filter_upwards [h1, Metric.ball_mem_nhds x hη] with z hz1 hz2
    rw [hcs z hz1]
    exact hz z (by simpa [Real.dist_eq] using hz2)
  have hτ0 : ∀ τ : ℤ, (τ = 1 ∨ τ = -1) → (τ : ℝ) ≠ 0 ∧ ((τ : ℝ) = 1 ∨ (τ : ℝ) = -1) := by
    rintro τ (rfl | rfl) <;> norm_num
  rcases dich s with cs | ⟨τ, hτ, hts⟩
  · rcases dich t with ct | ⟨τ, hτ, htt⟩
    · -- both crossed: every edit is good
      exfalso
      obtain ⟨N, hN⟩ := sat 1 (Or.inl rfl) (by simpa using cs 1 (Or.inl rfl))
        (by simpa using ct 1 (Or.inl rfl))
      obtain ⟨M, hM⟩ := sat (-1) (Or.inr rfl) (by simpa using cs (-1) (Or.inr rfl))
        (by simpa using ct (-1) (Or.inr rfl))
      have h1 := hN (max N M) (le_max_left _ _)
      have h2 := hM (max N M) (le_max_right _ _)
      omega
    · refine ⟨(JensenStep.touch_large hc hc0 ht0 ht hs hs1 hst.ne (by linarith)
        (by rw [hcs t hat, h₂]) (by rw [hcs s has, h₁]) (ev t hat τ hτ htt)).1, ?_, -τ, by omega,
        sat τ hτ (cs τ (hτ0 τ hτ).2) (near t (fun z => (hη z).2) τ (hτ0 τ hτ).1 htt), ?_⟩
      · intro δ hδ
        obtain ⟨l, hl, hl0⟩ := cs (-1) (Or.inr rfl) δ hδ
        obtain ⟨r, hr, hr0⟩ := cs 1 (Or.inl rfl) δ hδ
        exact ⟨l, r, hl, hr, by linarith, by linarith⟩
      · obtain ⟨η, hη', hz⟩ := htt
        exact ⟨η, hη', fun z hz' => by have := hz z hz'; push_cast; linarith⟩
  · -- the smaller root cannot be touched
    exact absurd (JensenStep.touch_large hc hc0 hs hs1 ht0 ht hst.ne' hp
      (by rw [hcs s has, h₁]) (by rw [hcs t hat, h₂]) (ev s has τ hτ hts)).2 (not_lt.mpr hst.le)

/-- Changing the sign of the variable. -/
theorem reflect
    (series_eq : ∀ a x, series a x = 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) (a : ℕ → ℤ)
    (ha : ∀ n, -1 ≤ a n ∧ a n ≤ 1) :
    ∃ b : ℕ → ℤ, (∀ n, -1 ≤ b n ∧ b n ≤ 1) ∧ ∀ x, series b x = series a (-x) := by
  refine ⟨fun n => (-1) ^ (n + 1) * a n, fun n => ?_, fun x => ?_⟩
  · have := ha n
    rcases neg_one_pow_eq_or ℤ (n + 1) with h | h <;> simp only [h] <;> omega
  · rw [series_eq, series_eq]
    congr 1
    refine tsum_congr fun n => ?_
    push_cast
    rw [neg_pow x]
    ring

end

end LocusApproximation

namespace OMA.R_arxiv_2411_06953_R3

/-- The remaining same-sign case. `0 < s < t < 1`, `s t < 1/2`, `7/10 < t`, and some witness `a`
changes sign at `s`, has constant tail `σ = ±1`, and satisfies `σ a(z) ≤ 0` near `t`.
Then `(s, t)` is not isolated. -/
def H1 : Prop :=
  let series := fun (a : ℕ → ℤ) (x : ℝ) => 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)
  ∀ s t : ℝ, 0 < s → s < t → t < 1 → s * t < 1 / 2 → 7 / 10 < t →
    ∀ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) → series a s = 0 → series a t = 0 →
    (∀ δ : ℝ, 0 < δ → ∃ l r : ℝ, |l - s| < δ ∧ |r - s| < δ ∧ series a l < 0 ∧ 0 < series a r) →
    ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → (∃ N : ℕ, ∀ n, N ≤ n → a n = σ) →
    (∃ η : ℝ, 0 < η ∧ ∀ z : ℝ, |z - t| < η → (σ : ℝ) * series a z ≤ 0) →
    ∀ ε : ℝ, 0 < ε → ∃ q : ℝ × ℝ, q ≠ (s, t) ∧ dist q (s, t) < ε ∧ |q.1| < 1 ∧ |q.2| < 1 ∧
      ∃ b : ℕ → ℤ, (∀ n, -1 ≤ b n ∧ b n ≤ 1) ∧ series b q.1 = 0 ∧ series b q.2 = 0

/-- The opposite-sign case, word for word hypothesis H2 of arxiv-2411.06953.R2 (proved on main). -/
def H2 : Prop :=
  let series := fun (a : ℕ → ℤ) (x : ℝ) => 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)
  ∀ p : ℝ × ℝ, |p.1| < 1 → |p.2| < 1 → p.1 ≠ p.2 → p.1 * p.2 < 0 →
    (∃ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) ∧ series a p.1 = 0 ∧ series a p.2 = 0) →
    (∀ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) → series a p.1 = 0 → series a p.2 = 0 →
      (∃ η : ℝ, 0 < η ∧ ∀ z : ℝ,
        (0 < |z - p.1| → |z - p.1| < η → series a z ≠ 0) ∧
        (0 < |z - p.2| → |z - p.2| < η → series a z ≠ 0)) ∧
      ¬ (∃ᶠ n in Filter.atTop, ∃ b : ℕ → ℤ,
        ((∀ i, -1 ≤ b i ∧ b i ≤ 1) ∧ ∀ i, i ≠ n → b i = a i) ∧
        (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - p.1| < η ∧ series a w * series b p.1 < 0) ∧
        (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - p.2| < η ∧ series a w * series b p.2 < 0))) →
    ∀ ε : ℝ, 0 < ε → ∃ q : ℝ × ℝ, q ≠ p ∧ dist q p < ε ∧ |q.1| < 1 ∧ |q.2| < 1 ∧
      ∃ b : ℕ → ℤ, (∀ n, -1 ≤ b n ∧ b n ≤ 1) ∧ series b q.1 = 0 ∧ series b q.2 = 0

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2411_06953.main := by
  intro h₁ h₂ p hp ε hε
  let series := fun (a : ℕ → ℤ) (x : ℝ) => 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)
  have hs (a : ℕ → ℤ) (x : ℝ) : series a x =
      1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1) := rfl
  change |p.1| < 1 ∧ |p.2| < 1 ∧
    ∃ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) ∧ series a p.1 = 0 ∧ series a p.2 = 0 at hp
  obtain ⟨hp₁, hp₂, a, ha, hza, hzb⟩ := hp
  change ∃ q : ℝ × ℝ, (|q.1| < 1 ∧ |q.2| < 1 ∧
    ∃ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) ∧ series a q.1 = 0 ∧ series a q.2 = 0) ∧
    q ≠ p ∧ dist q p < ε
  suffices hacc : ∃ q : ℝ × ℝ, q ≠ p ∧ dist q p < ε ∧ |q.1| < 1 ∧ |q.2| < 1 ∧
      ∃ b : ℕ → ℤ, (∀ n, -1 ≤ b n ∧ b n ≤ 1) ∧ series b q.1 = 0 ∧ series b q.2 = 0 by
    obtain ⟨q, hne, hd, hq₁, hq₂, b, hb, hq₁z, hq₂z⟩ := hacc
    exact ⟨q, ⟨hq₁, hq₂, b, hb, hq₁z, hq₂z⟩, hne, hd⟩
  by_cases hdiag : p.1 = p.2
  · obtain ⟨y, hy, hd, hy₁, b, hb, hyz⟩ :=
      LocusApproximation.diagonal_accumulation series hs p.1 hp₁ a ha hza ε hε
    refine ⟨(y, y), fun h => hy (congrArg Prod.fst h), ?_, hy₁, hy₁, b, hb, hyz, hyz⟩
    simpa [Prod.dist_eq, ← hdiag] using hd
  by_cases harea : 1 / 2 ≤ |p.1| * |p.2|
  · exact LocusApproximation.area_accumulation series
      (fun s t h1 h2 h3 => AreaRegion.mem_of_area h1 h2 h3) p hp₁ hp₂ harea ε hε
  rw [not_le] at harea
  -- the ordered positive case
  have pos : ∀ s t : ℝ, 0 < s → s < t → t < 1 → s * t < 1 / 2 →
      (∃ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) ∧ series a s = 0 ∧ series a t = 0) →
      ∃ q : ℝ × ℝ, q ≠ (s, t) ∧ dist q (s, t) < ε ∧ |q.1| < 1 ∧ |q.2| < 1 ∧
        ∃ b : ℕ → ℤ, (∀ n, -1 ≤ b n ∧ b n ≤ 1) ∧ series b q.1 = 0 ∧ series b q.2 = 0 := by
    rintro s t hs0 hst ht1 hprod ⟨c, hc, hc₁, hc₂⟩
    have has : |s| < 1 := by rw [abs_of_pos hs0]; linarith
    have hat : |t| < 1 := by rw [abs_of_pos (hs0.trans hst)]; exact ht1
    by_cases hiso : ∃ η : ℝ, 0 < η ∧ ∀ z : ℝ,
        (0 < |z - s| → |z - s| < η → series c z ≠ 0) ∧
        (0 < |z - t| → |z - t| < η → series c z ≠ 0)
    · by_cases hg : ∃ᶠ n in Filter.atTop, ∃ b : ℕ → ℤ,
          ((∀ i, -1 ≤ b i ∧ b i ≤ 1) ∧ ∀ i, i ≠ n → b i = c i) ∧
          (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - s| < η ∧ series c w * series b s < 0) ∧
          (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - t| < η ∧ series c w * series b t < 0)
      · exact LocusApproximation.good_accumulation series hs (s, t) has hat c hc hg ε hε
      · obtain ⟨ht, hcross, σ, hσ, htail, hloc⟩ :=
          LocusApproximation.classify series hs hs0 hst ht1 hprod c hc hc₁ hc₂ hiso hg
        exact h₁ s t hs0 hst ht1 hprod ht c hc hc₁ hc₂ hcross σ hσ htail hloc ε hε
    · exact LocusApproximation.nonisolated_accumulation series (s, t) has hat c hc hc₁ hc₂ hiso ε hε
  -- both positive, in any order
  have pos' : ∀ s t : ℝ, 0 < s → 0 < t → s ≠ t → s < 1 → t < 1 → s * t < 1 / 2 →
      (∃ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) ∧ series a s = 0 ∧ series a t = 0) →
      ∃ q : ℝ × ℝ, q ≠ (s, t) ∧ dist q (s, t) < ε ∧ |q.1| < 1 ∧ |q.2| < 1 ∧
        ∃ b : ℕ → ℤ, (∀ n, -1 ≤ b n ∧ b n ≤ 1) ∧ series b q.1 = 0 ∧ series b q.2 = 0 := by
    rintro s t hs0 ht0 hne hs1 ht1 hprod ⟨c, hc, hc₁, hc₂⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact pos s t hs0 h ht1 hprod ⟨c, hc, hc₁, hc₂⟩
    · obtain ⟨q, hq, hd, hq₁, hq₂, b, hb, hb₁, hb₂⟩ :=
        pos t s ht0 h hs1 (by rwa [mul_comm]) ⟨c, hc, hc₂, hc₁⟩
      refine ⟨(q.2, q.1), ?_, ?_, hq₂, hq₁, b, hb, hb₂, hb₁⟩
      · intro he
        rw [Prod.mk.injEq] at he
        exact hq (Prod.ext he.2 he.1)
      · rw [Prod.dist_eq] at hd ⊢
        rwa [max_comm]
  have hx0 := LocusApproximation.root_ne_zero series hs hza
  have hy0 := LocusApproximation.root_ne_zero series hs hzb
  rcases lt_trichotomy (p.1 * p.2) 0 with hneg | hzero | hpos
  · by_cases hbad : ∃ c : ℕ → ℤ, (∀ n, -1 ≤ c n ∧ c n ≤ 1) ∧ series c p.1 = 0 ∧
        series c p.2 = 0 ∧ ¬ (∃ η : ℝ, 0 < η ∧ ∀ z : ℝ,
          (0 < |z - p.1| → |z - p.1| < η → series c z ≠ 0) ∧
          (0 < |z - p.2| → |z - p.2| < η → series c z ≠ 0))
    · obtain ⟨c, hc, hc₁, hc₂, hiso⟩ := hbad
      exact LocusApproximation.nonisolated_accumulation series p hp₁ hp₂ c hc hc₁ hc₂ hiso ε hε
    by_cases hgood : ∃ c : ℕ → ℤ, (∀ n, -1 ≤ c n ∧ c n ≤ 1) ∧ series c p.1 = 0 ∧
        series c p.2 = 0 ∧ (∃ᶠ n in Filter.atTop, ∃ b : ℕ → ℤ,
          ((∀ i, -1 ≤ b i ∧ b i ≤ 1) ∧ ∀ i, i ≠ n → b i = c i) ∧
          (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - p.1| < η ∧ series c w * series b p.1 < 0) ∧
          (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - p.2| < η ∧ series c w * series b p.2 < 0))
    · obtain ⟨c, hc, _, _, hg⟩ := hgood
      exact LocusApproximation.good_accumulation series hs p hp₁ hp₂ c hc hg ε hε
    exact h₂ p hp₁ hp₂ hdiag hneg ⟨a, ha, hza, hzb⟩ (fun c hc hc₁ hc₂ =>
      ⟨by_contra fun h => hbad ⟨c, hc, hc₁, hc₂, h⟩,
        fun h => hgood ⟨c, hc, hc₁, hc₂, h⟩⟩) ε hε
  · exact absurd hzero (mul_ne_zero hx0 hy0)
  · rcases mul_pos_iff.mp hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos h1, abs_of_pos h2] at harea
      exact pos' p.1 p.2 h1 h2 hdiag (abs_lt.mp hp₁).2 (abs_lt.mp hp₂).2 harea ⟨a, ha, hza, hzb⟩
    · rw [abs_of_neg h1, abs_of_neg h2] at harea
      obtain ⟨b, hb, hbs⟩ := LocusApproximation.reflect series hs a ha
      obtain ⟨q, hq, hd, hq₁, hq₂, c, hc, hc₁, hc₂⟩ :=
        pos' (-p.1) (-p.2) (neg_pos.mpr h1) (neg_pos.mpr h2) (fun h => hdiag (neg_injective h))
          (by linarith [(abs_lt.mp hp₁).1]) (by linarith [(abs_lt.mp hp₂).1]) harea
          ⟨b, hb, by rw [hbs, neg_neg]; exact hza, by rw [hbs, neg_neg]; exact hzb⟩
      obtain ⟨d, hd', hds⟩ := LocusApproximation.reflect series hs c hc
      refine ⟨(-q.1, -q.2), ?_, ?_, by rwa [abs_neg], by rwa [abs_neg], d, hd',
        by rw [hds, neg_neg]; exact hc₁, by rw [hds, neg_neg]; exact hc₂⟩
      · rintro rfl
        exact hq (by simp)
      · rw [Prod.dist_eq] at hd ⊢
        simp only [Real.dist_eq] at hd ⊢
        have e1 : |-q.1 - p.1| = |q.1 - -p.1| := by rw [← abs_neg]; ring_nf
        have e2 : |-q.2 - p.2| = |q.2 - -p.2| := by rw [← abs_neg]; ring_nf
        rwa [e1, e2]

end OMA.R_arxiv_2411_06953_R3
