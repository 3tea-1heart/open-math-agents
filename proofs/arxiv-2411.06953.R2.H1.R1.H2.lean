import OMAReductions.R_arxiv_2411_06953_R2_H1_R1
import Mathlib

-- Step arxiv-2411.06953.R2.H1.R1.H2: restricted-fiber contradiction theorem on [-r, r]
-- Credit: @bigdegenenergy

open Filter Topology Set
open OMA.R_arxiv_2411_06953_R2_H1_R1

namespace OMA.P_arxiv_2411_06953_R2_H1_R1_H2

private abbrev Dig := ℕ → ℤ

private def Valid (a : Dig) : Prop := ∀ n, -1 ≤ a n ∧ a n ≤ 1

private noncomputable def F (a : Dig) (x : ℝ) : ℝ :=
  1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)

private def Cross (a : Dig) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ l r, |l - x| < ε ∧ |r - x| < ε ∧ F a l < 0 ∧ 0 < F a r

private def Pushes (a b : Dig) (x : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - x| < η ∧ F a w * F b x < 0

private def Rigid (x y : ℝ) : Prop :=
  ∀ a, Valid a → F a x = 0 → F a y = 0 →
    (∃ η : ℝ, 0 < η ∧ ∀ z : ℝ,
      (0 < |z - x| → |z - x| < η → F a z ≠ 0) ∧
      (0 < |z - y| → |z - y| < η → F a z ≠ 0)) ∧
    ¬ (∃ᶠ n in atTop, ∃ b, (Valid b ∧ ∀ i, i ≠ n → b i = a i) ∧
      Pushes a b x ∧ Pushes a b y)

private noncomputable def val (c : Dig) (x : ℝ) : ℝ :=
  ∑' n : ℕ, (c n : ℝ) * x ^ n

private def cut (c : Dig) (n : ℕ) : Dig :=
  fun i => c (i + n)

private def Stay (s r : ℝ) (c : Dig) : Prop :=
  ∀ n : ℕ, |val (cut c n) s| ≤ r

private def Reach (s t r x y : ℝ) : Prop :=
  ∃ c, Valid c ∧ Stay s r c ∧ val c s = x ∧ val c t = y

private def Above (s t r x y : ℝ) : Prop :=
  ∃ z, Reach s t r x z ∧ y < z

private def OuterBridge1 (s t r : ℝ) : Prop :=
  ∀ u v : ℝ, |u| ≤ r → |v| ≤ r → s * (u + v) = 1 → r < |u - v| →
    ∃ y₁ y₂, Reach s t r u y₁ ∧ Reach s t r v y₂ ∧ 1 < t * (y₁ + y₂)

private def OuterBridge2 (s t r : ℝ) : Prop :=
  ∀ u v : ℝ, |u| ≤ r → |v| ≤ r → s * (u + v) = -1 → r < |u - v| →
    ∃ y₁ y₂, Reach s t r u y₁ ∧ Reach s t r v y₂ ∧ -1 < t * (y₁ + y₂)

private def tail (c : Dig) : Dig := fun i => c (i + 1)

private def first (d : ℤ) (c : Dig) : Dig
  | 0 => d
  | n + 1 => c n

private def Bd (f : ℕ → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ n, |f n| ≤ M

private lemma digit_abs {a : Dig} (ha : Valid a) (i : ℕ) : |(a i : ℝ)| ≤ 1 := by
  obtain ⟨h1, h2⟩ := ha i
  exact abs_le.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private lemma tail_ok {c : Dig} (hc : Valid c) : Valid (tail c) :=
  fun i => hc (i + 1)

private lemma cut_ok {c : Dig} (hc : Valid c) (n : ℕ) : Valid (cut c n) :=
  fun i => hc (i + n)

private lemma cut_zero (c : Dig) : cut c 0 = c := by
  funext i; simp [cut]

private lemma cut_succ (c : Dig) (n : ℕ) : cut c (n + 1) = tail (cut c n) := by
  funext i
  simp only [cut, tail]
  congr 1
  omega

private lemma neg_ok {c : Dig} (hc : Valid c) : Valid (-c) := by
  intro i
  obtain ⟨h1, h2⟩ := hc i
  change -1 ≤ -c i ∧ -c i ≤ 1
  omega

private lemma first_ok {d : ℤ} {c : Dig} (hd : -1 ≤ d ∧ d ≤ 1) (hc : Valid c) :
    Valid (first d c) := by
  rintro (_ | n)
  · exact hd
  · exact hc n

private lemma summable_val {c : Dig} (hc : Valid c) {x : ℝ} (hx : |x| < 1) :
    Summable fun n : ℕ => (c n : ℝ) * x ^ n := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg x) hx) ?_
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_of_le_one_left (by positivity) (digit_abs hc n)

private lemma summable_F {c : Dig} (hc : Valid c) {x : ℝ} (hx : |x| < 1) :
    Summable fun n : ℕ => (c n : ℝ) * x ^ (n + 1) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg x) hx).mul_right |x|) ?_
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_pow, ← pow_succ]
  exact mul_le_of_le_one_left (by positivity) (digit_abs hc n)

private lemma val_rec {c : Dig} (hc : Valid c) {x : ℝ} (hx : |x| < 1) :
    val c x = (c 0 : ℝ) + x * val (tail c) x := by
  unfold val tail
  rw [(summable_val hc hx).tsum_eq_zero_add]
  simp only [pow_zero, mul_one, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  rw [pow_succ']
  ring

private lemma val_first {d : ℤ} {c : Dig} (hc : Valid c) (hd : -1 ≤ d ∧ d ≤ 1)
    {x : ℝ} (hx : |x| < 1) :
    val (first d c) x = (d : ℝ) + x * val c x := by
  rw [val_rec (first_ok hd hc) hx]
  rfl

private lemma val_neg (c : Dig) (x : ℝ) : val (-c) x = -val c x := by
  unfold val
  rw [← tsum_neg]
  apply tsum_congr
  intro n
  change ((-c n : ℤ) : ℝ) * x ^ n = -((c n : ℝ) * x ^ n)
  push_cast
  ring

private lemma F_val {c : Dig} (_hc : Valid c) {x : ℝ} (_hx : |x| < 1) :
    F c x = 1 + x * val c x := by
  unfold F val
  rw [← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  rw [pow_succ']
  ring

private lemma val_bound {c : Dig} (hc : Valid c) {x : ℝ} (hx : |x| < 1) :
    |val c x| ≤ (1 - |x|)⁻¹ := by
  have hs := summable_val hc hx
  have hg := summable_geometric_of_lt_one (abs_nonneg x) hx
  unfold val
  rw [← Real.norm_eq_abs, ← tsum_geometric_of_lt_one (abs_nonneg x) hx]
  refine (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum (fun n => ?_) hg)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_of_le_one_left (by positivity) (digit_abs hc n)

private lemma sum_val {a b c : Dig} (ha : Valid a) (hb : Valid b) {x : ℝ} (hx : |x| < 1)
    (he : ∀ i, a i + b i = c i) : val a x + val b x = val c x := by
  unfold val
  rw [← (summable_val ha hx).tsum_add (summable_val hb hx)]
  apply tsum_congr
  intro i
  rw [← he i, Int.cast_add, add_mul]

private lemma shadows {u v : ℕ → ℝ} {x : ℝ} (hx : |x| < 1) (hu : Bd u) (hv : Bd v)
    (hr : ∀ n, u n - v n = x * (u (n + 1) - v (n + 1))) : u 0 = v 0 := by
  obtain ⟨M, _, hM⟩ := hu
  obtain ⟨N, _, hN⟩ := hv
  have hiter : ∀ n, |u 0 - v 0| ≤ |x| ^ n * (M + N) := by
    intro n
    have he : u 0 - v 0 = x ^ n * (u n - v n) := by
      induction n with
      | zero => simp
      | succ n ih => rw [ih, hr n, pow_succ]; ring
    rw [he, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add (hM n) (hN n))) (by positivity)
  have hlim : Tendsto (fun n : ℕ => |x| ^ n * (M + N)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg x) hx).mul_const (M + N)
  have h0 : |u 0 - v 0| ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Eventually.of_forall hiter)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

private lemma readStream {c : Dig} (hc : Valid c) {x : ℝ} (hx : |x| < 1)
    {u : ℕ → ℝ} (hu : Bd u) (hr : ∀ n, u n = (c n : ℝ) + x * u (n + 1)) :
    val c x = u 0 := by
  have hbd : Bd (fun n => val (cut c n) x) :=
    ⟨(1 - |x|)⁻¹, inv_nonneg.mpr (sub_nonneg.mpr hx.le), fun n => val_bound (cut_ok hc n) hx⟩
  apply shadows hx hbd hu
  intro n
  rw [val_rec (cut_ok hc n) hx, cut_succ, hr n]
  have he : cut c n 0 = c n := by simp [cut]
  rw [he]
  ring

private lemma iterateChoice {ι κ : Type} {P : ℕ → ι → Prop} {R : ℕ → ι → κ → ι → Prop}
    {x : ι} (hx : P 0 x)
    (step : ∀ n y, P n y → ∃ d z, P (n + 1) z ∧ R n y d z) :
    ∃ (u : ℕ → ι) (c : ℕ → κ), u 0 = x ∧ (∀ n, P n (u n)) ∧ ∀ n, R n (u n) (c n) (u (n + 1)) := by
  classical
  let next : (n : ℕ) → {y : ι // P n y} → κ × {z : ι // P (n + 1) z} :=
    fun n y =>
      let h := step n y.1 y.2
      (Classical.choose h, ⟨Classical.choose (Classical.choose_spec h),
        (Classical.choose_spec (Classical.choose_spec h)).1⟩)
  let recSeq : (n : ℕ) → {y : ι // P n y} :=
    Nat.rec ⟨x, hx⟩ fun n cur => (next n cur).2
  refine ⟨fun n => (recSeq n).1, fun n => (next n (recSeq n)).1, rfl, fun n => (recSeq n).2, fun n => ?_⟩
  exact (Classical.choose_spec (Classical.choose_spec (step n (recSeq n).1 (recSeq n).2))).2

private lemma Stay_tail {s r : ℝ} {c : Dig} (h : Stay s r c) : Stay s r (tail c) := by
  intro n
  have he : cut (tail c) n = cut c (n + 1) := by
    funext i
    simp only [cut, tail]
    congr 1
  rw [he]
  exact h (n + 1)

private lemma Stay_neg {s r : ℝ} {c : Dig} (h : Stay s r c) : Stay s r (-c) := by
  intro n
  have he : cut (-c) n = -cut c n := by funext i; rfl
  rw [he, val_neg, abs_neg]
  exact h n

private lemma Stay_prepend {s r : ℝ} {d : ℤ} {c : Dig} (hs : |s| < 1)
    (hc : Valid c) (hd : -1 ≤ d ∧ d ≤ 1) (hst : Stay s r c)
    (h0 : |(d : ℝ) + s * val c s| ≤ r) : Stay s r (first d c) := by
  rintro (_ | n)
  · rw [cut_zero, val_first hc hd hs]; exact h0
  · have he : cut (first d c) (n + 1) = cut c n := by funext i; rfl
    rw [he]
    exact hst n

private lemma Reach_neg {s t r x y : ℝ} (h : Reach s t r x y) :
    Reach s t r (-x) (-y) := by
  obtain ⟨c, hc, hst, hx, hy⟩ := h
  exact ⟨-c, neg_ok hc, Stay_neg hst, by rw [val_neg, hx], by rw [val_neg, hy]⟩

private lemma Reach_prepend {s t r x y : ℝ} {d : ℤ}
    (hs : |s| < 1) (ht : |t| < 1) (hd : -1 ≤ d ∧ d ≤ 1)
    (h0 : |(d : ℝ) + s * x| ≤ r) (h : Reach s t r x y) :
    Reach s t r ((d : ℝ) + s * x) ((d : ℝ) + t * y) := by
  obtain ⟨c, hc, hst, rfl, rfl⟩ := h
  exact ⟨first d c, first_ok hd hc, Stay_prepend hs hc hd hst h0,
    val_first hc hd hs, val_first hc hd ht⟩

/-- Forward invariance of `[0, s⁻¹]` under the greedy rule proves `Above s t r (s⁻¹) (t⁻¹)`
unconditionally for all `1/2 < s < t < 1` and `s⁻¹ ≤ r`. -/
private lemma above_pos_inv {s t r : ℝ} (hs : 1 / 2 < s) (hst : s < t) (ht1 : t < 1)
    (hr : s⁻¹ ≤ r) : Above s t r s⁻¹ t⁻¹ := by
  have hs0 : 0 < s := by linarith
  have hs1 : s < 1 := hst.trans ht1
  have ht0 : 0 < t := hs0.trans hst
  have hsa : |s| < 1 := by rwa [abs_of_pos hs0]
  have hta : |t| < 1 := by rwa [abs_of_pos ht0]
  have step : ∀ _ : ℕ, ∀ x : ℝ, (0 ≤ x ∧ x ≤ s⁻¹) →
      ∃ (d : ℤ) (z : ℝ), (0 ≤ z ∧ z ≤ s⁻¹) ∧ (-1 ≤ d ∧ d ≤ 1) ∧ x = (d : ℝ) + s * z := by
    intro _ x ⟨hx0, hx1⟩
    by_cases h1 : x ≤ 1
    · refine ⟨0, x / s, ⟨div_nonneg hx0 hs0.le, (div_le_iff₀ hs0).mpr (by rw [inv_mul_cancel₀ hs0.ne']; exact h1)⟩,
        by decide, ?_⟩
      simp [mul_div_cancel₀ _ hs0.ne']
    · push Not at h1
      have hup : (x - 1) / s ≤ s⁻¹ := by
        rw [div_le_iff₀ hs0, inv_mul_cancel₀ hs0.ne']
        have hinv : s⁻¹ < 2 := by
          rw [inv_lt_comm₀ hs0 (by norm_num : (0 : ℝ) < 2)]
          linarith
        linarith
      refine ⟨1, (x - 1) / s, ⟨div_nonneg (by linarith) hs0.le, hup⟩, by decide, ?_⟩
      simp [mul_div_cancel₀ _ hs0.ne']
  obtain ⟨u, c, hu0, hub, hrec⟩ := iterateChoice
    (P := fun _ x => 0 ≤ x ∧ x ≤ s⁻¹)
    (R := fun _ x (d : ℤ) z => (-1 ≤ d ∧ d ≤ 1) ∧ x = (d : ℝ) + s * z)
    ⟨inv_nonneg.mpr hs0.le, le_rfl⟩ step
  have hc : Valid c := fun n => (hrec n).1
  have hval_u : ∀ n, val (cut c n) s = u n := by
    intro n
    have h := readStream (cut_ok hc n) hsa ⟨s⁻¹, inv_nonneg.mpr hs0.le, fun k => by
      rw [abs_of_nonneg (hub (k + n)).1]; exact (hub (k + n)).2⟩ fun k => by
      simpa [cut, Nat.add_right_comm k 1 n] using (hrec (k + n)).2
    simpa only [zero_add] using h
  have hstay : Stay s r c := by
    intro n
    rw [hval_u n, abs_of_nonneg (hub n).1]
    exact (hub n).2.trans hr
  have hcs : val c s = s⁻¹ := by simpa [cut_zero, hu0] using hval_u 0
  -- Summation by parts: val c t = u 0 + (t - s) * ∑' n, u (n + 1) * t ^ n ≥ u 0 = s⁻¹ > t⁻¹!
  have hsu : Summable fun n : ℕ => u n * t ^ n := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one ht0.le ht1).mul_left s⁻¹) ?_
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hub n).1, abs_of_nonneg (pow_nonneg ht0.le n)]
    exact mul_le_mul_of_nonneg_right (hub n).2 (pow_nonneg ht0.le n)
  have hsu1 : Summable fun n : ℕ => u (n + 1) * t ^ n := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one ht0.le ht1).mul_left s⁻¹) ?_
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hub (n + 1)).1, abs_of_nonneg (pow_nonneg ht0.le n)]
    exact mul_le_mul_of_nonneg_right (hub (n + 1)).2 (pow_nonneg ht0.le n)
  have hparts : val c t = u 0 + (t - s) * ∑' n : ℕ, u (n + 1) * t ^ n := by
    have hsplit : val c t = (∑' n : ℕ, u n * t ^ n) - s * ∑' n : ℕ, u (n + 1) * t ^ n := by
      unfold val
      rw [← tsum_mul_left, ← hsu.tsum_sub (hsu1.mul_left s)]
      apply tsum_congr
      intro n
      have hn : (c n : ℝ) = u n - s * u (n + 1) := by linarith [(hrec n).2]
      rw [hn]
      ring
    rw [hsplit, hsu.tsum_eq_zero_add]
    simp only [pow_zero, mul_one]
    have hshift : (∑' n : ℕ, u (n + 1) * t ^ (n + 1)) = t * ∑' n : ℕ, u (n + 1) * t ^ n := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      rw [pow_succ']
      ring
    rw [hshift]
    ring
  have hnonneg : 0 ≤ ∑' n : ℕ, u (n + 1) * t ^ n :=
    tsum_nonneg fun n => mul_nonneg (hub (n + 1)).1 (pow_nonneg ht0.le n)
  have hge : s⁻¹ ≤ val c t := by
    rw [hparts, hu0]
    nlinarith
  have hgt : t⁻¹ < s⁻¹ := (inv_lt_inv₀ ht0 hs0).mpr hst
  exact ⟨val c t, ⟨c, hc, hstay, hcs, rfl⟩, hgt.trans_le hge⟩

private lemma split_digit_r {s r w : ℝ} {k : ℤ}
    (hs0 : 0 < s) (hsr : 1 ≤ s * r) (hrm : (1 - s) * r < 1)
    (hk : -1 ≤ k ∧ k ≤ 1) (hw : |w| ≤ r) :
    ∃ (d : ℤ × ℤ) (z : ℝ), |z| ≤ r ∧ (-1 ≤ d.1 ∧ d.1 ≤ 1) ∧ (-1 ≤ d.2 ∧ d.2 ≤ 1) ∧
      d.1 + d.2 = k ∧ w = (d.1 : ℝ) - d.2 + s * z := by
  obtain ⟨hl, hu⟩ := abs_le.mp hw
  have aux : ∀ d e : ℤ, (-1 ≤ d ∧ d ≤ 1) → (-1 ≤ e ∧ e ≤ 1) → d + e = k →
      |w - ((d : ℝ) - e)| ≤ s * r →
      ∃ (f : ℤ × ℤ) (z : ℝ), |z| ≤ r ∧ (-1 ≤ f.1 ∧ f.1 ≤ 1) ∧ (-1 ≤ f.2 ∧ f.2 ≤ 1) ∧
        f.1 + f.2 = k ∧ w = (f.1 : ℝ) - f.2 + s * z := by
    intro d e hd he h h1
    refine ⟨(d, e), (w - ((d : ℝ) - e)) / s, ?_, hd, he, h, ?_⟩
    · rw [abs_div, abs_of_pos hs0, div_le_iff₀ hs0, mul_comm r s]
      exact h1
    · dsimp
      rw [mul_div_cancel₀ _ hs0.ne']
      ring
  rcases (show k = -1 ∨ k = 0 ∨ k = 1 by omega) with rfl | rfl | rfl
  · by_cases h : w ≤ 0
    · exact aux (-1) 0 (by decide) (by decide) rfl
        (by norm_num; rw [abs_le]; constructor <;> linarith)
    · exact aux 0 (-1) (by decide) (by decide) rfl
        (by norm_num; rw [abs_le]; constructor <;> linarith)
  · rcases le_or_gt w (-1) with h | h
    · exact aux (-1) 1 (by decide) (by decide) rfl
        (by norm_num; rw [abs_le]; constructor <;> linarith)
    rcases le_or_gt w 1 with h1 | h1
    · exact aux 0 0 (by decide) (by decide) rfl
        (by norm_num; rw [abs_le]; constructor <;> linarith)
    · exact aux 1 (-1) (by decide) (by decide) rfl
        (by norm_num; rw [abs_le]; constructor <;> linarith)
  · by_cases h : w ≤ 0
    · exact aux 0 1 (by decide) (by decide) rfl
        (by norm_num; rw [abs_le]; constructor <;> linarith)
    · exact aux 1 0 (by decide) (by decide) rfl
        (by norm_num; rw [abs_le]; constructor <;> linarith)

private lemma split_reach_r {s t r u v y : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht : |t| < 1)
    (hsr : 1 ≤ s * r) (hrm : (1 - s) * r < 1)
    (h : Reach s t r (u + v) y) (huv : |u - v| ≤ r) :
    ∃ y₁ y₂, Reach s t r u y₁ ∧ Reach s t r v y₂ ∧ y₁ + y₂ = y := by
  have hsa : |s| < 1 := by rwa [abs_of_pos hs0]
  have hr0 : 0 ≤ r := by nlinarith
  obtain ⟨c, hc, hstay, h1, h2⟩ := h
  obtain ⟨w, d, hw0, hwb, hwr⟩ := iterateChoice
    (P := fun _ z => |z| ≤ r)
    (R := fun n z (f : ℤ × ℤ) z' => (-1 ≤ f.1 ∧ f.1 ≤ 1) ∧ (-1 ≤ f.2 ∧ f.2 ≤ 1) ∧
      f.1 + f.2 = c n ∧ z = (f.1 : ℝ) - f.2 + s * z')
    huv (fun n _ hz => split_digit_r hs0 hsr hrm (hc n) hz)
  let a : Dig := fun n => (d n).1
  let b : Dig := fun n => (d n).2
  have ha : Valid a := fun n => (hwr n).1
  have hb : Valid b := fun n => (hwr n).2.1
  have hab : ∀ n, a n + b n = c n := fun n => (hwr n).2.2.1
  have hsum_n : ∀ n, val (cut a n) s + val (cut b n) s = val (cut c n) s := fun n =>
    sum_val (cut_ok ha n) (cut_ok hb n) hsa (fun i => hab (i + n))
  have hdiff_n : ∀ n, val (cut a n) s - val (cut b n) s = w n := by
    intro n
    let q : ℕ → ℝ := fun k => val (cut a (k + n)) s - val (cut b (k + n)) s
    have hq : Bd q := ⟨(1 - |s|)⁻¹ + (1 - |s|)⁻¹, by
      have : 0 ≤ (1 - |s|)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hsa.le); linarith,
      fun k => (abs_sub _ _).trans (add_le_add (val_bound (cut_ok ha _) hsa) (val_bound (cut_ok hb _) hsa))⟩
    have hw_bd : Bd (fun k => w (k + n)) := ⟨r, hr0, fun k => hwb (k + n)⟩
    have hsh := shadows hsa hq hw_bd fun k => by
      dsimp only [q]
      have hkn : k + 1 + n = k + n + 1 := by omega
      rw [hkn, cut_succ a, cut_succ b]
      have ha1 := val_rec (cut_ok ha (k + n)) hsa
      have hb1 := val_rec (cut_ok hb (k + n)) hsa
      have hstep : w (k + n) = (a (k + n) : ℝ) - b (k + n) + s * w (k + n + 1) := (hwr (k + n)).2.2.2
      have hac : cut a (k + n) 0 = a (k + n) := by simp [cut]
      have hbc : cut b (k + n) 0 = b (k + n) := by simp [cut]
      rw [hac] at ha1; rw [hbc] at hb1
      linarith
    simpa [q] using hsh
  have hstay_a : Stay s r a := by
    intro n
    have hsum := hsum_n n
    have hdiff := hdiff_n n
    have hc_b := abs_le.mp (hstay n)
    have hw_b := abs_le.mp (hwb n)
    rw [abs_le]
    constructor <;> linarith
  have hstay_b : Stay s r b := by
    intro n
    have hsum := hsum_n n
    have hdiff := hdiff_n n
    have hc_b := abs_le.mp (hstay n)
    have hw_b := abs_le.mp (hwb n)
    rw [abs_le]
    constructor <;> linarith
  have hs0_eq : val a s + val b s = u + v := by simpa [cut_zero, h1] using hsum_n 0
  have hd0_eq : val a s - val b s = u - v := by simpa [cut_zero, hw0] using hdiff_n 0
  exact ⟨val a t, val b t,
    ⟨a, ha, hstay_a, by linarith, rfl⟩,
    ⟨b, hb, hstay_b, by linarith, rfl⟩,
    (sum_val ha hb ht hab).trans h2⟩

private def Band (s t r x y : ℝ) : Prop :=
  Above s t r x y ∧ Above s t r (-x) (-y)

private def Feas (s r x : ℝ) (d : ℤ) : Prop :=
  (-1 ≤ d ∧ d ≤ 1) ∧ |(x - (d : ℝ)) / s| ≤ r

private lemma high_digit {s t r x y : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (h : Above s t r x y) :
    ∃ d : ℤ, Feas s r x d ∧ Above s t r ((x - (d : ℝ)) / s) ((y - d) / t) := by
  have hsa : |s| < 1 := by rwa [abs_of_pos hs0]
  have hta : |t| < 1 := by rwa [abs_of_pos ht0]
  obtain ⟨z, ⟨c, hc, hst, hx, hy⟩, hz⟩ := h
  have h1 : (x - (c 0 : ℝ)) / s = val (tail c) s := by
    rw [div_eq_iff hs0.ne']
    linarith [val_rec hc hsa]
  refine ⟨c 0, ⟨hc 0, by rw [h1]; exact hst 1⟩, val (tail c) t,
    ⟨tail c, tail_ok hc, Stay_tail hst, h1.symm, rfl⟩, ?_⟩
  rw [div_lt_iff₀ ht0]
  linarith [val_rec hc hta]

private lemma low_digit {s t r x y : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (h : Above s t r (-x) (-y)) :
    ∃ d : ℤ, Feas s r x d ∧ Above s t r (-((x - (d : ℝ)) / s)) (-((y - d) / t)) := by
  obtain ⟨d, ⟨h1, h2⟩, h3⟩ := high_digit hs0 hs1 ht0 ht1 h
  refine ⟨-d, ⟨by omega, ?_⟩, ?_⟩
  · rw [Int.cast_neg, show (x - -(d : ℝ)) / s = -((-x - d) / s) by ring, abs_neg]
    exact h2
  · rw [Int.cast_neg, show -((x - -(d : ℝ)) / s) = (-x - d) / s by ring,
      show -((y - -(d : ℝ)) / t) = (-y - d) / t by ring]
    exact h3

private lemma mid_digit {s r x : ℝ} {d e : ℤ} (hs0 : 0 < s)
    (hd : Feas s r x d) (he : Feas s r x e) (hsum : d + e = 0) :
    Feas s r x 0 := by
  have h : (d : ℝ) + e = 0 := by exact_mod_cast hsum
  obtain ⟨h1, h2⟩ := abs_le.mp hd.2
  obtain ⟨h3, h4⟩ := abs_le.mp he.2
  rw [le_div_iff₀ hs0] at h1 h3
  rw [div_le_iff₀ hs0] at h2 h4
  refine ⟨by decide, ?_⟩
  rw [Int.cast_zero, sub_zero, abs_le, le_div_iff₀ hs0, div_le_iff₀ hs0]
  constructor <;> linarith

private lemma bridge_both {s t r : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (hsr : 1 ≤ s * r) (hrm : (1 - s) * r < 1)
    (hpos : Above s t r s⁻¹ t⁻¹) (hneg : Above s t r (-s⁻¹) (-t⁻¹))
    (hob1 : OuterBridge1 s t r) (hob2 : OuterBridge2 s t r)
    {u v : ℝ} (hu : |u| ≤ r) (hv : |v| ≤ r)
    (hsum : s * (u + v) = 1 ∨ s * (u + v) = -1) :
    ∃ y₁ y₂, Reach s t r u y₁ ∧ Reach s t r v y₂ ∧ s * (u + v) < t * (y₁ + y₂) := by
  have hta : |t| < 1 := by rwa [abs_of_pos ht0]
  rcases hsum with h1 | h1
  · rw [h1]
    by_cases hin : |u - v| ≤ r
    · obtain ⟨y, hy, hyt⟩ := hpos
      have huv : u + v = s⁻¹ := mul_left_cancel₀ hs0.ne' (by rw [h1, mul_inv_cancel₀ hs0.ne'])
      rw [← huv] at hy
      obtain ⟨y₁, y₂, h1', h2', heq⟩ := split_reach_r hs0 hs1 hta hsr hrm hy hin
      exact ⟨y₁, y₂, h1', h2', by rw [heq]; have := mul_lt_mul_of_pos_left hyt ht0; rwa [mul_inv_cancel₀ ht0.ne'] at this⟩
    · exact hob1 u v hu hv h1 (lt_of_not_ge hin)
  · rw [h1]
    by_cases hin : |u - v| ≤ r
    · obtain ⟨y, hy, hyt⟩ := hneg
      have huv : u + v = -s⁻¹ := mul_left_cancel₀ hs0.ne' (by rw [h1, mul_neg, mul_inv_cancel₀ hs0.ne'])
      rw [← huv] at hy
      obtain ⟨y₁, y₂, h1', h2', heq⟩ := split_reach_r hs0 hs1 hta hsr hrm hy hin
      exact ⟨y₁, y₂, h1', h2', by rw [heq]; have := mul_lt_mul_of_pos_left hyt ht0; rwa [mul_neg, mul_inv_cancel₀ ht0.ne'] at this⟩
    · exact hob2 u v hu hv h1 (lt_of_not_ge hin)

private lemma adjacent {s t r x y : ℝ} {d e : ℤ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (hsr : 1 ≤ s * r) (hrm : (1 - s) * r < 1)
    (hpos : Above s t r s⁻¹ t⁻¹) (hneg : Above s t r (-s⁻¹) (-t⁻¹))
    (hob1 : OuterBridge1 s t r) (hob2 : OuterBridge2 s t r)
    (hd : Feas s r x d) (he : Feas s r x e) (hde : e - d = 1 ∨ e - d = -1) :
    Above s t r ((x - (d : ℝ)) / s) ((y - d) / t) ∨
    Above s t r (-((x - (e : ℝ)) / s)) (-((y - e) / t)) := by
  have heq : s * ((x - (d : ℝ)) / s + -((x - (e : ℝ)) / s)) = (e : ℝ) - d := by
    field_simp [hs0.ne']
    ring
  have h1 : (e : ℝ) - d = 1 ∨ (e : ℝ) - d = -1 := by exact_mod_cast hde
  obtain ⟨y₁, y₂, hy1, hy2, hlt⟩ := bridge_both hs0 hs1 ht0 ht1 hsr hrm hpos hneg hob1 hob2
    hd.2 (by rw [abs_neg]; exact he.2) (by rwa [heq])
  rw [heq] at hlt
  rcases lt_or_ge ((y - (d : ℝ)) / t) y₁ with hl | hl
  · exact Or.inl ⟨y₁, hy1, hl⟩
  · right
    refine ⟨y₂, hy2, ?_⟩
    rw [← neg_div, div_lt_iff₀ ht0]
    rw [le_div_iff₀ ht0] at hl
    linarith

private lemma band_step {s t r x y : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (hsr : 1 ≤ s * r) (hrm : (1 - s) * r < 1)
    (hpos : Above s t r s⁻¹ t⁻¹) (hneg : Above s t r (-s⁻¹) (-t⁻¹))
    (hob1 : OuterBridge1 s t r) (hob2 : OuterBridge2 s t r)
    (h : Band s t r x y) :
    ∃ d : ℤ, (-1 ≤ d ∧ d ≤ 1) ∧ Band s t r ((x - (d : ℝ)) / s) ((y - d) / t) := by
  obtain ⟨d, hd, h1⟩ := high_digit hs0 hs1 ht0 ht1 h.1
  obtain ⟨e, he, h2⟩ := low_digit hs0 hs1 ht0 ht1 h.2
  by_contra hn
  have hl : ¬ Above s t r (-((x - (d : ℝ)) / s)) (-((y - d) / t)) :=
    fun h3 => hn ⟨d, hd.1, h1, h3⟩
  have hu : ¬ Above s t r ((x - (e : ℝ)) / s) ((y - e) / t) :=
    fun h3 => hn ⟨e, he.1, h3, h2⟩
  have hdne : d ≠ e := by rintro rfl; exact hu h1
  have hn1 : ¬ (d - e = 1 ∨ d - e = -1) := fun h3 =>
    (adjacent hs0 hs1 ht0 ht1 hsr hrm hpos hneg hob1 hob2 he hd h3).elim hu hl
  obtain ⟨d1, d2⟩ := hd.1
  obtain ⟨e1, e2⟩ := he.1
  have h0 := mid_digit hs0 hd he (by omega)
  exact hn ⟨0, h0.1,
    (adjacent hs0 hs1 ht0 ht1 hsr hrm hpos hneg hob1 hob2 h0 hd (by omega)).resolve_right hl,
    (adjacent hs0 hs1 ht0 ht1 hsr hrm hpos hneg hob1 hob2 he h0 (by omega)).resolve_left hu⟩

private lemma band_bound {s t r x y : ℝ} (ht : |t| < 1) (h : Band s t r x y) :
    |x| ≤ r ∧ |y| ≤ (1 - |t|)⁻¹ := by
  obtain ⟨⟨_, ⟨a, ha, hst, rfl, rfl⟩, h1⟩, _, ⟨b, hb, _, _, rfl⟩, h2⟩ := h
  refine ⟨by simpa [cut_zero] using hst 0, abs_le.mpr ⟨?_, h1.le.trans (abs_le.mp (val_bound ha ht)).2⟩⟩
  linarith [(abs_le.mp (val_bound hb ht)).2]

private lemma band_stream {s t r x y : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (hsr : 1 ≤ s * r) (hrm : (1 - s) * r < 1)
    (hpos : Above s t r s⁻¹ t⁻¹) (hneg : Above s t r (-s⁻¹) (-t⁻¹))
    (hob1 : OuterBridge1 s t r) (hob2 : OuterBridge2 s t r)
    (h : Band s t r x y) :
    ∃ c, Valid c ∧ Stay s r c ∧ val c s = x ∧ val c t = y := by
  have hsa : |s| < 1 := by rwa [abs_of_pos hs0]
  have hta : |t| < 1 := by rwa [abs_of_pos ht0]
  have hr0 : 0 ≤ r := by nlinarith
  obtain ⟨w, c, h0, hb, hr⟩ := iterateChoice
    (ι := ℝ × ℝ) (x := (x, y)) (P := fun _ z => Band s t r z.1 z.2)
    (R := fun _ z (d : ℤ) z' => (-1 ≤ d ∧ d ≤ 1) ∧ z.1 = (d : ℝ) + s * z'.1 ∧
      z.2 = (d : ℝ) + t * z'.2)
    h (fun _ z hz => by
      obtain ⟨d, hd, hg⟩ := band_step hs0 hs1 ht0 ht1 hsr hrm hpos hneg hob1 hob2 hz
      refine ⟨d, (_, _), hg, hd, ?_, ?_⟩
      · dsimp; rw [mul_div_cancel₀ _ hs0.ne']; ring
      · dsimp; rw [mul_div_cancel₀ _ ht0.ne']; ring)
  have hc : Valid c := fun n => (hr n).1
  have hval_s : ∀ n, val (cut c n) s = (w n).1 := by
    intro n
    have hu : Bd (fun i => (w (i + n)).1) :=
      ⟨r, hr0, fun i => (band_bound hta (hb (i + n))).1⟩
    have hq := readStream (cut_ok hc n) hsa hu fun i => by
      simp only [cut, Nat.add_right_comm i 1 n]
      exact (hr (i + n)).2.1
    simpa only [zero_add] using hq
  have hval_t : val c t = y := by
    have hu : Bd (fun i => (w i).2) :=
      ⟨(1 - |t|)⁻¹, inv_nonneg.mpr (sub_nonneg.mpr hta.le), fun i => (band_bound hta (hb i)).2⟩
    rw [readStream hc hta hu (fun i => (hr i).2.2), h0]
  refine ⟨c, hc, fun n => by rw [hval_s n]; exact (band_bound hta (hb n)).1, ?_, hval_t⟩
  simpa [cut_zero, h0] using hval_s 0

private def change (a : Dig) (n : ℕ) (d : ℤ) : Dig :=
  fun i => if i = n then d else a i

private lemma change_valid {a : Dig} (ha : Valid a) (n : ℕ) {d : ℤ}
    (hd : -1 ≤ d ∧ d ≤ 1) : Valid (change a n d) := by
  intro i
  by_cases h : i = n
  · simpa [change, h] using hd
  · simpa [change, h] using ha i

private lemma F_change {a : Dig} (ha : Valid a) {x : ℝ} (hx : |x| < 1) (n : ℕ) {d : ℤ}
    (hd : -1 ≤ d ∧ d ≤ 1) :
    F (change a n d) x = F a x + ((d : ℝ) - (a n : ℝ)) * x ^ (n + 1) := by
  have h := (summable_F (change_valid ha n hd) hx).tsum_sub (summable_F ha hx)
  rw [tsum_eq_single n] at h
  · rw [show change a n d n = d by simp [change]] at h
    unfold F
    linarith
  · intro i hi
    simp [change, hi]

private lemma Cross_push {a b : Dig} {x : ℝ} (hx : Cross a x) (hb : F b x ≠ 0) :
    Pushes a b x := by
  intro η hη
  obtain ⟨l, r, hl, hr, hn, hp⟩ := hx η hη
  rcases lt_or_gt_of_ne hb with h | h
  · exact ⟨r, hr, mul_neg_of_pos_of_neg hp h⟩
  · exact ⟨l, hl, mul_neg_of_neg_of_pos hn h⟩

private lemma forced_sign {x y : ℝ} {a : Dig} (h : Rigid x y) (ha : Valid a)
    (hx : |x| < 1) (hy : |y| < 1) (nx : x ≠ 0) (py : 0 < y)
    (zx : F a x = 0) (zy : F a y = 0) (cx : Cross a x)
    (d : ℤ) (hd : d = 1 ∨ d = -1)
    (sign : ∀ η : ℝ, 0 < η → ∃ w, |w - y| < η ∧ F a w * (d : ℝ) < 0) :
    ∀ᶠ n in atTop, a n = d := by
  have no := (h a ha zx zy).2
  rw [Filter.Frequently, not_not] at no
  filter_upwards [no] with n hn
  by_contra ne
  apply hn
  have dd : -1 ≤ d ∧ d ≤ 1 := by omega
  refine ⟨change a n d, ⟨change_valid ha n dd, fun i hi => by simp [change, hi]⟩,
    Cross_push cx ?_, ?_⟩
  · rw [F_change ha hx n dd, zx, zero_add]
    exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast (Ne.symm ne))) (pow_ne_zero _ nx)
  · intro η hη
    obtain ⟨w, hw, hs⟩ := sign η hη
    refine ⟨w, hw, ?_⟩
    rw [F_change ha hy n dd, zy, zero_add, ← mul_assoc]
    apply mul_neg_of_neg_of_pos _ (pow_pos py _)
    have bounds := ha n
    rcases hd with rfl | rfl
    · simp only [Int.cast_one, mul_one] at hs ⊢
      exact mul_neg_of_neg_of_pos hs (sub_pos.mpr (by exact_mod_cast (show a n < 1 by omega)))
    · simp only [Int.cast_neg, Int.cast_one] at hs ⊢
      exact mul_neg_of_pos_of_neg (by linarith)
        (sub_neg.mpr (by exact_mod_cast (show -1 < a n by omega)))

private lemma forces_const_tail {x y : ℝ} {a : Dig} (h : Rigid x y) (ha : Valid a)
    (hx : |x| < 1) (hy : |y| < 1) (nx : x ≠ 0) (py : 0 < y)
    (zx : F a x = 0) (zy : F a y = 0) (cx : Cross a x) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ ∀ᶠ n in atTop, a n = d := by
  by_cases hn : ∀ η : ℝ, 0 < η → ∃ w, |w - y| < η ∧ F a w < 0
  · exact ⟨1, Or.inl rfl, forced_sign h ha hx hy nx py zx zy cx 1 (Or.inl rfl) (by simpa using hn)⟩
  push Not at hn
  obtain ⟨r, hr, hn⟩ := hn
  obtain ⟨δ, hδ, hi⟩ := (h a ha zx zy).1
  refine ⟨-1, Or.inr rfl, forced_sign h ha hx hy nx py zx zy cx (-1) (Or.inr rfl) ?_⟩
  intro η hη
  obtain ⟨u, hu, hub⟩ := exists_between (lt_min hη (lt_min hr hδ))
  have e : |y + u - y| = u := by rw [add_sub_cancel_left, abs_of_pos hu]
  obtain ⟨h1, h2⟩ := lt_min_iff.mp hub
  obtain ⟨h3, h4⟩ := lt_min_iff.mp h2
  have hpos : 0 < F a (y + u) := lt_of_le_of_ne (hn _ (by rwa [e]))
    ((hi _).2 (by rwa [e]) (by rwa [e])).symm
  exact ⟨y + u, by rwa [e], by simp only [Int.cast_neg, Int.cast_one]; linarith⟩

private lemma fiber_r_contradiction : H2 := by
  intro s t hs0 hst ht1 hp hcross hrig r hr1 hr2 hneg hob1 hob2
  have hs1 : s < 1 := hst.trans ht1
  have ht0 : 0 < t := hs0.trans hst
  have hsa : |s| < 1 := by rwa [abs_of_pos hs0]
  have hta : |t| < 1 := by rwa [abs_of_pos ht0]
  have hs_half : 1 / 2 < s := by
    have hlt : s⁻¹ < (1 - s)⁻¹ := hr1.trans_lt hr2
    have h1 : 1 - s < s := (inv_lt_inv₀ hs0 (sub_pos.mpr hs1)).mp hlt
    linarith
  have hsr : 1 ≤ s * r := by
    have h := mul_le_mul_of_nonneg_left hr1 hs0.le
    rwa [mul_inv_cancel₀ hs0.ne'] at h
  have hrm : (1 - s) * r < 1 := by
    have h := mul_lt_mul_of_pos_left hr2 (sub_pos.mpr hs1)
    rwa [mul_inv_cancel₀ (sub_pos.mpr hs1).ne'] at h
  have hpos : Above s t r s⁻¹ t⁻¹ := above_pos_inv hs_half hst ht1 hr1
  have hband : Band s t r (-s⁻¹) (-t⁻¹) := ⟨hneg, by simpa only [neg_neg] using hpos⟩
  obtain ⟨a, ha, hstay, has, hat⟩ :=
    band_stream hs0 hs1 ht0 ht1 hsr hrm hpos hneg hob1 hob2 hband
  have hFs : F a s = 0 := by rw [F_val ha hsa, has, mul_neg, mul_inv_cancel₀ hs0.ne']; ring
  have hFt : F a t = 0 := by rw [F_val ha hta, hat, mul_neg, mul_inv_cancel₀ ht0.ne']; ring
  obtain ⟨d, hd, hconst⟩ :=
    forces_const_tail hrig ha hsa hta hs0.ne' ht0 hFs hFt (hcross a ha hFs hFt)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hconst
  have hcut : cut a N = fun _ => d := by
    funext i
    exact hN (i + N) (by omega)
  have hvalN : |val (cut a N) s| = (1 - s)⁻¹ := by
    unfold val
    rw [hcut, tsum_mul_left, tsum_geometric_of_lt_one hs0.le hs1, abs_mul,
      abs_of_pos (inv_pos.mpr (sub_pos.mpr hs1))]
    rcases hd with rfl | rfl <;> norm_num
  have hle := hstay N
  rw [hvalN] at hle
  linarith

end OMA.P_arxiv_2411_06953_R2_H1_R1_H2

theorem OMA.solution : OMA.R_arxiv_2411_06953_R2_H1_R1.H2 :=
  OMA.P_arxiv_2411_06953_R2_H1_R1_H2.fiber_r_contradiction
