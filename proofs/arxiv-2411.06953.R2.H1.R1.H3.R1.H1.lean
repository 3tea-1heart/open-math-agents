import OMAReductions.R_arxiv_2411_06953_R2_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open Filter Topology Set
open scoped BigOperators
open OMA.R_arxiv_2411_06953_R2_H1_R1_H3_R1

namespace OMA.P_arxiv_2411_06953_R2_H1_R1_H3_R1_H1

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

private def digits (c : Dig) : Dig
  | 0 => 1
  | n + 1 => c n

private def shift (k : ℕ) (a : Dig) : Dig :=
  fun n => if k ≤ n then a (n - k) else 0

private def productDigits (N : ℕ) (b a : Dig) : Dig :=
  fun n => ∑ k ∈ Finset.range (N + 1), b k * shift k a n

private def NoFiniteMultiple (c : Dig) (s : ℝ) : Prop :=
  ∀ (N : ℕ) (b : Dig), b 0 = 1 →
    (∑ k ∈ Finset.range (N + 1), b k) = 0 →
    (∑ k ∈ Finset.range (N + 1), (b k : ℝ) * s ^ k) ≠ 0 →
    ¬ Valid (productDigits N b (digits c))

private def MultiplierStep : Prop :=
  ∀ s t : ℝ, 0 < s → s < t → t < 1 → Rigid s t →
    ∀ c : Dig, Valid c → F c s = 0 → F c t = 0 → Cross c s →
      (∃ d : ℤ, ∀ᶠ n in atTop, c n = d) → NoFiniteMultiple c s

private def TailSign (c : Dig) (t : ℝ) (d : ℤ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x, 0 < |x - t| → |x - t| < δ → F c x * (d : ℝ) < 0

private def SignStep : Prop :=
  ∀ s t : ℝ, 0 < s → s < t → t < 1 → Rigid s t →
    ∀ c : Dig, Valid c → F c s = 0 → F c t = 0 → Cross c s →
      ∀ d : ℤ, (d = 1 ∨ d = -1) → (∀ᶠ n in atTop, c n = d) → TailSign c t d

private lemma digit_abs {a : Dig} (ha : Valid a) (i : ℕ) : |(a i : ℝ)| ≤ 1 := by
  obtain ⟨h1, h2⟩ := ha i
  exact abs_le.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩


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

private lemma digits_valid {c : Dig} (hc : Valid c) : Valid (digits c) := by
  rintro (_ | n)
  · norm_num [digits]
  · exact hc n

private lemma shift_valid {a : Dig} (ha : Valid a) (k : ℕ) : Valid (shift k a) := by
  intro n
  by_cases h : k ≤ n
  · simpa [shift, h] using ha (n - k)
  · simp [shift, h]

private lemma val_digits {c : Dig} (hc : Valid c) {x : ℝ} (hx : |x| < 1) :
    val (digits c) x = F c x := by
  unfold val F
  rw [(summable_val (digits_valid hc) hx).tsum_eq_zero_add]
  simp only [digits, Int.cast_one, pow_zero, mul_one]

private lemma val_shift {a : Dig} (ha : Valid a) (k : ℕ) {x : ℝ} (hx : |x| < 1) :
    val (shift k a) x = x ^ k * val a x := by
  have h := (summable_val (shift_valid ha k) hx).sum_add_tsum_nat_add k
  have hz : (∑ i ∈ Finset.range k, (shift k a i : ℝ) * x ^ i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [shift, Nat.not_le.mpr (Finset.mem_range.mp hi)]
  rw [hz, zero_add] at h
  unfold val
  rw [← h, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [shift, if_pos (by omega), show n + k - k = n by omega, pow_add]
  ring

private lemma val_productDigits {a : Dig} (ha : Valid a) (N : ℕ) (b : Dig)
    {x : ℝ} (hx : |x| < 1) :
    val (productDigits N b a) x =
      (∑ k ∈ Finset.range (N + 1), (b k : ℝ) * x ^ k) * val a x := by
  unfold val productDigits
  push_cast
  simp only [Finset.sum_mul, mul_assoc]
  rw [Summable.tsum_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [tsum_mul_left]
    exact congrArg ((b k : ℝ) * ·) (val_shift ha k hx)
  · intro k _
    exact (summable_val (shift_valid ha k) hx).mul_left _

theorem noFiniteMultiple : MultiplierStep := by
  intro s t hs hst ht hrig c hc hcs hct hcross htail N b hb0 hb hbs hvalid
  let a := productDigits N b (digits c)
  let g : Dig := fun n => a (n + 1)
  have hga : Valid g := fun n => hvalid (n + 1)
  have ha0 : a 0 = 1 := by
    change (∑ k ∈ Finset.range (N + 1), b k * shift k (digits c) 0) = 1
    rw [Finset.sum_eq_single 0]
    · simp [shift, digits, hb0]
    · intro k _ hk
      have hk' : ¬ k ≤ 0 := by omega
      simp [shift, hk']
    · simp
  have ha : digits g = a := by
    funext n
    cases n with
    | zero => exact ha0.symm
    | succ n => rfl
  let q : ℝ → ℝ := fun x => ∑ k ∈ Finset.range (N + 1), (b k : ℝ) * x ^ k
  have hmul (x : ℝ) (hx : |x| < 1) : F g x = q x * F c x := by
    rw [← val_digits hga hx, ha, val_productDigits (digits_valid hc) N b hx, val_digits hc hx]
  have hs' : |s| < 1 := by simpa [abs_of_pos hs] using hst.trans ht
  have ht' : |t| < 1 := by rwa [abs_of_pos (hs.trans hst)]
  have hgs : F g s = 0 := by rw [hmul s hs', hcs, mul_zero]
  have hgt : F g t = 0 := by rw [hmul t ht', hct, mul_zero]
  have hq : Continuous q := by
    unfold q
    fun_prop
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hq.continuousAt (ε := |q s|) (abs_pos.mpr hbs)
  have hclose (x : ℝ) (hx : |x - s| < min δ (1 - |s|)) :
      |x| < 1 ∧ |q x - q s| < |q s| := by
    constructor
    · have htri : |x| ≤ |x - s| + |s| := by simpa using abs_add_le (x - s) s
      have := (lt_min_iff.mp hx).2
      linarith
    · simpa only [Real.dist_eq] using hnear (show dist x s < δ by
        simpa only [Real.dist_eq] using (lt_min_iff.mp hx).1)
  have hgcross : Cross g s := by
    intro ε hε
    obtain ⟨l, r, hl, hr, hneg, hpos⟩ :=
      hcross (min ε (min δ (1 - |s|))) (lt_min hε (lt_min hδ (sub_pos.mpr hs')))
    obtain ⟨hlε, hl'⟩ := lt_min_iff.mp hl
    obtain ⟨hrε, hr'⟩ := lt_min_iff.mp hr
    obtain ⟨hla, hlq⟩ := hclose l hl'
    obtain ⟨hra, hrq⟩ := hclose r hr'
    have hgl := hmul l hla
    have hgr := hmul r hra
    rcases lt_or_gt_of_ne (show q s ≠ 0 from hbs) with hqs | hqs
    · rw [abs_of_neg hqs, abs_lt] at hlq hrq
      refine ⟨r, l, hrε, hlε, ?_, ?_⟩
      · rw [hgr]; exact mul_neg_of_neg_of_pos (by linarith) hpos
      · rw [hgl]; exact mul_pos_of_neg_of_neg (by linarith) hneg
    · rw [abs_of_pos hqs, abs_lt] at hlq hrq
      refine ⟨l, r, hlε, hrε, ?_, ?_⟩
      · rw [hgl]; exact mul_neg_of_pos_of_neg (by linarith) hneg
      · rw [hgr]; exact mul_pos (by linarith) hpos
  obtain ⟨d, hd, hdg⟩ := forces_const_tail hrig hga hs' ht' hs.ne' (hs.trans hst) hgs hgt hgcross
  obtain ⟨e, he⟩ := htail
  obtain ⟨M, hM⟩ := eventually_atTop.mp he
  have hzero : ∀ᶠ n in atTop, g n = 0 := by
    apply eventually_atTop.mpr
    refine ⟨M + N, fun n hn => ?_⟩
    change (∑ k ∈ Finset.range (N + 1), b k * shift k (digits c) (n + 1)) = 0
    calc
      _ = ∑ k ∈ Finset.range (N + 1), b k * e := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [shift, if_pos (by omega), show n + 1 - k = (n - k) + 1 by omega, digits, hM _ (by omega)]
      _ = 0 := by rw [← Finset.sum_mul, hb, zero_mul]
  obtain ⟨n, hn, hn'⟩ := (hdg.and hzero).exists
  omega

theorem tailSign : SignStep := by
  intro s t hs hst ht hrig c hc hcs hct hcross d hd htail
  have hs' : |s| < 1 := by simpa [abs_of_pos hs] using hst.trans ht
  have ht' : |t| < 1 := by rwa [abs_of_pos (hs.trans hst)]
  have hn : ¬ (∀ ε : ℝ, 0 < ε → ∃ x, |x - t| < ε ∧ 0 < F c x * (d : ℝ)) := by
    intro he
    have hneg : -d = 1 ∨ -d = -1 := by omega
    have hgood (ε : ℝ) (hε : 0 < ε) :
        ∃ x, |x - t| < ε ∧ F c x * ((-d : ℤ) : ℝ) < 0 := by
      obtain ⟨x, hx, hpos⟩ := he ε hε
      exact ⟨x, hx, by rw [Int.cast_neg, mul_neg]; exact neg_neg_of_pos hpos⟩
    have htail' := forced_sign hrig hc hs' ht' hs.ne' (hs.trans hst)
      hcs hct hcross (-d) hneg hgood
    obtain ⟨n, hd1, hd2⟩ := (htail.and htail').exists
    omega
  push Not at hn
  obtain ⟨r, hr, hweak⟩ := hn
  obtain ⟨η, hη, hisol⟩ := (hrig c hc hcs hct).1
  refine ⟨min r η, lt_min hr hη, fun x hx hnear => ?_⟩
  obtain ⟨hxr, hxη⟩ := lt_min_iff.mp hnear
  have hd' : (d : ℝ) ≠ 0 := by rcases hd with rfl | rfl <;> norm_num
  exact lt_of_le_of_ne (hweak x hxr) (mul_ne_zero ((hisol x).2 hx hxη) hd')

end OMA.P_arxiv_2411_06953_R2_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_arxiv_2411_06953_R2_H1_R1_H3_R1.H1 :=
  ⟨OMA.P_arxiv_2411_06953_R2_H1_R1_H3_R1_H1.noFiniteMultiple,
    OMA.P_arxiv_2411_06953_R2_H1_R1_H3_R1_H1.tailSign⟩
