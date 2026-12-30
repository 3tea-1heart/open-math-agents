import OMAReductions.R_arxiv_2411_06953_R2_H1_R1
import Mathlib

-- Step arxiv-2411.06953.R2.H1.R1.H1: area regime and small-root crossing for same-sign roots
-- Credit: @bigdegenenergy
-- Part 1 (area_near) is adapted from @sobrien032 / @longvvy (arxiv-2411.06953.R2.H2.lean).
-- Part 2 (small_cross_same) is proved via a closed-form nonnegative linear dual and Bernstein certificate.

open Filter Topology Set
open OMA.R_arxiv_2411_06953_R2_H1_R1

namespace OMA.P_arxiv_2411_06953_R2_H1_R1_H1

private def Valid (a : ℕ → ℤ) : Prop := ∀ n, -1 ≤ a n ∧ a n ≤ 1

private noncomputable def F (a : ℕ → ℤ) (x : ℝ) : ℝ :=
  1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)

private def Cross (a : ℕ → ℤ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ l r, |l - x| < ε ∧ |r - x| < ε ∧ F a l < 0 ∧ 0 < F a r

section AreaPart

private abbrev Bits := ℕ → Bool

private def Bd (f : ℕ → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ n, |f n| ≤ M

private noncomputable def ev (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' n, f n * x ^ n

private lemma Bd_sum {f : ℕ → ℝ} (hf : Bd f) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n => f n * x ^ n) := by
  obtain ⟨M, _, hb⟩ := hf
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg _) hx).mul_left M) ?_
  intro n
  simp only [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right (hb n) (by positivity)

private lemma ev_rec {f : ℕ → ℝ} (hf : Bd f) {x : ℝ} (hx : |x| < 1) :
    ev f x = f 0 + x * ev (fun n => f (n + 1)) x := by
  unfold ev
  rw [(Bd_sum hf hx).tsum_eq_zero_add]
  simp only [pow_zero, mul_one, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  rw [pow_succ']
  ring

private noncomputable def addr (a : Bits) (x : ℝ) : ℝ :=
  ev (fun k => ((a k).toNat : ℝ)) x

private def diff (a b : Bits) (i : ℕ) : ℤ :=
  ((a i).toNat : ℤ) - ((b i).toNat : ℤ)

private lemma valid_diff (a b : Bits) : Valid (diff a b) := by
  intro i
  unfold diff
  cases a i <;> cases b i <;> decide

private lemma bit_bound (b : Bool) : |(b.toNat : ℝ)| ≤ 1 := by
  cases b <;> norm_num

private lemma addr_bd (a : Bits) : Bd (fun k => ((a k).toNat : ℝ)) :=
  ⟨1, by norm_num, fun k => bit_bound _⟩

private lemma norm_bit (a : Bits) (x : ℝ) (i : ℕ) :
    ‖((a i).toNat : ℝ) * x ^ i‖ ≤ |x| ^ i := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_of_le_one_left (by positivity) (bit_bound _)

private lemma addr_cont {x : ℝ} (hx : |x| < 1) : Continuous fun a : Bits => addr a x := by
  unfold addr ev
  refine continuous_tsum (fun i => ?_) (summable_geometric_of_lt_one (abs_nonneg x) hx)
    (fun n a => norm_bit a x n)
  exact ((continuous_of_discreteTopology (f := fun b : Bool => (b.toNat : ℝ))).comp
    (continuous_apply i)).mul continuous_const

private lemma addr_bound (a : Bits) {x : ℝ} (hx : |x| < 1) :
    |addr a x| ≤ (1 - |x|)⁻¹ := by
  have hs := summable_geometric_of_lt_one (abs_nonneg x) hx
  have h := Summable.of_nonneg_of_le (fun k => norm_nonneg _) (norm_bit a x) hs
  unfold addr ev
  rw [← Real.norm_eq_abs, ← tsum_geometric_of_lt_one (abs_nonneg x) hx]
  exact (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum (norm_bit a x) hs)

private lemma addr_rec (a : Bits) {x : ℝ} (hx : |x| < 1) :
    addr a x = ((a 0).toNat : ℝ) + x * addr (fun k => a (k + 1)) x :=
  ev_rec (addr_bd a) hx

private lemma addr_diff (a b : Bits) {x : ℝ} (hx : |x| < 1) :
    F (diff a b) x = 1 + x * (addr a x - addr b x) := by
  unfold F addr ev
  rw [← (Bd_sum (addr_bd a) hx).tsum_sub (Bd_sum (addr_bd b) hx), ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  unfold diff
  push_cast
  rw [pow_succ]
  ring

private def Joint (x y : ℝ) : Prop :=
  |x| < 1 ∧ |y| < 1 ∧ ∃ a, Valid a ∧ F a x = 0 ∧ F a y = 0

private lemma gap {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) (h : ¬ Joint x y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b : Bits, a 0 ≠ b 0 →
      δ ≤ |addr a x - addr b x| ∨ δ ≤ |addr a y - addr b y| := by
  let cost := fun p : Bits × Bits => max |1 + x * (addr p.1 x - addr p.2 x)|
    |1 + y * (addr p.1 y - addr p.2 y)|
  have hc : Continuous cost := by
    have h1 := addr_cont hx
    have h2 := addr_cont hy
    exact (continuous_const.add (continuous_const.mul
      ((h1.comp continuous_fst).sub (h1.comp continuous_snd)))).abs.max
        (continuous_const.add (continuous_const.mul
          ((h2.comp continuous_fst).sub (h2.comp continuous_snd)))).abs
  obtain ⟨p, _, hm⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  have hδ : 0 < cost p := by
    by_contra! hn
    obtain ⟨h1, h2⟩ := max_le_iff.mp hn
    apply h
    refine ⟨hx, hy, diff p.1 p.2, valid_diff _ _, ?_, ?_⟩
    · rw [addr_diff _ _ hx]
      exact abs_nonpos_iff.mp h1
    · rw [addr_diff _ _ hy]
      exact abs_nonpos_iff.mp h2
  refine ⟨cost p, hδ, ?_⟩
  have hor : ∀ a b : Bits, a 0 = true → b 0 = false →
      cost p ≤ |addr a x - addr b x| ∨ cost p ≤ |addr a y - addr b y| := by
    intro a b ha hb
    have hl : cost p ≤ cost (fun k => a (k + 1), fun k => b (k + 1)) := hm (mem_univ _)
    rw [addr_rec a hx, addr_rec b hx, addr_rec a hy, addr_rec b hy, ha, hb]
    simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, zero_add]
    rw [← le_max_iff]
    simp only [cost, mul_sub, add_sub_assoc] at hl ⊢
    exact hl
  intro a b hn
  cases ha : a 0 <;> cases hb : b 0
  · exact False.elim (hn (ha.trans hb.symm))
  · rw [abs_sub_comm (addr a x), abs_sub_comm (addr a y)]
    exact hor b a hb ha
  · exact hor a b ha hb
  · exact False.elim (hn (ha.trans hb.symm))

private lemma prefix_gap {x y δ : ℝ} (hx : |x| < 1) (hy : |y| < 1) (hδ : 0 < δ)
    (hg : ∀ a b : Bits, a 0 ≠ b 0 →
      δ ≤ |addr a x - addr b x| ∨ δ ≤ |addr a y - addr b y|)
    (n : ℕ) (a b : Bits) (hne : ∃ i < n, a i ≠ b i) :
    δ * |x| ^ n ≤ |addr a x - addr b x| ∨ δ * |y| ^ n ≤ |addr a y - addr b y| := by
  induction n generalizing a b with
  | zero =>
    obtain ⟨i, hi, _⟩ := hne
    omega
  | succ n ih =>
    by_cases h : a 0 = b 0
    · have hn : ∃ i < n, a (i + 1) ≠ b (i + 1) := by
        obtain ⟨_ | i, hi, hne⟩ := hne
        · contradiction
        exact ⟨i, by omega, hne⟩
      have he : ∀ t : ℝ, |t| < 1 →
          |addr a t - addr b t| =
          |addr (fun k => a (k + 1)) t - addr (fun k => b (k + 1)) t| * |t| := by
        intro t ht
        rw [addr_rec a ht, addr_rec b ht, h, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, mul_comm]
      rw [he x hx, he y hy, pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
      exact (ih (fun k => a (k + 1)) (fun k => b (k + 1)) hn).imp
        (fun hl => mul_le_mul_of_nonneg_right hl (abs_nonneg x))
        (fun hr => mul_le_mul_of_nonneg_right hr (abs_nonneg y))
    · exact (hg a b h).imp
        (fun hl => (mul_le_of_le_one_right hδ.le (pow_le_one₀ (abs_nonneg _) hx.le)).trans hl)
        (fun hr => (mul_le_of_le_one_right hδ.le (pow_le_one₀ (abs_nonneg _) hy.le)).trans hr)

private noncomputable def width (x δ : ℝ) (n : ℕ) : ℕ :=
  ⌊(2 * (1 - |x|)⁻¹) / (δ * |x| ^ n)⌋₊ + 1

private noncomputable def bin {x δ : ℝ} (hx : |x| < 1) (hδ : 0 < δ)
    (n : ℕ) (a : Bits) : Fin (width x δ n) :=
  ⟨⌊(addr a x + (1 - |x|)⁻¹) / (δ * |x| ^ n)⌋₊, by
    unfold width
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [(abs_le.mp (addr_bound a hx)).2]⟩

private lemma bin_dist {x δ : ℝ} {n : ℕ} {a b : Bits}
    (hx : |x| < 1) (hx' : x ≠ 0) (hδ : 0 < δ)
    (he : bin hx hδ n a = bin hx hδ n b) :
    |addr a x - addr b x| < δ * |x| ^ n := by
  have h : ∀ u v : Bits, bin hx hδ n u = bin hx hδ n v →
      addr u x - addr v x < δ * |x| ^ n := by
    intro u v huv
    let M := (1 - |x|)⁻¹
    let S := δ * |x| ^ n
    have hS : 0 < S := by unfold S; positivity
    have ht : ⌊(addr u x + M) / S⌋₊ = ⌊(addr v x + M) / S⌋₊ := congrArg Fin.val huv
    have hm : 0 ≤ (addr v x + M) / S :=
      div_nonneg (by unfold M; linarith [(abs_le.mp (addr_bound v hx)).1]) hS.le
    have hi := Nat.lt_floor_add_one ((addr u x + M) / S)
    rw [ht] at hi
    have hh : (addr u x + M) / S - (addr v x + M) / S < 1 := by
      linarith [Nat.floor_le hm]
    rw [← sub_div, div_lt_iff₀ hS] at hh
    change addr u x - addr v x < S
    linarith
  exact abs_sub_lt_iff.mpr ⟨h a b he, h b a he.symm⟩

private lemma width_bound {x δ : ℝ} (hx : |x| < 1) (hx' : x ≠ 0) (hδ : 0 < δ) (n : ℕ) :
    (width x δ n : ℝ) * |x| ^ n ≤ 2 * (1 - |x|)⁻¹ / δ + 1 := by
  have hp : 0 < 1 - |x| := sub_pos.mpr hx
  have hpow : 0 < |x| ^ n := by positivity
  have h0 : 0 ≤ 2 * (1 - |x|)⁻¹ / (δ * |x| ^ n) := by positivity
  have h := Nat.floor_le h0
  rw [div_mul_eq_div_div] at h
  have ht := (le_div_iff₀ hpow).mp h
  unfold width
  push_cast
  rw [add_mul, one_mul, div_mul_eq_div_div]
  exact add_le_add ht (pow_le_one₀ (abs_nonneg x) hx.le)

private def pad {n : ℕ} (v : Fin n → Bool) : Bits :=
  fun i => if h : i < n then v ⟨i, h⟩ else false

private lemma too_many {x y δ : ℝ} (hx : |x| < 1) (hy : |y| < 1) (hx' : x ≠ 0) (hy' : y ≠ 0)
    (hδ : 0 < δ) (hg : ∀ a b : Bits, a 0 ≠ b 0 →
      δ ≤ |addr a x - addr b x| ∨ δ ≤ |addr a y - addr b y|) (n : ℕ) :
    (2 : ℝ) ^ n ≤ (width x δ n : ℝ) * (width y δ n : ℝ) := by
  let m : (Fin n → Bool) → Fin (width x δ n) × Fin (width y δ n) :=
    fun v => (bin hx hδ n (pad v), bin hy hδ n (pad v))
  have hi : Function.Injective m := by
    intro v w he
    funext i
    by_contra hne
    have hn : ∃ j < n, pad v j ≠ pad w j :=
      ⟨i.val, i.isLt, by simpa [pad, i.isLt] using hne⟩
    rcases prefix_gap hx hy hδ hg n _ _ hn with h | h
    · exact (not_lt.mpr h) (bin_dist hx hx' hδ (congrArg Prod.fst he))
    · exact (not_lt.mpr h) (bin_dist hy hy' hδ (congrArg Prod.snd he))
  have h := Fintype.card_le_of_injective m hi
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  exact_mod_cast h

private lemma area_joint {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) (hp : 1 / 2 < |x * y|) :
    Joint x y := by
  by_contra hn
  obtain ⟨δ, hδ, hg⟩ := gap hx hy hn
  have hx' : x ≠ 0 := by rintro rfl; norm_num at hp
  have hy' : y ≠ 0 := by rintro rfl; norm_num at hp
  have h1 : 1 < 2 * |x * y| := by linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    ((2 * (1 - |x|)⁻¹ / δ + 1) * (2 * (1 - |y|)⁻¹ / δ + 1)) h1
  have hb := width_bound hx hx' hδ n
  have hd := width_bound hy hy' hδ n
  apply (not_le.mpr hn)
  calc
    _ = (2 : ℝ) ^ n * (|x| ^ n * |y| ^ n) := by rw [mul_pow, abs_mul, mul_pow]
    _ ≤ (width x δ n : ℝ) * (width y δ n : ℝ) * (|x| ^ n * |y| ^ n) :=
      mul_le_mul_of_nonneg_right (too_many hx hy hx' hy' hδ hg n) (by positivity)
    _ = ((width x δ n : ℝ) * |x| ^ n) * ((width y δ n : ℝ) * |y| ^ n) := by ring
    _ ≤ _ := mul_le_mul hb hd (by positivity) (le_trans (by positivity) hb)

private lemma inside {u x ε : ℝ} (hu : |u - x| < min ε (1 - |x|)) :
    |u| < 1 ∧ |u - x| < ε := by
  obtain ⟨h, g⟩ := lt_min_iff.mp hu
  have hb := abs_add_le (u - x) x
  rw [sub_add_cancel] at hb
  exact ⟨by linarith, h⟩

private lemma increase_abs {x ε : ℝ} (hx : |x| < 1) (he : 0 < ε) :
    ∃ z : ℝ, |x| < |z| ∧ |z| < 1 ∧ |z - x| < ε := by
  obtain ⟨t, ht, hb⟩ := exists_between (lt_min he (sub_pos.mpr hx))
  rcases le_total 0 x with h | h
  · have hi : |x + t - x| < min ε (1 - |x|) := by
      simpa only [add_sub_cancel_left, abs_of_pos ht] using hb
    exact ⟨x + t, by rw [abs_of_nonneg h, abs_of_pos (by linarith : 0 < x + t)]; linarith,
      inside hi⟩
  · have hi : |x - t - x| < min ε (1 - |x|) := by
      rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos ht]
      exact hb
    exact ⟨x - t, by rw [abs_of_nonpos h, abs_of_neg (by linarith : x - t < 0)]; linarith,
      inside hi⟩

private lemma area_near (p : ℝ × ℝ) (hp1 : |p.1| < 1) (hp2 : |p.2| < 1)
    (hp : 1 / 2 ≤ |p.1 * p.2|) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℝ × ℝ, q ≠ p ∧ dist q p < ε ∧ |q.1| < 1 ∧ |q.2| < 1 ∧
      ∃ b : ℕ → ℤ, Valid b ∧ F b q.1 = 0 ∧ F b q.2 = 0 := by
  have hy' : p.2 ≠ 0 := by rintro h; rw [h, mul_zero, abs_zero] at hp; norm_num at hp
  obtain ⟨z, hz, hz1, hz2⟩ := increase_abs hp1 hε
  have hp' : 1 / 2 < |z * p.2| := by
    rw [abs_mul] at hp ⊢
    exact hp.trans_lt (mul_lt_mul_of_pos_right hz (abs_pos.mpr hy'))
  obtain ⟨h1, h2, b, hb, hbz1, hbz2⟩ := area_joint hz1 hp2 hp'
  refine ⟨(z, p.2), fun h => hz.ne (congrArg abs (congrArg Prod.fst h)).symm, ?_, h1, h2, b, hb, hbz1, hbz2⟩
  simpa only [Prod.dist_eq, Real.dist_eq, max_lt_iff, sub_self, abs_zero] using And.intro hz2 hε

end AreaPart

section SmallCrossPart

private lemma digit_abs {a : ℕ → ℤ} (ha : Valid a) (i : ℕ) : |(a i : ℝ)| ≤ 1 := by
  obtain ⟨h1, h2⟩ := ha i
  exact abs_le.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private lemma summable_F {a : ℕ → ℤ} (ha : Valid a) {x : ℝ} (hx : |x| < 1) :
    Summable fun n : ℕ => (a n : ℝ) * x ^ (n + 1) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg x) hx).mul_right |x|) ?_
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_pow, ← pow_succ]
  calc |(a n : ℝ)| * |x| ^ (n + 1) ≤ 1 * |x| ^ (n + 1) :=
        mul_le_mul_of_nonneg_right (digit_abs ha n) (by positivity)
    _ = |x| ^ (n + 1) := one_mul _

private lemma root_half {a : ℕ → ℤ} (ha : Valid a) {x : ℝ} (hx : |x| < 1)
    (hax : F a x = 0) : 1 / 2 ≤ |x| := by
  have hsum := summable_F ha hx
  have hnorm : ‖∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)‖ = 1 := by
    unfold F at hax
    rw [Real.norm_eq_abs, show (∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) = -1 by linarith,
      abs_neg, abs_one]
  have hbound : ∀ n : ℕ, ‖(a n : ℝ) * x ^ (n + 1)‖ ≤ |x| ^ n * |x| := by
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_pow, ← pow_succ]
    calc |(a n : ℝ)| * |x| ^ (n + 1) ≤ 1 * |x| ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (digit_abs ha n) (by positivity)
      _ = |x| ^ (n + 1) := one_mul _
  have h := (norm_tsum_le_tsum_norm hsum.norm).trans
    (hsum.norm.tsum_le_tsum hbound ((summable_geometric_of_lt_one (abs_nonneg x) hx).mul_right |x|))
  rw [hnorm, tsum_mul_right, tsum_geometric_of_lt_one (abs_nonneg x) hx,
    inv_mul_eq_div, le_div_iff₀ (sub_pos.mpr hx)] at h
  linarith

private lemma summable_deriv_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ => ((n + 1 : ℝ) * r ^ n) := by
  have h1 : Summable fun n : ℕ => (n : ℝ) * r ^ n :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (r := r) (by rwa [Real.norm_eq_abs, abs_of_nonneg hr0])).summable
  have h2 : Summable fun n : ℕ => r ^ n := summable_geometric_of_lt_one hr0 hr1
  simpa [add_mul, one_mul] using h1.add h2

private lemma tsum_deriv_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, ((n + 1 : ℝ) * r ^ n)) = 1 / (1 - r) ^ 2 := by
  have hhs := hasSum_coe_mul_geometric_of_norm_lt_one (r := r) (by rwa [Real.norm_eq_abs, abs_of_nonneg hr0])
  have h1 : (∑' n : ℕ, (n : ℝ) * r ^ n) = r / (1 - r) ^ 2 := hhs.tsum_eq
  have h2 : (∑' n : ℕ, r ^ n) = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0 hr1
  have hs1 : Summable fun n : ℕ => (n : ℝ) * r ^ n := hhs.summable
  have hs2 : Summable fun n : ℕ => r ^ n := summable_geometric_of_lt_one hr0 hr1
  have hadd : (∑' n : ℕ, ((n + 1 : ℝ) * r ^ n)) =
      (∑' n : ℕ, (n : ℝ) * r ^ n) + (∑' n : ℕ, r ^ n) := by
    rw [← hs1.tsum_add hs2]
    apply tsum_congr
    intro n
    ring
  rw [hadd, h1, h2]
  have hne : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
  field_simp
  ring

private lemma touch_deriv_zero {a : ℕ → ℤ} (ha : Valid a) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hz : F a s = 0) (hnc : ¬ Cross a s) :
    (∑' n : ℕ, (a n : ℝ) * ((n + 1 : ℝ) * s ^ n)) = 0 := by
  set R := (s + 1) / 2
  have hR0 : 0 ≤ R := by dsimp [R]; linarith
  have hsR : s < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  let term (n : ℕ) (y : ℝ) : ℝ := (a n : ℝ) * ∑ k ∈ Finset.range (n + 1), y ^ k * s ^ (n - k)
  let u (y : ℝ) : ℝ := ∑' n : ℕ, term n y
  have hbound : ∀ n : ℕ, ∀ y ∈ Icc (-R) R, ‖term n y‖ ≤ (n + 1 : ℝ) * R ^ n := by
    intro n y hy
    have hyR : |y| ≤ R := abs_le.mpr ⟨hy.1, hy.2⟩
    have hsum_b : ‖∑ k ∈ Finset.range (n + 1), y ^ k * s ^ (n - k)‖ ≤ (n + 1 : ℝ) * R ^ n := by
      calc ‖∑ k ∈ Finset.range (n + 1), y ^ k * s ^ (n - k)‖
          ≤ ∑ k ∈ Finset.range (n + 1), ‖y ^ k * s ^ (n - k)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (n + 1), R ^ n := by
            apply Finset.sum_le_sum
            intro k hk
            have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_of_pos hs0]
            calc |y| ^ k * s ^ (n - k) ≤ R ^ k * R ^ (n - k) :=
                  mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hyR k)
                    (pow_le_pow_left₀ hs0.le hsR.le (n - k)) (by positivity) (by positivity)
              _ = R ^ (k + (n - k)) := (pow_add R k (n - k)).symm
              _ = R ^ n := by rw [Nat.add_sub_cancel' hk']
        _ = (n + 1 : ℝ) * R ^ n := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [Real.norm_eq_abs, show term n y = (a n : ℝ) * ∑ k ∈ Finset.range (n + 1), y ^ k * s ^ (n - k) from rfl,
      abs_mul]
    calc |(a n : ℝ)| * |∑ k ∈ Finset.range (n + 1), y ^ k * s ^ (n - k)|
        ≤ 1 * ((n + 1 : ℝ) * R ^ n) :=
          mul_le_mul (digit_abs ha n) (by simpa [Real.norm_eq_abs] using hsum_b) (abs_nonneg _) zero_le_one
      _ = (n + 1 : ℝ) * R ^ n := one_mul _
  have hcont : ContinuousOn u (Icc (-R) R) := by
    refine continuousOn_tsum (fun n => ?_) (summable_deriv_geom hR0 hR1) hbound
    exact (continuous_const.mul (continuous_finsetSum _ fun k _ =>
      (continuous_id.pow k).mul continuous_const)).continuousOn
  have hcontAt : ContinuousAt u s :=
    hcont.continuousAt (Icc_mem_nhds (by linarith) hsR)
  have hfac : ∀ y ∈ Icc (-R) R, F a y = (y - s) * u y := by
    intro y hy
    have hy1 : |y| < 1 := (abs_le.mpr ⟨hy.1, hy.2⟩).trans_lt hR1
    have hs1' : |s| < 1 := by rwa [abs_of_pos hs0]
    have hsu : Summable fun n : ℕ => term n y :=
      (summable_deriv_geom hR0 hR1).of_norm_bounded (fun n => hbound n y hy)
    have hsub : F a y = F a y - F a s := by rw [hz, sub_zero]
    rw [hsub]
    unfold F u
    rw [show (1 + ∑' n, (a n : ℝ) * y ^ (n + 1)) - (1 + ∑' n, (a n : ℝ) * s ^ (n + 1)) =
        (∑' n, (a n : ℝ) * y ^ (n + 1)) - (∑' n, (a n : ℝ) * s ^ (n + 1)) by ring]
    rw [← (summable_F ha hy1).tsum_sub (summable_F ha hs1'), ← tsum_mul_left]
    apply tsum_congr
    intro n
    have hgeom : (y - s) * ∑ k ∈ Finset.range (n + 1), y ^ k * s ^ (n - k) =
        y ^ (n + 1) - s ^ (n + 1) := by
      have h := geom_sum₂_mul y s (n + 1)
      have hcomm : ∑ k ∈ Finset.range (n + 1), y ^ k * s ^ (n + 1 - 1 - k) =
          ∑ k ∈ Finset.range (n + 1), y ^ k * s ^ (n - k) := rfl
      rw [hcomm] at h
      linarith
    dsimp only [term]
    linear_combination (a n : ℝ) * hgeom.symm
  have hus : u s = ∑' n : ℕ, (a n : ℝ) * ((n + 1 : ℝ) * s ^ n) := by
    unfold u
    apply tsum_congr
    intro n
    dsimp only [term]
    congr 1
    have hsum_s : ∑ k ∈ Finset.range (n + 1), s ^ k * s ^ (n - k) = (n + 1 : ℝ) * s ^ n := by
      calc ∑ k ∈ Finset.range (n + 1), s ^ k * s ^ (n - k)
          = ∑ k ∈ Finset.range (n + 1), s ^ n := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
        _ = (n + 1 : ℝ) * s ^ n := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact hsum_s
  rw [← hus]
  by_contra hne
  apply hnc
  intro ε hε
  have hpos : ∀ᶠ y in 𝓝 s, 0 < u y * u s :=
    (hcontAt.mul continuousAt_const).eventually (lt_mem_nhds (mul_self_pos.mpr hne))
  obtain ⟨δ, hδ, hq⟩ := Metric.eventually_nhds_iff.mp hpos
  obtain ⟨b, hb0, hblt⟩ := exists_between (lt_min hδ (lt_min hε (sub_pos.mpr hsR)))
  have hbd : b < δ := hblt.trans_le (min_le_left _ _)
  have hbε : b < ε := (hblt.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hbR : b < R - s := (hblt.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hl_mem : s - b ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
  have hr_mem : s + b ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
  have hl_dist : |s - b - s| < ε := by rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos hb0]; exact hbε
  have hr_dist : |s + b - s| < ε := by rw [add_sub_cancel_left, abs_of_pos hb0]; exact hbε
  have hql : 0 < u (s - b) * u s := hq (by rw [Real.dist_eq, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos hb0]; exact hbd)
  have hqr : 0 < u (s + b) * u s := hq (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hb0]; exact hbd)
  have hfl : F a (s - b) = -b * u (s - b) := by rw [hfac _ hl_mem]; ring
  have hfr : F a (s + b) = b * u (s + b) := by rw [hfac _ hr_mem]; ring
  rcases lt_or_gt_of_ne hne with hneg | hpos'
  · have hul : u (s - b) < 0 := neg_of_mul_pos_left hql hneg.le
    have hur : u (s + b) < 0 := neg_of_mul_pos_left hqr hneg.le
    exact ⟨s + b, s - b, hr_dist, hl_dist, by rw [hfr]; nlinarith, by rw [hfl]; nlinarith⟩
  · have hul : 0 < u (s - b) := pos_of_mul_pos_left hql hpos'.le
    have hur : 0 < u (s + b) := pos_of_mul_pos_left hqr hpos'.le
    exact ⟨s - b, s + b, hl_dist, hr_dist, by rw [hfl]; nlinarith, by rw [hfr]; nlinarith⟩

private lemma log_div_ge {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    2 * (t - s) / (t + s) ≤ Real.log (t / s) := by
  set y := (t - s) / (t + s)
  have hy0 : 0 ≤ y := div_nonneg (by linarith) (by linarith)
  have hy1 : y < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hts : t / s = (1 + y) / (1 - y) := by
    rw [div_eq_div_iff hs.ne' (by linarith : 1 - y ≠ 0)]
    dsimp [y]
    have h1 : t + s ≠ 0 := by linarith
    field_simp
    ring
  rw [hts, show 2 * (t - s) / (t + s) = 2 * y by dsimp [y]; ring]
  rw [Real.log_div (by linarith) (by linarith)]
  let g (z : ℝ) : ℝ := Real.log (1 + z) - Real.log (1 - z) - 2 * z
  have hg_deriv : ∀ z ∈ Icc 0 y, HasDerivAt g (1 / (1 + z) - (-1) / (1 - z) - 2) z := by
    intro z hz
    have h1 : HasDerivAt (fun w : ℝ => Real.log (1 + w)) (1 / (1 + z)) z :=
      ((hasDerivAt_id' z).const_add 1).log (by linarith [hz.1])
    have h2 : HasDerivAt (fun w : ℝ => Real.log (1 - w)) ((-1) / (1 - z)) z :=
      ((hasDerivAt_id' z).const_sub 1).log (by linarith [hz.2, hy1])
    have h3 : HasDerivAt (fun w : ℝ => 2 * w) 2 z := by
      simpa using (hasDerivAt_id' z).const_mul 2
    exact (h1.sub h2).sub h3
  have hg_mono : MonotoneOn g (Icc 0 y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
    · intro z hz
      exact (hg_deriv z hz).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      exact (hg_deriv z ⟨hz.1.le, hz.2.le⟩).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      rw [(hg_deriv z ⟨hz.1.le, hz.2.le⟩).deriv]
      have hp1 : 0 < 1 + z := by linarith [hz.1]
      have hp2 : 0 < 1 - z := by linarith [hz.2, hy1]
      have heq : 1 / (1 + z) - -1 / (1 - z) - 2 = 2 * z ^ 2 / ((1 + z) * (1 - z)) := by
        field_simp
        ring
      rw [heq]
      positivity
  have h0y := hg_mono ⟨le_rfl, hy0⟩ ⟨hy0, le_rfl⟩ hy0
  dsimp [g] at h0y
  simp only [add_zero, sub_zero, Real.log_one, mul_zero] at h0y
  linarith

private lemma exp_ge_cubic {u : ℝ} (hu : 0 ≤ u) :
    1 + u + u ^ 2 / 2 + u ^ 3 / 6 ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at h
  norm_num [Nat.factorial] at h
  linarith

private def Q0 (s : ℝ) : ℝ :=
  96*s^10 - 240*s^9 + 408*s^8 - 532*s^7 + 532*s^6 - 444*s^5 + 302*s^4 - 161*s^3 + 69*s^2 - 21*s + 3
private def Q1 (s : ℝ) : ℝ :=
  -288*s^11 + 1440*s^10 - 3048*s^9 + 4352*s^8 - 4688*s^7 + 3944*s^6 - 2690*s^5 + 1448*s^4 - 564*s^3 + 144*s^2 - 18*s
private def Q2 (s : ℝ) : ℝ :=
  -96*s^12 - 1776*s^11 + 6960*s^10 - 13008*s^9 + 16376*s^8 - 14700*s^7 + 9988*s^6 - 5568*s^5 + 2328*s^4 - 564*s^3 + 60*s^2
private def Q3 (s : ℝ) : ℝ :=
  1184*s^13 - 2240*s^12 - 2496*s^11 + 14144*s^10 - 26264*s^9 + 29712*s^8 - 22088*s^7 + 11744*s^6 - 5064*s^5 + 1552*s^4 - 184*s^3
private def Q4 (s : ℝ) : ℝ :=
  -1408*s^14 + 6400*s^13 - 9856*s^12 + 1216*s^11 + 17120*s^10 - 29952*s^9 + 28576*s^8 - 17344*s^7 + 6688*s^6 - 1792*s^5 + 352*s^4
private def Q5 (s : ℝ) : ℝ :=
  -2560*s^14 + 11136*s^13 - 15872*s^12 + 2688*s^11 + 16128*s^10 - 20352*s^9 + 13312*s^8 - 5760*s^7 + 1280*s^6
private def Q6 (s : ℝ) : ℝ :=
  -1536*s^14 + 6144*s^13 - 7680*s^12 + 7680*s^10 - 6144*s^9 + 1536*s^8

private lemma Q0_nonneg {s : ℝ} (h1 : 1 / 2 ≤ s) (h2 : s < 3 / 4) : 0 ≤ Q0 s := by
  set A := 3 - 4 * s
  set B := 4 * s - 2
  have hA : 0 < A := by dsimp [A]; linarith
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hid : 32768 * Q0 s =
      6144 * A^8 * B^2 + 43136 * A^7 * B^3 + 131776 * A^6 * B^4 + 231456 * A^5 * B^5 +
      262448 * A^4 * B^6 + 205816 * A^3 * B^7 + 114708 * A^2 * B^8 + 42366 * A * B^9 +
      7701 * B^10 := by
    dsimp [Q0, A, B]; ring
  nlinarith [show 0 ≤ 32768 * Q0 s by rw [hid]; positivity]

private lemma Q1_pos {s : ℝ} (h1 : 1 / 2 ≤ s) (h2 : s < 3 / 4) : 0 < Q1 s := by
  set A := 3 - 4 * s
  set B := 4 * s - 2
  have hA : 0 < A := by dsimp [A]; linarith
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hid : 131072 * Q1 s =
      32768 * A^11 + 458752 * A^10 * B + 2764288 * A^9 * B^2 + 9624832 * A^8 * B^3 +
      21733376 * A^7 * B^4 + 33671680 * A^6 * B^5 + 36809792 * A^5 * B^6 +
      28687072 * A^4 * B^7 + 15851520 * A^3 * B^8 + 6033312 * A^2 * B^9 +
      1454958 * A * B^10 + 171045 * B^11 := by
    dsimp [Q1, A, B]; ring
  nlinarith [show 0 < 131072 * Q1 s by rw [hid]; positivity]

private lemma Q2_nonneg {s : ℝ} (h1 : 1 / 2 ≤ s) (h2 : s < 3 / 4) : 0 ≤ Q2 s := by
  set A := 3 - 4 * s
  set B := 4 * s - 2
  have hA : 0 < A := by dsimp [A]; linarith
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hid : 524288 * Q2 s =
      884736 * A^12 + 11720704 * A^11 * B + 70382592 * A^10 * B^2 + 253090304 * A^9 * B^3 +
      606669568 * A^8 * B^4 + 1021310208 * A^7 * B^5 + 1239250304 * A^6 * B^6 +
      1094235840 * A^5 * B^7 + 700306464 * A^4 * B^8 + 318552792 * A^3 * B^9 +
      98468148 * A^2 * B^10 + 18713466 * A * B^11 + 1661499 * B^12 := by
    dsimp [Q2, A, B]; ring
  nlinarith [show 0 ≤ 524288 * Q2 s by rw [hid]; positivity]

private lemma Q3_nonneg {s : ℝ} (h1 : 1 / 2 ≤ s) (h2 : s < 3 / 4) : 0 ≤ Q3 s := by
  set A := 3 - 4 * s
  set B := 4 * s - 2
  have hA : 0 < A := by dsimp [A]; linarith
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hid : 2097152 * Q3 s =
      7643136 * A^13 + 107409408 * A^12 * B + 688533504 * A^11 * B^2 +
      2665752576 * A^10 * B^3 + 6954800640 * A^9 * B^4 + 12913105152 * A^8 * B^5 +
      17558790656 * A^7 * B^6 + 17711273728 * A^6 * B^7 + 13260671328 * A^5 * B^8 +
      7284655888 * A^4 * B^9 + 2856772016 * A^3 * B^10 + 758094696 * A^2 * B^11 +
      122093514 * A * B^12 + 9013383 * B^13 := by
    dsimp [Q3, A, B]; ring
  nlinarith [show 0 ≤ 2097152 * Q3 s by rw [hid]; positivity]

private lemma Q4_nonneg {s : ℝ} (h1 : 1 / 2 ≤ s) (h2 : s < 3 / 4) : 0 ≤ Q4 s := by
  set A := 3 - 4 * s
  set B := 4 * s - 2
  have hA : 0 < A := by dsimp [A]; linarith
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hid : 2097152 * Q4 s =
      7815168 * A^14 + 116539392 * A^13 * B + 800059392 * A^12 * B^2 +
      3349987328 * A^11 * B^3 + 9552974848 * A^10 * B^4 + 19615163392 * A^9 * B^5 +
      29888751360 * A^8 * B^6 + 34312286208 * A^7 * B^7 + 29801819072 * A^6 * B^8 +
      19474710208 * A^5 * B^9 + 9418661456 * A^4 * B^10 + 3266854464 * A^3 * B^11 +
      767672316 * A^2 * B^12 + 109328076 * A * B^13 + 7115445 * B^14 := by
    dsimp [Q4, A, B]; ring
  nlinarith [show 0 ≤ 2097152 * Q4 s by rw [hid]; positivity]

private lemma Q5_nonneg {s : ℝ} (h1 : 1 / 2 ≤ s) (h2 : s < 3 / 4) : 0 ≤ Q5 s := by
  set A := 3 - 4 * s
  set B := 4 * s - 2
  have hA : 0 < A := by dsimp [A]; linarith
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hid : 524288 * Q5 s =
      860160 * A^14 + 13135872 * A^13 * B + 92098560 * A^12 * B^2 +
      392632320 * A^11 * B^3 + 1136111104 * A^10 * B^4 + 2358262016 * A^9 * B^5 +
      3617865216 * A^8 * B^6 + 4163089664 * A^7 * B^7 + 3607199968 * A^6 * B^8 +
      2339850384 * A^5 * B^9 + 1117517904 * A^4 * B^10 + 380794392 * A^3 * B^11 +
      87465906 * A^2 * B^12 + 12118167 * A * B^13 + 763992 * B^14 := by
    dsimp [Q5, A, B]; ring
  nlinarith [show 0 ≤ 524288 * Q5 s by rw [hid]; positivity]

private lemma Q6_nonneg {s : ℝ} (h1 : 1 / 2 ≤ s) (h2 : s < 3 / 4) : 0 ≤ Q6 s := by
  set A := 3 - 4 * s
  set B := 4 * s - 2
  have hA : 0 < A := by dsimp [A]; linarith
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hid : 524288 * Q6 s =
      147456 * A^14 + 2310144 * A^13 * B + 16576512 * A^12 * B^2 +
      72130560 * A^11 * B^3 + 212395008 * A^10 * B^4 + 447163392 * A^9 * B^5 +
      693274368 * A^8 * B^6 + 803073024 * A^7 * B^7 + 697602240 * A^6 * B^8 +
      451728576 * A^5 * B^9 + 214458192 * A^4 * B^10 + 72340128 * A^3 * B^11 +
      16385004 * A^2 * B^12 + 2230740 * A * B^13 + 137781 * B^14 := by
    dsimp [Q6, A, B]; ring
  nlinarith [show 0 ≤ 524288 * Q6 s by rw [hid]; positivity]

private lemma cubic_dual_pos {s t : ℝ} (hs : 1 / 2 ≤ s) (hst : s < t) (ht1 : t < 1)
    (hp : s * t < 1 / 2) :
    let lq := 2 * (t - s) / (t + s)
    let u := (1 / (1 - s) + t / (1 - t)) * lq
    (1 - s) * (2 * t - 1) < (1 + u + u ^ 2 / 2 + u ^ 3 / 6) *
      ((1 - 2 * s * t) * lq + (2 * s - 1) * (1 - t)) := by
  intro lq u
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hs1 : s < 1 := by linarith
  have hs2 : 2 * s ^ 2 < 1 := by nlinarith
  have hs34 : s < 3 / 4 := by nlinarith
  set z := 1 - 2 * s * t
  set v := 2 * s * (t - s)
  have hz : 0 < z := by dsimp [z]; linarith
  have hv : 0 < v := by dsimp [v]; nlinarith
  have h12s : 0 < 1 - 2 * s ^ 2 := by linarith
  have hden : 0 < 3 * (1 - s) ^ 3 * (s + t) ^ 4 * (1 - t) ^ 3 := by
    have : 0 < 1 - s := by linarith
    have : 0 < 1 - t := by linarith
    have : 0 < s + t := by linarith
    positivity
  have hmul : 0 < (2 * s) ^ 6 * (1 - 2 * s ^ 2) ^ 5 := by positivity
  have hsum_pos : 0 < Q0 s * v^6 + Q1 s * z * v^5 + Q2 s * z^2 * v^4 +
      Q3 s * z^3 * v^3 + Q4 s * z^4 * v^2 + Q5 s * z^5 * v + Q6 s * z^6 := by
    have h0 := mul_nonneg (Q0_nonneg hs hs34) (pow_nonneg hv.le 6)
    have h1 := mul_pos (mul_pos (Q1_pos hs hs34) hz) (pow_pos hv 5)
    have h2 := mul_nonneg (mul_nonneg (Q2_nonneg hs hs34) (pow_nonneg hz.le 2)) (pow_nonneg hv.le 4)
    have h3 := mul_nonneg (mul_nonneg (Q3_nonneg hs hs34) (pow_nonneg hz.le 3)) (pow_nonneg hv.le 3)
    have h4 := mul_nonneg (mul_nonneg (Q4_nonneg hs hs34) (pow_nonneg hz.le 4)) (pow_nonneg hv.le 2)
    have h5 := mul_nonneg (mul_nonneg (Q5_nonneg hs hs34) (pow_nonneg hz.le 5)) hv.le
    have h6 := mul_nonneg (Q6_nonneg hs hs34) (pow_nonneg hz.le 6)
    linarith
  have hid : ((1 + u + u ^ 2 / 2 + u ^ 3 / 6) *
      ((1 - 2 * s * t) * lq + (2 * s - 1) * (1 - t)) - (1 - s) * (2 * t - 1)) *
      (3 * (1 - s) ^ 3 * (s + t) ^ 4 * (1 - t) ^ 3) *
      ((2 * s) ^ 6 * (1 - 2 * s ^ 2) ^ 5) =
      (t - s) ^ 2 * (Q0 s * v^6 + Q1 s * z * v^5 + Q2 s * z^2 * v^4 +
        Q3 s * z^3 * v^3 + Q4 s * z^4 * v^2 + Q5 s * z^5 * v + Q6 s * z^6) := by
    have h1s : 1 - s ≠ 0 := by linarith
    have h1t : 1 - t ≠ 0 := by linarith
    have hst' : t + s ≠ 0 := by linarith
    dsimp only [u, lq, z, v, Q0, Q1, Q2, Q3, Q4, Q5, Q6]
    field_simp
    ring
  have hprod_pos : 0 < ((1 + u + u ^ 2 / 2 + u ^ 3 / 6) *
      ((1 - 2 * s * t) * lq + (2 * s - 1) * (1 - t)) - (1 - s) * (2 * t - 1)) *
      (3 * (1 - s) ^ 3 * (s + t) ^ 4 * (1 - t) ^ 3) *
      ((2 * s) ^ 6 * (1 - 2 * s ^ 2) ^ 5) := by
    rw [hid]
    exact mul_pos (sq_pos_of_pos (by linarith)) hsum_pos
  have hdiff : 0 < (1 + u + u ^ 2 / 2 + u ^ 3 / 6) *
      ((1 - 2 * s * t) * lq + (2 * s - 1) * (1 - t)) - (1 - s) * (2 * t - 1) := by
    have h1 := pos_of_mul_pos_left hprod_pos hmul.le
    exact pos_of_mul_pos_left h1 hden.le
  linarith

private lemma small_cross_same (s t : ℝ) (hs0 : 0 < s) (hst : s < t) (ht1 : t < 1)
    (hp : s * t < 1 / 2) (c : ℕ → ℤ) (hc : Valid c) (hcs : F c s = 0) (hct : F c t = 0) :
    Cross c s := by
  by_contra hnc
  have hs1 : s < 1 := hst.trans ht1
  have ht0 : 0 < t := hs0.trans hst
  have hs_abs : |s| < 1 := by rwa [abs_of_pos hs0]
  have ht_abs : |t| < 1 := by rwa [abs_of_pos ht0]
  have hs_half : 1 / 2 ≤ s := by
    have h := root_half hc hs_abs hcs
    rwa [abs_of_pos hs0] at h
  have hderiv : (∑' n : ℕ, (c n : ℝ) * ((n + 1 : ℝ) * s ^ n)) = 0 :=
    touch_deriv_zero hc hs0 hs1 hcs hnc
  set q := t / s
  have hq1 : 1 < q := (one_lt_div hs0).mpr hst
  set lq := Real.log q
  have hlq0 : 0 < lq := Real.log_pos hq1
  set x := s / (1 - s) + t / (1 - t)
  have hx0 : 0 < x := by
    have : 0 < 1 - s := by linarith
    have : 0 < 1 - t := by linarith
    positivity
  have hx1 : x + 1 = 1 / (1 - s) + t / (1 - t) := by
    dsimp [x]; field_simp [show 1 - s ≠ 0 by linarith, show 1 - t ≠ 0 by linarith]; ring
  set u := (x + 1) * lq
  have hu0 : 0 < u := mul_pos (by linarith) hlq0
  set R := Real.exp (x * lq)
  have hR0 : 0 < R := Real.exp_pos _
  have htR : t * R = s * Real.exp u := by
    have heq : q = Real.exp lq := (Real.exp_log (by linarith)).symm
    have htu : t / s * R = Real.exp u := by
      dsimp [R, u]
      rw [show t / s = q from rfl, heq, ← Real.exp_add]
      congr 1; ring
    have hsne : s ≠ 0 := hs0.ne'
    calc t * R = s * (t / s * R) := by field_simp
      _ = s * Real.exp u := by rw [htu]
  set denom := s * (1 - Real.exp u * (1 - u))
  have hdenom0 : 0 < denom := by
    have h1 : 1 - u < Real.exp (-u) := by
      have h := Real.add_one_lt_exp (neg_ne_zero.mpr hu0.ne')
      linarith
    have h2 : Real.exp u * (1 - u) < 1 := by
      calc Real.exp u * (1 - u) < Real.exp u * Real.exp (-u) :=
            mul_lt_mul_of_pos_left h1 (Real.exp_pos u)
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    exact mul_pos hs0 (by linarith)
  set γ := s / denom
  have hγ0 : 0 < γ := div_pos hs0 hdenom0
  set b := γ * t * R * lq
  have hb0 : 0 < b := by positivity
  let w (n : ℕ) : ℝ := γ * t ^ (n + 1) - (γ - 1) * s ^ (n + 1) - b * ((n + 1 : ℝ) * s ^ n)
  have hw_nonneg : ∀ n : ℕ, 0 ≤ w n := by
    intro n
    have htn : t ^ (n + 1) = t * s ^ n * Real.exp ((n : ℝ) * lq) := by
      have hqpow : q ^ n = Real.exp ((n : ℝ) * lq) := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
      rw [← hqpow, pow_succ']
      dsimp [q]
      rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero n hs0.ne')]
    have hexp_n : R * (1 + ((n : ℝ) - x) * lq) ≤ Real.exp ((n : ℝ) * lq) := by
      have h := Real.add_one_le_exp (((n : ℝ) - x) * lq)
      calc R * (1 + ((n : ℝ) - x) * lq) ≤ R * Real.exp (((n : ℝ) - x) * lq) :=
            mul_le_mul_of_nonneg_left (by linarith) hR0.le
        _ = Real.exp ((n : ℝ) * lq) := by
            dsimp [R]; rw [← Real.exp_add]; congr 1; ring
    have hinner : 0 ≤ γ * t * Real.exp ((n : ℝ) * lq) - (γ - 1) * s - b * ((n : ℝ) + 1) := by
      have h1 : γ * t * R * (1 + ((n : ℝ) - x) * lq) ≤ γ * t * Real.exp ((n : ℝ) * lq) := by
        rw [mul_assoc (γ * t)]
        exact mul_le_mul_of_nonneg_left hexp_n (by positivity)
      have h2 : γ * t * R * (1 + ((n : ℝ) - x) * lq) - (γ - 1) * s - b * ((n : ℝ) + 1) = 0 := by
        dsimp [b, γ]
        have hdn : denom ≠ 0 := hdenom0.ne'
        have hdm : denom = s - t * R * (1 - u) := by
          dsimp [denom]; rw [htR]; ring
        field_simp
        rw [hdm]
        dsimp [u]
        ring
      linarith
    have hfac : w n = s ^ n * (γ * t * Real.exp ((n : ℝ) * lq) - (γ - 1) * s - b * ((n : ℝ) + 1)) := by
      dsimp [w]
      rw [htn, pow_succ]
      ring
    rw [hfac]
    exact mul_nonneg (pow_nonneg hs0.le n) hinner
  have hs_t : Summable fun n : ℕ => t ^ (n + 1) :=
    (summable_geometric_of_lt_one ht0.le ht1).mul_right t |>.congr (fun n => by rw [pow_succ])
  have hs_s : Summable fun n : ℕ => s ^ (n + 1) :=
    (summable_geometric_of_lt_one hs0.le hs1).mul_right s |>.congr (fun n => by rw [pow_succ])
  have hs_d : Summable fun n : ℕ => ((n + 1 : ℝ) * s ^ n) :=
    summable_deriv_geom hs0.le hs1
  have hs_w : Summable w :=
    ((hs_t.mul_left γ).sub (hs_s.mul_left (γ - 1))).sub (hs_d.mul_left b)
  have htsum_t : (∑' n : ℕ, t ^ (n + 1)) = t / (1 - t) := by
    simp_rw [pow_succ]
    rw [tsum_mul_right, tsum_geometric_of_lt_one ht0.le ht1, inv_mul_eq_div]
  have htsum_s : (∑' n : ℕ, s ^ (n + 1)) = s / (1 - s) := by
    simp_rw [pow_succ]
    rw [tsum_mul_right, tsum_geometric_of_lt_one hs0.le hs1, inv_mul_eq_div]
  have htsum_d : (∑' n : ℕ, ((n + 1 : ℝ) * s ^ n)) = 1 / (1 - s) ^ 2 :=
    tsum_deriv_geom hs0.le hs1
  have hsum_w : (∑' n : ℕ, w n) =
      γ * (t / (1 - t)) - (γ - 1) * (s / (1 - s)) - b * (1 / (1 - s) ^ 2) := by
    change (∑' n : ℕ, (γ * t ^ (n + 1) - (γ - 1) * s ^ (n + 1) - b * ((n + 1 : ℝ) * s ^ n))) = _
    rw [((hs_t.mul_left γ).sub (hs_s.mul_left (γ - 1))).tsum_sub (hs_d.mul_left b),
      (hs_t.mul_left γ).tsum_sub (hs_s.mul_left (γ - 1)),
      tsum_mul_left, tsum_mul_left, tsum_mul_left, htsum_t, htsum_s, htsum_d]
  have hsc_t : Summable fun n : ℕ => (c n : ℝ) * t ^ (n + 1) := summable_F hc ht_abs
  have hsc_s : Summable fun n : ℕ => (c n : ℝ) * s ^ (n + 1) := summable_F hc hs_abs
  have hsc_d : Summable fun n : ℕ => (c n : ℝ) * ((n + 1 : ℝ) * s ^ n) := by
    refine hs_d.of_norm_bounded fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n + 1 : ℝ) * s ^ n)]
    exact mul_le_of_le_one_left (by positivity) (digit_abs hc n)
  have hcw_eq : (∑' n : ℕ, (c n : ℝ) * w n) = -1 := by
    have hcongr : (fun n : ℕ => (c n : ℝ) * w n) =
        fun n => (γ * ((c n : ℝ) * t ^ (n + 1)) - (γ - 1) * ((c n : ℝ) * s ^ (n + 1))) -
          b * ((c n : ℝ) * ((n + 1 : ℝ) * s ^ n)) := by
      funext n; dsimp [w]; ring
    rw [hcongr, ((hsc_t.mul_left γ).sub (hsc_s.mul_left (γ - 1))).tsum_sub (hsc_d.mul_left b),
      (hsc_t.mul_left γ).tsum_sub (hsc_s.mul_left (γ - 1)),
      tsum_mul_left, tsum_mul_left, tsum_mul_left, hderiv]
    unfold F at hcs hct
    have h1 : (∑' n : ℕ, (c n : ℝ) * t ^ (n + 1)) = -1 := by linarith
    have h2 : (∑' n : ℕ, (c n : ℝ) * s ^ (n + 1)) = -1 := by linarith
    rw [h1, h2]
    ring
  have hge1 : 1 ≤ ∑' n : ℕ, w n := by
    have hscw : Summable fun n : ℕ => (c n : ℝ) * w n := by
      refine hs_w.of_norm_bounded fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg n)]
      exact mul_le_of_le_one_left (hw_nonneg n) (digit_abs hc n)
    have hle := (norm_tsum_le_tsum_norm hscw.norm).trans
      (hscw.norm.tsum_le_tsum (fun n => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg n)]
        exact mul_le_of_le_one_left (hw_nonneg n) (digit_abs hc n)) hs_w)
    rw [hcw_eq, Real.norm_eq_abs, abs_neg, abs_one] at hle
    exact hle
  -- Now prove ∑' n, w n < 1!
  have hlt1 : ∑' n : ℕ, w n < 1 := by
    set lq_lb := 2 * (t - s) / (t + s)
    have hlq_le : lq_lb ≤ lq := log_div_ge hs0 hst
    have hlq_lb0 : 0 < lq_lb := div_pos (by linarith) (by linarith)
    set u_lb := (1 / (1 - s) + t / (1 - t)) * lq_lb
    have hu_le : u_lb ≤ u := by
      dsimp [u_lb, u]
      rw [hx1]
      exact mul_le_mul_of_nonneg_left hlq_le (by
        have : 0 < 1 - s := by linarith
        have : 0 < 1 - t := by linarith
        positivity)
    have hu_lb0 : 0 ≤ u_lb := by
      have : 0 < 1 - s := by linarith
      have : 0 < 1 - t := by linarith
      positivity
    have hexp_lb : 1 + u_lb + u_lb ^ 2 / 2 + u_lb ^ 3 / 6 ≤ Real.exp u :=
      (exp_ge_cubic hu_lb0).trans (Real.exp_le_exp.mpr hu_le)
    have hcoeff_le : (1 - 2 * s * t) * lq_lb + (2 * s - 1) * (1 - t) ≤
        (1 - 2 * s * t) * lq + (2 * s - 1) * (1 - t) := by
      nlinarith
    have hcoeff_pos : 0 ≤ (1 - 2 * s * t) * lq_lb + (2 * s - 1) * (1 - t) := by
      nlinarith
    have hmain : (1 - s) * (2 * t - 1) <
        Real.exp u * ((1 - 2 * s * t) * lq + (2 * s - 1) * (1 - t)) := by
      calc (1 - s) * (2 * t - 1)
          < (1 + u_lb + u_lb ^ 2 / 2 + u_lb ^ 3 / 6) *
              ((1 - 2 * s * t) * lq_lb + (2 * s - 1) * (1 - t)) :=
            cubic_dual_pos hs_half hst ht1 hp
        _ ≤ Real.exp u * ((1 - 2 * s * t) * lq + (2 * s - 1) * (1 - t)) :=
            mul_le_mul hexp_lb hcoeff_le hcoeff_pos (Real.exp_pos u).le
    have hrel : (1 - ∑' n : ℕ, w n) * denom * (1 - s) ^ 2 * (1 - t) =
        s * (1 - s) * (Real.exp u * ((1 - 2 * s * t) * lq + (2 * s - 1) * (1 - t)) -
          (1 - s) * (2 * t - 1)) := by
      rw [hsum_w]
      have h1s : 1 - s ≠ 0 := by linarith
      have h1t : 1 - t ≠ 0 := by linarith
      have hdn : denom ≠ 0 := hdenom0.ne'
      have hdm : denom = s * (1 - Real.exp u * (1 - u)) := rfl
      dsimp only [b, γ]
      rw [show s / denom * t * R * lq = (s / denom) * (t * R) * lq by ring, htR]
      field_simp
      rw [hdm]
      dsimp only [u]
      rw [hx1]
      field_simp
      ring
    have hpos_lhs : 0 < (1 - ∑' n : ℕ, w n) * denom * (1 - s) ^ 2 * (1 - t) := by
      rw [hrel]
      have : 0 < 1 - s := by linarith
      have : 0 < Real.exp u * ((1 - 2 * s * t) * lq + (2 * s - 1) * (1 - t)) -
          (1 - s) * (2 * t - 1) := by linarith
      positivity
    have hfac_pos : 0 < denom * (1 - s) ^ 2 * (1 - t) := by
      have : 0 < 1 - s := by linarith
      have : 0 < 1 - t := by linarith
      positivity
    have h1w : 0 < 1 - ∑' n : ℕ, w n := by
      have hrew : (1 - ∑' n : ℕ, w n) * (denom * (1 - s) ^ 2 * (1 - t)) > 0 := by
        linarith [show (1 - ∑' n : ℕ, w n) * (denom * (1 - s) ^ 2 * (1 - t)) =
          (1 - ∑' n : ℕ, w n) * denom * (1 - s) ^ 2 * (1 - t) by ring]
      exact pos_of_mul_pos_left hrew hfac_pos.le
    linarith
  linarith

end SmallCrossPart

end OMA.P_arxiv_2411_06953_R2_H1_R1_H1

theorem OMA.solution : OMA.R_arxiv_2411_06953_R2_H1_R1.H1 :=
  ⟨OMA.P_arxiv_2411_06953_R2_H1_R1_H1.area_near,
   OMA.P_arxiv_2411_06953_R2_H1_R1_H1.small_cross_same⟩
