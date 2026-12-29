import OMAStatements.S_mo_497052
import Mathlib

open OMA.S_mo_497052 Filter Finset Real
open scoped Topology

namespace MovingThreshold

noncomputable section

-- 用 t = log log x 作时间变量。先在每个长度为 1 的区间内固定阈值，
-- 再由相邻区间的公共端点确定移动阈值带来的累积修正。
def cutoff (t : ℝ) : ℕ := ⌊exp (exp t)⌋₊

lemma cutoff_mono : Monotone cutoff :=
  fun _ _ h => Nat.floor_mono (exp_le_exp.mpr (exp_le_exp.mpr h))

lemma le_cutoff {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    n ≤ cutoff t ↔ log (log n) ≤ t := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  rw [cutoff, Nat.le_floor_iff (exp_pos _).le, log_le_iff_le_exp (log_pos hn'),
    log_le_iff_le_exp (by linarith : (0 : ℝ) < n)]

def fixed (g : ℕ → ℕ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Icc 2 (cutoff t), (if g n ≤ k then (-1 : ℝ) else 1) / (n : ℝ)

-- 在同一个整阈值区间内，两种部分和的增量相等，右端点仍归入这个区间。
lemma increment (g : ℕ → ℕ) (c : ℝ) (k : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    moving g c (cutoff (k - c + u)) - moving g c (cutoff (k - c)) =
      fixed g k (k - c + u) - fixed g k (k - c) := by
  have hsub : Icc 2 (cutoff (k - c)) ⊆ Icc 2 (cutoff (k - c + u)) :=
    Icc_subset_Icc_right (cutoff_mono (le_add_of_nonneg_right hu.1))
  unfold moving fixed
  rw [← sum_sdiff_eq_sub hsub, ← sum_sdiff_eq_sub hsub]
  refine sum_congr rfl ?_
  intro n hn
  obtain ⟨hn, hn'⟩ := mem_sdiff.mp hn
  obtain ⟨hn, hnu⟩ := mem_Icc.mp hn
  have hlo : (k : ℝ) - c < log (log n) := by
    exact lt_of_not_ge fun h => hn' (mem_Icc.mpr ⟨hn, (le_cutoff hn _).mpr h⟩)
  have hhi := (le_cutoff hn _).mp hnu
  have iff' : (g n : ℝ) < log (log n) + c ↔ g n ≤ k := by
    constructor
    · intro h
      by_contra! hh
      have : (k : ℝ) + 1 ≤ g n := by exact_mod_cast hh
      linarith [hu.2]
    · intro h
      have : (g n : ℝ) ≤ k := by exact_mod_cast h
      linarith
  simp only [iff']

end
end MovingThreshold

namespace MovingThreshold
noncomputable section

lemma er : 1 < exp 1 := by linarith [exp_one_gt_two]
lemma re : 1 < ratio := by
  unfold ratio
  rw [lt_div_iff₀ (by linarith [er])]
  linarith

lemma ratio_mul : ratio * (exp 1 - 1) = exp 1 :=
  div_mul_cancel₀ _ (by linarith [er])

lemma lr : log ratio ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨log_pos re, (log_lt_iff_lt_exp (by linarith [re])).mpr ?_⟩
  unfold ratio
  rw [div_lt_iff₀ (by linarith [er])]
  nlinarith [exp_one_gt_two]

lemma gap (g : ℝ) : lower g < upper g := by
  unfold lower upper
  linarith [log_lt_sub_one_of_pos (show 0 < ratio by linarith [re]) re.ne']

def shape (a u : ℝ) : ℝ := exp u * (a + u - 2/3) + ratio

lemma max_shape (a : ℝ) : shape a 0 = a - 2/3 + ratio := by simp [shape]
lemma end_shape (a : ℝ) : shape a 1 = exp 1 * shape a 0 := by
  unfold shape
  rw [exp_zero]
  linarith only [ratio_mul]
lemma min_shape (a : ℝ) : shape a (log ratio) = ratio * (a + 1/3 + log ratio) := by
  unfold shape
  rw [exp_log (by linarith [re] : 0 < ratio)]
  ring

lemma shape_low (a u : ℝ) (h : 0 ≤ a + 1/3 + log ratio) :
    0 < shape a u ∨ (a + 1/3 + log ratio = 0 ∧ u = log ratio) := by
  have e : exp (log ratio - u) * exp u = ratio := by
    rw [← exp_add, sub_add_cancel, exp_log (by linarith [re])]
  unfold shape
  nth_rw 1 [← e]
  by_cases ht : log ratio - u = 0
  · rcases h.eq_or_lt with he|he
    · exact Or.inr ⟨he.symm, by linarith⟩
    left
    have hl := mul_pos (exp_pos u) he
    rw [ht, exp_zero]
    rw [sub_eq_zero.mp ht] at hl
    linarith
  left
  have hl := mul_lt_mul_of_pos_right (add_one_lt_exp ht) (exp_pos u)
  linarith [mul_nonneg (exp_pos u).le h]

lemma shape_high (a u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (h : a - 2/3 + ratio ≤ 0) :
    shape a u < 0 ∨ (a - 2/3 + ratio = 0 ∧ (u = 0 ∨ u = 1)) := by
  rcases h.lt_or_eq with h'|h'
  all_goals
    rcases hu.1.eq_or_lt with he|hl
    · rw [← he, max_shape]; simp [h']
    rcases hu.2.eq_or_lt with he|hr
    · rw [he, end_shape, max_shape]
      first | exact Or.inl (mul_neg_of_pos_of_neg (exp_pos _) h') | exact Or.inr ⟨h', Or.inr rfl⟩
    left
    have hc := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
      (by norm_num) (sub_pos.mpr hr) hl (sub_add_cancel 1 u)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_neg_one, exp_zero, mul_one, exp_neg] at hc
    have hrr : ratio * (exp 1)⁻¹ = ratio - 1 := by
      rw [← div_eq_mul_inv, div_eq_iff (exp_pos _).ne']
      linarith only [ratio_mul]
    have hp : 0 < ratio := by linarith [re]
    have hq : ratio * (exp u)⁻¹ < ratio - u := by
      apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left hc hp)
      linear_combination u * hrr
    rw [← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)] at hq
    unfold shape
    linarith only [hq, mul_nonpos_of_nonpos_of_nonneg h (exp_pos u).le]

-- 差分的极限推出归一化部分和的极限。
lemma growth_bound {f b : ℕ → ℝ} {d : ℝ} (hb : Tendsto b atTop atTop)
    (h : ∀ᶠ n in atTop, f (n+1) - f n ≤ d * (b (n+1) - b n)) {e : ℝ} (he : d < e) :
    ∀ᶠ n in atTop, f n / b n < e := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop N, hb.eventually (eventually_gt_atTop 0),
    hb.eventually (eventually_gt_atTop ((f N - d * b N) / (e-d)))] with n hn h0 hne
  have hi : f n - d * b n ≤ f N - d * b N := by
    clear h0 hne
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ m hm ih => linarith only [ih,hN m hm]
  rw [div_lt_iff₀ h0]
  linarith only [hi, (div_lt_iff₀ (sub_pos.mpr he)).mp hne]

lemma step_limit {f b : ℕ → ℝ} {d : ℝ} (hb : Tendsto b atTop atTop)
    (hstep : Tendsto (fun n => b (n+1) / b n) atTop (𝓝 (exp 1)))
    (h : Tendsto (fun n => (f (n+1) - f n) / b n) atTop (𝓝 d)) :
    Tendsto (fun n => f n / b n) atTop (𝓝 (d / (exp 1 - 1))) := by
  have hb' : ∀ᶠ n in atTop, 0 < b n := hb.eventually (eventually_gt_atTop 0)
  have hs : Tendsto (fun n => (b (n+1) - b n) / b n) atTop (𝓝 (exp 1 - 1)) := by
    apply (hstep.sub_const 1).congr'
    filter_upwards [hb'] with n hn
    simp [sub_div, hn.ne']
  refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
  · obtain ⟨m,lm,md⟩ := exists_between hl
    have hi := ((hs.const_mul m).eventually_lt h ((lt_div_iff₀ (sub_pos.mpr er)).mp md))
    have hle : ∀ᶠ n in atTop, -f (n+1) - -f n ≤ -m * (b (n+1) - b n) := by
      filter_upwards [hi,hb'] with n h1 h2
      rw [← mul_div_assoc] at h1
      linarith only [(div_lt_div_iff_of_pos_right h2).mp h1]
    filter_upwards [growth_bound (f := fun n => -f n) hb hle (neg_lt_neg lm)] with n hn
    simpa [neg_div] using hn
  · obtain ⟨m,dm,mu⟩ := exists_between hu
    have hi := (h.eventually_lt (hs.const_mul m) ((div_lt_iff₀ (sub_pos.mpr er)).mp dm))
    apply growth_bound hb _ mu
    filter_upwards [hi,hb'] with n h1 h2
    rw [← mul_div_assoc] at h1
    exact ((div_lt_div_iff_of_pos_right h2).mp h1).le

end
end MovingThreshold

namespace MovingThreshold
noncomputable section

structure Scales (A B : ℕ → ℝ) : Prop where
  grow : Tendsto B atTop atTop
  small : Tendsto (fun k => A k / B k) atTop atTop
  step : Tendsto (fun k => B (k+1) / B k) atTop (𝓝 (exp 1))
  drift : Tendsto (fun k => (A (k+1) - exp 1 * A k) / B k) atTop (𝓝 (-exp 1 / 2))

def Expansion (A B : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (p q : ℝ → ℝ) : Prop :=
  ∀ (k : ℕ → ℕ) (u : ℕ → ℝ) (v : ℝ), Tendsto k atTop atTop →
    (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) → Tendsto u atTop (𝓝 v) →
    Tendsto (fun i => (f (k i) (u i) - A (k i) * p (u i)) / B (k i)) atTop (𝓝 (q v))

def lead (a u : ℝ) : ℝ := exp u * (a + u - 2/3)

def carry (a : ℝ) (q : ℝ → ℝ) : ℝ :=
  (q 1 - exp 1 * q 0 + exp 1 / 2 * shape a 0) / (exp 1 - 1)

def block (g : ℕ → ℕ) (c : ℝ) (k : ℕ) (u : ℝ) := fixed g k (k - c + u)
def sample (g : ℕ → ℕ) (c : ℝ) (k : ℕ) (u : ℝ) := moving g c (cutoff (k - c + u))

variable {A B : ℕ → ℝ} {g : ℕ → ℕ} {c a : ℝ} {q : ℝ → ℝ}

lemma transfer (w : Scales A B) (h : Expansion A B (block g c) (lead a) q) :
    Expansion A B (sample g c) (shape a) (fun u => q u + carry a q) := by
  let d (k : ℕ) := sample g c k 0 - block g c k 0 - A k * ratio
  have diff (k : ℕ) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      sample g c k u - A k * shape a u = block g c k u - A k * lead a u + d k := by
    have he : sample g c k u - sample g c k 0 = block g c k u - block g c k 0 := by
      simpa only [sample, block, add_zero] using increment g c k hu
    unfold d shape lead
    linarith only [he]
  have step (k : ℕ) :
      (d (k+1) - d k) / B k =
      (block g c k 1 - A k * lead a 1) / B k -
      (block g c (k+1) 0 - A (k+1) * lead a 0) / B k -
      (A (k+1) - exp 1 * A k) / B k * shape a 0 := by
    have h1 := diff k 1 ⟨zero_le_one,le_rfl⟩
    have h0 := diff (k+1) 0 ⟨le_rfl,zero_le_one⟩
    have eq : sample g c (k+1) 0 = sample g c k 1 := by
      unfold sample
      rw [Nat.cast_add, Nat.cast_one, add_zero, add_sub_right_comm]
    rw [eq] at h0
    rw [end_shape] at h1
    rw [div_mul_eq_mul_div, ← sub_div, ← sub_div]
    congr 1
    linarith only [h1,h0]
  have h1 := h id (fun _ => 1) 1 tendsto_id (fun _ => ⟨zero_le_one,le_rfl⟩) tendsto_const_nhds
  have h0 := h (fun i => i+1) (fun _ => 0) 0 (tendsto_add_atTop_nat 1)
    (fun _ => ⟨le_rfl,zero_le_one⟩) tendsto_const_nhds
  have h0' : Tendsto (fun k => (block g c (k+1) 0 - A (k+1) * lead a 0) / B k)
      atTop (𝓝 (exp 1 * q 0)) := by
    apply (w.step.mul h0).congr'
    filter_upwards [((w.grow.comp (tendsto_add_atTop_nat 1)).eventually
      (eventually_gt_atTop 0))] with k hk
    change 0 < B (k+1) at hk
    rw [div_mul_div_comm, mul_comm (B _), mul_div_mul_right _ _ hk.ne']
  have hd : Tendsto (fun k => d k / B k) atTop (𝓝 (carry a q)) := by
    unfold carry
    apply step_limit w.grow w.step
    simp_rw [step]
    rw [show q 1 - exp 1 * q 0 + exp 1 / 2 * shape a 0 =
      q 1 - exp 1 * q 0 - -exp 1 / 2 * shape a 0 by ring]
    exact (h1.sub h0').sub (w.drift.mul_const _)
  intro k u v hk hu hv
  apply ((h k u v hk hu hv).add (hd.comp hk)).congr
  intro i
  simp only [Function.comp_apply, diff _ _ (hu i), add_div]

lemma sign_seq {f : ℕ → ℝ → ℝ} {p : ℝ → ℝ} (hp : Continuous p)
    (w : Scales A B) (h : Expansion A B f p q)
    {k : ℕ → ℕ} {u : ℕ → ℝ} {v s : ℝ} (hk : Tendsto k atTop atTop)
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) (hv : Tendsto u atTop (𝓝 v))
    (hs : 0 < s * p v ∨ ((∀ i, 0 ≤ s * p (u i)) ∧ 0 < s * q v)) :
    ∀ᶠ i in atTop, 0 < s * f (k i) (u i) := by
  have hl := (h k u v hk hu hv).const_mul s
  have hb := (w.grow.comp hk).eventually (eventually_gt_atTop 0)
  have iden (i : ℕ) : s * f (k i) (u i) / B (k i) =
      s * ((f (k i) (u i) - A (k i) * p (u i)) / B (k i)) +
      A (k i) / B (k i) * (s * p (u i)) := by ring
  suffices h' : ∀ᶠ i in atTop, 0 < s * f (k i) (u i) / B (k i) by
    filter_upwards [h',hb] with i h1 h2
    exact (div_pos_iff_of_pos_right h2).mp h1
  simp_rw [iden]
  rcases hs with hs | ⟨hsp,hsq⟩
  · have ht := (w.small.comp hk).atTop_mul_pos hs ((hp.continuousAt.tendsto.comp hv).const_mul s)
    filter_upwards [hl.eventually (lt_mem_nhds (sub_one_lt (s * q v))),
      ht.eventually (eventually_gt_atTop (1 - s * q v))] with i h1 h2
    simp only [Function.comp_apply] at h1 h2
    linarith only [h1, h2]
  · filter_upwards [hl.eventually (lt_mem_nhds hsq),
      (w.small.comp hk).eventually (eventually_gt_atTop 0)] with i h1 h2
    exact add_pos_of_pos_of_nonneg h1 (mul_nonneg h2.le (hsp i))

end
end MovingThreshold

namespace MovingThreshold
noncomputable section

variable {A B : ℕ → ℝ} {g : ℕ → ℕ} {c a : ℝ} {q : ℝ → ℝ}

def Good (a : ℝ) (q : ℝ → ℝ) (s v : ℝ) : Prop :=
  0 < s * shape a v ∨ ((∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ s * shape a x) ∧ 0 < s * q v)

lemma hit (w : Scales A B) (h : Expansion A B (sample g c) (shape a) q)
    {s v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (hs : 0 < s * shape a v ∨ (0 ≤ s * shape a v ∧ 0 < s * q v)) :
    ∃ᶠ n in atTop, 0 < s * moving g c n := by
  have ht : Tendsto (fun i : ℕ => cutoff (i - c + v)) atTop atTop := by
    unfold cutoff
    apply tendsto_nat_floor_atTop.comp
    apply tendsto_exp_atTop.comp
    apply tendsto_exp_atTop.comp
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop)
  have hi := sign_seq (by unfold shape; fun_prop) w h tendsto_id (fun _ => hv)
    tendsto_const_nhds (hs.imp_right fun hh => ⟨fun _ => hh.1, hh.2⟩)
  rw [frequently_atTop]
  intro N
  obtain ⟨i,hN,hi⟩ := ((ht.eventually (eventually_ge_atTop N)).and hi).exists
  exact ⟨_,hN,hi⟩

lemma exclude (w : Scales A B) (h : Expansion A B (sample g c) (shape a) q)
    {s : ℝ} (hs : ∀ v ∈ Set.Icc (0 : ℝ) 1, Good a q s v) :
    ∀ᶠ n in atTop, 0 < s * moving g c n := by
  have uniform : ∀ᶠ k in atTop, ∀ v ∈ Set.Icc (0 : ℝ) 1, 0 < s * sample g c k v := by
    by_contra hbad
    have hf : ∃ᶠ k in atTop, ∃ v ∈ Set.Icc (0 : ℝ) 1, ¬ 0 < s * sample g c k v := by
      simpa only [Filter.Frequently, not_exists, not_and, not_not] using hbad
    obtain ⟨k,hk,hbad⟩ := extraction_of_frequently_atTop hf
    choose u hu hu' using hbad
    obtain ⟨v,hv,φ,hφ,hv'⟩ := isCompact_Icc.tendsto_subseq hu
    have hi := sign_seq (by unfold shape; fun_prop) w h
      (hk.tendsto_atTop.comp hφ.tendsto_atTop) (fun i => hu (φ i)) hv' ((hs _ hv).imp_right fun hh => ⟨fun i => hh.1 _ (hu (φ i)), hh.2⟩)
    obtain ⟨i,hi⟩ := hi.exists
    exact hu' (φ i) hi
  have ht : Tendsto (fun n : ℕ => log (log n) + c) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_log_atTop.comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [(tendsto_nat_floor_atTop.comp ht).eventually uniform,
    ht.eventually (eventually_ge_atTop 0), eventually_ge_atTop 2] with n hn h0 h2
  let t := log (log n) + c
  have hu : t - ⌊t⌋₊ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le h0), by linarith [Nat.lt_floor_add_one t]⟩
  specialize hn _ hu
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  change 0 < s * moving g c (cutoff ((⌊t⌋₊ : ℝ) - c + (t - ⌊t⌋₊))) at hn
  rw [show (⌊t⌋₊ : ℝ) - c + (t - ⌊t⌋₊) = log (log n) by unfold t; ring, cutoff,
    exp_log (log_pos hn'), exp_log (by linarith), Nat.floor_natCast] at hn
  exact hn

def contact (m : Bool) (s : ℝ) : Prop := if m then s < 0 else 0 < s

lemma classify {b : ℝ} {m : Bool} (w : Scales A B)
    (h : Expansion A B (sample g c) (shape (b-c)) q)
    (hl : c = lower b → contact m (q (log ratio)))
    (hr : c = upper b → contact m (q 0)) (he : c = upper b → q 1 = exp 1 * q 0) :
    Oscillates (moving g c) ↔
      c ∈ (if m then Set.Ico (lower b) (upper b) else Set.Ioc (lower b) (upper b)) := by
  have hp : 0 < ratio := by linarith [re]
  have low (hc : c ≤ lower b) (u : ℝ) :
      0 < shape (b-c) u ∨ (c = lower b ∧ u = log ratio) := by
    unfold lower at hc ⊢
    exact (shape_low (b-c) u (by linarith)).imp_right fun hh => ⟨by linarith [hh.1],hh.2⟩
  have high (hc : upper b ≤ c) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      shape (b-c) u < 0 ∨ (c = upper b ∧ (u = 0 ∨ u = 1)) := by
    unfold upper at hc ⊢
    exact (shape_high (b-c) u hu (by linarith)).imp_right fun hh => ⟨by linarith [hh.1],hh.2⟩
  have hpos (hc : c < upper b ∨ (c = upper b ∧ m = false)) :
      ∃ᶠ n in atTop, 0 < moving g c n := by
    suffices hg : 0 < 1 * shape (b-c) 0 ∨ (0 ≤ 1 * shape (b-c) 0 ∧ 0 < 1 * q 0) by
      simpa using hit w h (s := 1) (v := 0) ⟨le_rfl, zero_le_one⟩ hg
    simp only [one_mul, max_shape]
    rcases hc with hc|⟨hc,hm⟩
    · left; unfold upper at hc; linarith
    · exact Or.inr ⟨by unfold upper at hc; linarith, by simpa [contact,hm] using hr hc⟩
  have hneg (hc : lower b < c ∨ (c = lower b ∧ m = true)) :
      ∃ᶠ n in atTop, moving g c n < 0 := by
    suffices hg : 0 < -1 * shape (b-c) (log ratio) ∨
        (0 ≤ -1 * shape (b-c) (log ratio) ∧ 0 < -1 * q (log ratio)) by
      simpa using hit w h (s := -1) (v := log ratio) ⟨lr.1.le,lr.2.le⟩ hg
    simp only [neg_one_mul, neg_pos, neg_nonneg, min_shape]
    rcases hc with hc|⟨hc,hm⟩
    · left
      exact mul_neg_of_pos_of_neg hp (by unfold lower at hc; linarith)
    · exact Or.inr ⟨mul_nonpos_of_nonneg_of_nonpos hp.le (by unfold lower at hc; linarith),
        by simpa [contact,hm] using hl hc⟩
  have hnotlow (hc : c ≤ lower b) (hm : c = lower b → m = false) :
      ¬ Oscillates (moving g c) := by
    have hall : ∀ u ∈ Set.Icc (0 : ℝ) 1, Good (b-c) q 1 u := by
      intro u _
      unfold Good
      simp only [one_mul]
      rcases low hc u with hh|⟨hc,rfl⟩
      · exact Or.inl hh
      refine Or.inr ⟨?_, by simpa [contact,hm hc] using hl hc⟩
      intro v _
      rcases low hc.le v with hh|⟨_,rfl⟩
      · exact hh.le
      rw [min_shape]; exact mul_nonneg hp.le (by unfold lower at hc; linarith)
    intro ho
    exact ho.2 ((exclude w h hall).mono fun _ hn => not_lt.mpr (by simpa using hn.le))
  have hnothigh (hc : upper b ≤ c) (hm : c = upper b → m = true) :
      ¬ Oscillates (moving g c) := by
    have hall : ∀ u ∈ Set.Icc (0 : ℝ) 1, Good (b-c) q (-1) u := by
      intro u hu
      unfold Good
      simp only [neg_one_mul, neg_pos, neg_nonneg]
      rcases high hc u hu with hh|⟨hc,hv⟩
      · exact Or.inl hh
      have hr' : q 0 < 0 := by simpa [contact,hm hc] using hr hc
      refine Or.inr ⟨?_, ?_⟩
      · intro v hv
        rcases high hc.ge v hv with hh|⟨_,rfl|rfl⟩
        · exact hh.le
        · rw [max_shape]; unfold upper at hc; linarith
        · rw [end_shape,max_shape]
          exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by unfold upper at hc; linarith)
      · rcases hv with rfl|rfl
        · exact hr'
        · rw [he hc]; exact mul_neg_of_pos_of_neg (exp_pos _) hr'
    intro ho
    exact ho.1 ((exclude w h hall).mono fun _ hn => not_lt.mpr (by simpa using hn.le))
  cases m
  · simp only [Bool.false_eq_true, if_false, Set.mem_Ioc]
    constructor
    · intro ho
      exact ⟨lt_of_not_ge fun h' => hnotlow h' (fun _ => rfl) ho,
        le_of_not_gt fun h' => hnothigh h'.le (fun e => (h'.ne' e).elim) ho⟩
    · rintro ⟨h1,h2⟩
      exact ⟨hpos (h2.lt_or_eq.imp_right fun e => ⟨e,rfl⟩),hneg (Or.inl h1)⟩
  · simp only [if_true, Set.mem_Ico]
    constructor
    · intro ho
      exact ⟨le_of_not_gt fun h' => hnotlow h'.le (fun e => (h'.ne e).elim) ho,
        lt_of_not_ge fun h' => hnothigh h' (fun _ => rfl) ho⟩
    · rintro ⟨h1,h2⟩
      exact ⟨hpos (Or.inl h2),hneg (h1.lt_or_eq.imp_right fun e => ⟨e.symm,rfl⟩)⟩

end
end MovingThreshold

namespace MovingThreshold
noncomputable section

def cubic (b d a u : ℝ) : ℝ := exp u * (d + b * (a+u) - (a+u)^3/6)

lemma carry_cubic (b d a : ℝ) :
    carry a (cubic b d a) = ratio * (b - a^2/2 + (ratio - 1)/2) := by
  unfold carry cubic shape
  rw [exp_zero, div_eq_iff (by linarith [er] : exp 1 - 1 ≠ 0), mul_right_comm ratio, ratio_mul]
  ring

lemma cubic_period (b d a : ℝ) :
    cubic b d a 1 + carry a (cubic b d a) =
    exp 1 * (cubic b d a 0 + carry a (cubic b d a)) - exp 1 / 2 * shape a 0 := by
  have h := div_mul_cancel₀ (cubic b d a 1 - exp 1 * cubic b d a 0 +
    exp 1 / 2 * shape a 0) (by linarith [er] : exp 1 - 1 ≠ 0)
  unfold carry
  linarith only [h]

lemma ratio_bounds : 1.58 < ratio ∧ ratio < 1.583 := by
  unfold ratio
  rw [lt_div_iff₀ (by linarith [er]),div_lt_iff₀ (by linarith [er])]
  constructor <;> linarith [exp_one_gt_d9, exp_one_lt_d9]

lemma lr_half : log ratio < 1/2 := by
  have h : ratio ^ 2 < exp 1 := by
    nlinarith [ratio_bounds.1,ratio_bounds.2,exp_one_gt_d9]
  have hp : 0 < ratio := by linarith [re]
  have hh := log_lt_log (by positivity) h
  rw [log_exp,log_pow] at hh
  norm_num at hh
  linarith

-- 主项在两个临界参数处恰好触零。次项的符号由以下两组严格界决定。
def Bounds (m : Bool) (b d : ℝ) : Prop :=
  if m then d + 2/3*b < -0.3 else 0.1 < d + 2/3*b

lemma contact_of_bounds {m : Bool} {b d x : ℝ} (hb : Bounds m b d)
    (hx : -0.1 < x ∧ x < 0.3) : contact m (d + 2/3*b + x) := by
  cases m <;> simp [Bounds,contact] at hb ⊢ <;> linarith [hx.1,hx.2]

lemma lower_sign {m : Bool} {b d : ℝ} (hb : Bounds m b d) (g : ℝ) :
    contact m (cubic b d (g - lower g) (log ratio) + carry (g - lower g) (cubic b d (g - lower g))) := by
  let x := 1/162 + (ratio-1)/2 - (1/3+log ratio)^2/2
  have hx : -0.1 < x ∧ x < 0.3 := by
    unfold x
    constructor <;> nlinarith [ratio_bounds.1,ratio_bounds.2,lr.1,lr_half,sq_nonneg (1/3 + log ratio)]
  have hp : 0 < ratio := by linarith [re]
  rw [carry_cubic, cubic, exp_log hp]
  convert (show contact m (ratio * (d + 2/3*b + x)) from ?_) using 1
  · unfold lower x; ring
  have hs := contact_of_bounds hb hx
  cases m <;> simp [contact] at hs ⊢
  · exact mul_pos hp hs
  · exact mul_neg_of_pos_of_neg hp hs

lemma upper_sign {m : Bool} {b d : ℝ} (hb : Bounds m b d) (g : ℝ) :
    contact m (cubic b d (g - upper g) 0 + carry (g - upper g) (cubic b d (g - upper g))) := by
  let y := ratio - 2/3
  let x := y^3/6 + ratio*((ratio-1)/2 - y^2/2)
  have hy : 0.91 < y ∧ y < 0.92 := by
    unfold y
    constructor <;> linarith [ratio_bounds.1,ratio_bounds.2]
  have hy2 : 0.82 < y^2 ∧ y^2 < 0.85 := by constructor <;> nlinarith [hy.1,hy.2]
  have hy3 : 0.74 < y^3 ∧ y^3 < 0.79 := by
    rw [pow_succ]
    constructor <;> nlinarith only [hy.1,hy.2,hy2.1,hy2.2,
      mul_pos (sub_pos.mpr hy.1) (sub_pos.mpr hy2.1),
      mul_pos (sub_pos.mpr hy.2) (sub_pos.mpr hy2.1)]
  have hu : -0.14 < (ratio-1)/2 - y^2/2 ∧ (ratio-1)/2 - y^2/2 < 0 := by
    constructor <;> linarith [hy2.1,hy2.2,ratio_bounds.1,ratio_bounds.2]
  have hx : -0.1 < x ∧ x < 0.3 := by
    unfold x
    have hp : 0 < ratio := by linarith [re]
    constructor <;> linarith only [hy3.1,hy3.2,ratio_bounds.2,
      mul_neg_of_pos_of_neg hp hu.2, mul_lt_mul_of_pos_left hu.1 hp]
  rw [carry_cubic, cubic, exp_zero]
  convert contact_of_bounds hb hx using 1
  unfold upper x y; ring

end
end MovingThreshold

namespace MovingThreshold
noncomputable section

def Central (m : Bool) (g : ℕ → ℕ) : Prop :=
  ∀ c : ℝ, ∃ A B : ℕ → ℝ, ∃ b d : ℝ,
    Scales A B ∧ Bounds m b d ∧
    Expansion A B (block g c) (lead (shift m - c)) (cubic b d (shift m - c))

lemma of_central {g : ℕ → ℕ} {m : Bool} (hc : Central m g) (c : ℝ) :
    Oscillates (moving g c) ↔ c ∈
      (if m then Set.Ico (lower (shift m)) (upper (shift m))
      else Set.Ioc (lower (shift m)) (upper (shift m))) := by
  obtain ⟨A,B,b,d,w,hb,h⟩ := hc c
  apply classify w (transfer w h)
  · rintro rfl
    exact lower_sign hb _
  · rintro rfl
    exact upper_sign hb _
  · rintro rfl
    rw [cubic_period,max_shape]
    unfold upper
    ring

theorem reduce_to_fixed (hω : Central false ArithmeticFunction.cardDistinctFactors)
    (hΩ : Central true ArithmeticFunction.cardFactors) :
    type_of% @OMA.S_mo_497052.main :=
  ⟨of_central hω, of_central hΩ⟩

end
end MovingThreshold

namespace MovingThreshold
noncomputable section

def natMoment (j : ℕ) : ℝ := ∑' n : ℕ, 1 / (n + 2 : ℝ)^j

def denom (m : Bool) (p : Nat.Primes) : ℝ := if m then (p : ℕ) - (1 : ℝ) else (p : ℕ)

def primeMoment (m : Bool) (j : ℕ) : ℝ := ∑' p : Nat.Primes, 1 / (denom m p)^j

def linCoef (m : Bool) : ℝ :=
  (natMoment 2 + (if m then -primeMoment m 2 else primeMoment m 2)) / 2

def constCoef (m : Bool) : ℝ := 4/135 - (natMoment 3 + primeMoment m 3)/3

lemma sum_nat {j : ℕ} (hj : 1 < j) :
    Summable (fun n : ℕ => 1 / (n + 2 : ℝ)^j) := by
  simpa using (summable_nat_add_iff 2).2 (Real.summable_one_div_nat_pow.mpr hj)

lemma sum_prime (m : Bool) {j : ℕ} (hj : 1 < j) :
    Summable (fun p : Nat.Primes => 1 / (denom m p)^j) := by
  have h := Real.summable_one_div_nat_pow.mpr hj
  cases m
  · exact h.comp_injective (Subtype.val_injective (p := Nat.Prime))
  · have inj : Function.Injective (fun p : Nat.Primes => (p : ℕ) - 1) := by
      intro p q hpq
      apply Subtype.ext
      have hp := p.property.two_le
      have hq := q.property.two_le
      dsimp at hpq
      omega
    apply (h.comp_injective inj).congr
    intro p
    simp [denom, Nat.cast_sub (show 1 ≤ (p : ℕ) from p.property.one_le)]

lemma moment_bounds (m : Bool) : Bounds m (linCoef m) (constCoef m) := by
  have h2 := sum_nat (j := 2) (by decide)
  have h3 := sum_nat (j := 3) (by decide)
  have low : 1 / 4 ≤ natMoment 2 := by
    have hz := h2.le_tsum 0 (fun _ _ => by positivity)
    norm_num [natMoment] at hz ⊢; exact hz
  have hi : natMoment 2 < 1 := by
    have hx := hasSum_zeta_two.summable.sum_add_tsum_nat_add 2
    rw [hasSum_zeta_two.tsum_eq] at hx
    norm_num [Finset.sum_range_succ] at hx
    simp only [natMoment,one_div]
    nlinarith [pi_lt_d2, pi_pos]
  have nn : 0 ≤ natMoment 3 := tsum_nonneg (fun _ => by positivity)
  have pg (p : Nat.Primes) : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.property.two_le
  have dp (p : Nat.Primes) : 0 < denom m p := by
    unfold denom
    split <;> linarith [pg p]
  have pl := (sum_prime m (j := 2) (by decide)).le_tsum (⟨2,Nat.prime_two⟩ : Nat.Primes)
    (fun p _ => by have := dp p; positivity)
  have aux (x : ℝ) (hx : 2 ≤ x) : 1 / x^3 ≤ 1 / x^2 / 2 := by
    have hp : 0 < x := by linarith
    field_simp
    linarith
  have nh : natMoment 3 ≤ natMoment 2 / 2 := by
    unfold natMoment
    rw [← tsum_div_const]
    exact h3.tsum_le_tsum (fun n => aux _ (by simp)) (h2.div_const _)
  cases m
  · have ph : primeMoment false 3 ≤ primeMoment false 2 / 2 := by
      unfold primeMoment
      rw [← tsum_div_const]
      exact (sum_prime false (by decide : 1 < 3)).tsum_le_tsum
        (fun p => aux _ (pg p)) ((sum_prime false (by decide : 1 < 2)).div_const _)
    have pl' : 1 / 4 ≤ primeMoment false 2 := by
      norm_num [primeMoment,denom] at pl ⊢; exact pl
    simp only [Bounds, linCoef, constCoef, Bool.false_eq_true, if_false]
    linarith
  · have pq : 1 ≤ primeMoment true 3 := by
      have hq := (sum_prime true (j := 3) (by decide)).le_tsum (⟨2,Nat.prime_two⟩ : Nat.Primes)
        (fun p _ => by have := dp p; positivity)
      norm_num [primeMoment,denom] at hq ⊢; exact hq
    have pl' : 1 ≤ primeMoment true 2 := by
      norm_num [primeMoment,denom] at pl ⊢; exact pl
    simp only [Bounds, linCoef, constCoef, if_true]
    linarith

end
end MovingThreshold

namespace MovingThreshold
noncomputable section
open Stirling

def topTerm (k : ℕ) : ℝ := (k : ℝ)^k / k.factorial

lemma log_drift :
    Tendsto (fun k : ℕ => (k : ℝ) * (k * log (1 + 1 / (k : ℝ)) - 1))
      atTop (𝓝 (-1/2)) := by
  have h : Tendsto (fun k : ℕ => (k : ℝ) * (log (stirlingSeq k) - log (stirlingSeq (k+1))))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
    · filter_upwards [eventually_gt_atTop 0] with k hk
      cases k with
      | zero => omega
      | succ n =>
        exact mul_nonneg (by positivity) (sub_nonneg.mpr
          (log_stirlingSeq'_antitone (Nat.le_succ n)))
    filter_upwards [eventually_gt_atTop 0] with k hk
    apply le_trans (mul_le_mul_of_nonneg_left (log_stirlingSeq_sdiff_le k)
      (Nat.cast_nonneg (α := ℝ) k))
    field_simp
    norm_num
  have hl : Tendsto (fun k : ℕ => (k : ℝ) * log (1 + 1 / (k : ℝ))) atTop (𝓝 1) :=
    (tendsto_mul_log_one_add_div_atTop 1).comp tendsto_natCast_atTop_atTop
  rw [show (-1/2 : ℝ) = 0 - 1 / 2 by norm_num]
  apply (h.sub (hl.div_const 2)).congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  have he : 1 + 1 / (k : ℝ) = (k + 1 : ℝ) / k := by field_simp
  simp (disch := positivity) only [log_stirlingSeq_formula, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ, he, log_div, log_mul, log_exp]
  ring

lemma term_ratio (k : ℕ) (hk : 0 < k) :
    topTerm (k+1) / topTerm k = (1 + 1 / (k : ℝ))^k := by
  have he : 1 + 1 / (k : ℝ) = (k + 1 : ℝ) / k := by field_simp
  unfold topTerm
  rw [he,div_pow, Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,pow_succ]
  field_simp

lemma term_drift :
    Tendsto (fun k : ℕ => (k : ℝ) * (topTerm (k+1) / topTerm k - exp 1))
      atTop (𝓝 (-exp 1 / 2)) := by
  have hr : Tendsto (fun k : ℕ => topTerm (k+1) / topTerm k) atTop (𝓝 (exp 1)) := by
    apply (tendsto_one_add_div_pow_exp 1).congr'
    filter_upwards [eventually_gt_atTop 0] with k hk using (term_ratio k hk).symm
  have hx (k : ℕ) (hk : 0 < k) :
      0 < topTerm (k+1) / topTerm k ∧
      log (topTerm (k+1) / topTerm k) = k * log (1 + 1 / (k : ℝ)) := by
    rw [term_ratio k hk,log_pow]; exact ⟨by positivity,rfl⟩
  rw [show -exp 1 / 2 = -1/2 * exp 1 by ring]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (log_drift.mul_const (exp 1)) (log_drift.mul hr)
  · filter_upwards [eventually_gt_atTop 0] with k hk
    generalize ht : topTerm (k+1) / topTerm k = r
    obtain ⟨hr,hl⟩ := hx k hk
    rw [ht] at hr hl
    have h := log_le_sub_one_of_pos (div_pos hr (exp_pos 1))
    rw [log_div hr.ne' (exp_pos _).ne', log_exp,hl, le_sub_iff_add_le,
      le_div_iff₀ (exp_pos _)] at h
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k)]
  · filter_upwards [eventually_gt_atTop 0] with k hk
    generalize ht : topTerm (k+1) / topTerm k = r
    obtain ⟨hr,hl⟩ := hx k hk
    rw [ht] at hr hl
    have h := log_le_sub_one_of_pos (div_pos (exp_pos 1) hr)
    rw [log_div (exp_pos _).ne' hr.ne', log_exp,hl, le_sub_iff_add_le,
      le_div_iff₀ hr] at h
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k)]

def amp (c : ℝ) (k : ℕ) : ℝ := 2 * exp (-c) * topTerm k
def subamp (c : ℝ) (k : ℕ) : ℝ := amp c k / k

lemma scales (c : ℝ) : Scales (amp c) (subamp c) := by
  have hp (k : ℕ) (hk : 0 < k) : 0 < subamp c k := by unfold subamp amp topTerm; positivity
  have ha (k : ℕ) (hk : 0 < k) : 0 < amp c k := by unfold amp topTerm; positivity
  have hr : Tendsto (fun k => subamp c (k+1) / subamp c k) atTop (𝓝 (exp 1)) := by
    have hq : Tendsto (fun k : ℕ => (k : ℝ) / (k+1)) atTop (𝓝 1) := by
      convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1 using 1
      · ext k; field_simp; ring
      · ring
    rw [← mul_one (exp 1)]
    apply ((tendsto_one_add_div_pow_exp 1).mul hq).congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [← term_ratio k hk]
    unfold subamp amp
    rw [Nat.cast_add_one]
    have ht : 0 < topTerm k := by unfold topTerm; positivity
    field_simp
  refine ⟨?_, ?_, hr, ?_⟩
  · obtain ⟨N,hN⟩ := eventually_atTop.1
      ((hr.eventually (lt_mem_nhds exp_one_gt_two)).and (eventually_gt_atTop 0))
    have pN := hp _ (hN N le_rfl).2
    have hg : Tendsto (fun n : ℕ => (2 : ℝ)^n * subamp c N) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const pN
    rw [← tendsto_add_atTop_iff_nat N]
    apply tendsto_atTop_mono _ hg
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨h1,h2⟩ := hN (n+N) (by omega)
      rw [pow_succ, Nat.succ_add]
      linarith only [ih,(lt_div_iff₀ (hp _ h2)).mp h1]
  · apply (tendsto_natCast_atTop_atTop (R := ℝ)).congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    have := ha k hk
    unfold subamp
    field_simp
  · apply term_drift.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    have ht : 0 < topTerm k := by unfold topTerm; positivity
    unfold subamp amp
    field_simp

end
end MovingThreshold

namespace MovingThreshold
noncomputable section

-- 以 k - 1/2 为中心配对两个尾部。每一对中右项较大，差值的一阶矩有界。
def pois (k j : ℕ) := (k : ℝ)^j / j.factorial
def cdf (k j : ℕ) := ∑ i ∈ range j, pois k i

lemma pois_nn (k j : ℕ) : 0 ≤ pois k j := by unfold pois; positivity

lemma pois_succ (k j : ℕ) :
    (j+1 : ℝ) * pois k (j+1) = k * pois k j := by
  unfold pois
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ]
  field_simp

lemma pois_right (k i : ℕ) : pois k (k+i) ≤ topTerm k := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    apply le_trans _ ih
    apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < ((k+i : ℕ) : ℝ) + 1)).mp
    rw [← Nat.add_assoc,pois_succ]
    exact mul_le_mul_of_nonneg_right (by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) i)])
      (pois_nn _ _)

lemma pois_pair (k i : ℕ) (hi : i < k) : pois k (k-1-i) ≤ pois k (k+i) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  induction i with
  | zero =>
    have e := pois_succ k (k-1)
    rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)] at e
    exact ((mul_left_cancel₀ hk.ne' e).symm).le
  | succ i ih =>
    let j := k - 1 - (i+1)
    have ej : j + 1 = k - 1 - i := by unfold j; omega
    have hj : (j : ℝ)+1 = (k : ℝ) - (i+1) := by
      have ee : j+1+(i+1) = k := by unfold j; omega
      exact eq_sub_of_add_eq (by exact_mod_cast ee)
    have ha := pois_succ k j
    rw [ej] at ha
    have hb := pois_succ k (k+i)
    have hc : ((k+i : ℕ) + (1:ℝ)) * (j+1 : ℝ) ≤ (k : ℝ) * k := by
      rw [hj, Nat.cast_add]
      nlinarith [sq_nonneg ((i:ℝ)+1)]
    apply (mul_le_mul_iff_right₀ hk).mp
    apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < ((k+i : ℕ) : ℝ) + 1)).mp
    change ((k+i : ℕ) + (1:ℝ)) * (k * pois k j) ≤ _ * (k * pois k (k+i+1))
    rw [← ha, ← mul_assoc, mul_left_comm _ (k : ℝ) (pois k _),hb]
    exact (mul_le_mul_of_nonneg_right hc (pois_nn _ _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (ih (by omega)) hk.le) hk.le)

lemma pois_total (k : ℕ) : Tendsto (cdf k) atTop (𝓝 (exp k)) := by
  unfold cdf pois
  rw [Real.exp_eq_exp_ℝ]
  exact
    (NormedSpace.expSeries_div_hasSum_exp (k:ℝ)).tendsto_sum_nat

lemma pois_first (k N : ℕ) :
    ∑ j ∈ range N, (j + 1/2 - (k:ℝ)) * pois k j ≤ cdf k N / 2 := by
  have aux : ∑ j ∈ range N, (j : ℝ) * pois k j ≤ (k : ℝ) * cdf k N := by
    cases N with
    | zero => simp [cdf]
    | succ n =>
      rw [sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_succ, pois_succ, ← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [cdf,sum_range_succ]
      exact le_add_of_nonneg_right (pois_nn _ _)
  simp only [sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,← mul_sum]
  unfold cdf at *
  linarith only [aux]

end
end MovingThreshold

namespace MovingThreshold
noncomputable section

def paired (k i : ℕ) := pois k (k+i) - if i < k then pois k (k-1-i) else 0

lemma pair_nn (k i : ℕ) : 0 ≤ paired k i := by
  unfold paired
  split
  · exact sub_nonneg.mpr (pois_pair k i ‹_›)
  · simpa using pois_nn k (k+i)

lemma left_sum (k N : ℕ) (h : k ≤ N) (w : ℕ → ℝ) :
    (∑ i ∈ range N, w i * (if i < k then pois k (k-1-i) else 0)) =
      ∑ j ∈ range k, w (k-1-j) * pois k j := by
  rw [← sum_range_reflect (fun j => w (k-1-j) * pois k j) k]
  rw [← sum_subset (f := fun i => w i * (if i < k then pois k (k-1-i) else 0))
    (range_mono h) (by intro i _ hi; simp [show ¬i < k by simpa using hi])]
  refine sum_congr rfl ?_
  intro i hi
  have := mem_range.mp hi
  rw [if_pos this, show k-1-(k-1-i) = i by omega]

lemma paired_total (k N : ℕ) (h : k ≤ N) :
    ∑ i ∈ range N, paired k i = cdf k (k+N) - 2 * cdf k k := by
  have hl := left_sum k N h (fun _ => 1)
  simp only [one_mul] at hl
  unfold paired cdf
  rw [sum_sub_distrib,hl,sum_range_add]
  ring

lemma paired_estimate (k N : ℕ) (h : k ≤ N) :
    ∑ i ∈ range N, (i + 1/2 : ℝ) * paired k i ≤ cdf k (k+N) / 2 := by
  simp only [paired,mul_sub,sum_sub_distrib]
  rw [left_sum k N h]
  apply le_trans _ (pois_first k (k+N))
  rw [sum_range_add,sub_eq_add_neg,add_comm,← Finset.sum_neg_distrib]
  refine add_le_add (sum_le_sum ?_) (sum_le_sum ?_)
  · intro i hi
    have he : (↑(k-1-i) : ℝ) + 1 + i = k := by
      have := mem_range.mp hi
      exact_mod_cast (show k-1-i+1+i = k by omega)
    linarith only [congrArg (fun x => x * pois k i) he]
  · intro i _
    push_cast
    exact le_of_eq (by ring)

lemma paired_bound (k K : ℕ) :
    0 ≤ exp k - 2 * cdf k k ∧
    (K : ℝ) * (exp k - 2 * cdf k k) ≤ exp k / 2 + (K:ℝ)^2 * topTerm k := by
  have hc : Tendsto (fun N => cdf k (k+N)) atTop (𝓝 (exp k)) :=
    (pois_total k).comp (tendsto_atTop_mono (fun n : ℕ => Nat.le_add_left n k) tendsto_id)
  have hd := hc.sub_const (2 * cdf k k)
  constructor
  · apply ge_of_tendsto hd
    filter_upwards [eventually_ge_atTop k] with N h
    rw [← paired_total k N h]
    exact sum_nonneg (fun i _ => pair_nn k i)
  apply le_of_tendsto_of_tendsto (hd.const_mul (K:ℝ))
    ((hc.div_const 2).add_const ((K:ℝ)^2 * topTerm k))
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop K] with N h hK
  rw [← paired_total k N h, mul_sum]
  have he : (∑ i ∈ range N, if i < K then (K:ℝ) * topTerm k else 0) = (K:ℝ)^2 * topTerm k := by
    rw [← sum_subset (range_mono hK) (by intro i _ hi; simp [show ¬ i < K by simpa using hi])]
    rw [sum_congr rfl (g := fun _ => (K:ℝ) * topTerm k)
      (fun i hi => if_pos (mem_range.mp hi)),sum_const,card_range,nsmul_eq_mul]
    ring
  rw [← he]
  apply le_trans _ (add_le_add (paired_estimate k N h) (le_refl _))
  rw [← sum_add_distrib]
  refine sum_le_sum ?_
  intro i _
  split
  next hi =>
    apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (pair_nn k i))
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg K)
    unfold paired
    exact (sub_le_self _ (by split; exact pois_nn _ _; exact le_rfl)).trans (pois_right k i)
  next hi =>
    rw [add_zero]
    apply mul_le_mul_of_nonneg_right _ (pair_nn k i)
    have hi' : (K:ℝ) ≤ i := by exact_mod_cast le_of_not_gt hi
    linarith

lemma topTerm_vanish : Tendsto (fun k => topTerm k / exp k) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => √(2 * (k:ℝ)) * Stirling.stirlingSeq k) atTop atTop :=
    (tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2))).atTop_mul_pos
      (by positivity) Stirling.tendsto_stirlingSeq_sqrt_pi
  apply h.inv_tendsto_atTop.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  change (√(2 * (k:ℝ)) * Stirling.stirlingSeq k)⁻¹ = topTerm k / exp k
  rw [Stirling.stirlingSeq,topTerm,div_pow,← exp_nat_mul,mul_one]
  field_simp

end
end MovingThreshold

namespace MovingThreshold
noncomputable section

def mass (k : ℕ) := topTerm k / exp k
def excess (k : ℕ) := 1/2 - cdf k k / exp k

lemma excess_vanish : Tendsto excess atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    filter_upwards with k
    apply hl.trans_le
    unfold excess
    rw [sub_nonneg,div_le_iff₀ (exp_pos _)]
    linarith [(paired_bound k 1).1]
  intro u hu
  obtain ⟨K,hK⟩ := exists_nat_gt (1 / u)
  have hKu := (div_lt_iff₀ hu).mp hK
  have hk : (0:ℝ) < K := lt_trans (by positivity) hK
  have hv : Tendsto (fun k => (K:ℝ)^2 * (topTerm k / exp k)) atTop (𝓝 0) := by
    simpa using topTerm_vanish.const_mul ((K:ℝ)^2)
  filter_upwards [hv.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with k h
  have he := mul_lt_mul_of_pos_right h (exp_pos k)
  rw [mul_assoc,div_mul_cancel₀ _ (exp_pos k).ne'] at he
  apply (mul_lt_mul_iff_right₀ hk).mp
  unfold excess
  apply lt_trans _ hKu
  rw [mul_sub, ← mul_div_assoc _ (cdf k k) _, sub_lt_comm, lt_div_iff₀ (exp_pos k)]
  linarith only [(paired_bound k K).2,he,exp_pos (k:ℝ)]

end
end MovingThreshold

namespace MovingThreshold
noncomputable section

def kernel (k : ℕ) (x : ℝ) : ℝ := (1+x/k)^k * exp (-x)

def approxK (k : ℕ) (b x : ℝ) : ℝ :=
  1 - x^2/(2*k) + (x^3/3 + x^4/8 + b*x/k) / (k:ℝ)^2

def remainderK (k : ℕ) (b x : ℝ) : ℝ :=
  x^3 + 5*x^4/6 + x^5/8 + b * (1+(x+x^2)/k)

lemma kernel_pos {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) : 0 < kernel k x := by
  unfold kernel
  positivity

lemma kernel_deriv {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (kernel k) (-x * kernel k x / (k + x)) x := by
  have h : HasDerivAt (fun y : ℝ => 1+y/k) (1/k) x :=
    ((hasDerivAt_id' x).div_const (k:ℝ)).const_add 1
  have he : HasDerivAt (fun y : ℝ => exp (-y)) (exp (-x) * -1) x :=
    (hasDerivAt_id' x).neg.exp
  refine ((h.pow k).mul he).congr_deriv ?_
  simp only [kernel,Pi.pow_apply]
  nth_rw 1 [show (1+x/(k:ℝ))^k = (1+x/k)^(k-1) * (1+x/k) by
    rw [← pow_succ,Nat.sub_add_cancel hk]]
  rw [show (1+x/(k:ℝ))^k = (1+x/k)^(k-1) * (1+x/k) by
    rw [← pow_succ,Nat.sub_add_cancel hk]]
  field_simp
  ring

lemma approx_deriv (k : ℕ) (b x : ℝ) :
    HasDerivAt (approxK k b)
      (-(x/k) + (x^2 + x^3/2 + b/k) / (k:ℝ)^2) x := by
  have h := hasDerivAt_id' x
  refine ((((h.pow 2).div_const (2 * (k:ℝ))).const_sub 1).add
    (((((h.pow 3).div_const 3).add ((h.pow 4).div_const 8)).add
    ((h.const_mul b).div_const k)).div_const ((k:ℝ)^2))).congr_deriv ?_
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

set_option maxHeartbeats 800000 in
lemma relative_deriv {k : ℕ} (hk : 0 < k) (b : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun t => approxK k b t / kernel k t)
      (remainderK k b x / ((k:ℝ)^2 * (k+x) * kernel k x)) x := by
  have hp := kernel_pos hk hx
  refine ((approx_deriv k b x).div (kernel_deriv hk hx) hp.ne').congr_deriv ?_
  unfold remainderK approxK
  field_simp
  ring

lemma kernel_bounds {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    approxK k (-3) x ≤ kernel k x ∧ kernel k x ≤ approxK k 0 x := by
  have hc (b : ℝ) : ContinuousOn (fun t => approxK k b t / kernel k t) (Set.Icc 0 1) :=
    fun t ht => (relative_deriv hk b ht.1).continuousAt.continuousWithinAt
  have hd (b : ℝ) (t : ℝ) (ht : t ∈ interior (Set.Icc (0:ℝ) 1)) :=
    (relative_deriv hk b (interior_subset ht).1).hasDerivWithinAt
      (s := interior (Set.Icc (0:ℝ) 1))
  have h1 : AntitoneOn (fun t => approxK k (-3) t / kernel k t) (Set.Icc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (hc _) (hd _)
    intro t ht
    obtain ⟨ht0,ht1⟩ := interior_subset ht
    have hp := kernel_pos hk ht0
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    unfold remainderK
    have h (n : ℕ) := pow_le_one₀ ht0 ht1 (n := n)
    linarith only [h 2,h 3,h 4,h 5,show 0 ≤ (t+t^2)/(k:ℝ) by positivity]
  have h2 : MonotoneOn (fun t => approxK k 0 t / kernel k t) (Set.Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (hc _) (hd _)
    intro t ht
    have ht0 := (interior_subset ht).1
    have hp := kernel_pos hk ht0
    unfold remainderK
    positivity
  have ha := h1 (Set.left_mem_Icc.mpr zero_le_one) hx hx.1
  have hb := h2 (Set.left_mem_Icc.mpr zero_le_one) hx hx.1
  have hz (b : ℝ) : approxK k b 0 / kernel k 0 = 1 := by simp [approxK,kernel]
  dsimp only at ha hb
  rw [hz,div_le_iff₀ (kernel_pos hk hx.1),one_mul] at ha
  rw [hz,le_div_iff₀ (kernel_pos hk hx.1),one_mul] at hb
  exact ⟨ha,hb⟩

end
end MovingThreshold

namespace MovingThreshold
noncomputable section
open MeasureTheory

def kernelInt (k : ℕ) : ℝ := ∫ x in (0:ℝ)..1, kernel k x

lemma int_approx (k : ℕ) (b : ℝ) :
    (∫ x in (0:ℝ)..1, approxK k b x) =
      1 - 1/(6*k) + (13/120 + b/(2*k)) / (k:ℝ)^2 := by
  unfold approxK
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only [intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_div,integral_pow, intervalIntegral.integral_const]
  rw [intervalIntegral.integral_const_mul b (fun x : ℝ => x),integral_id]
  norm_num
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma int_limit : Tendsto (fun k : ℕ => (k:ℝ)^2 * (kernelInt k - 1 + 1/(6*k)))
    atTop (𝓝 (13/120)) := by
  have hh (b : ℝ) : Tendsto (fun k : ℕ => (k:ℝ)^2 *
      ((∫ x in (0:ℝ)..1, approxK k b x) - 1 + 1/(6*k))) atTop (𝓝 (13/120)) := by
    have ht : Tendsto (fun k : ℕ => b / (2*k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    rw [← add_zero (13/120 : ℝ)]
    apply (ht.const_add _).congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [int_approx]
    field_simp
    ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hh (-3)) (hh 0)
  all_goals
    filter_upwards [eventually_gt_atTop 0] with k hk
    unfold kernelInt
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply add_le_add (sub_le_sub ?_ le_rfl) le_rfl
    apply intervalIntegral.integral_mono_on zero_le_one
    · apply Continuous.intervalIntegrable; first | unfold kernel; fun_prop | unfold approxK; fun_prop
    · apply Continuous.intervalIntegrable; first | unfold kernel; fun_prop | unfold approxK; fun_prop
    intro x hx
    first | exact (kernel_bounds hk hx).1 | exact (kernel_bounds hk hx).2

lemma point_limit : Tendsto (fun k : ℕ => (k:ℝ)^2 * (kernel k 1 - 1 + 1/(2*k)))
    atTop (𝓝 (11/24)) := by
  have hh (b : ℝ) : Tendsto (fun k : ℕ => (k:ℝ)^2 *
      (approxK k b 1 - 1 + 1/(2*k))) atTop (𝓝 (11/24)) := by
    have ht : Tendsto (fun k : ℕ => b / k) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat b
    rw [← add_zero (11/24 : ℝ)]
    apply (ht.const_add _).congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    unfold approxK
    field_simp
    ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hh (-3)) (hh 0)
  all_goals
    filter_upwards [eventually_gt_atTop 0] with k hk
    have h := kernel_bounds hk (x := 1) ⟨zero_le_one,le_rfl⟩
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    linarith only [h.1,h.2]

def partialExp (k : ℕ) (x : ℝ) := ∑ i ∈ range k, x^i / i.factorial

lemma partial_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (partialExp (k+1)) (partialExp k x) x := by
  induction k with
  | zero => unfold partialExp; simpa using hasDerivAt_const x (1:ℝ)
  | succ k ih =>
    have hs (n : ℕ) : partialExp (n+1) =
        fun x => partialExp n x + x^n / n.factorial := by
      ext x
      exact sum_range_succ _ _
    rw [hs (k+1)]
    nth_rw 1 [show partialExp (k+1) x = partialExp k x + x^k / k.factorial by rw [hs k]]
    refine (ih.add ((hasDerivAt_pow (k+1) x).div_const ((k+1).factorial:ℝ))).congr_deriv ?_
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.add_sub_cancel]
    field_simp

lemma kernel_transport (k : ℕ) (hk : 0 < k) :
    excess (k+1) - excess k = mass k * (kernelInt k - 1) := by
  let f (x : ℝ) := exp (-(k+x)) * partialExp (k+1) (k+x)
  have hf (x : ℝ) : HasDerivAt f (-mass k * kernel k x) x := by
    have hd := (hasDerivAt_id' x).const_add (k:ℝ)
    refine (hd.neg.exp.mul ((partial_deriv k (k+x)).comp x hd)).congr_deriv ?_
    have hs : partialExp (k+1) (k+x) = partialExp k (k+x) + (k+x)^k / k.factorial :=
      sum_range_succ _ _
    simp only [Function.comp_apply,Pi.neg_apply,hs,mass,topTerm,kernel,exp_neg,exp_add]
    rw [show 1 + x/(k:ℝ) = (k+x)/k by field_simp,div_pow]
    field_simp
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := f) (f' := fun x => -mass k * kernel k x) (a := 0) (b := 1)
    (fun x _ => hf x) (by apply Continuous.intervalIntegrable; unfold kernel; fun_prop)
  rw [intervalIntegral.integral_const_mul,show f 1 = cdf (k+1) (k+1) / exp (k+1:ℝ) by
    unfold f; rw [exp_neg]; simp [cdf,partialExp,pois,div_eq_mul_inv,mul_comm],
    show f 0 = (cdf k k + topTerm k) / exp k by
      simp [f,cdf,partialExp,pois,topTerm,sum_range_succ,exp_neg,div_eq_mul_inv,mul_comm]] at he
  unfold excess
  rw [Nat.cast_add_one]
  unfold kernelInt
  unfold mass at he ⊢
  rw [add_div] at he
  linarith only [he]

end
end MovingThreshold

namespace MovingThreshold
noncomputable section

lemma tail_neg {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (hs : ∀ᶠ n in atTop, f (n+1) < f n) : ∀ᶠ n in atTop, 0 < f n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  filter_upwards [eventually_ge_atTop N] with n hn
  apply lt_of_le_of_lt _ (hN n hn)
  apply le_of_tendsto hf
  filter_upwards [eventually_ge_atTop (n+1)] with m hm
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact le_trans (hN m (by omega)).le ih

lemma tail_ratio {f b r : ℕ → ℝ} {x y : ℝ}
    (hf : Tendsto f atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (hp : ∀ᶠ k in atTop, 0 < b k ∧ 0 < r k)
    (hx : Tendsto (fun k => (f (k+1)-f k) / r k) atTop (𝓝 x))
    (hy : Tendsto (fun k => (b (k+1)-b k) / r k) atTop (𝓝 y)) (hneg : y < 0) :
    Tendsto (fun k => f k / b k) atTop (𝓝 (x/y)) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    have h := hx.eventually_lt (hy.const_mul l) ((lt_div_iff_of_neg hneg).mp hl)
    have ht : Tendsto (fun k => f k - l*b k) atTop (𝓝 0) := by
      simpa using hf.sub (hb.const_mul l)
    have hs : ∀ᶠ k in atTop, f (k+1)-l*b (k+1) < f k - l*b k := by
      filter_upwards [hp,h] with k h1 h2
      rw [← mul_div_assoc,div_lt_div_iff_of_pos_right h1.2] at h2
      linarith only [h2]
    filter_upwards [tail_neg ht hs,hp] with k h1 h2
    exact (lt_div_iff₀ h2.1).mpr (sub_pos.mp h1)
  · intro l hl
    have h := (hy.const_mul l).eventually_lt hx ((div_lt_iff_of_neg hneg).mp hl)
    have ht : Tendsto (fun k => l*b k - f k) atTop (𝓝 0) := by
      simpa using (hb.const_mul l).sub hf
    have hs : ∀ᶠ k in atTop, l*b (k+1)-f (k+1) < l*b k - f k := by
      filter_upwards [hp,h] with k h1 h2
      rw [← mul_div_assoc,div_lt_div_iff_of_pos_right h1.2] at h2
      linarith only [h2]
    filter_upwards [tail_neg ht hs,hp] with k h1 h2
    exact (div_lt_iff₀ h2.1).mpr (sub_pos.mp h1)

lemma mass_step {k : ℕ} (hk : 0 < k) : mass (k+1) = mass k * kernel k 1 := by
  have h0 : 0 < topTerm k := by unfold topTerm; positivity
  unfold mass kernel
  rw [← term_ratio k hk, Nat.cast_add_one, exp_add, exp_neg]
  field_simp

-- 先求相邻两项之差的极限，再对消失的尾和取比，得到 Ramanujan 展开的第二项。
lemma ramanujan :
    Tendsto (fun k : ℕ => (excess k - mass k / 3) / (mass k / k)) atTop (𝓝 (4/135)) := by
  let r (k : ℕ) := mass k / (k:ℝ)^2
  have hp (k : ℕ) (hk : 0 < k) : 0 < mass k := by unfold mass topTerm; positivity
  have hm : Tendsto mass atTop (𝓝 0) := topTerm_vanish
  have hx : Tendsto (fun k => ((excess (k+1) - mass (k+1) / 3) -
      (excess k - mass k / 3)) / r k) atTop (𝓝 (-2/45)) := by
    rw [show (-2/45:ℝ) = 13/120 - 11/24 / 3 by norm_num]
    apply (int_limit.sub (point_limit.div_const 3)).congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    have := hp k hk
    rw [sub_sub_sub_comm,kernel_transport k hk,mass_step hk]
    unfold r
    field_simp
    ring
  have hy : Tendsto (fun k => (mass (k+1) / (↑(k+1:ℕ):ℝ) - mass k / k) / r k)
      atTop (𝓝 (-3/2)) := by
    have ht : Tendsto (fun k : ℕ => (k:ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hl := (point_limit.add_const (3/2)).div_atTop ht
    rw [show (-3/2:ℝ) = 0 - 3/2 by norm_num]
    apply (hl.sub_const (3/2)).congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    have := hp k hk
    rw [mass_step hk,Nat.cast_add_one]
    unfold r
    field_simp
    ring
  rw [show (4/135:ℝ) = (-2/45)/(-3/2) by norm_num]
  refine tail_ratio ?_ ?_ ?_ hx hy (by norm_num)
  · simpa using excess_vanish.sub (hm.div_const 3)
  · exact hm.div_atTop tendsto_natCast_atTop_atTop
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have := hp k hk
    unfold r
    constructor <;> positivity

end
end MovingThreshold

namespace MovingThreshold
noncomputable section

def coeff (k : ℕ) (f : ℂ → ℂ) : ℂ := iteratedDeriv k f 0 / k.factorial
def prefixSum (k : ℕ) (f : ℂ → ℂ) : ℂ := ∑ i ∈ range (k+1), coeff i f
-- 这里减去次数不超过 k 的系数之和。对 gen 取实部并乘 2 即得固定阈值的和。
def proj (k : ℕ) (f : ℂ → ℂ) : ℂ := f 1 / 2 - prefixSum k f

variable {f g : ℂ → ℂ}

lemma coeff_add (k : ℕ) (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    coeff k (fun z => f z + g z) = coeff k f + coeff k g := by
  unfold coeff
  rw [iteratedDeriv_fun_add (hf.contDiff.contDiffAt) (hg.contDiff.contDiffAt),add_div]

lemma coeff_sub (k : ℕ) (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    coeff k (fun z => f z - g z) = coeff k f - coeff k g := by
  unfold coeff
  rw [iteratedDeriv_fun_sub hf.contDiff.contDiffAt hg.contDiff.contDiffAt,sub_div]

lemma coeff_const_mul (k : ℕ) (c : ℂ) (f : ℂ → ℂ) :
    coeff k (fun z => c * f z) = c * coeff k f := by
  unfold coeff
  rw [iteratedDeriv_const_mul_field, mul_div_assoc]

lemma coeff_mul_z (k : ℕ) (hf : Differentiable ℂ f) :
    coeff (k+1) (fun z => z * f z) = coeff k f := by
  unfold coeff
  rw [iteratedDeriv_fun_mul (show ContDiffAt ℂ (k+1 : ℕ) (fun z : ℂ => z) 0 from contDiffAt_id) hf.contDiff.contDiffAt,
    sum_eq_single_of_mem 1 (by simp)]
  · simp only [iteratedDeriv_fun_id_zero, if_true, Nat.choose_one_right, Nat.add_sub_cancel,
      Nat.factorial_succ, Nat.cast_mul, mul_one]
    rw [mul_div_mul_left _ _ (by exact_mod_cast (Nat.succ_ne_zero k))]
  · intro i _ hi
    simp [iteratedDeriv_fun_id_zero,hi]

lemma proj_add (k : ℕ) (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    proj k (fun z => f z + g z) = proj k f + proj k g := by
  unfold proj prefixSum
  simp_rw [coeff_add _ hf hg,sum_add_distrib]
  ring

lemma proj_sub (k : ℕ) (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    proj k (fun z => f z - g z) = proj k f - proj k g := by
  unfold proj prefixSum
  simp_rw [coeff_sub _ hf hg,sum_sub_distrib]
  ring

lemma proj_const (k : ℕ) (c : ℂ) (f : ℂ → ℂ) :
    proj k (fun z => c * f z) = c * proj k f := by
  unfold proj prefixSum
  simp_rw [coeff_const_mul, ← mul_sum]
  ring

lemma coeff_delta (k : ℕ) (hf : Differentiable ℂ f) :
    coeff (k+1) (fun z => (z-1) * f z) = coeff k f - coeff (k+1) f := by
  simp only [sub_mul,one_mul]
  rw [coeff_sub _ (by fun_prop) hf, coeff_mul_z _ hf]

lemma proj_delta (k : ℕ) (hf : Differentiable ℂ f) :
    proj k (fun z => (z-1) * f z) = coeff k f := by
  induction k with
  | zero => simp [proj,prefixSum,coeff]
  | succ k ih =>
    unfold proj prefixSum at *
    rw [sum_range_succ, coeff_delta _ hf]
    linear_combination ih

def geom (k : ℕ) (z : ℂ) : ℂ := ∑ i ∈ range (k+1), z^i

lemma geom_diff (k : ℕ) : Differentiable ℂ (geom k) := by unfold geom; fun_prop

lemma prefix_geom (k : ℕ) (hf : Differentiable ℂ f) :
    coeff k (fun z => geom k z * f z) = prefixSum k f := by
  induction k with
  | zero => simp [geom,prefixSum]
  | succ k ih =>
    have he : (fun z => geom (k+1) z * f z) =
        fun z => z * (geom k z * f z) + f z := by
      ext z
      unfold geom
      rw [sum_range_succ']
      simp only [pow_succ, ← sum_mul,pow_zero]
      ring
    have hd : Differentiable ℂ (fun z => geom k z * f z) := (geom_diff k).mul hf
    rw [he,coeff_add _ (by fun_prop) hf,coeff_mul_z _ hd,ih]
    unfold prefixSum
    rw [sum_range_succ _ (k+1)]

lemma prefix_bound (k : ℕ) (hf : Differentiable ℂ f) {C : ℝ}
    (hc : ∀ z : ℂ, ‖z‖ = 1 → ‖geom k z * f z‖ ≤ C) : ‖prefixSum k f‖ ≤ C := by
  rw [← prefix_geom k hf,coeff,norm_div]
  have hd : Differentiable ℂ (fun z => geom k z * f z) := (geom_diff k).mul hf
  have ha := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) k
    (by norm_num : (0:ℝ)<1) hd.diffContOnCl
    (fun z hz => hc z (by simpa [Metric.mem_sphere] using hz))
  rw [Complex.norm_natCast, div_le_iff₀ (by positivity),mul_comm]
  simpa using ha

def gen (g : ℕ → ℕ) (x : ℕ) (z : ℂ) : ℂ := ∑ n ∈ Icc 2 x, (n:ℂ)⁻¹ * z^(g n)

lemma gen_diff (g : ℕ → ℕ) (x : ℕ) : Differentiable ℂ (gen g x) := by
  unfold gen
  fun_prop

lemma proj_gen (k : ℕ) (g : ℕ → ℕ) (t : ℝ) :
    proj k (gen g (cutoff t)) = (fixed g k t : ℂ) / 2 := by
  have hc (i : ℕ) : coeff i (gen g (cutoff t)) =
      ∑ n ∈ Icc 2 (cutoff t), if i = g n then (n:ℂ)⁻¹ else 0 := by
    unfold coeff gen
    rw [iteratedDeriv_fun_sum (by intros; fun_prop),Finset.sum_div]
    apply sum_congr rfl
    intro n _
    rw [iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero]
    split
    next he => rw [he,mul_div_cancel_right₀ _ (by exact_mod_cast Nat.factorial_ne_zero (g n))]
    next => simp
  unfold proj prefixSum
  simp_rw [hc]
  rw [sum_comm]
  unfold gen fixed
  push_cast
  rw [Finset.sum_div,Finset.sum_div,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro n _
  simp only [one_pow,mul_one, sum_ite_eq',mem_range,Nat.lt_succ_iff]
  split <;> norm_num
  ring

end
end MovingThreshold

namespace MovingThreshold
noncomputable section

def basis (k j : ℕ) (z : ℂ) : ℂ := (z-1)^j * Complex.exp (k*z)

lemma basis_diff (k j : ℕ) : Differentiable ℂ (basis k j) := by
  unfold basis
  fun_prop

lemma coeff_basis (k n : ℕ) :
    coeff n (basis k 0) = (pois k n : ℂ) := by
  unfold coeff basis pois
  simp only [pow_zero,one_mul,iteratedDeriv_cexp_const_mul,mul_zero,Complex.exp_zero,mul_one]
  push_cast
  rfl

lemma proj_basis (k : ℕ) :
    proj k (basis k 0) = (exp k : ℂ) * (excess k : ℂ) - (topTerm k : ℂ) := by
  unfold proj prefixSum
  simp_rw [coeff_basis]
  rw [sum_range_succ]
  have h1 : basis k 0 1 = (exp k : ℂ) := by simp [basis, Complex.ofReal_exp]
  rw [h1,excess]
  have hc : ∑ i ∈ range k, (pois k i : ℂ) = (cdf k k : ℂ) := by simp [cdf]
  rw [hc,show pois k k = topTerm k from rfl]
  push_cast
  have he : Complex.exp (k : ℂ) ≠ 0 := Complex.exp_ne_zero _
  field_simp
  ring

lemma proj_next (k j : ℕ) : proj k (basis k (j+1)) = coeff k (basis k j) := by
  convert proj_delta k (basis_diff k j) using 2
  ext z
  unfold basis
  rw [pow_succ']
  ring

lemma coeff_next (k i j : ℕ) :
    coeff (i+1) (basis k (j+1)) = coeff i (basis k j) - coeff (i+1) (basis k j) := by
  convert coeff_delta i (basis_diff k j) using 2
  ext z
  unfold basis
  rw [pow_succ']
  ring

lemma proj_values (k : ℕ) (hk : 3 ≤ k) :
    proj k (basis k 1) = (topTerm k : ℂ) ∧ proj k (basis k 2) = 0 ∧
    proj k (basis k 3) = -(topTerm k : ℂ) / k ∧
    proj k (basis k 4) = 2 * (topTerm k : ℂ) / (k : ℂ)^2 := by
  obtain ⟨n,rfl⟩ : ∃ n, k = n+3 := ⟨k-3,by omega⟩
  have h0 : (0 : ℝ) < (n+3 : ℕ) := by positivity
  have h1 : pois (n+3) (n+2) = topTerm (n+3) := by
    have h := pois_succ (n+3) (n+2)
    rw [← Nat.cast_add_one] at h
    exact (mul_left_cancel₀ h0.ne' h).symm
  have h2 : pois (n+3) (n+1) = (n+2 : ℕ) * topTerm (n+3) / (n+3 : ℕ) := by
    rw [eq_div_iff h0.ne',mul_comm]
    have h := pois_succ (n+3) (n+1)
    rw [← Nat.cast_add_one,h1] at h
    exact h.symm
  have h3 : pois (n+3) n = (n+1 : ℕ) * pois (n+3) (n+1) / (n+3 : ℕ) := by
    rw [eq_div_iff h0.ne',mul_comm]
    have h := pois_succ (n+3) n
    rw [← Nat.cast_add_one] at h
    exact h.symm
  have h4 : pois (n+3) (n+3) = topTerm (n+3) := rfl
  have hs : (n:ℂ) + 3 ≠ 0 := by exact_mod_cast (show n+3 ≠ 0 by omega)
  rw [proj_next _ 0,proj_next _ 1,proj_next _ 2,proj_next _ 3]
  simp only [coeff_next,coeff_basis,h4,h3,h2,h1]
  push_cast
  constructor
  · trivial
  constructor
  · ring
  constructor <;> field_simp <;> ring

def model (k : ℕ) (u a b d w : ℝ) (z : ℂ) : ℂ :=
  (exp u : ℂ) * (basis k 0 z + (a:ℂ) * basis k 1 z +
    (Complex.ofReal (a^2/2-b) : ℂ) * basis k 2 z +
    (Complex.ofReal (a^3/6-b*a + 4/135-d) : ℂ) * basis k 3 z + (w:ℂ) * basis k 4 z)

lemma model_diff (k : ℕ) (u a b d w : ℝ) : Differentiable ℂ (model k u a b d w) := by
  unfold model basis
  fun_prop

lemma model_proj (k : ℕ) (hk : 3 ≤ k) (u a b d w : ℝ) :
    proj k (model k u a b d w) = Complex.ofReal (exp u *
      (exp k * excess k - topTerm k + a * topTerm k -
        (a^3/6 - b*a + 4/135 - d) * topTerm k/k + 2*w*topTerm k/(k:ℝ)^2)) := by
  obtain ⟨h1,h2,h3,h4⟩ := proj_values k hk
  unfold model
  rw [proj_const,proj_add,proj_add,proj_add,proj_add,proj_const,proj_const,proj_const,
    proj_const,proj_basis,h1,h2,h3,h4]
  · push_cast; ring
  all_goals unfold basis; fun_prop

end
end MovingThreshold

namespace MovingThreshold
noncomputable section

lemma damped {k : ℝ} (hk : 0 < k) {z : ℂ} (hz : ‖z‖ = 1) :
    exp (k*z.re) * ‖z-1‖^4 ≤ 8 * (exp k/k^2) := by
  let t := k * (1-z.re)
  have h : 0 ≤ t := mul_nonneg hk.le (sub_nonneg.mpr (z.re_le_norm.trans_eq hz))
  have hb := pow_div_factorial_le_exp t h 2
  norm_num [Nat.factorial] at hb
  rw [show ‖z-1‖^4 = (‖z-1‖^2)^2 by ring,Complex.norm_sub_one_sq_eq_of_norm_eq_one hz]
  have he := mul_le_mul_of_nonneg_left hb (exp_pos (k*z.re)).le
  rw [← exp_add, show k*z.re+t=k by unfold t; ring] at he
  unfold t at he
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [he]

lemma geom_le (k : ℕ) {z : ℂ} (hz : ‖z‖ = 1) : ‖geom k z‖ ≤ (k:ℝ)+1 := by
  unfold geom
  apply (norm_sum_le _ _).trans
  simp [norm_pow,hz]

lemma geom_mul_le (k : ℕ) {z : ℂ} (hz : ‖z‖ = 1) : ‖geom k z‖ * ‖z-1‖ ≤ 2 := by
  unfold geom
  rw [← norm_mul,geom_sum_mul]
  exact (norm_sub_le _ _).trans (by simp [norm_pow,hz]; norm_num)

def errorSize (k : ℕ) (z : ℂ) := exp k / (k:ℝ)^3 + exp (k*z.re) * ‖z-1‖^5

lemma proj_bound {k : ℕ} (hk : 0 < k) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {C : ℝ} (hC : 0 ≤ C) (he : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ C * errorSize k z) :
    ‖proj k f‖ ≤ 19*C*(exp k/(k:ℝ)^2) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hw : exp k / (k:ℝ)^3 ≤ exp k / (k:ℝ)^2 :=
    div_le_div_of_nonneg_left (exp_pos _).le (by positivity) (pow_le_pow_right₀ hk' (by decide))
  have h1 : ‖f 1 / 2‖ ≤ C * (exp k / (k:ℝ)^2) := by
    have h := he 1 norm_one
    simp only [errorSize,sub_self,norm_zero,zero_pow (by decide : 5 ≠ 0),mul_zero,add_zero] at h
    rw [norm_div,Complex.norm_ofNat]
    linarith only [h,norm_nonneg (f 1),mul_le_mul_of_nonneg_left hw hC]
  have h2 : ‖prefixSum k f‖ ≤ 18*C*(exp k / (k:ℝ)^2) := by
    apply prefix_bound k hf
    intro z hz
    rw [norm_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (he z hz) (norm_nonneg _))
    have ha : ‖geom k z‖ * (exp k/(k:ℝ)^3) ≤ 2*(exp k/(k:ℝ)^2) := by
      have hh : ‖geom k z‖ ≤ 2*(k:ℝ) := by linarith [geom_le k hz]
      apply le_trans (mul_le_mul_of_nonneg_right hh (by positivity))
      exact le_of_eq (by field_simp)
    have hb := mul_le_mul (geom_mul_le k hz) (damped (show (0:ℝ)<k by positivity) hz)
      (by positivity) (by norm_num)
    unfold errorSize
    linarith only [mul_le_mul_of_nonneg_left ha hC,mul_le_mul_of_nonneg_left hb hC]
  exact (norm_sub_le _ _).trans (by linarith only [h1,h2])

lemma error_small (c : ℝ) :
    Tendsto (fun k : ℕ => (exp k / (k:ℝ)^2) / subamp c k) atTop (𝓝 0) := by
  have h := (Stirling.tendsto_stirlingSeq_sqrt_pi.mul_const (√2 / (2 * exp (-c)))).div_atTop
    (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  change Stirling.stirlingSeq k * (√2 / (2 * exp (-c))) / √(k:ℝ) = _
  rw [Stirling.stirlingSeq,sqrt_mul (by norm_num),div_pow,← exp_nat_mul,mul_one]
  unfold subamp amp topTerm
  have h0 : 0 < (k:ℝ) := by positivity
  field_simp
  rw [sq_sqrt h0.le]

-- 在单位圆上需要的生成函数估计。四次系数只须在紧区间上连续。
def CircleEstimate (m : Bool) (g : ℕ → ℕ) : Prop :=
  ∀ c : ℝ, ∃ (C : ℝ) (w : ℝ → ℝ), 0 ≤ C ∧ Continuous w ∧
    ∀ᶠ k : ℕ in atTop, ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 →
      ‖gen g (cutoff (k-c+u)) z -
        model k (u-c) (shift m-c+u) (linCoef m) (constCoef m) (w u) z‖ ≤ C * errorSize k z

end
end MovingThreshold

namespace MovingThreshold
noncomputable section

def predicted (c a b d w : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  2 * (exp (u-c) * (exp k * excess k - topTerm k + (a+u) * topTerm k -
    ((a+u)^3/6 - b*(a+u) + 4/135 - d) * topTerm k/k + 2*w*topTerm k/(k:ℝ)^2))

lemma predicted_expansion (c a b d : ℝ) {w : ℝ → ℝ} (hw : Continuous w) :
    Expansion (amp c) (subamp c) (fun k u => predicted c a b d (w u) k u)
      (lead a) (cubic b d a) := by
  intro k u v hk _ hv
  have ht : Tendsto (fun i => 2*w (u i)/(k i:ℝ)) atTop (𝓝 0) :=
    ((hw.continuousAt.tendsto.comp hv).const_mul 2).div_atTop
      (tendsto_natCast_atTop_atTop.comp hk)
  have hf : Continuous (fun x : ℝ => (a+x)^3/6 - b*(a+x) + 4/135 - d) := by fun_prop
  have hl := (Real.continuous_exp.continuousAt.tendsto.comp hv).mul (((ramanujan.comp hk).sub (hf.continuousAt.tendsto.comp hv)).add ht)
  rw [show cubic b d a v = exp v * (4/135 - ((a+v)^3/6 - b*(a+v) + 4/135 - d) + 0) by unfold cubic; ring]
  apply hl.congr'
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with i hi
  simp only [Function.comp_apply, predicted,lead,amp,subamp,mass,exp_sub,exp_neg]
  have hp : 0 < topTerm (k i) := by unfold topTerm; positivity
  field_simp
  ring

lemma fixed_approx {k : ℕ} (hk : 3 ≤ k) {g : ℕ → ℕ} (c u a b d w : ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (he : ∀ z : ℂ, ‖z‖ = 1 →
      ‖gen g (cutoff (k-c+u)) z - model k (u-c) (a+u) b d w z‖ ≤ C * errorSize k z) :
    |block g c k u - predicted c a b d w k u| ≤ 38*C*(exp k/(k:ℝ)^2) := by
  have h := proj_bound (k := k) (by omega)
    ((gen_diff g (cutoff (k-c+u))).sub (model_diff k (u-c) (a+u) b d w)) hC he
  change ‖proj k (fun z => gen g (cutoff (k-c+u)) z - model k (u-c) (a+u) b d w z)‖ ≤ _ at h
  rw [proj_sub _ (gen_diff _ _) (model_diff _ _ _ _ _ _),proj_gen,model_proj _ hk] at h
  let p := predicted c a b d w k u
  have heq : ‖(fixed g k (k-c+u):ℂ) / 2 - (p:ℂ)/2‖ =
      |block g c k u - p| / 2 := by
    rw [← sub_div,← Complex.ofReal_sub,norm_div,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_ofNat]
    rfl
  have hp : (p:ℂ) / 2 = Complex.ofReal (exp (u-c) * (exp k * excess k - topTerm k +
      (a+u) * topTerm k - ((a+u)^3/6 - b*(a+u) + 4/135 - d) * topTerm k/k +
      2*w*topTerm k/(k:ℝ)^2)) := by
    unfold p predicted
    rw [Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  rw [← hp,heq] at h
  change |block g c k u - p| ≤ _
  linarith only [h]

lemma central_of_circle {m : Bool} {g : ℕ → ℕ} (h : CircleEstimate m g) : Central m g := by
  intro c
  obtain ⟨C,w,hC,hw,he⟩ := h c
  let a := shift m - c
  let b := linCoef m
  let d := constCoef m
  refine ⟨amp c,subamp c,b,d,scales c,moment_bounds m,?_⟩
  intro k u v hk hu hv
  have ht := predicted_expansion c a b d hw k u v hk hu hv
  have hs : Tendsto (fun i => (block g c (k i) (u i) -
      predicted c a b d (w (u i)) (k i) (u i)) / subamp c (k i)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hg : Tendsto (fun i => 38*C*((exp (k i) / (k i:ℝ)^2) / subamp c (k i)))
        atTop (𝓝 0) := by simpa using ((error_small c).comp hk).const_mul (38*C)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
      (.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [hk.eventually he,hk.eventually (eventually_ge_atTop 3),
      hk.eventually ((scales c).grow.eventually (eventually_gt_atTop 0))] with i h1 h2 h3
    rw [Function.comp_apply,abs_div,abs_of_pos h3,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (fixed_approx h2 c (u i) a b d (w (u i)) hC (h1 _ (hu i))) h3.le
  change Tendsto _ atTop (𝓝 (cubic b d a v))
  rw [← zero_add (cubic b d a v)]
  apply (hs.add ht).congr
  intro i
  rw [← add_div,sub_add_sub_cancel]

theorem reduce_to_circle (hω : CircleEstimate false ArithmeticFunction.cardDistinctFactors)
    (hΩ : CircleEstimate true ArithmeticFunction.cardFactors) :
    type_of% @OMA.S_mo_497052.main :=
  reduce_to_fixed (central_of_circle hω) (central_of_circle hΩ)

end
end MovingThreshold

namespace MovingThreshold
noncomputable section
open ArithmeticFunction (vonMangoldt vonMangoldt_sum vonMangoldt_nonneg)

lemma divisor_grid {R : Type} [AddCommMonoid R] (N : ℕ) (F : ℕ → ℕ → R) :
    (∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, F d (n/d)) =
    ∑ d ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N/d), F d m := by
  rw [Finset.sum_sigma',Finset.sum_sigma']
  refine sum_nbij' (fun x => ⟨x.2,x.1/x.2⟩) (fun x => ⟨x.2*x.1,x.1⟩) ?_ ?_ ?_ ?_
    (fun _ _ => rfl)
  · rintro ⟨n,d⟩ h
    simp only [mem_sigma,mem_Ioc,Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hn,hN⟩,hd,-⟩ := h
    have hd0 := Nat.pos_of_dvd_of_pos hd hn
    have hdn := Nat.le_of_dvd hn hd
    exact ⟨⟨hd0,hdn.trans hN⟩, Nat.div_pos hdn hd0,
      (Nat.le_div_iff_mul_le hd0).mpr (by rw [Nat.div_mul_cancel hd]; exact hN)⟩
  · rintro ⟨d,m⟩ h
    simp only [mem_sigma,mem_Ioc,Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hd,-⟩,hm,hN⟩ := h
    exact ⟨⟨by positivity,(Nat.le_div_iff_mul_le hd).mp hN⟩,dvd_mul_left _ _,by positivity⟩
  · rintro ⟨n,d⟩ h
    have hd := Nat.dvd_of_mem_divisors (mem_sigma.mp h).2
    simp only [Nat.div_mul_cancel hd]
  · rintro ⟨d,m⟩ h
    have hd := (mem_Ioc.mp (mem_sigma.mp h).1).1
    simp only [Nat.mul_div_cancel _ hd]

lemma grid_swap {R : Type} [AddCommMonoid R] (N : ℕ) (F : ℕ → ℕ → R) :
    (∑ d ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N/d), F d m) =
    ∑ m ∈ Ioc 0 N, ∑ d ∈ Ioc 0 (N/m), F d m := by
  have h {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : b ≤ N/a) :
      (0 < b ∧ b ≤ N) ∧ 0 < a ∧ a ≤ N/b := by
    refine ⟨⟨hb,hab.trans (Nat.div_le_self ..)⟩,ha,?_⟩
    rw [Nat.le_div_iff_mul_le hb,mul_comm]
    exact (Nat.le_div_iff_mul_le ha).mp hab
  rw [Finset.sum_sigma',Finset.sum_sigma']
  refine sum_nbij' (fun x => ⟨x.2,x.1⟩) (fun x => ⟨x.2,x.1⟩) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  all_goals
    rintro ⟨a,b⟩ hx
    simp only [mem_sigma,mem_Ioc] at hx ⊢
    exact h hx.1.1 hx.2.1 hx.2.2

lemma factorial_sum (N : ℕ) :
    log N.factorial = ∑ d ∈ Ioc 0 N, ((N/d : ℕ) : ℝ) * vonMangoldt d := by
  have he : ∏ n ∈ Ioc 0 N, n = N.factorial := by
    rw [show Ioc 0 N = Ico 1 (N+1) by ext; simp; omega, Finset.prod_Ico_id_eq_factorial]
  rw [← he,Nat.cast_prod,log_prod (by
    intro n hn; exact Nat.cast_ne_zero.mpr (mem_Ioc.mp hn).1.ne')]
  have h := divisor_grid N (fun d _ => vonMangoldt d)
  simpa only [vonMangoldt_sum,sum_const,Nat.card_Ioc,tsub_zero,nsmul_eq_mul] using h

def mertens (N : ℕ) : ℝ := ∑ d ∈ Ioc 0 N, vonMangoldt d / d

lemma mertens_bound (N : ℕ) (hN : 0 < N) :
    |mertens N - log N| ≤ log 4 + 4 := by
  have hp : (0:ℝ) < N := by positivity
  have hl : (N:ℝ) * log N - N ≤ log N.factorial := by
    linarith only [Stirling.le_log_factorial_stirling hN.ne',
      log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hN),
      log_nonneg (show (1:ℝ) ≤ 2*π by linarith [pi_gt_three])]
  have hu : log N.factorial ≤ (N:ℝ) * log N := by
    rw [← log_pow, ← Nat.cast_pow]
    exact log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow N)
  have h1 : log N.factorial ≤ (N:ℝ) * mertens N := by
    rw [factorial_sum,mertens,mul_sum]
    refine sum_le_sum fun d _ => ?_
    rw [← mul_div_assoc,mul_comm (N:ℝ),mul_div_assoc,mul_comm (vonMangoldt d)]
    exact mul_le_mul_of_nonneg_right Nat.cast_div_le vonMangoldt_nonneg
  have h2 : (N:ℝ) * mertens N ≤ log N.factorial + Chebyshev.psi N := by
    rw [factorial_sum,Chebyshev.psi,Nat.floor_natCast,← sum_add_distrib,mertens,mul_sum]
    refine sum_le_sum fun d hd => ?_
    have hd0 := (mem_Ioc.mp hd).1
    have he : (N:ℝ) / d < ((N/d : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ (by positivity)]
      exact_mod_cast (Nat.div_lt_iff_lt_mul hd0).mp (Nat.lt_succ_self (N/d))
    rw [← mul_div_assoc,mul_comm (N:ℝ),mul_div_assoc,mul_comm (vonMangoldt d)]
    linarith only [mul_le_mul_of_nonneg_right he.le (vonMangoldt_nonneg (n:=d))]
  rw [abs_le]
  constructor <;> apply (mul_le_mul_iff_right₀ hp).mp
  · linarith only [hl,h1,mul_nonneg hp.le (log_nonneg (by norm_num : (1:ℝ)≤4)),hp]
  · linarith only [h2,hu,Chebyshev.psi_le_const_mul_self hp.le]

end
end MovingThreshold

namespace MovingThreshold
noncomputable section
open ArithmeticFunction (vonMangoldt vonMangoldt_sum vonMangoldt_nonneg vonMangoldt_apply_pow)

def bad (n : ℕ) : ℝ := (if n.Prime then 0 else vonMangoldt n) / n
def totalBad := ∑' n, bad n

lemma bad_nn (n : ℕ) : 0 ≤ bad n := by
  unfold bad
  exact div_nonneg (by split; exact le_rfl; exact vonMangoldt_nonneg) n.cast_nonneg

lemma bad_sum : Summable bad := by
  have h := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)
  apply h.congr
  intro n
  have hz : (n : ZMod 1) = 0 := Subsingleton.elim _ _
  simp [bad,ArithmeticFunction.vonMangoldt.residueClass,hz]

lemma square_sum : Summable (fun n : ℕ => vonMangoldt n / (n:ℝ)^2) := by
  have hd : Function.Injective (fun n : ℕ => n^2) := by
    intro i j h
    exact (Nat.pow_left_injective (by decide : (2:ℕ)≠0)) h
  apply (bad_sum.comp_injective hd).congr
  intro n
  simp [bad,Nat.Prime.not_prime_pow, vonMangoldt_apply_pow]

def harmonicR (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, (n:ℝ)⁻¹

lemma harmonicR_nn (N : ℕ) : 0 ≤ harmonicR N := sum_nonneg (fun n _ => by positivity)

lemma harmonicR_mono : Monotone harmonicR := by
  intro n m h
  exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right h) (fun i _ _ => by positivity)

lemma harmonicR_le (N : ℕ) : harmonicR N ≤ 1 + log N := by
  have h := harmonic_le_one_add_log N
  rw [harmonicR,show Ioc 0 N = Icc 1 N by ext; simp; omega]
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using h

def penalty (m : ℕ) : ℝ := ∑ d ∈ m.divisors, vonMangoldt d / d
def squares := ∑' d : ℕ, vonMangoldt d / (d:ℝ)^2

lemma penalty_cost (N : ℕ) :
    ∑ m ∈ Ioc 0 N, penalty m * (m:ℝ)⁻¹ ≤ squares * harmonicR N := by
  calc
    _ = ∑ d ∈ Ioc 0 N, ∑ j ∈ Ioc 0 (N/d), (vonMangoldt d / (d:ℝ)^2) * (j:ℝ)⁻¹ := by
      rw [← divisor_grid N (fun d j => (vonMangoldt d / (d:ℝ)^2) * (j:ℝ)⁻¹)]
      apply sum_congr rfl
      intro m _
      rw [penalty,sum_mul]
      apply sum_congr rfl
      intro d hd
      have he : ((m:ℝ)) = (d:ℝ) * ((m/d:ℕ):ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).symm
      rw [he,mul_inv_rev]
      simp only [div_eq_mul_inv]
      ring
    _ ≤ ∑ d ∈ Ioc 0 N, (vonMangoldt d / (d:ℝ)^2) * harmonicR N := by
      apply sum_le_sum
      intro d _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (harmonicR_mono (Nat.div_le_self ..))
        (div_nonneg vonMangoldt_nonneg (sq_nonneg _))
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (square_sum.sum_le_tsum _ (fun _ _ => div_nonneg vonMangoldt_nonneg (sq_nonneg _)))
        (harmonicR_nn _)

def NewPrime (g : ℕ → ℕ) : Prop :=
  ∀ d m : ℕ, 0 < m → d.Prime → ¬ d ∣ m → g (d*m) = g m + 1

lemma new_distinct : NewPrime ArithmeticFunction.cardDistinctFactors := by
  intro d m _ hd h
  rw [ArithmeticFunction.cardDistinctFactors_mul (hd.coprime_iff_not_dvd.mpr h),
    ArithmeticFunction.cardDistinctFactors_apply_prime hd, add_comm]

lemma new_mult : NewPrime ArithmeticFunction.cardFactors := by
  intro d m hm hd _
  rw [ArithmeticFunction.cardFactors_mul hd.ne_zero hm.ne',
    ArithmeticFunction.cardFactors_apply_prime hd, add_comm]

def weight (g : ℕ → ℕ) (z : ℂ) (n : ℕ) := z^(g n) / (n:ℂ)

lemma weight_norm {z : ℂ} (hz : ‖z‖ = 1) (g : ℕ → ℕ) (n : ℕ) :
    ‖weight g z n‖ = (n:ℝ)⁻¹ := by simp [weight,norm_pow,hz]

lemma mangoldt_error {g : ℕ → ℕ} (hg : NewPrime g) {z : ℂ} (hz : ‖z‖ = 1)
    (m : ℕ) (hm : 0 < m) (d : ℕ) :
    ‖(vonMangoldt d : ℂ) * weight g z (d*m) - z * weight g z m * ((vonMangoldt d / (d:ℝ) : ℝ) : ℂ)‖ ≤
      2 * (m:ℝ)⁻¹ * (bad d + if d ∈ m.divisors then vonMangoldt d / d else 0) := by
  have hp : 0 ≤ vonMangoldt d / (d:ℝ) := div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
  by_cases h : d.Prime ∧ ¬ d ∣ m
  · rw [show (vonMangoldt d : ℂ) * weight g z (d*m) = z * weight g z m * ((vonMangoldt d / (d:ℝ) : ℝ) : ℂ) by
      unfold weight
      rw [hg d m hm h.1 h.2,pow_succ,Nat.cast_mul,Complex.ofReal_div,Complex.ofReal_natCast]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring,sub_self,norm_zero]
    exact mul_nonneg (by positivity) (add_nonneg (bad_nn _) (by split; exact hp; exact le_rfl))
  have he : vonMangoldt d / (d:ℝ) ≤ bad d + if d ∈ m.divisors then vonMangoldt d / d else 0 := by
    by_cases hd : d.Prime
    · have hdm : d ∈ m.divisors := Nat.mem_divisors.mpr
        ⟨by by_contra hh; exact h ⟨hd,hh⟩,hm.ne'⟩
      rw [if_pos hdm]
      exact le_add_of_nonneg_left (bad_nn _)
    · unfold bad
      rw [if_neg hd]
      exact le_add_of_nonneg_right (by split;exact hp;exact le_rfl)
  apply le_trans (norm_sub_le _ _) (le_trans _ (mul_le_mul_of_nonneg_left he (by positivity)))
  simp only [norm_mul,weight_norm hz,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (vonMangoldt_nonneg (n:=d)),abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) d)),hz,Nat.cast_mul,mul_inv_rev,
    div_eq_mul_inv]
  exact le_of_eq (by ring)

end
end MovingThreshold

namespace MovingThreshold
noncomputable section
open ArithmeticFunction (vonMangoldt vonMangoldt_sum vonMangoldt_nonneg)

lemma log_grid (t : ℝ) {m : ℕ} (hm : m ∈ Ioc 0 (cutoff t)) :
    |mertens (cutoff t / m) - (exp t - log m)| ≤ log 4 + 4 + log 2 := by
  obtain ⟨hm0,hm⟩ := mem_Ioc.mp hm
  have hp : 0 < (m:ℝ) := by positivity
  let d := cutoff t / m
  have hd : 1 ≤ d := Nat.div_pos hm hm0
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by linarith
  have hl : (d:ℝ)*m ≤ exp (exp t) := by
    apply le_trans _ (Nat.floor_le (exp_pos _).le)
    exact_mod_cast (Nat.div_mul_le_self (cutoff t) m)
  have hu : exp (exp t) ≤ 2 * d * m := by
    apply le_trans (Nat.lt_floor_add_one _).le
    have hi : cutoff t < (d+1)*m := (Nat.div_lt_iff_lt_mul hm0).mp (Nat.lt_succ_self d)
    have hh : cutoff t + 1 ≤ 2*d*m :=
      le_trans hi (Nat.mul_le_mul_right m (by omega))
    exact_mod_cast hh
  have ha := log_le_log (by positivity) hl
  have hb := log_le_log (by positivity) hu
  rw [log_mul hd0.ne' hp.ne',log_exp] at ha
  rw [log_mul (by positivity) hp.ne',log_mul (by norm_num) hd0.ne',log_exp] at hb
  have hme := abs_le.mp (mertens_bound d hd)
  change |mertens d - _| ≤ _
  rw [abs_le]
  constructor <;> linarith [hme.1,hme.2,log_nonneg (by norm_num : (1:ℝ)≤2)]

def loss := 2*totalBad + log 4 + 4 + log 2

lemma local_error {g : ℕ → ℕ} (hg : NewPrime g) {z : ℂ} (hz : ‖z‖ = 1)
    (t : ℝ) {m : ℕ} (hm : m ∈ Ioc 0 (cutoff t)) :
    ‖(∑ d ∈ Ioc 0 (cutoff t / m), (vonMangoldt d:ℂ) * weight g z (d*m)) -
      z * weight g z m * ((exp t - log m : ℝ) : ℂ)‖ ≤
    loss * (m:ℝ)⁻¹ + 2 * (penalty m * (m:ℝ)⁻¹) := by
  let D := Ioc 0 (cutoff t/m)
  let y := z * weight g z m
  have hm0 := (mem_Ioc.mp hm).1
  have h1 : ‖(∑ d ∈ D, (vonMangoldt d:ℂ) * weight g z (d*m)) -
      y * (mertens (cutoff t/m) : ℂ)‖ ≤
      2 * (m:ℝ)⁻¹ * (totalBad + penalty m) := by
    rw [mertens,Complex.ofReal_sum,mul_sum,← sum_sub_distrib]
    apply le_trans (norm_sum_le _ _)
    have hd := sum_le_sum (s:=D) (fun d _ => mangoldt_error hg hz m hm0 d)
    apply le_trans hd
    rw [← mul_sum,sum_add_distrib,← sum_filter]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add (bad_sum.sum_le_tsum D (fun _ _ => bad_nn _))
      (sum_le_sum_of_subset_of_nonneg (fun _ hi => (mem_filter.mp hi).2)
        (fun i _ _ => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)))
  have h2 : ‖y * (mertens (cutoff t/m) : ℂ) - y * ((exp t - log m : ℝ) : ℂ)‖ ≤
      (m:ℝ)⁻¹ * (log 4 + 4 + log 2) := by
    rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    unfold y
    rw [norm_mul,hz,one_mul,weight_norm hz]
    exact mul_le_mul_of_nonneg_left (log_grid t hm) (by positivity)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (y * (mertens (cutoff t/m) : ℂ)) _).trans
  unfold loss
  linarith only [h1,h2]

def raw (g : ℕ → ℕ) (z : ℂ) (t : ℝ) : ℂ := ∑ n ∈ Ioc 0 (cutoff t), weight g z n
def logSum (g : ℕ → ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Ioc 0 (cutoff t), (log n : ℂ) * weight g z n

lemma log_conv (g : ℕ → ℕ) (z : ℂ) (t : ℝ) :
    logSum g z t = ∑ m ∈ Ioc 0 (cutoff t), ∑ d ∈ Ioc 0 (cutoff t/m),
       (vonMangoldt d : ℂ) * weight g z (d*m) := by
  rw [← grid_swap (cutoff t) (fun d m => (vonMangoldt d : ℂ) * weight g z (d*m)),← divisor_grid]
  unfold logSum
  apply sum_congr rfl
  intro n _
  rw [← vonMangoldt_sum,Complex.ofReal_sum,sum_mul]
  exact sum_congr rfl (fun d hd => by rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)])

-- 光滑权重为 max(1 - log n / exp t, 0)，在新整数进入求和范围时仍连续。
-- 将 log n 展成 von Mangoldt 函数的除数和，可将 raw - (1+z)*smooth 一致控制。
def smooth (g : ℕ → ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  raw g z t - logSum g z t / exp t

lemma convolution {g : ℕ → ℕ} (hg : NewPrime g) {z : ℂ} (hz : ‖z‖ = 1) (t : ℝ) :
    ‖logSum g z t - z * (↑(exp t) * raw g z t - logSum g z t)‖ ≤
      (loss + 2*squares) * harmonicR (cutoff t) := by
  have he : z * (↑(exp t) * raw g z t - logSum g z t) =
      ∑ m ∈ Ioc 0 (cutoff t), z * weight g z m * ((exp t - log m : ℝ) : ℂ) := by
    rw [raw,logSum,mul_sum,← sum_sub_distrib,mul_sum]
    refine sum_congr rfl ?_
    intro m _
    rw [Complex.ofReal_sub]; ring
  rw [he,log_conv,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun _ hm => local_error hg hz t hm)).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum,add_mul,mul_assoc 2]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (penalty_cost _) (by norm_num))

end
end MovingThreshold

namespace MovingThreshold
noncomputable section

def globalLoss := 2 * (loss + 2*squares)

lemma loss_nn : 0 ≤ globalLoss := by
  have hb : 0 ≤ totalBad := tsum_nonneg bad_nn
  have hs : 0 ≤ squares := tsum_nonneg fun _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (sq_nonneg _)
  unfold globalLoss loss
  linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2),log_nonneg (by norm_num : (1:ℝ) ≤ 4)]

lemma harmonic_bound {t : ℝ} (ht : 0 ≤ t) : harmonicR (cutoff t) ≤ 2 * exp t := by
  have h : 1 ≤ cutoff t := by
    unfold cutoff
    exact Nat.le_floor (by simp [(exp_pos _).le])
  have hp : (0:ℝ) < cutoff t := by positivity
  have he := log_le_log hp (Nat.floor_le (exp_pos (exp t)).le)
  rw [log_exp] at he
  linarith [harmonicR_le (cutoff t),add_one_le_exp t]

lemma residual {g : ℕ → ℕ} (hg : NewPrime g) {z : ℂ} (hz : ‖z‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖raw g z t - (1+z) * smooth g z t‖ ≤ globalLoss := by
  have he : (exp t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
  have eq : raw g z t - (1+z)*smooth g z t =
      (logSum g z t - z * ((exp t:ℂ) * raw g z t - logSum g z t)) / (exp t:ℂ) := by
    unfold smooth
    field_simp
    ring
  rw [eq,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),
    div_le_iff₀ (exp_pos _)]
  have hp := loss_nn
  unfold globalLoss at hp ⊢
  apply le_trans (convolution hg hz _)
  linarith only [mul_le_mul_of_nonneg_left (harmonic_bound ht)
    (show 0 ≤ loss + 2*squares by linarith only [hp])]

lemma smooth_cut (g : ℕ → ℕ) (z : ℂ) (t : ℝ) (N : ℕ) (h : cutoff t ≤ N) :
    smooth g z t =
      ∑ n ∈ Ioc 0 N, weight g z n * (↑(max (exp t - log n) 0) : ℂ) / (exp t:ℂ) := by
  have hle (n : ℕ) (hn : 0 < n) :
      n ≤ cutoff t ↔ log n ≤ exp t := by
    rw [cutoff,Nat.le_floor_iff (exp_pos _).le,log_le_iff_le_exp (by positivity)]
  rw [← sum_subset (Ioc_subset_Ioc_right h) (by
    intro n hn h'
    have hn0 := (mem_Ioc.mp hn).1
    have hh : exp t ≤ log n := le_of_not_ge fun hl =>
      h' (mem_Ioc.mpr ⟨hn0,(hle n hn0).mpr hl⟩)
    rw [max_eq_right (sub_nonpos.mpr hh)]
    simp)]
  unfold smooth raw logSum
  rw [sum_div,← sum_sub_distrib]
  apply sum_congr rfl
  intro n hn
  obtain ⟨hn0,hu⟩ := mem_Ioc.mp hn
  rw [max_eq_left (sub_nonneg.mpr ((hle n hn0).mp hu)),Complex.ofReal_sub]
  have he := Complex.ofReal_ne_zero.mpr (exp_pos t).ne'
  field_simp

lemma smooth_cont (g : ℕ → ℕ) (z : ℂ) : Continuous (smooth g z) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply ContinuousAt.congr (f := fun x : ℝ =>
    ∑ n ∈ Ioc 0 (cutoff (t+1)), weight g z n * (↑(max (exp x - log n) 0) : ℂ) / (exp x:ℂ))
  · have hne (x : ℝ) : (exp x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos x).ne'
    fun_prop (disch := exact hne _)
  · filter_upwards [gt_mem_nhds (lt_add_one t)] with x hx
    exact (smooth_cut _ _ _ _ (cutoff_mono hx.le)).symm

lemma smooth_right (g : ℕ → ℕ) (z : ℂ) (t : ℝ) :
    HasDerivWithinAt (smooth g z) (raw g z t - smooth g z t) (Set.Ici t) t := by
  let f (x : ℝ) := raw g z t - logSum g z t / (exp x : ℂ)
  have he := Complex.ofReal_ne_zero.mpr (exp_pos t).ne'
  have hf : HasDerivAt f (raw g z t - smooth g z t) t := by
    refine (((hasDerivAt_const t (logSum g z t)).div
      (hasDerivAt_exp t).ofReal_comp he).const_sub (raw g z t)).congr_deriv ?_
    unfold smooth
    field_simp
    ring
  refine hf.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ Set.self_mem_Ici
  have hh : Continuous (fun x : ℝ => exp (exp x)) := by fun_prop
  have hu : exp (exp t) < (cutoff t:ℝ) + 1 := Nat.lt_floor_add_one _
  filter_upwards [self_mem_nhdsWithin,
    (hh.continuousWithinAt (x := t) (s := Set.Ici t)).eventually (gt_mem_nhds hu)] with x hx hx'
  have eq : cutoff x = cutoff t := le_antisymm (Nat.lt_succ_iff.mp
    ((Nat.floor_lt (exp_pos _).le).mpr (by rw [Nat.cast_add_one];exact hx'))) (cutoff_mono hx)
  unfold f smooth raw logSum
  rw [eq]

end
end MovingThreshold

namespace MovingThreshold
noncomputable section

-- 乘以积分因子以后，右导数就是上面的余项乘 exp(-zt)。
-- 实部为正时可据此求出主项，远离 1 的圆弧上只需增长上界。
def flow (g : ℕ → ℕ) (z : ℂ) (t : ℝ) := Complex.exp (-z*t) * smooth g z t
def speed (g : ℕ → ℕ) (z : ℂ) (t : ℝ) :=
  Complex.exp (-z*t) * (raw g z t - (1+z) * smooth g z t)

lemma flow_cont (g : ℕ → ℕ) (z : ℂ) : Continuous (flow g z) := by
  unfold flow
  exact Continuous.mul (by fun_prop) (smooth_cont g z)

lemma flow_right (g : ℕ → ℕ) (z : ℂ) (t : ℝ) :
    HasDerivWithinAt (flow g z) (speed g z t) (Set.Ici t) t := by
  have h := ((hasDerivAt_id' t).ofReal_comp.const_mul (-z)).cexp
  refine (h.hasDerivWithinAt.mul (smooth_right g z t)).congr_deriv ?_
  simp only [speed,Complex.ofReal_one]; ring

lemma speed_le {g : ℕ → ℕ} (hg : NewPrime g) {z : ℂ} (hz : ‖z‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖speed g z t‖ ≤ exp (-(z.re*t)) * globalLoss := by
  simp only [speed,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,neg_mul]
  exact mul_le_mul_of_nonneg_left (residual hg hz ht) (exp_pos _).le

lemma flow_diff {g : ℕ → ℕ} (hg : NewPrime g) {z : ℂ} (hz : ‖z‖ = 1)
    (ha : 1/2 ≤ z.re) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    dist (flow g z x) (flow g z y) ≤ 2*globalLoss * exp (-(z.re*x)) := by
  let B (t : ℝ) := 2 * globalLoss * (exp (-(z.re*x)) - exp (-(z.re*t)))
  have hb (t : ℝ) : HasDerivAt B (2*globalLoss * (exp (-(z.re*t)) * z.re)) t := by
    refine (((((hasDerivAt_id' t).const_mul z.re).neg.exp).const_sub _).const_mul _).congr_deriv ?_
    simp only [Pi.neg_apply]; ring
  have hi : ‖flow g z x - flow g z x‖ ≤ B x := by simp [B]
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun t => flow g z t - flow g z x) (f' := speed g z) (a := x) (b := y)
    ((flow_cont g z).sub continuous_const).continuousOn
    (fun t _ => (flow_right g z t).sub_const _) hi hb
  have bound (t : ℝ) (ht : t ∈ Set.Ico x y) :
      ‖speed g z t‖ ≤ 2 * globalLoss * (exp (-(z.re*t)) * z.re) := by
    apply le_trans (speed_le hg hz (hx.trans ht.1))
    linarith only [mul_le_mul_of_nonneg_left ha (mul_nonneg (exp_pos (-(z.re*t))).le loss_nn)]
  rw [dist_comm,dist_eq_norm]
  apply (h bound (Set.right_mem_Icc.mpr hxy)).trans
  unfold B
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (exp_pos _).le) (by linarith [loss_nn])

lemma flow_limit {g : ℕ → ℕ} (hg : NewPrime g) {z : ℂ} (hz : ‖z‖ = 1)
    (ha : 1/2 ≤ z.re) :
    ∃ L : ℂ, ∀ t : ℝ, 0 ≤ t →
      ‖raw g z t - Complex.exp (z*t) * L‖ ≤ 5 * globalLoss := by
  have ha' : 0 < z.re := by linarith
  have ht : Tendsto (fun n : ℕ => 2*globalLoss * exp (-(z.re*n))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop ha')).const_mul (2 * globalLoss)
  have hh : CauchySeq (fun n : ℕ => flow g z n) :=
    cauchySeq_of_le_tendsto_0' _ (fun n m hnm =>
      flow_diff hg hz ha (Nat.cast_nonneg _) (by exact_mod_cast hnm)) ht
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete hh
  refine ⟨(1+z)*L,?_⟩
  intro t h0
  have hd : dist (flow g z t) L ≤ 2*globalLoss * exp (-(z.re*t)) := by
    apply le_of_tendsto (tendsto_const_nhds.dist hL)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)] with n hn
    exact flow_diff hg hz ha h0 hn
  have hs : ‖smooth g z t - Complex.exp (z*t) * L‖ ≤ 2*globalLoss := by
    rw [dist_eq_norm,flow,neg_mul,Complex.exp_neg] at hd
    have hmul := mul_le_mul_of_nonneg_left hd (norm_nonneg (Complex.exp (z*t)))
    rw [← norm_mul,mul_sub,mul_inv_cancel_left₀ (Complex.exp_ne_zero _),Complex.norm_exp,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      mul_left_comm,← exp_add,add_neg_cancel,exp_zero,mul_one] at hmul
    exact hmul
  have ho : ‖1+z‖ ≤ 2 := by simpa [hz,one_add_one_eq_two] using norm_add_le (1:ℂ) z
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((1+z)*smooth g z t) _).trans
  rw [mul_left_comm (Complex.exp _) (1+z),← mul_sub,norm_mul]
  linarith only [residual hg hz h0,mul_le_mul ho hs (norm_nonneg _) (by norm_num)]

end
end MovingThreshold

namespace MovingThreshold
noncomputable section

lemma smooth_zero (g : ℕ → ℕ) {z : ℂ} (hz : ‖z‖ = 1) : ‖flow g z 0‖ ≤ 2 := by
  simp only [flow,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul]
  rw [smooth_cut _ _ 0 _ (le_refl _)]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (show harmonicR (cutoff 0) ≤ 2 by simpa using harmonic_bound le_rfl)
  apply sum_le_sum
  intro n _
  simp only [exp_zero,Complex.ofReal_one,div_one,norm_mul,weight_norm hz,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (le_max_right (1-log n : ℝ) 0)]
  exact mul_le_of_le_one_right (by positivity)
    (max_le (sub_le_self _ (log_natCast_nonneg n)) zero_le_one)

def outerLoss : ℝ := 4 + 33 * globalLoss

lemma outer_bound {g : ℕ → ℕ} (hg : NewPrime g) {z : ℂ} (hz : ‖z‖ = 1)
    (ha : z.re ≤ 7/8) {y : ℝ} (hy : 0 ≤ y) :
    ‖raw g z y‖ ≤ outerLoss * exp (15/16*y) := by
  let a := 15/16 - z.re
  have ha' : 1/16 ≤ a := by unfold a; linarith
  let B (x : ℝ) := (2 + 16 * globalLoss) * exp (a*x)
  have hb (x : ℝ) : HasDerivAt B ((2 + 16*globalLoss) * (exp (a*x)*a)) x := by
    simpa using (((hasDerivAt_id' x).const_mul a).exp.const_mul (2+16*globalLoss))
  have hi : ‖flow g z 0‖ ≤ B 0 := by
    simp only [B,mul_zero,exp_zero,mul_one]
    linarith only [smooth_zero g hz,loss_nn]
  have hf := image_norm_le_of_norm_deriv_right_le_deriv_boundary (b := y)
    (flow_cont g z).continuousOn (fun x _ => flow_right g z x) hi hb
  have hu (t : ℝ) (ht : t ∈ Set.Ico 0 y) :
      ‖speed g z t‖ ≤ (2 + 16*globalLoss) * (exp (a*t)*a) := by
    have he : exp (-(z.re*t)) ≤ exp (a*t) := exp_le_exp.mpr (by unfold a; linarith [ht.1])
    apply (speed_le hg hz ht.1).trans
    linarith only [mul_le_mul_of_nonneg_right he loss_nn, mul_le_mul_of_nonneg_right ha'
      (mul_nonneg (exp_pos (a*t)).le loss_nn),mul_pos (exp_pos (a*t)) (show 0 < a by linarith)]
  have hl := hf hu (Set.right_mem_Icc.mpr hy)
  simp only [flow,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,neg_mul,exp_neg,B] at hl
  rw [← div_eq_inv_mul, div_le_iff₀ (exp_pos _),mul_assoc,← exp_add,
      show a*y+z.re*y=15/16*y by unfold a; ring] at hl
  have ho : ‖1+z‖ ≤ 2 := by simpa [hz,one_add_one_eq_two] using norm_add_le (1:ℂ) z
  have hm := norm_sub_le_norm_sub_add_norm_sub (raw g z y) ((1+z)*smooth g z y) 0
  rw [sub_zero,sub_zero,norm_mul] at hm
  unfold outerLoss
  linarith only [hm,residual hg hz hy, mul_le_mul ho hl (norm_nonneg _) (by norm_num),
    mul_le_mul_of_nonneg_left (one_le_exp_iff.mpr (by positivity : (0:ℝ) ≤ 15/16*y)) loss_nn]

end
end MovingThreshold

namespace MovingThreshold
noncomputable section
open MeasureTheory Set

def dirTerm (g : ℕ → ℕ) (z : ℂ) (s : ℝ) (n : ℕ) : ℂ :=
  z^(g n) * Complex.ofReal (1 / (n:ℝ)^s)
def dirSum (g : ℕ → ℕ) (z : ℂ) (s : ℝ) := ∑' n, dirTerm g z s n

lemma dir_norm (g : ℕ → ℕ) {z : ℂ} (hz : ‖z‖ = 1) (s : ℝ) (n : ℕ) :
    ‖dirTerm g z s n‖ = 1 / (n:ℝ)^s := by
  rw [dirTerm,norm_mul,norm_pow,hz,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

lemma dir_summable (g : ℕ → ℕ) {z : ℂ} (hz : ‖z‖ = 1) {s : ℝ} (hs : 1 < s) :
    Summable (fun n => ‖dirTerm g z s n‖) := by
  simp_rw [dir_norm g hz]
  exact Real.summable_one_div_nat_rpow.mpr hs

def tailExp (t : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  (Ici (exp (-t) * log n)).indicator (fun u => (exp (-u) : ℂ)) x

lemma tail_integral (t : ℝ) (n : ℕ) :
    (∫ x in Ici (0:ℝ), tailExp t n x) = (exp (-(exp (-t)*log n)) : ℂ) := by
  have hp := mul_nonneg (exp_pos (-t)).le (log_natCast_nonneg n)
  unfold tailExp
  rw [setIntegral_indicator measurableSet_Ici,Set.inter_eq_right.mpr (Set.Ici_subset_Ici.mpr hp),
    integral_Ici_eq_integral_Ioi,integral_complex_ofReal,integral_exp_neg_Ioi]

lemma weight_tail (g : ℕ → ℕ) (z : ℂ) (t : ℝ) (n : ℕ) :
    weight g z n * (exp (-(exp (-t)*log n)) : ℂ) = dirTerm g z (1 + exp (-t)) n := by
  by_cases hn : n = 0
  · simp [hn,weight,dirTerm,Real.zero_rpow (show 1+exp (-t) ≠ 0 by positivity)]
  have hn' : 0 < (n:ℝ) := by positivity
  unfold weight dirTerm
  rw [Real.rpow_add hn',Real.rpow_one,Real.rpow_def_of_pos hn',mul_comm (log n),
    exp_neg (exp (-t)*log n)]
  push_cast
  simp only [div_eq_mul_inv,one_mul,mul_inv_rev]
  ring

-- 对 raw 作 Laplace 变换，随后分别从积分和 Euler 乘积计算归一化极限。
lemma dir_integral (g : ℕ → ℕ) {z : ℂ} (hz : ‖z‖ = 1) (t : ℝ) :
    dirSum g z (1 + exp (-t)) = ∫ x in Ioi (0:ℝ), (exp (-x):ℂ) * raw g z (t + log x) := by
  let μ : Measure ℝ := volume.restrict (Ici (0:ℝ))
  let F (n : ℕ) (x : ℝ) := weight g z n * tailExp t n x
  have hi (n : ℕ) : Integrable (F n) μ := by
    have h : Integrable (fun x => (exp (-x):ℂ)) μ :=
      (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_neg_Ioi 0)).ofReal
    exact (h.indicator measurableSet_Ici).const_mul _
  have he (n : ℕ) : (∫ x, F n x ∂μ) = dirTerm g z (1+exp (-t)) n := by
    unfold F μ
    rw [integral_const_mul,tail_integral,weight_tail]
  have hn (n : ℕ) : (∫ x, ‖F n x‖ ∂μ) = ‖dirTerm g z (1+exp (-t)) n‖ := by
    have eq (x : ℝ) : ‖tailExp t n x‖ = (tailExp t n x).re := by
      simp only [tailExp,indicator]
      split <;> simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),Complex.ofReal_re,norm_zero,Complex.zero_re]
    have ht : Integrable (tailExp t n) μ := by
      have h : Integrable (fun x => (exp (-x):ℂ)) μ :=
        (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_neg_Ioi 0)).ofReal
      exact h.indicator measurableSet_Ici
    simp only [F,norm_mul,eq,integral_const_mul]
    simp only [← RCLike.re_eq_complex_re,integral_re ht]
    unfold μ
    rw [tail_integral, RCLike.re_eq_complex_re,← weight_tail g z t n,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (exp_pos _),Complex.ofReal_re]
  have hs : Summable (fun n => ∫ x, ‖F n x‖ ∂μ) := by
    simp_rw [hn]
    exact dir_summable g hz (by linarith [exp_pos (-t)])
  have h := integral_tsum_of_summable_integral_norm hi hs
  simp_rw [he] at h
  unfold dirSum
  rw [h]
  unfold μ
  rw [integral_Ici_eq_integral_Ioi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change 0 < x at hx
  have iff' (n : ℕ) (hn : 0 < n) : x ∈ Ici (exp (-t) * log n) ↔ n ≤ cutoff (t + log x) := by
    rw [Set.mem_Ici,exp_neg,inv_mul_le_iff₀ (exp_pos _),cutoff,Nat.le_floor_iff (exp_pos _).le,
      ← log_le_iff_le_exp (by positivity),exp_add t,exp_log hx]
  dsimp only
  rw [tsum_eq_sum (s := Finset.Ioc 0 (cutoff (t + log x))),raw,mul_sum]
  · refine sum_congr rfl ?_
    intro n hn
    unfold F tailExp
    rw [indicator_of_mem ((iff' n (Finset.mem_Ioc.mp hn).1).mpr (Finset.mem_Ioc.mp hn).2),mul_comm]
  · intro n hn
    by_cases hn0 : n = 0
    · simp [F,weight,hn0]
    have hn1 := Nat.pos_of_ne_zero hn0
    unfold F tailExp
    rw [indicator_of_notMem (fun hh => hn (Finset.mem_Ioc.mpr ⟨hn1,(iff' n hn1).mp hh⟩)),mul_zero]

end
end MovingThreshold

namespace MovingThreshold
noncomputable section
open MeasureTheory

lemma raw_meas (g : ℕ → ℕ) (z : ℂ) : Measurable (raw g z) := by
  have hh : Measurable cutoff := by unfold cutoff; fun_prop
  exact (measurable_of_countable (fun N : ℕ => ∑ n ∈ Ioc 0 N, weight g z n)).comp hh

lemma all_time {g : ℕ → ℕ} {z L : ℂ} (hz : ‖z‖ = 1) (ha : 0 < z.re)
    (hl : ∀ t : ℝ, 0 ≤ t → ‖raw g z t - Complex.exp (z*t) * L‖ ≤ 5 * globalLoss)
    (t : ℝ) : ‖raw g z t - Complex.exp (z*t) * L‖ ≤ 5*globalLoss + 2 + ‖L‖ := by
  rcases le_total 0 t with h|h
  · exact (hl t h).trans (by linarith [norm_nonneg L])
  have hu : ‖raw g z t‖ ≤ 2 := by
    apply (norm_sum_le _ _).trans
    simp_rw [weight_norm hz]
    exact (harmonicR_mono (cutoff_mono h)).trans (by simpa using harmonic_bound le_rfl)
  apply (norm_sub_le _ _).trans
  simp only [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]
  have he := exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha.le h)
  linarith only [hu,loss_nn,mul_le_mul_of_nonneg_right he (norm_nonneg L)]

lemma laplace_bound {g : ℕ → ℕ} {z L : ℂ} (hz : ‖z‖ = 1) (ha : 0 < z.re)
    (hl : ∀ t : ℝ, 0 ≤ t → ‖raw g z t - Complex.exp (z*t) * L‖ ≤ 5 * globalLoss)
    (t : ℝ) : ‖dirSum g z (1 + exp (-t)) - Complex.exp (z*t) * L * Complex.Gamma (z+1)‖ ≤
      5*globalLoss + 2 + ‖L‖ := by
  let D := 5*globalLoss + 2 + ‖L‖
  let f (x : ℝ) := (exp (-x):ℂ) * raw g z (t + log x)
  let h (x : ℝ) := Complex.exp (z*t) * L * ((exp (-x):ℂ) * (x:ℂ)^z)
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0:ℝ))
  have hm : Measurable f := by
    unfold f
    exact Measurable.mul (by fun_prop) ((raw_meas g z).comp (by fun_prop))
  have hp : 0 < (z+1).re := by simp; linarith
  have hi : Integrable h μ := by
    have hc := Complex.GammaIntegral_convergent hp
    rw [add_sub_cancel_right] at hc
    exact hc.const_mul _
  have hb : ∀ᵐ x ∂μ, ‖f x - h x‖ ≤ exp (-x) * D := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change 0 < x at hx
    have eq : h x = (exp (-x):ℂ) * (Complex.exp (z * ↑(t + log x)) * L) := by
      unfold h
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
        ← Complex.ofReal_log hx.le,Complex.ofReal_add,mul_add,Complex.exp_add,mul_comm (log x:ℂ) z]
      ring
    unfold f
    rw [eq,← mul_sub,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (all_time hz ha hl _) (exp_pos _).le
  have hint : Integrable (fun x => exp (-x) * D) μ := (integrableOn_exp_neg_Ioi 0).mul_const _
  have hfi : Integrable f μ := by
    have hsub : Integrable (fun x => f x - h x) μ :=
      hint.mono' (hm.aestronglyMeasurable.sub hi.aestronglyMeasurable) hb
    exact (hsub.add hi).congr (Eventually.of_forall fun x => sub_add_cancel (f x) (h x))
  have he : (∫ x, h x ∂μ) = Complex.exp (z*t) * L * Complex.Gamma (z+1) := by
    unfold h μ
    rw [integral_const_mul,Complex.Gamma_eq_integral hp,Complex.GammaIntegral]
    simp only [add_sub_cancel_right]
  rw [dir_integral g hz,← he]
  change ‖(∫ x, f x ∂μ) - ∫ x, h x ∂μ‖ ≤ D
  rw [← integral_sub hfi hi]
  apply (norm_integral_le_of_norm_le hint hb).trans
  unfold μ
  rw [integral_mul_const,integral_exp_neg_Ioi_zero,one_mul]

lemma laplace_limit {g : ℕ → ℕ} {z L : ℂ} (hz : ‖z‖ = 1) (ha : 0 < z.re)
    (hl : ∀ t : ℝ, 0 ≤ t → ‖raw g z t - Complex.exp (z*t) * L‖ ≤ 5 * globalLoss) :
    Tendsto (fun t : ℝ => Complex.exp (-(z*t)) * dirSum g z (1 + exp (-t))) atTop
      (𝓝 (L * Complex.Gamma (z+1))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun t : ℝ => exp (-(z.re*t)) * (5*globalLoss + 2 + ‖L‖)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop ha)).mul_const (5*globalLoss + 2 + ‖L‖)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => norm_nonneg _)
  intro t
  have h := mul_le_mul_of_nonneg_left (laplace_bound hz ha hl t)
    (norm_nonneg (Complex.exp (-(z*t))))
  rw [← norm_mul,mul_sub,← mul_assoc,← mul_assoc,← Complex.exp_add,
    neg_add_cancel,Complex.exp_zero,one_mul,Complex.norm_exp,Complex.neg_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at h
  exact h

end
end MovingThreshold

namespace MovingThreshold
noncomputable section

def arith (m : Bool) : ℕ → ℕ :=
  if m then ArithmeticFunction.cardFactors else ArithmeticFunction.cardDistinctFactors

lemma arith_new (m : Bool) : NewPrime (arith m) := by
  cases m
  exact new_distinct
  exact new_mult

@[simp] lemma arith_one (m : Bool) : arith m 1 = 0 := by cases m <;> simp [arith]

lemma arith_mul (m : Bool) {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0) (h : Nat.Coprime i j) :
    arith m (i*j) = arith m i + arith m j := by
  cases m
  exact ArithmeticFunction.cardDistinctFactors_mul h
  exact ArithmeticFunction.cardFactors_mul hi hj

def primeFrac (p : Nat.Primes) (s : ℝ) := 1 / ((p:ℕ):ℝ)^s
def locMean (m : Bool) (r : ℝ) := if m then r/(1-r) else r

lemma frac_bound (p : Nat.Primes) {s : ℝ} (hs : 1 ≤ s) :
    0 < primeFrac p s ∧ primeFrac p s ≤ 1/((p:ℕ):ℝ) ∧ 1/((p:ℕ):ℝ) ≤ 1/2 := by
  have hp : (2:ℝ) ≤ (p:ℕ) := by exact_mod_cast p.property.two_le
  have hp' : (0:ℝ) < (p:ℕ) := by linarith
  unfold primeFrac
  exact ⟨by positivity,one_div_le_one_div_of_le hp'
    (Real.self_le_rpow_of_one_le (by linarith) hs), one_div_le_one_div_of_le (by norm_num) hp⟩

lemma frac_at_one (p : Nat.Primes) (m : Bool) :
    locMean m (primeFrac p 1) = 1 / denom m p := by
  have hp : (2:ℝ) ≤ (p:ℕ) := by exact_mod_cast p.property.two_le
  have hp' : (0:ℝ) < (p:ℕ) := by linarith
  cases m
  · simp [locMean,primeFrac,denom]
  · simp only [locMean,denom,primeFrac,rpow_one,if_true]
    have h1 : (0:ℝ) < (p:ℕ)-1 := by linarith
    have h2 : 0 < 1 - 1/((p:ℕ):ℝ) := by rw [sub_pos,div_lt_iff₀ hp'];linarith
    field_simp

lemma dir_zero (m : Bool) (z : ℂ) {s : ℝ} (hs : 1 < s) : dirTerm (arith m) z s 0 = 0 := by
  simp [dirTerm, Real.zero_rpow (show s ≠ 0 by linarith)]

lemma dir_mult (m : Bool) (z : ℂ) {s : ℝ} (hs : 1 < s) {i j : ℕ}
    (h : Nat.Coprime i j) : dirTerm (arith m) z s (i*j) =
      dirTerm (arith m) z s i * dirTerm (arith m) z s j := by
  by_cases hi : i = 0
  · simp [hi,dir_zero m z hs]
  by_cases hj : j = 0
  · simp [hj,dir_zero m z hs]
  unfold dirTerm
  rw [arith_mul m hi hj h,pow_add,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
  simp only [one_div,mul_inv_rev,Complex.ofReal_mul]
  ring

lemma dir_powers (m : Bool) (z : ℂ) (s : ℝ) (p : Nat.Primes) (i : ℕ) :
    dirTerm (arith m) z s ((p:ℕ)^(i+1)) =
      z * (primeFrac p s:ℂ) * ((if m then z else 1) * (primeFrac p s:ℂ))^i := by
  unfold dirTerm arith primeFrac
  rw [Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg _),mul_comm ((↑(i+1:ℕ)):ℝ) s,
    Real.rpow_mul_natCast (Nat.cast_nonneg _), ← one_div_pow,Complex.ofReal_pow]
  cases m
  · simp [ArithmeticFunction.cardDistinctFactors_apply_prime_pow p.property (Nat.succ_ne_zero i)]
    rw [pow_succ]; ring
  · simp [ArithmeticFunction.cardFactors_apply_prime_pow p.property, mul_pow]
    simp only [pow_succ]; ring

def localSeries (m : Bool) (z : ℂ) (r : ℝ) :=
  1 + z * (r:ℂ) * (1 - (if m then z else 1) * (r:ℂ))⁻¹

lemma euler_dir (m : Bool) {z : ℂ} (hz : ‖z‖ = 1) {s : ℝ} (hs : 1 < s) :
    HasProd (fun p => localSeries m z (primeFrac p s)) (dirSum (arith m) z s) := by
  have h := EulerProduct.eulerProduct_hasProd (f := dirTerm (arith m) z s)
    (by simp [dirTerm]) (dir_mult m z hs) (dir_summable _ hz hs) (dir_zero m z hs)
  refine h.congr_fun ?_
  intro p
  have hp := frac_bound p hs.le
  have hn : ‖(if m then z else 1) * (primeFrac p s:ℂ)‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp.1]
    split <;> simp [hz] <;> linarith [hp.2.1,hp.2.2]
  have hsum := (hasSum_geometric_of_norm_lt_one hn).mul_left (z * (primeFrac p s:ℂ))
  have hs' : HasSum (fun i : ℕ => dirTerm (arith m) z s ((p:ℕ)^i))
      (localSeries m z (primeFrac p s)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [dir_powers,range_one,sum_singleton,pow_zero,
      show dirTerm (arith m) z s 1 = 1 by simp [dirTerm], localSeries,add_sub_cancel_left]
    exact hsum
  exact hs'.tsum_eq.symm

end
end MovingThreshold

namespace MovingThreshold
noncomputable section

-- Euler 乘积以及 Gamma 乘积用同一个局部对数展开。
def sgn (m : Bool) : ℝ := if m then -1 else 1
def first (m : Bool) (r : ℝ) := locMean m r + log (1-r)
def localArg (m : Bool) (r : ℝ) (v : ℂ) := (sgn m:ℂ) * v * locMean m r

def factorLog (m : Bool) (r : ℝ) (v : ℂ) : ℂ :=
  v * log (1-r) + (sgn m:ℂ) * Complex.log (1 + localArg m r v)

lemma mean_bounds (m : Bool) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    r ≤ locMean m r ∧ locMean m r ≤ r/(1-r) ∧ locMean m r ≤ 2*r ∧ locMean m r ≤ 1 := by
  have h : r ≤ r/(1-r) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have h' : r/(1-r) ≤ 2*r := by rw [div_le_iff₀ (by linarith)]; nlinarith
  cases m <;> simp only [locMean, Bool.false_eq_true,if_false,if_true] <;>
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma first_bound (m : Bool) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    |first m r| ≤ 2*r^2 := by
  have hp : 0 < 1-r := by linarith
  have hu := log_le_sub_one_of_pos hp
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hl
  have he : (1-r)⁻¹ - 1 = r/(1-r) := by field_simp; ring
  rw [he] at hl
  have hh : r/(1-r) ≤ r + 2*r^2 := by
    rw [div_le_iff₀ hp]
    linarith only [mul_nonneg (sq_nonneg r) (show 0 ≤ 1-2*r by linarith)]
  have h := mean_bounds m hr hr'
  unfold first
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2.1,hh,hl,hu]

lemma norm_sgn (m : Bool) : ‖(sgn m:ℂ)‖ = 1 := by cases m <;> simp [sgn]

lemma norm_localArg (m : Bool) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2) (v : ℂ) :
    ‖localArg m r v‖ = ‖v‖ * locMean m r := by
  have hm := hr.trans (mean_bounds m hr hr').1
  rw [localArg,norm_mul,norm_mul,norm_sgn,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hm]

lemma small_localArg (m : Bool) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2) {v : ℂ} (hv : ‖v‖ ≤ 1/2) :
    ‖localArg m r v‖ ≤ 1/2 := by
  rw [norm_localArg m hr hr']
  exact (mul_le_of_le_one_right (norm_nonneg _) (mean_bounds m hr hr').2.2.2).trans hv

lemma norm_log_rest {w : ℂ} (hw : ‖w‖ ≤ 1/2) (j : ℕ) (hj : 1 ≤ j) :
    ‖Complex.log (1+w) - Complex.logTaylor (j+1) w‖ ≤ ‖w‖ ^ (j+1) := by
  apply (Complex.norm_log_sub_logTaylor_le j (by linarith : ‖w‖ < 1)).trans
  rw [div_le_iff₀ (by positivity)]
  have h : (1-‖w‖)⁻¹ ≤ (j:ℝ)+1 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
    nlinarith
  exact mul_le_mul_of_nonneg_left h (by positivity)

lemma factor_bound (m : Bool) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2) {v : ℂ} (hv : ‖v‖ ≤ 1/2) :
    ‖factorLog m r v‖ ≤ 2*r^2 := by
  have eq : factorLog m r v =
      v * first m r + (sgn m:ℂ) * (Complex.log (1+localArg m r v) -
        Complex.logTaylor (1+1) (localArg m r v)) := by
    have ht (w : ℂ) : Complex.logTaylor (1+1) w = w := by
      norm_num [Complex.logTaylor,sum_range_succ]
    rw [ht]
    unfold factorLog first localArg
    cases m <;> simp [sgn] <;> ring
  rw [eq]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_sgn,one_mul,Complex.norm_real,Real.norm_eq_abs]
  have ha : ‖localArg m r v‖ ≤ r := by
    rw [norm_localArg m hr hr']
    exact le_trans (mul_le_mul hv (mean_bounds m hr hr').2.2.1
      (hr.trans (mean_bounds m hr hr').1) (by norm_num)) (by linarith)
  have h := norm_log_rest (small_localArg m hr hr' hv) 1 le_rfl
  have hh := h.trans (pow_le_pow_left₀ (norm_nonneg _) ha _)
  refine (add_le_add (mul_le_mul hv (first_bound m hr hr') (abs_nonneg _) (by norm_num)) hh).trans ?_
  norm_num
  nlinarith

def poly4 (a b c d : ℝ) (v : ℂ) : ℂ :=
  (a:ℂ)*v - (b:ℂ)*v^2/2 + (c:ℂ)*v^3/3 - (d:ℂ)*v^4/4

lemma factor_jet (m : Bool) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2) {v : ℂ} (hv : ‖v‖ ≤ 1/2) :
    ‖factorLog m r v - poly4 (first m r) (sgn m * (locMean m r)^2)
      ((locMean m r)^3) (sgn m * (locMean m r)^4) v‖ ≤ ‖v‖^5 * (locMean m r)^5 := by
  have he (w : ℂ) : Complex.logTaylor (4+1) w = w - w^2/2 + w^3/3 - w^4/4 := by
    norm_num [Complex.logTaylor,sum_range_succ]
    ring
  have h := norm_log_rest (small_localArg m hr hr' hv) 4 (by decide)
  rw [norm_localArg m hr hr',mul_pow] at h
  apply le_trans _ h
  rw [← one_mul ‖Complex.log _ - _‖,← norm_sgn m,← norm_mul]
  apply le_of_eq
  congr 1
  rw [he]
  unfold factorLog first poly4 localArg
  cases m <;> simp [sgn] <;> ring

end
end MovingThreshold

namespace MovingThreshold
noncomputable section

def primeLog (m : Bool) (s : ℝ) (v : ℂ) :=
  ∑' p : Nat.Primes, factorLog m (primeFrac p s) v
def natLog (v : ℂ) := ∑' n : ℕ, factorLog false (1/(n+2:ℝ)) v
def zetaLog (s : ℝ) := ∑' p : Nat.Primes, log (1 - primeFrac p s)

lemma prime_major (m : Bool) {s : ℝ} (hs : 1 ≤ s) {v : ℂ} (hv : ‖v‖ ≤ 1/2) (p : Nat.Primes) :
    ‖factorLog m (primeFrac p s) v‖ ≤ 2 * (1 / (denom false p)^2) := by
  obtain ⟨hp,hq,h⟩ := frac_bound p hs
  rw [← one_div_pow]
  exact (factor_bound m hp.le (hq.trans h) hv).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hq _) (by norm_num))

lemma nat_bounds (n : ℕ) : 0 ≤ 1/(n+2:ℝ) ∧ 1/(n+2:ℝ) ≤ 1/2 :=
  ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by simp)⟩

lemma nat_sum {v : ℂ} (hv : ‖v‖ ≤ 1/2) :
    HasSum (fun n : ℕ => factorLog false (1/(n+2:ℝ)) v) (natLog v) := by
  apply Summable.hasSum
  apply ((sum_nat (j := 2) (by decide)).mul_left 2).of_norm_bounded
  intro n
  simpa only [one_div_pow] using factor_bound false (nat_bounds n).1 (nat_bounds n).2 hv

lemma prime_sum (m : Bool) {s : ℝ} (hs : 1 ≤ s) {v : ℂ} (hv : ‖v‖ ≤ 1/2) :
    HasSum (fun p => factorLog m (primeFrac p s) v) (primeLog m s v) :=
  (((sum_prime false (j := 2) (by decide)).mul_left 2).of_norm_bounded
    (prime_major m hs hv)).hasSum

lemma approach : Tendsto (fun t : ℝ => 1 + exp (-t)) atTop (𝓝[>] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using tendsto_exp_neg_atTop_nhds_zero.const_add 1
  · exact Eventually.of_forall fun t => show 1 < 1 + exp (-t) by linarith [exp_pos (-t)]

lemma prime_limit (m : Bool) {v : ℂ} (hv : ‖v‖ ≤ 1/2) :
    Tendsto (fun t : ℝ => primeLog m (1 + exp (-t)) v) atTop (𝓝 (primeLog m 1 v)) := by
  apply tendsto_tsum_of_dominated_convergence (f := fun (t : ℝ) p =>
    factorLog m (primeFrac p (1+exp (-t))) v)
    ((sum_prime false (j := 2) (by decide)).mul_left 2)
  · intro p
    have hp : (0:ℝ) < (p:ℕ) := by exact_mod_cast p.property.pos
    have h := frac_bound p (s := 1) le_rfl
    have hu := h.2.1.trans h.2.2
    have hn : 1 - primeFrac p 1 ≠ 0 := by linarith
    have ht : Tendsto (fun t : ℝ => primeFrac p (1+exp (-t))) atTop (𝓝 (primeFrac p 1)) := by
      have hc : Continuous (primeFrac p) := by
        exact continuous_const.div (Real.continuous_const_rpow hp.ne')
          (fun x => (Real.rpow_pos_of_pos hp x).ne')
      exact hc.continuousAt.tendsto.comp (tendsto_nhds_of_tendsto_nhdsWithin approach)
    have hq : Tendsto (fun t : ℝ => locMean m (primeFrac p (1+exp (-t)))) atTop
        (𝓝 (locMean m (primeFrac p 1))) := by
      cases m
      · exact ht
      · exact ht.div (ht.const_sub 1) hn
    have ha := small_localArg m h.1.le hu hv
    have hc := ((hq.ofReal.const_mul ((sgn m:ℂ)*v)).const_add 1).clog
      (Complex.mem_slitPlane_of_norm_lt_one (show ‖localArg m (primeFrac p 1) v‖ < 1 by linarith))
    exact (((ht.const_sub 1).log hn).ofReal.const_mul v).add (hc.const_mul _)
  · exact Eventually.of_forall fun t => prime_major m (by linarith [exp_pos (-t)]) hv

lemma local_exp (m : Bool) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1/2)
    {z : ℂ} (hz : ‖z‖ = 1) (hv : ‖z-1‖ ≤ 1/2) :
    Complex.exp (factorLog m r (z-1) - z * log (1-r)) = localSeries m z r := by
  have h0 : (1:ℂ) - r ≠ 0 := by
    exact_mod_cast (show (1:ℝ) - r ≠ 0 by linarith)
  have h1 : (1:ℂ) - z * r ≠ 0 := by
    intro he
    have h := congrArg norm (sub_eq_zero.mp he)
    rw [norm_one,norm_mul,hz,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] at h
    linarith
  have h2 := small_localArg m hr hu hv
  have ha := Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one
    (show ‖localArg m r (z-1)‖ < 1 by linarith))
  rw [factorLog,show (z-1) * (log (1-r):ℂ) + (sgn m:ℂ) * Complex.log (1+localArg m r (z-1))
      - z * log (1-r) = (sgn m:ℂ) * Complex.log (1+localArg m r (z-1)) - log (1-r) by ring,
      Complex.exp_sub,← Complex.ofReal_exp,Real.exp_log (by linarith),Complex.ofReal_sub,
      Complex.ofReal_one]
  cases m
  · simp only [sgn,Bool.false_eq_true,if_false,Complex.ofReal_one,one_mul,Complex.exp_log ha]
    simp [localSeries,localArg,sgn,locMean]
    field_simp
    <;> ring
  · simp only [sgn,if_true,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,
      Complex.exp_neg,Complex.exp_log ha]
    have hh : 1 + localArg true r (z-1) = (1-z*r)/(1-(r:ℂ)) := by
      simp [localArg,sgn,locMean]
      field_simp
      <;> ring
    rw [hh,inv_div,div_right_comm,div_self h0,one_div]
    simp only [localSeries,if_true]
    have he := mul_inv_cancel₀ h1
    rw [sub_mul,one_mul] at he
    exact sub_eq_iff_eq_add.mp he

lemma dir_exp (m : Bool) {z : ℂ} (hz : ‖z‖ = 1) (hv : ‖z-1‖ ≤ 1/2) {s : ℝ} (hs : 1 < s) :
    dirSum (arith m) z s = Complex.exp (primeLog m s (z-1) - z * zetaLog s) := by
  have hf : Summable (fun p => primeFrac p s) :=
    (Real.summable_one_div_nat_rpow.mpr hs).comp_injective (Subtype.val_injective (p := Nat.Prime))
  have hg : Summable (fun p => log (1 - primeFrac p s)) := by
    simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hf.neg
  have hh := (prime_sum m hs.le hv).sub ((Complex.hasSum_ofReal.mpr hg.hasSum).mul_left z)
  apply (euler_dir m hz hs).unique
  refine hh.cexp.congr_fun ?_
  intro p
  have hp := frac_bound p hs.le
  exact (local_exp m hp.1.le (hp.2.1.trans hp.2.2) hz hv).symm

lemma zeta_eq {s : ℝ} (hs : 1 < s) :
    (∑' n : ℕ, 1 / (n:ℝ)^s) = exp (-zetaLog s) := by
  apply Complex.ofReal_injective
  have h := dir_exp false (z := 1) (norm_one) (by norm_num) hs
  simp only [sub_self,primeLog,factorLog,localArg,zero_mul,mul_zero,add_zero,Complex.log_one,
    tsum_zero,one_mul,zero_sub] at h
  rw [Complex.ofReal_tsum,Complex.ofReal_exp,Complex.ofReal_neg,← h]
  simp only [dirSum,dirTerm,one_pow,one_mul]

lemma zeta_limit : Tendsto (fun t : ℝ => -t - zetaLog (1+exp (-t))) atTop (𝓝 0) := by
  have h := (tendsto_sub_mul_tsum_nat_rpow.comp approach).log one_ne_zero
  rw [Real.log_one] at h
  refine h.congr fun t => ?_
  dsimp only [Function.comp_apply]
  rw [add_sub_cancel_left,zeta_eq (by linarith [exp_pos (-t)]),← exp_add,log_exp,sub_eq_add_neg]

lemma euler_limit (m : Bool) {z : ℂ} (hz : ‖z‖ = 1) (hv : ‖z-1‖ ≤ 1/2) :
    Tendsto (fun t : ℝ => Complex.exp (-(z*t)) * dirSum (arith m) z (1 + exp (-t)))
      atTop (𝓝 (Complex.exp (primeLog m 1 (z-1)))) := by
  have h := ((prime_limit m hv).add (zeta_limit.ofReal.const_mul z)).cexp
  rw [Complex.ofReal_zero,mul_zero,add_zero] at h
  refine h.congr fun t => ?_
  rw [dir_exp m hz hv (by linarith [exp_pos (-t)]),← Complex.exp_add]
  push_cast
  congr 1
  ring

end
end MovingThreshold

namespace MovingThreshold
noncomputable section

def gammaProd (z : ℂ) (n : ℕ) :=
  ∏ j ∈ range n, Complex.exp (factorLog false (1/(j+2:ℝ)) (z-1))

lemma gamma_term {z : ℂ} (hv : ‖z-1‖ ≤ 1/2) (n : ℕ) :
    Complex.exp (factorLog false (1/(n+2:ℝ)) (z-1)) =
      Complex.exp ((z-1) * (log (n+1:ℝ) - (log (n+2:ℝ):ℂ))) *
        ((z+1+n)/(n+2:ℂ)) := by
  have ha := small_localArg false (nat_bounds n).1 (nat_bounds n).2 hv
  have hn := Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one
    (show ‖localArg false (1/(n+2:ℝ)) (z-1)‖ < 1 by linarith))
  have hh : 1 - 1 / (n+2:ℝ) = (n+1:ℝ)/(n+2:ℝ) := by field_simp; ring
  rw [factorLog,Complex.exp_add,show (sgn false:ℂ) = 1 by simp [sgn],one_mul,Complex.exp_log hn,
    hh,Real.log_div (by positivity) (by positivity),Complex.ofReal_sub]
  congr 1
  have h : (n+2:ℂ) ≠ 0 := by exact_mod_cast (show (n:ℕ)+2 ≠ 0 by omega)
  simp [localArg,sgn,locMean]
  field_simp
  ring

lemma gamma_prod_formula {z : ℂ} (hv : ‖z-1‖ ≤ 1/2) (n : ℕ) :
    gammaProd z n = (∏ j ∈ range n, (z+1+j)) / ((n+1).factorial:ℂ) *
      Complex.exp (-(z-1) * log (n+1:ℝ)) := by
  induction n with
  | zero => simp [gammaProd]
  | succ n ih =>
    have h : (n+2:ℂ) ≠ 0 := by exact_mod_cast (show (n:ℕ)+2 ≠ 0 by omega)
    have e : ((n+1+1).factorial:ℂ) = (n+2:ℂ) * ((n+1).factorial:ℂ) := by
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_add]
      push_cast
      ring
    unfold gammaProd at *
    rw [prod_range_succ,ih,gamma_term hv,prod_range_succ,e,Nat.cast_succ,
      show (n:ℝ)+1+1 = n+2 by ring]
    rw [show -(z-1) * (log (n+2:ℝ):ℂ) = -(z-1) * (log (n+1:ℝ):ℂ) +
        (z-1) * (log (n+1:ℝ) - (log (n+2:ℝ):ℂ)) by ring,Complex.exp_add]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

-- 将截断的自然数乘积与 Euler 的 Gamma 逼近式相乘，未抵消的因子都趋于 1。
lemma gamma_compare {z : ℂ} (hv : ‖z-1‖ ≤ 1/2) (hr : 0 < z.re) {n : ℕ} (hn : 0 < n) :
    gammaProd z (n+1) * Complex.GammaSeq (z+1) n =
      (↑((n:ℝ)/(n+1:ℝ)) : ℂ) * ↑((n:ℝ)/(n+2:ℝ)) *
        Complex.exp ((z-1) * log ((n:ℝ)/(n+2:ℝ))) := by
  have h : (∏ j ∈ range (n+1), (z+1+j)) ≠ (0:ℂ) := by
    refine prod_ne_zero_iff.mpr fun j _ h => ?_
    have hu := congrArg Complex.re h
    simp only [Complex.add_re,Complex.one_re,Complex.natCast_re,Complex.zero_re] at hu
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have h0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : (n+1:ℂ) ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  have h2 : (n+2:ℂ) ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have he : (n:ℂ)^(z+1) = (n:ℂ)^2 * Complex.exp ((z-1)*log n) := by
    rw [Complex.cpow_def_of_ne_zero h0,← Complex.ofReal_natCast,
      ← Complex.ofReal_log (Nat.cast_nonneg _),
      show (log n:ℂ) * (z+1) = (log n:ℂ) + (log n:ℂ) + (z-1)*log n by ring,
      Complex.exp_add,Complex.exp_add,← Complex.ofReal_exp,exp_log (by positivity),sq]
  have e : ((n+1+1).factorial:ℂ) = (n+2:ℂ) * (n+1:ℂ) * (n.factorial:ℂ) := by
    rw [Nat.factorial_succ,Nat.factorial_succ]
    push_cast
    ring
  rw [gamma_prod_formula hv,Complex.GammaSeq,he,e,Nat.cast_add,Nat.cast_one,
    show (n:ℝ)+1+1 = n+2 by ring,Real.log_div (by positivity) (by positivity),
    Complex.ofReal_sub,show (z-1) * ((log n:ℂ)-log (n+2:ℝ)) =
      -(z-1) * (log (n+2:ℝ):ℂ) + (z-1)*log n by ring,Complex.exp_add]
  simp only [Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_natCast,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  field_simp

lemma gamma_limit {z : ℂ} (hv : ‖z-1‖ ≤ 1/2) (hr : 0 < z.re) :
    Complex.exp (natLog (z-1)) * Complex.Gamma (z+1) = 1 := by
  have h : Tendsto (gammaProd z) atTop (𝓝 (Complex.exp (natLog (z-1)))) :=
    (nat_sum hv).cexp.tendsto_prod_nat
  have h' := (h.comp (tendsto_add_atTop_nat 1)).mul (Complex.GammaSeq_tendsto_Gamma (z+1))
  apply tendsto_nhds_unique h'
  have h1 := tendsto_natCast_div_add_atTop (1:ℝ)
  have h2 := tendsto_natCast_div_add_atTop (2:ℝ)
  have h3 := (h1.ofReal.mul h2.ofReal).mul (((h2.log one_ne_zero).ofReal.const_mul (z-1)).cexp)
  simp only [log_one,Complex.ofReal_one,Complex.ofReal_zero,mul_zero,Complex.exp_zero,
    mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (gamma_compare hv hr hn).symm

def mainLog (m : Bool) (v : ℂ) := natLog v + primeLog m 1 v

lemma near_raw (m : Bool) {z : ℂ} (hz : ‖z‖ = 1) (hv : ‖z-1‖ ≤ 1/2) {t : ℝ} (ht : 0 ≤ t) :
    ‖raw (arith m) z t - Complex.exp (z*t) * Complex.exp (mainLog m (z-1))‖ ≤
      5 * globalLoss := by
  have hr : 1/2 ≤ z.re := by
    nlinarith [Complex.norm_sub_one_sq_eq_of_norm_eq_one hz,norm_nonneg (z-1)]
  have hp : 0 < z.re := by linarith
  obtain ⟨L,hL⟩ := flow_limit (arith_new m) hz hr
  have he := tendsto_nhds_unique (laplace_limit hz hp hL) (euler_limit m hz hv)
  have eq : Complex.exp (mainLog m (z-1)) = L := by
    rw [mainLog,Complex.exp_add,← he,mul_left_comm,gamma_limit hv hp,mul_one]
  rw [eq]
  exact hL t ht

end
end MovingThreshold

namespace MovingThreshold
noncomputable section

lemma sum_jet {ι : Type} (m : Bool) (r : ι → ℝ) (M : ℕ → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1/2)
    (hm : ∀ j : ℕ, 1 < j → HasSum (fun i => (locMean m (r i))^j) (M j))
    {v S : ℂ} (hv : ‖v‖ ≤ 1/2) (hs : HasSum (fun i => factorLog m (r i) v) S) :
    ‖S - poly4 (∑' i, first m (r i)) (sgn m * M 2) (M 3) (sgn m * M 4) v‖ ≤
      ‖v‖^5 * M 5 := by
  have ha : Summable (fun i => first m (r i)) := by
    apply ((hm 2 (by decide)).summable.mul_left 2).of_norm_bounded
    intro i
    rw [Real.norm_eq_abs]
    obtain ⟨hp,hq⟩ := hr i
    exact (first_bound m hp hq).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp (mean_bounds m hp hq).1 _) (by norm_num))
  have a := (Complex.hasSum_ofReal.mpr ha.hasSum).mul_right v
  have b := ((Complex.hasSum_ofReal.mpr ((hm 2 (by decide)).mul_left (sgn m))).mul_right
    (v^2)).div_const 2
  have c := ((Complex.hasSum_ofReal.mpr (hm 3 (by decide))).mul_right (v^3)).div_const 3
  have d := ((Complex.hasSum_ofReal.mpr ((hm 4 (by decide)).mul_left (sgn m))).mul_right
    (v^4)).div_const 4
  exact (hs.sub (((a.sub b).add c).sub d)).norm_le_of_bounded
    ((hm 5 (by decide)).mul_left (‖v‖^5)) fun i => factor_jet m (hr i).1 (hr i).2 hv

def fourth (m : Bool) := natMoment 4 + sgn m * primeMoment m 4
def fifth (m : Bool) := natMoment 5 + primeMoment m 5

lemma nat_moment (j : ℕ) (hj : 1 < j) :
    HasSum (fun n : ℕ => (locMean false (1/(n+2:ℝ)))^j) (natMoment j) := by
  simpa only [locMean,Bool.false_eq_true,if_false,one_div_pow,natMoment] using (sum_nat hj).hasSum

lemma prime_moment (m : Bool) (j : ℕ) (hj : 1 < j) :
    HasSum (fun p => (locMean m (primeFrac p 1))^j) (primeMoment m j) := by
  simp_rw [frac_at_one,one_div_pow]
  exact (sum_prime m hj).hasSum

lemma log_jet (m : Bool) {v : ℂ} (hv : ‖v‖ ≤ 1/2) :
    ‖mainLog m v - poly4 (shift m) (2*linCoef m) (3*(4/135-constCoef m)) (fourth m) v‖ ≤
      ‖v‖^5 * fifth m := by
  have h₁ := sum_jet false (fun n : ℕ => 1/(n+2:ℝ)) natMoment nat_bounds nat_moment hv (nat_sum hv)
  have h₂ := sum_jet m (fun p => primeFrac p 1) (primeMoment m)
    (fun p => let hp := frac_bound p (s := 1) le_rfl
              ⟨hp.1.le,hp.2.1.trans hp.2.2⟩) (prime_moment m) hv (prime_sum m le_rfl hv)
  have h := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  have he : shift m = (∑' n : ℕ, first false (1/(n+2:ℝ))) +
      ∑' p, first m (primeFrac p 1) := by
    unfold shift first
    simp_rw [frac_at_one]
    cases m <;> simp [locMean,denom,primeFrac]
  rw [mainLog,he,fifth,mul_add]
  refine le_trans (le_of_eq ?_) h
  congr 1
  have hb : 2*linCoef m = natMoment 2 + sgn m * primeMoment m 2 := by
    cases m <;> simp [linCoef,sgn] <;> ring
  have hd : 3*(4/135-constCoef m) = natMoment 3 + primeMoment m 3 := by unfold constCoef; ring
  rw [hb,hd,show sgn false = 1 by rfl]
  unfold poly4 fourth
  push_cast
  ring

end
end MovingThreshold

namespace MovingThreshold
noncomputable section

-- 将对数展开取指数。保留第四项，余下的多项式显式提出 v^5。
def slope (a b j q : ℝ) (v : ℂ) : ℂ :=
  a + v * (-(b:ℂ) + v * ((j:ℂ) - v*q))

def quadCoef (a b j q : ℝ) : ℝ :=
  -q + a*j + b^2/2 - a^2*b/2 + a^4/24

def jet (a b j q : ℝ) (v : ℂ) : ℂ :=
  1 + (a:ℂ) * v + Complex.ofReal (a^2/2-b) * v^2 + Complex.ofReal (a^3/6-b*a+j) * v^3 +
    (quadCoef a b j q:ℂ) * v^4

def tailCoef (a b j q : ℝ) (v : ℂ) : ℂ :=
  let N := (j:ℂ) - v*q
  let M := -(b:ℂ) + v*N
  let L := slope a b j q v
  (-2*a*q + N*(M-b))/2 + (3*(a:ℂ)^2*N + 3*a*M^2 + v*M^3)/6 +
    M*(L^3 + a*L^2 + (a:ℂ)^2*L + (a:ℂ)^3)/24

set_option maxHeartbeats 800000 in
lemma exp_jet_alg (a b j q : ℝ) (v : ℂ) :
    ∑ n ∈ range 5, (v*slope a b j q v)^n / (n.factorial:ℂ) =
      jet a b j q v + v^5 * tailCoef a b j q v := by
  norm_num [sum_range_succ,Nat.factorial,jet,quadCoef,tailCoef,slope]
  push_cast
  ring

lemma exp_err {x y : ℂ} {s D B : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hD : 0 ≤ D) (hB : 0 ≤ B) (he : ‖x-y‖ ≤ D * s^5) (hy : ‖y‖ ≤ B*s) :
    ‖Complex.exp x - ∑ n ∈ range 5, y^n / (n.factorial:ℂ)‖ ≤
      (D * exp D * exp B + B^5 * exp B) * s^5 := by
  have h₁ : ‖x-y‖ ≤ D := he.trans (mul_le_of_le_one_right hD (pow_le_one₀ hs hs'))
  have h₂ : ‖y‖ ≤ B := hy.trans (mul_le_of_le_one_right hB hs')
  have hu : ‖Complex.exp y‖ ≤ exp B := by
    rw [Complex.norm_exp]
    exact exp_le_exp.mpr (y.re_le_norm.trans h₂)
  have hv := Complex.norm_exp_sub_sum_le_norm_mul_exp (x-y) 1
  simp only [range_one,sum_singleton,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,pow_one] at hv
  have hx : ‖Complex.exp x - Complex.exp y‖ ≤ D*s^5 * exp D * exp B := by
    rw [show Complex.exp x - Complex.exp y = (Complex.exp (x-y) - 1)*Complex.exp y by
          rw [sub_mul,← Complex.exp_add,sub_add_cancel,one_mul],norm_mul]
    exact mul_le_mul (hv.trans (mul_le_mul he (exp_le_exp.mpr h₁)
      (exp_pos _).le (by positivity))) hu (norm_nonneg _) (by positivity)
  have hz := (Complex.norm_exp_sub_sum_le_norm_mul_exp y 5).trans
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hy 5) (exp_le_exp.mpr h₂)
      (exp_pos _).le (by positivity))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp y) _).trans ?_
  rw [mul_pow] at hz
  linarith only [hx,hz]

lemma compact_bound (f : ℝ → ℂ → ℂ) (hf : Continuous (fun x : ℝ × ℂ => f x.1 x.2)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v : ℂ, ‖v‖ ≤ 2 → ‖f u v‖ ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod (isCompact_closedBall (0:ℂ) 2)).exists_bound_of_continuousOn
    (s := Set.Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:ℂ) 2) hf.continuousOn
  exact ⟨|B|,abs_nonneg _,fun u hu v hv =>
    (hB (u,v) ⟨hu,by simpa using hv⟩).trans (le_abs_self _)⟩

def center (m : Bool) (c u : ℝ) := shift m - c + u
def logCubic (m : Bool) := 4/135-constCoef m
def wCoef (m : Bool) (c u : ℝ) :=
  quadCoef (center m c u) (linCoef m) (logCubic m) (fourth m/4)
def jetPoly (m : Bool) (c u : ℝ) := jet (center m c u) (linCoef m) (logCubic m) (fourth m/4)

lemma uniform_jet (m : Bool) (c : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v : ℂ, ‖v‖ ≤ 1/2 →
      ‖Complex.exp ((↑(u-c):ℂ)*v + mainLog m v) - jetPoly m c u v‖ ≤ K * ‖v‖^5 := by
  let F (u : ℝ) := slope (center m c u) (linCoef m) (logCubic m) (fourth m/4)
  let R (u : ℝ) := tailCoef (center m c u) (linCoef m) (logCubic m) (fourth m/4)
  obtain ⟨B,hB,hs⟩ := compact_bound F (by unfold F slope center; fun_prop)
  obtain ⟨T,hT,ht⟩ := compact_bound R (by unfold R tailCoef slope center; fun_prop)
  let D := |fifth m|
  have hD : 0 ≤ D := abs_nonneg _
  refine ⟨D * exp D * exp B + B^5 * exp B + T,by positivity,?_⟩
  intro u hu v hv
  have hn : ‖v‖ ≤ 2 := by linarith
  have he : ‖(↑(u-c):ℂ)*v + mainLog m v - v*F u v‖ ≤ D*‖v‖^5 := by
    have hd : (↑(u-c):ℂ)*v + mainLog m v - v*F u v =
        mainLog m v - poly4 (shift m) (2*linCoef m) (3*(4/135-constCoef m)) (fourth m) v := by
      unfold F slope center logCubic poly4
      push_cast
      ring
    rw [hd,mul_comm D]
    exact (log_jet m hv).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  have hy : ‖v*F u v‖ ≤ B*‖v‖ := by
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hs u hu v hn) (norm_nonneg _)
  have h := exp_err (norm_nonneg _) (by linarith : ‖v‖ ≤ 1) hD hB he hy
  have hj : ∑ n ∈ range 5, (v*F u v)^n / (n.factorial:ℂ) = jetPoly m c u v + v^5*R u v :=
    exp_jet_alg _ _ _ _ _
  rw [hj] at h
  apply (norm_sub_le_norm_sub_add_norm_sub _ (jetPoly m c u v + v^5*R u v) _).trans
  rw [add_sub_cancel_left,norm_mul,norm_pow,add_mul,mul_comm T]
  exact add_le_add h (mul_le_mul_of_nonneg_left (ht u hu v hn) (by positivity))

end
end MovingThreshold

namespace MovingThreshold
noncomputable section

lemma raw_gen (m : Bool) (t : ℝ) (z : ℂ) :
    raw (arith m) z t = 1 + gen (arith m) (cutoff t) z := by
  have h : 1 ≤ cutoff t := by
    unfold cutoff
    exact Nat.le_floor (by simp [(exp_pos _).le])
  rw [raw,show Ioc 0 (cutoff t) = Icc 1 (cutoff t) by ext; simp; omega,
    ← add_sum_Ioc_eq_sum_Icc h,show Ioc 1 (cutoff t) = Icc 2 (cutoff t) by ext; simp; omega]
  simp only [weight,arith_one,Nat.cast_one,pow_zero,inv_one,mul_one,gen,div_eq_inv_mul]

def multiplier (k : ℕ) (c u : ℝ) (z : ℂ) := Complex.exp (k*z) * (exp (u-c):ℂ)

lemma model_eq (m : Bool) (k : ℕ) (c u : ℝ) (z : ℂ) :
    model k (u-c) (shift m-c+u) (linCoef m) (constCoef m) (wCoef m c u) z =
      multiplier k c u z * jetPoly m c u (z-1) := by
  unfold model multiplier jetPoly jet center logCubic wCoef basis
  simp only [center,logCubic,← add_sub_assoc,pow_zero,pow_one]
  ring

lemma multiplier_le (k : ℕ) (c : ℝ) {u : ℝ} (hu : u ≤ 1) (z : ℂ) :
    ‖multiplier k c u z‖ ≤ exp (k*z.re) * exp (1-c) := by
  rw [multiplier,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (exp_pos _).le

lemma multiplier_near (m : Bool) (k : ℕ) (c u : ℝ) (z : ℂ) :
    Complex.exp (z * (↑((k:ℝ)-c+u):ℂ)) * Complex.exp (mainLog m (z-1)) =
      multiplier k c u z * Complex.exp ((↑(u-c):ℂ)*(z-1) + mainLog m (z-1)) := by
  rw [multiplier,Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  push_cast
  congr 1
  ring

lemma damp_outer {k : ℕ} (hk : 0 < k) :
    exp (15/16*(k:ℝ)) ≤ 24576 * (exp k/(k:ℝ)^3) := by
  have h := pow_div_factorial_le_exp ((k:ℝ)/16) (by positivity) 3
  norm_num [Nat.factorial] at h
  have he := mul_le_mul_of_nonneg_left h (exp_pos (15/16*k)).le
  rw [← exp_add,show 15/16*(k:ℝ)+k/16=k by ring] at he
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [he]

lemma near_compare (m : Bool) (k : ℕ) (c u : ℝ) (hu : u ≤ 1) (ht : 0 ≤ (k:ℝ)-c+u)
    {z : ℂ} (hz : ‖z‖ = 1) (hv : ‖z-1‖ ≤ 1/2) {K : ℝ}
    (hj : ‖Complex.exp ((↑(u-c):ℂ)*(z-1) + mainLog m (z-1)) - jetPoly m c u (z-1)‖ ≤
      K * ‖z-1‖^5) :
    ‖raw (arith m) z (k-c+u) - multiplier k c u z * jetPoly m c u (z-1)‖ ≤
      5*globalLoss + exp (1-c)*K * (exp (k*z.re) * ‖z-1‖^5) := by
  have h := near_raw m hz hv ht
  rw [multiplier_near] at h
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h ?_)
  rw [← mul_sub,norm_mul]
  exact (mul_le_mul (multiplier_le k c hu z) hj (norm_nonneg _) (by positivity)).trans
    (le_of_eq (by ring))

lemma far_compare (m : Bool) (k : ℕ) (c u : ℝ) (hu : u ≤ 1) (ht : 0 ≤ (k:ℝ)-c+u)
    {z : ℂ} (hz : ‖z‖ = 1) (hv : 1/2 < ‖z-1‖) {B : ℝ} (hB : 0 ≤ B)
    (hj : ‖jetPoly m c u (z-1)‖ ≤ B) :
    ‖raw (arith m) z (k-c+u) - multiplier k c u z * jetPoly m c u (z-1)‖ ≤
      outerLoss * exp (15/16*(1-c)) * exp (15/16*k) +
      exp (1-c)*(32*B) * (exp (k*z.re) * ‖z-1‖^5) := by
  have hr : z.re ≤ 7/8 := by nlinarith [Complex.norm_sub_one_sq_eq_of_norm_eq_one hz]
  have ho : 0 ≤ outerLoss := by unfold outerLoss; linarith [loss_nn]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · rw [mul_assoc,← exp_add]
    exact (outer_bound (arith_new m) hz hr ht).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) ho)
  · have hj' : ‖jetPoly m c u (z-1)‖ ≤ 32*B*‖z-1‖^5 := by
      have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hv.le 5
      linarith only [hj,mul_le_mul_of_nonneg_left hp hB]
    rw [norm_mul]
    exact (mul_le_mul (multiplier_le k c hu z) hj' (norm_nonneg _) (by positivity)).trans
      (le_of_eq (by ring))

lemma circle (m : Bool) : CircleEstimate m (arith m) := by
  intro c
  obtain ⟨K,hK,ht⟩ := uniform_jet m c
  obtain ⟨B,hB,hb⟩ := compact_bound (jetPoly m c) (by unfold jetPoly jet quadCoef center; fun_prop)
  let A := outerLoss * exp (15/16*(1-c))
  let D := 1+5*globalLoss+A
  let E := exp (1-c)*(K+32*B)
  have ho : 0 ≤ outerLoss := by unfold outerLoss; linarith [loss_nn]
  have hA : 0 ≤ A := by unfold A; positivity
  have hD : 0 ≤ D := by unfold D; linarith [loss_nn]
  have hE : 0 ≤ E := by unfold E; positivity
  refine ⟨D*24576+E,wCoef m c,by positivity,by unfold wCoef quadCoef center; fun_prop,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop c)] with k hk hc
  intro u hu z hz
  have ht' : 0 ≤ (k:ℝ)-c+u := by linarith [hu.1]
  have hp : 1 ≤ exp (15/16*(k:ℝ)) := one_le_exp_iff.mpr (by positivity)
  let X := exp (k*z.re) * ‖z-1‖^5
  have hx : 0 ≤ X := by unfold X; positivity
  have ha : ‖raw (arith m) z (k-c+u) - multiplier k c u z * jetPoly m c u (z-1)‖ ≤
      5*globalLoss + A*exp (15/16*(k:ℝ)) + E * X := by
    by_cases hv : ‖z-1‖ ≤ 1/2
    · have h := near_compare m k c u hu.2 ht' hz hv (ht u hu _ hv)
      have ht₂ : exp (1-c)*K ≤ E := by
        unfold E
        gcongr
        linarith
      exact h.trans (add_le_add (le_add_of_nonneg_right (by positivity))
        (mul_le_mul_of_nonneg_right ht₂ hx))
    · have hv' : ‖z-1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hz,norm_one]; norm_num)
      have h := far_compare m k c u hu.2 ht' hz (lt_of_not_ge hv) hB (hb u hu _ hv')
      have ht₂ : exp (1-c)*(32*B) ≤ E := by
        unfold E
        gcongr
        linarith
      exact h.trans (add_le_add (le_add_of_nonneg_left (by linarith [loss_nn]))
        (mul_le_mul_of_nonneg_right ht₂ hx))
  rw [model_eq]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (raw (arith m) z (k-c+u)) _).trans
  refine (add_le_add (le_of_eq (b := (1:ℝ)) ?_) ha).trans ?_
  · exact (show ‖gen (arith m) (cutoff (k-c+u)) z - raw (arith m) z (k-c+u)‖ = (1:ℝ) by
      rw [raw_gen,add_comm (1:ℂ),sub_add_cancel_left,norm_neg,norm_one])
  change 1 + (5*globalLoss + A * exp (15/16*(k:ℝ)) + E * X) ≤
      (D*24576+E) * (exp k / (k:ℝ)^3 + X)
  have hle : 1 + 5*globalLoss + A*exp (15/16*(k:ℝ)) ≤ D * exp (15/16*(k:ℝ)) := by
    unfold D
    linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ 1+5*globalLoss by linarith [loss_nn])]
  have hm := hle.trans (mul_le_mul_of_nonneg_left (damp_outer hk) hD)
  linarith only [hm,mul_nonneg hD hx,mul_nonneg hE (by positivity : 0 ≤ exp k / (k:ℝ)^3)]

end
end MovingThreshold

theorem OMA.solution : type_of% @OMA.S_mo_497052.main :=
  MovingThreshold.reduce_to_circle (MovingThreshold.circle false) (MovingThreshold.circle true)
