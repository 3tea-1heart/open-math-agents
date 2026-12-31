import OMAStatements.S_finance_cds_clearing_hardness_point

namespace OMA.S_finance_cds_clearing_hardness_point

variable {n : ℕ} {r s : Fin n → ℚ} {x y : Fin n → ℕ}

private def InBox (r : Fin n → ℚ) : Prop :=
  ∀ i, 27 / 100 ≤ r i ∧ r i ≤ 73 / 100

private def Budget (N : Network n) : Prop :=
  ∀ i, N.cash i < 46 / 100 * liabilities N (fun _ => 27 / 100) i →
    (∑ k, max 0 (73 / 100 * (∑ j, N.cds j i k) - N.debt k i)) ≤
      liabilities N (fun _ => 73 / 100) i

private lemma liabilities_anti (N : Network n) (hrs : r ≤ s) (i : Fin n) :
    liabilities N s i ≤ liabilities N r i :=
  Finset.sum_le_sum fun j _ => add_le_add le_rfl <| Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_right (sub_le_sub_left (hrs k) 1) (N.cds_nonneg i j k)

private lemma cash_le_assets (N : Network n) (hr : InBox r) (i : Fin n) :
    N.cash i ≤ assets N r i := by
  have hp : ∀ j, 0 ≤ r j := fun j => le_trans (by norm_num) (hr j).1
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => add_nonneg
    (mul_nonneg (hp k) (N.debt_nonneg k i)) (mul_nonneg (by linarith [(hr k).2])
      (Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (N.cds_nonneg j i k))))

-- 同一参考银行的普通债务可以抵消一部分 CDS 收款的减少。
private lemma assets_loss (N : Network n) (hr : InBox r) (hs : InBox s)
    (hrs : r ≤ s) (i : Fin n) :
    assets N r i ≤ assets N s i +
      46 / 100 * ∑ k, max 0 (73 / 100 * (∑ j, N.cds j i k) - N.debt k i) := by
  unfold assets
  rw [add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
  have hu : ∑ j, r j * N.cds j i k ≤ ∑ j, s j * N.cds j i k :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hrs j) (N.cds_nonneg j i k)
  have hc : ∑ j, r j * N.cds j i k ≤ 73 / 100 * ∑ j, N.cds j i k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hr j).2 (N.cds_nonneg j i k)
  have := hr k
  have := hs k
  linarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ 1 - s k by linarith),
    (mul_le_mul_of_nonneg_left (le_max_of_le_right (sub_le_sub_right hc (N.debt k i)))
      (sub_nonneg.2 (hrs k))).trans (mul_le_mul_of_nonneg_right
        (show s k - r k ≤ 46 / 100 by linarith) (le_max_left 0 _))]

-- 只需比较任意两个有序状态，无需假定整个清算映射单调。
private lemma recovery_loss (N : Network n) (hN : Budget N) (hr : InBox r)
    (hs : InBox s) (hrs : r ≤ s) (i : Fin n) :
    recovery N r i ≤ recovery N s i + 46 / 100 ∨ 46 / 100 ≤ recovery N s i := by
  unfold recovery
  by_cases hls : 0 < liabilities N s i
  · have hL := liabilities_anti N hrs i
    have hlr := hls.trans_le hL
    rw [if_pos hlr, if_pos hls, ← min_add_add_right]
    by_cases hc : N.cash i < 46 / 100 * liabilities N (fun _ => 27 / 100) i
    · left
      have ha : assets N r i ≤ assets N s i + 46 / 100 * liabilities N r i := by
        linarith [assets_loss N hr hs hrs i, hN i hc, liabilities_anti N (fun j => (hr j).2) i]
      have hd := div_le_div_of_nonneg_right ha hlr.le
      rw [add_div, mul_div_cancel_right₀ _ hlr.ne'] at hd
      exact min_le_min (by norm_num) (hd.trans (add_le_add (div_le_div_of_nonneg_left
        ((N.cash_nonneg i).trans (cash_le_assets N hs i)) hls hL) le_rfl))
    · refine Or.inr (le_min (by norm_num) ((le_div_iff₀ hls).2 ?_))
      linarith [cash_le_assets N hs i, liabilities_anti N (fun j => (hs j).1) i]
  · right
    rw [if_neg hls]
    norm_num

private lemma rate_mono (h : x ≤ y) : rate x ≤ rate y := fun i => by
  unfold rate
  have := h i
  gcongr

private lemma rate_box (h : ∀ i, x i ≤ 6) : InBox (rate x) := fun i => by
  have : (x i : ℚ) ≤ 6 := mod_cast h i
  unfold rate
  constructor <;> linarith [(x i).cast_nonneg (α := ℚ)]

private lemma step_increases (N : Network n) (x : Fin n → ℕ) : x ≤ step N x := fun i => by
  unfold step; split <;> simp

private lemma step_bound (N : Network n) (hx : ∀ i, x i ≤ 6) (i) : step N x i ≤ 6 := by
  have := hx i; unfold step; split <;> omega

-- 只要尚未稳定，所有档位之和就至少等于已执行的轮数。
-- 对每次上调，直接控制此后任意更高档位向量下的误差，避免逐轮累积损失。
private lemma inv (N : Network n) (hN : Budget N) (t : ℕ) :
    let z := (step N)^[t] 0
    (∀ j, z j ≤ 6) ∧ (step N z = z ∨ t ≤ ∑ j, z j) ∧
      ∀ y, z ≤ y → (∀ j, y j ≤ 6) → ∀ i, rate z i ≤ recovery N (rate y) i + 27 / 100 := by
  induction t with
  | zero =>
    refine ⟨fun _ => Nat.zero_le _, .inr (Nat.zero_le _), fun y _ hy i => ?_⟩
    have := (N.cash_nonneg i).trans (cash_le_assets N (rate_box hy) i)
    simp [rate]
    unfold recovery
    split_ifs <;> positivity
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    generalize (step N)^[t] 0 = x at ih ⊢
    obtain ⟨hx, hp, hs⟩ := ih
    refine ⟨step_bound N hx, (eq_or_ne (step N x) x).imp (congrArg _) fun h =>
      (hp.resolve_left h).trans_lt (Fintype.sum_strictMono ((step_increases N x).lt_of_ne' h)),
      fun y hzy hy i => ?_⟩
    have hxy := (step_increases N x).trans hzy
    by_cases hu : x i < 6 ∧ rate x i + 27 / 100 < recovery N (rate x) i
    · have hz : rate (step N x) i = rate x i + 23 / 300 := by
        unfold rate step; rw [if_pos hu]; push_cast; ring
      rcases recovery_loss N hN (rate_box hx) (rate_box hy) (rate_mono hxy) i with hd | hf
      · linarith [hu.2]
      · linarith [(rate_box (step_bound N hx) i).2]
    · have hz : rate (step N x) i = rate x i := by unfold rate step; rw [if_neg hu]
      exact hz.trans_le (hs y hxy hy i)

end OMA.S_finance_cds_clearing_hardness_point

open OMA.S_finance_cds_clearing_hardness_point in
theorem OMA.solution : type_of% @OMA.S_finance_cds_clearing_hardness_point.main := by
  intro n N hN
  have h := inv N hN (6 * n)
  generalize (step N)^[6 * n] 0 = z at h ⊢
  obtain ⟨hz, hp, hs⟩ := h
  intro r i
  have hb := rate_box hz i
  have hu := hs z le_rfl hz i
  have hl : recovery N (rate z) i ≤ rate z i + 27 / 100 := by
    by_contra! h
    have hi : z i < 6 := (hz i).lt_of_ne fun e => h.not_ge <| by
      have : rate z i = 73 / 100 := by norm_num [rate, e]
      unfold recovery
      split <;> norm_num [this]
    have h1 : step N z i = z i + 1 := if_pos ⟨hi, h⟩
    have := hp.resolve_left fun e => by simp [e] at h1
    have := Fintype.sum_strictMono (Pi.lt_def.2 ⟨hz, i, hi⟩ : z < fun _ => 6)
    simp at this
    omega
  exact ⟨⟨by linarith [hb.1], by linarith [hb.2]⟩, abs_sub_le_iff.2 ⟨by linarith, by linarith⟩⟩
