import OMAStatements.S_g_mms_universal_constant
import Mathlib

/- 结合大人数保证与截去小物品后的估计。大人数情形和取最小值的引理
   改编自 @drdedge 的 g-mms-universal-constant.R1。 -/
open Finset OMA.S_g_mms_universal_constant
namespace OMA.R_g_mms_universal_constant_R2

/-- For all large numbers of agents, some constant above 7/9 can be guaranteed. -/
def H1 : Prop :=
  ∃ c : ℝ, 7/9 < c ∧ ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → 0 < n →
    ∀ v : Fin n → Fin m → ℝ, (∀ i j, 0 ≤ v i j) →
      ∃ a : Fin m → Fin n, OMA.S_g_mms_universal_constant.achieves c v a


-- 在每个有限物品集上统一选取 d，忽略价值至多 d 的物品只损失 4d。
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (G : Type) [Fintype G], ∃ d : ℝ, 0 < d ∧ 6*d < 1 ∧
    ∀ w : Fin n → G → ℝ, (∀ i g, 0 ≤ w i g) →
    (∀ i, ∃ b : G → Fin n, ∀ k, 1 ≤ ∑ g, if b g = k then w i g else 0) →
    ∃ a : G → Fin n, ∀ i, 7/9 - 4*d ≤
      ∑ g, if a g = i then (if w i g ≤ d then 0 else w i g) else 0

lemma collapse {n m : ℕ} (u : Fin m → ℝ) (p : Fin m → (Fin n → Fin n))
    (a : (Fin n → Fin n) → Fin n) (i : Fin n) :
    (∑ x, if a x = i then ∑ j ∈ univ.filter (fun j => p j = x), u j else 0) =
      bundle u (fun j => a (p j)) i := by
  rw [← sum_filter, sum_fiberwise_eq_sum_filter]
  simp [bundle]

lemma fixed (h : H2) :
    ∀ n : ℕ, 0 < n → ∃ c : ℝ, 7/9 < c ∧ ∀ m : ℕ,
    ∀ v : Fin n → Fin m → ℝ, (∀ i j, 0 ≤ v i j) →
      ∃ a : Fin m → Fin n, achieves c v a := by
  classical
  intro n hn
  let G := (Fin n → Fin n) ⊕ (Fin 6 × Fin n)
  obtain ⟨d,hd,hd',hs⟩ := h n hn G
  have he : 0 < 1-6*d := by linarith
  let c := (7/9-4*d)/(1-6*d)
  have hc : 7/9 < c := (lt_div_iff₀ he).mpr (by linarith)
  have hc0 : 0 < c := by linarith
  refine ⟨c,hc,?_⟩
  intro m v hv
  have hn' : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  have : Nonempty (Fin m → Fin n) := ⟨fun _ => ⟨0,hn⟩⟩
  have opt (i : Fin n) : ∃ P : Fin m → Fin n, ∀ b,
      univ.inf' hn' (bundle (v i) b) ≤ univ.inf' hn' (bundle (v i) P) :=
    Finite.exists_max _
  choose P hP using opt
  let t := fun i => univ.inf' hn' (bundle (v i) (P i))
  let p := fun j i => P i j
  let u (i : Fin n) (j : Fin m) := ((1-6*d)/t i) * v i j
  have hu (i j) : 0 ≤ u i j := by
    have h0 : 0 ≤ t i := le_inf' hn' _ (fun k _ => sum_nonneg (fun g _ => hv i g))
    exact mul_nonneg (div_nonneg he.le h0) (hv i j)
  let W (i : Fin n) : G → ℝ := Sum.elim
    (fun x => ∑ j ∈ univ.filter (fun j => p j = x), u i j) (fun _ => if 0 < t i then d else 1)
  have hW (i g) : 0 ≤ W i g := by
    cases g with
    | inl x => exact sum_nonneg (fun j _ => hu i j)
    | inr y => simp only [W,Sum.elim_inr]; split <;> linarith
  have hpart (i : Fin n) : ∃ b : G → Fin n, ∀ k, 1 ≤ ∑ g, if b g = k then W i g else 0 := by
    refine ⟨Sum.elim (fun x => x i) Prod.snd, fun k => ?_⟩
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    change 1 ≤ (∑ x : Fin n → Fin n, if x i = k then ∑ j ∈ univ.filter
      (fun j => p j = x), u i j else 0) + ∑ _ : Fin 6, ∑ y : Fin n,
        if y = k then (if 0 < t i then d else 1) else 0
    rw [collapse (u i) p (fun x => x i) k]
    simp only [sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    by_cases hi : 0 < t i
    · rw [if_pos hi]
      have hl : t i ≤ bundle (v i) (P i) k := inf'_le _ (mem_univ k)
      have hr := mul_le_mul_of_nonneg_left hl (div_nonneg he.le hi.le)
      rw [div_mul_cancel₀ _ hi.ne'] at hr
      change 1 ≤ bundle (u i) (P i) k + 6*d
      unfold bundle at hr ⊢
      unfold u
      rw [← mul_sum]
      linarith
    · rw [if_neg hi]
      have hnn : 0 ≤ bundle (u i) (fun j => p j i) k := sum_nonneg (fun j _ => hu i j)
      linarith
  obtain ⟨a,ha⟩ := hs W hW hpart
  let A := fun x => a (Sum.inl x)
  refine ⟨fun j => A (p j), fun i b z hz => ?_⟩
  have hzt : z ≤ t i := (le_inf' hn' _ (fun j _ => hz j)).trans (hP i b)
  have hnn : 0 ≤ bundle (v i) (fun j => A (p j)) i := sum_nonneg (fun g _ => hv i g)
  by_cases hi : 0 < t i
  · have ht := ha i
    rw [Fintype.sum_sum_type] at ht
    have hzero : (∑ y : Fin 6 × Fin n, if a (Sum.inr y) = i then
        (if W i (Sum.inr y) ≤ d then 0 else W i (Sum.inr y)) else 0) = 0 := by
      simp [W, hi]
    rw [hzero,add_zero] at ht
    have hb : 7/9 - 4*d ≤ bundle (u i) (fun j => A (p j)) i := by
      rw [← collapse (u i) p A i]
      refine ht.trans (sum_le_sum (fun x _ => ?_))
      change (if A x = i then (if W i (.inl x) ≤ d then 0 else W i (.inl x)) else 0) ≤
        if A x = i then W i (.inl x) else 0
      split_ifs <;> first | exact le_rfl | exact hW _ _
    unfold bundle u at hb
    rw [← mul_sum] at hb
    change 7/9-4*d ≤ (1-6*d)/t i * bundle (v i) (fun j => A (p j)) i at hb
    rw [div_mul_eq_mul_div, le_div_iff₀ hi] at hb
    apply (mul_le_mul_of_nonneg_left hzt hc0.le).trans
    unfold c
    rw [div_mul_eq_mul_div, div_le_iff₀ he, mul_comm _ (1-6*d)]
    exact hb
  · exact (mul_nonpos_of_nonneg_of_nonpos hc0.le (hzt.trans (le_of_not_gt hi))).trans hnn

/-- A guarantee at a constant also holds at any smaller nonnegative constant. -/
theorem achieves_mono {n m : ℕ} {α c : ℝ} {v : Fin n → Fin m → ℝ} {a : Fin m → Fin n}
    (hv : ∀ i j, 0 ≤ v i j) (h0 : 0 ≤ α) (hαc : α ≤ c)
    (h : OMA.S_g_mms_universal_constant.achieves c v a) :
    OMA.S_g_mms_universal_constant.achieves α v a := by
  intro i b z hz
  have hb : 0 ≤ OMA.S_g_mms_universal_constant.bundle (v i) a i := by
    unfold OMA.S_g_mms_universal_constant.bundle
    exact Finset.sum_nonneg (fun j _ => hv i j)
  rcases le_or_gt 0 z with hz0 | hz0
  · exact le_trans (mul_le_mul_of_nonneg_right hαc hz0) (h i b z hz)
  · nlinarith [mul_nonneg h0 (neg_nonneg.mpr hz0.le)]

/-- Finitely many constants above 7/9 have a common lower bound above 7/9. -/
theorem exists_common_bound (f : ℕ → ℝ) (c1 : ℝ) (hc1 : 7/9 < c1) (hf : ∀ n, 7/9 < f n) :
    ∀ K : ℕ, ∃ α : ℝ, 7/9 < α ∧ α ≤ c1 ∧ ∀ n, n < K → α ≤ f n := by
  intro K
  induction K with
  | zero => exact ⟨c1, hc1, le_rfl, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | succ K ih =>
    obtain ⟨α, hα, hα1, hαf⟩ := ih
    refine ⟨min α (f K), lt_min hα (hf K), le_trans (min_le_left _ _) hα1, ?_⟩
    intro n hn
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h | h
    · exact le_trans (min_le_left _ _) (hαf n h)
    · subst h
      exact min_le_right _ _

theorem main : H1 → H2 → type_of% @OMA.S_g_mms_universal_constant.main := by
  intro h1 h2
  unfold H1 at h1
  have h2 := fixed h2
  obtain ⟨c1, hc1, N, hN⟩ := h1
  choose c hc using h2
  obtain ⟨f, hf, hfc⟩ : ∃ f : ℕ → ℝ, (∀ n, 7/9 < f n) ∧ ∀ n (hn : 0 < n), f n = c n hn := by
    refine ⟨fun n => if h : 0 < n then c n h else c1, fun n => ?_, fun n hn => dif_pos hn⟩
    show 7/9 < (if h : 0 < n then c n h else c1)
    by_cases h : 0 < n
    · rw [dif_pos h]
      exact (hc n h).1
    · rw [dif_neg h]
      exact hc1
  obtain ⟨α, hα, hαc1, hαf⟩ := exists_common_bound f c1 hc1 hf N
  have hα0 : 0 ≤ α := by linarith
  refine ⟨α, hα, ?_⟩
  intro n m hn v hv
  by_cases hnN : N ≤ n
  · obtain ⟨a, ha⟩ := hN n m hnN hn v hv
    exact ⟨a, achieves_mono hv hα0 hαc1 ha⟩
  · obtain ⟨a, ha⟩ := (hc n hn).2 m v hv
    have hle : α ≤ c n hn := by
      rw [← hfc n hn]
      exact hαf n (by omega)
    exact ⟨a, achieves_mono hv hα0 hle ha⟩

end OMA.R_g_mms_universal_constant_R2

