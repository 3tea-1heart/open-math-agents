import OMAStatements.S_mo_162776

/-!
取三维空间和一阶 Whitney 拓扑。若子空间是 Baire 空间，固定一个紧初值集后，
按所有正向轨道的共同上界分层，每层都是闭集。因此在任一非空开集内，都能
找到更小的非空开集，其所有向量场在该初值集上有同一个轨道上界。

下面构造一个沿第一坐标以 10 为周期的向量场。记其余两个坐标为 y 和 z。
在每个周期内，越过第一处障碍要求 |y| > 1，越过第二处要求 |z| > 1。
两者之间 z 比 y 衰减得快，Base.ceiling 中的加权平方不等式保证原场的
正向轨道无法依次越过这两处障碍。

反过来，在原场附近取一个假想的具有共同上界的开集。Env.safe 表示对
截面右侧一切允许的修改仍满足这一上界的点。Spans 表示不能用局部常值的
两种颜色分开截面上 y 的两端。左半段停留很久的轨道出口相互靠近，右半段
至多有一个入口点永远不出去。中间的紧支撑扰动有两个参数，且不同参数给出
不同出口。删去至多一个例外参数仍保留连通性，所以 Env.step 可以把 Spans
传到下一周期。归纳得到任意远的安全点，与共同上界矛盾。
-/

open OMA.S_mo_162776 Set Filter Metric Topology
open scoped NNReal
noncomputable section

namespace Corridor

abbrev E := Space 3
abbrev V := VectorFields 3 1

local instance : TopologicalSpace V := whitneyTopology 3 1

def flow (v : V) := v.property.2.choose

lemma flow_zero (v : V) (x : E) : flow v x 0 = x :=
  (v.property.2.choose_spec.1 x).1

lemma flow_deriv (v : V) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (flow v x) (v.val (flow v x t)) (Ici t) t :=
  ((v.property.2.choose_spec.1 x).2 t ht).mono (Ici_subset_Ici.mpr ht)

lemma flow_cont (v : V) (x : E) : ContinuousOn (flow v x) (Ici 0) :=
  fun t ht => ((v.property.2.choose_spec.1 x).2 t ht).continuousWithinAt

lemma smooth (v : V) : ContDiff ℝ 1 v.val := by simpa using v.property.1

def tube (v : V) (e : ℝ) : Set V :=
  {w | ∀ k ≤ 1, ∀ x, ‖iteratedFDeriv ℝ k w.val x - iteratedFDeriv ℝ k v.val x‖ < e}

lemma tube_open (v : V) {e : ℝ} (he : 0 < e) : IsOpen (tube v e) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨v, fun _ => e, continuous_const, fun _ => he, rfl⟩

lemma tube_self (v : V) {e : ℝ} (he : 0 < e) : v ∈ tube v e := by
  intro k _ x
  simpa using he

lemma tube_dist {v w : V} {e : ℝ} (h : w ∈ tube v e) (x : E) :
    dist (w.val x) (v.val x) < e := by
  have h0 := h 0 (by decide) x
  rw [← iteratedFDeriv_sub_apply ((smooth w).of_le (by simp)).contDiffAt
    ((smooth v).of_le (by simp)).contDiffAt, norm_iteratedFDeriv_zero] at h0
  exact (dist_eq_norm ..).trans_lt h0

lemma lip (v : V) (R : ℝ) : ∃ L, LipschitzOnWith L v.val (closedBall 0 R) :=
  (smooth v).contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall ..)
    (isCompact_closedBall ..)

def confined (K : Set E) (n : ℕ) : Set V :=
  {v | ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → ‖flow v x t‖ ≤ (n : ℝ)}

lemma closed_confined (K : Set E) (n : ℕ) : IsClosed (confined K n) := by
  rw [← closure_subset_iff_isClosed]
  intro v hv x hx t ht
  by_contra! h
  obtain ⟨R,hR⟩ := v.property.2.choose_spec.2 {x} (isCompact_singleton)
  obtain ⟨L,hL⟩ := lip v (max R n)
  have H : ∀ᶠ ε in 𝓝[>] (0:ℝ), gronwallBound 0 L ε t < ‖flow v x t‖ - n := by
    apply eventually_nhdsWithin_of_eventually_nhds
    exact (gronwallBound_continuous_ε 0 L t).continuousAt.eventually
      (gt_mem_nhds (by simpa only [gronwallBound_ε0_δ0] using sub_pos.mpr h))
  obtain ⟨ε, hε, hb⟩ := (eventually_mem_nhdsWithin.and H).exists
  obtain ⟨w,hw,hw'⟩ := mem_closure_iff.mp hv _ (tube_open v hε) (tube_self v hε)
  have hh := dist_le_of_approx_trajectories_ODE_of_mem
    (v := fun _ => v.val) (s := fun _ => closedBall 0 (max R n))
    (fun _ _ => hL)
    ((flow_cont v x).mono Icc_subset_Ici_self)
    (fun s hs => flow_deriv v x hs.1)
    (εf := 0) (fun _ _ => le_of_eq (dist_self _))
    (fun s hs => mem_closedBall_zero_iff.mpr
      ((hR x (mem_singleton _) s hs.1).trans (le_max_left ..)))
    ((flow_cont w x).mono Icc_subset_Ici_self)
    (fun s hs => flow_deriv w x hs.1)
    (fun _ _ => (tube_dist hw _).le)
    (fun s hs => mem_closedBall_zero_iff.mpr ((hw' x hx s hs.1).trans (le_max_right ..)))
    (δ := 0) (by simp [flow_zero]) t ⟨ht, le_rfl⟩
  rw [zero_add, sub_zero, dist_eq_norm] at hh
  linarith [norm_sub_norm_le (flow v x t) (flow w x t), hw' x hx t ht]

lemma common_bound (h : @BaireSpace V (whitneyTopology 3 1))
    {K : Set E} (hK : IsCompact K) {U : Set V} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ (n : ℕ) (v : V), v ∈ U ∧ confined K n ∈ 𝓝 v := by
  let : BaireSpace V := h
  have cover : ⋃ n, confined K n = univ := by
    refine eq_univ_of_forall fun v => ?_
    obtain ⟨R,hR⟩ := v.property.2.choose_spec.2 K hK
    obtain ⟨n,hn⟩ := exists_nat_gt R
    exact mem_iUnion.mpr ⟨n, fun x hx t ht => (hR x hx t ht).trans hn.le⟩
  obtain ⟨v,hv',hv⟩ :=
    (dense_iUnion_interior_of_closed (closed_confined K) cover).inter_open_nonempty U hU hne
  obtain ⟨n,hn⟩ := mem_iUnion.mp hv
  exact ⟨n,v,hv',mem_interior_iff_mem_nhds.mp hn⟩



def Sol (f : E → E) (u : ℝ → E) : Prop :=
  ∀ t, HasDerivAt u (f (u t)) t

lemma Sol.cont {f u} (hu : Sol f u) : Continuous u :=
  continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt

lemma Sol.shift {f u} (hu : Sol f u) (a : ℝ) : Sol f (fun t => u (t + a)) :=
  fun t => by simpa [Function.comp_def] using
    (hu (t+a)).scomp t ((hasDerivAt_id' t).add_const a)

lemma uniqueOn {f : E → E} (hf : ContDiff ℝ 1 f) {u w : ℝ → E} {a b : ℝ}
    (hu : ContinuousOn u (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hdu : ∀ t ∈ Ico a b, HasDerivWithinAt u (f (u t)) (Ici t) t)
    (hdw : ∀ t ∈ Ico a b, HasDerivWithinAt w (f (w t)) (Ici t) t)
    (he : u a = w a) : EqOn u w (Icc a b) := by
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  obtain ⟨S,hS⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  obtain ⟨L,hL⟩ := hf.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0:E) (max R S)) (isCompact_closedBall ..)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => f)
    (s := fun _ => closedBall 0 (max R S)) (fun _ _ => hL) hu hdu
    (fun t ht => mem_closedBall_zero_iff.mpr
      ((hR t (Ico_subset_Icc_self ht)).trans (le_max_left ..))) hw hdw
    (fun t ht => mem_closedBall_zero_iff.mpr
      ((hS t (Ico_subset_Icc_self ht)).trans (le_max_right ..))) he

lemma globalSol {f : E → E} (hf : ContDiff ℝ 1 f) {B : ℝ≥0} (hB : ∀ x, ‖f x‖ ≤ B)
    (x : E) : ∃ u, u 0 = x ∧ Sol f u := by
  have h : ∀ r : ℝ≥0, ∃ u : ℝ → E, u 0 = x ∧
      ∀ t ∈ Ioo (-(r:ℝ)) r, HasDerivAt u (f (u t)) t := by
    intro r
    obtain ⟨L,hL⟩ := hf.contDiffOn.exists_lipschitzOnWith one_ne_zero
      (convex_closedBall x ((B*r : ℝ≥0) : ℝ)) (isCompact_closedBall ..)
    let a : Icc (-(r:ℝ)) r := ⟨0,neg_nonpos.mpr r.coe_nonneg, r.coe_nonneg⟩
    have hp : IsPicardLindelof (fun _ => f) a x (B*r) 0 B L :=
      ⟨fun _ _ => hL, fun _ _ => continuousOn_const, fun _ _ y _ => hB y, by simp [a]⟩
    obtain ⟨u,hu,hd⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨u,hu,fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)⟩
  choose u hu hd using h
  let r (t : ℝ) : ℝ≥0 := ‖t‖₊ + 1
  have hr (t : ℝ) : t ∈ Ioo (-(r t : ℝ)) (r t) := by
    rw [mem_Ioo, ← abs_lt]
    simp [r, Real.norm_eq_abs]
  refine ⟨fun t => u (r t) t, hu _, fun t => ?_⟩
  refine (hd (r t) t (hr t)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (hr t).1 (hr t).2] with s hs
  obtain ⟨m,hsm,hmt⟩ := exists_between (lt_min (abs_lt.mpr hs) (abs_lt.mpr (hr s)))
  have hm := (abs_nonneg _).trans_lt hsm
  have ms : s ∈ Ioo (-m) m := abs_lt.mp hsm
  have mt := hmt.trans_le (min_le_left ..)
  have mn := hmt.trans_le (min_le_right ..)
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-m) m) (f := u (r s)) (HasDerivAt.continuousOn fun y hy =>
      hd (r s) y (Icc_subset_Ioo (neg_lt_neg mn) mn hy))
  obtain ⟨S,hS⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-m) m) (f := u (r t)) (HasDerivAt.continuousOn fun y hy =>
      hd (r t) y (Icc_subset_Ioo (neg_lt_neg mt) mt hy))
  obtain ⟨L,hL⟩ := hf.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0:E) (max R S)) (isCompact_closedBall ..)
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => f) (s := fun _ => closedBall 0 (max R S))
    (fun _ _ => hL) (show (0:ℝ) ∈ Ioo (-m) m from ⟨neg_neg_of_pos hm,hm⟩)
    (fun y hy => ⟨hd (r s) y (Ioo_subset_Ioo (neg_le_neg mn.le) mn.le hy),
      mem_closedBall_zero_iff.mpr ((hR _ (Ioo_subset_Icc_self hy)).trans (le_max_left ..))⟩)
    (fun y hy => ⟨hd (r t) y (Ioo_subset_Ioo (neg_le_neg mt.le) mt.le hy),
      mem_closedBall_zero_iff.mpr ((hS _ (Ioo_subset_Icc_self hy)).trans (le_max_right ..))⟩)
    ((hu _).trans (hu _).symm) ms


lemma from_bound {f : E → E} (hf : ContDiff ℝ 1 f) {B : ℝ≥0} (hB : ∀ x, ‖f x‖ ≤ B)
    (h : ∀ K : Set E, IsCompact K → ∃ R : ℝ, ∀ u, Sol f u → u 0 ∈ K →
      ∀ t : ℝ, 0 ≤ t → ‖u t‖ ≤ R) : HasLocallyBoundedTrajectories f := by
  choose u hu hd using globalSol hf hB
  refine ⟨u,fun x => ⟨hu x, fun t _ => (hd x t).hasDerivWithinAt⟩,fun K hK => ?_⟩
  obtain ⟨R,hR⟩ := h K hK
  exact ⟨R,fun x hx => hR _ (hd x) ((hu x).symm ▸ hx)⟩

lemma follow {u : ℝ → E} {f : E → E} (hu : Sol f u) (hf : Continuous f) (v : V)
    {a b : ℝ} (hab : a ≤ b) (h : ∀ t ∈ Ioc a b, f (u t) = v.val (u t)) :
    u b = flow v (u a) (b-a) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp [flow_zero]
  have he : f (u a) = v.val (u a) := by
    have H := isClosed_eq (hf.comp hu.cont) ((smooth v).continuous.comp hu.cont)
    exact (closure_minimal (show Ioc a b ⊆ {t | f (u t) = v.val (u t)} from h) H)
      (by rw [closure_Ioc hab.ne]; exact left_mem_Icc.mpr hab.le)
  have hd : ∀ t ∈ Ico 0 (b-a), HasDerivWithinAt (fun s => u (s+a))
      (v.val (u (t+a))) (Ici t) t := by
    intro t ht
    have e : f (u (t+a)) = v.val (u (t+a)) := by
      rcases ht.1.eq_or_lt with h0 | h0
      · simpa [← h0] using he
      exact h _ ⟨by linarith,by linarith [ht.2]⟩
    rw [← e]
    exact (hu.shift a t).hasDerivWithinAt
  have e := uniqueOn (smooth v) (hu.shift a).cont.continuousOn
    ((flow_cont v (u a)).mono Icc_subset_Ici_self) hd
    (fun t ht => flow_deriv v (u a) ht.1) (by simp [flow_zero])
    (right_mem_Icc.mpr (sub_nonneg.mpr hab.le))
  simpa using e

lemma compact_change (v : V) {f : E → E} (hf : ContDiff ℝ 1 f) {B : ℝ≥0}
    (hB : ∀ x, ‖f x‖ ≤ B) {C : Set E} (hC : IsCompact C)
    (he : ∀ x ∉ C, f x = v.val x) : HasLocallyBoundedTrajectories f := by
  apply from_bound hf hB
  intro K hK
  obtain ⟨R,hR⟩ := v.property.2.choose_spec.2 _ (hK.union hC)
  refine ⟨R, fun u hu hx t ht => ?_⟩
  let T := Icc 0 t ∩ u ⁻¹' C
  by_cases hn : T.Nonempty
  · obtain ⟨s,hs,hmax⟩ := (isCompact_Icc.inter_right (hC.isClosed.preimage hu.cont)).exists_isMaxOn
      hn continuousOn_id
    rw [follow hu hf.continuous v hs.1.2 (fun a ha => he _ fun hm =>
      ha.1.not_ge (hmax (show a ∈ T from ⟨⟨hs.1.1.trans ha.1.le, ha.2⟩, hm⟩)))]
    exact hR _ (.inr hs.2) _ (sub_nonneg.mpr hs.1.2)
  · rw [follow hu hf.continuous v ht (fun a ha => he _ fun hm => hn ⟨a,⟨ha.1.le,ha.2⟩,hm⟩)]
    exact hR _ (.inl hx) _ (sub_nonneg.mpr ht)


abbrev P := ℝ × ℝ

def Paint {X : Type} [TopologicalSpace X] (S : Set X) (c : X → Bool) : Prop :=
  ∀ x ∈ S, ∀ᶠ y in 𝓝 x, y ∈ S → c y = c x

lemma Paint.cont {X : Type} [TopologicalSpace X] {S : Set X} {c : X → Bool}
    (h : Paint S c) : ContinuousOn c S := by
  intro x hx
  rw [ContinuousWithinAt, nhds_discrete Bool, tendsto_pure, eventually_nhdsWithin_iff]
  exact h x hx

lemma Paint.uniform {S : Set E} {c : E → Bool} (h : Paint S c) (hs : IsCompact S) :
    ∃ δ > 0, ∀ x ∈ S, ∀ y ∈ S, dist x y < δ → c x = c y := by
  let U (b : Bool) := interior {x | x ∈ S → c x = b}
  have hU : S ⊆ ⋃ b, U b := fun x hx =>
    mem_iUnion.mpr ⟨c x, mem_interior_iff_mem_nhds.mpr (h x hx)⟩
  obtain ⟨δ,hδ,H⟩ := lebesgue_number_lemma_of_metric hs (fun b => isOpen_interior) hU
  refine ⟨δ,hδ,fun x hx y hy hxy => ?_⟩
  obtain ⟨b,hb⟩ := H x hx
  have hu : ∀ z ∈ ball x δ, z ∈ S → c z = b :=
    fun _ hz => interior_subset (hb hz)
  exact (hu _ (mem_ball_self hδ) hx).trans
    (hu _ (mem_ball.mpr (dist_comm .. |>.trans_lt hxy)) hy).symm

def Spans (S : Set E) (a : ℝ) : Prop :=
  ∀ c : E → Bool, Paint S c →
    (∀ p ∈ S, p 1 ≤ -a → c p = false) →
    (∀ p ∈ S, a ≤ p 1 → c p = true) → False

lemma Spans.nonempty {S : Set E} {a : ℝ} (h : Spans S a) : S.Nonempty := by
  by_contra hn
  exact h (fun _ => true) (fun _ hp => (hn ⟨_,hp⟩).elim)
    (fun _ hp => (hn ⟨_,hp⟩).elim) (by simp)

lemma Spans.mono {S T : Set E} {a : ℝ} (h : Spans S a) (hst : S ⊆ T) : Spans T a := by
  intro c hc hl hr
  exact h c (fun p hp => (hc p (hst hp)).mono fun _ hh hq => hh (hst hq))
    (fun p hp => hl p (hst hp)) (fun p hp => hr p (hst hp))

lemma spans_preconnected {S : Set E} {a : ℝ} (h : IsPreconnected S)
    {p q : E} (hp : p ∈ S) (hq : q ∈ S) (hl : p 1 ≤ -a) (hr : a ≤ q 1) :
    Spans S a := by
  intro c hc hn hx
  have := h.constant hc.cont hp hq
  simp [hn p hp hl, hx q hq hr] at this

/-- 前半段的出口可以不连续地消失，但长时间后到达的出口彼此靠近。 -/
lemma Spans.contract {S T : Set E} {a b : ℝ} (h : Spans S a) (hT : IsCompact T)
    (D : Set E) (τ : E → ℝ) (g : E → E)
    (maps : ∀ x ∈ S, x ∈ D → g x ∈ T)
    (opn : ∀ x ∈ S, x ∈ D → ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ D)
    (cont : ∀ x ∈ S, x ∈ D → ContinuousWithinAt g (S ∩ D) x)
    (delay : ∀ x ∈ S, x ∉ D → ∀ t, ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ D → t ≤ τ y)
    (merge : ∀ δ > 0, ∃ t, ∀ x ∈ S, x ∈ D → t ≤ τ x →
       ∀ y ∈ S, y ∈ D → t ≤ τ y → dist (g x) (g y) < δ)
    (lo : ∀ x ∈ S, x 1 ≤ -a → x ∈ D ∧ g x 1 ≤ -b)
    (hi : ∀ x ∈ S, a ≤ x 1 → x ∈ D ∧ b ≤ g x 1) : Spans T b := by
  classical
  intro c hc hl hr
  obtain ⟨δ,hδ,H⟩ := hc.uniform hT
  obtain ⟨t,ht⟩ := merge δ hδ
  have : ∃ z : Bool, ∀ x ∈ S, x ∈ D → t ≤ τ x → c (g x) = z := by
    by_cases he : ∃ y ∈ S, y ∈ D ∧ t ≤ τ y
    · obtain ⟨y,hy,hdy,hy'⟩ := he
      exact ⟨c (g y), fun x hx hdx hx' =>
        H _ (maps x hx hdx) _ (maps y hy hdy) (ht x hx hdx hx' y hy hdy hy')⟩
    · exact ⟨false, fun x hx hdx hx' => (he ⟨x,hx,hdx,hx'⟩).elim⟩
  obtain ⟨z,hz⟩ := this
  apply h (fun x => if x ∈ D then c (g x) else z)
  · intro x hx
    by_cases hd : x ∈ D
    · have hi' := (cont x hx hd).eventually (hc _ (maps x hx hd))
      rw [eventually_nhdsWithin_iff] at hi'
      filter_upwards [opn x hx hd,hi'] with y hy hy' hys
      rw [if_pos (hy hys),if_pos hd]
      exact hy' ⟨hys,hy hys⟩ (maps y hys (hy hys))
    · filter_upwards [delay x hx hd t] with y hy hys
      rw [if_neg hd]
      split_ifs with hdy
      · exact hz y hys hdy (hy hys hdy)
      · rfl
  · intro x hx hx'
    obtain ⟨hd,hg⟩ := lo x hx hx'
    rw [if_pos hd]
    exact hl _ (maps x hx hd) hg
  · intro x hx hx'
    obtain ⟨hd,hg⟩ := hi x hx hx'
    rw [if_pos hd]
    exact hr _ (maps x hx hd) hg

lemma puncture {F : Set P} (hF : F.Subsingleton) : IsConnected Fᶜ := by
  rcases F.eq_empty_or_nonempty with h | ⟨p,hp⟩
  · rw [h,compl_empty]
    exact isConnected_univ
  rw [hF.eq_singleton_of_mem hp]
  exact isConnected_compl_singleton_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank (by simp [P, Module.finrank_prod])) p

/-- 每条参数纤维至多删去一个点，余下部分仍连通。 -/
lemma Spans.expand {S : Set E} {a : ℝ} (h : Spans S a) (D : Set (E × P))
    (bad : ∀ x ∈ S, {p : P | (x,p) ∉ D}.Subsingleton)
    (opn : ∀ x ∈ S, ∀ p, (x,p) ∈ D → ∀ᶠ y in 𝓝 x, y ∈ S → (y,p) ∈ D)
    (c : E × P → Bool) (hc : Paint ((S ×ˢ univ) ∩ D) c)
    (lo : ∀ x ∈ S, x 1 ≤ -a → ∀ p, (x,p) ∈ D → c (x,p) = false)
    (hi : ∀ x ∈ S, a ≤ x 1 → ∀ p, (x,p) ∈ D → c (x,p) = true) : False := by
  classical
  have conn (x) (hx : x ∈ S) : IsConnected {p : P | (x,p) ∈ D} := by
    have e : {p : P | (x,p) ∈ D} = {p : P | (x,p) ∉ D}ᶜ := by ext; simp
    rw [e]
    exact puncture (bad x hx)
  have ex : ∀ x, ∃ p : P, x ∈ S → (x,p) ∈ D := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨p,hp⟩ := (conn x hx).nonempty
      exact ⟨p,fun _ => hp⟩
    · exact ⟨0,fun h' => (hx h').elim⟩
  choose p hp using ex
  apply h (fun x => c (x,p x)) _ (fun x hx h' => lo x hx h' _ (hp x hx))
    (fun x hx h' => hi x hx h' _ (hp x hx))
  intro x hx
  have ht : ContinuousAt (fun y => (y,p x)) x := by fun_prop
  filter_upwards [opn x hx _ (hp x hx),
    ht.eventually (hc (x,p x) ⟨⟨hx,trivial⟩,hp x hx⟩)] with y hy he hys
  have hcont : ContinuousOn (fun q => c (y,q)) {q : P | (y,q) ∈ D} :=
    hc.cont.comp (by fun_prop : ContinuousOn (fun q => (y,q)) _)
      (fun _ hq => ⟨⟨hys,trivial⟩,hq⟩)
  exact ((conn y hys).isPreconnected.constant hcont (hp y hys) (hy hys)).trans
    (he ⟨⟨hys,trivial⟩,hy hys⟩)


lemma rise {f : ℝ → ℝ} {v t : ℝ} (hd : HasDerivAt f v t) (hv : 0 < v) :
    ∀ᶠ s in 𝓝[>] t, f t < f s := by
  filter_upwards [(hasDerivAt_iff_tendsto_slope_left_right.mp hd).2.eventually
    (lt_mem_nhds hv), self_mem_nhdsWithin] with s hs ht
  exact (slope_pos_iff_of_le (le_of_lt (show t < s from ht))).mp hs

lemma fall {f : ℝ → ℝ} {v t : ℝ} (hd : HasDerivAt f v t) (hv : v < 0) :
    ∀ᶠ s in 𝓝[>] t, f s < f t := by
  simpa using rise hd.neg (neg_pos.mpr hv)

lemma preserve {S : Set ℝ} {a b : ℝ} (hs : IsClosed S) (ha : a ∈ S)
    (h : ∀ x ∈ Ico a b, x ∈ S → ∀ᶠ y in 𝓝[>] x, y ∈ S) : Icc a b ⊆ S := by
  apply (hs.inter isClosed_Icc).Icc_subset_of_forall_exists_gt ha
  intro x hx y hy
  obtain ⟨z,hz,hz',hz''⟩ := ((h x hx.2 hx.1).and
    (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show x < y from hy))))).exists
  exact ⟨z,hz,hz',le_of_lt hz''⟩

lemma stayAbove {f : ℝ → ℝ} {a b k : ℝ} (hc : Continuous f) (ha : k ≤ f a)
    (h : ∀ x ∈ Ico a b, f x = k → ∃ v, HasDerivAt f v x ∧ 0 < v) :
    ∀ x ∈ Icc a b, k ≤ f x := by
  apply preserve (isClosed_le continuous_const hc) ha
  intro x hx he
  rcases (show k ≤ f x from he).eq_or_lt with rfl | hlt
  · obtain ⟨v,hd,hv⟩ := h x hx rfl
    exact (rise hd hv).mono fun _ hy => hy.le
  exact eventually_nhdsWithin_of_eventually_nhds ((hc.continuousAt.eventually
    (lt_mem_nhds hlt)).mono fun _ hy => le_of_lt hy)

lemma growth {f : ℝ → ℝ} {a b k : ℝ} (hc : Continuous f) (hab : a ≤ b)
    (h : ∀ x ∈ Ioo a b, ∃ v, HasDerivAt f v x ∧ k ≤ v) :
    k * (b-a) ≤ f b - f a := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have hd (x) (hx : x ∈ Ioo a b) : HasDerivAt f (deriv f x) x := by
    obtain ⟨v,hv,_⟩ := h x hx
    rwa [hv.deriv]
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope _ _ hab hc.continuousOn hd
  obtain ⟨v,hv,hv'⟩ := h x hx
  rw [hv.deriv] at hx'
  exact (le_div_iff₀ (sub_pos.mpr hab)).mp (hv'.trans_eq hx')

lemma repel {f : ℝ → ℝ} {a b : ℝ} (hc : Continuous f) (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, ∃ v, HasDerivAt f v x ∧ f x ≤ v) (ha : 0 < f a) :
    f a * (b-a) ≤ f b := by
  have hp := stayAbove (b := b) hc (le_refl (f a)) (by
    intro x hx he
    obtain ⟨v,hv,hv'⟩ := h x (Ico_subset_Icc_self hx)
    exact ⟨v,hv,by linarith⟩)
  have hg : f a * (b-a) ≤ f b - f a := growth hc hab fun x hx => by
    obtain ⟨v,hv,hv'⟩ := h x (Ioo_subset_Icc_self hx)
    exact ⟨v,hv,(hp x (Ioo_subset_Icc_self hx)).trans hv'⟩
  linarith

lemma cabs (x : E) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

lemma esq (x : E) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, add_assoc]

lemma coord {u : ℝ → E} {v : E} {t : ℝ} (hd : HasDerivAt u v t) (i : Fin 3) :
    HasDerivAt (fun s => u s i) (v i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hd

def Q (x : E) := x 1 ^ 2 + x 2 ^ 2 - x 0 ^ 2
def dQ (x v : E) := 2 * x 1 * v 1 + 2 * x 2 * v 2 - 2 * x 0 * v 0

lemma qdiff {u : ℝ → E} {v : E} {t : ℝ} (hd : HasDerivAt u v t) :
    HasDerivAt (fun s => Q (u s)) (dQ (u t) v) t := by
  simpa [Q,dQ] using! (((coord hd 1).pow 2).add ((coord hd 2).pow 2)).sub
    ((coord hd 0).pow 2)

lemma cq : Continuous Q := by unfold Q; fun_prop

lemma qle (x : E) : Q x ≤ ‖x‖ ^ 2 := by
  rw [esq, Q]
  linarith [sq_nonneg (x 0)]

lemma qexpand {x v : E}
    (h0 : |v 0 + 100*x 0| ≤ ‖x‖ / 10)
    (h1 : |v 1 - x 1| ≤ ‖x‖ / 10)
    {K : ℝ} (hK : 1 ≤ K) (h2 : |v 2 - K * x 2| ≤ ‖x‖ / 10) :
    Q x ≤ dQ x v := by
  have h (i : Fin 3) (z : ℝ) (hz : |z| ≤ ‖x‖ / 10) :
      -(‖x‖^2 / 10) ≤ x i * z := by
    have he := mul_le_mul (cabs x i) hz (abs_nonneg _) (norm_nonneg _)
    rw [← abs_mul] at he
    linarith [(abs_le.mp he).1]
  have hk := mul_le_mul_of_nonneg_right hK (sq_nonneg (x 2))
  unfold Q dQ
  linarith only [esq x, h 0 _ (show |-(v 0+100*x 0)| ≤ ‖x‖ / 10 by rwa [abs_neg]),
    h 1 _ h1, h 2 _ h2, hk, sq_nonneg ‖x‖, sq_nonneg (x 0)]

lemma qbound {u : ℝ → E} {a b R : ℝ} (hc : Continuous u) (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∃ v, HasDerivAt u v t ∧ Q (u t) ≤ dQ (u t) v)
    (ha : u a 0 = 0) (hb : ‖u b‖ ≤ R) :
    ‖u a‖ ^ 2 * (b-a) ≤ R^2 := by
  have he : Q (u a) = ‖u a‖ ^ 2 := by simp [Q,esq,ha]
  rcases (sq_nonneg ‖u a‖).eq_or_lt with hh | hh
  · rw [← hh,zero_mul]
    exact sq_nonneg _
  rw [← he]
  apply (repel (cq.comp hc) hab _ (by simpa [he] using hh)).trans
  · exact (qle _).trans (pow_le_pow_left₀ (norm_nonneg _) hb _)
  intro t ht
  obtain ⟨v,hv,hv'⟩ := h t ht
  exact ⟨_, qdiff hv, hv'⟩


lemma Sol.speed {u : ℝ → E} {f : E → E} (h : Sol f u) {B : ℝ}
    (hb : ∀ x, ‖f x‖ ≤ B) (s t : ℝ) : dist (u s) (u t) ≤ B * ‖s-t‖ := by
  rw [dist_eq_norm]
  exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (h z).hasDerivWithinAt) (fun z _ => hb _) trivial trivial

structure Family (X : Type) [TopologicalSpace X] where
  f : X → E → E
  reg : ∀ x, ContDiff ℝ 1 (f x)
  cont : Continuous (Function.uncurry f)
  B : ℝ≥0
  bd : ∀ x y, ‖f x y‖ ≤ B
  start : X → E
  init : Continuous start

namespace Family
variable {X : Type} [TopologicalSpace X] (F : Family X)

def u (x : X) := (globalSol (F.reg x) (F.bd x) (F.start x)).choose

@[simp] lemma zero (x) : F.u x 0 = F.start x :=
  (globalSol (F.reg x) (F.bd x) (F.start x)).choose_spec.1

lemma sol (x) : Sol (F.f x) (F.u x) :=
  (globalSol (F.reg x) (F.bd x) (F.start x)).choose_spec.2

lemma at_time {t : ℝ} (ht : 0 ≤ t) : Continuous (fun x => F.u x t) := by
  rw [continuous_iff_continuousAt]
  intro x
  let R := ‖F.start x‖ + 1 + F.B * t
  obtain ⟨L,hL⟩ := (F.reg x).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0:E) R) (isCompact_closedBall ..)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have cg : Continuous (fun d => gronwallBound d L d t) := by
    unfold gronwallBound
    split_ifs <;> fun_prop
  have hd : ∀ᶠ d in 𝓝[>] (0:ℝ), gronwallBound d L d t < ε :=
    eventually_nhdsWithin_of_eventually_nhds
      (cg.continuousAt.eventually (gt_mem_nhds (by simpa only [gronwallBound_ε0_δ0] using hε)))
  obtain ⟨δ,hδ,hg⟩ := (eventually_mem_nhdsWithin.and hd).exists
  have hδ' : 0 < δ := hδ
  have hf : ∀ᶠ y in 𝓝 x, ∀ z ∈ closedBall (0:E) R, dist (F.f y z) (F.f x z) < δ := by
    apply (isCompact_closedBall ..).eventually_forall_of_forall_eventually
    intro z _
    have hc : Continuous (fun p : X × E => dist (F.f p.1 p.2) (F.f x p.2)) :=
      F.cont.dist (F.reg x |>.continuous.comp continuous_snd)
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa))
  have hi := (Metric.tendsto_nhds.mp (F.init.tendsto x)) (min δ 1) (by positivity)
  filter_upwards [hf,hi] with y hy hy'
  have aux (w : X) (hw : dist (F.start w) (F.start x) ≤ 1) (s : ℝ) (hs : s ∈ Ico 0 t) :
      F.u w s ∈ closedBall (0:E) R := by
    rw [mem_closedBall_zero_iff]
    have he := (F.sol w).speed (F.bd w) s 0
    rw [zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hs.1, dist_eq_norm] at he
    rw [dist_eq_norm] at hw
    unfold R
    linarith [norm_sub_norm_le (F.u w s) (F.start w), norm_sub_norm_le (F.start w) (F.start x),
      mul_le_mul_of_nonneg_left hs.2.le F.B.coe_nonneg]
  have he := dist_le_of_approx_trajectories_ODE_of_mem
    (v := fun _ => F.f x) (s := fun _ => closedBall 0 R) (fun _ _ => hL)
    (F.sol y).cont.continuousOn
    (fun s _ => (F.sol y s).hasDerivWithinAt)
    (fun s hs => (hy _ (aux y (lt_min_iff.mp hy').2.le s hs)).le)
    (aux y (lt_min_iff.mp hy').2.le) (F.sol x).cont.continuousOn
    (fun s _ => (F.sol x s).hasDerivWithinAt)
    (εg := 0) (fun _ _ => le_of_eq (dist_self _)) (aux x (by simp))
    (δ := δ) (by simpa using (lt_min_iff.mp hy').1.le) t ⟨ht,le_rfl⟩
  rw [add_zero, sub_zero] at he
  exact he.trans_lt hg

lemma joint (x : X) {t : ℝ} (ht : 0 ≤ t) : ContinuousAt (Function.uncurry F.u) (x,t) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc : Continuous (fun p : X × ℝ =>
      F.B * ‖p.2 - t‖ + dist (F.u p.1 t) (F.u x t)) :=
    (continuous_const.mul (continuous_snd.sub continuous_const).norm).add
      (((F.at_time ht).comp continuous_fst).dist continuous_const)
  apply (hc.continuousAt.eventually (gt_mem_nhds (by simpa using hε))).mono
  intro p hp
  exact lt_of_le_of_lt ((dist_triangle _ (F.u p.1 t) _).trans
    (add_le_add_left ((F.sol p.1).speed (F.bd _) p.2 t) _)) hp

end Family


namespace Family
variable {X : Type} [TopologicalSpace X] (F : Family X) (ρ : E → ℝ)

def times (x : X) := {t : ℝ | 0 ≤ t ∧ 0 ≤ ρ (F.u x t)}
def hits := {x | (F.times ρ x).Nonempty}
def time (x : X) := sInf (F.times ρ x)
def out (x : X) := F.u x (F.time ρ x)

lemma before {x : X} {t : ℝ} (ht : 0 ≤ t) (h : t < F.time ρ x) : ρ (F.u x t) < 0 :=
  lt_of_not_ge fun hn => h.not_ge
    (csInf_le (show BddBelow (F.times ρ x) from ⟨0, fun _ hs => hs.1⟩) ⟨ht,hn⟩)

lemma first {x : X} (hc : Continuous ρ) (hx : x ∈ F.hits ρ) :
    0 ≤ F.time ρ x ∧ 0 ≤ ρ (F.out ρ x) :=
  (isClosed_Ici.inter (isClosed_le continuous_const (hc.comp (F.sol x).cont))).csInf_mem
    (s := F.times ρ x) hx ⟨0,fun _ hs => hs.1⟩

lemma upTo {x : X} (hc : Continuous ρ) (h0 : ρ (F.start x) ≤ 0) {t : ℝ}
    (ht : t ∈ Icc 0 (F.time ρ x)) : ρ (F.u x t) ≤ 0 := by
  rcases ht.1.eq_or_lt with he | he
  · simpa [← he] using h0
  apply le_of_tendsto (f := fun s => ρ (F.u x s))
    (((hc.comp (F.sol x).cont).continuousAt).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio t)))
  filter_upwards [Ioo_mem_nhdsLT he] with s hs
  exact (F.before ρ hs.1.le (hs.2.trans_le ht.2)).le

lemma later (hc : Continuous ρ) {x : X} {a : ℝ}
    (h : ∀ t ∈ Icc 0 a, ρ (F.u x t) < 0) :
    ∀ᶠ y in 𝓝 x, y ∈ F.hits ρ → a < F.time ρ y := by
  have H : ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc 0 a, ρ (F.u y t) < 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    exact (hc.continuousAt.comp (F.joint x ht.1)).eventually (gt_mem_nhds (h t ht))
  filter_upwards [H] with y hy hh
  have he := F.first ρ hc hh
  exact lt_of_not_ge (fun hl => he.2.not_gt (hy _ ⟨he.1,hl⟩))

lemma delayed (hc : Continuous ρ) {x : X} (hx : x ∉ F.hits ρ) (a : ℝ) :
    ∀ᶠ y in 𝓝 x, y ∈ F.hits ρ → a < F.time ρ y :=
  F.later ρ hc fun t ht => lt_of_not_ge fun h => hx ⟨t,ht.1,h⟩

def Cross (x : X) := ∀ᶠ t in 𝓝[>] (F.time ρ x), 0 < ρ (F.u x t)

lemma earlier (hc : Continuous ρ) {x : X} (hx : x ∈ F.hits ρ)
    (h : F.Cross ρ x) {a : ℝ} (ha : F.time ρ x < a) :
    ∀ᶠ y in 𝓝 x, y ∈ F.hits ρ ∧ F.time ρ y < a := by
  obtain ⟨s,hs,hsa⟩ := (h.and (show ∀ᶠ s in 𝓝[>] (F.time ρ x),
    s ∈ Ioo (F.time ρ x) a from Ioo_mem_nhdsGT ha)).exists
  have hs0 := (F.first ρ hc hx).1.trans hsa.1.le
  filter_upwards [((hc.comp (F.at_time hs0)).continuousAt (x := x)).eventually
    (lt_mem_nhds hs)] with y hy
  have e : s ∈ F.times ρ y := ⟨hs0,hy.le⟩
  exact ⟨⟨s,e⟩,(csInf_le ⟨0,fun _ ht => ht.1⟩ e).trans_lt hsa.2⟩

lemma stable (hc : Continuous ρ) {x : X} (hx : x ∈ F.hits ρ) (h : F.Cross ρ x) :
    (∀ᶠ y in 𝓝 x, y ∈ F.hits ρ) ∧ ContinuousAt (F.out ρ) x := by
  have ho := (F.earlier ρ hc hx h (lt_add_one _)).mono fun _ hy => hy.1
  have ht : ContinuousAt (F.time ρ) x := by
    rw [ContinuousAt, tendsto_order]
    refine ⟨fun a ha => ?_,fun a ha => (F.earlier ρ hc hx h ha).mono fun _ hy => hy.2⟩
    have H := F.later ρ hc (x := x) (a := a) fun t hs =>
      F.before ρ hs.1 (hs.2.trans_lt ha)
    exact (H.and ho).mono fun _ hy => hy.1 hy.2
  exact ⟨ho,(F.joint x (F.first ρ hc hx).1).comp (f := fun y => (y,F.time ρ y)) (continuousAt_id.prodMk ht)⟩

end Family


def plane (a : ℝ) (u : E) := u 0 - a
lemma cplane (a : ℝ) : Continuous (plane a) := by unfold plane; fun_prop

lemma Family.arrival {X : Type} [TopologicalSpace X] (F : Family X) {x : X} {a : ℝ}
    (h0 : F.start x 0 ≤ a) (h : x ∈ F.hits (plane a)) : F.out (plane a) x 0 = a := by
  have he := F.first _ (cplane a) h
  exact sub_eq_zero.mp <| le_antisymm
    (F.upTo _ (cplane a) (sub_nonpos.mpr h0) (right_mem_Icc.mpr he.1)) he.2

lemma Family.past {X : Type} [TopologicalSpace X] (F : Family X) {x : X} {a : ℝ}
    (h0 : F.start x 0 ≤ a) (h : x ∈ F.hits (plane a))
    (hd : 0 < F.f x (F.out (plane a) x) 0) : F.Cross (plane a) x := by
  have hr := rise (coord (F.sol x (F.time (plane a) x)) 0) hd
  change ∀ᶠ t in 𝓝[>] (F.time (plane a) x), F.out (plane a) x 0 < F.u x t 0 at hr
  rw [F.arrival h0 h] at hr
  exact hr.mono fun _ ht => sub_pos.mpr ht

lemma drift {f : ℝ → ℝ} {a b B : ℝ} (hc : Continuous f) (hab : a ≤ b)
    (h : ∀ t ∈ Ioo a b, ∃ v, HasDerivAt f v t ∧ |v| ≤ B) :
    |f b - f a| ≤ B * (b-a) := by
  have hp : -B * (b-a) ≤ f b - f a := growth hc hab fun t ht => by
    obtain ⟨v,hv,hv'⟩ := h t ht
    exact ⟨v,hv,(abs_le.mp hv').1⟩
  have hm : -B * (b-a) ≤ -f b - -f a := growth hc.neg hab fun t ht => by
    obtain ⟨v,hv,hv'⟩ := h t ht
    exact ⟨-v,hv.neg,neg_le_neg (abs_le.mp hv').2⟩
  rw [abs_le]
  constructor <;> linarith

lemma insideAbs {f : ℝ → ℝ} {t K v : ℝ}
    (hd : HasDerivAt f v t) (ht : |f t| ≤ K)
    (h : K ≤ |f t| → f t * v < 0) :
    ∀ᶠ s in 𝓝[>] t, |f s| ≤ K := by
  have hf := hd.continuousAt
  rcases ht.eq_or_lt with he | he
  · have hn := h he.ge
    rcases mul_neg_iff.mp hn with ⟨hp,hv⟩|⟨hp,hv⟩
    · filter_upwards [fall hd hv, eventually_nhdsWithin_of_eventually_nhds
        (hf.eventually (lt_mem_nhds hp))] with s hs hs'
      rw [abs_of_pos hs', ← he, abs_of_pos hp]
      exact hs.le
    · filter_upwards [rise hd hv, eventually_nhdsWithin_of_eventually_nhds
        (hf.eventually (gt_mem_nhds hp))] with s hs hs'
      rw [abs_of_neg hs', ← he, abs_of_neg hp]
      exact neg_le_neg hs.le
  exact eventually_nhdsWithin_of_eventually_nhds
    ((hf.abs.eventually (gt_mem_nhds he)).mono fun _ hy => le_of_lt hy)

lemma shrink {f v : ℝ → ℝ} {a b K D : ℝ}
    (hd : ∀ t, HasDerivAt f (v t) t) (hab : a ≤ b)
    (_hK : 0 < K) (hD : 0 < D)
    (h : ∀ t ∈ Icc a b, K ≤ |f t| → f t * v t ≤ -D)
    (ht : f a ^ 2 < 2 * D * (b-a)) : |f b| ≤ K := by
  have hc := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  by_contra! he
  have H : ∀ t ∈ Icc a b, K < |f t| := by
    intro t ht'
    by_contra! hu
    have hs := preserve (isClosed_le hc.abs (continuous_const (y := K))) hu
      (b := b) (fun x hx hx' => insideAbs (hd x) hx' fun hx'' =>
        (h x ⟨ht'.1.trans hx.1,hx.2.le⟩ hx'').trans_lt (neg_neg_of_pos hD))
    exact he.not_ge (hs (right_mem_Icc.mpr ht'.2))
  have hg : 2*D * (b-a) ≤ -(f b ^ 2) - -(f a ^ 2) := by
    apply growth (hc.pow 2).neg hab
    intro t ht'
    have hh := h t (Ioo_subset_Icc_self ht') (H _ (Ioo_subset_Icc_self ht')).le
    refine ⟨_,((hd t).pow 2).neg,?_⟩
    norm_num
    linarith
  linarith [sq_nonneg (f b)]

def Box (L R Y Z : ℝ) : Set E :=
  {x | L ≤ x 0 ∧ x 0 ≤ R ∧ |x 1| ≤ Y ∧ |x 2| ≤ Z}

def Slice (a Y Z : ℝ) := Box a a Y Z

lemma box_closed (L R Y Z : ℝ) : IsClosed (Box L R Y Z) := by
  simp only [Box, ofPred_and]
  repeat' first | apply IsClosed.inter | apply isClosed_le <;> fun_prop

lemma sepBound {x y : E} {L R Y Z : ℝ} (hx : x ∈ Box L R Y Z)
    (hy : y ∈ Box L R Y Z) (h : R-L ≤ 5) (hY : Y ≤ 15) (hZ : Z ≤ 15) :
    ‖x-y‖ ≤ 50 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 50),esq]
  obtain ⟨h1,h2,h3,h4⟩ := hx
  obtain ⟨h5,h6,h7,h8⟩ := hy
  simp only [abs_le] at h3 h4 h7 h8
  simp only [PiLp.sub_apply]
  have hx0 : |x 0-y 0| ≤ 5 := by rw [abs_le]; constructor <;> linarith
  have hx1 : |x 1-y 1| ≤ 30 := by rw [abs_le]; constructor <;> linarith
  have hx2 : |x 2-y 2| ≤ 30 := by rw [abs_le]; constructor <;> linarith
  linarith [sq_le_sq.mpr (hx0.trans (le_abs_self _)),
    sq_le_sq.mpr (hx1.trans (le_abs_self _)),sq_le_sq.mpr (hx2.trans (le_abs_self _))]

lemma box_compact (a Y Z : ℝ) (hY : Y ≤ 15) (hZ : Z ≤ 15) :
    IsCompact (Slice a Y Z) := by
  rcases (Slice a Y Z).eq_empty_or_nonempty with he|⟨x,hx⟩
  · rw [he]; exact isCompact_empty
  exact (isCompact_closedBall x 50).of_isClosed_subset (box_closed ..) fun y hy =>
    mem_closedBall.mpr (by rw [dist_eq_norm]; exact sepBound hy hx (by linarith) hY hZ)

def Near (f g : E → E) : Prop :=
  (∀ x i, |f x i - g x i| ≤ 1/10000) ∧
  (∀ x y i, |(f x i - f y i) - (g x i - g y i)| ≤ ‖x-y‖/10000)

lemma tube_near {v w : V} (h : w ∈ tube v (1/10000)) : Near w.val v.val := by
  have hs : ∀ x, ‖fderiv ℝ (w.val - v.val) x‖ < 1/10000 := by
    intro x
    have he := h 1 le_rfl x
    rw [← iteratedFDeriv_sub_apply (smooth w).contDiffAt (smooth v).contDiffAt,
      norm_iteratedFDeriv_one] at he
    exact he
  refine ⟨fun x i => (cabs (w.val x - v.val x) i).trans
    (by rw [← dist_eq_norm]; exact (tube_dist h _).le),fun x y i => ?_⟩
  have he := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => ((smooth w).sub (smooth v)).differentiable one_ne_zero z)
    (fun z _ => (hs z).le) (mem_univ y) (mem_univ x)
  have hh := (cabs _ i).trans he
  simp only [PiLp.sub_apply] at hh
  rw [show w.val x i - w.val y i - (v.val x i - v.val y i) =
    w.val x i - v.val x i - (w.val y i - v.val y i) by ring]
  linarith


open Real (smoothTransition)
open Real.smoothTransition (zero_of_nonpos one_of_one_le)

def drive (x y : ℝ) :=
  100 * (x + 10 * smoothTransition (-x-1) + 100 * smoothTransition (y^2-1))

lemma drive_lin {x y : ℝ} (hx : -1 ≤ x) (hy : |y| ≤ 1) : drive x y = 100*x := by
  have h := sq_le_sq.mpr (hy.trans (le_abs_self _))
  rw [drive, zero_of_nonpos (x := -x-1) (by linarith),
    zero_of_nonpos (x := y^2-1) (by linarith)]
  ring

lemma drive_force {x y : ℝ} (hx : -4 ≤ x) (hy : 2 ≤ |y|) : 9000 ≤ drive x y := by
  have h : (2:ℝ)^2 ≤ y^2 := sq_le_sq.mpr (by simpa using hy)
  rw [drive,one_of_one_le (x := y^2-1) (by linarith)]
  linarith [Real.smoothTransition.nonneg (-x-1)]

lemma drive_pos {x : ℝ} (h : x ∈ Icc (-4:ℝ) (-2) ∨ 1 ≤ x) (y : ℝ) :
    100 ≤ drive x y := by
  unfold drive
  rcases h with ⟨h,h'⟩|h
  · rw [one_of_one_le (x := -x-1) (by linarith)]
    linarith [Real.smoothTransition.nonneg (y^2-1)]
  linarith [Real.smoothTransition.nonneg (y^2-1),Real.smoothTransition.nonneg (-x-1)]

lemma drive_max {x : ℝ} (h : x ≤ 2) (y : ℝ) : drive x y ≤ 11200 := by
  unfold drive
  linarith [Real.smoothTransition.le_one (y^2-1),Real.smoothTransition.le_one (-x-1)]

def damp : ℝ := 10000000000000

def leftBox (a : ℝ) := Box (a-3) (a+1) 12 12
def rightBox (a : ℝ) := Box (a+2) (a+6) 12 12

structure Cell (g : E → E) (a : ℝ) : Prop where
  left : ∀ x ∈ leftBox a,
    g x 0 = drive (x 0 - a) (x 1) ∧ g x 1 = -x 1 ∧ g x 2 = -damp * x 2
  right : ∀ x ∈ rightBox a,
    g x 0 = drive (a+3 - x 0) (x 2) ∧ g x 1 = x 1 ∧ g x 2 = x 2
  link : ∀ x : E, (x 0 ∈ Icc (a+1) (a+2) ∨ x 0 ∈ Icc (a+6) (a+7)) →
    |x 1| ≤ 12 → |x 2| ≤ 12 →
    100 ≤ g x 0 ∧ |g x 1| ≤ |x 1| ∧ x 2 * g x 2 ≤ x 2 ^ 2
  flat : ∀ x ∈ Box (a+5/4) (a+7/4) 12 12, g x 0 = 100 ∧ g x 1 = 0 ∧ g x 2 = 0

structure Base (g : E → E) : Prop where
  reg : ContDiff ℝ 1 g
  bd : ∃ B : ℝ≥0, ∀ x, ‖g x‖ ≤ B
  cells : ∀ n : ℤ, Cell g (10*n)
  stop : ∀ x : E, 20 ≤ |x 1| ∨ 20 ≤ |x 2| → g x 1 = 0 ∧ g x 2 = 0
  wall : ∀ n : ℤ, ∀ x : E, x 0 = 10*n+7/4 → 100 ≤ g x 0
  edge : ∀ n : ℤ, ∀ x : E, x 0 = 10*n-1 ∨ x 0 = 10*n+4 →
    20 ≤ |x 1| ∨ 20 ≤ |x 2| → g x = 0
  floor : ∀ n : ℤ, ∀ x : E, x 0 = 10*n-3 → g x = 0 ∨ 0 < g x 0
  gate : ∀ n : ℤ, ∀ x : E, 10*n-1 ≤ x 0 → x 0 ≤ 10*n+4 →
    ∃ c d : ℝ, g x 1 = c * x 1 ∧ g x 2 = d * x 2 ∧ d ≤ c ∧ c ≤ 1 ∧
      (x 0 ≤ 10*n+1 → c ≤ 0 ∧ g x 0 ≤ (c-d) / 1000000) ∧
      (x 0 = 10*n-1 → |x 1| ≤ 1 → g x = 0 ∨ g x 0 < 0) ∧
      (x 0 = 10*n+4 → |x 2| ≤ 1 → g x = 0 ∨ g x 0 < 0)

lemma decay_sign {x v k : ℝ} (hk : 1 ≤ k) (hx : 1/1000 ≤ |x|)
    (hv : |v - -k*x| ≤ 1/10000) : x*v ≤ -(k * x^2 / 2) := by
  have h := mul_le_mul_of_nonneg_left hv (abs_nonneg x)
  rw [← abs_mul] at h
  have h1 := mul_le_mul_of_nonneg_left hx (abs_nonneg x)
  rw [← sq, sq_abs] at h1
  linarith [(abs_le.mp h).2, mul_le_mul_of_nonneg_right hk (sq_nonneg x)]

lemma xy_sign {x v : ℝ} (hx : 1/1000 ≤ |x|)
    (hv : |v + x| ≤ 1/10000) : x*v < 0 := by
  have he := decay_sign (k := 1) le_rfl (v := v) hx (by simpa using hv)
  have h := sq_le_sq.mpr (by simpa using hx : |(1/1000:ℝ)| ≤ |x|)
  linarith

lemma z_sign {x v : ℝ} (hx : 1/1000 ≤ |x|)
    (hv : |v - -damp*x| ≤ 1/10000) : x*v ≤ -1000000 := by
  have he := decay_sign (by norm_num [damp] : 1 ≤ damp) hx hv
  have h := sq_le_sq.mpr (by simpa using hx : |(1/1000:ℝ)| ≤ |x|)
  unfold damp at he
  linarith

namespace Cell
variable {a : ℝ} {f g : E → E} (C : Cell g a) (N : Near f g)
include C N

lemma left_est {p : E} (hp : p ∈ leftBox a) :
    |f p 0 - drive (p 0 - a) (p 1)| ≤ 1/10000 ∧
    |f p 1 + p 1| ≤ 1/10000 ∧ |f p 2 - -damp*p 2| ≤ 1/10000 := by
  obtain ⟨e0,e1,e2⟩ := C.left p hp
  exact ⟨e0 ▸ N.1 p 0,by simpa [e1] using N.1 p 1,e2 ▸ N.1 p 2⟩

lemma right_est {p : E} (hp : p ∈ rightBox a) :
    |f p 0 - drive (a+3-p 0) (p 2)| ≤ 1/10000 ∧
    |f p 1 - p 1| ≤ 1/10000 ∧ |f p 2 - p 2| ≤ 1/10000 := by
  obtain ⟨e0,e1,e2⟩ := C.right p hp
  exact ⟨e0 ▸ N.1 p 0,e1 ▸ N.1 p 1,e2 ▸ N.1 p 2⟩

lemma left_keep {u : ℝ → E} (hu : Sol f u) (h0 : u 0 ∈ Slice (a-3) 10 10)
    {t : ℝ} (h : ∀ s ∈ Icc 0 t, u s 0 ≤ a+1) :
    ∀ s ∈ Icc 0 t, u s ∈ leftBox a := by
  obtain ⟨h1,h2,h3,h4⟩ := h0
  have hs : IsClosed {s | u s ∈ leftBox a} :=
    (box_closed ..).preimage hu.cont
  apply preserve hs ⟨h1,by linarith,by linarith,by linarith⟩
  intro x hx hp
  change u x ∈ leftBox a at hp
  obtain ⟨hX,hY,hZ⟩ := C.left_est N hp
  have he : ∀ᶠ s in 𝓝[>] x, a-3 ≤ u s 0 := by
    rcases hp.1.eq_or_lt with e|e
    · have hw := drive_pos (Or.inl (show u x 0-a ∈ Icc (-4:ℝ) (-2) from
        ⟨by linarith,by linarith⟩)) (u x 1)
      have hh : 0 < f (u x) 0 := by linarith [(abs_le.mp hX).1]
      exact (rise (coord (hu x) 0) hh).mono fun _ hz => e.le.trans hz.le
    exact eventually_nhdsWithin_of_eventually_nhds
      (((coord (hu x) 0).continuousAt.eventually (lt_mem_nhds e)).mono fun _ hz => le_of_lt hz)
  have hY' := insideAbs (coord (hu x) 1) hp.2.2.1
    (fun hh => xy_sign (by linarith) hY)
  have hZ' := insideAbs (coord (hu x) 2) hp.2.2.2
    (fun hh => (z_sign (by linarith) hZ).trans_lt (by norm_num))
  filter_upwards [he,hY',hZ',Ioo_mem_nhdsGT hx.2] with y hy hy1 hy2 hxy
  exact ⟨hy,h y ⟨hx.1.trans hxy.1.le,hxy.2.le⟩,hy1,hy2⟩

end Cell


lemma Sol.coordCont {u f} (hu : Sol f u) (i : Fin 3) :
    Continuous (fun t => u t i) :=
  continuous_iff_continuousAt.mpr fun t => (coord (hu t) i).continuousAt

lemma stayBelow {f : ℝ → ℝ} {a b k : ℝ} (hc : Continuous f) (ha : f a ≤ k)
    (h : ∀ x ∈ Ico a b, f x = k → ∃ v, HasDerivAt f v x ∧ v < 0) :
    ∀ x ∈ Icc a b, f x ≤ k := by
  have H := stayAbove (b := b) hc.neg (neg_le_neg ha) fun x hx he => by
    obtain ⟨v,hv,hv'⟩ := h x hx (neg_injective he)
    exact ⟨-v,hv.neg,neg_pos.mpr hv'⟩
  exact fun x hx => le_of_neg_le_neg (H x hx)

namespace Cell
variable {a : ℝ} {f g : E → E} (C : Cell g a) (N : Near f g)
include C N

lemma left_drift {u} (hu : Sol f u) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc 0 t, u s ∈ leftBox a) : |u t 1 - u 0 1| ≤ 13*t := by
  have H := drift (hu.coordCont 1) ht (B := 13) fun s hs => by
    have hp := h s (Ioo_subset_Icc_self hs)
    refine ⟨_,coord (hu s) 1,?_⟩
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hp.2.2.1,abs_le.mp (C.left_est N hp).2.1]
  simpa using H

lemma left_fast {u} (hu : Sol f u) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc 0 t, u s ∈ leftBox a) (hy : 4 ≤ |u 0 1|) : t < 1/100 := by
  by_contra! h'
  have he : 8000 * ((1/100:ℝ) - 0) ≤ u (1/100) 0 - u 0 0 := by
    apply growth (hu.coordCont 0) (by norm_num)
    intro s hs
    have hst := (Ioo_subset_Icc_self hs).2.trans h'
    have hp := h s ⟨hs.1.le,hst⟩
    have hd := C.left_drift N hu hs.1.le (fun r hr => h r ⟨hr.1,hr.2.trans hst⟩)
    have hv : 2 ≤ |u s 1| := by
      have ha := abs_sub_abs_le_abs_sub (u 0 1) (u s 1)
      rw [abs_sub_comm] at ha
      linarith [hs.2]
    refine ⟨_,coord (hu s) 0,?_⟩
    linarith [(abs_le.mp (C.left_est N hp).1).1,
      drive_force (show -4 ≤ u s 0 - a by linarith [hp.1]) hv]
  linarith [(h (1/100) ⟨by norm_num,h'⟩).2.1,(h 0 (left_mem_Icc.mpr ht)).1]

lemma left_size {u} (hu : Sol f u) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc 0 t, u s ∈ leftBox a)
    (h0 : u 0 ∈ Slice (a-3) 10 10) (he : u t 0 = a+1) :
    |u t 1| ≤ 10 ∧ |u t 2| ≤ 1/1000 := by
  constructor
  · have H := preserve (isClosed_le (hu.coordCont 1).abs (continuous_const (y := 10)))
      h0.2.2.1 (b := t) fun s hs hh => insideAbs (coord (hu s) 1) hh
        (fun hy => xy_sign (by linarith) (C.left_est N (h s (Ico_subset_Icc_self hs))).2.1)
    exact H (right_mem_Icc.mpr ht)
  · have hb : -12000 * (t-0) ≤ -u t 0 - -u 0 0 := by
      apply growth (hu.coordCont 0).neg ht
      intro s hs
      have hp := h s (Ioo_subset_Icc_self hs)
      refine ⟨_,(coord (hu s) 0).neg,?_⟩
      linarith [(abs_le.mp (C.left_est N hp).1).2,
        drive_max (show u s 0-a ≤ 2 by linarith [hp.2.1]) (u s 1)]
    exact shrink (fun s => coord (hu s) 2) ht (by norm_num) (by norm_num : (0:ℝ)<1000000)
      (fun s hs hz => z_sign hz (C.left_est N (h s hs)).2.2)
      (by linarith [h0.2.1,sq_le_sq.mpr (h0.2.2.2.trans (le_abs_self _))])

lemma left_late {u} (hu : Sol f u) {t : ℝ}
    (h : ∀ s ∈ Icc 0 t, u s ∈ leftBox a)
    (he : u t 0 = a+1) {s : ℝ} (hs : s ∈ Icc 200 t) :
    g (u s) 0 = 100 * (u s 0 - a) := by
  have small (q) (hq : q ∈ Icc 200 t) : |u q 1| ≤ 1 := by
    apply shrink (a := 0) (fun r => coord (hu r) 1) (by linarith [hq.1]) one_pos
      (by norm_num : (0:ℝ)<1/2)
    · intro r hr hh
      have hp := h r ⟨hr.1,hr.2.trans hq.2⟩
      have hv := (C.left_est N hp).2.1
      have hd := decay_sign (k := 1) (x := u r 1) (v := f (u r) 1)
        le_rfl (by linarith) (by simpa using hv)
      linarith [sq_le_sq.mpr (show |(1:ℝ)| ≤ |u r 1| by simpa using hh)]
    have hp := h 0 ⟨le_rfl,by linarith [hq.1,hq.2]⟩
    linarith [hq.1, sq_le_sq.mpr (hp.2.2.1.trans (le_abs_self _))]
  have hp := h s ⟨by linarith [hs.1],hs.2⟩
  rw [(C.left (u s) hp).1]
  apply drive_lin _ (small s hs)
  by_contra! hn
  have hl := stayBelow (b := t) (hu.coordCont 0)
    (show u s 0 ≤ a-1 by linarith) fun r hr hR => by
      have hq : r ∈ Icc 200 t := ⟨hs.1.trans hr.1,hr.2.le⟩
      have hX := (C.left_est N (h r ⟨by linarith [hq.1],hq.2⟩)).1
      rw [drive_lin (by linarith) (small r hq)] at hX
      exact ⟨_,coord (hu r) 0, by linarith [(abs_le.mp hX).2]⟩
  linarith [hl t (right_mem_Icc.mpr hs.2)]

lemma left_merge {u w} (hu : Sol f u) (hw : Sol f w) {t r l : ℝ}
    (h : ∀ s ∈ Icc 0 t, u s ∈ leftBox a)
    (k : ∀ s ∈ Icc 0 r, w s ∈ leftBox a)
    (he : u t 0 = a+1) (ke : w r 0 = a+1)
    (hl : 0 ≤ l) (ht : 200 + l ≤ t) (hr : 200 + l ≤ r) :
    dist (u t) (w r) ^ 2 * l ≤ 50^2 := by
  let z (s : ℝ) := u (t-s) - w (r-s)
  have hq : ∀ s ∈ Icc 0 l, ∃ v, HasDerivAt z v s ∧ Q (z s) ≤ dQ (z s) v := by
    intro s hs
    have ht' : t-s ∈ Icc 200 t := ⟨by linarith [hs.2],by linarith [hs.1]⟩
    have hr' : r-s ∈ Icc 200 r := ⟨by linarith [hs.2],by linarith [hs.1]⟩
    let p := u (t-s)
    let q := w (r-s)
    have hdu : HasDerivAt (fun b => u (t-b)) (-f p) s := by
      simpa [p,Function.comp_def] using!
        (hu (t-s)).scomp s ((hasDerivAt_id' s).const_sub t)
    have hdw : HasDerivAt (fun b => w (r-b)) (-f q) s := by
      simpa [q,Function.comp_def] using!
        (hw (r-s)).scomp s ((hasDerivAt_id' s).const_sub r)
    refine ⟨_, hdu.sub hdw, ?_⟩
    have h0 := C.left_late N hu h he ht'
    have k0 := C.left_late N hw k ke hr'
    obtain ⟨-,h1,h2⟩ := C.left p (h _ ⟨by linarith [ht'.1],ht'.2⟩)
    obtain ⟨-,k1,k2⟩ := C.left q (k _ ⟨by linarith [hr'.1],hr'.2⟩)
    change g p 0 = 100 * (p 0-a) at h0
    change g q 0 = 100 * (q 0-a) at k0
    change Q (p-q) ≤ dQ (p-q) (-f p - -f q)
    apply qexpand _ _ (by norm_num [damp] : 1 ≤ damp)
    all_goals
      simp only [PiLp.sub_apply,PiLp.neg_apply,abs_le]
      first
      | have H := abs_le.mp (N.2 p q 0)
        rw [h0,k0] at H
        constructor <;> linarith only [H.1,H.2,norm_nonneg (p-q)]
      | have H := abs_le.mp (N.2 p q 1)
        rw [h1,k1] at H
        constructor <;> linarith only [H.1,H.2,norm_nonneg (p-q)]
      | have H := abs_le.mp (N.2 p q 2)
        rw [h2,k2] at H
        constructor <;> linarith only [H.1,H.2,norm_nonneg (p-q)]
  have hz : Continuous z := (hu.cont.comp (continuous_const.sub continuous_id)).sub
    (hw.cont.comp (continuous_const.sub continuous_id))
  have endz : ‖z l‖ ≤ 50 := sepBound
    (h (t-l) ⟨by linarith, by linarith⟩) (k (r-l) ⟨by linarith,by linarith⟩)
    (by linarith) (by norm_num) (by norm_num)
  simpa [z,dist_eq_norm] using qbound hz hl hq (by simp [z,he,ke]) endz

end Cell


def Patches (U : Set V) : Prop :=
  ∀ v ∈ U, ∀ w ∈ U, ∀ z : V,
    (∀ x, z.val =ᶠ[𝓝 x] v.val ∨ z.val =ᶠ[𝓝 x] w.val) → z ∈ U

lemma patch_nhds {v : V} {U : Set V} (hU : U ∈ 𝓝 v) :
    ∃ W ∈ 𝓝 v, W ⊆ U ∧ Patches W := by
  obtain ⟨O,hO,ho,hv⟩ := mem_nhds_iff.mp hU
  suffices ∃ W ∈ 𝓝 v, W ⊆ O ∧ Patches W by
    obtain ⟨W,hw,hs,hp⟩ := this
    exact ⟨W,hw,hs.trans hO,hp⟩
  clear hO
  change TopologicalSpace.GenerateOpen
    {s | ∃ (w : V) (e : E → ℝ), Continuous e ∧ (∀ x, 0 < e x) ∧
      s = {u | ∀ k ≤ 1, ∀ x, ‖iteratedFDeriv ℝ k u.val x -
        iteratedFDeriv ℝ k w.val x‖ < e x}} O at ho
  induction ho with
  | basic s hs =>
    refine ⟨s,(show IsOpen s from TopologicalSpace.isOpen_generateFrom_of_mem hs).mem_nhds hv,
      Subset.rfl,?_⟩
    obtain ⟨w,e,_,_,rfl⟩ := hs
    intro v hv u hu z hz k hk x
    rcases hz x with h|h
    · rw [(h.iteratedFDeriv ℝ k).eq_of_nhds]
      exact hv k hk x
    · rw [(h.iteratedFDeriv ℝ k).eq_of_nhds]
      exact hu k hk x
  | univ => exact ⟨univ,univ_mem,Subset.rfl,fun _ _ _ _ _ _ => trivial⟩
  | inter s t _ _ ih ik =>
    obtain ⟨W,hw,hs,hp⟩ := ih hv.1
    obtain ⟨Y,hy,ht,hq⟩ := ik hv.2
    exact ⟨W ∩ Y,inter_mem hw hy, inter_subset_inter hs ht,fun v hv u hu z hz =>
      ⟨hp v hv.1 u hu.1 z hz,hq v hv.2 u hu.2 z hz⟩⟩
  | sUnion S _ ih =>
    obtain ⟨s,hs,hvs⟩ := mem_sUnion.mp hv
    obtain ⟨W,hw,ht,hp⟩ := ih s hs hvs
    exact ⟨W,hw,ht.trans (subset_sUnion_of_mem hs),hp⟩

structure Env where
  g : E → E
  v : V
  W : Set V
  nb : W ∈ 𝓝 v
  patch : Patches W
  near : ∀ w ∈ W, Near w.val g
  B : ℝ≥0
  bound : ∀ w ∈ W, ∀ x, ‖w.val x‖ ≤ B
  R : ℝ

namespace Env
variable (A : Env)

lemma mem : A.v ∈ A.W := mem_of_mem_nhds A.nb
lemma near_v : Near A.v.val A.g := A.near _ A.mem

def fixed (w : V) (hw : w ∈ A.W) : Family E where
  f _ := w.val
  reg _ := smooth w
  cont := (smooth w).continuous.comp continuous_snd
  B := A.B
  bd _ := A.bound w hw
  start := id
  init := continuous_id

def F := A.fixed A.v A.mem

def agrees (a : ℝ) (w : V) := ∀ x : E, x 0 ≤ a → w.val x = A.v.val x

def safe (a : ℝ) : Set E :=
  {p | ∀ w, ∀ hw : w ∈ A.W, A.agrees a w → ∀ t : ℝ, 0 ≤ t →
      ‖(A.fixed w hw).u p t‖ ≤ A.R}

def zone (a Y Z : ℝ) := A.safe a ∩ Slice a Y Z

lemma closed_safe (a : ℝ) : IsClosed (A.safe a) := by
  simp only [safe, ofPred_forall]
  repeat' apply isClosed_iInter; intro
  exact isClosed_le ((A.fixed _ _).at_time (by assumption)).norm continuous_const

lemma compact (a : ℝ) {Y Z : ℝ} (hY : Y ≤ 15) (hZ : Z ≤ 15) :
    IsCompact (A.zone a Y Z) :=
  (box_compact a _ _ hY hZ).inter_left (A.closed_safe a)

lemma safe_le {a : ℝ} {p} (hp : p ∈ A.safe a) : a ≤ p 0 → a ≤ A.R := by
  intro ha
  have hh := hp A.v A.mem (fun _ _ => rfl) 0 le_rfl
  rw [Family.zero] at hh
  exact ha.trans (((le_abs_self _).trans (cabs p 0)).trans hh)

lemma transfer {a b t : ℝ} {u f} (hu : Sol f u) (hp : u 0 ∈ A.safe a)
    (ht : 0 ≤ t)
    (glue : ∀ w, ∀ hw : w ∈ A.W, A.agrees b w → ∃ z ∈ A.W, A.agrees a z ∧
      (∀ r ∈ Icc 0 t, z.val (u r) = f (u r)) ∧
      (∀ s : ℝ, 0 ≤ s → z.val ((A.fixed w hw).u (u t) s) = w.val ((A.fixed w hw).u (u t) s))) :
    u t ∈ A.safe b := by
  intro w hw ha s hs
  obtain ⟨z,hz,hza,hzu,hzw⟩ := glue w hw ha
  let V := A.fixed z hz
  let W := A.fixed w hw
  have he : u t = V.u (u 0) t :=
    uniqueOn (smooth z) hu.cont.continuousOn (V.sol _).cont.continuousOn
      (fun r hr => by rw [hzu _ (Ico_subset_Icc_self hr)]; exact (hu r).hasDerivWithinAt)
      (fun r _ => (V.sol _ r).hasDerivWithinAt)
      (by rw [Family.zero]; rfl) (right_mem_Icc.mpr ht)
  have eq : W.u (u t) s = V.u (u 0) (s+t) :=
    uniqueOn (smooth z) (W.sol _).cont.continuousOn ((V.sol _).shift t).cont.continuousOn
      (fun r hr => by rw [hzw _ hr.1]; exact (W.sol _ r).hasDerivWithinAt)
      (fun r _ => ((V.sol _).shift t r).hasDerivWithinAt)
      (by rw [Family.zero,zero_add]; exact he) (right_mem_Icc.mpr hs)
  exact eq.symm ▸ hp z hz hza _ (add_nonneg hs ht)

end Env


namespace Env
variable (A : Env)

lemma advance {a b t : ℝ} {p : E} (hp : p ∈ A.safe a) (hab : a ≤ b)
    (ht : 0 ≤ t) (h : ∀ r ∈ Icc 0 t, A.F.u p r 0 ≤ b) : A.F.u p t ∈ A.safe b :=
  A.transfer (A.F.sol p) (a := a) (by rw [Family.zero]; exact hp) ht
    fun w hw ha => ⟨w,hw,fun x hx => ha x (hx.trans hab),
      fun r hr => ha _ (h r hr), fun _ _ => rfl⟩

lemma cross_left {a : ℝ} (C : Cell A.g a) (h : Spans (A.zone (a-3) 10 10) 4) :
    Spans (A.zone (a+1) 10 (1/1000)) 3 := by
  let S := A.zone (a-3) 10 10
  let ρ := plane (a+1)
  let H := A.F.hits ρ
  let τ := A.F.time ρ
  let G := A.F.out ρ
  have hc := cplane (a+1)
  have hu (p) : Sol A.v.val (A.F.u p) := A.F.sol p
  have init (p) (hp : p ∈ S) : A.F.u p 0 ∈ Slice (a-3) 10 10 := by
    rw [Family.zero]; exact hp.2
  have start (p) (hp : p ∈ S) : A.F.start p 0 ≤ a+1 := by
    change p 0 ≤ _
    linarith [hp.2.2.1]
  have pre (p) (hp : p ∈ S) (r) (hr : r ∈ Icc 0 (τ p)) : A.F.u p r 0 ≤ a+1 :=
    sub_nonpos.mp (A.F.upTo ρ hc (sub_nonpos.mpr (start p hp)) hr)
  have box (p) (hp : p ∈ S) := C.left_keep A.near_v (hu p) (init p hp) (pre p hp)
  have t0 (p) (hd : p ∈ H) : 0 ≤ τ p := (A.F.first ρ hc hd).1
  have arr (p) (hp : p ∈ S) (hd : p ∈ H) : G p 0 = a+1 :=
    A.F.arrival (start p hp) hd
  have stab (p) (hp : p ∈ S) (hd : p ∈ H) :
      (∀ᶠ q in 𝓝 p, q ∈ H) ∧ ContinuousAt G p := by
    apply A.F.stable ρ hc hd
    apply A.F.past (start p hp) hd
    have hb : G p ∈ leftBox a := box p hp _ (right_mem_Icc.mpr (t0 p hd))
    have he := (abs_le.mp (C.left_est A.near_v hb).1).1
    have he' := drive_pos (Or.inr (show 1 ≤ G p 0-a by linarith [arr p hp hd])) (G p 1)
    change 0 < A.v.val (G p) 0
    linarith
  have fast (p) (hp : p ∈ S) (hy : 4 ≤ |p 1|) :
      p ∈ H ∧ |G p 1 - p 1| ≤ 1 := by
    have hy' : 4 ≤ |A.F.u p 0 1| := by rw [Family.zero]; exact hy
    have hd : p ∈ H := by
      by_contra hn
      have h' : ∀ r ∈ Icc 0 (1/100:ℝ), A.F.u p r 0 ≤ a+1 :=
        fun r hr => le_of_not_gt fun he => hn ⟨r,hr.1,sub_nonneg.mpr he.le⟩
      exact (lt_irrefl _) (C.left_fast A.near_v (hu p) (by norm_num)
        (C.left_keep A.near_v (hu p) (init p hp) h') hy')
    refine ⟨hd,?_⟩
    have ht := C.left_fast A.near_v (hu p) (t0 p hd) (box p hp) hy'
    have hh := C.left_drift A.near_v (hu p) (t0 p hd) (box p hp)
    rw [Family.zero] at hh
    exact hh.trans (by linarith)
  apply h.contract (A.compact _ (by norm_num) (by norm_num)) H τ G
  · intro p hp hd
    have he := arr p hp hd
    have size := C.left_size A.near_v (hu p) (t0 p hd) (box p hp) (init p hp) he
    exact ⟨A.advance hp.1 (by linarith) (t0 p hd) (pre p hp),he.ge,he.le,size⟩
  · exact fun p hp hd => (stab p hp hd).1.mono fun _ hh _ => hh
  · exact fun p hp hd => (stab p hp hd).2.continuousWithinAt
  · exact fun p _ hd t => (A.F.delayed ρ hc hd t).mono fun _ hh _ hy => (hh hy).le
  · intro δ hδ
    let l := 2600/δ^2
    have hl : 0 < l := by unfold l; positivity
    refine ⟨200+l,fun p hp hd ht q hq he hr => ?_⟩
    have hm := C.left_merge A.near_v (hu p) (hu q) (box p hp) (box q hq)
      (arr p hp hd) (arr q hq he) hl.le ht hr
    have hh : δ^2*l = 2600 := by unfold l; field_simp
    by_contra! hn
    have hi := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le hn 2) hl.le
    exact (not_lt_of_ge (hi.trans hm)) (by rw [hh]; norm_num)
  · intro p hp hy
    obtain ⟨hd,he⟩ := fast p hp (by linarith [neg_le_abs (p 1)])
    exact ⟨hd,by linarith [(abs_le.mp he).2]⟩
  · intro p hp hy
    obtain ⟨hd,he⟩ := fast p hp (hy.trans (le_abs_self _))
    exact ⟨hd,by linarith [(abs_le.mp he).1]⟩

end Env


def Link (a L R : ℝ) : Prop :=
  L ≤ R ∧ R-L ≤ 1 ∧
    ∀ r ∈ Icc L R, r ∈ Icc (a+1) (a+2) ∨ r ∈ Icc (a+6) (a+7)

structure Ride (L R Z : ℝ) (u : ℝ → E) (t : ℝ) : Prop where
  pos : 0 ≤ t
  duration : t ≤ 1/80
  box : ∀ s ∈ Icc 0 t, u s ∈ Box L R 12 12
  finish : u t 0 = R
  dy : |u t 1 - u 0 1| ≤ 1/5
  dz : |u t 2| ≤ 2*Z

lemma moveIn {f k : ℝ → ℝ} {t v w : ℝ} (hf : HasDerivAt f v t)
    (hk : HasDerivAt k w t) (h : f t ≤ k t) (h' : f t = k t → v < w) :
    ∀ᶠ s in 𝓝[>] t, f s ≤ k s := by
  rcases h.eq_or_lt with he|he
  · have H := rise (hk.sub hf) (sub_pos.mpr (h' he))
    filter_upwards [H] with s hs
    simp only [Pi.sub_apply] at hs
    linarith
  exact eventually_nhdsWithin_of_eventually_nhds
    ((hf.continuousAt.eventually_lt hk.continuousAt he).mono fun _ hh => hh.le)

namespace Cell
variable {a L R Z : ℝ} {g f : E → E} (C : Cell g a) (N : Near f g) (J : Link a L R)
include C N J

lemma link_est {p : E} (hp : p ∈ Box L R 12 12) :
    90 ≤ f p 0 ∧ |f p 1| ≤ 13 ∧
    (0 < p 2 → f p 2 ≤ p 2 + 1/10000) ∧
    (p 2 < 0 → p 2 - 1/10000 ≤ f p 2) := by
  obtain ⟨h0,h1,h2⟩ := C.link p (J.2.2 _ ⟨hp.1,hp.2.1⟩) hp.2.2.1 hp.2.2.2
  rw [sq] at h2
  refine ⟨by linarith [(abs_le.mp (N.1 p 0)).1],?_,?_,?_⟩
  · rw [abs_le]; constructor <;>
      linarith [abs_le.mp (N.1 p 1),abs_le.mp (h1.trans hp.2.2.1)]
  · intro h
    linarith [le_of_mul_le_mul_left h2 h,(abs_le.mp (N.1 p 2)).2]
  · intro h
    have h3 : p 2 ≤ g p 2 := le_of_mul_le_mul_left (show -p 2 * p 2 ≤ -p 2 * g p 2 by linarith) (neg_pos.mpr h)
    linarith [(abs_le.mp (N.1 p 2)).1]

lemma link_keep {u} (hu : Sol f u) (hZ : 1/1000 ≤ Z) (hZ' : Z ≤ 10)
    (h0 : u 0 ∈ Slice L 11 Z) {t : ℝ} (ht : t ≤ 1/80)
    (h : ∀ s ∈ Icc 0 t, u s 0 ≤ R) :
    ∀ s ∈ Icc 0 t, u s ∈ Box L R 12 12 ∧ |u s 2| ≤ 2*Z := by
  let k (s : ℝ) := Z + 3*Z*s
  let m (s : ℝ) := 11 + 14*s
  let S := {s | L ≤ u s 0 ∧ |u s 1| ≤ m s ∧ |u s 2| ≤ k s}
  have cl : IsClosed S := by
    have h1 := hu.coordCont 1
    have h2 := hu.coordCont 2
    have h3 := hu.coordCont 0
    simp only [S,ofPred_and]
    exact (isClosed_le continuous_const h3).inter ((isClosed_le h1.abs (by unfold m; fun_prop)).inter
      (isClosed_le h2.abs (by unfold k; fun_prop)))
  have hinit : (0:ℝ) ∈ S := ⟨h0.1, by simpa [m] using h0.2.2.1, by simpa [k] using h0.2.2.2⟩
  have hb (s) (hs : s ∈ Icc 0 t) (h' : s ∈ S) :
      u s ∈ Box L R 12 12 ∧ |u s 2| ≤ 2*Z := by
    obtain ⟨h1,h2,h3⟩ := h'
    have hh := mul_le_mul_of_nonneg_left (hs.2.trans ht) (show 0 ≤ Z by linarith)
    unfold k at h3
    unfold m at h2
    exact ⟨⟨h1,h _ hs,by linarith [hs.2],by linarith⟩,by linarith⟩
  suffices Icc 0 t ⊆ S from fun s hs => hb s hs (this hs)
  apply preserve cl hinit
  intro x hx hp
  obtain ⟨hX,hY,hP,hM⟩ := C.link_est N J (hb _ (Ico_subset_Icc_self hx) hp).1
  have dm : HasDerivAt m 14 x := by
    simpa [m] using! (((hasDerivAt_id' x).const_mul (14:ℝ)).const_add (11:ℝ))
  have dk : HasDerivAt k (3*Z) x := by
    simpa [k] using! (((hasDerivAt_id' x).const_mul (3*Z)).const_add Z)
  have hxz := mul_nonneg (show 0 ≤ Z by linarith) hx.1
  have hxz' := mul_le_mul_of_nonneg_left (hx.2.le.trans ht) (show 0 ≤ Z by linarith)
  have kp : 0 < k x := by unfold k; linarith
  have km : k x + 1/10000 < 3*Z := by unfold k; linarith
  have H1 := moveIn (coord (hu x) 1) dm (abs_le.mp hp.2.1).2
    (fun _ => by linarith [(abs_le.mp hY).2])
  have H2 := moveIn (coord (hu x) 1).neg dm (neg_le.mp (abs_le.mp hp.2.1).1)
    (fun _ => by linarith [(abs_le.mp hY).1])
  have H3 := moveIn (coord (hu x) 2) dk (abs_le.mp hp.2.2).2
    (fun he => by linarith [hP (by linarith)])
  have H4 := moveIn (coord (hu x) 2).neg dk (neg_le.mp (abs_le.mp hp.2.2).1)
    (fun he => by simp only [Pi.neg_apply] at he; linarith [hM (by linarith)])
  filter_upwards [rise (coord (hu x) 0) (by linarith),H1,H2,H3,H4] with y hy h1 h2 h3 h4
  exact ⟨hp.1.trans hy.le,abs_le.mpr ⟨neg_le.mp h2,h1⟩,abs_le.mpr ⟨neg_le.mp h4,h3⟩⟩

lemma ride {X : Type} [TopologicalSpace X] (F : Family X) (x : X)
    (hu : Sol f (F.u x)) (hZ : 1/1000 ≤ Z) (hZ' : Z ≤ 10)
    (h0 : F.start x ∈ Slice L 11 Z) :
    Ride L R Z (F.u x) (F.time (plane R) x) ∧ ContinuousAt (F.out (plane R)) x := by
  have h0' : F.u x 0 ∈ Slice L 11 Z := by rwa [Family.zero]
  have hi := h0.2.1.trans J.1
  have hex : ∃ t ∈ Icc (0:ℝ) (1/80), R ≤ F.u x t 0 := by
    by_contra! hn
    have hb := C.link_keep N J hu hZ hZ' h0' (le_refl (1/80))
      (fun s hs => (hn _ hs).le)
    have he : 90 * ((1/80:ℝ)-0) ≤ F.u x (1/80) 0 - F.u x 0 0 := by
      apply growth (hu.coordCont 0) (by norm_num)
      exact fun s hs => ⟨_,coord (hu s) 0,
        (C.link_est N J (hb _ (Ioo_subset_Icc_self hs)).1).1⟩
    linarith [J.2.1,h0'.1,hn (1/80) ⟨by norm_num, le_rfl⟩]
  obtain ⟨s,hs,hR⟩ := hex
  have hm : s ∈ F.times (plane R) x := ⟨hs.1,sub_nonneg.mpr hR⟩
  have hd : x ∈ F.hits (plane R) := ⟨s,hm⟩
  have ht := (F.first _ (cplane R) hd).1
  have ht' : F.time (plane R) x ≤ 1/80 :=
    (csInf_le ⟨0,fun _ h => h.1⟩ hm).trans hs.2
  have hb := C.link_keep N J hu hZ hZ' h0' ht' fun t h =>
    sub_nonpos.mp (F.upTo _ (cplane R) (sub_nonpos.mpr hi) h)
  have he := F.arrival hi hd
  have hy := drift (hu.coordCont 1) ht (B := 13) fun r hr =>
    ⟨_,coord (hu r) 1,(C.link_est N J (hb r (Ioo_subset_Icc_self hr)).1).2.1⟩
  have hp := hb _ (right_mem_Icc.mpr ht)
  refine ⟨⟨ht,ht',fun r hr => (hb r hr).1,he,hy.trans (by linarith),hp.2⟩,
    (F.stable _ (cplane R) hd (F.past hi hd ?_)).2⟩
  have hf := (hu (F.time (plane R) x)).unique (F.sol x _)
  change 0 < F.f x (F.u x (F.time (plane R) x)) 0
  rw [← hf]
  exact lt_of_lt_of_le (by norm_num : (0:ℝ)<90) (C.link_est N J hp.1).1

end Cell


lemma Sol.back {u f} (hu : Sol f u) (t : ℝ) :
    Sol (fun p => -f p) (fun s => u (t-s)) := fun s => by
  simpa [Function.comp_def] using! (hu (t-s)).scomp s ((hasDerivAt_id' s).const_sub t)

namespace Env
variable (A : Env)
def move (R : ℝ) := A.F.out (plane R)

lemma ride {a L R Y Z : ℝ} (C : Cell A.g a) (J : Link a L R)
    (hY : Y ≤ 11) (hZ : 1/1000 ≤ Z) (hZ' : Z ≤ 10)
    {p : E} (hp : p ∈ A.zone L Y Z) :
    Ride L R Z (A.F.u p) (A.F.time (plane R) p) ∧ ContinuousAt (A.move R) p :=
  C.ride A.near_v J A.F p (A.F.sol p) hZ hZ'
    ⟨hp.2.1,hp.2.2.1,hp.2.2.2.1.trans hY,hp.2.2.2.2⟩

lemma moved {a L R Y Z D B : ℝ} (C : Cell A.g a) (J : Link a L R)
    (hY : Y ≤ 11) (hZ : 1/1000 ≤ Z) (hZ' : Z ≤ 10)
    (hD : Y + 1/5 ≤ D) (hB : 2*Z ≤ B) {p : E} (hp : p ∈ A.zone L Y Z) :
    A.move R p ∈ A.zone R D B ∧ |A.move R p 1 - p 1| ≤ 1/5 := by
  have h := (A.ride C J hY hZ hZ' hp).1
  have hd : |A.move R p 1 - p 1| ≤ 1/5 := by
    have h' := h.dy
    rw [Family.zero] at h'
    exact h'
  refine ⟨⟨A.advance hp.1 J.1 h.pos (fun r hr => (h.box _ hr).2.1),
    h.finish.ge,h.finish.le,?_,h.dz.trans hB⟩,hd⟩
  change |A.move R p 1| ≤ D
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hd,abs_le.mp hp.2.2.2.1]

lemma span_move {a L R Y Z D B l r : ℝ} (C : Cell A.g a) (J : Link a L R)
    (hY : Y ≤ 11) (hZ : 1/1000 ≤ Z) (hZ' : Z ≤ 10)
    (hD : Y + 1/5 ≤ D) (hB : 2*Z ≤ B) (hl : r + 1/5 ≤ l)
    (h : Spans (A.zone L Y Z) l) : Spans (A.zone R D B) r := by
  intro c hc hn hx
  have H := fun p (hp : p ∈ A.zone L Y Z) => A.moved C J hY hZ hZ' hD hB hp
  apply h (c ∘ A.move R)
  · intro p hp
    filter_upwards [(A.ride C J hY hZ hZ' hp).2.eventually (hc _ (H p hp).1)] with q hq hq'
    exact hq (H q hq').1
  · intro p hp he
    exact hn _ (H p hp).1 (by linarith [abs_le.mp (H p hp).2])
  · intro p hp he
    exact hx _ (H p hp).1 (by linarith [abs_le.mp (H p hp).2])

lemma move_inj {a L R Y Z : ℝ} (C : Cell A.g a) (J : Link a L R)
    (hY : Y ≤ 11) (hZ : 1/1000 ≤ Z) (hZ' : Z ≤ 10) :
    InjOn (A.move R) (A.zone L Y Z) := by
  have H : ∀ p ∈ A.zone L Y Z, ∀ q ∈ A.zone L Y Z, A.move R p = A.move R q →
      A.F.time (plane R) p ≤ A.F.time (plane R) q → p = q := by
    intro p hp q hq he hle
    let s := A.F.time (plane R) p
    let t := A.F.time (plane R) q
    have h1 := (A.ride C J hY hZ hZ' hp).1
    have h2 := (A.ride C J hY hZ hZ' hq).1
    have hu : Sol (fun p => -A.v.val p) (fun r => A.F.u p (s-r)) := (A.F.sol p).back s
    have hw : Sol (fun p => -A.v.val p) (fun r => A.F.u q (t-r)) := (A.F.sol q).back t
    have e := uniqueOn (smooth A.v).neg hu.cont.continuousOn hw.cont.continuousOn
      (fun r _ => (hu r).hasDerivWithinAt) (fun r _ => (hw r).hasDerivWithinAt)
      (by rw [sub_zero,sub_zero]; exact he) (right_mem_Icc.mpr h1.pos)
    change A.F.u p (s-s) = A.F.u q (t-s) at e
    rw [sub_self, Family.zero] at e
    change p = _ at e
    change s ≤ t at hle
    have hg : 90*((t-s)-0) ≤ A.F.u q (t-s) 0 - A.F.u q 0 0 := by
      apply growth ((A.F.sol q).coordCont 0) (sub_nonneg.mpr hle)
      intro r hr
      have hb := h2.box r ⟨hr.1.le, hr.2.le.trans (sub_le_self t h1.pos)⟩
      exact ⟨_,coord (A.F.sol q r) 0,(C.link_est A.near_v J hb).1⟩
    rw [← e, Family.zero] at hg
    change 90*((t-s)-0) ≤ p 0 - q 0 at hg
    have hh : t-s = 0 := by linarith [hp.2.2.1,hq.2.1]
    rw [hh,Family.zero] at e
    exact e
  intro p hp q hq he
  rcases le_total (A.F.time (plane R) p) (A.F.time (plane R) q) with hh|hh
  · exact H p hp q hq he hh
  exact (H q hq p hp he.symm hh).symm

end Env


def threshold (a : ℝ) (p : E) := max (p 0 - (a+6)) (|p 1| - 9)

lemma cthreshold (a : ℝ) : Continuous (threshold a) := by unfold threshold; fun_prop

lemma thr_le {a : ℝ} {p : E} :
    threshold a p ≤ 0 ↔ p 0 ≤ a+6 ∧ |p 1| ≤ 9 := by
  simp [threshold]

namespace Cell
variable {a : ℝ} {f g : E → E} (C : Cell g a) (N : Near f g)
include C N

lemma right_keep {u} (hu : Sol f u) (h0 : u 0 ∈ Slice (a+2) 11 (1/100))
    {t : ℝ} (h : ∀ r ∈ Icc 0 t, threshold a (u r) ≤ 0) :
    ∀ r ∈ Icc 0 t, u r ∈ Box (a+2) (a+6) 9 4 := by
  let k (r : ℝ) := 2 + (u r 0 - (a+2))/10
  let S := {r | a+2 ≤ u r 0 ∧ |u r 2| ≤ k r}
  have hk : Continuous k := continuous_const.add
    (((hu.coordCont 0).sub continuous_const).div_const _)
  have hs : IsClosed S := (isClosed_le continuous_const (hu.coordCont 0)).inter
    (isClosed_le (hu.coordCont 2).abs hk)
  have hi : (0:ℝ) ∈ S := ⟨h0.1,by unfold k; linarith [h0.2.2.2,h0.1]⟩
  have aux (x) (hx : x ∈ Icc 0 t) (hp : x ∈ S) : u x ∈ Box (a+2) (a+6) 9 4 := by
    obtain ⟨h1,h2⟩ := thr_le.mp (h _ hx)
    obtain ⟨h3,h4⟩ := hp
    unfold k at h4
    exact ⟨h3,h1,h2,by linarith⟩
  suffices Icc 0 t ⊆ S from fun r hr => aux _ hr (this hr)
  apply preserve hs hi
  intro r hr hp
  obtain ⟨hl,hr',hy,hz⟩ := aux _ (Ico_subset_Icc_self hr) hp
  obtain ⟨hX,_,hZ⟩ := C.right_est N
    (show u r ∈ rightBox a from ⟨hl,hr',by linarith,by linarith⟩)
  have he : ∀ᶠ s in 𝓝[>] r, a+2 ≤ u s 0 := by
    rcases hl.eq_or_lt with e|e
    · have hd := drive_pos (Or.inr (show 1 ≤ a+3-u r 0 by linarith)) (u r 2)
      exact (rise (coord (hu r) 0) (by linarith [(abs_le.mp hX).1])).mono
        fun _ hw => e.le.trans hw.le
    exact eventually_nhdsWithin_of_eventually_nhds
      (((coord (hu r) 0).continuousAt.eventually (lt_mem_nhds e)).mono fun _ hw => le_of_lt hw)
  have hd : HasDerivAt k (f (u r) 0 / 10) r :=
    (((coord (hu r) 0).sub_const _).div_const _).const_add _
  have hard : 2 ≤ |u r 2| → 8000 ≤ f (u r) 0 := by
    intro hhi
    linarith [drive_force (show -4 ≤ a+3-u r 0 by linarith) hhi, (abs_le.mp hX).1]
  have hk2 : 2 ≤ k r := by unfold k; linarith
  have up := moveIn (coord (hu r) 2) hd (abs_le.mp hp.2).2 (fun eq => by
    have hlarge := hard (by linarith [le_abs_self (u r 2)])
    linarith [abs_le.mp hZ,abs_le.mp hz])
  have dn := moveIn (coord (hu r) 2).neg hd (neg_le.mp (abs_le.mp hp.2).1) (fun eq => by
    simp only [Pi.neg_apply] at eq
    have hlarge := hard (by linarith [neg_le_abs (u r 2)])
    linarith [abs_le.mp hZ,abs_le.mp hz])
  filter_upwards [he,up,dn] with s h1 h2 h3
  exact ⟨h1,abs_le.mpr ⟨neg_le.mp h3,h2⟩⟩

lemma right_narrow {u} (hu : Sol f u)
    (h : ∀ s : ℝ, 0 ≤ s → u s ∈ rightBox a) {i : Fin 3} (hi : i = 1 ∨ i = 2)
    {t : ℝ} (ht : 0 ≤ t) : |u t i| ≤ 1 := by
  by_contra! hn
  have hd (r : ℝ) (hr : 0 ≤ r) :
      |f (u r) i - u r i| ≤ 1/10000 ∧ |u r i| ≤ 12 := by
    have hh := C.right_est N (h _ hr)
    rcases hi with rfl | rfl
    · exact ⟨hh.2.1,(h r hr).2.2.1⟩
    · exact ⟨hh.2.2,(h r hr).2.2.2⟩
  have H (r) (hr : t ≤ r) (hh : 1 ≤ u r i ^ 2) : 1 ≤ 2*u r i * f (u r) i := by
    obtain ⟨hm,hn'⟩ := hd r (ht.trans hr)
    have hp := mul_le_mul hn' hm (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at hp
    linarith [(abs_le.mp hp).1]
  have diff (r : ℝ) :
      HasDerivAt (fun s => u s i^2) (2*u r i*f (u r) i) r := by
    simpa using! (coord (hu r) i).pow 2
  have hcont : Continuous (fun s => u s i ^ 2) := (hu.coordCont i).pow _
  have ha : 1 ≤ u t i ^ 2 := by
    simpa using (sq_le_sq.mpr (show |(1:ℝ)| ≤ |u t i| by simpa using hn.le))
  have hb := stayAbove (b := t+200) hcont ha (fun r hr he =>
    ⟨_,diff r,lt_of_lt_of_le zero_lt_one (H r hr.1 he.ge)⟩)
  have hg : 1*((t+200)-t) ≤ u (t+200) i^2 - u t i^2 :=
    growth hcont (by linarith) fun r hr =>
      ⟨_,diff r,H r hr.1.le (hb _ (Ioo_subset_Icc_self hr))⟩
  have hmax := (hd (t+200) (by linarith)).2
  linarith [sq_le_sq.mpr (hmax.trans (le_abs_self _))]

lemma right_lin {u} (hu : Sol f u)
    (h : ∀ s : ℝ, 0 ≤ s → u s ∈ rightBox a) (h0 : u 0 0 = a+2)
    {t : ℝ} (ht : 0 ≤ t) : g (u t) 0 = 100*(a+3-u t 0) := by
  have he := stayBelow (b := t) (hu.coordCont 0) (show u 0 0 ≤ a+4 by linarith)
    fun r hr he => by
      have hh := (C.right_est N (h r hr.1)).1
      rw [drive_lin (by linarith) (C.right_narrow N hu h (.inr rfl) hr.1)] at hh
      exact ⟨_,coord (hu r) 0,by linarith [abs_le.mp hh]⟩
  rw [(C.right _ (h _ ht)).1]
  exact drive_lin (by linarith [he _ (right_mem_Icc.mpr ht)])
    (C.right_narrow N hu h (.inr rfl) ht)

lemma right_unique {u w} (hu : Sol f u) (hw : Sol f w)
    (h : ∀ s : ℝ, 0 ≤ s → u s ∈ rightBox a) (h0 : u 0 0 = a+2)
    (k : ∀ s : ℝ, 0 ≤ s → w s ∈ rightBox a) (k0 : w 0 0 = a+2) :
    u 0 = w 0 := by
  by_contra hn
  have hp : 0 < ‖u 0 - w 0‖^2 := by
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) _
  let l := 2600 / ‖u 0 - w 0‖^2
  have hl : 0 < l := by unfold l; positivity
  have hz : ‖u l - w l‖ ≤ 50 :=
    sepBound (h _ hl.le) (k _ hl.le) (by linarith) (by norm_num) (by norm_num)
  have he := qbound (hu.cont.sub hw.cont) hl.le (by
    intro r hr
    refine ⟨_, (hu r).sub (hw r),?_⟩
    have hX := C.right_lin N hu h h0 hr.1
    have kX := C.right_lin N hw k k0 hr.1
    obtain ⟨-,hY,hZ⟩ := C.right _ (h r hr.1)
    obtain ⟨-,kY,kZ⟩ := C.right _ (k r hr.1)
    refine qexpand ?_ ?_ (le_refl (1:ℝ)) ?_
    · have H := N.2 (u r) (w r) 0
      rw [hX,kX] at H
      simp only [PiLp.sub_apply,Pi.sub_apply]
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp H,norm_nonneg (u r-w r)]
    · have H := N.2 (u r) (w r) 1
      rw [hY,kY] at H
      exact H.trans (show ‖u r-w r‖/10000 ≤ ‖u r-w r‖/10 by linarith [norm_nonneg (u r-w r)])
    · have H := N.2 (u r) (w r) 2
      rw [hZ,kZ] at H
      rw [one_mul]
      exact H.trans (show ‖u r-w r‖/10000 ≤ ‖u r-w r‖/10 by linarith [norm_nonneg (u r-w r)]))
    (by simp [h0,k0]) hz
  change ‖u 0-w 0‖^2 * (l-0) ≤ 50^2 at he
  rw [sub_zero,show ‖u 0-w 0‖^2*l = 2600 by unfold l; exact mul_div_cancel₀ _ hp.ne'] at he
  norm_num at he

end Cell


lemma Cell.right_side {a : ℝ} {f g} (C : Cell g a) (N : Near f g)
    {u} (hu : Sol f u) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ r ∈ Icc 0 t, u r ∈ Box (a+2) (a+6) 9 4)
    (h0 : u 0 ∈ Slice (a+2) 11 (1/100))
    (he : 0 ≤ threshold a (u t)) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hi : 2 ≤ s * u 0 1) : 9 ≤ s * u t 1 := by
  let y (r : ℝ) := s * u r 1
  have cy : Continuous y := continuous_const.mul (hu.coordCont 1)
  have dy (r : ℝ) : HasDerivAt y (s * f (u r) 1) r := (coord (hu r) 1).const_mul _
  have est (r) (hr : r ∈ Icc 0 t) :
      u r ∈ rightBox a ∧ |s*f (u r) 1 - y r| ≤ 1/10000 ∧ |y r| ≤ 9 := by
    obtain ⟨h1,h2,h3,h4⟩ := h r hr
    have hb : u r ∈ rightBox a := ⟨h1,h2,by linarith,by linarith⟩
    have hd := (C.right_est N hb).2.1
    refine ⟨hb,?_,?_⟩
    · unfold y
      rw [← mul_sub,abs_mul]
      rcases hs with rfl|rfl <;> simpa using hd
    · rcases hs with rfl|rfl <;> simpa [y] using h3
  have yp := stayAbove (b := t) cy (show 2 ≤ y 0 from hi) fun r hr hy => by
    have hy' := (est r (Ico_subset_Icc_self hr)).2.1
    exact ⟨_,dy r,by linarith [abs_le.mp hy']⟩
  let k (r : ℝ) := y r / 20 - 1/50
  have dk (r) : HasDerivAt k (s*f (u r) 1 / 20) r := ((dy r).div_const _).sub_const _
  have ck : Continuous k := (cy.div_const _).sub continuous_const
  have hz : ∀ r ∈ Icc 0 t, |u r 2| ≤ k r := by
    apply preserve (isClosed_le (hu.coordCont 2).abs ck)
      (show |u 0 2| ≤ k 0 by unfold k y; linarith [h0.2.2.2])
    intro r hr hm
    obtain ⟨hb,hy,_⟩ := est r (Ico_subset_Icc_self hr)
    have hv := (C.right_est N hb).2.2
    have up := moveIn (coord (hu r) 2) (dk r) (abs_le.mp hm).2 (fun e => by
      unfold k at e
      linarith [abs_le.mp hv,abs_le.mp hy])
    have dn := moveIn (coord (hu r) 2).neg (dk r) (neg_le.mp (abs_le.mp hm).1) (fun e => by
      simp only [Pi.neg_apply,k] at e
      linarith [abs_le.mp hv,abs_le.mp hy])
    filter_upwards [up,dn] with q h1 h2
    exact abs_le.mpr ⟨neg_le.mp h2,h1⟩
  have hx := stayBelow (b := t) (hu.coordCont 0)
    (show u 0 0 ≤ a+4 by linarith [h0.2.1]) fun r hr eq => by
      obtain ⟨hb,_,hy⟩ := est r (Ico_subset_Icc_self hr)
      have hX := (C.right_est N hb).1
      have hz' := hz r (Ico_subset_Icc_self hr)
      unfold k at hz'
      rw [drive_lin (by linarith) (by linarith [abs_le.mp hy])] at hX
      exact ⟨_,coord (hu r) 0,by linarith [abs_le.mp hX]⟩
  rcases le_max_iff.mp he with hx' | hy'
  · linarith [hx _ (right_mem_Icc.mpr ht)]
  have hy := yp _ (right_mem_Icc.mpr ht)
  unfold y at hy
  rcases hs with rfl|rfl <;> rcases le_abs.mp (show 9 ≤ |u t 1| by linarith) with hh | hh <;>
    linarith


structure Mark (S : Set E) (a : ℝ) where
  bad : Set E
  thin : (S ∩ bad).Subsingleton
  color : E → Bool
  local_const : Paint (S \ bad) color
  low : ∀ x ∈ S \ bad, x 1 ≤ -a → color x = false
  high : ∀ x ∈ S \ bad, a ≤ x 1 → color x = true

namespace Env
variable (A : Env)

lemma nohit {a : ℝ} (C : Cell A.g a) :
    (A.zone (a+2) 11 (1/100) ∩ (A.F.hits (threshold a))ᶜ).Subsingleton := by
  let T := A.zone (a+2) 11 (1/100)
  have hb (x) (hx : x ∈ T) (hn : x ∉ A.F.hits (threshold a)) (r : ℝ) (hr : 0 ≤ r) :
      A.F.u x r ∈ rightBox a := by
    have he : ∀ q ∈ Icc 0 r, threshold a (A.F.u x q) ≤ 0 :=
      fun q hq => le_of_not_gt (fun hh => hn ⟨q,hq.1,hh.le⟩)
    have hi : A.F.u x 0 ∈ Slice (a+2) 11 (1/100) := by rw [Family.zero]; exact hx.2
    obtain ⟨h1,h2,h3,h4⟩ :=
      C.right_keep A.near_v (A.F.sol x) hi he r (right_mem_Icc.mpr hr)
    exact ⟨h1,h2,by linarith,by linarith⟩
  intro p hp q hq
  have he := C.right_unique A.near_v (A.F.sol p) (A.F.sol q) (hb _ hp.1 hp.2)
    (by rw [Family.zero]; exact le_antisymm hp.1.2.2.1 hp.1.2.1)
    (hb _ hq.1 hq.2) (by rw [Family.zero]; exact le_antisymm hq.1.2.2.1 hq.1.2.1)
  rw [Family.zero,Family.zero] at he
  exact he


lemma right_info {a : ℝ} (C : Cell A.g a) (p : E)
    (hp : p ∈ A.zone (a+2) 11 (1/100)) (hd : p ∈ A.F.hits (threshold a)) :
    ContinuousAt (A.F.out (threshold a)) p ∧
    (|A.F.out (threshold a) p 1| < 9 →
      A.F.out (threshold a) p ∈ A.zone (a+6) 9 4) ∧
    (p 1 ≤ -2 → A.F.out (threshold a) p 1 ≤ -9) ∧
    (2 ≤ p 1 → 9 ≤ A.F.out (threshold a) p 1) := by
  let t := A.F.time (threshold a) p
  let u := A.F.u p
  have hu : Sol A.v.val u := A.F.sol p
  have h0 : u 0 = p := A.F.zero p
  have ht : 0 ≤ t := (A.F.first _ (cthreshold a) hd).1
  have he : 0 ≤ threshold a (u t) := (A.F.first _ (cthreshold a) hd).2
  have init : u 0 ∈ Slice (a+2) 11 (1/100) := h0.symm ▸ hp.2
  have pre : ∀ r ∈ Icc 0 t, u r ∈ rightBox a := by
    intro r hr
    rcases hr.1.eq_or_lt with h|h
    · rw [← h,h0]
      exact ⟨hp.2.1,by linarith [hp.2.2.1],by linarith [hp.2.2.2.1],
        by linarith [hp.2.2.2.2]⟩
    have ht0 : threshold a (A.F.start p) ≤ 0 := by
      have hh := A.F.before (threshold a) le_rfl (h.trans_le hr.2)
      rw [Family.zero] at hh
      exact hh.le
    obtain ⟨h1,h2,h3,h4⟩ := C.right_keep A.near_v hu init
      (fun s hs => A.F.upTo _ (cthreshold a) ht0 hs) r hr
    exact ⟨h1,h2,by linarith,by linarith⟩
  have hbox := pre t (right_mem_Icc.mpr ht)
  obtain ⟨hX,hY,_⟩ := C.right_est A.near_v hbox
  have hcross : A.F.Cross (threshold a) p := by
    change ∀ᶠ r in 𝓝[>] t, 0 < threshold a (u r)
    rcases le_max_iff.mp he with h|h
    · have hh := drive_pos (Or.inl (show a+3-u t 0 ∈ Icc (-4:ℝ) (-2) by
        constructor <;> linarith [hbox.2.1])) (u t 2)
      filter_upwards [rise (coord (hu t) 0) (by linarith [abs_le.mp hX])] with r hr
      exact lt_max_of_lt_left (by linarith)
    · rcases le_abs.mp (show 9 ≤ |u t 1| by linarith) with hy|hy
      · filter_upwards [rise (coord (hu t) 1) (by linarith [abs_le.mp hY])] with r hr
        exact lt_max_of_lt_right (by linarith [le_abs_self (u r 1)])
      · filter_upwards [fall (coord (hu t) 1) (by linarith [abs_le.mp hY])] with r hr
        exact lt_max_of_lt_right (by linarith [neg_le_abs (u r 1)])
  refine ⟨(A.F.stable _ (cthreshold a) hd hcross).2,?_⟩
  change (|u t 1| < 9 → u t ∈ _) ∧ (p 1 ≤ -2 → u t 1 ≤ -9) ∧ (2 ≤ p 1 → 9 ≤ u t 1)
  rcases ht.eq_or_lt with hh|hh
  · rw [← hh,h0] at he ⊢
    have hy : 9 ≤ |p 1| := by
      rcases le_max_iff.mp he with h|h <;> linarith [hp.2.2.1]
    exact ⟨fun h => (hy.not_gt h).elim,by
      rcases le_abs.mp hy with h|h <;> constructor <;> intro <;> linarith⟩
  have ht0 := A.F.before (threshold a) le_rfl hh
  rw [Family.zero] at ht0
  have hb := C.right_keep A.near_v hu init (t := t)
    (fun s hs => A.F.upTo _ (cthreshold a) ht0.le hs)
  refine ⟨fun hy => ?_,fun hy => ?_,fun hy => ?_⟩
  · have ha := hb t (right_mem_Icc.mpr ht)
    have hx : a+6 ≤ u t 0 := by rcases le_max_iff.mp he with h|h <;> linarith
    exact ⟨A.advance hp.1 (by linarith) ht (fun s hs => (hb s hs).2.1),hx,ha.2⟩
  · have hl := C.right_side A.near_v hu ht hb init he (s := -1) (.inr rfl)
      (by rw [h0]; linarith)
    linarith
  · simpa using C.right_side A.near_v hu ht hb init he (s := 1) (.inl rfl)
      (by rw [h0]; linarith)

lemma right_mark {a : ℝ} (C : Cell A.g a)
    (h : ¬Spans (A.zone (a+6) 9 4) 5) : Nonempty (Mark (A.zone (a+2) 11 (1/100)) 2) := by
  unfold Spans at h
  push Not at h
  obtain ⟨c,hc,hl,hr,-⟩ := h
  let G := A.F.out (threshold a)
  let D := (A.F.hits (threshold a))ᶜ
  let d (q : E) := if q 1 ≤ -8 then false else if 8 ≤ q 1 then true else c q
  refine ⟨⟨D,A.nohit C,d ∘ G,?_,?_,?_⟩⟩
  · intro p hp
    have H := A.right_info C p hp.1 (not_not.mp hp.2)
    have h1 : ContinuousAt (fun q => G q 1) p :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.continuousAt.comp H.1
    have low (q) (hq : q ∈ A.zone (a+2) 11 (1/100) \ D) (h : G q 1 < -6) :
        d (G q) = false := by
      unfold d
      split_ifs with h1 h2
      · rfl
      · linarith
      · exact hl _ ((A.right_info C q hq.1 (not_not.mp hq.2)).2.1
          (abs_lt.mpr ⟨by linarith,by linarith⟩)) (by linarith)
    have high (q) (hq : q ∈ A.zone (a+2) 11 (1/100) \ D) (h : 6 < G q 1) :
        d (G q) = true := by
      unfold d
      split_ifs with h1 h2
      · linarith
      · rfl
      · exact hr _ ((A.right_info C q hq.1 (not_not.mp hq.2)).2.1
          (abs_lt.mpr ⟨by linarith,by linarith⟩)) (by linarith)
    by_cases hn : G p 1 < -6
    · filter_upwards [h1.eventually (gt_mem_nhds hn)] with q hq hq'
      exact (low q hq' hq).trans (low p hp hn).symm
    by_cases hx : 6 < G p 1
    · filter_upwards [h1.eventually (lt_mem_nhds hx)] with q hq hq'
      exact (high q hq' hq).trans (high p hp hx).symm
    have he : |G p 1| < 8 := abs_lt.mpr ⟨by linarith,by linarith⟩
    have hd (x : E) (hh : |x 1| < 8) : d x = c x := by
      unfold d
      split_ifs <;> first | rfl | linarith [abs_lt.mp hh]
    have hpg := H.2.1 (he.trans (by norm_num))
    filter_upwards [h1.abs.eventually (gt_mem_nhds he),H.1.eventually (hc _ hpg)] with q hq hq' hqs
    change d (G q) = d (G p)
    rw [hd _ hq,hd _ he]
    exact hq' ((A.right_info C q hqs.1 (not_not.mp hqs.2)).2.1 (hq.trans (by norm_num)))
  · intro x hx hh
    have h' : G x 1 ≤ -9 := (A.right_info C x hx.1 (not_not.mp hx.2)).2.2.1 hh
    exact if_pos (by linarith : G x 1 ≤ -8)
  · intro x hx hh
    have h' : 9 ≤ G x 1 := (A.right_info C x hx.1 (not_not.mp hx.2)).2.2.2 hh
    change d (G x) = true
    unfold d
    split_ifs <;> first | rfl | linarith

end Env


lemma move_control {x : E} {D : ℝ} (_hD : 0 ≤ D)
    (h : ∀ i, |x i| ≤ D/2) : ‖x‖^2 ≤ 3*(D/2)^2 := by
  rw [esq]
  have hh (i) := sq_le_sq.mpr ((h i).trans (le_abs_self _))
  linarith [hh 0,hh 1,hh 2]

lemma mono_gap {u v : ℝ → E} {f g : E → E} (hu : Sol f u) (hv : Sol g v)
    (he : u 0 = v 0) {t r D : ℝ} (hr : r ∈ Icc 0 t) (hD : 0 ≤ D)
    (ht : t ≤ 1/80) (i : Fin 3) (hend : |u t i - v t i| ≤ D/4)
    (h : (∀ s ∈ Icc 0 t, -D ≤ f (u s) i - g (v s) i) ∨
         (∀ s ∈ Icc 0 t, f (u s) i - g (v s) i ≤ D)) :
    |u r i - v r i| ≤ D/2 := by
  have aux (x y : ℝ → ℝ) (cx : Continuous x) (cy : Continuous y)
      (h0 : x 0 = y 0) (het : x t - y t ≤ D/4)
      (hd : ∀ s ∈ Icc 0 t, ∃ w, HasDerivAt (x-y) w s ∧ -D ≤ w) :
      |x r - y r| ≤ D/2 := by
    have H := growth (cx.sub cy) hr.1 (k := -D) (fun s hs =>
      hd s ⟨hs.1.le,hs.2.le.trans hr.2⟩)
    have K := growth (cx.sub cy) hr.2 (k := -D) (fun s hs =>
      hd s ⟨hr.1.trans hs.1.le,hs.2.le⟩)
    simp only [Pi.sub_apply,h0] at H K
    have hx := mul_le_mul_of_nonneg_left (hr.2.trans ht) hD
    have hy := mul_le_mul_of_nonneg_left (show t-r ≤ 1/80 by linarith [hr.1]) hD
    rw [abs_le]
    constructor <;> linarith
  rcases h with h|h
  · exact aux _ _ (hu.coordCont i) (hv.coordCont i) (by rw [he]) (abs_le.mp hend).2
      (fun s hs => ⟨_,(coord (hu s) i).sub (coord (hv s) i),h s hs⟩)
  · rw [abs_sub_comm]
    exact aux _ _ (hv.coordCont i) (hu.coordCont i) (by rw [he])
      (by linarith [abs_le.mp hend])
      (fun s hs => ⟨_,(coord (hv s) i).sub (coord (hu s) i),by linarith [h _ hs]⟩)

def push (b : E → ℝ) (f : E → E) (p x : E) : E := f x + b x • p

structure Pad (a : ℝ) (b : E → ℝ) : Prop where
  reg : ContDiff ℝ 1 b
  nn : ∀ x, 0 ≤ b x
  center : ∀ x : E, x 0 = a+3/2 → |x 1| ≤ 12 → |x 2| ≤ 12 → b x = 1
  support : ∀ x ∉ Box (a+7/5) (a+8/5) 20 20, b x = 0

lemma Pad.inject_aux {a : ℝ} {b f g} (B : Pad a b) (C : Cell g a)
    {u v} {p q : E} (hp : p 0 = 0) (hq : q 0 = 0)
    (N : Near (push b f q) g) (hu : Sol (push b f p) u) (hv : Sol (push b f q) v)
    (he : u 0 = v 0) (h0 : u 0 0 = a+5/4)
    {s t Z : ℝ} (H : Ride (a+5/4) (a+7/4) Z u s)
    (K : Ride (a+5/4) (a+7/4) Z v t) (hst : s ≤ t)
    (hend : u s = v t) : p = q := by
  let I := Icc 0 s
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr H.pos)
    (hu.cont.sub hv.cont).norm.continuousOn
  let D := ‖u r - v r‖
  have hD : 0 ≤ D := norm_nonneg _
  have eq (z) (hz : z ∈ I) (i : Fin 3) :
      |push b f q (u z) i - push b f q (v z) i| ≤ D/10000 := by
    obtain ⟨h1,h2,h3⟩ := C.flat _ (H.box _ hz)
    obtain ⟨k1,k2,k3⟩ := C.flat _ (K.box _ ⟨hz.1,hz.2.trans hst⟩)
    have e : g (u z) i = g (v z) i := by fin_cases i <;> simp [h1,h2,h3,k1,k2,k3]
    have hi := N.2 (u z) (v z) i
    rw [e,sub_self,sub_zero] at hi
    exact hi.trans (div_le_div_of_nonneg_right (hm hz) (by norm_num))
  have hx : |u s 0 - v s 0| ≤ (D/10000)*s := by
    have hh := drift ((hu.coordCont 0).sub (hv.coordCont 0)) H.pos (B := D/10000)
      fun z hz => by
        refine ⟨_,(coord (hu z) 0).sub (coord (hv z) 0),?_⟩
        simpa [push,hp,hq] using eq z (Ioo_subset_Icc_self hz) 0
    simpa [he] using hh
  have flat (z) (hz : z ∈ Icc 0 t) (i) :
      |push b f q (v z) i| ≤ 101 ∧ 90 ≤ push b f q (v z) 0 := by
    obtain ⟨h1,h2,h3⟩ := C.flat _ (K.box z hz)
    have h := abs_le.mp (N.1 (v z) i)
    have h' := abs_le.mp (N.1 (v z) 0)
    have hb : |g (v z) i| ≤ 100 := by fin_cases i <;> simp [h1,h2,h3]
    rw [abs_le] at hb ⊢
    refine ⟨⟨by linarith,by linarith⟩,by linarith⟩
  have time : 90*(t-s) ≤ v t 0 - v s 0 := growth (hv.coordCont 0) hst
    (fun z hz => ⟨_,coord (hv z) 0,(flat z ⟨H.pos.trans hz.1.le,hz.2.le⟩ 0).2⟩)
  have lim (i : Fin 3) : |u s i - v s i| ≤ D/4 := by
    rw [hend] at hx ⊢
    have h := drift (hv.coordCont i) hst (B := 101) (fun z hz =>
      ⟨_,coord (hv z) i,(flat z ⟨H.pos.trans hz.1.le,hz.2.le⟩ i).1⟩)
    linarith [(abs_le.mp hx).2,mul_le_mul_of_nonneg_left H.duration hD]
  have hs : D^2 ≤ 3*(D/2)^2 := by
    apply move_control hD
    intro i
    apply mono_gap hu hv he hr hD H.duration i (lim i)
    have hd (z) : push b f p (u z) i - push b f q (v z) i =
        (push b f q (u z) i - push b f q (v z) i) + b (u z) * (p i - q i) := by
      simp [push]; ring
    rcases le_total (q i) (p i) with h|h
    · left
      intro z hz
      rw [hd]
      linarith [abs_le.mp (eq z hz i),mul_nonneg (B.nn (u z)) (sub_nonneg.mpr h)]
    · right
      intro z hz
      rw [hd]
      linarith [abs_le.mp (eq z hz i),mul_nonpos_of_nonneg_of_nonpos (B.nn (u z)) (sub_nonpos.mpr h)]
  have dz : D = 0 := by nlinarith
  have same : EqOn u v I := fun z hz => sub_eq_zero.mp (norm_le_zero_iff.mp
    ((show ‖u z - v z‖ ≤ D from hm hz).trans dz.le))
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc H.pos (hu.coordCont 0).continuousOn
    (show a+3/2 ∈ Icc (u 0 0) (u s 0) from ⟨by linarith,by linarith [H.finish]⟩)
  change u z 0 = a+3/2 at hz'
  have hi : z ∈ Ioo 0 s := by
    refine ⟨hz.1.lt_of_ne ?_,hz.2.lt_of_ne ?_⟩
    · intro e; rw [← e] at hz'; linarith
    · intro e; rw [e] at hz'; linarith [H.finish]
  have heq : u =ᶠ[𝓝 z] v := Filter.eventuallyEq_of_mem (Icc_mem_nhds hi.1 hi.2) same
  have hder := (hu z).unique ((hv z).congr_of_eventuallyEq heq)
  rw [← same hz] at hder
  simpa [push,B.center _ hz' (H.box _ hz).2.2.1 (H.box _ hz).2.2.2] using hder


def mask (y z : ℝ) := smoothTransition (400 - y^2) * smoothTransition (400 - z^2)

lemma mask_nn (y z : ℝ) : 0 ≤ mask y z :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma mask_le (y z : ℝ) : mask y z ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

lemma mask_one {y z : ℝ} (h : |y| ≤ 12) (k : |z| ≤ 12) : mask y z = 1 := by
  have e (v : ℝ) (hv : |v| ≤ 12) : smoothTransition (400-v^2) = 1 :=
    one_of_one_le (by linarith [sq_le_sq.mpr (hv.trans (le_abs_self _))])
  rw [mask,e _ h,e _ k,one_mul]

lemma mask_zero {y z : ℝ} (h : 20 ≤ |y| ∨ 20 ≤ |z|) : mask y z = 0 := by
  have e (v : ℝ) (hv : 20 ≤ |v|) : smoothTransition (400-v^2) = 0 :=
    zero_of_nonpos (by linarith [sq_le_sq.mpr (show |(20:ℝ)| ≤ |v| by simpa using hv)])
  unfold mask
  rcases h with h|h
  · rw [e _ h,zero_mul]
  · rw [e _ h,mul_zero]

lemma pad_exists (a : ℝ) : ∃ b, Pad a b := by
  refine ⟨fun x => smoothTransition (10*(x 0-(a+7/5))) *
    smoothTransition (10*(a+8/5-x 0)) * mask (x 1) (x 2),?_,?_,?_,?_⟩
  · unfold mask; fun_prop
  · intro x
    exact mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.nonneg _)) (mask_nn ..)
  · intro x hx hy hz
    rw [hx,one_of_one_le (by linarith),one_of_one_le (by linarith),mask_one hy hz]
    norm_num
  · intro x hx
    by_cases h1 : x 0 ≤ a+7/5
    · rw [zero_of_nonpos (by linarith),zero_mul,zero_mul]
    by_cases h2 : a+8/5 ≤ x 0
    · rw [zero_of_nonpos (x := 10*(a+8/5-x 0)) (by linarith),mul_zero,zero_mul]
    have hm : 20 ≤ |x 1| ∨ 20 ≤ |x 2| := by
      by_contra! he
      exact hx ⟨le_of_not_ge h1,le_of_not_ge h2,he.1.le,he.2.le⟩
    rw [mask_zero hm,mul_zero]

lemma Pad.compact {a b} (_B : Pad a b) :
    IsCompact (Box (a+7/5) (a+8/5) 20 20) := by
  apply (isCompact_closedBall (!₂[a,0,0] : E) 50).of_isClosed_subset (box_closed ..)
  intro p hp
  rw [mem_closedBall,dist_eq_norm,← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 50),esq]
  have he : |p 0 - a| ≤ 2 := abs_le.mpr ⟨by linarith [hp.1],by linarith [hp.2.1]⟩
  simp only [PiLp.sub_apply]
  change (p 0 - a)^2 + (p 1 - 0)^2 + (p 2 - 0)^2 ≤ 50^2
  linarith [sq_le_sq.mpr (he.trans (le_abs_self _)),
    sq_le_sq.mpr (hp.2.2.1.trans (le_abs_self _)),sq_le_sq.mpr (hp.2.2.2.trans (le_abs_self _))]

namespace Env
variable (A : Env) {a : ℝ} {b : E → ℝ} (B : Pad a b)
include B

lemma tweak (v : V) (hv : v ∈ A.W) (p : E) : ∃ w : V, w.val = push b v.val p := by
  have hf : ContDiff ℝ 1 (push b v.val p) := (smooth v).add (B.reg.smul contDiff_const)
  have he : ∀ x ∉ Box (a+7/5) (a+8/5) 20 20, push b v.val p x = v.val x := by
    intro x hx
    simp [push,B.support x hx]
  obtain ⟨M,hm⟩ := B.compact.exists_bound_of_continuousOn hf.continuous.continuousOn
  have hb : ∀ x, ‖push b v.val p x‖ ≤ ((A.B + M.toNNReal : ℝ≥0) : ℝ) := by
    intro x
    simp only [NNReal.coe_add]
    by_cases hx : x ∈ Box (a+7/5) (a+8/5) 20 20
    · exact (hm x hx).trans (by linarith [Real.le_coe_toNNReal M,A.B.coe_nonneg])
    rw [he _ hx]
    exact (A.bound v hv x).trans (le_add_of_nonneg_right (by positivity))
  exact ⟨⟨_,by simpa using hf,compact_change v hf hb B.compact he⟩,rfl⟩

def tweakV (p : E) : V := (A.tweak B A.v A.mem p).choose

lemma tweak_eq (p : E) : (A.tweakV B p).val = push b A.v.val p :=
  (A.tweak B A.v A.mem p).choose_spec

lemma tweak_small : ∀ᶠ p in 𝓝 (0:E), A.tweakV B p ∈ A.W := by
  suffices Tendsto (A.tweakV B) (𝓝 0) (𝓝 A.v) from this A.nb
  apply TopologicalSpace.tendsto_nhds_generateFrom_iff.mpr
  rintro _ ⟨w,e,he,_,rfl⟩ hv
  have hsmall (k : ℕ) (hk : k ≤ 1) :
      ∀ᶠ p in 𝓝 (0:E), ∀ x,
      ‖iteratedFDeriv ℝ k (A.tweakV B p).val x - iteratedFDeriv ℝ k w.val x‖ < e x := by
    let H (p : E) := push b A.v.val p - w.val
    have hc : Continuous (fun z : E × E => ‖iteratedFDeriv ℝ k (H z.1) z.2‖) := by
      interval_cases k
      · simp only [norm_iteratedFDeriv_zero]
        change Continuous (fun z : E × E => ‖A.v.val z.2 + b z.2 • z.1 - w.val z.2‖)
        exact (((smooth A.v).continuous.comp continuous_snd |>.add
          ((B.reg.continuous.comp continuous_snd).smul continuous_fst)).sub
          ((smooth w).continuous.comp continuous_snd)).norm
      · simp only [norm_iteratedFDeriv_one]
        apply Continuous.norm
        apply Continuous.fderiv_one (f := fun z : E × E => H z.1) _ continuous_snd
        exact ((smooth A.v |>.comp contDiff_snd).add
          ((B.reg.comp contDiff_snd).smul (contDiff_fst.comp contDiff_fst))).sub
          ((smooth w).comp contDiff_snd)
    have hK : ∀ᶠ p in 𝓝 (0:E), ∀ x ∈ Box (a+7/5) (a+8/5) 20 20,
        ‖iteratedFDeriv ℝ k (H p) x‖ < e x := by
      apply B.compact.eventually_forall_of_forall_eventually
      intro x _
      apply hc.continuousAt.eventually_lt (he.comp continuous_snd).continuousAt
      have hz : H 0 = A.v.val - w.val := by ext y i; simp [H,push]
      change ‖iteratedFDeriv ℝ k (H 0) x‖ < e x
      rw [hz, iteratedFDeriv_sub_apply
        ((smooth A.v).of_le (by exact_mod_cast hk)).contDiffAt
        ((smooth w).of_le (by exact_mod_cast hk)).contDiffAt]
      exact hv k hk x
    filter_upwards [hK] with p hp x
    by_cases hx : x ∈ Box (a+7/5) (a+8/5) 20 20
    · rw [← iteratedFDeriv_sub_apply
        ((smooth (A.tweakV B p)).of_le (by exact_mod_cast hk)).contDiffAt
        ((smooth w).of_le (by exact_mod_cast hk)).contDiffAt,A.tweak_eq]
      exact hp x hx
    have eq : (A.tweakV B p).val =ᶠ[𝓝 x] A.v.val := by
      filter_upwards [(box_closed ..).isOpen_compl.mem_nhds hx] with y hy
      rw [A.tweak_eq]; simp [push,B.support y hy]
    rw [(eq.iteratedFDeriv ℝ k).eq_of_nhds]
    exact hv k hk x
  filter_upwards [hsmall 0 (by decide),hsmall 1 le_rfl] with p hp hq
  intro k hk x
  interval_cases k
  · exact hp x
  · exact hq x

end Env


structure Batch (A : Env) (a : ℝ) where
  b : E → ℝ
  pad : Pad a b
  par : P → E
  small : ∀ p, A.tweakV pad (par p) ∈ A.W
  cont : Continuous par
  inj : Function.Injective par
  zero : ∀ p, par p 0 = 0

lemma get_batch (A : Env) (a : ℝ) : Nonempty (Batch A a) := by
  obtain ⟨b,B⟩ := pad_exists a
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (A.tweak_small B)
  let e (p : P) : E := !₂[0,p.1,p.2]
  let l (p : P) : E := (Homeomorph.unitBall (e p) : E)
  have ce : Continuous e := by
    refine (PiLp.continuous_toLp 2 _).comp (show Continuous (fun p : P => ![0,p.1,p.2]) from ?_)
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have cl : Continuous l :=
    continuous_subtype_val.comp (Homeomorph.unitBall.continuous.comp ce)
  refine ⟨⟨b,B,fun p => r • l p,?_,(continuous_const (y := r)).smul cl,?_,?_⟩⟩
  · intro p
    apply hb
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp (Homeomorph.unitBall (e p)).property)
  · intro p q h
    have h' : l p = l q := smul_right_injective E hr.ne' h
    have he : e p = e q := Homeomorph.unitBall.injective (Subtype.ext h')
    exact Prod.ext (congrArg (fun z : E => z 1) he) (congrArg (fun z : E => z 2) he)
  · intro p
    simp [l,e,Homeomorph.unitBall_apply_coe,OpenPartialHomeomorph.univUnitBall_apply]


namespace Batch
variable {A : Env} {a : ℝ} (B : Batch A a)

def flowFamily : Family (E × P) where
  f x := push B.b A.v.val (B.par x.2)
  reg _ := (smooth A.v).add (B.pad.reg.smul contDiff_const)
  cont := ((smooth A.v).continuous.comp continuous_snd).add
    ((B.pad.reg.continuous.comp continuous_snd).smul
      (B.cont.comp (continuous_snd.comp continuous_fst)))
  B := A.B
  bd x y := by
    have h := A.bound _ (B.small x.2) y
    rw [A.tweak_eq] at h
    exact h
  start := Prod.fst
  init := continuous_fst

def depart := B.flowFamily.out (plane (a+7/4))

lemma near (p : P) : Near (push B.b A.v.val (B.par p)) A.g := by
  rw [← A.tweak_eq B.pad]
  exact A.near _ (B.small p)

def inSet (A : Env) (a : ℝ) := A.zone (a+5/4) (21/2) (1/500)
def outSet (A : Env) (a : ℝ) := A.zone (a+7/4) (43/4) (1/250)

lemma ride (C : Cell A.g a) (x : E) (hx : x ∈ inSet A a) (p : P) :
    Ride (a+5/4) (a+7/4) (1/500) (B.flowFamily.u (x,p))
      (B.flowFamily.time (plane (a+7/4)) (x,p)) ∧ ContinuousAt B.depart (x,p) := by
  have J : Link a (a+5/4) (a+7/4) := by
    refine ⟨by linarith,by linarith,fun r hr => .inl ⟨?_,?_⟩⟩ <;> linarith [hr.1,hr.2]
  exact C.ride (B.near p) J B.flowFamily (x,p) (B.flowFamily.sol (x,p))
    (by norm_num) (by norm_num)
    ⟨hx.2.1,hx.2.2.1,hx.2.2.2.1.trans (by norm_num),hx.2.2.2.2⟩

lemma depart_inj (C : Cell A.g a) (x : E) (hx : x ∈ inSet A a) :
    Function.Injective (fun p => B.depart (x,p)) := by
  intro p q he
  have h0 (p : P) : B.flowFamily.u (x,p) 0 = x := B.flowFamily.zero _
  have hi (p : P) : B.flowFamily.u (x,p) 0 0 = a+5/4 := by
    rw [h0]
    exact le_antisymm hx.2.2.1 hx.2.1
  apply B.inj
  rcases le_total (B.flowFamily.time (plane (a+7/4)) (x,p))
    (B.flowFamily.time (plane (a+7/4)) (x,q)) with ht|ht
  · exact B.pad.inject_aux C (B.zero p) (B.zero q) (B.near q) (B.flowFamily.sol (x,p))
      (B.flowFamily.sol (x,q)) ((h0 p).trans (h0 q).symm) (hi p)
      (B.ride C x hx p).1 (B.ride C x hx q).1 ht he
  · exact (B.pad.inject_aux C (B.zero q) (B.zero p) (B.near p) (B.flowFamily.sol (x,q))
      (B.flowFamily.sol (x,p)) ((h0 q).trans (h0 p).symm) (hi q)
      (B.ride C x hx q).1 (B.ride C x hx p).1 ht he.symm).symm

lemma leave (C : Cell A.g a) (wall : ∀ x : E, x 0 = a+7/4 → 100 ≤ A.g x 0)
    (x : E) (hx : x ∈ inSet A a) (p : P) :
    B.depart (x,p) ∈ outSet A a ∧ |B.depart (x,p) 1 - x 1| ≤ 1/5 := by
  let u := B.flowFamily.u (x,p)
  let t := B.flowFamily.time (plane (a+7/4)) (x,p)
  have hi : u 0 = x := B.flowFamily.zero _
  have H : Ride (a+5/4) (a+7/4) (1/500) u t := (B.ride C x hx p).1
  have hd : |u t 1 - x 1| ≤ 1/5 := by rw [← hi]; exact H.dy
  refine ⟨⟨?_,H.finish.ge,H.finish.le,?_,H.dz.trans (by norm_num)⟩,hd⟩
  · have hu : Sol (push B.b A.v.val (B.par p)) u := B.flowFamily.sol _
    apply A.transfer hu (a := a+5/4) (b := a+7/4) (by rw [hi];exact hx.1) H.pos
    intro w hw ha
    obtain ⟨z,hz⟩ := A.tweak B.pad w hw (B.par p)
    have hb (y : E) (hy : a+8/5 < y 0) : B.b y = 0 :=
      B.pad.support _ fun h => hy.not_ge h.2.1
    have hzw : z ∈ A.W := by
      apply A.patch _ (B.small p) w hw z
      intro y
      by_cases h : y 0 < a+7/4
      · left
        rw [hz,A.tweak_eq]
        filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousAt.eventually
          (gt_mem_nhds h)] with r hr
        unfold push
        rw [ha _ (le_of_lt hr)]
      right
      have h' : a+8/5 < y 0 := by linarith
      rw [hz]
      filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousAt.eventually
        (lt_mem_nhds h')] with r hr
      simp [push,hb r hr]
    refine ⟨z,hzw,?_,?_,?_⟩
    · intro y hy
      have he : B.b y = 0 := B.pad.support y (fun h => by linarith [h.1])
      rw [hz,push,he,zero_smul,add_zero,ha y (by linarith)]
    · intro r hr
      rw [hz,push,push,ha _ (H.box _ hr).2.1]
    · intro s hs
      let v := (A.fixed w hw).u (u t)
      have hv : Sol w.val v := (A.fixed w hw).sol _
      have h0 : v 0 = u t := (A.fixed w hw).zero _
      have hk := stayAbove (b := s) (hv.coordCont 0)
        (show a+7/4 ≤ v 0 0 by rw [h0,H.finish]) fun r _ he => by
          refine ⟨_,coord (hv r) 0,?_⟩
          linarith [wall _ he,(abs_le.mp ((A.near _ hw).1 (v r) 0)).1]
      have h' := hk _ (right_mem_Icc.mpr hs)
      change z.val (v s) = w.val (v s)
      rw [hz,push,hb _ (by linarith),zero_smul,add_zero]
  · change |u t 1| ≤ 43/4
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hd,abs_le.mp hx.2.2.2.1]

end Batch


lemma Spans.bypass {S T : Set E} {a b : ℝ} (h : Spans S a)
    (M : Mark T b) (G : E × P → E)
    (cont : ∀ x ∈ S, ∀ p, ContinuousAt G (x,p))
    (maps : ∀ x ∈ S, ∀ p, G (x,p) ∈ T ∧ |G (x,p) 1 - x 1| ≤ a-b)
    (inj : ∀ x ∈ S, Function.Injective (fun p => G (x,p))) : False := by
  let D := G ⁻¹' (T ∩ M.bad)ᶜ
  have he (x) (hx : x ∈ S) (p) (hp : (x,p) ∈ D) : G (x,p) ∈ T \ M.bad :=
    ⟨(maps x hx p).1,fun hm => hp ⟨(maps x hx p).1,hm⟩⟩
  apply h.expand D _ _ (M.color ∘ G)
  · rintro ⟨x,p⟩ ⟨⟨hx,_⟩,hp⟩
    filter_upwards [(cont x hx p).eventually (M.local_const _ (he _ hx _ hp))]
      with y hy hy'
    exact hy (he y.1 hy'.1.1 y.2 hy'.2)
  · exact fun x hx hn p hp => M.low _ (he _ hx _ hp)
      (by linarith [(abs_le.mp (maps x hx p).2).2])
  · exact fun x hx hn p hp => M.high _ (he _ hx _ hp)
      (by linarith [(abs_le.mp (maps x hx p).2).1])
  · intro x hx p hp q hq
    apply inj x hx
    exact M.thin (not_not.mp hp) (not_not.mp hq)
  · intro x hx p hp
    have op : IsOpen (T ∩ M.bad)ᶜ := M.thin.finite.isClosed.isOpen_compl
    have hc : ContinuousAt (fun y => G (y,p)) x :=
      (cont x hx p).comp (f := fun y => (y,p)) (by fun_prop)
    exact (hc.eventually (op.eventually_mem hp)).mono fun _ hy _ => hy

lemma Env.step (A : Env) {a : ℝ} (C : Cell A.g a)
    (wall : ∀ x : E, x 0 = a+7/4 → 100 ≤ A.g x 0)
    (h : Spans (A.zone (a-3) 10 10) 4) : Spans (A.zone (a+7) 10 10) 4 := by
  have J1 : Link a (a+1) (a+5/4) :=
    ⟨by linarith,by linarith,fun r hr => .inl ⟨hr.1,by linarith [hr.2]⟩⟩
  have J2 : Link a (a+7/4) (a+2) :=
    ⟨by linarith,by linarith,fun r hr => .inl ⟨by linarith [hr.1],hr.2⟩⟩
  have J3 : Link a (a+6) (a+7) := ⟨by linarith,by linarith,fun _ hr => .inr hr⟩
  have H : Spans (Batch.inSet A a) (5/2) :=
    A.span_move C J1 (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (A.cross_left C h)
  suffices H' : Spans (A.zone (a+6) 9 4) 5 from
    A.span_move C J3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) H'
  by_contra hn
  obtain ⟨M⟩ := A.right_mark C hn
  obtain ⟨B⟩ := get_batch A a
  apply H.bypass M (A.move (a+2) ∘ B.depart)
  · intro x hx p
    have he := (B.leave C wall x hx p).1
    exact (A.ride C J2 (by norm_num) (by norm_num) (by norm_num) he).2.comp
      (B.ride C x hx p).2
  · intro x hx p
    obtain ⟨he,hd⟩ := B.leave C wall x hx p
    have hm := A.moved (D := 11) (B := 1/100) C J2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) he
    refine ⟨hm.1,?_⟩
    rw [Function.comp_apply, abs_le]
    constructor <;> linarith [abs_le.mp hm.2,abs_le.mp hd]
  · intro x hx p q he
    apply B.depart_inj C x hx
    exact A.move_inj C J2 (by norm_num) (by norm_num) (by norm_num)
      (B.leave C wall x hx p).1 (B.leave C wall x hx q).1 he


lemma Sol.freeze {u g} (hu : Sol g u) (hg : ContDiff ℝ 1 g) {t : ℝ} (he : g (u t) = 0) :
    ∀ᶠ s in 𝓝[>] t, u s = u t := by
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact uniqueOn hg hu.cont.continuousOn continuousOn_const
    (fun r _ => (hu r).hasDerivWithinAt)
    (fun r _ => by rw [he]; exact (hasDerivAt_const r (u t)).hasDerivWithinAt)
    rfl (right_mem_Icc.mpr (le_of_lt (show t < s from hs)))

def margin (T s : ℝ) := Real.exp (3*(s-T))

lemma margin_deriv (T s : ℝ) : HasDerivAt (margin T) (3*margin T s) s := by
  unfold margin; simpa [mul_comm] using!
    ((((hasDerivAt_id' s).sub_const T).const_mul 3).exp)

lemma margin_le {T s : ℝ} (h : s ≤ T) : margin T s ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith)

lemma barrier_drift {u : ℝ → E} {w : ℝ → ℝ} {v : E} {T s dw c d : ℝ}
    (hu : HasDerivAt u v s) (hw : HasDerivAt w dw s)
    (hc : v 1 = c * u s 1) (hd : v 2 = d * u s 2)
    (hc' : c ≤ 1) (h : dw ≤ 2*(c-d)*w s)
    (he : w s * (u s 2)^2 ≤ 400*(u s 1)^2 + margin T s) :
    ∀ᶠ q in 𝓝[>] s, w q * (u q 2)^2 ≤ 400*(u q 1)^2 + margin T q := by
  have hd1 : HasDerivAt (fun q => u q 1 ^ 2) (2 * u s 1 * v 1) s := by
    simpa using! (coord hu 1).pow 2
  have hd2 : HasDerivAt (fun q => u q 2 ^ 2) (2 * u s 2 * v 2) s := by
    simpa using! (coord hu 2).pow 2
  apply moveIn (hw.mul hd2) ((hd1.const_mul 400).add (margin_deriv T s)) he
  intro eq
  change w s * (u s 2)^2 = 400*(u s 1)^2 + margin T s at eq
  rw [hd,hc]
  have hm : 0 < margin T s := Real.exp_pos _
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (u s 2)),
    congrArg (fun a => 2*c*a) eq,mul_le_mul_of_nonneg_right hc' hm.le,hm]

lemma barrier {u : ℝ → E} {v : E} {T s a c d : ℝ}
    (hu : HasDerivAt u v s)
    (hc : v 1 = c*u s 1) (hd : v 2 = d*u s 2)
    (hdc : d ≤ c) (hc' : c ≤ 1) (hl : a-1 ≤ u s 0)
    (h : u s 0 ≤ a+1 → v 0 ≤ (c-d) / 1000000)
    (he : min (1 + 1000000*(u s 0 - (a-1))) 2000001 * (u s 2)^2 ≤
      400*(u s 1)^2 + margin T s) :
    ∀ᶠ q in 𝓝[>] s, min (1 + 1000000*(u q 0 - (a-1))) 2000001 * (u q 2)^2 ≤
      400*(u q 1)^2 + margin T q := by
  rcases le_total (u s 0) (a+1) with hh|hh
  · rw [min_eq_left (by linarith)] at he
    have hw : HasDerivAt (fun q => 1+1000000*(u q 0-(a-1))) (1000000*v 0) s :=
      (((coord hu 0).sub_const _).const_mul _).const_add _
    have hw' : 1000000*v 0 ≤ 2*(c-d)*(1+1000000*(u s 0-(a-1))) := by
      nlinarith [h hh,mul_nonneg (sub_nonneg.mpr hdc) (sub_nonneg.mpr hl)]
    filter_upwards [barrier_drift hu hw hc hd hc' hw' he] with q hq
    exact (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _)).trans hq
  · rw [min_eq_right (by linarith)] at he
    filter_upwards [barrier_drift hu (hasDerivAt_const s (2000001:ℝ))
      hc hd hc' (by linarith) he] with q hq
    exact (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _)).trans hq

namespace Base
variable {g : E → E} (G : Base g)
include G

lemma ceiling (n : ℤ) {u} (hu : Sol g u) (h0 : u 0 0 ≤ 10*n-1)
    {T : ℝ} (hT : 0 ≤ T) : u T 0 ≤ 10*n+4 := by
  let a : ℝ := 10*n
  let F (s : ℝ) := min (1+1000000*(u s 0 - (a-1))) 2000001 * (u s 2)^2
  let H (s : ℝ) := 400*(u s 1)^2 + margin T s
  let U := {s | u s 0 ≤ a+4 ∧ (u s 0 ≤ a-1 ∨ F s ≤ H s)}
  have cf : Continuous F :=
    ((continuous_const.add (continuous_const.mul ((hu.coordCont 0).sub continuous_const))).min
      continuous_const).mul ((hu.coordCont 2).pow _)
  have ch : Continuous H := (continuous_const.mul ((hu.coordCont 1).pow _)).add
    (continuous_iff_continuousAt.mpr fun s => (margin_deriv _ _).continuousAt)
  have cl : IsClosed U := (isClosed_le (hu.coordCont 0) continuous_const).inter
    ((isClosed_le (hu.coordCont 0) continuous_const).union (isClosed_le cf ch))
  have hi : (0:ℝ) ∈ U := ⟨h0.trans (by unfold a;linarith),.inl h0⟩
  suffices Icc 0 T ⊆ U from (this (right_mem_Icc.mpr hT)).1
  apply preserve cl hi
  intro s hs he
  obtain ⟨hr,hl⟩ := he
  by_cases stop : g (u s) = 0
  · filter_upwards [hu.freeze G.reg stop, self_mem_nhdsWithin] with r he' hsr
    have hm : margin T s ≤ margin T r :=
      Real.exp_le_exp.mpr (by linarith [show s < r from hsr])
    refine ⟨by rwa [he'],?_⟩
    rcases hl with hl|hl
    · exact .inl (by rwa [he'])
    right
    unfold F H at *
    rw [he']
    exact hl.trans (by linarith)
  by_cases hb : u s 0 < a-1
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      ((hu.coordCont 0).continuousAt.eventually (gt_mem_nhds hb))] with r hh
    exact ⟨by linarith,.inl hh.le⟩
  have hL := le_of_not_gt hb
  obtain ⟨c,d,hc,hd,hdc,hc',hv,h1,h2⟩ := G.gate n (u s) hL hr
  have bounds (h : u s 0 = a-1 ∨ u s 0 = a+4) :
      |u s 1| < 20 ∧ |u s 2| < 20 := by
    by_contra! hn
    apply stop
    apply G.edge n _ h
    exact or_iff_not_imp_left.mpr fun h' => hn (lt_of_not_ge h')
  have hm : 0 < margin T s := Real.exp_pos _
  have hR : ∀ᶠ r in 𝓝[>] s, u r 0 ≤ a+4 := by
    rcases hr.eq_or_lt with h|h
    · have hh : F s ≤ H s := hl.resolve_left (by linarith)
      have hy := (bounds (.inr h)).1
      have hz : |u s 2| ≤ 1 := by
        unfold F H at hh
        rw [min_eq_right (by linarith)] at hh
        by_contra! hn
        have hsq := sq_le_sq.mpr (hy.le.trans (le_abs_self _))
        have hsq' := sq_le_sq.mpr (show |(1:ℝ)| ≤ |u s 2| by simpa using hn.le)
        linarith [margin_le hs.2.le]
      have hm' := (h2 h hz).resolve_left stop
      exact (fall (coord (hu s) 0) hm').mono fun r hh' => hh'.le.trans h.le
    exact eventually_nhdsWithin_of_eventually_nhds
      (((hu.coordCont 0).continuousAt.eventually (gt_mem_nhds h)).mono fun _ hh => le_of_lt hh)
  have hE : ∀ᶠ r in 𝓝[>] s, u r 0 ≤ a-1 ∨ F r ≤ H r := by
    by_cases he : F s ≤ H s
    · exact (barrier (hu s) hc hd hdc hc' hL (fun he => (hv he).2) he).mono
        fun _ hh => .inr hh
    have h := le_antisymm (hl.resolve_right he) hL
    have hy : |u s 1| ≤ 1 := by
      by_contra! hy
      apply he
      unfold F H
      rw [h,sub_self,mul_zero,add_zero,min_eq_left (by norm_num)]
      have hz := (bounds (.inl h)).2
      linarith [sq_le_sq.mpr (hz.le.trans (le_abs_self _)),
        sq_le_sq.mpr (show |(1:ℝ)| ≤ |u s 1| by simpa using hy.le)]
    exact (fall (coord (hu s) 0) ((h1 h hy).resolve_left stop)).mono
      fun _ hh => .inl (hh.le.trans h.le)
  exact hR.and hE

end Base


namespace Base
variable {g : E → E} (G : Base g)
include G

lemma lower (n : ℤ) {u} (hu : Sol g u) (h0 : 10*n-3 ≤ u 0 0)
    {T : ℝ} (hT : 0 ≤ T) : 10*n-3 ≤ u T 0 := by
  apply (isClosed_le continuous_const (hu.coordCont 0) |>.inter isClosed_Icc).mem_of_ge_of_forall_exists_gt h0 hT
  intro s hs
  have hw : ∀ᶠ r in 𝓝[>] s, 10*n-3 ≤ u r 0 := by
    rcases (show 10*n-3 ≤ u s 0 from hs.1).eq_or_lt with he|he
    · rcases G.floor n _ he.symm with h|h
      · exact (hu.freeze G.reg h).mono fun r hr => by rw [hr]; exact he.le
      exact (rise (coord (hu s) 0) h).mono fun r hr => he.le.trans hr.le
    exact eventually_nhdsWithin_of_eventually_nhds
      (((hu.coordCont 0).continuousAt.eventually (lt_mem_nhds he)).mono fun _ h => le_of_lt h)
  obtain ⟨r,hr,hr'⟩ := (hw.and (show ∀ᶠ r in 𝓝[>] s, r ∈ Ioo s T from Ioo_mem_nhdsGT hs.2.2)).exists
  exact ⟨r,hr,hr'.1,hr'.2.le⟩

lemma transverse {u} (hu : Sol g u) {i : Fin 3} (hi : i = 1 ∨ i = 2)
    {T D : ℝ} (hT : 0 ≤ T) (hD : 20 ≤ D) (h0 : |u 0 i| ≤ D) :
    |u T i| ≤ D+1 := by
  let k (s) := D + margin T s
  have dk (s) : HasDerivAt k (3*margin T s) s := (margin_deriv T s).const_add _
  have ck := continuous_iff_continuousAt.mpr fun s => (dk s).continuousAt
  have hp (r) (he : 20 ≤ |u r i|) : g (u r) i = 0 := by
    rcases hi with rfl|rfl
    · exact (G.stop _ (.inl he)).1
    · exact (G.stop _ (.inr he)).2
  have hi' : |u 0 i| ≤ k 0 := h0.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  have hh : Icc 0 T ⊆ {s | |u s i| ≤ k s} := by
    apply preserve (isClosed_le (hu.coordCont i).abs ck) hi'
    intro s _ hs
    have hm : 0 < margin T s := Real.exp_pos _
    have h1 := moveIn (coord (hu s) i) (dk s) (abs_le.mp hs).2 fun he => by
      rw [hp s (by unfold k at he; linarith [le_abs_self (u s i)])]
      linarith
    have h2 := moveIn (coord (hu s) i).neg (dk s) (neg_le.mp (abs_le.mp hs).1) fun he => by
      rw [hp s (by simp only [k,Pi.neg_apply] at he; linarith [neg_le_abs (u s i)])]
      linarith
    filter_upwards [h1,h2] with _ ha hb
    exact abs_le.mpr ⟨neg_le.mp hb,ha⟩
  exact (show |u T i| ≤ k T from hh (right_mem_Icc.mpr hT)).trans
    (add_le_add_right (margin_le le_rfl) D)

lemma bounded : HasLocallyBoundedTrajectories g := by
  obtain ⟨B,hB⟩ := G.bd
  apply from_bound G.reg hB
  intro K hK
  obtain ⟨r,hr⟩ := hK.exists_bound_of_continuousOn (show ContinuousOn (fun x : E => x) K from continuousOn_id)
  obtain ⟨n,hn⟩ := exists_nat_gt (max r 20)
  have hrn := (le_max_left ..).trans_lt hn
  have hn' := (le_max_right ..).trans_lt hn
  let D := 10*(n:ℝ)+10
  have hD : 0 ≤ D := by unfold D; linarith
  refine ⟨2*D,fun u hu hx t ht => ?_⟩
  have h0 (i) : |u 0 i| ≤ n := (cabs (u 0) i).trans ((hr _ hx).trans hrn.le)
  have hy := G.transverse hu (.inl rfl) ht hn'.le (h0 1)
  have hz := G.transverse hu (.inr rfl) ht hn'.le (h0 2)
  have hl := G.lower (-(n:ℤ)) hu (by push_cast; linarith [abs_le.mp (h0 0)]) ht
  have hb := G.ceiling (n:ℤ) hu (by push_cast; linarith [abs_le.mp (h0 0)]) ht
  push_cast at hl hb
  have H (i : Fin 3) : |u t i| ≤ D := by
    unfold D
    fin_cases i
    · change |u t 0| ≤ _
      rw [abs_le]; constructor <;> linarith
    · exact hy.trans (by linarith)
    · exact hz.trans (by linarith)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*D),esq]
  have he (i) := sq_le_sq.mpr ((H i).trans (le_abs_self _))
  linarith [he 0,he 1,he 2,sq_nonneg D]

end Base


namespace Model

/-- 单个周期内使用两个光滑截断函数，留出横向扰动所需的区间。 -/
def leftW (x : ℝ) := smoothTransition (4*(x+3)+1) * smoothTransition (4*(1-x)+1)
def rightW (x : ℝ) := smoothTransition (4*(x-2)+1) * smoothTransition (4*(6-x)+1)
def midW (x : ℝ) := smoothTransition (2*(x-1)) * smoothTransition (4*(2-x))

def speed (x y z : ℝ) := 100 + leftW x * (drive x y - 100) +
  rightW x * (drive (3-x) z - 100)

def raw (x y z : ℝ) : E := !₂[
  mask y z * speed x y z + (1-mask y z)*100*midW x,
  mask y z * (rightW x - leftW x) * y,
  mask y z * (rightW x - damp * leftW x) * z]

def part (a : ℝ) (p : E) := raw (p 0-a) (p 1) (p 2)
def idx (p : E) := ⌊(p 0 + 7/2) / 10⌋
def field (p : E) := part (10 * idx p) p

lemma leftW_one {x : ℝ} (hx : x ∈ Icc (-3:ℝ) 1) : leftW x = 1 := by
  rw [leftW,one_of_one_le (by linarith [hx.1]),one_of_one_le (by linarith [hx.2]),one_mul]

lemma leftW_zero {x : ℝ} (hx : x ≤ -13/4 ∨ 5/4 ≤ x) : leftW x = 0 := by
  unfold leftW
  rcases hx with h|h
  · rw [zero_of_nonpos (by linarith),zero_mul]
  · rw [zero_of_nonpos (x := 4*(1-x)+1) (by linarith),mul_zero]

lemma rightW_one {x : ℝ} (hx : x ∈ Icc (2:ℝ) 6) : rightW x = 1 := by
  rw [rightW,one_of_one_le (by linarith [hx.1]),one_of_one_le (by linarith [hx.2]),one_mul]

lemma rightW_zero {x : ℝ} (hx : x ≤ 7/4 ∨ 25/4 ≤ x) : rightW x = 0 := by
  unfold rightW
  rcases hx with h|h
  · rw [zero_of_nonpos (by linarith),zero_mul]
  · rw [zero_of_nonpos (x := 4*(6-x)+1) (by linarith),mul_zero]

lemma midW_zero {x : ℝ} (hx : x ≤ 1 ∨ 2 ≤ x) : midW x = 0 := by
  unfold midW
  rcases hx with h|h
  · rw [zero_of_nonpos (by linarith),zero_mul]
  · rw [zero_of_nonpos (x := 4*(2-x)) (by linarith),mul_zero]

lemma weights (x : ℝ) : 0 ≤ leftW x ∧ leftW x ≤ 1 ∧ 0 ≤ rightW x ∧ rightW x ≤ 1 := by
  have h (a b : ℝ) : 0 ≤ smoothTransition a * smoothTransition b ∧
      smoothTransition a * smoothTransition b ≤ 1 :=
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  exact ⟨(h ..).1,(h ..).2,h ..⟩

lemma part_outside {p : E} {a : ℝ} (h : p 0 - a ≤ -13/4 ∨ 25/4 ≤ p 0 - a) :
    part a p = !₂[mask (p 1) (p 2) * 100,0,0] := by
  have hl : leftW (p 0-a) = 0 := leftW_zero (by rcases h with h|h <;> first | left; linarith | right; linarith)
  have hr : rightW (p 0-a) = 0 := rightW_zero (by rcases h with h|h <;> first | left; linarith | right; linarith)
  have hm : midW (p 0-a) = 0 := midW_zero (by rcases h with h|h <;> first | left; linarith | right; linarith)
  simp [part,raw,speed,hl,hr,hm]

def Inside (a : ℝ) (p : E) := p 0 - a ∈ Ioo (-15/4:ℝ) (27/4)

lemma idx_ok (p : E) : Inside (10*idx p) p := by
  have h := Int.floor_le ((p 0 + 7/2) / 10)
  have h' := Int.lt_floor_add_one ((p 0 + 7/2) / 10)
  unfold Inside idx
  constructor <;> linarith

lemma field_eq {n : ℤ} {p : E} (h : Inside (10*n) p) : field p = part (10*n) p := by
  unfold field
  rcases lt_trichotomy (idx p) n with hl|hl|hl
  · have e : (idx p : ℝ) + 1 ≤ n := by exact_mod_cast (show idx p + 1 ≤ n by omega)
    rw [part_outside (.inr (by linarith [h.1])),part_outside (.inl (by linarith [(idx_ok p).2]))]
  · rw [hl]
  · have e : (n : ℝ) + 1 ≤ idx p := by exact_mod_cast (show n + 1 ≤ idx p by omega)
    rw [part_outside (.inl (by linarith [h.2])),part_outside (.inr (by linarith [(idx_ok p).1]))]

lemma part_reg (a : ℝ) : ContDiff ℝ 1 (part a) := by
  have hL : ContDiff ℝ 1 leftW := by unfold leftW; fun_prop
  have hR : ContDiff ℝ 1 rightW := by unfold rightW; fun_prop
  have hM : ContDiff ℝ 1 midW := by unfold midW; fun_prop
  have hK : ContDiff ℝ 1 (fun p : E => mask (p 1) (p 2)) := by unfold mask; fun_prop
  have hd : ContDiff ℝ 1 (fun p : E => drive (p 0-a) (p 1)) := by unfold drive; fun_prop
  have hd' : ContDiff ℝ 1 (fun p : E => drive (3-(p 0-a)) (p 2)) := by unfold drive; fun_prop
  have hS : ContDiff ℝ 1 (fun p : E => speed (p 0-a) (p 1) (p 2)) := by
    unfold speed; fun_prop
  apply (contDiff_piLp _).mpr
  intro i
  fin_cases i
  · change ContDiff ℝ 1 (fun p : E => mask (p 1) (p 2) * speed (p 0-a) (p 1) (p 2) +
      (1-mask (p 1) (p 2))*100*midW (p 0-a))
    fun_prop
  · change ContDiff ℝ 1 (fun p : E => mask (p 1) (p 2)*(rightW (p 0-a)-leftW (p 0-a))*p 1)
    fun_prop
  · change ContDiff ℝ 1 (fun p : E => mask (p 1) (p 2)*(rightW (p 0-a)-damp*leftW (p 0-a))*p 2)
    fun_prop

lemma field_reg : ContDiff ℝ 1 field := by
  rw [contDiff_iff_contDiffAt]
  intro p
  apply (part_reg (10*idx p)).contDiffAt.congr_of_eventuallyEq
  have hc : Continuous (fun x : E => x 0 - 10*(idx p:ℝ)) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (isOpen_Ioo.eventually_mem (idx_ok p))] with x hx
  exact field_eq hx

lemma field_bounded : ∃ B : ℝ≥0, ∀ p, ‖field p‖ ≤ B := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:E) 50).exists_bound_of_continuousOn
    (part_reg 0).continuous.continuousOn
  refine ⟨M.toNNReal,fun p => le_trans ?_ (Real.le_coe_toNNReal M)⟩
  let x := p 0 - 10*(idx p:ℝ)
  have hx : |x| ≤ 7 := by
    have h : x ∈ Ioo (-15/4:ℝ) (27/4) := idx_ok p
    rw [abs_le]
    constructor <;> linarith [h.1,h.2]
  have aux (y z : ℝ) (hy : |y| ≤ 20) (hz : |z| ≤ 20) : ‖raw x y z‖ ≤ M := by
    have hb : (!₂[x,y,z] : E) ∈ closedBall (0:E) 50 := by
      rw [mem_closedBall_zero_iff,← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 50),esq]
      change x^2 + y^2 + z^2 ≤ 50^2
      linarith [sq_le_sq.mpr (hx.trans (le_abs_self _)),sq_le_sq.mpr (hy.trans (le_abs_self _)),
        sq_le_sq.mpr (hz.trans (le_abs_self _))]
    have he := hM _ hb
    change ‖raw (x-0) y z‖ ≤ M at he
    rwa [sub_zero] at he
  change ‖raw x (p 1) (p 2)‖ ≤ M
  by_cases h : 20 ≤ |p 1| ∨ 20 ≤ |p 2|
  · have e : raw x (p 1) (p 2) = raw x 20 20 := by
      simp [raw,mask_zero h,mask_zero (y := 20) (z := 20) (.inl (by norm_num))]
    rw [e]
    exact aux _ _ (by norm_num) (by norm_num)
  push Not at h
  exact aux _ _ h.1.le h.2.le

end Model


namespace Model

lemma components (n : ℤ) (p : E) (h : Inside (10*n) p) :
    field p 0 = mask (p 1) (p 2) * speed (p 0-10*n) (p 1) (p 2) +
      (1-mask (p 1) (p 2))*100*midW (p 0-10*n) ∧
    field p 1 = mask (p 1) (p 2) * (rightW (p 0-10*n) - leftW (p 0-10*n)) * p 1 ∧
    field p 2 = mask (p 1) (p 2) * (rightW (p 0-10*n) - damp*leftW (p 0-10*n)) * p 2 := by
  rw [field_eq h]
  exact ⟨rfl,rfl,rfl⟩

lemma inner (n : ℤ) (p : E) (h : Inside (10*n) p) (hy : |p 1| ≤ 12) (hz : |p 2| ≤ 12) :
    field p 0 = speed (p 0-10*n) (p 1) (p 2) ∧
    field p 1 = (rightW (p 0-10*n) - leftW (p 0-10*n)) * p 1 ∧
    field p 2 = (rightW (p 0-10*n) - damp*leftW (p 0-10*n)) * p 2 := by
  simpa [mask_one hy hz] using components n p h

lemma speed_left {x : ℝ} (h : x ∈ Icc (-3:ℝ) 1) (y z : ℝ) :
    speed x y z = drive x y := by
  rw [speed,leftW_one h,rightW_zero (.inl (by linarith [h.2]))]
  ring

lemma speed_right {x : ℝ} (h : x ∈ Icc (2:ℝ) 6) (y z : ℝ) :
    speed x y z = drive (3-x) z := by
  rw [speed,rightW_one h,leftW_zero (.inr (by linarith [h.1]))]
  ring

lemma link_aux (n : ℤ) (p : E)
    (h : p 0 - 10*n ∈ Icc (-7/2:ℝ) (-3) ∨ p 0 - 10*n ∈ Icc (1:ℝ) 2 ∨
      p 0 - 10*n ∈ Icc (6:ℝ) (13/2)) (hy : |p 1| ≤ 12) (hz : |p 2| ≤ 12) :
    100 ≤ field p 0 ∧ |field p 1| ≤ |p 1| ∧ p 2 * field p 2 ≤ p 2 ^ 2 := by
  let x := p 0-10*n
  have hn : Inside (10*n) p := by
    rcases h with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ <;> constructor <;> linarith
  obtain ⟨h0,h1,h2⟩ := inner n p hn hy hz
  obtain ⟨l,l',r,r'⟩ := weights x
  have hd : 100 ≤ drive x (p 1) := by
    apply drive_pos
    change x ∈ Icc (-7/2:ℝ) (-3) ∨ x ∈ Icc (1:ℝ) 2 ∨ x ∈ Icc (6:ℝ) (13/2) at h
    rcases h with ⟨h,h'⟩|⟨h,h'⟩|⟨h,h'⟩
    · exact .inl ⟨by linarith,by linarith⟩
    · exact .inr h
    · exact .inr (by linarith)
  have he : 100 ≤ drive (3-x) (p 2) := by
    apply drive_pos
    change x ∈ Icc (-7/2:ℝ) (-3) ∨ x ∈ Icc (1:ℝ) 2 ∨ x ∈ Icc (6:ℝ) (13/2) at h
    rcases h with ⟨h,h'⟩|⟨h,h'⟩|⟨h,h'⟩
    · exact .inr (by linarith)
    · exact .inr (by linarith)
    · exact .inl ⟨by linarith,by linarith⟩
  rw [h0,h1,h2]
  change 100 ≤ speed x (p 1) (p 2) ∧ |(rightW x - leftW x) * p 1| ≤ |p 1| ∧
    p 2 * ((rightW x-damp*leftW x) * p 2) ≤ p 2^2
  refine ⟨?_,?_,?_⟩
  · unfold speed
    linarith [mul_nonneg l (sub_nonneg.mpr hd),mul_nonneg r (sub_nonneg.mpr he)]
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)
  · have hp : rightW x - damp*leftW x ≤ 1 := by unfold damp; linarith
    linarith [mul_le_mul_of_nonneg_right hp (sq_nonneg (p 2))]

lemma cell (n : ℤ) : Cell field (10*n) := by
  constructor
  · rintro p ⟨h1,h2,hy,hz⟩
    have h : p 0 - 10*n ∈ Icc (-3:ℝ) 1 := ⟨by linarith,by linarith⟩
    obtain ⟨h0,hY,hZ⟩ := inner n p ⟨by linarith,by linarith⟩ hy hz
    rw [h0,hY,hZ,speed_left h,leftW_one h,rightW_zero (.inl (by linarith))]
    simp
  · rintro p ⟨h1,h2,hy,hz⟩
    have h : p 0 - 10*n ∈ Icc (2:ℝ) 6 := ⟨by linarith,by linarith⟩
    obtain ⟨h0,hY,hZ⟩ := inner n p ⟨by linarith,by linarith⟩ hy hz
    rw [h0,hY,hZ,speed_right h,rightW_one h,leftW_zero (.inr (by linarith)),
      show 3-(p 0-10*n) = 10*n+3-p 0 by ring]
    simp
  · intro p hp hy hz
    rcases hp with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact link_aux n p (.inr (.inl ⟨by linarith,by linarith⟩)) hy hz
    rcases le_total (p 0-10*n) (13/2) with h|h
    · exact link_aux n p (.inr (.inr ⟨by linarith,h⟩)) hy hz
    exact link_aux (n+1) p (.inl ⟨by push_cast; linarith,by push_cast;linarith⟩) hy hz
  · rintro p ⟨h1,h2,hy,hz⟩
    obtain ⟨h0,hY,hZ⟩ := inner n p ⟨by linarith,by linarith⟩ hy hz
    rw [h0,hY,hZ,speed,leftW_zero (.inr (by linarith)),rightW_zero (.inl (by linarith))]
    simp
end Model


namespace Model

lemma idle {p : E} {n : ℤ} (h : Inside (10*n) p)
    (hm : mask (p 1) (p 2) = 0) (hx : p 0-10*n ≤ 1 ∨ 2 ≤ p 0-10*n) :
    field p = 0 := by
  obtain ⟨e0,e1,e2⟩ := components n p h
  ext i
  fin_cases i <;> simp [e0,e1,e2,hm,midW_zero hx]

lemma base : Base field := by
  refine ⟨field_reg,field_bounded,cell,?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨-,h1,h2⟩ := components _ _ (idx_ok p)
    simp [h1,h2,mask_zero hp]
  · intro n p hp
    have h : Inside (10*n) p := ⟨by linarith,by linarith⟩
    have he : p 0-10*n = 7/4 := by linarith
    have hl := leftW_zero (x := 7/4) (.inr (by norm_num))
    have hr := rightW_zero (x := 7/4) (.inl le_rfl)
    have hm : midW (7/4) = 1 := by
      rw [midW,one_of_one_le (by norm_num),one_of_one_le (by norm_num),one_mul]
    rw [(components _ _ h).1,he,hm,speed,hl,hr]
    linarith
  · intro n p hp h
    rcases hp with he|he
    · exact idle (n := n) ⟨by linarith,by linarith⟩ (mask_zero h) (.inl (by linarith))
    · exact idle (n := n) ⟨by linarith,by linarith⟩ (mask_zero h) (.inr (by linarith))
  · intro n p hp
    have h : Inside (10*n) p := ⟨by linarith,by linarith⟩
    have he : p 0-10*n = -3 := by linarith
    rcases (mask_nn (p 1) (p 2)).eq_or_lt with h0|h0
    · exact .inl (idle h h0.symm (.inl (by linarith)))
    right
    rw [(components _ _ h).1,he,midW_zero (.inl (by norm_num)),mul_zero,add_zero,
      speed_left ⟨le_rfl,by norm_num⟩]
    exact mul_pos h0 (lt_of_lt_of_le (by norm_num : (0:ℝ)<100)
      (drive_pos (.inl ⟨by norm_num,by norm_num⟩) _))
  · intro n p hl hr
    have h : Inside (10*n) p := ⟨by linarith,by linarith⟩
    obtain ⟨h0,h1,h2⟩ := components n p h
    obtain ⟨L,L',R,R'⟩ := weights (p 0-10*n)
    have hM := mask_nn (p 1) (p 2)
    have hM' := mask_le (p 1) (p 2)
    refine ⟨_,_,h1,h2,?_,?_,?_,?_,?_⟩
    · apply mul_le_mul_of_nonneg_left _ hM
      unfold damp; linarith
    · exact (mul_le_of_le_one_right hM (by linarith)).trans hM'
    · intro hh
      have hx : p 0 - 10*n ∈ Icc (-3:ℝ) 1 := ⟨by linarith,by linarith⟩
      rw [h0,speed_left hx,leftW_one hx,rightW_zero (.inl (by linarith)),
        midW_zero (.inl (by linarith))]
      unfold damp
      constructor
      · linarith
      · linarith [mul_le_mul_of_nonneg_left
          (drive_max (show p 0-10*n ≤ 2 by linarith) (p 1)) hM]
    · intro he hy
      rcases hM.eq_or_lt with hz | hz
      · exact .inl (idle h hz.symm (.inl (by linarith)))
      right
      rw [h0,speed_left (by constructor <;> linarith),midW_zero (.inl (by linarith)),
        drive_lin (by linarith) hy,mul_zero,add_zero]
      exact mul_neg_of_pos_of_neg hz (by linarith)
    · intro he hy
      rcases hM.eq_or_lt with hz | hz
      · exact .inl (idle h hz.symm (.inr (by linarith)))
      right
      rw [h0,speed_right (by constructor <;> linarith),midW_zero (.inr (by linarith)),
        drive_lin (by linarith) hy,mul_zero,add_zero]
      exact mul_neg_of_pos_of_neg hz (by linarith)

end Model


lemma Env.impossible (A : Env) (hg : Base A.g)
    (h : Spans (A.zone (-3) 10 10) 4) : False := by
  have H (n : ℕ) : Spans (A.zone (10*n-3) 10 10) 4 := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have hc : Cell A.g (10*(n:ℝ)) := by simpa using hg.cells n
      have hw : ∀ p : E, p 0 = 10*(n:ℝ)+7/4 → 100 ≤ A.g p 0 := by simpa using hg.wall n
      rw [show 10*((n+1:ℕ):ℝ)-3 = 10*(n:ℝ)+7 by push_cast; ring]
      exact A.step hc hw ih
  obtain ⟨n,hn⟩ := exists_nat_gt (A.R + 3)
  obtain ⟨p,hp⟩ := (H n).nonempty
  have ha := A.safe_le hp.1 hp.2.1
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma not_baire (g : E → E) (hg : Base g) :
    ¬ @BaireSpace V (whitneyTopology 3 1) := by
  intro hb
  let center : V := ⟨g, by simpa using hg.reg, hg.bounded⟩
  let K := Slice (-3) 10 10
  let U := tube center (1/10000)
  have hopen : IsOpen U := tube_open center (by norm_num)
  obtain ⟨n,v,hv,hn⟩ := common_bound hb (K := K) (box_compact _ _ _ (by norm_num) (by norm_num))
    hopen ⟨center,tube_self _ (by norm_num)⟩
  obtain ⟨W,hw,hs,hp⟩ := patch_nhds (inter_mem (hopen.mem_nhds hv) hn)
  obtain ⟨B,hB⟩ := hg.bd
  have bound (w) (h : w ∈ W) (p : E) : ‖w.val p‖ ≤ ((B+1 : ℝ≥0) : ℝ) := by
    have he : dist (w.val p) (g p) < 1/10000 := tube_dist (hs h).1 p
    rw [dist_eq_norm] at he
    push_cast
    linarith [hB p,norm_sub_norm_le (w.val p) (g p)]
  let A : Env := ⟨g,v,W,hw,hp,fun _ h => tube_near (hs h).1,B+1,bound,n⟩
  have hi (x : E) (hx : x ∈ K) : x ∈ A.zone (-3) 10 10 := by
    refine ⟨?_,hx⟩
    intro w hmem _ t ht
    have hd : Sol w.val ((A.fixed w hmem).u x) := (A.fixed w hmem).sol x
    have he := follow hd (smooth w).continuous w ht (fun _ _ => rfl)
    rw [Family.zero,sub_zero] at he
    change (A.fixed w hmem).u x t = flow w x t at he
    rw [he]
    exact (hs hmem).2 x hx t ht
  let f (t : ℝ) : E := !₂[-3,t,0]
  have cf : Continuous f := by
    refine (PiLp.continuous_toLp 2 _).comp (show Continuous (fun t : ℝ => ![(-3:ℝ),t,0]) from ?_)
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hpc : IsPreconnected (f '' Icc (-4) 4) :=
    isPreconnected_Icc.image f cf.continuousOn
  apply A.impossible hg
  have hspan : Spans (f '' Icc (-4) 4) 4 :=
    spans_preconnected hpc (mem_image_of_mem _ (left_mem_Icc.mpr (by norm_num)))
      (mem_image_of_mem _ (right_mem_Icc.mpr (by norm_num))) le_rfl le_rfl
  apply hspan.mono
  rintro _ ⟨t,ht,rfl⟩
  apply hi
  change (-3:ℝ) ≤ -3 ∧ (-3:ℝ) ≤ -3 ∧ |t| ≤ 10 ∧ |(0:ℝ)| ≤ 10
  exact ⟨le_rfl,le_rfl,abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩,by norm_num⟩

end Corridor

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_162776.main) := by
  intro h
  exact Corridor.not_baire _ Corridor.Model.base (h 3 1 (by decide) (by decide))
