import OMAStatements.S_mo_235288

/-!
平移第一支飞镖到原点。固定其余 n 支飞镖及 k 个有向超平面后，
slice 是同时满足这些约束的球心集合。F 对该集合非空的指示函数
积分，方向使用球面面积测度，截距使用 Lebesgue 测度。

多加一支飞镖时，增量由球心集合的单位邻域体积决定。小直径时，
这个增量的一阶项是方向宽度积分的一半，恰好对应多加一个超平面。
大直径情形的贡献随 n 指数衰减。递推的起点 k = d 由线性换元给出。
-/

open Filter MeasureTheory Metric Set
open scoped Classical Topology RealInnerProductSpace InnerProductSpace
open OMA.S_mo_235288
noncomputable section

namespace Darts

abbrev U (d : ℕ) := sphere (0 : Space d) 1

def σ (d : ℕ) : Measure (U d) := (volume : Measure (Space d)).toSphere
instance (d : ℕ) : IsFiniteMeasure (σ d) := by unfold σ; infer_instance

def B (d : ℕ) := closedBall (0 : Space d) 1
def b (d : ℕ) := volume.real (B d)

def dirs (d k : ℕ) := Measure.pi (fun _ : Fin k => σ d)
instance (d k : ℕ) : IsFiniteMeasure (dirs d k) := by unfold dirs; infer_instance

def detU {d : ℕ} (u : Fin d → U d) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin d => (u i).val j)
def M (d : ℕ) : ℝ := ∫ u, |detU u| ∂dirs d d

def slice {d n k : ℕ} (x : Fin n → Space d) (u : Fin k → U d) (t : Fin k → ℝ) :=
  {c : Space d | c ∈ B d ∧ (∀ i, ‖x i - c‖ ≤ 1) ∧ ∀ j, ⟪(u j).val, c⟫_ℝ = t j}

def event (d n k : ℕ) := {p : (Fin n → Space d) × (Fin k → U d) × (Fin k → ℝ) |
  (slice p.1 p.2.1 p.2.2).Nonempty}
def F (d n k : ℕ) := (volume.prod ((dirs d k).prod volume)).real (event d n k) / b d ^ n

def anchored (d n : ℕ) := {x : Fin n → Space d | ∃ c ∈ B d, ∀ i, ‖x i - c‖ ≤ 1}
def thick {d : ℕ} (S : Set (Space d)) := {x : Space d | ∃ c ∈ S, ‖x - c‖ ≤ 1}
def width {d : ℕ} (S : Set (Space d)) (u : U d) :=
  (volume : Measure ℝ).real ((fun c => ⟪u.val, c⟫_ℝ) '' S)
def W {d : ℕ} (S : Set (Space d)) := ∫ u, width S u ∂σ d

abbrev Param (d n k : ℕ) := (Fin n → Space d) × (Fin k → U d) × (Fin k → ℝ)
abbrev μ (d n k : ℕ) : Measure (Param d n k) := volume.prod ((dirs d k).prod volume)
instance (d n k : ℕ) : SFinite (μ d n k) := by
  unfold μ
  have h : SFinite (dirs d k) := inferInstance
  infer_instance

abbrev cut {d n k : ℕ} (p : Param d n k) := slice p.1 p.2.1 p.2.2

def supp {d : ℕ} (S : Set (Space d)) (u : U d) := sSup ((fun c => ⟪u.val, c⟫_ℝ) '' S)
def excess {d : ℕ} (S : Set (Space d)) := volume.real (thick S) - (if S.Nonempty then b d else 0)

/-! ### 从差分极限得到多项式增长的首项 -/

private theorem stepLimit_pow_diff (m : ℕ) :
    Tendsto (fun n : ℕ =>
      (((n : ℝ) + 1) ^ (m + 1) - (n : ℝ) ^ (m + 1)) / (n : ℝ) ^ m)
      atTop (𝓝 ((m : ℝ) + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hh : Tendsto (fun n : ℕ =>
        (1 + (n : ℝ)⁻¹) *
          ((((n : ℝ) + 1) ^ (m + 1) - (n : ℝ) ^ (m + 1)) / (n : ℝ) ^ m) + 1)
        atTop (𝓝 ((m : ℝ) + 1 + 1)) := by
      simpa using ((hi.const_add 1).mul ih).add_const 1
    have hh' : Tendsto (fun n : ℕ =>
        (1 + (n : ℝ)⁻¹) *
          ((((n : ℝ) + 1) ^ (m + 1) - (n : ℝ) ^ (m + 1)) / (n : ℝ) ^ m) + 1)
        atTop (𝓝 (((m + 1 : ℕ) : ℝ) + 1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hh
    apply hh'.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    field_simp [hn', pow_succ]
    ring

theorem stepLimit (f : ℕ → ℝ) (m : ℕ) (a : ℝ)
    (h : Tendsto (fun n : ℕ => (f (n+1) - f n) / (n : ℝ)^m) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => f n / (n : ℝ)^(m+1)) atTop (𝓝 (a / (m+1))) := by
  let g : ℕ → ℝ := fun n => ((n : ℝ) + 1) ^ (m + 1) - (n : ℝ) ^ (m + 1)
  let c : ℝ := a / ((m : ℝ) + 1)
  have hg : ∀ n, 0 < g n := by
    intro n
    dsimp [g]
    exact sub_pos.mpr (pow_lt_pow_left₀ (by linarith) (Nat.cast_nonneg n) (by omega))
  have hG : Tendsto (fun n : ℕ => (n : ℝ) ^ (m + 1)) atTop atTop :=
    (tendsto_pow_atTop (by omega : m + 1 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hsumg : ∀ n, (∑ i ∈ Finset.range n, g i) = (n : ℝ) ^ (m + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [g, Nat.cast_succ]
      ring
  have hratio : Tendsto (fun n => (f (n + 1) - f n) / g n) atTop (𝓝 c) := by
    have hh := h.div (stepLimit_pow_diff m) (by positivity : (m : ℝ) + 1 ≠ 0)
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have hg' : ((n : ℝ) + 1) ^ (m + 1) - (n : ℝ) ^ (m + 1) ≠ 0 :=
      ne_of_gt (hg n)
    dsimp [g]
    field_simp [hn', hg']
  let u : ℕ → ℝ := fun n => (f (n + 1) - f n) - c * g n
  have hu : Asymptotics.IsLittleO atTop u g := by
    apply (Asymptotics.isLittleO_iff_tendsto' (Filter.Eventually.of_forall
      (fun n (hn : g n = 0) => False.elim ((ne_of_gt (hg n)) hn)))).mpr
    have hh : Tendsto (fun n => (f (n + 1) - f n) / g n - c) atTop (𝓝 0) := by
      simpa using hratio.sub_const c
    apply hh.congr'
    exact Filter.Eventually.of_forall fun n => by
      dsimp [u]
      simp only [sub_div, mul_div_cancel_right₀ _ (ne_of_gt (hg n))]
  have hsumu : ∀ n, (∑ i ∈ Finset.range n, u i) =
      f n - f 0 - c * (n : ℝ) ^ (m + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [u, g, Nat.cast_succ]
      ring
  have hsum := hu.sum_range (fun n => (hg n).le)
    (show Tendsto (fun n => ∑ i ∈ Finset.range n, g i) atTop atTop by
      simpa only [hsumg] using hG)
  have hz : Tendsto (fun n : ℕ =>
      (f n - f 0 - c * (n : ℝ) ^ (m + 1)) / (n : ℝ) ^ (m + 1)) atTop (𝓝 0) := by
    simpa only [hsumu, hsumg] using hsum.tendsto_div_nhds_zero
  have hc : Tendsto (fun n : ℕ => f 0 / (n : ℝ) ^ (m + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hG
  have hh : Tendsto (fun n : ℕ =>
      (f n - f 0 - c * (n : ℝ) ^ (m + 1)) / (n : ℝ) ^ (m + 1) +
      f 0 / (n : ℝ) ^ (m + 1) + c) atTop (𝓝 c) := by
    simpa using (hz.add hc).add_const c
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  field_simp [hn']
  ring

/-! ### 阶乘上界的衰减 -/

theorem shrink (C : ℕ → ℝ)
    (h : ∀ d : ℕ, 0 < d →
      (C d)^2 ≤ (d : ℝ)^d / (4^d * d.factorial)) :
    Tendsto C atTop (𝓝 0) := by
  have hgeom : Tendsto (fun d : ℕ => (Real.exp 1 / 4)^d)
      atTop (𝓝 (0 : ℝ)) := by
    apply tendsto_pow_atTop_nhds_zero_of_lt_one
    · positivity
    · have he := Real.exp_one_lt_three
      linarith
  have hbound : ∀ d : ℕ,
      (d : ℝ)^d / (4^d * d.factorial) ≤ (Real.exp 1 / 4)^d := by
    intro d
    have hexp : Real.exp (d : ℝ) = (Real.exp 1)^d := by
      simpa using Real.exp_nat_mul (1 : ℝ) d
    calc
      (d : ℝ)^d / (4^d * d.factorial)
          = ((d : ℝ)^d / (d.factorial : ℝ)) / (4 : ℝ)^d := by
              rw [div_div, mul_comm]
      _ ≤ Real.exp (d : ℝ) / (4 : ℝ)^d :=
        div_le_div_of_nonneg_right
          (Real.pow_div_factorial_le_exp (d : ℝ) (Nat.cast_nonneg d) d)
          (by positivity)
      _ = (Real.exp 1 / 4)^d := by rw [hexp, div_pow]
  have hsq : Tendsto (fun d : ℕ => (C d)^2) atTop (𝓝 (0 : ℝ)) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun d => sq_nonneg (C d))
      ?_ hgeom
    filter_upwards [eventually_atTop.2 ⟨1, fun d hd => hd⟩] with d hd
    exact (h d (by omega)).trans (hbound d)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using hsq.sqrt

/-! ### 零个超平面的情形 -/

lemma fzero (d n : ℕ) : F d n 0 = volume.real (anchored d n) / b d ^ n := by
  have h : event d n 0 = anchored d n ×ˢ
      ((Set.univ : Set (Fin 0 → U d)) ×ˢ (Set.univ : Set (Fin 0 → ℝ))) := by
    ext p
    simp [event, slice, Set.Nonempty, anchored]
  rw [F, h, measureReal_prod_prod, measureReal_prod_prod]
  have he : ∀ {α : Type} [MeasurableSpace α] (ν : Measure α) [SigmaFinite ν],
      (Measure.pi (fun _ : Fin 0 => ν)).real univ = 1 := by
    intro α m ν i
    rw [measureReal_def, Measure.pi_univ]
    simp
  change volume.real (anchored d n) * ((Measure.pi (fun _ : Fin 0 => σ d)).real univ *
    (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ))).real univ) / _ = _
  rw [he, he, mul_one, mul_one]

lemma wpos {d : ℕ} (S : Set (Space d)) : 0 ≤ W S :=
  integral_nonneg fun _ => measureReal_nonneg

lemma emptyEx {d : ℕ} {S : Set (Space d)} (h : ¬S.Nonempty) :
    |excess S - W S / 2| = 0 := by
  rw [Set.not_nonempty_iff_eq_empty.mp h]
  simp [excess, thick, W, width]

def mainConst (d m : ℕ) : ℝ := b d * M d / ((2 * b d)^m * m.factorial)

/-! ### 球心集合与参数集的紧性 -/

lemma bp (d : ℕ) : 0 < b d := by
  unfold b B
  exact ENNReal.toReal_pos
    (ne_of_gt (measure_closedBall_pos volume (0 : Space d) zero_lt_one))
    (isCompact_closedBall (0 : Space d) 1).measure_lt_top.ne

lemma ac (d n : ℕ) : IsCompact (anchored d n) := by
  let K : Set (Space d × (Fin n → Space d)) :=
    B d ×ˢ closedBall 0 1
  let f : Space d × (Fin n → Space d) → (Fin n → Space d) :=
    fun q i => q.2 i + q.1
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : Space d) 1).prod (isCompact_closedBall 0 1)
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    exact ((continuous_apply i).comp continuous_snd).add continuous_fst
  have heq : f '' K = anchored d n := by
    ext x
    constructor
    · rintro ⟨⟨c, y⟩, hq, rfl⟩
      refine ⟨c, hq.1, ?_⟩
      have hy : ∀ i, ‖y i‖ ≤ 1 := by
        simpa only [mem_closedBall, dist_zero_right,
          pi_norm_le_iff_of_nonneg zero_le_one] using hq.2
      intro i
      simpa [f] using hy i
    · rintro ⟨c, hc, hx⟩
      refine ⟨(c, fun i => x i - c), ⟨hc, ?_⟩, ?_⟩
      · simpa only [mem_closedBall, dist_zero_right,
          pi_norm_le_iff_of_nonneg zero_le_one] using hx
      · funext i
        simp [f]
  rw [← heq]
  exact hK.image hf

lemma sc {d n k : ℕ} (x : Fin n → Space d) (u : Fin k → U d)
    (t : Fin k → ℝ) : IsCompact (slice x u t) := by
  change IsCompact (B d ∩ ({c | ∀ i, ‖x i - c‖ ≤ 1} ∩
    {c | ∀ j, ⟪(u j).val, c⟫_ℝ = t j}))
  apply (isCompact_closedBall (0 : Space d) 1).inter_right
  apply IsClosed.inter
  · simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le
      ((continuous_const.sub continuous_id).norm) continuous_const
  · simp only [ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq
      (continuous_const.inner continuous_id) continuous_const

lemma cv {d n k : ℕ} (p : Param d n k) : Convex ℝ (cut p) := by
  intro x hx y hy a b ha hb hab
  refine ⟨(convex_closedBall (0 : Space d) 1) hx.1 hy.1 ha hb hab, ?_, ?_⟩
  · intro i
    have hxi : x ∈ closedBall (p.1 i) 1 := by
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
      exact hx.2.1 i
    have hyi : y ∈ closedBall (p.1 i) 1 := by
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
      exact hy.2.1 i
    have hi := (convex_closedBall (p.1 i) 1) hxi hyi ha hb hab
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hi
    exact hi
  · intro j
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hx.2.2 j, hy.2.2 j, ← add_mul, hab, one_mul]

lemma tbound {d n k : ℕ} (p : Param d n k) (h : (cut p).Nonempty) :
    p.2.2 ∈ closedBall (0 : Fin k → ℝ) 1 := by
  rcases h with ⟨c, hc⟩
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  rw [← hc.2.2 j]
  have hu : ‖(p.2.1 j).val‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using (p.2.1 j).property
  have hc' : ‖c‖ ≤ 1 := by
    simpa only [B, mem_closedBall, dist_zero_right] using hc.1
  calc
    ‖⟪(p.2.1 j).val, c⟫_ℝ‖ ≤ ‖(p.2.1 j).val‖ * ‖c‖ := norm_inner_le_norm _ _
    _ = ‖c‖ := by rw [hu, one_mul]
    _ ≤ 1 := hc'

lemma ec (d n k : ℕ) : IsCompact (event d n k) := by
  let K : Set (((Fin n → Space d) × (Fin k → U d)) × Space d) :=
    (anchored d n ×ˢ univ) ×ˢ B d
  let R : Set (((Fin n → Space d) × (Fin k → U d)) × Space d) :=
    {q | ∀ i, ‖q.1.1 i - q.2‖ ≤ 1}
  let f : (((Fin n → Space d) × (Fin k → U d)) × Space d) → Param d n k :=
    fun q => (q.1.1, q.1.2, fun j => ⟪(q.1.2 j).val, q.2⟫_ℝ)
  have hK : IsCompact K :=
    ((ac d n).prod (isCompact_univ : IsCompact (univ : Set (Fin k → U d)))).prod
      (isCompact_closedBall (0 : Space d) 1)
  have hR : IsClosed R := by
    dsimp [R]
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro i
    exact isClosed_le
      ((((continuous_apply i).comp continuous_fst.fst).sub continuous_snd).norm)
      continuous_const
  have hf : Continuous f := by
    apply Continuous.prodMk
    · exact continuous_fst.fst
    · apply Continuous.prodMk
      · exact continuous_fst.snd
      · apply continuous_pi
        intro j
        exact (continuous_subtype_val.comp
          ((continuous_apply j).comp continuous_fst.snd)).inner continuous_snd
  have heq : f '' (K ∩ R) = event d n k := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨q.2, hq.1.2, hq.2, ?_⟩
      intro j
      rfl
    · rintro ⟨c, hc, hxc, htc⟩
      refine ⟨((p.1, p.2.1), c), ⟨⟨⟨?_, mem_univ _⟩, hc⟩, hxc⟩, ?_⟩
      · exact ⟨c, hc, hxc⟩
      · apply Prod.ext
        · rfl
        · apply Prod.ext
          · rfl
          · exact funext htc
  rw [← heq]
  exact (hK.inter_right hR).image hf

/-! ### 大直径的球心集合迫使所有飞镖落入更小的球 -/

theorem smallBad (d : ℕ) (hd : 0 < d) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (A : (n : ℕ) → Set (Fin n → Space d)),
      (∀ n, IsCompact (A n)) ∧
      Tendsto (fun n => volume.real (A n) / b d ^ n) atTop (𝓝 0) ∧
      ∀ (n k : ℕ) (x : Fin n → Space d) (u : Fin k → U d) (t : Fin k → ℝ),
        x ∉ A n → ∀ c ∈ slice x u t, ∀ z ∈ slice x u t, ‖c-z‖ ≤ δ := by
  classical
  obtain ⟨η, hη, hconv⟩ :=
    exists_forall_closed_ball_dist_add_le_two_sub (Space d) hδ
  let ε : ℝ := min η 1 / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεη : 4 * ε ≤ η := by
    dsimp [ε]
    linarith [min_le_left η (1 : ℝ)]
  have hε1 : ε ≤ 1 / 4 := by
    dsimp [ε]
    linarith [min_le_right η (1 : ℝ)]
  let r : ℝ := 1 - ε
  have hr : 0 < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  obtain ⟨s, hsB, hs, hcover⟩ :=
    (isCompact_closedBall (0 : Space d) 1).finite_cover_balls hε
  let : Fintype s := hs.fintype
  let A : (n : ℕ) → Set (Fin n → Space d) :=
    fun n => ⋃ a : s, closedBall (fun _ : Fin n => (a : Space d)) r
  have hvol (a : Space d) :
      volume.real (closedBall a r) = r ^ d * b d := by
    simpa [Space, b, B] using
      (Measure.addHaar_real_closedBall' (volume : Measure (Space d)) a hr.le)
  have hprod (n : ℕ) (a : s) :
      volume.real (closedBall (fun _ : Fin n => (a : Space d)) r) =
        (r ^ d * b d) ^ n := by
    simp only [measureReal_def, volume_pi_closedBall _ hr.le,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
    change (volume.real (closedBall (a : Space d) r)) ^ n = _
    rw [hvol]
  have hbound (n : ℕ) :
      volume.real (A n) / b d ^ n ≤ (Fintype.card s : ℝ) * (r ^ d) ^ n := by
    have h := measureReal_iUnion_fintype_le
      (μ := (volume : Measure (Fin n → Space d)))
      (fun a : s => closedBall (fun _ : Fin n => (a : Space d)) r)
    have hv : volume.real (A n) ≤ (Fintype.card s : ℝ) * (r ^ d * b d) ^ n := by
      simpa only [A, hprod, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h
    apply (div_le_iff₀ (pow_pos (bp d) n)).2
    calc
      volume.real (A n) ≤ (Fintype.card s : ℝ) * (r ^ d * b d) ^ n := hv
      _ = (Fintype.card s : ℝ) * (r ^ d) ^ n * b d ^ n := by rw [mul_pow]; ring
  refine ⟨A, ?_, ?_, ?_⟩
  · intro n
    exact isCompact_iUnion (fun a : s => isCompact_closedBall _ _)
  · have hlim :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hr.le d)
        (pow_lt_one₀ hr.le hr1 (Nat.ne_of_gt hd))).const_mul (Fintype.card s : ℝ)
    apply squeeze_zero (fun n => div_nonneg (measureReal_nonneg) (pow_nonneg (bp d).le n))
      hbound
    simpa only [mul_zero] using hlim
  · intro n k x u t hx c hc z hz
    by_contra hcz
    have hsep : δ ≤ ‖c - z‖ := (lt_of_not_ge hcz).le
    let m : Space d := (1 / 2 : ℝ) • (c + z)
    have hc1 : ‖c‖ ≤ 1 := by simpa [B, mem_closedBall, dist_eq_norm] using hc.1
    have hz1 : ‖z‖ ≤ 1 := by simpa [B, mem_closedBall, dist_eq_norm] using hz.1
    have hm : m ∈ closedBall (0 : Space d) 1 := by
      simp only [mem_closedBall, dist_zero_right]
      dsimp [m]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have := norm_add_le c z
      linarith
    obtain ⟨a, ha, hma⟩ := mem_iUnion₂.mp (hcover hm)
    have hma' : ‖m - a‖ < ε := by simpa [mem_ball, dist_eq_norm] using hma
    apply hx
    change x ∈ ⋃ a : s, closedBall (fun _ : Fin n => (a : Space d)) r
    apply mem_iUnion.mpr
    refine ⟨⟨a, ha⟩, ?_⟩
    rw [mem_closedBall, dist_pi_le_iff hr.le]
    intro i
    rw [dist_eq_norm]
    have hxy : δ ≤ ‖(x i - c) - (x i - z)‖ := by
      have heq : (x i - c) - (x i - z) = z - c := by abel
      rw [heq, norm_sub_rev]
      exact hsep
    have hsum := hconv (hc.2.1 i) (hz.2.1 i) hxy
    have hmid : ‖x i - m‖ ≤ 1 - η / 2 := by
      have heq : x i - m = (1 / 2 : ℝ) • ((x i - c) + (x i - z)) := by
        dsimp [m]
        module
      rw [heq, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    have htri := norm_add_le (x i - m) (m - a)
    have heq : x i - m + (m - a) = x i - a := by abel
    rw [heq] at htri
    dsimp [r]
    linarith

/-! ### 第一支飞镖与大球边界的影响 -/

private theorem anchor_coordinates_preserving (d n : ℕ) :
    MeasurePreserving
      (fun x : Fin (n + 1) → Space d =>
        (x 0, fun i : Fin n => x i.succ - x 0))
      volume volume := by
  have hs : MeasurePreserving
      (fun p : Space d × (Fin n → Space d) =>
        (p.1, fun i => p.2 i - p.1)) volume volume := by
    exact (MeasurePreserving.id (volume : Measure (Space d))).skew_product
      (by fun_prop) (Filter.Eventually.of_forall fun a =>
        (measurePreserving_sub_right (volume : Measure (Fin n → Space d))
          (fun _ => a)).map_eq)
  exact hs.comp (volume_preserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => Space d) 0)

private theorem anchor_volume_bounds (d n : ℕ) (r : ℝ) :
    volume.real (closedBall (0 : Space d) (r - 2)) * volume.real (anchored d n) ≤
      volume.real (configurations d (n + 1) r) ∧
    volume.real (configurations d (n + 1) r) ≤
      volume.real (closedBall (0 : Space d) r) * volume.real (anchored d n) := by
  let f : (Fin (n + 1) → Space d) → Space d × (Fin n → Space d) :=
    fun x => (x 0, fun i => x i.succ - x 0)
  have hm (t : ℝ) :
      volume (f ⁻¹' (closedBall (0 : Space d) t ×ˢ anchored d n)) =
        volume (closedBall (0 : Space d) t) * volume (anchored d n) := by
    rw [(anchor_coordinates_preserving d n).measure_preimage
      (measurableSet_closedBall.prod (ac d n).measurableSet).nullMeasurableSet]
    exact Measure.prod_prod _ _
  have hu : configurations d (n + 1) r ⊆
      f ⁻¹' (closedBall (0 : Space d) r ×ˢ anchored d n) := by
    intro x hx
    rcases hx with ⟨hx, c, hc⟩
    refine ⟨?_, c - x 0, ?_, ?_⟩
    · simpa [f, mem_closedBall, dist_eq_norm] using hx 0
    · simpa [B, mem_closedBall, dist_eq_norm, norm_sub_rev] using hc 0
    · intro i
      change ‖(x i.succ - x 0) - (c - x 0)‖ ≤ 1
      have he : (x i.succ - x 0) - (c - x 0) = x i.succ - c := by abel
      rw [he]
      exact hc i.succ
  have hl : f ⁻¹' (closedBall (0 : Space d) (r - 2) ×ˢ anchored d n) ⊆
      configurations d (n + 1) r := by
    intro x hx
    rcases hx with ⟨hx, c, hc, hxc⟩
    have hx0 : ‖x 0‖ ≤ r - 2 := by
      simpa [f, mem_closedBall, dist_eq_norm] using hx
    have hc0 : ‖c‖ ≤ 1 := by simpa [B, mem_closedBall, dist_eq_norm] using hc
    have hrel (i : Fin n) : ‖x i.succ - x 0‖ ≤ 2 := by
      have hi : ‖(x i.succ - x 0) - c‖ ≤ 1 := hxc i
      have ht := norm_add_le ((x i.succ - x 0) - c) c
      rw [sub_add_cancel] at ht
      linarith
    refine ⟨?_, x 0 + c, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · linarith
      · have ht := norm_add_le (x j.succ - x 0) (x 0)
        rw [sub_add_cancel] at ht
        have hj := hrel j
        linarith
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg] using hc0
      · simpa only [sub_add_eq_sub_sub] using hxc j
  have hU := measure_mono (μ := volume) hu
  have hL := measure_mono (μ := volume) hl
  rw [hm r] at hU
  rw [hm (r - 2)] at hL
  have hfin : volume (closedBall (0 : Space d) r) * volume (anchored d n) ≠ ⊤ :=
    ENNReal.mul_ne_top measure_closedBall_lt_top.ne (ac d n).measure_lt_top.ne
  have hcf : volume (configurations d (n + 1) r) ≠ ⊤ :=
    (lt_of_le_of_lt hU (lt_top_iff_ne_top.mpr hfin)).ne
  constructor
  · simpa only [measureReal_def, ENNReal.toReal_mul] using ENNReal.toReal_mono hcf hL
  · simpa only [measureReal_def, ENNReal.toReal_mul] using ENNReal.toReal_mono hfin hU

private theorem anchor_ball_real (d : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    volume.real (closedBall (0 : Space d) r) = r ^ d * b d := by
  simpa [Space, b, B] using
    (Measure.addHaar_real_closedBall' (volume : Measure (Space d)) (0 : Space d) hr)

private theorem anchor_ratio_bounds (d n : ℕ) (r : ℝ) (hr : 2 ≤ r) :
    (1 - 2 / r) ^ d *
        (volume.real (anchored d n) / b d ^ n / ((n : ℝ) + 1) ^ d) ≤
      ratio d (n + 1) r ∧
    ratio d (n + 1) r ≤
      volume.real (anchored d n) / b d ^ n / ((n : ℝ) + 1) ^ d := by
  have hr0 : 0 < r := by linarith
  have hb := bp d
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hden : 0 < (r ^ d * b d) * b d ^ n * ((n : ℝ) + 1) ^ d := by positivity
  have hbounds := anchor_volume_bounds d n r
  rw [anchor_ball_real d (r - 2) (by linarith), anchor_ball_real d r hr0.le] at hbounds
  have heq : ratio d (n + 1) r =
      volume.real (configurations d (n + 1) r) /
        ((r ^ d * b d) * b d ^ n * ((n : ℝ) + 1) ^ d) := by
    unfold ratio
    change volume.real (configurations d (n + 1) r) /
      (volume.real (closedBall (0 : Space d) r) * b d ^ (n + 1 - 1) *
        ((n + 1 : ℕ) : ℝ) ^ d) = _
    rw [anchor_ball_real d r hr0.le]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [heq]
  constructor
  · calc
      _ = ((r - 2) ^ d * b d * volume.real (anchored d n)) /
          ((r ^ d * b d) * b d ^ n * ((n : ℝ) + 1) ^ d) := by
            rw [show (1 : ℝ) - 2 / r = (r - 2) / r by rw [sub_div, div_self hr0.ne'], div_pow]
            field_simp [hr0.ne', hb.ne', hn.ne']
      _ ≤ _ := div_le_div_of_nonneg_right hbounds.1 hden.le
  · calc
      _ ≤ (r ^ d * b d * volume.real (anchored d n)) /
          ((r ^ d * b d) * b d ^ n * ((n : ℝ) + 1) ^ d) :=
            div_le_div_of_nonneg_right hbounds.2 hden.le
      _ = _ := by
        field_simp [hr0.ne', hb.ne', hn.ne']

theorem anchorLimit (d : ℕ) (_hd : 0 < d) (C : ℝ)
    (h : Tendsto (fun n : ℕ => (volume.real (anchored d n) / b d ^ n) / (n : ℝ)^d)
      atTop (𝓝 C))
    (r : ℕ → ℝ) (hr : Tendsto r atTop atTop) :
    Tendsto (fun n => ratio d n (r n)) atTop (𝓝 C) := by
  let a : ℕ → ℝ := fun n =>
    volume.real (anchored d n) / b d ^ n / ((n : ℝ) + 1) ^ d
  have ha : Tendsto a atTop (𝓝 C) := by
    have ht := h.mul ((tendsto_natCast_div_add_atTop (1 : ℝ)).pow d)
    simp only [one_pow, mul_one] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hb0 : b d ≠ 0 := (bp d).ne'
    dsimp [a]
    rw [div_pow]
    field_simp [hn0, hn1, hb0]
  have hr' : Tendsto (fun n => r (n + 1)) atTop atTop :=
    hr.comp (tendsto_add_atTop_nat 1)
  have hfactor : Tendsto (fun n => (1 - 2 / r (n + 1)) ^ d) atTop (𝓝 (1 : ℝ)) := by
    have ht : Tendsto (fun n => (1 : ℝ) - 2 / r (n + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hr')
    simpa using ht.pow d
  have hlo : Tendsto (fun n => (1 - 2 / r (n + 1)) ^ d * a n) atTop (𝓝 C) := by
    simpa using hfactor.mul ha
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo ha
  · filter_upwards [hr'.eventually (eventually_ge_atTop 2)] with n hn
    exact (anchor_ratio_bounds d n (r (n + 1)) hn).1
  · filter_upwards [hr'.eventually (eventually_ge_atTop 2)] with n hn
    exact (anchor_ratio_bounds d n (r (n + 1)) hn).2

/-! ### 球面测度的正交不变性和二阶矩 -/

open scoped Pointwise

private def covSphereEquiv {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] Space d) :
    U d ≃ₜ U d where
  toFun u := ⟨e u.val, by
    simpa only [Metric.mem_sphere, dist_zero_right, e.norm_map] using u.property⟩
  invFun u := ⟨e.symm u.val, by
    simpa only [Metric.mem_sphere, dist_zero_right, e.symm.norm_map] using u.property⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u.val)
  right_inv u := Subtype.ext (e.apply_symm_apply u.val)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

private lemma covSphere_preserving {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] Space d) :
    MeasurePreserving (covSphereEquiv e) (σ d) (σ d) := by
  refine ⟨(covSphereEquiv e).measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (covSphereEquiv e).measurable hs]
  change (volume : Measure (Space d)).toSphere ((covSphereEquiv e) ⁻¹' s) =
    (volume : Measure (Space d)).toSphere s
  rw [Measure.toSphere_apply' _ ((covSphereEquiv e).measurable hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  have hcone :
      Ioo (0 : ℝ) 1 • (Subtype.val '' ((covSphereEquiv e) ⁻¹' s)) =
        e ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    constructor
    · rintro ⟨r, hr, y, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨r, hr, e u.val, ⟨covSphereEquiv e u, hu, rfl⟩,
        (e.map_smul r u.val).symm⟩
    · rintro ⟨r, hr, y, ⟨u, hu, rfl⟩, hru⟩
      refine ⟨r, hr, e.symm u.val, ?_, ?_⟩
      · refine ⟨(covSphereEquiv e).symm u, ?_, rfl⟩
        change covSphereEquiv e ((covSphereEquiv e).symm u) ∈ s
        simpa using hu
      · apply e.injective
        simpa only [map_smul, e.apply_symm_apply] using hru
  rw [hcone]
  exact e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding _

private lemma covIsoInt {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] Space d)
    (f : U d → ℝ) :
    (∫ u, f (covSphereEquiv e u) ∂σ d) = ∫ u, f u ∂σ d :=
  (covSphere_preserving e).integral_comp (covSphereEquiv e).measurableEmbedding f

lemma negInt (d : ℕ) (f : U d → ℝ) :
    (∫ u : U d,
      f ⟨-u.val, by simp⟩ ∂σ d) =
      ∫ u, f u ∂σ d := by
  exact covIsoInt (LinearIsometryEquiv.neg ℝ : Space d ≃ₗᵢ[ℝ] Space d) f

private lemma covSquare_integrable (d : ℕ) (i : Fin d) :
    Integrable (fun u : U d => u.val i * u.val i) (σ d) := by
  have hc : Continuous (fun u : U d => u.val i * u.val i) :=
    by fun_prop
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma covSquare_eq (d : ℕ) (i j : Fin d) :
    (∫ u : U d, u.val j * u.val j ∂σ d) =
      ∫ u : U d, u.val i * u.val i ∂σ d := by
  let e : Space d ≃ₗᵢ[ℝ] Space d :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  simpa [covSphereEquiv, e, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'] using covIsoInt e (fun u : U d => u.val i * u.val i)

lemma cov (d : ℕ) (hd : 0 < d) (i j : Fin d) :
    (∫ u : U d, u.val i * u.val j ∂σ d) = if i = j then b d else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    have hb : b d = (volume : Measure (Space d)).real (ball 0 1) := by
      exact congrArg ENNReal.toReal
        (volume : Measure (Space d)).addHaar_unitClosedBall_eq_addHaar_unitBall
    have hmass : (σ d).real univ = (d : ℝ) * b d := by
      simp [σ, Measure.toSphere_real_apply_univ, Space, hb]
    have hsum :
        (∑ k : Fin d, ∫ u : U d, u.val k * u.val k ∂σ d) =
          (d : ℝ) * b d := by
      rw [← integral_finsetSum Finset.univ (fun k _ => covSquare_integrable d k)]
      calc
        (∫ u : U d, ∑ k : Fin d, u.val k * u.val k ∂σ d) =
            ∫ _ : U d, (1 : ℝ) ∂σ d := by
          apply integral_congr_ae
          filter_upwards with u
          have hu : ‖u.val‖ = 1 := by
            simpa only [Metric.mem_sphere, dist_zero_right] using u.property
          simp only [← sq, ← EuclideanSpace.real_norm_sq_eq, hu, one_pow]
        _ = (d : ℝ) * b d := by simpa using hmass
    simp_rw [covSquare_eq d i] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    exact (mul_left_cancel₀ (show (d : ℝ) ≠ 0 by exact_mod_cast hd.ne')) hsum
  · simp only [hij, ite_false]
    let e : Space d ≃ₗᵢ[ℝ] Space d :=
      LinearIsometryEquiv.piLpCongrRight 2 (fun k : Fin d =>
        if k = i then (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ)
        else LinearIsometryEquiv.refl ℝ ℝ)
    have h := covIsoInt e (fun u : U d => u.val i * u.val j)
    have hneg : -(∫ u : U d, u.val i * u.val j ∂σ d) =
        ∫ u : U d, u.val i * u.val j ∂σ d := by
      simpa [covSphereEquiv, e, LinearIsometryEquiv.piLpCongrRight_apply,
        hij, Ne.symm hij, integral_neg] using h
    linarith

/-! ### 随机方向行列式的一阶矩与二阶矩 -/

private lemma det_cont (d : ℕ) : Continuous (@detU d) := by
  unfold detU
  fun_prop

private lemma det_int {d : ℕ} {f : (Fin d → U d) → ℝ}
    (hf : Continuous f) : Integrable f (dirs d d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma det_second (d : ℕ) (hd : 0 < d) :
    (∫ u, detU u ^ 2 ∂dirs d d) = (d.factorial : ℝ) * b d ^ d := by
  classical
  let t (p : Equiv.Perm (Fin d)) (u : Fin d → U d) : ℝ :=
    ((Equiv.Perm.sign p : ℤ) : ℝ) * ∏ i, (u i).val (p i)
  have ht (p : Equiv.Perm (Fin d)) : Continuous (t p) := by
    dsimp [t]
    fun_prop
  have hexp (u : Fin d → U d) : detU u = ∑ p, t p u := by
    calc
      detU u = (Matrix.transpose (Matrix.of fun i j : Fin d => (u i).val j)).det :=
        (Matrix.det_transpose _).symm
      _ = ∑ p, t p u := by simp [Matrix.det_apply', t]
  have hpq (p q : Equiv.Perm (Fin d)) :
      (∫ u : Fin d → U d,
        (∏ i, (u i).val (p i)) * (∏ i, (u i).val (q i)) ∂dirs d d) =
        if p = q then b d ^ d else 0 := by
    calc
      _ = ∏ i : Fin d, ∫ u : U d, u.val (p i) * u.val (q i) ∂σ d := by
        simp only [← Finset.prod_mul_distrib, dirs]
        exact integral_fintype_prod_eq_prod (μ := fun _ : Fin d => σ d) (fun i u => u.val (p i) * u.val (q i))
      _ = if p = q then b d ^ d else 0 := by
        simp_rw [cov d hd]
        by_cases h : p = q
        · subst q
          simp
        · have he : ∃ i, p i ≠ q i := by
            by_contra hn
            push Not at hn
            exact h (Equiv.ext hn)
          obtain ⟨i, hi⟩ := he
          rw [if_neg h]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  have htq (p q : Equiv.Perm (Fin d)) :
      (∫ u, t p u * t q u ∂dirs d d) = if p = q then b d ^ d else 0 := by
    calc
      _ = (((Equiv.Perm.sign p : ℤ) : ℝ) * ((Equiv.Perm.sign q : ℤ) : ℝ)) *
          (∫ u : Fin d → U d,
            (∏ i, (u i).val (p i)) * (∏ i, (u i).val (q i)) ∂dirs d d) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [] with u
        dsimp [t]
        ring
      _ = if p = q then b d ^ d else 0 := by
        rw [hpq]
        by_cases h : p = q
        · subst q
          have hs : (((Equiv.Perm.sign p : ℤ) : ℝ) *
              ((Equiv.Perm.sign p : ℤ) : ℝ)) = 1 := by
            exact_mod_cast Int.units_coe_mul_self (Equiv.Perm.sign p)
          simp [hs]
        · simp [h]
  calc
    _ = ∫ u, ∑ p, ∑ q, t p u * t q u ∂dirs d d := by
      apply integral_congr_ae
      filter_upwards [] with u
      rw [hexp, pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ p, ∑ q, ∫ u, t p u * t q u ∂dirs d d := by
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro p hp
        exact integral_finsetSum _ (fun q _ => det_int ((ht p).mul (ht q)))
      · intro p hp
        apply det_int
        exact continuous_finsetSum _ (fun q _ => (ht p).mul (ht q))
    _ = (d.factorial : ℝ) * b d ^ d := by
      simp [htq, Fintype.card_perm]

theorem moment (d : ℕ) (hd : 0 < d) :
    0 < M d ∧ (M d)^2 ≤ ((d : ℝ) * b d)^d * (d.factorial * b d^d) := by
  classical
  have hσ : (∫ _ : U d, (1 : ℝ) ∂σ d) = (d : ℝ) * b d := by
    calc
      _ = ∫ u : U d, ∑ i : Fin d, u.val i * u.val i ∂σ d := by
        apply integral_congr_ae
        filter_upwards [] with u
        have hu : ‖u.val‖ = 1 := by simp
        simp only [← pow_two, ← EuclideanSpace.real_norm_sq_eq, hu, one_pow]
      _ = ∑ i : Fin d, ∫ u : U d, u.val i * u.val i ∂σ d := by
        apply integral_finsetSum
        intro i hi
        exact (show Continuous (fun u : U d => u.val i * u.val i) by
          fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      _ = (d : ℝ) * b d := by simp [cov d hd]
  have hmass : (dirs d d).real univ = ((d : ℝ) * b d) ^ d := by
    have hh := integral_fintype_prod_eq_prod
      (μ := fun _ : Fin d => σ d) (fun (_ : Fin d) (_ : U d) => (1 : ℝ))
    simpa [dirs, hσ] using hh
  have hmasspos : 0 < ((d : ℝ) * b d) ^ d := by
    exact pow_pos (mul_pos (by exact_mod_cast hd) (bp d)) _
  have hc : Continuous (fun u : Fin d → U d => |detU u|) := (det_cont d).abs
  have hi := det_int hc
  have hi2 : Integrable (fun u : Fin d → U d => |detU u| ^ 2) (dirs d d) := det_int (hc.pow 2)
  have he : (∫ u : Fin d → U d, |detU u| ^ 2 ∂dirs d d) =
      (d.factorial : ℝ) * b d ^ d := by
    simpa only [sq_abs] using det_second d hd
  have hep : 0 < (d.factorial : ℝ) * b d ^ d := by
    exact mul_pos (by exact_mod_cast Nat.factorial_pos d) (pow_pos (bp d) d)
  have hm0 : 0 ≤ M d := integral_nonneg (fun _ => abs_nonneg _)
  have hmp : 0 < M d := by
    apply lt_of_le_of_ne hm0
    intro hz
    have hz' : (∫ u : Fin d → U d, |detU u| ∂dirs d d) = 0 := hz.symm
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hi).mp hz'
    have hzero : (∫ u : Fin d → U d, |detU u| ^ 2 ∂dirs d d) = 0 := by
      calc
        _ = ∫ _ : Fin d → U d, (0 : ℝ) ∂dirs d d := by
          apply integral_congr_ae
          filter_upwards [hae] with u hu
          simp only [Pi.zero_apply] at hu
          simp [hu]
        _ = 0 := integral_zero _ _
    rw [he] at hzero
    exact (ne_of_gt hep) hzero
  refine ⟨hmp, ?_⟩
  let A : ℝ := ((d : ℝ) * b d) ^ d
  have hvar : 0 ≤ ∫ u : Fin d → U d, (A * |detU u| - M d) ^ 2 ∂dirs d d :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hv : (∫ u : Fin d → U d, (A * |detU u| - M d) ^ 2 ∂dirs d d) =
      A ^ 2 * ((d.factorial : ℝ) * b d ^ d) - A * (M d) ^ 2 := by
    calc
      _ = ∫ u : Fin d → U d,
          (A ^ 2 * |detU u| ^ 2 - (2 * A * M d) * |detU u|) + (M d) ^ 2
          ∂dirs d d := by
        apply integral_congr_ae
        filter_upwards [] with u
        ring
      _ = A ^ 2 * ((d.factorial : ℝ) * b d ^ d) - A * (M d) ^ 2 := by
        rw [integral_add (show Integrable (fun u => A^2 * |detU u| ^ 2 - (2 * A * M d) * |detU u|) (dirs d d) from (hi2.const_mul _).sub (hi.const_mul _)) (integrable_const _),
          integral_sub (hi2.const_mul _) (hi.const_mul _),
          integral_const_mul, integral_const_mul, integral_const, he]
        change A ^ 2 * ((d.factorial : ℝ) * b d ^ d) -
          (2 * A * M d) * M d + (dirs d d).real univ * (M d) ^ 2 = _
        rw [hmass]
        dsimp [A]
        ring
  rw [hv] at hvar
  change (M d) ^ 2 ≤ A * ((d.factorial : ℝ) * b d ^ d)
  have hA : 0 < A := hmasspos
  apply (mul_le_mul_iff_right₀ hA).mp
  nlinarith [hvar]

/-! ### 对 d 个截距进行线性换元 -/

private lemma base_fiber_volume (d n : ℕ) (x : Fin n → Space d)
    (u : Fin d → U d) :
    volume {t : Fin d → ℝ | (slice x u t).Nonempty} =
      ENNReal.ofReal |detU u| *
        volume {c : Space d | c ∈ B d ∧ ∀ i, ‖x i - c‖ ≤ 1} := by
  classical
  let C : Set (Space d) := {c | c ∈ B d ∧ ∀ i, ‖x i - c‖ ≤ 1}
  let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => (u i).val j
  let L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Matrix.toLin' A
  have hC : IsClosed C := by
    change IsClosed (B d ∩ {c : Space d | ∀ i, ‖x i - c‖ ≤ 1})
    simp only [Set.ofPred_forall]
    exact isClosed_closedBall.inter
      (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const)
  have hL (c : Space d) :
      L (WithLp.ofLp c) = fun j => ⟪(u j).val, c⟫_ℝ := by
    ext j
    simp [L, A, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, mul_comm]
  have hi : {t : Fin d → ℝ | (slice x u t).Nonempty} =
      L '' ((WithLp.toLp 2) ⁻¹' C) := by
    ext t
    constructor
    · rintro ⟨c, hc, hx, ht⟩
      refine ⟨WithLp.ofLp c, ?_, ?_⟩
      · simpa [C] using And.intro hc hx
      · rw [hL]
        exact funext ht
    · rintro ⟨v, hv, he⟩
      have hv' : WithLp.toLp 2 v ∈ C := hv
      refine ⟨WithLp.toLp 2 v, hv'.1, hv'.2, ?_⟩
      have hh : (fun j => ⟪(u j).val, WithLp.toLp 2 v⟫_ℝ) = t := by
        rw [← hL]
        exact he
      exact fun j => congrFun hh j
  rw [hi, Measure.addHaar_image_linearMap]
  have hm : volume ((WithLp.toLp 2) ⁻¹' C) = volume C :=
    (PiLp.volume_preserving_toLp (Fin d)).measure_preimage hC.measurableSet.nullMeasurableSet
  rw [hm]
  simp only [L, LinearMap.det_toLin']
  rfl

private lemma base_center_integral (d n : ℕ) :
    (∫⁻ x : Fin n → Space d,
      volume {c : Space d | c ∈ B d ∧ ∀ i, ‖x i - c‖ ≤ 1}) =
        volume (B d) * volume (B d) ^ n := by
  classical
  let S : Set ((Fin n → Space d) × Space d) :=
    {p | p.2 ∈ B d ∧ ∀ i, ‖p.1 i - p.2‖ ≤ 1}
  have hS : MeasurableSet S := by
    apply IsClosed.measurableSet
    change IsClosed ((Prod.snd ⁻¹' B d) ∩
      {p : (Fin n → Space d) × Space d | ∀ i, ‖p.1 i - p.2‖ ≤ 1})
    simp only [Set.ofPred_forall]
    exact (isClosed_closedBall.preimage continuous_snd).inter
      (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const)
  have hx (c : Space d) :
      volume ((fun x : Fin n → Space d => (x, c)) ⁻¹' S) =
        (B d).indicator (fun _ => volume (B d) ^ n) c := by
    by_cases hc : c ∈ B d
    · rw [Set.indicator_of_mem hc]
      have hs : ((fun x : Fin n → Space d => (x, c)) ⁻¹' S) =
          Set.univ.pi (fun _ : Fin n => closedBall c 1) := by
        ext x
        simp [S, hc, Set.mem_pi, mem_closedBall, dist_eq_norm]
      rw [hs, volume_pi_pi]
      simp [Measure.addHaar_closedBall_center, B]
    · have hs : ((fun x : Fin n → Space d => (x, c)) ⁻¹' S) = ∅ := by
        ext x
        simp [S, hc]
      rw [hs, measure_empty, Set.indicator_of_notMem hc]
  calc
    _ = (volume.prod volume) S := (Measure.prod_apply hS).symm
    _ = ∫⁻ c : Space d,
        volume ((fun x : Fin n → Space d => (x, c)) ⁻¹' S) :=
      Measure.prod_apply_symm hS
    _ = ∫⁻ c : Space d, (B d).indicator (fun _ => volume (B d) ^ n) c := by
      apply lintegral_congr
      exact hx
    _ = volume (B d) * volume (B d) ^ n := by
      rw [lintegral_indicator (show MeasurableSet (B d) from measurableSet_closedBall)]
      simp [mul_comm]

theorem topF (d n : ℕ) : F d n d = b d * M d := by
  classical
  have hd : Continuous (fun u : Fin d → U d => |detU u|) := by
    unfold detU
    apply Continuous.abs
    apply Continuous.matrix_det
    change Continuous (fun u : Fin d → U d => fun i j : Fin d => (u i).val j)
    fun_prop
  have hd' : Measurable (fun u : Fin d → U d => ENNReal.ofReal |detU u|) :=
    ENNReal.measurable_ofReal.comp hd.measurable
  have hC : Measurable (fun x : Fin n → Space d =>
      volume {c : Space d | c ∈ B d ∧ ∀ i, ‖x i - c‖ ≤ 1}) := by
    refine measurable_measure_prodMk_left (ν := volume) (s := {p : (Fin n → Space d) × Space d | p.2 ∈ B d ∧ ∀ i, ‖p.1 i - p.2‖ ≤ 1}) ?_
    apply IsClosed.measurableSet
    change IsClosed ((Prod.snd ⁻¹' B d) ∩
      {p : (Fin n → Space d) × Space d | ∀ i, ‖p.1 i - p.2‖ ≤ 1})
    simp only [Set.ofPred_forall]
    exact (isClosed_closedBall.preimage continuous_snd).inter
      (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const)
  have he : MeasurableSet (event d n d) := (ec d n d).measurableSet
  have htotal : (volume.prod ((dirs d d).prod volume)) (event d n d) =
      (∫⁻ u : Fin d → U d, ENNReal.ofReal |detU u| ∂dirs d d) *
        (volume (B d) * volume (B d) ^ n) := by
    rw [Measure.prod_apply he]
    calc
      _ = ∫⁻ x : Fin n → Space d,
          (∫⁻ u : Fin d → U d, ENNReal.ofReal |detU u| ∂dirs d d) *
            volume {c : Space d | c ∈ B d ∧ ∀ i, ‖x i - c‖ ≤ 1} := by
        apply lintegral_congr
        intro x
        rw [Measure.prod_apply (he.preimage measurable_prodMk_left)]
        calc
          _ = ∫⁻ u : Fin d → U d, ENNReal.ofReal |detU u| *
              volume {c : Space d | c ∈ B d ∧ ∀ i, ‖x i - c‖ ≤ 1} ∂dirs d d := by
            apply lintegral_congr
            intro u
            exact base_fiber_volume d n x u
          _ = _ := lintegral_mul_const _ hd'
      _ = _ := by
        rw [lintegral_const_mul _ hC, base_center_integral]
  have hM : M d =
      (∫⁻ u : Fin d → U d, ENNReal.ofReal |detU u| ∂dirs d d).toReal := by
    exact integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun u => abs_nonneg (detU u))
      hd.measurable.aestronglyMeasurable
  unfold F
  rw [measureReal_def, htotal, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ← hM]
  change M d * (b d * b d ^ n) / b d ^ n = b d * M d
  apply (div_eq_iff (pow_ne_zero n (ne_of_gt (bp d)))).2
  ring

/-! ### 多加一支飞镖或一个超平面时的积分恒等式 -/

private def fubCons (A : Type*) [MeasurableSpace A] (n : ℕ) :
    A × (Fin n → A) ≃ᵐ (Fin (n+1) → A) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => A) 0).symm

private lemma fubCons_apply {A : Type*} [MeasurableSpace A] (n : ℕ)
    (a : A) (x : Fin n → A) : fubCons A n (a, x) = Fin.cons a x := by
  simp [fubCons, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv]

private lemma fubCons_mp {A : Type*} [MeasurableSpace A] (m : Measure A)
    [SigmaFinite m] (n : ℕ) :
    MeasurePreserving (fubCons A n) (m.prod (Measure.pi fun _ : Fin n => m))
      (Measure.pi fun _ : Fin (n+1) => m) := by
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => m) 0).symm

private def fubExchange (A B C : Type*) [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] : A × (B × C) ≃ᵐ B × (A × C) :=
  MeasurableEquiv.prodAssoc.symm |>.trans
    ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl C)).trans
      MeasurableEquiv.prodAssoc)

private lemma fubExchange_mp {A B C : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] (ma : Measure A) (mb : Measure B)
    (mc : Measure C) [SFinite ma] [SFinite mb] [SFinite mc] :
    MeasurePreserving (fubExchange A B C) (ma.prod (mb.prod mc))
      (mb.prod (ma.prod mc)) := by
  exact (measurePreserving_prodAssoc mb ma mc).comp
    (((Measure.measurePreserving_swap (μ := ma) (ν := mb)).prod (MeasurePreserving.id mc)).comp
      (measurePreserving_prodAssoc ma mb mc).symm)

private lemma fubEvent_integrable (d n k : ℕ) :
    Integrable ((event d n k).indicator (fun _ => (1 : ℝ))) (μ d n k) := by
  exact (integrable_indicator_iff (ec d n k).measurableSet).mpr
    (integrableOn_const (C := (1:ℝ)) (μ := μ d n k) (ec d n k).measure_ne_top)

private def fubPoint (d n k : ℕ) : Space d × Param d n k ≃ᵐ Param d (n+1) k :=
  MeasurableEquiv.prodAssoc.symm |>.trans
    ((fubCons (Space d) n).prodCongr (MeasurableEquiv.refl _))

private lemma fubPoint_mp (d n k : ℕ) :
    MeasurePreserving (fubPoint d n k) (volume.prod (μ d n k)) (μ d (n+1) k) := by
  exact ((fubCons_mp (volume : Measure (Space d)) n).prod
    (MeasurePreserving.id ((dirs d k).prod volume))).comp
      (measurePreserving_prodAssoc volume volume ((dirs d k).prod volume)).symm

private lemma fubPoint_apply (d n k : ℕ) (x : Space d) (p : Param d n k) :
    fubPoint d n k (x,p) = (Fin.cons x p.1, p.2) := by
  change (fubCons (Space d) n (x,p.1), p.2) = _
  rw [fubCons_apply]

private lemma fubPoint_mem (d n k : ℕ) (x : Space d) (p : Param d n k) :
    fubPoint d n k (x,p) ∈ event d (n+1) k ↔ x ∈ thick (cut p) := by
  rw [fubPoint_apply]
  change (∃ c, c ∈ B d ∧ (∀ i, ‖(Fin.cons x p.1 : Fin (n+1) → Space d) i - c‖ ≤ 1) ∧
    ∀ j, ⟪(p.2.1 j).val, c⟫_ℝ = p.2.2 j) ↔
    ∃ c, (c ∈ B d ∧ (∀ i, ‖p.1 i - c‖ ≤ 1) ∧
      ∀ j, ⟪(p.2.1 j).val, c⟫_ℝ = p.2.2 j) ∧ ‖x-c‖ ≤ 1
  simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
  exact exists_congr fun c => by tauto

private lemma fubThickIntegrals (d n k : ℕ) :
    Integrable (fun p : Param d n k => volume.real (thick (cut p))) (μ d n k) ∧
    (∫ p : Param d n k, volume.real (thick (cut p)) ∂μ d n k) =
      (μ d (n+1) k).real (event d (n+1) k) := by
  classical
  let g : Space d × Param d n k → ℝ :=
    fun z => (event d (n+1) k).indicator (fun _ => 1) (fubPoint d n k z)
  have hg : Integrable g (volume.prod (μ d n k)) :=
    (fubPoint_mp d n k).integrable_comp_of_integrable (fubEvent_integrable d (n+1) k)
  have hf (p : Param d n k) :
      (∫ x : Space d, g (x,p)) = volume.real (thick (cut p)) := by
    have hs : MeasurableSet (thick (cut p)) := by
      have h := (ec d (n+1) k).measurableSet.preimage
        ((fubPoint d n k).measurable.comp
          (show Measurable (fun x : Space d => (x,p)) from
            measurable_id.prodMk measurable_const))
      simpa only [Function.comp_apply, Set.preimage, Set.ofPred_mem_eq, fubPoint_mem] using h
    have he : (fun x => g (x,p)) = (thick (cut p)).indicator (fun _ => (1 : ℝ)) := by
      funext x
      simp only [g, Set.indicator, fubPoint_mem]
    rw [he]
    exact integral_indicator_one hs
  constructor
  · simpa only [hf] using hg.integral_prod_right
  · calc
      _ = ∫ z, g z ∂volume.prod (μ d n k) := by
        rw [integral_prod_symm _ hg]
        simp only [hf]
      _ = ∫ q, (event d (n+1) k).indicator (fun _ => (1 : ℝ)) q ∂μ d (n+1) k :=
        (fubPoint_mp d n k).integral_comp' ((event d (n+1) k).indicator (fun _ => (1:ℝ)))
      _ = _ := integral_indicator_one (ec d (n+1) k).measurableSet

theorem excessIntegrals (d n k : ℕ) :
    Integrable (fun p : Param d n k => excess (cut p)) (μ d n k) ∧
    (∫ p, excess (cut p) ∂μ d n k) =
      (F d (n+1) k - F d n k) * b d ^ (n+1) := by
  classical
  obtain ⟨ht, hit⟩ := fubThickIntegrals d n k
  have he : (fun p : Param d n k => if (cut p).Nonempty then b d else 0) =
      (event d n k).indicator (fun _ => b d) := by
    funext p
    rfl
  have hb : Integrable (fun p : Param d n k => if (cut p).Nonempty then b d else 0)
      (μ d n k) := by
    rw [he]
    exact (integrable_indicator_iff (ec d n k).measurableSet).mpr
      (integrableOn_const (C := b d) (μ := μ d n k) (ec d n k).measure_ne_top)
  have hib : (∫ p : Param d n k, (if (cut p).Nonempty then b d else 0) ∂μ d n k) =
      (μ d n k).real (event d n k) * b d := by
    rw [he, integral_indicator_const _ (ec d n k).measurableSet]
    rfl
  constructor
  · exact ht.sub hb
  · change (∫ p : Param d n k, volume.real (thick (cut p)) -
        (if (cut p).Nonempty then b d else 0) ∂μ d n k) = _
    rw [integral_sub ht hb, hit, hib]
    have hbn : b d ^ n ≠ 0 := pow_ne_zero _ (ne_of_gt (bp d))
    have hbs : b d ^ (n+1) ≠ 0 := pow_ne_zero _ (ne_of_gt (bp d))
    unfold F
    change (μ d (n+1) k).real (event d (n+1) k) -
        (μ d n k).real (event d n k) * b d =
      ((μ d (n+1) k).real (event d (n+1) k) / b d ^ (n+1) -
        (μ d n k).real (event d n k) / b d ^ n) * b d ^ (n+1)
    rw [sub_mul, div_mul_cancel₀ _ hbs, pow_succ, ← mul_assoc, div_mul_cancel₀ _ hbn]

-- 新增截距在最外层，新增方向在第二层，便于连续使用 integral_prod_right。
private def fubPlane (d n k : ℕ) :
    ℝ × (U d × Param d n k) ≃ᵐ Param d n (k+1) := by
  let X := Fin n → Space d
  let V := Fin k → U d
  let T := Fin k → ℝ
  let e1 := (MeasurableEquiv.refl ℝ).prodCongr (fubExchange (U d) X (V × T))
  let e2 := fubExchange ℝ X (U d × (V × T))
  let e3 := (MeasurableEquiv.refl X).prodCongr (fubExchange ℝ (U d) (V × T))
  let e4 := (MeasurableEquiv.refl X).prodCongr
    ((MeasurableEquiv.refl (U d)).prodCongr (fubExchange ℝ V T))
  let e5 : X × (U d × (V × (ℝ × T))) ≃ᵐ X × ((U d × V) × (ℝ × T)) :=
    (MeasurableEquiv.refl X).prodCongr MeasurableEquiv.prodAssoc.symm
  let e6 := (MeasurableEquiv.refl X).prodCongr
    ((fubCons (U d) k).prodCongr (fubCons ℝ k))
  exact e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6))))

private lemma fubPlane_mp (d n k : ℕ) :
    MeasurePreserving (fubPlane d n k)
      (volume.prod ((σ d).prod (μ d n k))) (μ d n (k+1)) := by
  let mx : Measure (Fin n → Space d) := volume
  let mv := dirs d k
  let mt : Measure (Fin k → ℝ) := volume
  let : SFinite mx := by unfold mx; infer_instance
  let : SFinite mv := by unfold mv; infer_instance
  let : SFinite mt := by unfold mt; infer_instance
  have h1 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (fubExchange_mp (σ d) mx (mv.prod mt))
  have h2 := fubExchange_mp (volume : Measure ℝ) mx ((σ d).prod (mv.prod mt))
  have h3 := (MeasurePreserving.id mx).prod
    (fubExchange_mp (volume : Measure ℝ) (σ d) (mv.prod mt))
  have h4 := (MeasurePreserving.id mx).prod
    ((MeasurePreserving.id (σ d)).prod (fubExchange_mp (volume : Measure ℝ) mv mt))
  have h5 := (MeasurePreserving.id mx).prod
    (measurePreserving_prodAssoc (σ d) mv ((volume : Measure ℝ).prod mt)).symm
  have h6 := (MeasurePreserving.id mx).prod
    ((fubCons_mp (σ d) k).prod (fubCons_mp (volume : Measure ℝ) k))
  exact h6.comp (h5.comp (h4.comp (h3.comp (h2.comp h1))))

private lemma fubPlane_apply (d n k : ℕ) (t : ℝ) (u : U d) (p : Param d n k) :
    fubPlane d n k (t,(u,p)) = (p.1, Fin.cons u p.2.1, Fin.cons t p.2.2) := by
  change (p.1, fubCons (U d) k (u,p.2.1), fubCons ℝ k (t,p.2.2)) = _
  rw [fubCons_apply, fubCons_apply]

private lemma fubPlane_mem (d n k : ℕ) (t : ℝ) (u : U d) (p : Param d n k) :
    fubPlane d n k (t,(u,p)) ∈ event d n (k+1) ↔
      t ∈ (fun c => ⟪u.val,c⟫_ℝ) '' cut p := by
  rw [fubPlane_apply]
  change (∃ c, c ∈ B d ∧ (∀ i, ‖p.1 i-c‖ ≤ 1) ∧
      ∀ j, ⟪((Fin.cons u p.2.1 : Fin (k+1) → U d) j).val,c⟫_ℝ = (Fin.cons t p.2.2 : Fin (k+1) → ℝ) j) ↔
    ∃ c, (c ∈ B d ∧ (∀ i, ‖p.1 i-c‖ ≤ 1) ∧
      ∀ j, ⟪(p.2.1 j).val,c⟫_ℝ = p.2.2 j) ∧ ⟪u.val,c⟫_ℝ = t
  simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
  exact exists_congr fun c => by tauto

theorem WIntegrals (d n k : ℕ) :
    Integrable (fun p : Param d n k => W (cut p)) (μ d n k) ∧
    (∫ p, W (cut p) ∂μ d n k) = F d n (k+1) * b d ^ n := by
  classical
  let g : ℝ × (U d × Param d n k) → ℝ :=
    fun z => (event d n (k+1)).indicator (fun _ => 1) (fubPlane d n k z)
  have hg : Integrable g (volume.prod ((σ d).prod (μ d n k))) :=
    (fubPlane_mp d n k).integrable_comp_of_integrable (fubEvent_integrable d n (k+1))
  have hf (u : U d) (p : Param d n k) :
      (∫ t : ℝ, g (t,(u,p))) = width (cut p) u := by
    have hs : MeasurableSet ((fun c => ⟪u.val,c⟫_ℝ) '' cut p) := by
      have h := (ec d n (k+1)).measurableSet.preimage
        ((fubPlane d n k).measurable.comp
          (show Measurable (fun t : ℝ => (t,(u,p))) from
            measurable_id.prodMk measurable_const))
      simpa only [Function.comp_apply, Set.preimage, Set.ofPred_mem_eq, fubPlane_mem] using h
    have he : (fun t => g (t,(u,p))) =
        ((fun c => ⟪u.val,c⟫_ℝ) '' cut p).indicator (fun _ => (1 : ℝ)) := by
      funext t
      simp only [g, Set.indicator, fubPlane_mem]
    rw [he]
    exact integral_indicator_one hs
  have hi : Integrable (fun z : U d × Param d n k => width (cut z.2) z.1)
      ((σ d).prod (μ d n k)) := by
    simpa only [hf] using hg.integral_prod_right
  constructor
  · exact hi.integral_prod_right
  · have hval : (∫ p : Param d n k, W (cut p) ∂μ d n k) =
        (μ d n (k+1)).real (event d n (k+1)) := by
      calc
        _ = ∫ z : U d × Param d n k, width (cut z.2) z.1 ∂(σ d).prod (μ d n k) :=
          (integral_prod_symm _ hi).symm
        _ = ∫ z, g z ∂volume.prod ((σ d).prod (μ d n k)) := by
          rw [integral_prod_symm _ hg]
          simp only [hf]
        _ = ∫ q, (event d n (k+1)).indicator (fun _ => (1 : ℝ)) q ∂μ d n (k+1) :=
          (fubPlane_mp d n k).integral_comp' ((event d n (k+1)).indicator (fun _ => (1:ℝ)))
        _ = _ := integral_indicator_one (ec d n (k+1)).measurableSet
    rw [hval]
    exact (div_mul_cancel₀ _ (pow_ne_zero n (ne_of_gt (bp d)))).symm

/-! ### 用支撑函数表示方向宽度 -/

lemma suppCont {d : ℕ} (S : Set (Space d)) (hc : IsCompact S)
    (_hne : S.Nonempty) : Continuous (supp S) := by
  exact hc.continuous_sSup
    ((continuous_subtype_val.comp continuous_fst).inner continuous_snd)

private def supportAntipode {d : ℕ} (u : U d) : U d :=
  ⟨-u.val, by simp⟩

private lemma supportAntipode_cont {d : ℕ} :
    Continuous (supportAntipode (d := d)) := by
  exact continuous_subtype_val.neg.subtype_mk _

private lemma support_integrable {d : ℕ} {f : U d → ℝ}
    (hf : Continuous f) : Integrable f (σ d) := by
  simpa using (hf.continuousOn.integrableOn_compact
    (μ := σ d) (K := Set.univ) isCompact_univ)

private lemma support_neg {d : ℕ} (S : Set (Space d)) (u : U d) :
    supp S (supportAntipode u) =
      -sInf ((fun c => ⟪u.val, c⟫_ℝ) '' S) := by
  unfold supp supportAntipode
  have he : (fun c : Space d => ⟪-u.val, c⟫_ℝ) '' S =
      Neg.neg '' ((fun c => ⟪u.val, c⟫_ℝ) '' S) := by
    rw [Set.image_image]
    congr 1
    funext c
    simp
  rw [he, Set.image_neg_eq_neg, Real.sSup_neg]

private lemma support_width {d : ℕ} (S : Set (Space d))
    (hc : IsCompact S) (hne : S.Nonempty) (hv : Convex ℝ S) (u : U d) :
    width S u = supp S u + supp S (supportAntipode u) := by
  let A : Set ℝ := (fun c => ⟪u.val, c⟫_ℝ) '' S
  have hf : Continuous (fun c : Space d => ⟪u.val, c⟫_ℝ) :=
    continuous_const.inner continuous_id
  have hA : IsCompact A := hc.image hf
  have hAn : A.Nonempty := hne.image _
  have hAc : IsConnected A :=
    ⟨hAn, hv.isPreconnected.image _ hf.continuousOn⟩
  have he : A = Icc (sInf A) (sSup A) := eq_Icc_of_connected_compact hAc hA
  change volume.real A = _
  rw [he, Real.volume_real_Icc_of_le
    (csInf_le_csSup hAn hA.bddBelow hA.bddAbove)]
  rw [support_neg]
  rfl

theorem Wsupp {d : ℕ} (S : Set (Space d)) (hc : IsCompact S)
    (hne : S.Nonempty) (hv : Convex ℝ S) :
    W S = 2 * ∫ u, supp S u ∂σ d := by
  have hi := support_integrable (suppCont S hc hne)
  have hn : Integrable (fun u => supp S (supportAntipode u)) (σ d) := support_integrable ((suppCont S hc hne).comp supportAntipode_cont)
  unfold W
  simp_rw [support_width S hc hne hv]
  rw [integral_add hi hn]
  have he := negInt d (supp S)
  change (∫ u, supp S (supportAntipode u) ∂σ d) = _ at he
  rw [he]
  ring

private lemma support_inner_le {d : ℕ} (S : Set (Space d))
    (hc : IsCompact S) (x : Space d) (hx : x ∈ S) (u : U d) :
    ⟪u.val, x⟫_ℝ ≤ supp S u := by
  apply le_csSup
  · exact (hc.image (continuous_const.inner continuous_id)).bddAbove
  · exact ⟨x, hx, rfl⟩

private lemma support_inner_square_integral {d : ℕ} (hd : 0 < d) (x : Space d) :
    (∫ u : U d, ⟪u.val, x⟫_ℝ ^ 2 ∂σ d) = b d * ‖x‖ ^ 2 := by
  classical
  have hcoord (i : Fin d) : Continuous (fun u : U d => u.val i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp continuous_subtype_val
  have hij (i j : Fin d) : Integrable
      (fun u : U d => (u.val i * u.val j) * (x i * x j)) (σ d) :=
    support_integrable ((hcoord i).mul (hcoord j) |>.mul continuous_const)
  have expand (u : U d) : ⟪u.val, x⟫_ℝ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, (u.val i * u.val j) * (x i * x j) := by
    simp only [PiLp.inner_apply, Real.inner_apply]
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  simp_rw [expand]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hij i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hij _ j)]
  simp_rw [integral_mul_const, cov d hd]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem Wlower {d : ℕ} (hd : 0 < d) (S : Set (Space d)) (hc : IsCompact S)
    (hv : Convex ℝ S) (h0 : (0 : Space d) ∈ S) (x : Space d) (hx : x ∈ S) :
    b d * ‖x‖ ≤ W S := by
  have hne : S.Nonempty := ⟨0, h0⟩
  have hwcont : Continuous (width S) := by
    have he : width S = fun u => supp S u + supp S (supportAntipode u) := by
      funext u
      exact support_width S hc hne hv u
    rw [he]
    exact (suppCont S hc hne).add ((suppCont S hc hne).comp supportAntipode_cont)
  have hwi := support_integrable hwcont
  have habs (u : U d) : |⟪u.val, x⟫_ℝ| ≤ width S u := by
    have hp := support_inner_le S hc x hx u
    have hm := support_inner_le S hc x hx (supportAntipode u)
    have hz := support_inner_le S hc 0 h0 u
    have hzn := support_inner_le S hc 0 h0 (supportAntipode u)
    simp only [inner_zero_right] at hz hzn
    change ⟪-u.val, x⟫_ℝ ≤ _ at hm
    rw [inner_neg_left] at hm
    rw [support_width S hc hne hv]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hW : 0 ≤ W S := by
    apply integral_nonneg
    intro u
    exact (abs_nonneg _).trans (habs u)
  by_cases hx0 : x = 0
  · simpa [hx0] using hW
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hsq : Integrable (fun u : U d => ⟪u.val, x⟫_ℝ ^ 2) (σ d) :=
    support_integrable ((continuous_subtype_val.inner continuous_const).pow 2)
  have hbound : (∫ u : U d, ⟪u.val, x⟫_ℝ ^ 2 ∂σ d) ≤
      (∫ u : U d, width S u * ‖x‖ ∂σ d) := by
    apply integral_mono hsq (hwi.mul_const _)
    intro u
    have hu : ‖u.val‖ = 1 := by simp
    have ha : |⟪u.val, x⟫_ℝ| ≤ ‖x‖ := by
      simpa [hu] using abs_real_inner_le_norm u.val x
    have h1 := mul_le_mul_of_nonneg_left ha (abs_nonneg ⟪u.val, x⟫_ℝ)
    have h2 := mul_le_mul_of_nonneg_right (habs u) (norm_nonneg x)
    nlinarith [sq_abs ⟪u.val, x⟫_ℝ]
  rw [support_inner_square_integral hd x, integral_mul_const] at hbound
  change b d * ‖x‖ ^ 2 ≤ W S * ‖x‖ at hbound
  have he : (b d * ‖x‖) * ‖x‖ ≤ W S * ‖x‖ := by nlinarith [hbound]
  exact le_of_mul_le_mul_right he hn

/-! ### 沿射线估计单位邻域 -/

lemma polar_unit_norm {d : ℕ} (u : U d) : ‖u.val‖ = 1 := by
  simpa only [mem_sphere, dist_zero_right] using u.property

lemma polar_support_bdd {d : ℕ} (S : Set (Space d)) (r : ℝ)
    (hs : ∀ x ∈ S, ‖x‖ ≤ r) (u : U d) :
    BddAbove ((fun c => ⟪u.val, c⟫_ℝ) '' S) := by
  refine ⟨r, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  calc
    ⟪u.val, c⟫_ℝ ≤ ‖u.val‖ * ‖c‖ := real_inner_le_norm _ _
    _ = ‖c‖ := by rw [polar_unit_norm, one_mul]
    _ ≤ r := hs c hc

lemma polar_inner_le_support {d : ℕ} (S : Set (Space d)) (r : ℝ)
    (hs : ∀ x ∈ S, ‖x‖ ≤ r) (u : U d) {c : Space d} (hc : c ∈ S) :
    ⟪u.val, c⟫_ℝ ≤ supp S u := by
  exact le_csSup (polar_support_bdd S r hs u) ⟨c, hc, rfl⟩

lemma polar_support_bounds {d : ℕ} (S : Set (Space d))
    (h0 : (0 : Space d) ∈ S) (r : ℝ) (hs : ∀ x ∈ S, ‖x‖ ≤ r)
    (u : U d) : 0 ≤ supp S u ∧ supp S u ≤ r := by
  constructor
  · simpa using polar_inner_le_support S r hs u h0
  · unfold supp
    refine csSup_le ⟨0, ⟨0, h0, by simp⟩⟩ ?_
    rintro _ ⟨c, hc, rfl⟩
    exact (real_inner_le_norm _ _).trans (by simpa [polar_unit_norm] using hs c hc)

lemma polar_support_attained {d : ℕ} (S : Set (Space d))
    (hc : IsCompact S) (hne : S.Nonempty) (u : U d) :
    ∃ c ∈ S, supp S u = ⟪u.val, c⟫_ℝ := by
  exact hc.exists_sSup_image_eq hne (continuous_const.inner continuous_id).continuousOn

lemma polar_radial_upper {d : ℕ} (S : Set (Space d)) (r : ℝ)
    (hs : ∀ x ∈ S, ‖x‖ ≤ r) (u : U d) (t : ℝ)
    (ht : t • u.val ∈ thick S) : t ≤ 1 + supp S u := by
  obtain ⟨c, hc, hdist⟩ := ht
  have hi := polar_inner_le_support S r hs u hc
  have hj := real_inner_le_norm u.val (t • u.val - c)
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    polar_unit_norm] at hj
  nlinarith

lemma polar_radial_lower {d : ℕ} (S : Set (Space d)) (hc : IsCompact S)
    (h0 : (0 : Space d) ∈ S) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1 / 2)
    (hs : ∀ x ∈ S, ‖x‖ ≤ r) (u : U d) (t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1 + supp S u - r ^ 2) :
    t • u.val ∈ thick S := by
  by_cases ht1 : t ≤ 1
  · refine ⟨0, h0, ?_⟩
    simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, polar_unit_norm] using ht1
  · obtain ⟨c, hcS, hcmax⟩ := polar_support_attained S hc ⟨0, h0⟩ u
    obtain ⟨ha0, har⟩ := polar_support_bounds S h0 r hs u
    have hcn := hs c hcS
    have hcsq : ‖c‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg c]
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    have hdelta0 : 0 ≤ t - supp S u := by linarith
    have hdelta1 : t - supp S u ≤ 1 - r ^ 2 := by linarith
    have hdeltasq : (t - supp S u) ^ 2 ≤ (1 - r ^ 2) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hdelta1)
        (show 0 ≤ (1 - r ^ 2) + (t - supp S u) by nlinarith)]
    have hr4 : (r ^ 2) ^ 2 ≤ r ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr2)]
    have heq : ‖t • u.val - c‖ ^ 2 =
        t ^ 2 - 2 * (t * supp S u) + ‖c‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht,
        polar_unit_norm, mul_one, real_inner_smul_left, ← hcmax]
    refine ⟨c, hcS, ?_⟩
    nlinarith [sq_nonneg (supp S u), norm_nonneg (t • u.val - c)]

lemma polar_power_lower {d : ℕ} (hd : 0 < d) (a r : ℝ)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) :
    a - r ^ 2 ≤ ((1 + a - r ^ 2) ^ d - 1) / (d : ℝ) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have harg : -2 ≤ a - r ^ 2 := by nlinarith
  have hb := one_add_mul_le_pow harg d
  apply (le_div_iff₀ hdR).mpr
  rw [show 1 + a - r ^ 2 = 1 + (a - r ^ 2) by ring]
  nlinarith [hb]

lemma polar_power_upper {d : ℕ} (hd : 0 < d) (a r : ℝ)
    (ha : 0 ≤ a) (har : a ≤ r) :
    ((1 + a) ^ d - 1) / (d : ℝ) ≤ (1 + r) ^ d * a := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hr : 0 ≤ r := ha.trans har
  have hsum : (∑ i ∈ Finset.range d, (1 + a) ^ i) ≤ (d : ℝ) * (1 + r) ^ d := by
    calc
      (∑ i ∈ Finset.range d, (1 + a) ^ i) ≤
          ∑ _i ∈ Finset.range d, (1 + r) ^ d := by
        apply Finset.sum_le_sum
        intro i hi
        exact (pow_le_pow_left₀ (by linarith : 0 ≤ 1 + a)
          (by linarith : 1 + a ≤ 1 + r) i).trans
          (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + r)
            (Nat.le_of_lt (Finset.mem_range.mp hi)))
      _ = (d : ℝ) * (1 + r) ^ d := by simp
  have hg : (∑ i ∈ Finset.range d, (1 + a) ^ i) * a = (1 + a) ^ d - 1 := by
    simpa using geom_sum_mul (1 + a) d
  apply (div_le_iff₀ hdR).mpr
  have hm := mul_le_mul_of_nonneg_right hsum ha
  rw [hg] at hm
  nlinarith [hm]

lemma polarEst_of_linear_bounds {d : ℕ} (S : Set (Space d))
    (h0 : (0 : Space d) ∈ S) (r : ℝ) (hr : 0 ≤ r)
    (hs : ∀ x ∈ S, ‖x‖ ≤ r)
    (hl : (∫ u, supp S u ∂σ d) - (σ d).real univ * r ^ 2 ≤ excess S)
    (hu : excess S ≤ (1 + r) ^ d * (∫ u, supp S u ∂σ d)) :
    |excess S - ∫ u, supp S u ∂σ d| ≤
      ((1 + r) ^ d - 1) * (∫ u, supp S u ∂σ d) + (σ d).real univ * r ^ 2 := by
  have hi : 0 ≤ ∫ u, supp S u ∂σ d :=
    integral_nonneg fun u => (polar_support_bounds S h0 r hs u).1
  have hp : 1 ≤ (1 + r) ^ d := one_le_pow₀ (by linarith)
  have he : 0 ≤ ((1 + r) ^ d - 1) * (∫ u, supp S u ∂σ d) :=
    mul_nonneg (sub_nonneg.mpr hp) hi
  have hc : 0 ≤ (σ d).real univ * r ^ 2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith

/-! ### 球坐标下的体积界 -/

private lemma radial_Iic {d : ℕ} (hd : 0 < d) (a : Ioi (0 : ℝ)) :
    Measure.volumeIoiPow (d - 1) (Iic a) =
      ENNReal.ofReal (a.val ^ d / (d : ℝ)) := by
  have hz : Measure.volumeIoiPow (d - 1) {a} = 0 := by
    unfold Measure.volumeIoiPow
    apply (withDensity_absolutelyContinuous _ _ )
    rw [comap_subtype_coe_apply measurableSet_Ioi]
    simp
  rw [← measure_congr (Iio_ae_eq_Iic' hz), Measure.volumeIoiPow_apply_Iio]
  simp [Nat.sub_add_cancel hd, Nat.cast_sub hd]

private lemma radial_thick_compact {d : ℕ} {S : Set (Space d)}
    (hc : IsCompact S) : IsCompact (thick S) := by
  have heq : thick S =
      (fun p : Space d × Space d => p.1 + p.2) ''
        (S ×ˢ closedBall (0 : Space d) 1) := by
    ext x
    constructor
    · rintro ⟨c, hcS, hn⟩
      refine ⟨(c, x - c), ⟨hcS, ?_⟩, ?_⟩
      · simpa only [mem_closedBall, dist_zero_right] using hn
      · simp
    · rintro ⟨⟨c, z⟩, ⟨hcS, hz⟩, rfl⟩
      refine ⟨c, hcS, ?_⟩
      simpa only [add_sub_cancel_left, mem_closedBall, dist_zero_right] using hz
  rw [heq]
  exact (hc.prod (isCompact_closedBall (0 : Space d) 1)).image
    (continuous_fst.add continuous_snd)

lemma radialVolume {d : ℕ} (hd : 0 < d) (S : Set (Space d))
    (hc : IsCompact S) (h0 : (0 : Space d) ∈ S) (r : ℝ)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) (hs : ∀ x ∈ S, ‖x‖ ≤ r) :
    ∃ f : U d → ℝ, Integrable f (σ d) ∧
      volume.real (thick S) = ∫ u, f u ∂σ d ∧
      ∀ u, (1 + supp S u - r ^ 2) ^ d / (d : ℝ) ≤ f u ∧
        f u ≤ (1 + supp S u) ^ d / (d : ℝ) := by
  classical
  let : Nontrivial (Space d) := Module.nontrivial_of_finrank_pos
    (show 0 < Module.finrank ℝ (Space d) by simpa [Space] using hd)
  let ν : Measure (Ioi (0 : ℝ)) := Measure.volumeIoiPow (d - 1)
  let A : Set (U d × Ioi (0 : ℝ)) :=
    {p | p.2.val • p.1.val ∈ thick S}
  let e := homeomorphUnitSphereProd (Space d)
  have hcT := radial_thick_compact hc
  have hA : MeasurableSet A := by
    change MeasurableSet ((fun p : U d × Ioi (0 : ℝ) =>
      p.2.val • p.1.val) ⁻¹' thick S)
    exact hcT.measurableSet.preimage (by fun_prop)
  have hmp : MeasurePreserving e
      ((volume : Measure (Space d)).comap Subtype.val) ((σ d).prod ν) := by
    simpa [e, ν, σ, Space] using
      (volume : Measure (Space d)).measurePreserving_homeomorphUnitSphereProd
  have hpre : e ⁻¹' A =
      (Subtype.val : ({0}ᶜ : Set (Space d)) → Space d) ⁻¹' thick S := by
    ext x
    change ((e x).2.val • (e x).1.val ∈ thick S) ↔ x.val ∈ thick S
    have hx : (e x).2.val • (e x).1.val = x.val := by
      simpa only [e, homeomorphUnitSphereProd_symm_apply_coe] using
        congrArg (fun z : ({0}ᶜ : Set (Space d)) => z.val) (e.symm_apply_apply x)
    rw [hx]
  have himage : (Subtype.val : ({0}ᶜ : Set (Space d)) → Space d) ''
      (e ⁻¹' A) = thick S \ {0} := by
    rw [hpre]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.property⟩
    · rintro ⟨hx, hx0⟩
      exact ⟨⟨x, hx0⟩, hx, rfl⟩
  have hvol : ((σ d).prod ν) A = volume (thick S) := by
    rw [← hmp.measure_preimage hA.nullMeasurableSet,
      comap_subtype_coe_apply (measurableSet_singleton _).compl,
      himage, measure_sdiff_null (measure_singleton _)]
  have hfin : ((σ d).prod ν) A ≠ ⊤ := by
    rw [hvol]
    exact hcT.measure_ne_top
  let f : U d → ℝ := fun u => ν.real (Prod.mk u ⁻¹' A)
  have hf : Integrable f (σ d) :=
    Measure.integrable_measure_prodMk_left hA hfin
  have hbounds : ∀ u, (1 + supp S u - r ^ 2) ^ d / (d : ℝ) ≤ f u ∧
      f u ≤ (1 + supp S u) ^ d / (d : ℝ) := by
    intro u
    obtain ⟨ha0, har⟩ := polar_support_bounds S h0 r hs u
    have hlpos : 0 < 1 + supp S u - r ^ 2 := by nlinarith
    have hupos : 0 < 1 + supp S u := by linarith
    let lo : Ioi (0 : ℝ) := ⟨1 + supp S u - r ^ 2, hlpos⟩
    let hi : Ioi (0 : ℝ) := ⟨1 + supp S u, hupos⟩
    have hlow : Iio lo ⊆ Prod.mk u ⁻¹' A := by
      intro t ht
      exact polar_radial_lower S hc h0 r hr hr' hs u t.val t.property.le
        (le_of_lt ht)
    have hupp : Prod.mk u ⁻¹' A ⊆ Iic hi := by
      intro t ht
      exact polar_radial_upper S r hs u t.val ht
    have hhi : ν (Iic hi) = ENNReal.ofReal ((1 + supp S u) ^ d / (d : ℝ)) :=
      radial_Iic hd hi
    have hlo : ν (Iio lo) =
        ENNReal.ofReal ((1 + supp S u - r ^ 2) ^ d / (d : ℝ)) := by
      simpa [ν, lo, Nat.sub_add_cancel hd, Nat.cast_sub hd] using
        Measure.volumeIoiPow_apply_Iio (d - 1) lo
    have hfinite : ν (Prod.mk u ⁻¹' A) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [hhi]; exact ENNReal.ofReal_ne_top)
        (measure_mono hupp)
    constructor
    · have hh := measureReal_mono hlow hfinite
      simpa only [f, Measure.real, hlo, ENNReal.toReal_ofReal
        (div_nonneg (pow_nonneg hlpos.le _) (Nat.cast_nonneg d))] using hh
    · have hh := measureReal_mono hupp
        (show ν (Iic hi) ≠ ⊤ by rw [hhi]; exact ENNReal.ofReal_ne_top)
      simpa only [f, Measure.real, hhi, ENNReal.toReal_ofReal
        (div_nonneg (pow_nonneg hupos.le _) (Nat.cast_nonneg d))] using hh
  refine ⟨f, hf, ?_, hbounds⟩
  change (volume (thick S)).toReal =
    ∫ u, (ν (Prod.mk u ⁻¹' A)).toReal ∂σ d
  rw [integral_toReal (measurable_measure_prodMk_left hA).aemeasurable
    (Measure.ae_measure_lt_top hA hfin), ← Measure.prod_apply hA, hvol]

/-! ### 对所有方向积分 -/

theorem polarEst {d : ℕ} (hd : 0 < d) (S : Set (Space d)) (hc : IsCompact S)
    (h0 : (0 : Space d) ∈ S) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (hs : ∀ x ∈ S, ‖x‖ ≤ r) :
    |excess S - ∫ u, supp S u ∂σ d| ≤
      ((1+r)^d - 1) * (∫ u, supp S u ∂σ d) + (σ d).real univ * r^2 := by
  obtain ⟨f,hf,he,hw⟩ := radialVolume hd S hc h0 r hr hr' hs
  have hne : S.Nonempty := ⟨0,h0⟩
  have hi := support_integrable (suppCont S hc hne)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hmass : (σ d).real univ = (d : ℝ) * b d := by
    have hb : b d = (volume : Measure (Space d)).real (ball 0 1) :=
      congrArg ENNReal.toReal (volume : Measure (Space d)).addHaar_unitClosedBall_eq_addHaar_unitBall
    simp [σ, Measure.toSphere_real_apply_univ, Space, hb]
  have he' : excess S = ∫ u, f u - 1 / (d : ℝ) ∂σ d := by
    rw [excess, if_pos hne, he, integral_sub hf (integrable_const _), integral_const,
      smul_eq_mul, hmass]
    field_simp
  apply polarEst_of_linear_bounds S h0 r hr hs
  · have ht : (∫ u, supp S u - r ^ 2 ∂σ d) ≤ excess S := by
      rw [he']
      refine integral_mono (hi.sub (integrable_const _)) (hf.sub (integrable_const _)) ?_
      intro u
      have hl := polar_power_lower hd (supp S u) r (polar_support_bounds S h0 r hs u).1 hr hr'
      rw [sub_div] at hl
      exact hl.trans (sub_le_sub (hw u).1 le_rfl)
    rwa [integral_sub hi (integrable_const _), integral_const, smul_eq_mul] at ht
  · rw [he', ← integral_const_mul]
    refine integral_mono (hf.sub (integrable_const _)) (hi.const_mul _) ?_
    intro u
    have ha := polar_support_bounds S h0 r hs u
    have hu := polar_power_upper hd (supp S u) r ha.1 ha.2
    rw [sub_div] at hu
    exact (sub_le_sub (hw u).2 le_rfl).trans hu

/-! ### 小直径时的一致估计 -/

private theorem approx_thick_translate {d : ℕ} (S : Set (Space d)) (a : Space d) :
    thick ((fun x => a + x) '' S) = (fun x => a + x) '' thick S := by
  ext x
  constructor
  · rintro ⟨c, ⟨z, hz, rfl⟩, hx⟩
    refine ⟨x - a, ⟨z, hz, ?_⟩, ?_⟩
    · have h : x - a - z = x - (a + z) := by abel
      simpa only [h] using hx
    · abel
  · rintro ⟨y, ⟨c, hc, hy⟩, rfl⟩
    refine ⟨a + c, ⟨c, hc, rfl⟩, ?_⟩
    simpa only [add_sub_add_left_eq_sub] using hy

private theorem approx_excess_translate {d : ℕ} (S : Set (Space d)) (a : Space d) :
    excess ((fun x => a + x) '' S) = excess S := by
  simp only [excess, approx_thick_translate, Set.image_nonempty]
  simp [measureReal_def, Set.image_add_left]

private theorem approx_W_translate {d : ℕ} (S : Set (Space d)) (a : Space d) :
    W ((fun x => a + x) '' S) = W S := by
  unfold W
  apply integral_congr_ae
  filter_upwards [] with u
  have him : (fun c => ⟪u.val, c⟫_ℝ) '' ((fun x => a + x) '' S) =
      (fun t : ℝ => ⟪u.val, a⟫_ℝ + t) '' ((fun c => ⟪u.val, c⟫_ℝ) '' S) := by
    simp only [Set.image_image]
    congr 1
    funext x
    exact inner_add_right _ _ _
  unfold width
  rw [him]
  simp [measureReal_def, Set.image_add_left]

private theorem approx_W_nonneg {d : ℕ} (S : Set (Space d)) : 0 ≤ W S := by
  exact integral_nonneg (fun _ => measureReal_nonneg)

theorem localApprox (d : ℕ) (hd : 0 < d) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S : Set (Space d), IsCompact S → Convex ℝ S →
      (∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ δ) →
      |excess S - W S / 2| ≤ ε * W S := by
  classical
  let A : ℝ := (σ d).real univ
  have hA : 0 ≤ A := measureReal_nonneg
  have hb : 0 < b d := bp d
  let f : ℝ → ℝ := fun r => ((1 + r)^d - 1) / 2 + A * r / b d
  have hf : ContinuousAt f 0 := by dsimp [f]; fun_prop
  have hf0 : f 0 < ε := by simpa [f] using he
  obtain ⟨η, hη, hηf⟩ := Metric.eventually_nhds_iff.mp (hf.eventually (gt_mem_nhds hf0))
  refine ⟨min (η / 2) (1 / 2), lt_min (by positivity) (by norm_num), ?_⟩
  intro S hc hv hdiam
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [excess, thick, W, width]
  obtain ⟨z, hz⟩ := hne
  let T : Set (Space d) := (fun x => -z + x) '' S
  have hTc : IsCompact T := hc.image (continuous_const.add continuous_id)
  have hTv : Convex ℝ T := hv.translate (-z)
  have hT0 : (0 : Space d) ∈ T := ⟨z, hz, by simp⟩
  obtain ⟨x, hx, hmax⟩ := hTc.exists_isMaxOn ⟨0, hT0⟩ continuous_norm.continuousOn
  let r : ℝ := ‖x‖
  have hr : 0 ≤ r := norm_nonneg _
  have hrs : ∀ y ∈ T, ‖y‖ ≤ r := fun y hy => hmax hy
  have hrd : r ≤ min (η / 2) (1 / 2) := by
    obtain ⟨y, hy, hxy⟩ := hx
    dsimp [r]
    rw [← hxy]
    simpa only [neg_add_eq_sub] using hdiam y hy z hz
  have hrhalf : r ≤ 1 / 2 := hrd.trans (min_le_right _ _)
  have hrη : dist r 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr]
    have := hrd.trans (min_le_left _ _)
    linarith
  have hfr : f r ≤ ε := (hηf hrη).le
  have hW : 0 ≤ W T := approx_W_nonneg T
  have hlow : b d * r ≤ W T := Wlower hd T hTc hTv hT0 x hx
  have hquad : A * r^2 ≤ (A * r / b d) * W T := by
    calc
      A * r^2 = (A * r / b d) * (b d * r) := by field_simp [ne_of_gt hb]
      _ ≤ (A * r / b d) * W T :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
  have hsupp : (∫ u, supp T u ∂σ d) = W T / 2 := by
    have hw := Wsupp T hTc ⟨0, hT0⟩ hTv
    linarith
  have hp := polarEst hd T hTc hT0 r hr hrhalf hrs
  rw [hsupp] at hp
  have hfinal : |excess T - W T / 2| ≤ ε * W T := by
    calc
      |excess T - W T / 2| ≤ ((1+r)^d - 1) * (W T / 2) + A * r^2 := hp
      _ ≤ ((1+r)^d - 1) * (W T / 2) + (A * r / b d) * W T :=
        add_le_add le_rfl hquad
      _ = f r * W T := by dsimp [f]; ring
      _ ≤ ε * W T := mul_le_mul_of_nonneg_right hfr hW
  simpa only [T, approx_excess_translate, approx_W_translate] using hfinal

theorem globalApprox (d : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ S : Set (Space d),
    S ⊆ B d → |excess S - W S / 2| ≤ K := by
  classical
  let V : ℝ := (volume : Measure (Space d)).real (closedBall 0 2)
  let A : ℝ := (σ d).real univ
  have hV : 0 ≤ V := measureReal_nonneg
  have hA : 0 ≤ A := measureReal_nonneg
  have hb : 0 ≤ b d := measureReal_nonneg
  refine ⟨V + b d + A, by positivity, ?_⟩
  intro S hS
  have hthick : thick S ⊆ closedBall 0 2 := by
    rintro x ⟨c, hc, hxc⟩
    have hcn : ‖c‖ ≤ 1 := by simpa [B, mem_closedBall, dist_zero_right] using hS hc
    rw [mem_closedBall, dist_zero_right]
    calc
      ‖x‖ = ‖(x-c)+c‖ := by congr 1; abel
      _ ≤ ‖x-c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  have ht : volume.real (thick S) ≤ V :=
    measureReal_mono hthick measure_closedBall_lt_top.ne
  have ht0 : 0 ≤ volume.real (thick S) := measureReal_nonneg
  have hwidth : ∀ u : U d, width S u ≤ 2 := by
    intro u
    have hu : ‖u.val‖ = 1 := by simp
    have hproj : (fun c => ⟪u.val, c⟫_ℝ) '' S ⊆ Icc (-1 : ℝ) 1 := by
      rintro t ⟨c, hc, rfl⟩
      have hcn : ‖c‖ ≤ 1 := by simpa [B, mem_closedBall, dist_zero_right] using hS hc
      have hi : |⟪u.val, c⟫_ℝ| ≤ 1 := by
        calc
          |⟪u.val, c⟫_ℝ| ≤ ‖u.val‖ * ‖c‖ := abs_real_inner_le_norm _ _
          _ ≤ 1 := by simpa [hu] using hcn
      exact abs_le.mp hi
    have hh := measureReal_mono (μ := (volume : Measure ℝ)) hproj
      (isCompact_Icc.measure_lt_top.ne)
    simpa [width, Real.volume_real_Icc, one_add_one_eq_two] using hh
  have hW0 : 0 ≤ W S := approx_W_nonneg S
  have hW : W S ≤ 2 * A := by
    have hh := integral_mono_of_nonneg
      (μ := σ d) (f := fun u => width S u) (g := fun _ => (2 : ℝ))
      (Filter.Eventually.of_forall (fun _ => measureReal_nonneg))
      (integrable_const 2) (Filter.Eventually.of_forall hwidth)
    simpa [W, A, integral_const, smul_eq_mul, mul_comm] using hh
  apply abs_le.mpr
  unfold excess
  split_ifs <;> constructor <;> linarith

/-! ### 对飞镖配置积分 -/

-- 将大直径的纤维隔离后，在剩余区域上使用一致的一阶估计。
theorem diffEstimate (d k : ℕ) (hd : 0 < d) (ε : ℝ) (he : 0 < ε) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ n,
      |(F d (n+1) k - F d n k) * b d - F d n (k+1) / 2| ≤
        ε * F d n (k+1) + e n := by
  obtain ⟨δ,hδ,hl⟩ := localApprox d hd ε he
  obtain ⟨A,hA,ha,hh⟩ := smallBad d hd δ hδ
  obtain ⟨K,hK,hg⟩ := globalApprox d
  let T := closedBall (0 : Fin k → ℝ) 1
  let L := (dirs d k).real univ * volume.real T * K
  refine ⟨fun n => volume.real (A n) / b d ^ n * L, ?_, ?_⟩
  · simpa only [zero_mul] using ha.mul_const L
  intro n
  let D : Set (Param d n k) := A n ×ˢ (univ ×ˢ T)
  have hc : IsCompact D := (hA n).prod (isCompact_univ.prod (isCompact_closedBall _ _))
  have hi : Integrable (D.indicator (fun _ => K)) (μ d n k) :=
    (integrable_indicator_iff hc.measurableSet).mpr
      (integrableOn_const (μ := μ d n k) (C := K) hc.measure_ne_top)
  obtain ⟨hx,ix⟩ := excessIntegrals d n k
  obtain ⟨hw,iw⟩ := WIntegrals d n k
  have hm : ∀ p : Param d n k, ‖excess (cut p) - W (cut p) / 2‖ ≤
      ε * W (cut p) + D.indicator (fun _ => K) p := by
    intro p
    rw [Real.norm_eq_abs]
    have hn := mul_nonneg he.le (wpos (cut p))
    by_cases hp : p ∈ D
    · rw [Set.indicator_of_mem hp]
      exact (hg _ (fun c h => h.1)).trans (le_add_of_nonneg_left hn)
    rw [Set.indicator_of_notMem hp, add_zero]
    by_cases h : (cut p).Nonempty
    · have hna : p.1 ∉ A n := fun hn' => hp ⟨hn', Set.mem_univ _, tbound p h⟩
      exact hl _ (sc _ _ _) (cv p) (hh n k p.1 p.2.1 p.2.2 hna)
    rw [emptyEx h]
    exact hn
  have hc' := (norm_integral_le_integral_norm (μ := μ d n k)
    (fun p => excess (cut p) - W (cut p) / 2)).trans
      (integral_mono (hx.sub (hw.div_const 2)).norm ((hw.const_mul ε).add hi) hm)
  rw [integral_sub hx (hw.div_const 2), integral_div, integral_add' (hw.const_mul ε) hi,
    integral_const_mul, integral_indicator_const K hc.measurableSet, smul_eq_mul,
    ix, iw, Real.norm_eq_abs, pow_succ] at hc'
  have hD : (μ d n k).real D * K = volume.real (A n) * L := by
    rw [μ, show D = A n ×ˢ (univ ×ˢ T) from rfl, measureReal_prod_prod, measureReal_prod_prod]
    unfold L
    ring
  rw [hD] at hc'
  have hb := bp d
  apply (mul_le_mul_iff_left₀ (pow_pos hb n)).mp
  rw [show ∀ a : ℝ, |a| * b d ^ n = |a * b d ^ n| from
    fun a => by rw [abs_mul, abs_of_pos (pow_pos hb n)]]
  convert hc' using 1
  · congr 1
    ring
  · field_simp

/-! ### 递推求极限和维度上界 -/

lemma diffLimit {d k m : ℕ} (hd : 0 < d) {a : ℝ}
    (ha : Tendsto (fun n : ℕ => F d n (k+1) / (n:ℝ)^m) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => (F d (n+1) k - F d n k) / (n:ℝ)^m) atTop (𝓝 (a / (2*b d))) := by
  let E (n : ℕ) := ((F d (n+1) k - F d n k) * b d - F d n (k+1) / 2) / (n:ℝ)^m
  have hE : Tendsto E atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    obtain ⟨ε,hε,hε'⟩ := exists_pos_mul_lt hη a
    obtain ⟨e,he,hb⟩ := diffEstimate d k hd ε hε
    have ht : Tendsto (fun n : ℕ => ε * (F d n (k+1) / (n:ℝ)^m) + |e n|) atTop (𝓝 (a*ε)) := by
      simpa only [abs_zero, add_zero, mul_comm ε a] using (ha.const_mul ε).add he.abs
    filter_upwards [ht.eventually (gt_mem_nhds hε'), eventually_gt_atTop (0:ℕ)] with n hn hp
    rw [Real.dist_eq, sub_zero]
    apply lt_of_le_of_lt _ hn
    have h1 : (1:ℝ) ≤ (n:ℝ)^m := one_le_pow₀ (by exact_mod_cast hp)
    dsimp only [E]
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < (n:ℝ)^m)]
    refine (div_le_div_of_nonneg_right (hb n) (by positivity)).trans ?_
    rw [add_div, mul_div_assoc]
    exact add_le_add le_rfl ((div_le_iff₀ (by positivity)).mpr
      ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) h1)))
  have hp := bp d
  have hh := (hE.add (ha.div_const 2)).div_const (b d)
  rw [zero_add, div_div] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  dsimp only [E]
  field_simp
  ring

lemma growth (d : ℕ) (hd : 0 < d) (m k : ℕ) (h : k + m = d) :
    Tendsto (fun n : ℕ => F d n k / (n:ℝ)^m) atTop (𝓝 (mainConst d m)) := by
  induction m generalizing k with
  | zero =>
    have : k = d := by omega
    subst k
    simp [topF, mainConst]
  | succ m ih =>
    have hh := stepLimit (fun n => F d n k) m _ (diffLimit hd (ih (k+1) (by omega)))
    have hb := bp d
    have hq : mainConst d m / (2 * b d) / (m + 1 : ℝ) = mainConst d (m+1) := by
      simp only [mainConst, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp
    rwa [hq] at hh

lemma ballBound (d : ℕ) : b d ≤ Real.exp Real.pi := by
  let g := fun x : Space d => Real.exp (-Real.pi * ‖x‖ ^ 2)
  have h : (∫ x, g x) = 1 := by
    simp only [g, GaussianFourier.integral_rexp_neg_mul_sq_norm Real.pi_pos,
      div_self Real.pi_pos.ne', Real.one_rpow]
  have hi : Integrable g := by
    by_contra h'
    rw [integral_undef h'] at h
    exact zero_ne_one h
  have hle : b d * Real.exp (-Real.pi) ≤ 1 := by
    calc
      _ = ∫ _x in B d, Real.exp (-Real.pi) := by rw [setIntegral_const, smul_eq_mul]; rfl
      _ ≤ ∫ x in B d, g x := by
        refine setIntegral_mono_on (integrableOn_const (C := Real.exp (-Real.pi)) (μ := volume) (isCompact_closedBall (0:Space d) 1).measure_ne_top)
          hi.integrableOn measurableSet_closedBall ?_
        intro x hx
        have hx' : ‖x‖ ≤ 1 := by simpa [B] using hx
        apply Real.exp_le_exp.mpr
        have hn : ‖x‖^2 ≤ 1 := by nlinarith [norm_nonneg x]
        nlinarith [mul_le_mul_of_nonneg_left hn Real.pi_pos.le]
      _ ≤ ∫ x, g x := setIntegral_le_integral hi (ae_of_all _ fun x => (Real.exp_pos _).le)
      _ = 1 := h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul] at hle
  exact hle

lemma limitBound (d : ℕ) (hd : 0 < d) :
    (mainConst d d / b d)^2 ≤ (d:ℝ)^d / (4^d * d.factorial) := by
  have hb := bp d
  have hfac : (0 : ℝ) < d.factorial := by positivity
  have hm := (moment d hd).2
  rw [mul_pow] at hm
  have h4 : (4:ℝ)^d = ((2:ℝ)^d)^2 := by rw [← pow_mul, mul_comm d, pow_mul]; norm_num
  rw [mainConst, h4, mul_pow]
  field_simp
  nlinarith [hm]

end Darts

open Darts

theorem OMA.solution : type_of% @OMA.S_mo_235288.main := by
  refine ⟨fun d => mainConst d d, ?_, ?_⟩
  · intro d hd
    have hb := bp d
    have hm := (moment d hd).1
    refine ⟨by unfold mainConst; positivity, ?_⟩
    intro r hr
    refine anchorLimit d hd _ ?_ r hr
    simpa only [fzero] using growth d hd d 0 (by omega)
  · have h := shrink (fun d => mainConst d d / b d) limitBound
    have ht : Tendsto (fun d => |mainConst d d / b d| * Real.exp Real.pi) atTop (𝓝 0) := by
      simpa using h.abs.mul_const (Real.exp Real.pi)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ ht
    intro d
    have hp := bp d
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hp]
    exact (div_mul_cancel₀ _ hp.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (ballBound d) (by positivity))

end
