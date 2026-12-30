import OMAStatements.S_kohn_sham_gga_ground_state_many_electron_pairs

open OMA.S_kohn_sham_gga_ground_state_many_electron_pairs
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
namespace KS


abbrev X := E3
abbrev Ker := X → X → ℂ

lemma mass {K : Ker} (hK : MemLp (fun p : X × X => K p.1 p.2) 2) :
    Integrable (density K) := by
  have h : Integrable (fun p : X × X => ‖K p.1 p.2‖ ^ 2) (volume.prod volume) :=
    hK.norm.integrable_sq
  exact h.integral_prod_left.const_mul 2

lemma rho_nn (K : Ker) (x : X) : 0 ≤ density K x :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)

lemma const_zero {c : ℝ} (h : Integrable (fun _ : X => c)) : c = 0 := by
  rcases integrable_const_iff.mp h with h' | h'
  · exact h'
  · exact False.elim (by simpa using h'.measure_univ_lt_top)

-- In the statement the scalar GGA term occurs *inside* the integral over the pair.
set_option maxHeartbeats 800000 in
lemma pair_zero {K : Ker} {h : ℝ → ℝ → ℝ} (hρ : Integrable (density K))
    (hg : ggaTerm h K ≠ 0) :
    (∫ p : X × X, density K p.1 * density K p.2 / dist p.1 p.2 + ggaTerm h K) = 0 := by
  apply integral_undef
  intro hi
  obtain ⟨x, hx⟩ := (Integrable.prod_right_ae (μ := volume) (ν := volume) hi).exists
  apply hg
  apply const_zero
  let B := ball x 1
  have hb : Integrable (B.indicator (fun _ => |ggaTerm h K|)) :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  refine ((hx.abs.add (hρ.const_mul (density K x))).add hb).mono' aestronglyMeasurable_const
    (ae_of_all _ fun y => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  have hd := mul_nonneg (rho_nn K x) (rho_nn K y)
  by_cases hy : y ∈ B
  · rw [indicator_of_mem hy]
    exact le_add_of_nonneg_left (add_nonneg (abs_nonneg _) hd)
  rw [indicator_of_notMem hy, add_zero]
  have d : 1 ≤ dist x y := by simpa [B, mem_ball, dist_comm] using hy
  have le := div_le_self hd d
  have ge := div_nonneg hd (dist_nonneg (x := x) (y := y))
  apply abs_le.mpr
  constructor
  · linarith [neg_le_abs (density K x * density K y / dist x y + ggaTerm h K)]
  · linarith [le_abs_self (density K x * density K y / dist x y + ggaTerm h K)]

def linearEnergy {m : ℕ} (z : Fin m → ℝ) (R : Fin m → X) (K : Ker) :=
  kinetic K + (∫ x, potential z R x * density K x)

lemma energy_eq {m : ℕ} {z : Fin m → ℝ} {R : Fin m → X} {K : Ker} {h : ℝ → ℝ → ℝ}
    (hK : MemLp (fun p : X × X => K p.1 p.2) 2) (hg : ggaTerm h K ≠ 0) :
    energy h z R K = linearEnergy z R K := by
  unfold energy linearEnergy
  simp only [pair_zero (mass hK) hg, mul_zero, add_zero]

lemma energy_ge {m : ℕ} {z : Fin m → ℝ} (hz : ∀ k, 0 < z k)
    (R : Fin m → X) (K : Ker) (h : ℝ → ℝ → ℝ)
    (hi : Integrable fun x => potential z R x * density K x) :
    linearEnergy z R K ≤ energy h z R K := by
  let c := (1 / 2 : ℝ) * ∫ p : X × X, density K p.1 * density K p.2 / dist p.1 p.2 + ggaTerm h K
  apply add_le_add_right
  change (∫ x, potential z R x * density K x) ≤ ∫ x, potential z R x * density K x + c
  by_cases hc : c = 0
  · simp [hc]
  rw [integral_undef (fun ht => hc (const_zero ((integrable_add_iff_integrable_right' hi).mp ht)))]
  exact integral_nonpos fun x => mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Finset.sum_nonneg fun k _ => div_nonneg (hz k).le dist_nonneg)) (rho_nn K x)

lemma rho_slope {h : ℝ → ℝ → ℝ} (hh : IsAdmissibleGGA h) {a b k : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hk : 0 ≤ k) :
    ∃ t ∈ Ioo a b, h b k - h a k = dRho h t k * (b-a) := by
  have hd : DifferentiableOn ℝ (fun t => h t k) (Ici 0) :=
    (hh.1.differentiableOn (by simp)).comp
      (differentiableOn_id.prodMk (differentiableOn_const k))
      (fun _ ht => ⟨ht, hk⟩)
  obtain ⟨t,ht,e⟩ := exists_deriv_eq_slope (fun t => h t k) hab
    (hd.continuousOn.mono fun t ht => ha.trans ht.1)
    (hd.mono fun t ht => ha.trans ht.1.le)
  refine ⟨t,ht,?_⟩
  rw [dRho, derivWithin_of_mem_nhds (Ici_mem_nhds (ha.trans_lt ht.1)), e,
    div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]

lemma h_anti {h : ℝ → ℝ → ℝ} (hh : IsAdmissibleGGA h) {a b k : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hk : 0 ≤ k) : h b k ≤ h a k := by
  rcases hab.eq_or_lt with rfl|hlt
  · exact le_rfl
  obtain ⟨t,ht,e⟩ := rho_slope hh ha hlt hk
  exact sub_nonpos.mp (e.le.trans (mul_nonpos_of_nonpos_of_nonneg
    (hh.2.2.2.1 t k (ha.trans ht.1.le) hk) (sub_nonneg.mpr hlt.le)))

set_option maxHeartbeats 800000 in
lemma h_small {h : ℝ → ℝ → ℝ} (hh : IsAdmissibleGGA h) :
    ∃ δ > 0, ∀ r k, 0 < r → 0 ≤ k → k < δ → h r k < 0 := by
  obtain ⟨α,_,_,c,hc,δ,hδ,hb⟩ := hh.2.2.2.2.2.1
  refine ⟨δ,hδ, fun r k hr hk hkd => ?_⟩
  let t := min r (δ / 2)
  have ht : 0 < t := lt_min hr (by linarith)
  have ht' : t < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  apply lt_of_le_of_lt (h_anti hh ht.le (min_le_left ..) hk)
  have hu : ∀ y, 0 < y → y < δ → h t y ≤ -c * t ^ α :=
    fun y hy hd => (div_le_iff₀ (Real.rpow_pos_of_pos ht α)).mp (hb t y ht ht' hy hd)
  suffices h t k ≤ -c * t ^ α from
    this.trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (Real.rpow_pos_of_pos ht α))
  rcases hk.eq_or_lt with rfl | kp
  · have hcont : ContinuousOn (fun y => h t y) (Ici 0) :=
      hh.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hy => ⟨ht.le,hy⟩)
    exact le_of_tendsto ((hcont 0 self_mem_Ici).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
      (by filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
          with y hy hy' using hu y hy hy')
  exact hu k kp hkd

set_option maxHeartbeats 800000 in
lemma h_growth {h : ℝ → ℝ → ℝ} (hh : IsAdmissibleGGA h) :
    ∃ C : ℝ, ∀ r k, 0 ≤ r → 0 ≤ k → |h r k| ≤ C * (r + r ^ 2) := by
  obtain ⟨a,b,ha,hab,hb,C,hC⟩ := hh.2.2.2.2.1
  refine ⟨2*|C|,fun r k hr hk => ?_⟩
  rcases hr.eq_or_lt with rfl|hr'
  · simp [hh.2.2.1 k hk]
  obtain ⟨t,ht,e⟩ := rho_slope hh le_rfl hr' hk
  rw [hh.2.2.1 k hk, sub_zero, sub_zero] at e
  have u : ∀ y : ℝ, 0 < y → y ≤ 1 → t ^ y ≤ 1 + r := by
    intro y hy hy'
    rcases le_total t 1 with l|l
    · exact (Real.rpow_le_one ht.1.le l hy.le).trans (by linarith)
    · exact (Real.rpow_le_rpow_of_exponent_le l hy').trans (by rw [Real.rpow_one]; linarith [ht.2])
  rw [e,abs_mul,abs_of_pos hr']
  calc
    _ ≤ (C * (t ^ a + t ^ b)) * r := mul_le_mul_of_nonneg_right (hC t k ht.1 hk) hr
    _ ≤ (|C| * ((1+r) + (1+r))) * r := by
      have := ht.1
      exact mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self C)
        (add_le_add (u a ha (by linarith)) (u b (ha.trans_le hab) (by linarith)))
        (by positivity) (abs_nonneg _)) hr
    _ = _ := by ring

def spread (ρ : X → ℝ) : Prop :=
  ∀ f : X → ℝ, Integrable f → (∀ᵐ x, 0 < ρ x → 1 ≤ f x) → False

def rate (g : Fin 3 → X → ℝ) (x : X) := (1 / 2 : ℝ) * ∑ a, g a x ^ 2

set_option maxHeartbeats 800000 in
lemma gga_ne {h : ℝ → ℝ → ℝ} (hh : IsAdmissibleGGA h) {K : Ker}
    (hi : Integrable (density K)) (hi2 : Integrable fun x => density K x ^ 2)
    (hs : spread (density K)) {g : Fin 3 → X → ℝ} (hg : ∀ a, MemLp (g a) 2)
    (hw : IsWeakGrad (fun x => Real.sqrt (density K x)) g) :
    ggaTerm h K ≠ 0 := by
  let F := fun x => h (density K x) (rate g x)
  have ee : ggaTerm h K = ∫ x, F x := by
    unfold ggaTerm
    have he : ∀ u : Fin 3 → X → ℝ, (∀ a, MemLp (u a) 2) →
        IsWeakGrad (fun x => Real.sqrt (density K x)) u →
        (∫ x, h (density K x) (rate u x)) = ∫ x, F x := by
      intro u hu hwu
      have eq : ∀ a, ∀ᵐ x, u a x = g a x := by
        intro a
        apply ae_eq_of_integral_contDiff_smul_eq ((hu a).locallyIntegrable (by norm_num))
          ((hg a).locallyIntegrable (by norm_num))
        intro φ hp hc
        simp only [smul_eq_mul, mul_comm (φ _)]
        exact neg_injective ((hwu φ (hp.of_le (by simp)) hc a).symm.trans
          (hw φ (hp.of_le (by simp)) hc a))
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr eq] with x hx
      simp only [F,rate,hx]
    rw [← csInf_singleton (∫ x, F x)]
    apply congrArg sInf
    ext e
    exact ⟨fun ⟨u,hu,hwu,he'⟩ => he'.trans (he u hu hwu), fun he' => ⟨g,hg,hw,he'⟩⟩
  have hk : Integrable (rate g) :=
    (integrable_finsetSum _ (fun i _ => (hg i).integrable_sq)).const_mul _
  have kp (x) : 0 ≤ rate g x := by unfold rate; positivity
  have fm : AEStronglyMeasurable F := by
    have hcont : Continuous (fun p : ℝ × ℝ => h |p.1| |p.2|) :=
      hh.1.continuousOn.comp_continuous (f := fun p : ℝ × ℝ => (|p.1|, |p.2|)) (by fun_prop) (by intro p; simp)
    refine (hcont.comp_aestronglyMeasurable (hi.aestronglyMeasurable.prodMk
      hk.aestronglyMeasurable)).congr (ae_of_all _ fun x => ?_)
    simp [F,abs_of_nonneg (rho_nn K x),abs_of_nonneg (kp x)]
  obtain ⟨C,hC⟩ := h_growth hh
  have fi : Integrable F := ((hi.add hi2).const_mul C).mono' fm
    (ae_of_all _ fun x => hC _ _ (rho_nn K x) (kp x))
  have fs : 0 ≤ -F := fun x => neg_nonneg.mpr
    ((h_anti hh le_rfl (rho_nn K x) (kp x)).trans_eq (hh.2.2.1 _ (kp x)))
  rw [ee]
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg fs fi.neg).mp (by rw [integral_neg', he, neg_zero])
  obtain ⟨δ,hδ,hneg⟩ := h_small hh
  apply hs (fun x => rate g x / δ) (hk.div_const δ)
  filter_upwards [hz] with x hx hr
  have hhx : h (density K x) (rate g x) = 0 := neg_eq_zero.mp hx
  exact (one_le_div hδ).mpr (le_of_not_gt fun lt => (hneg _ _ hr (kp x) lt).ne hhx)

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩

abbrev L := Lp ℝ 2 (volume : Measure X)
abbrev A := Fin 3
abbrev J := PiLp 2 (fun _ : Option A => L)
abbrev val (u : J) := u none
abbrev grad (u : J) (a : A) := u (some a)
abbrev dir (a : A) : X := EuclideanSpace.single a 1
abbrev pd (φ : X → ℝ) (v : X) := fun x => fderiv ℝ φ x v

lemma ip (u v : L) : ⟪u,v⟫ = ∫ x, u x * v x := by
  simp only [L2.inner_def, Real.inner_apply]

lemma sqL (u : L) : ‖u‖ ^ 2 = ∫ x, u x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ip]; simp only [sq]

lemma ip_raw {u v : L} {f g : X → ℝ} (hu : u =ᵐ[volume] f) (hv : v =ᵐ[volume] g) :
    ⟪u,v⟫ = ∫ x, f x * g x := by
  rw [ip]
  exact integral_congr_ae (hu.mul hv)

lemma sq_raw {u : L} {f : X → ℝ} (hu : u =ᵐ[volume] f) : ‖u‖ ^ 2 = ∫ x, f x ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq, sq] using ip_raw hu hu

lemma sqJ (u : J) : ‖u‖ ^ 2 = ‖val u‖ ^ 2 + ∑ a, ‖grad u a‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option]

lemma pdLp {φ : X → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (v : X) :
    MemLp (pd φ v) 2 :=
  ((hφ.continuous_fderiv_apply (by simp)).comp
    (continuous_id.prodMk (continuous_const (y := v)))).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)

def WD (u d : L) (v : X) : Prop :=
  ∀ (φ : X → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ),
    ⟪u, (pdLp hφ hc v).toLp _⟫ =
      -⟪d, (show MemLp φ 2 from hφ.continuous.memLp_of_hasCompactSupport hc).toLp _⟫

def good (u : J) : Prop := ∀ a, WD (val u) (grad u a) (dir a)

lemma good_iff (u : J) : good u ↔ IsWeakGrad (val u) (fun a => grad u a) := by
  constructor
  · intro h φ hφ hc a
    simpa only [ip_raw (EventuallyEq.refl _ _) (MemLp.coeFn_toLp _), pd] using h a φ hφ hc
  · intro h a φ hφ hc
    rw [ip_raw (EventuallyEq.refl _ _) (MemLp.coeFn_toLp _),
        ip_raw (EventuallyEq.refl _ _) (MemLp.coeFn_toLp _)]
    exact h φ hφ hc a

lemma good.add {u v : J} (hu : good u) (hv : good v) : good (u+v) := by
  intro a φ hp hc
  simp only [val,grad,PiLp.add_apply,inner_add_left]
  exact (congrArg₂ (· + ·) (hu a φ hp hc) (hv a φ hp hc)).trans (neg_add _ _).symm

lemma good.smul {u : J} (hu : good u) (t : ℝ) : good (t • u) := by
  intro a φ hp hc
  simpa only [val,grad,PiLp.smul_apply,real_inner_smul_left,mul_neg] using
    congrArg (t * ·) (hu a φ hp hc)

lemma good.sub {u v : J} (hu : good u) (hv : good v) : good (u-v) := by
  simpa [sub_eq_add_neg] using hu.add (hv.smul (-1))

section Weak
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def weak (u : ℕ → H) (v : H) := ∀ w : H, Tendsto (fun n => ⟪u n,w⟫) atTop (𝓝 ⟪v,w⟫)

lemma weak_subseq [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {u : ℕ → H} {C : ℝ} (hu : ∀ n, ‖u n‖ ≤ C) :
    ∃ v : H, ‖v‖ ≤ C ∧ ∃ s : ℕ → ℕ, StrictMono s ∧ weak (u ∘ s) v := by
  let T := InnerProductSpace.toDual ℝ H
  let f := fun n => StrongDual.toWeakDual (T (u n))
  obtain ⟨l,hl,s,hs,hw⟩ := WeakDual.isSeqCompact_closedBall ℝ H 0 C
    (x := f) (fun n => by simpa [f, mem_closedBall] using hu n)
  refine ⟨T.symm l.toStrongDual, by simpa [mem_closedBall] using hl,s,hs,fun w => ?_⟩
  rw [← InnerProductSpace.toDual_apply_apply, show InnerProductSpace.toDual ℝ H = T from rfl,
    LinearIsometryEquiv.apply_symm_apply]
  exact ((WeakDual.eval_continuous w).tendsto l).comp hw

lemma weak.map [CompleteSpace H] {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {u : ℕ → H} {v : H} (h : weak u v) (T : H →L[ℝ] G) : weak (fun n => T (u n)) (T v) := by
  intro w
  let f := (innerSL ℝ w).comp T
  have hw := h ((InnerProductSpace.toDual ℝ H).symm f)
  simp only [real_inner_comm ((InnerProductSpace.toDual ℝ H).symm f),
    ← InnerProductSpace.toDual_apply_apply (x := (InnerProductSpace.toDual ℝ H).symm f),
    LinearIsometryEquiv.apply_symm_apply] at hw
  simpa only [f, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm w] using hw

lemma weak.coord {u : ℕ → J} {v : J} (h : weak u v) (i : Option A) :
    weak (fun n => u n i) (v i) := h.map (PiLp.proj 2 _ i)

lemma weak.good {u : ℕ → J} {v : J} (h : weak u v) (hu : ∀ n, KS.good (u n)) : KS.good v := by
  intro a φ hp hc
  apply tendsto_nhds_unique (h.coord none _)
  exact ((h.coord (some a) _).neg).congr (fun n => (hu n a φ hp hc).symm)

end Weak

open scoped Convolution

def corr (u : L) (φ : X → ℝ) : X → ℝ :=
  (fun t => u (-t)) ⋆[ContinuousLinearMap.mul ℝ ℝ] φ

lemma corr_eq (u : L) (φ : X → ℝ) (x : X) :
    corr u φ x = ∫ t, u t * φ (t+x) := by
  rw [corr, convolution_def, ← integral_neg_eq_self]
  simp [add_comm]

lemma corr_diff (u : L) {φ : X → ℝ} (hp : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (x : X) :
    DifferentiableAt ℝ (corr u φ) x ∧ ∀ v, fderiv ℝ (corr u φ) x v = corr u (pd φ v) x := by
  have hl : LocallyIntegrable (fun t => u (-t)) :=
    ((Lp.memLp u).comp_measurePreserving (Measure.measurePreserving_neg _)).locallyIntegrable (by simp)
  have h := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hl hp x
  refine ⟨h.differentiableAt,fun v => ?_⟩
  unfold corr
  rw [h.fderiv]
  exact convolution_precompR_apply _ hl (hc.fderiv ℝ) (hp.continuous_fderiv one_ne_zero) x v

lemma WD.corr {u d : L} {v : X} (h : WD u d v)
    {φ : X → ℝ} (hp : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (x : X) :
    KS.corr u (pd φ v) x = -KS.corr d φ x := by
  have hx : ContDiff ℝ 1 (fun t => φ (t+x)) := hp.comp (contDiff_id.add contDiff_const)
  have hy : HasCompactSupport (fun t => φ (t+x)) := hc.comp_homeomorph (Homeomorph.addRight x)
  have he := h _ hx hy
  rw [ip_raw (EventuallyEq.refl _ _) (MemLp.coeFn_toLp _),
      ip_raw (EventuallyEq.refl _ _) (MemLp.coeFn_toLp _)] at he
  simpa only [corr_eq, pd, fderiv_comp_add_right] using he

def shift (v : X) : L →ₗᵢ[ℝ] L :=
  Lp.compMeasurePreservingₗᵢ ℝ (· + v) (measurePreserving_add_right volume v)

lemma shift_ae (v : X) (u : L) : ∀ᵐ x, shift v u x = u (x+v) :=
  Lp.coeFn_compMeasurePreserving _ _

lemma shift_ip {φ : X → ℝ} {w : L} (hw : w =ᵐ[volume] φ) (u : L) (v : X) :
    ⟪shift v u, w⟫ = corr u φ (-v) := by
  rw [ip_raw (shift_ae _ _) hw, corr_eq]
  conv_rhs => rw [← integral_add_right_eq_self _ v]
  simp

lemma shift_zero (u : L) : shift 0 u = u := by
  apply Lp.ext
  filter_upwards [shift_ae 0 u] with x hx using hx.trans (by simp)

lemma shift_deriv {φ : X → ℝ} {w : L} (hw : w =ᵐ[volume] φ)
    (hp : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (u : L) (v : X) (t : ℝ) :
    HasDerivAt (fun r : ℝ => ⟪shift (r • v) u,w⟫) (-corr u (pd φ v) (-(t • v))) t := by
  simp_rw [shift_ip hw]
  obtain ⟨hd,he⟩ := corr_diff u hp hc (-(t • v))
  have hm : HasDerivAt (fun r : ℝ => -(r • v)) (-v) t := by
    simpa using! ((hasDerivAt_id' t).smul_const v).neg
  rw [← he v, ← map_neg]
  exact hd.hasFDerivAt.comp_hasDerivAt t hm

set_option maxHeartbeats 800000 in
lemma WD.bound {u d : L} {v : X} (h : WD u d v) (t : ℝ) :
    ‖shift (t • v) u - u‖ ≤ |t| * ‖d‖ := by
  let b := shift (t • v) u - u
  have hb : ∀ w : L, |⟪b,w⟫| ≤ |t| * ‖d‖ * ‖w‖ := by
    have hs : IsClosed {w : L | |⟪b,w⟫| ≤ |t| * ‖d‖ * ‖w‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    intro w
    apply hs.closure_subset_iff.mpr <| Set.Subset.rfl
    apply closure_mono _ (Lp.dense_hasCompactSupport_contDiff (E := X) (F := ℝ)
      (μ := volume) (p := 2) (by simp) w)
    rintro w ⟨φ,hw,hc,hp⟩
    have hp' := hp.of_le (show (1 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) by simp)
    have hd (r : ℝ) : HasDerivAt (fun s => ⟪shift (s • v) u,w⟫) ⟪shift (r • v) d,w⟫ r := by
      rw [shift_ip hw d, ← neg_neg (KS.corr d φ _), ← h.corr hp' hc]
      exact shift_deriv hw hp' hc u v r
    have hle := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := ‖d‖ * ‖w‖) (fun r _ => (hd r).hasDerivWithinAt)
      (fun r _ => by simpa using norm_inner_le_norm (𝕜 := ℝ) (shift (r • v) d) w)
      (mem_univ (0 : ℝ)) (mem_univ t)
    change |⟪b,w⟫| ≤ _
    simpa only [b,inner_sub_left,zero_smul,shift_zero,sub_zero,Real.norm_eq_abs,
      mul_comm (‖d‖ * ‖w‖),mul_assoc] using hle
  have q := hb b
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at q
  change ‖b‖ ≤ _
  nlinarith [norm_nonneg b, mul_nonneg (abs_nonneg t) (norm_nonneg d)]

set_option maxHeartbeats 800000 in
lemma of_bound {u : L} {C : ℝ} {v : X} (hu : ∀ t : ℝ, ‖shift (t • v) u - u‖ ≤ |t| * C) :
    ∃ d, ‖d‖ ≤ C ∧ WD u d v := by
  obtain ⟨t,_,ht,ht'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let q := fun n => (t n)⁻¹ • (shift (t n • v) u - u)
  have hq : ∀ n, ‖q n‖ ≤ C := by
    intro n
    rw [show q n = _ from rfl, norm_smul, Real.norm_eq_abs, abs_inv]
    exact (inv_mul_le_iff₀ (abs_pos.mpr (ht n).ne')).mpr (hu _)
  obtain ⟨d,hd,s,hs,hw⟩ := weak_subseq hq
  refine ⟨d,hd,fun φ hp hc => ?_⟩
  have hp2 : MemLp φ 2 := hp.continuous.memLp_of_hasCompactSupport hc
  have h0 := (shift_deriv hp2.coeFn_toLp hp hc u v 0).tendsto_slope_zero
  have hh : Tendsto (t ∘ s) atTop (𝓝[≠] 0) :=
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht'
      (Eventually.of_forall fun i => (ht i).ne')).comp hs.tendsto_atTop
  have h1 := h0.comp hh
  simp only [Function.comp_def,zero_add,zero_smul,neg_zero,shift_zero,smul_eq_mul,
    corr_eq,add_zero] at h1
  have h2 := hw (hp2.toLp _)
  simp only [Function.comp_def,q,real_inner_smul_left,inner_sub_left] at h2
  rw [ip_raw (EventuallyEq.refl _ _) (MemLp.coeFn_toLp _)]
  simpa only [neg_neg] using congrArg Neg.neg (tendsto_nhds_unique h1 h2)

lemma mkJ {f : L} {C : A → ℝ} (h : ∀ a, ∀ t : ℝ, ‖shift (t • dir a) f - f‖ ≤ |t| * C a) :
    ∃ u, good u ∧ val u = f ∧ ∀ a, ‖grad u a‖ ≤ C a := by
  choose d hd hwd using fun a => of_bound (h a)
  exact ⟨WithLp.toLp 2 (fun i => Option.elim i f d), hwd, rfl, hd⟩

set_option maxHeartbeats 800000 in
lemma shift_sum (f : L) {ι : Type} (s : Finset ι) (v : ι → X) :
    ‖shift (∑ i ∈ s, v i) f - f‖ ≤ ∑ i ∈ s, ‖shift (v i) f - f‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [shift_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    let b := ∑ j ∈ s, v j
    have e : shift (v i + b) f = shift b (shift (v i) f) := by
      apply Lp.ext
      filter_upwards [shift_ae (v i + b) f, shift_ae b (shift (v i) f),
        (measurePreserving_add_right volume b).quasiMeasurePreserving.ae (shift_ae (v i) f)]
        with x h1 h2 h3
      rw [h1,h2,h3]
      simp [add_assoc,add_comm (v i) b]
    rw [e]
    refine (show ‖shift b (shift (v i) f) - f‖ ≤ ‖shift b (shift (v i) f) - shift b f‖ + ‖shift b f - f‖ from by simpa only [dist_eq_norm] using dist_triangle (shift b (shift (v i) f)) (shift b f) f).trans (add_le_add ?_ ih)
    rw [← map_sub, LinearIsometry.norm_map]

lemma shift_bound {u : J} (hu : good u) (v : X) :
    ‖shift v (val u) - val u‖ ≤ 3 * ‖v‖ * ‖u‖ := by
  have h : ∑ a, v a • dir a = v := by
    ext i
    simp [dir,Pi.single_apply]
  have h1 := shift_sum (val u) Finset.univ (fun a => v a • dir a)
  rw [h] at h1
  refine h1.trans ((Finset.sum_le_card_nsmul _ _ (‖v‖ * ‖u‖) ?_).trans ?_)
  · intro a _
    exact ((hu a).bound (v a)).trans (mul_le_mul
      (PiLp.norm_apply_le v a) (PiLp.norm_apply_le u (some a)) (norm_nonneg _) (norm_nonneg _))
  · simp [mul_assoc]

lemma good.zeroVal {u : J} (hu : good u) (hz : val u = 0) : u = 0 := by
  apply PiLp.ext
  intro i
  cases i with
  | none => exact hz
  | some a =>
    apply Lp.ext
    have h1 := ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((Lp.memLp (grad u a)).locallyIntegrable (by norm_num)) (fun φ hp hc => by
        have hx := hu a φ (hp.of_le (by simp)) hc
        rw [hz,inner_zero_left, ip_raw (EventuallyEq.refl _ _) (MemLp.coeFn_toLp _)] at hx
        simpa only [smul_eq_mul, mul_comm (φ _)] using neg_eq_zero.mp hx.symm)
    exact EventuallyEq.trans h1 (Lp.coeFn_zero ℝ 2 volume).symm

lemma good_eq {u v : J} (hu : good u) (hv : good v) (he : val u = val v) : u = v :=
  sub_eq_zero.mp ((hu.sub hv).zeroVal (sub_eq_zero.mpr he))

lemma smoothJ {φ : X → ℝ} (hp : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∃ u : J, good u ∧ val u =ᵐ[volume] φ ∧ ∀ a, grad u a =ᵐ[volume] pd φ (dir a) := by
  have hφ : MemLp φ 2 := hp.continuous.memLp_of_hasCompactSupport hc
  let u : J := WithLp.toLp 2 fun i => Option.elim i (hφ.toLp _) (fun a => (pdLp hp hc (dir a)).toLp _)
  have he : val u =ᵐ[volume] φ := hφ.coeFn_toLp
  have hg : ∀ a, grad u a =ᵐ[volume] pd φ (dir a) := fun a => (pdLp hp hc (dir a)).coeFn_toLp
  refine ⟨u,?_,he,hg⟩
  intro a ψ hψ hψc
  have hψ2 : MemLp ψ 2 := hψ.continuous.memLp_of_hasCompactSupport hψc
  rw [ip_raw he (MemLp.coeFn_toLp _),ip_raw (hg a) (MemLp.coeFn_toLp _)]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((pdLp hp hc _).integrable_mul hψ2) (hφ.integrable_mul (pdLp hψ hψc _))
    (hφ.integrable_mul hψ2) (fun x _ => hp.differentiable one_ne_zero x)
    (fun x _ => hψ.differentiable one_ne_zero x)

lemma test_grad {u : J} (hu : good u) {φ : X → ℝ} (hp : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hφ : val u =ᵐ[volume] φ) (a : A) :
    grad u a =ᵐ[volume] pd φ (dir a) := by
  obtain ⟨w,hw,he,hg⟩ := smoothJ hp hc
  rw [good_eq hu hw (Lp.ext (hφ.trans he.symm))]; exact hg a

def tests : Submodule ℝ J where
  carrier := {u | good u ∧ ∃ φ : X → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ val u =ᵐ[volume] φ}
  zero_mem' := by
    refine ⟨fun a φ _ _ => by simp [val,grad],0,contDiff_const,(by simp [HasCompactSupport]),
      Lp.coeFn_zero ..⟩
  add_mem' := by
    rintro u v ⟨hu,f,hf,hc,he⟩ ⟨hv,g,hg,hd,he'⟩
    exact ⟨hu.add hv,f+g,hf.add hg,hc.add hd,(Lp.coeFn_add ..).trans (he.add he')⟩
  smul_mem' := by
    rintro t u ⟨hu,f,hf,hc,he⟩
    have hs : HasCompactSupport (t • f) := (show HasCompactSupport ((fun _ : X => t) • f)
      from hc.smul_left)
    exact ⟨hu.smul t,t • f, contDiff_const.smul hf,hs,
      (Lp.coeFn_smul ..).trans (he.const_smul t)⟩

lemma closure_good {u : J} (hu : u ∈ tests.topologicalClosure) : good u := by
  obtain ⟨f,hf,hl⟩ := mem_closure_iff_seq_limit.mp (show u ∈ closure (tests : Set J) from hu)
  apply weak.good (u := f) _ (fun n => (hf n).1)
  exact fun w => hl.inner tendsto_const_nhds

lemma max_aux {f g : ℝ → ℝ} {d : ℝ} (h : ∀ t, HasDerivAt f (g t) t)
    (hg : HasDerivAt g d 0) (hm : ∀ t, f t ≤ f 0) : d ≤ 0 := by
  have hmax : IsLocalMax f 0 := Eventually.of_forall hm
  have hd : deriv f = g := funext fun t => (h t).deriv
  have he : deriv (deriv f) 0 = d := by rw [hd,hg.deriv]
  by_contra! hp
  have hmin := isLocalMin_of_deriv_deriv_pos (he.trans_gt hp) hmax.deriv_eq_zero (h 0).continuousAt
  have heq : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [show ∀ᶠ t in 𝓝 0, f 0 ≤ f t from hmin] with t ht using le_antisymm (hm t) ht
  have h0 := heq.deriv.deriv_eq
  simp [he] at h0
  linarith

-- The orthogonal complement of the test graphs consists of distributional
-- solutions of Δu = u. Pair with translates and use the maximum principle.
set_option maxHeartbeats 800000 in
lemma orth_test {u : J} (hu : good u) (ho : ∀ v ∈ tests, ⟪u,v⟫ = 0)
    {φ : X → ℝ} (hp : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    corr (val u) φ 0 ≤ 0 := by
  let F := corr (val u) φ
  let G := fun a => corr (grad u a) φ
  have hF (x : X) := corr_diff (val u) hp hc x
  have hG (a : A) (x : X) := corr_diff (grad u a) hp hc x
  have ho' (x : X) : F x + ∑ a, fderiv ℝ (G a) x (dir a) = 0 := by
    have hx : ContDiff ℝ 1 (fun t => φ (t+x)) := hp.comp (contDiff_id.add contDiff_const)
    have hy : HasCompactSupport (fun t => φ (t+x)) := hc.comp_homeomorph (Homeomorph.addRight x)
    obtain ⟨w,hw,he,hg⟩ := smoothJ hx hy
    have e := ho w ⟨hw,_,hx,hy,he⟩
    rw [PiLp.inner_apply, Fintype.sum_option] at e
    change ⟪val u,val w⟫ + ∑ a, ⟪grad u a, grad w a⟫ = 0 at e
    have ea (a : A) : fderiv ℝ (G a) x (dir a) = ⟪grad u a,grad w a⟫ := by
      rw [(hG a x).2, corr_eq,ip_raw (EventuallyEq.refl _ _) (hg a)]
      simp [pd,fderiv_comp_add_right]
    simp_rw [ea]
    rwa [show F x = ⟪val u,val w⟫ from (corr_eq ..).trans
      (ip_raw (EventuallyEq.refl _ _) he).symm]
  by_contra! hp0
  let ε := F 0 / 12
  have ep : 0 < ε := div_pos hp0 (by norm_num)
  let B := fun x => F x - ε * ‖x‖ ^ 2
  have cf : Continuous F := continuous_iff_continuousAt.mpr fun x => (hF x).1.continuousAt
  have cb : Continuous B := by unfold B; fun_prop
  have hφ : MemLp φ 2 := hp.continuous.memLp_of_hasCompactSupport hc
  let M := ‖val u‖ * ‖hφ.toLp _‖
  have hf (x : X) : F x ≤ M := by
    have k := real_inner_le_norm (shift (-x) (val u)) (hφ.toLp _)
    rw [shift_ip hφ.coeFn_toLp,neg_neg,LinearIsometry.norm_map] at k
    exact k
  obtain ⟨x,hx⟩ := cb.exists_forall_ge' 0 (by
    filter_upwards [(tendsto_norm_cocompact_atTop (E := X)).eventually
      (eventually_ge_atTop (max 1 (M / ε)))] with y hy
    have hy1 := (le_max_left ..).trans hy
    have hy2 := (div_le_iff₀ ep).mp ((le_max_right ..).trans hy)
    change 0 < F 0 at hp0
    simp only [B,norm_zero]
    nlinarith [hf y,mul_le_mul_of_nonneg_left (show ‖y‖ ≤ ‖y‖ ^ 2 by nlinarith) ep.le])
  have h2 (a : A) : -fderiv ℝ (G a) x (dir a) ≤ 2*ε := by
    let v := dir a
    have hv (t : ℝ) : HasDerivAt (fun r : ℝ => x + r • v) v t := by
      simpa using! (((hasDerivAt_id' t).smul_const v).const_add x)
    have df (t : ℝ) : HasDerivAt (fun r : ℝ => F (x + r • v)) (-G a (x + t • v)) t := by
      rw [show -G a (x+t • v) = fderiv ℝ F (x+t • v) v from
        (((hF _).2 v).trans ((hu a).corr hp hc _)).symm]
      exact (hF _).1.hasFDerivAt.comp_hasDerivAt t (hv t)
    have dg : HasDerivAt (fun r : ℝ => G a (x + r • v)) (fderiv ℝ (G a) x v) 0 := by
      simpa only [zero_smul,add_zero] using! (hG a (x + (0:ℝ) • v)).1.hasFDerivAt.comp_hasDerivAt 0 (hv 0)
    have hq := max_aux (f := fun t : ℝ => B (x+t • v))
      (g := fun t : ℝ => -G a (x+t • v) - ε * (2 * ⟪x+t • v,v⟫))
      (fun t => (df t).sub ((hv t).norm_sq.const_mul ε))
      (dg.neg.sub ((((hv 0).inner ℝ (hasDerivAt_const (0:ℝ) v)).const_mul 2).const_mul ε))
      (fun t => by simpa using hx (x+t • v))
    simp only [inner_zero_right,real_inner_self_eq_norm_sq,
      show ‖v‖ = 1 by simp [v,dir]] at hq
    change -fderiv ℝ (G a) x v ≤ _
    linarith
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun a _ => h2 a)
  simp only [Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
    A,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hh
  have h0 := hx 0
  simp [B] at h0
  have e0 : ε * 12 = F 0 := by unfold ε; ring
  linarith [ho' x,mul_nonneg ep.le (sq_nonneg ‖x‖)]

set_option maxHeartbeats 800000 in
lemma dense_test {u : J} (hu : good u) : u ∈ tests.topologicalClosure := by
  let S := tests.topologicalClosure
  have hw := S.starProjection_apply_mem u
  let y := u - S.starProjection u
  have hy : good y := hu.sub (closure_good hw)
  have ho : ∀ v ∈ tests, ⟪y,v⟫ = 0 := fun v hv =>
    S.inner_left_of_mem_orthogonal (tests.le_topologicalClosure hv)
      (Submodule.sub_starProjection_mem_orthogonal u)
  have hz : val y = 0 := by
    apply Lp.ext
    refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 volume).symm
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero ((Lp.memLp _).locallyIntegrable (by simp))
    intro φ hp hc
    have k : ContDiff ℝ 1 φ := hp.of_le (by simp)
    have l := orth_test hy ho k hc
    have r := orth_test hy ho k.neg hc.neg
    simp only [corr_eq,add_zero,mul_neg,integral_neg] at r l
    simpa only [smul_eq_mul,mul_comm (φ _)] using le_antisymm l (neg_nonpos.mp r)
  exact (sub_eq_zero.mp (hy.zeroVal hz)).symm ▸ hw

def sobC := SNormLESNormFDerivOfEqConst ℝ (volume : Measure X) 2

set_option maxHeartbeats 800000 in
lemma sob_test {u : J} (hu : u ∈ tests) :
    eLpNorm (val u) 6 volume ≤ (sobC : ℝ≥0∞) * (3 * ‖u‖ₑ) := by
  obtain ⟨gu,φ,hp,hc,he⟩ := hu
  have hl := eLpNorm_le_eLpNorm_fderiv_of_eq volume hp hc (p := 2) (p' := 6)
    (by norm_num) (by norm_num [X,E3]) (by norm_num [X,E3])
  norm_num only [ENNReal.coe_ofNat,NNReal.coe_ofNat] at hl
  rw [eLpNorm_congr_ae he]
  apply hl.trans
  refine mul_le_mul_right ?_ _
  let F := fun a => fun x => ‖pd φ (dir a) x‖
  have hm (a) : AEStronglyMeasurable (F a) :=
    (pdLp hp hc (dir a)).aestronglyMeasurable.norm
  apply le_trans _ ((eLpNorm_sum_le (s := Finset.univ) (fun a _ => hm a)
    (show 1 ≤ (2:ℝ≥0∞) by norm_num)).trans ?_)
  · refine eLpNorm_mono fun x => ?_
    rw [Finset.sum_apply,Real.norm_of_nonneg (Finset.sum_nonneg (by intros; exact norm_nonneg _))]
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (fun v => ?_)
    have hv : ∑ a, v a • dir a = v := by ext i; simp [dir,Pi.single_apply]
    conv_lhs => rw [← hv,map_sum]
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [map_smul,norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v a) (norm_nonneg _)
  · refine (Finset.sum_le_card_nsmul _ _ ‖u‖ₑ ?_).trans (by simp [A])
    intro a _
    unfold F
    rw [eLpNorm_norm, ← eLpNorm_congr_ae (test_grad gu hp hc he a), ← Lp.enorm_def]
    exact PiLp.enorm_apply_le u (some a)

lemma sob_uniform (B : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ u, good u → ‖u‖ ≤ B → eLpNorm (val u) 6 volume ≤ C := by
  refine ⟨(sobC : ℝ≥0∞) * (3 * ENNReal.ofReal (B+1)),by finiteness,fun u gu hu => ?_⟩
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp
    (show u ∈ closure (tests : Set J) from dense_test gu)
  have ht' : Tendsto (fun n => val (f n)) atTop (𝓝 (val u)) :=
    ((PiLp.continuous_apply 2 _ none).tendsto u).comp ht
  refine eLpNorm_le_of_tendstoInMeasure ?_ (tendstoInMeasure_of_tendsto_Lp ht')
    (fun n => Lp.aestronglyMeasurable _)
  filter_upwards [ht.norm.eventually (gt_mem_nhds (show ‖u‖ < B+1 by linarith))] with n hn
  refine (sob_test (hf n)).trans ?_
  rw [← ofReal_norm]
  gcongr

set_option maxHeartbeats 800000 in
lemma fourth_uniform (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u, good u → ‖u‖ ≤ B →
      ∃ w : L, w =ᵐ[volume] (fun x => val u x ^ 2) ∧ ‖w‖ ≤ C := by
  obtain ⟨D,hD,hd⟩ := sob_uniform B
  let M := ENNReal.ofReal B + D ^ (3 : ℕ)
  have hm : M ≠ ∞ := by unfold M; finiteness
  refine ⟨M.toReal + 1,by positivity,fun u gu hu => ?_⟩
  have he : eLpNorm (fun x => val u x ^ 2) 2 volume ≤ M := by
    have h := (Lp.aestronglyMeasurable (val u)).norm
    have h3 : AEStronglyMeasurable (fun x => ‖val u x‖ ^ 3) := (h.aemeasurable.pow_const _).aestronglyMeasurable
    refine le_trans ?_ ((eLpNorm_add_le h h3 (by norm_num : 1 ≤ (2:ℝ≥0∞))).trans ?_)
    · apply eLpNorm_mono
      intro x
      simp only [Pi.add_apply,norm_pow,Real.norm_of_nonneg (by positivity : 0 ≤ ‖val u x‖ + ‖val u x‖ ^ 3)]
      nlinarith [mul_nonneg (norm_nonneg (val u x)) (sq_nonneg (‖val u x‖ - 1)), sq_nonneg (val u x)]
    · have e := eLpNorm_norm_rpow (p := 2) (μ := volume) (val u) (by norm_num : 0 < (3 : ℝ))
      norm_num [show (3 : ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast, ENNReal.rpow_natCast] at e
      rw [eLpNorm_norm,← Lp.enorm_def, ← ofReal_norm]
      simp only [Real.norm_eq_abs,e]
      exact add_le_add (ENNReal.ofReal_le_ofReal ((PiLp.norm_apply_le u none).trans hu))
        (pow_le_pow_left₀ (by positivity) (hd u gu hu) 3)
  have h2 : MemLp (fun x => val u x ^ 2) 2 :=
    ⟨((Lp.aestronglyMeasurable _).aemeasurable.pow_const _).aestronglyMeasurable, he.trans_lt (lt_top_iff_ne_top.mpr hm)⟩
  exact ⟨h2.toLp _, h2.coeFn_toLp, by
    rw [Lp.norm_def,eLpNorm_congr_ae h2.coeFn_toLp]
    exact (ENNReal.toReal_mono hm he).trans (by linarith)⟩

lemma diff_sq (f : L) (v : X) :
    Integrable (fun x => (f (x+v) - f x)^2) ∧
    (∫ x, (f (x+v) - f x)^2) = ‖shift v f - f‖^2 := by
  have e : (shift v f - f : L) =ᵐ[volume] (fun x => f (x+v)-f x) :=
    by filter_upwards [Lp.coeFn_sub (shift v f) f,shift_ae v f] with x hx hy using hx.trans (congrArg (· - f x) hy)
  exact ⟨((Lp.memLp _).ae_eq e).integrable_sq, (sq_raw e).symm⟩

lemma sq_meas {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (h : AEStronglyMeasurable f μ) : AEStronglyMeasurable (fun x => f x ^ 2) μ :=
  (h.aemeasurable.pow_const _).aestronglyMeasurable

def avg (f : L) (r : ℝ) (x : X) := ∫ y in ball (0:X) r, f (x+y)

def χ (r : ℝ) : L :=
  indicatorConstLp 2 measurableSet_ball measure_ball_lt_top.ne (1 : ℝ) (s := ball (0:X) r)

lemma avg_ip (f : L) (r : ℝ) (x : X) : avg f r x = ⟪shift x f,χ r⟫ := by
  have e : χ r =ᵐ[volume] (ball (0:X) r).indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  rw [ip_raw (shift_ae _ _) e,avg,← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : y ∈ ball (0:X) r <;> simp [h,add_comm]

lemma avg_meas (f : L) (r : ℝ) : AEStronglyMeasurable (avg f r) := by
  have hm : AEStronglyMeasurable (fun p : X × X => f (p.1+p.2)) (volume.prod volume) :=
    (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving (quasiMeasurePreserving_add ..)
  exact (hm.mono_measure (Measure.prod_mono le_rfl
    (Measure.restrict_le_self (s := ball (0:X) r)))).integral_prod_right'

set_option maxHeartbeats 800000 in
lemma avg_sq {u : ℕ → J} (hw : weak u 0) {B : ℝ} (hb : ∀ n, ‖u n‖ ≤ B)
    (r : ℝ) {s : Set X} (hs : volume s ≠ ∞) :
    Tendsto (fun n => ∫ x in s, avg (val (u n)) r x ^ 2) atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using lt_top_iff_ne_top.mpr hs⟩
  rw [← integral_zero X ℝ (μ := volume.restrict s)]
  apply tendsto_integral_of_dominated_convergence (fun _ => (B * ‖χ r‖)^2)
    (fun n => (sq_meas (avg_meas _ _)).restrict) (integrable_const _)
  swap
  · exact ae_of_all _ fun x => by
      have h := (hw.coord none).map (shift x).toContinuousLinearMap (χ r)
      simpa [val,avg_ip] using h.pow 2
  · intro n
    filter_upwards with x
    rw [avg_ip,Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_right (by
        rw [LinearIsometry.norm_map]
        exact (PiLp.norm_apply_le _ _).trans (hb n)) (norm_nonneg _))) _

set_option maxHeartbeats 800000 in
lemma avg_error {u : J} (gu : good u) {B : ℝ} (hu : ‖u‖ ≤ B)
    {r : ℝ} (hr : 0 < r) :
    let b := ball (0:X) r
    let f := val u
    Integrable (fun x => ∫ y in b, (f (x+y)-f x)^2) ∧
    (∫ x, ∫ y in b, (f (x+y)-f x)^2) ≤ volume.real b * (3*r*B)^2 := by
  intro b f
  let μ := volume.restrict b
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have h0 := (Lp.memLp f).integrable_sq.comp_fst μ
  have h1 := (measurePreserving_add_prod volume μ).integrable_comp_of_integrable h0
  have hi : Integrable (fun p : X × X => (f (p.1+p.2)-f p.1)^2) (volume.prod μ) := by
    have hm : AEStronglyMeasurable (fun p : X × X => f (p.1+p.2)) (volume.prod μ) :=
      ((Lp.aestronglyMeasurable f).comp_fst (ν := μ)).comp_quasiMeasurePreserving
        (measurePreserving_add_prod volume μ).quasiMeasurePreserving
    refine ((h1.add h0).const_mul 2).mono' (sq_meas (hm.sub (Lp.aestronglyMeasurable f).comp_fst))
      (ae_of_all _ fun p => ?_)
    change ‖(f (p.1+p.2)-f p.1)^2‖ ≤ 2*(f (p.1+p.2)^2 + f p.1^2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (f (p.1+p.2)+f p.1)]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap hi,← smul_eq_mul,← setIntegral_const]
  apply integral_mono_ae hi.integral_prod_right (integrable_const _)
  filter_upwards [ae_restrict_mem (show MeasurableSet b from measurableSet_ball)] with y hy
  rw [(diff_sq f y).2]
  exact pow_le_pow_left₀ (norm_nonneg _) ((shift_bound gu y).trans
    (mul_le_mul (by gcongr; exact (mem_ball_zero_iff.mp hy).le) hu (norm_nonneg _)
      (by positivity))) _

set_option maxHeartbeats 800000 in
lemma local_aux {s : Set X} (hs : volume s ≠ ∞)
    {u : J} (gu : good u) {B : ℝ} (hu : ‖u‖ ≤ B)
    {r : ℝ} (hr : 0 < r) :
    let c := volume.real (ball (0:X) r)
    let f := val u
    c * (∫ x in s, f x ^ 2) ≤ c * (2 * (3*r*B)^2) +
      (4/c) * (∫ x in s, avg f r x ^ 2) := by
  intro c f
  have hc : 0 < c := ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne
  let b := ball (0:X) r
  have : IsFiniteMeasure (volume.restrict b) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using lt_top_iff_ne_top.mpr hs⟩
  have hi : IntegrableOn (fun x => avg f r x ^ 2) s := by
    refine (integrable_const ((‖f‖ * ‖χ r‖)^2)).mono' (sq_meas (avg_meas _ _)).restrict
      (ae_of_all _ fun x => ?_)
    rw [avg_ip,Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using abs_real_inner_le_norm (shift x f) (χ r)) _
  obtain ⟨h1,h2⟩ := avg_error gu hu hr
  have hh := (setIntegral_le_integral (s := s) h1
    (ae_of_all _ fun x => integral_nonneg fun y => sq_nonneg _)).trans h2
  apply le_trans _ (add_le_add_left (show 2 * (∫ x in s, ∫ y in b, (f (x+y)-f x)^2) ≤
      c*(2*(3*r*B)^2) from by rw [mul_left_comm c]; gcongr) _)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (h1.integrableOn.const_mul _) (hi.const_mul _)]
  apply integral_mono ((Lp.memLp f).integrable_sq.integrableOn.const_mul _)
    ((h1.integrableOn.const_mul _).add (hi.const_mul _))
  intro x
  have hfy : MemLp (fun y => f (x+y)) 2 (volume.restrict b) :=
    ((Lp.memLp f).comp_measurePreserving (measurePreserving_add_left volume x)).restrict _
  have hdiff : IntegrableOn (fun y => (f (x+y)-f x)^2) b :=
    (hfy.sub (memLp_const (f x))).integrable_sq
  have ey : c * f x ^ 2 ≤ (∫ y in b, (f (x+y)-f x)^2) + 2*f x*avg f r x := by
    unfold avg
    change volume.real b * f x ^ 2 ≤ _ + 2*f x*(∫ y in b, f (x+y))
    rw [← smul_eq_mul, ← setIntegral_const,← integral_const_mul, ← integral_add hdiff
      ((hfy.integrable (by norm_num)).const_mul _)]
    apply integral_mono (integrable_const _) (hdiff.add ((hfy.integrable (by norm_num)).const_mul _))
    intro y
    dsimp
    nlinarith [sq_nonneg (f (x+y))]
  change c * f x ^ 2 ≤ 2 * (∫ y in b, (f (x+y)-f x)^2) + 4/c*avg f r x ^ 2
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left ey hc.le,sq_nonneg (c*f x - 2*avg f r x)]

set_option maxHeartbeats 800000 in
lemma local_compact {u : ℕ → J} (hu : ∀ n, good (u n)) (hw : weak u 0)
    {B : ℝ} (hb : ∀ n, ‖u n‖ ≤ B) {s : Set X} (hs : volume s ≠ ∞) :
    Tendsto (fun n => ∫ x in s, val (u n) x ^ 2) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le
    (integral_nonneg fun x => sq_nonneg _),fun a ha => ?_⟩
  have t : Tendsto (fun r : ℝ => 2 * (3*r*B)^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun r : ℝ => 2 * (3*r*B)^2) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  obtain ⟨r,hr,hle⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and (t.eventually (gt_mem_nhds ha))).exists
  let c := volume.real (ball (0:X) r)
  have hr' : 0 < r := hr
  have hc : 0 < c := ENNReal.toReal_pos (measure_ball_pos volume _ hr').ne' measure_ball_lt_top.ne
  have hlim := ((avg_sq hw hb r hs).const_mul (4/c)).const_add (c * (2 * (3*r*B)^2))
  rw [mul_zero,add_zero] at hlim
  have hl : 2 * (3*r*B)^2 < a := hle
  filter_upwards [hlim.eventually (gt_mem_nhds (mul_lt_mul_of_pos_left hl hc))] with n hn
  exact lt_of_mul_lt_mul_left ((local_aux hs (hu n) (hb n) hr').trans_lt hn) hc.le

def W {m : ℕ} (z : Fin m → ℝ) (R : Fin m → X) (x : X) :=
  ∑ k, (2*z k)/dist x (R k)

lemma W_eq {m : ℕ} (z : Fin m → ℝ) (R : Fin m → X) (x : X) :
    W z R x = -(2 * potential z R x) := by
  simp [W,potential,Finset.mul_sum,mul_div_assoc]

lemma cut2 (r : ℝ) (p : X) :
    MemLp ((ball p r).indicator (fun x => (dist x p)⁻¹)) 2 := by
  have hh : MemLp ((ball (0:X) r).indicator (fun x => ‖x‖⁻¹)) 2 := by
    rw [memLp_indicator_iff_restrict measurableSet_ball,
      memLp_two_iff_integrable_sq (by fun_prop)]
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2)
      (by norm_num [X,E3]) (by norm_num [X,E3]) _ (by fun_prop)
    filter_upwards with x
    simp [Real.rpow_neg (norm_nonneg x), inv_pow]
  convert hh.comp_measurePreserving (measurePreserving_add_right volume (-p)) using 1
  ext x
  simp [indicator,mem_ball,dist_eq_norm,sub_eq_add_neg]

structure Well (V : X → ℝ) : Prop where
  meas : Measurable V
  nn : ∀ x, 0 ≤ V x
  cut : ∀ δ > 0, ∃ w : L, ∀ᵐ x, |V x - w x| ≤ δ

set_option maxHeartbeats 800000 in
lemma well {m : ℕ} {z : Fin m → ℝ} (hz : ∀ k, 0 < z k) (R : Fin m → X) :
    Well (W z R) := by
  refine ⟨by unfold W; fun_prop, fun x => Finset.sum_nonneg fun i _ =>
    div_nonneg (by have := hz i; positivity) dist_nonneg,fun δ hd => ?_⟩
  let r := (∑ i, 2*z i)/δ + 1
  have hZ : 0 ≤ ∑ i, 2*z i := Finset.sum_nonneg fun i _ => by have := hz i; positivity
  have hr : 0 < r := by unfold r; positivity
  let w := fun x => ∑ i, (2*z i) * (ball (R i) r).indicator (fun y => (dist y (R i))⁻¹) x
  have hw : MemLp w 2 := memLp_finsetSum _ fun i _ => (cut2 r _).const_mul _
  refine ⟨hw.toLp _,?_⟩
  filter_upwards [hw.coeFn_toLp] with x hx
  rw [hx,W,show w x = _ from rfl,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun i => 2*z i/r) (fun i _ => ?_)).trans ?_)
  · have hi : 0 ≤ 2*z i := by have := hz i; positivity
    by_cases h : x ∈ ball (R i) r
    · rw [indicator_of_mem h,← div_eq_mul_inv,sub_self,abs_zero]
      exact div_nonneg hi hr.le
    rw [indicator_of_notMem h,mul_zero,sub_zero,abs_of_nonneg (div_nonneg hi dist_nonneg)]
    exact div_le_div_of_nonneg_left hi hr (le_of_not_gt h)
  · rw [← Finset.sum_div,div_le_iff₀ hr]
    unfold r
    field_simp
    linarith

def P (V : X → ℝ) (u : J) := ∫ x, V x * val u x ^ 2

lemma Well.int {V} (hV : Well V) {u : J} (hu : good u) :
    Integrable fun x => V x * val u x ^ 2 := by
  obtain ⟨C,_,hC⟩ := fourth_uniform ‖u‖
  obtain ⟨f,hf,_⟩ := hC u hu le_rfl
  obtain ⟨w,hw⟩ := hV.cut 1 one_pos
  refine (((Lp.memLp w).integrable_mul (Lp.memLp f)).abs.add (Lp.memLp (val u)).integrable_sq).mono'
    (hV.meas.aestronglyMeasurable.mul (sq_meas (Lp.aestronglyMeasurable _))) ?_
  filter_upwards [hf,hw] with x hx hy
  simp only [Pi.add_apply,Pi.mul_apply,hx,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (val u x))]
  have hh : |V x| ≤ |w x| + 1 := by linarith [abs_sub_abs_le_abs_sub (V x) (w x)]
  nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (val u x))]

variable {V : X → ℝ}

lemma P_nn (hV : Well V) (u : J) : 0 ≤ P V u :=
  integral_nonneg fun _ => mul_nonneg (hV.nn _) (sq_nonneg _)

lemma P_scale (u : J) (V : X → ℝ) (t : ℝ) : P V (t • u) = t^2 * P V u := by
  unfold P
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul t (val u)] with x hx
  simp only [val,PiLp.smul_apply] at *
  rw [hx,Pi.smul_apply,smul_eq_mul]
  ring

set_option maxHeartbeats 800000 in
lemma Well.small (hV : Well V) (ε : ℝ) (he : 0 < ε) :
    ∃ (s : Set X) (M : ℝ), volume s ≠ ∞ ∧ 0 < M ∧ ∀ u : J, good u →
      P V u ≤ ε * ‖u‖^2 + M * (∫ x in s, val u x ^ 2) := by
  obtain ⟨C,hC,h4⟩ := fourth_uniform 1
  obtain ⟨w,hw⟩ := hV.cut (ε/2) (by positivity)
  obtain ⟨g,⟨φ,hφ,hc,hp⟩,hg⟩ := (Lp.dense_hasCompactSupport_contDiff
    (p := 2) (by simp)).exists_dist_lt w (show 0 < ε/2/C by positivity)
  obtain ⟨m,hm⟩ := hp.continuous.bounded_above_of_compact_support hc
  let M := |m|+1
  let s := tsupport φ
  have hs : MeasurableSet s := (isClosed_tsupport _).measurableSet
  have hM : 0 < M := by unfold M; positivity
  refine ⟨s,M,hc.measure_lt_top.ne,hM,?_⟩
  have hl : ∀ u : J, good u → ‖u‖ ≤ 1 →
      P V u ≤ ε + M * (∫ x in s, val u x ^ 2) := by
    intro u gu hu
    let f := fun x => val u x ^ 2
    have fi : Integrable f := (Lp.memLp _).integrable_sq
    obtain ⟨b,hb,hb'⟩ := h4 u gu hu
    have hb2 : MemLp f 2 := (Lp.memLp b).ae_eq hb
    have k : P V u ≤ ε/2 * ‖val u‖^2 + ⟪w,b⟫ := by
      have wi : Integrable (fun x => w x * val u x ^ 2) := (Lp.memLp w).integrable_mul hb2
      rw [sqL,← integral_const_mul,ip_raw (EventuallyEq.refl _ _) hb,
        ← integral_add ((Lp.memLp (val u)).integrable_sq.const_mul (ε/2)) wi]
      apply integral_mono_ae (hV.int gu) ((fi.const_mul _).add wi)
      filter_upwards [hw] with x hx
      have hle : V x ≤ ε/2 + w x := by linarith [(abs_le.mp hx).2]
      simpa only [add_mul] using! mul_le_mul_of_nonneg_right hle (sq_nonneg (val u x))
    have k' : ⟪w-g,b⟫ ≤ ε/2 := by
      rw [dist_eq_norm] at hg
      exact (real_inner_le_norm ..).trans ((mul_le_mul_of_nonneg_left hb' (norm_nonneg _)).trans
        ((lt_div_iff₀ hC).mp hg).le)
    have k'' : ⟪g,b⟫ ≤ M * ∫ x in s, val u x ^ 2 := by
      rw [ip_raw hφ hb,← integral_indicator hs,← integral_const_mul]
      apply integral_mono (((Lp.memLp g).ae_eq hφ).integrable_mul hb2)
        ((fi.indicator hs).const_mul _)
      intro x
      change φ x * f x ≤ M * s.indicator f x
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx]
        exact mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans ((hm x).trans ((le_abs_self m).trans (by unfold M; linarith))))
          (sq_nonneg _)
      rw [indicator_of_notMem hx,image_eq_zero_of_notMem_tsupport hx,zero_mul,mul_zero]
    rw [inner_sub_left] at k'
    have kv : ‖val u‖ ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le u none).trans hu) 2
    linarith [mul_le_mul_of_nonneg_left kv he.le]
  intro u gu
  rcases eq_or_ne u 0 with rfl|hu
  · simp [P,val]
  have h := norm_pos_iff.mpr hu
  have b := hl _ (gu.smul ‖u‖⁻¹) (by rw [norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ h.ne'])
  have e : (∫ x in s, val (‖u‖⁻¹ • u) x ^ 2) = (‖u‖⁻¹)^2 * (∫ x in s, val u x ^ 2) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul ‖u‖⁻¹ (val u))] with x hx
    exact (congrArg (· ^ 2) hx).trans (mul_pow ..)
  rw [P_scale,e] at b
  field_simp at b
  linarith

lemma Well.coercive (hV : Well V) :
    ∃ M > 0, ∀ u, good u → P V u ≤ (1/2)*‖u‖^2 + M * ‖val u‖^2 := by
  obtain ⟨s,M,_,hp,h⟩ := hV.small (1/2) (by norm_num)
  exact ⟨M,hp,fun u gu => (h u gu).trans (by
    rw [sqL]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (setIntegral_le_integral
      (Lp.memLp (val u)).integrable_sq (ae_of_all _ fun x => sq_nonneg _)) hp.le) _)⟩

lemma Well.compact0 (hV : Well V) {u : ℕ → J} (gu : ∀ n, good (u n))
    (hw : weak u 0) {B : ℝ} (hb : ∀ n, ‖u n‖ ≤ B) : Tendsto (fun n => P V (u n)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le (P_nn hV _),
    fun a ha => ?_⟩
  let ε := a / (B^2+1)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨s,M,hs,hM,hl⟩ := hV.small ε he
  have ht := ((local_compact gu hw hb hs).const_mul M).const_add (ε*B^2)
  rw [mul_zero,add_zero] at ht
  have l : ε*B^2 < a := by unfold ε; field_simp; linarith
  filter_upwards [ht.eventually (gt_mem_nhds l)] with n hn
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb n) 2) he.le
  exact (hl _ (gu n)).trans_lt ((add_le_add_left h _).trans_lt hn)

def weighted (hV : Well V) (u : J) (gu : good u) : L :=
  (show MemLp (fun x => Real.sqrt (V x) * val u x) 2 from by
    apply (memLp_two_iff_integrable_sq
      (hV.meas.sqrt.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))).mpr
    change Integrable fun x => (Real.sqrt (V x) * val u x)^2
    simp only [mul_pow,Real.sq_sqrt (hV.nn _)]
    exact hV.int gu).toLp _

lemma wt_ae (hV : Well V) {u : J} (gu : good u) :
    weighted hV u gu =ᵐ[volume] (fun x => Real.sqrt (V x) * val u x) := MemLp.coeFn_toLp _

lemma wt_sq (hV : Well V) {u : J} (gu : good u) :
    ‖weighted hV u gu‖^2 = P V u := by
  rw [sq_raw (wt_ae hV gu)]
  simp only [P,mul_pow,Real.sq_sqrt (hV.nn _)]

lemma wt_sub (hV : Well V) {u v : J} (gu : good u) (gv : good v) :
    weighted hV (u-v) (gu.sub gv) = weighted hV u gu - weighted hV v gv := by
  apply Lp.ext
  filter_upwards [wt_ae hV (gu.sub gv),wt_ae hV gu,wt_ae hV gv,
    Lp.coeFn_sub (val u) (val v),Lp.coeFn_sub (weighted hV u gu) (weighted hV v gv)]
    with x h1 h2 h3 h4 h5
  simp only [val,PiLp.sub_apply,Pi.sub_apply] at *
  rw [h1,h4,h5,h2,h3,mul_sub]

lemma wt_scale (hV : Well V) {u : J} (gu : good u) (t : ℝ) :
    weighted hV (t • u) (gu.smul t) = t • weighted hV u gu := by
  apply Lp.ext
  filter_upwards [wt_ae hV (gu.smul t),wt_ae hV gu,Lp.coeFn_smul t (val u),
    Lp.coeFn_smul t (weighted hV u gu)] with x h1 h2 h3 h4
  simp only [val,PiLp.smul_apply,Pi.smul_apply,smul_eq_mul] at *
  rw [h1,h3,h4,h2]
  ring

set_option maxHeartbeats 800000 in
lemma Well.compact (hV : Well V) {u : ℕ → J} (gu : ∀ n, good (u n))
    {v : J} (hw : weak u v) {B : ℝ} (hb : ∀ n, ‖u n‖ ≤ B) :
    Tendsto (fun n => P V (u n)) atTop (𝓝 (P V v)) := by
  have gv := hw.good gu
  have hw' : weak (fun n => u n - v) 0 := fun w => by
    simpa only [inner_sub_left,inner_zero_left,sub_self] using
      (hw w).sub (tendsto_const_nhds (x := ⟪v,w⟫))
  have hp := hV.compact0 (fun n => (gu n).sub gv) hw' (B := B + ‖v‖)
    (fun n => (norm_sub_le _ _).trans (add_le_add_left (hb n) _))
  have ht : Tendsto (fun n => weighted hV (u n) (gu n)) atTop (𝓝 (weighted hV v gv)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have he (n) : P V (u n - v) = ‖weighted hV (u n) (gu n) - weighted hV v gv‖ ^ 2 := by
      rw [← wt_sq hV ((gu n).sub gv),wt_sub]
    simp_rw [he] at hp
    simpa using hp.sqrt
  simpa only [wt_sq] using ht.norm.pow 2

def Q (V : X → ℝ) (u : J) := ‖u‖^2 - ‖val u‖^2 - P V u

lemma Q_scale (V : X → ℝ) (t : ℝ) (u : J) : Q V (t • u) = t^2 * Q V u := by
  simp only [Q,val,PiLp.smul_apply,P_scale,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

lemma lowerQ (hV : Well V) : ∃ M > 0, ∀ u, good u →
    (1/2)*‖u‖^2 - M * ‖val u‖^2 ≤ Q V u := by
  obtain ⟨M,hM,h⟩ := hV.coercive
  exact ⟨M+1,by linarith,fun u gu => by unfold Q; linarith [h u gu]⟩

lemma weak.mass {u : ℕ → J} {v : J} (hw : weak u v) (hu : ∀ n, ‖val (u n)‖ ≤ 1) :
    ‖val v‖ ≤ 1 := by
  have h : ⟪val v,val v⟫ ≤ ‖val v‖ := le_of_tendsto (hw.coord none (val v))
    (Eventually.of_forall fun n => (real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hu n)))
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith

set_option maxHeartbeats 800000 in
lemma weak.lower (hV : Well V) {u : ℕ → J} (gu : ∀ n, KS.good (u n))
    {v : J} (hw : weak u v) {B : ℝ} (hb : ∀ n, ‖u n‖ ≤ B) {a : ℝ}
    (ha : Tendsto (fun n => Q V (u n)) atTop (𝓝 a)) : Q V v ≤ a := by
  have h := (ha.add (hV.compact gu hw hb)).sub
    (((hw v).sub (hw.coord none (val v))).const_mul 2)
  have k : -(‖v‖^2 - ‖val v‖^2) ≤ _ := ge_of_tendsto h (Eventually.of_forall fun n => by
    have hh := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr (PiLp.norm_apply_le (u n - v) none)
    change ‖val (u n) - val v‖^2 ≤ ‖u n-v‖^2 at hh
    rw [norm_sub_sq_real,norm_sub_sq_real] at hh
    change _ ≤ Q V (u n) + P V (u n) - 2 * (⟪u n,v⟫ - ⟪val (u n),val v⟫)
    unfold Q
    linarith)
  change _ ≤ a + P V v - 2 * (⟪v,v⟫ - ⟪val v,val v⟫) at k
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at k
  unfold Q
  linarith

abbrev Constraints := List L
def free (s : Constraints) (u : J) := ∀ w ∈ s, ⟪val u,w⟫ = 0

lemma free.smul {u : J} {s} (hu : free s u) (t : ℝ) : free s (t • u) := by
  intro w hw
  change ⟪t • val u,w⟫ = 0
  rw [real_inner_smul_left,hu w hw,mul_zero]

lemma free.sub {u v : J} {s} (hu : free s u) (hv : free s v) : free s (u-v) := by
  intro w hw
  change ⟪val u-val v,w⟫ = 0
  rw [inner_sub_left,hu w hw,hv w hw,sub_zero]

lemma weak.free {u : ℕ → J} {v : J} (hw : weak u v) {s} (hf : ∀ n, KS.free s (u n)) :
    KS.free s v := by
  intro w h
  exact tendsto_nhds_unique (hw.coord none w) (tendsto_const_nhds.congr fun n => (hf n w h).symm)

def Low (V : X → ℝ) (s : Constraints) (e : J) :=
  good e ∧ free s e ∧ ‖val e‖ = 1 ∧ Q V e < 0 ∧
  ∀ u, good u → free s u → Q V e * ‖val u‖ ^ 2 ≤ Q V u

set_option maxHeartbeats 800000 in
theorem attain (hV : Well V) (s : Constraints)
    (h : ∃ u, good u ∧ free s u ∧ Q V u < 0) : ∃ e, Low V s e := by
  let S : Set ℝ := {x | ∃ u, good u ∧ free s u ∧ ‖val u‖ ≤ 1 ∧ Q V u = x}
  have hnorm (u : J) (gu : good u) (fu : free s u) (nu : val u ≠ 0) :
      (‖val u‖⁻¹)^2 * Q V u ∈ S := by
    have hn := norm_pos_iff.mpr nu
    refine ⟨_,gu.smul ‖val u‖⁻¹,fu.smul _,?_,Q_scale ..⟩
    change ‖‖val u‖⁻¹ • val u‖ ≤ 1
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
  obtain ⟨w,gw,fw,qw⟩ := h
  have wn : val w ≠ 0 := by
    intro hw
    rw [gw.zeroVal hw] at qw
    simp [Q,val,P] at qw
  obtain ⟨M,hM,hlo⟩ := lowerQ hV
  have hb : BddBelow S := by
    use -M
    rintro _ ⟨u,gu,_,hu,rfl⟩
    have hu' : ‖val u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (val u)]
    nlinarith [hlo u gu, mul_le_mul_of_nonneg_left hu' hM.le,sq_nonneg ‖u‖]
  have neg : sInf S < 0 := (csInf_le hb (hnorm w gw fw wn)).trans_lt
    (mul_neg_of_pos_of_neg (by have := norm_pos_iff.mpr wn; positivity) qw)
  obtain ⟨a,ha,ht,hm⟩ := exists_seq_tendsto_sInf ⟨_,hnorm w gw fw wn⟩ hb
  choose u gu fu nu qu using hm
  have hu (n) : ‖u n‖ ≤ Real.sqrt (2*(a 0 + M)) := by
    apply Real.le_sqrt_of_sq_le
    have hn : ‖val (u n)‖ ^ 2 ≤ 1 := by nlinarith [nu n,norm_nonneg (val (u n))]
    nlinarith [hlo _ (gu n),qu n,ha (Nat.zero_le n),mul_le_mul_of_nonneg_left hn hM.le]
  obtain ⟨v,_,j,hj,hw⟩ := weak_subseq hu
  have gv := hw.good fun n => gu (j n)
  have fv := hw.free fun n => fu (j n)
  have nv := hw.mass fun n => nu (j n)
  have hv := weak.lower hV (fun n => gu (j n)) hw (fun n => hu (j n))
    ((ht.comp hj.tendsto_atTop).congr fun n => (qu (j n)).symm)
  have eq := le_antisymm hv (csInf_le hb (show Q V v ∈ S from ⟨v,gv,fv,nv,rfl⟩))
  have lb (u) (g : good u) (f : free s u) : Q V v * ‖val u‖ ^ 2 ≤ Q V u := by
    by_cases h : val u = 0
    · rw [g.zeroVal h]
      simp [Q,P,val]
    have hn := norm_pos_iff.mpr h
    have k := csInf_le hb (hnorm u g f h)
    rw [eq]
    field_simp at k
    exact k
  have hneg := eq.trans_lt neg
  have h1 : ‖val v‖ = 1 := by
    have h2 := le_of_mul_le_mul_left (a := -Q V v) (b := 1) (c := ‖val v‖ ^ 2)
      (by linarith [lb _ gv fv]) (by linarith)
    nlinarith [norm_nonneg (val v)]
  exact ⟨v,gv,fv,h1,hneg,lb⟩

def D (V : X → ℝ) (l : ℝ) (u : J) := Q V u - l * ‖val u‖^2

lemma D_expand (hV : Well V) {u v : J} (gu : good u) (gv : good v) (l t : ℝ) :
    D V l (u - t • v) = D V l u + t^2 * D V l v - 2*t *
      (⟪u,v⟫ - (1+l)*⟪val u,val v⟫ - ⟪weighted hV u gu,weighted hV v gv⟫) := by
  unfold D Q
  rw [← wt_sq hV (gu.sub (gv.smul t)), wt_sub hV gu (gv.smul t),wt_scale hV gv, ← wt_sq hV gu,← wt_sq hV gv]
  simp only [val,PiLp.sub_apply,PiLp.smul_apply,norm_sub_sq_real,real_inner_smul_right,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

lemma quad_zero (a b : ℝ) (ha : 0 ≤ a) (h : ∀ t : ℝ, 0 ≤ t^2*a - 2*t*b) : b = 0 := by
  by_contra hn
  have hx := h (b/(a+1))
  field_simp at hx
  nlinarith [sq_pos_of_ne_zero hn,mul_nonneg ha (sq_nonneg b)]

lemma Low.split (hV : Well V) {s : Constraints} {e : J} (he : Low V s e)
    {u : J} (gu : good u) (fu : free s u) (t : ℝ) :
    D V (Q V e) (u - t • e) = D V (Q V e) u := by
  obtain ⟨ge,fe,ne,_,hl⟩ := he
  have he0 : D V (Q V e) e = 0 := by simp [D,ne]
  have h := quad_zero (D V (Q V e) u)
    (⟪e,u⟫ - (1+Q V e)*⟪val e,val u⟫ - ⟪weighted hV e ge,weighted hV u gu⟫)
    (sub_nonneg.mpr (hl _ gu fu)) (fun r => by
      have k : 0 ≤ D V (Q V e) (e - r • u) :=
        sub_nonneg.mpr (hl _ (ge.sub (gu.smul r)) (fe.sub (fu.smul r)))
      rwa [D_expand hV ge gu,he0,zero_add] at k)
  rw [D_expand hV gu ge,he0,real_inner_comm e,real_inner_comm (val e),
    real_inner_comm (weighted hV e ge),h]
  ring

set_option maxHeartbeats 800000 in
lemma low_proj (hV : Well V) {s} {e} (he : Low V s e)
    {u : J} (gu : good u) (fu : free s u) :
    let a := ⟪val u,val e⟫
    let v := u - a • e
    free (val e :: s) v ∧ ‖val v‖^2 = ‖val u‖^2 - a^2 ∧ Q V v = Q V u - Q V e * a^2 := by
  intro a v
  have ne := he.2.2.1
  have h : ‖val v‖^2 = ‖val u‖^2 - a^2 := by
    change ‖val u-a • val e‖^2 = _
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,ne,mul_one,Real.norm_eq_abs,sq_abs]
    unfold a
    ring
  refine ⟨?_,h,?_⟩
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · change ⟪val u - a • val e, val e⟫ = 0
      rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,ne]
      unfold a
      ring
    exact fu.sub (he.2.1.smul a) w hw
  · have k : D V (Q V e) v = _ := he.split hV gu fu a
    rw [D,D,h] at k
    linarith

def Trials (V : X → ℝ) := ∀ s : Constraints, ∃ u, good u ∧ free s u ∧ Q V u < 0

structure Filled (V : X → ℝ) (s : Constraints) (n : ℕ) (f : Fin n → J) (b : ℝ) : Prop where
  reg : ∀ i, good (f i)
  orth : ∀ i, free s (f i)
  on : ∀ i j, ⟪val (f i),val (f j)⟫ = if i = j then 1 else 0
  neg : b < 0
  le : ∀ i, Q V (f i) ≤ b
  lower : ∀ u, good u → free s u →
    b * ‖val u‖^2 ≤ Q V u + ∑ i, (b - Q V (f i)) * ⟪val u,val (f i)⟫^2

set_option maxHeartbeats 800000 in
lemma fill_add (hV : Well V) {s} {e : J} (he : Low V s e)
    {n} {f : Fin n → J} {b} (hf : Filled V (val e :: s) n f b)
    (hle : Q V e ≤ b) : Filled V s (n+1) (Fin.cons e f) b := by
  have ge := he.1
  have fe := he.2.1
  have hx (i) : ⟪val (f i),val e⟫ = 0 := hf.orth i _ (by simp)
  refine ⟨?_,?_,?_,hf.neg,?_,?_⟩
  · intro i; cases i using Fin.cases
    · exact ge
    exact hf.reg _
  · intro i; cases i using Fin.cases
    · exact fe
    exact fun w hw => hf.orth _ w (List.mem_cons_of_mem _ hw)
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [he.2.2.1,hx,show ∀ i, ⟪val e,val (f i)⟫ = 0 from fun i => (real_inner_comm _ _).trans (hx i),Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero _),hf.on]
  · intro i; cases i using Fin.cases
    · exact hle
    exact hf.le _
  · intro u gu fu
    let a := ⟪val u,val e⟫
    let v := u - a • e
    obtain ⟨fv,nv,qv⟩ := low_proj hV he gu fu
    have hl := hf.lower v (gu.sub (ge.smul a)) fv
    have hi (i) : ⟪val v,val (f i)⟫ = ⟪val u,val (f i)⟫ := by
      change ⟪val u - a • val e,val (f i)⟫ = _
      rw [inner_sub_left,real_inner_smul_left,real_inner_comm (val (f i)) (val e),hx,mul_zero,sub_zero]
    simp_rw [hi] at hl
    change ‖val v‖^2 = _ at nv
    change Q V v = _ at qv
    rw [nv,qv] at hl
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    linarith

set_option maxHeartbeats 800000 in
lemma fill (hV : Well V) (ht : Trials V) (n : ℕ) (s : Constraints) :
    ∃ f b, Filled V s n f b ∧ ∃ e, Low V s e ∧ Q V e ≤ b := by
  induction n generalizing s with
  | zero =>
    obtain ⟨e,he⟩ := attain hV s (ht s)
    refine ⟨Fin.elim0,Q V e,⟨by intro i; exact i.elim0,by intro i; exact i.elim0,by intro i; exact i.elim0,he.2.2.2.1,by intro i; exact i.elim0,?_⟩,e,he,le_rfl⟩
    intro u gu fu
    simpa using he.2.2.2.2 u gu fu
  | succ n ih =>
    obtain ⟨e,he⟩ := attain hV s (ht s)
    obtain ⟨f,b,hf,w,hw,hl⟩ := ih (val e :: s)
    have hle : Q V e ≤ b := by
      have k := he.2.2.2.2 w hw.1 (fun y hy => hw.2.1 y (List.mem_cons_of_mem _ hy))
      simpa [hw.2.2.1] using k.trans hl
    exact ⟨_,b,fill_add hV he hf hle,e,he,hle⟩

def away (r : ℝ) (u : J) := ∀ᵐ x, ‖x‖ < r → ∀ i, u i x = 0

lemma test_support {u : J} (gu : good u) {φ : X → ℝ} (hp : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (he : val u =ᵐ[volume] φ) :
    ∀ᵐ x, x ∉ tsupport φ → ∀ i, u i x = 0 := by
  filter_upwards [he, ae_all_iff.mpr (test_grad gu hp hc he)] with x hx hy hx' i
  cases i with
  | none => exact hx.trans (image_eq_zero_of_notMem_tsupport hx')
  | some a =>
    refine (hy a).trans (image_eq_zero_of_notMem_tsupport ?_)
    exact fun h => hx' (tsupport_fderiv_apply_subset ℝ (dir a) h)

set_option maxHeartbeats 800000 in
lemma disjoint_Q (hV : Well V) {u v : J} (gu : good u) (gv : good v)
    (h : ∀ᵐ x, (∀ i, u i x = 0) ∨ (∀ i, v i x = 0)) (t : ℝ) :
    Q V (u - t • v) = Q V u + t^2 * Q V v := by
  have hi (i) : ⟪u i,v i⟫ = 0 := by
    rw [ip]
    apply integral_eq_zero_of_ae
    filter_upwards [h] with x hx
    rcases hx with hx | hx <;> simp [hx]
  have hw : ⟪weighted hV u gu,weighted hV v gv⟫ = 0 := by
    rw [ip_raw (wt_ae hV gu) (wt_ae hV gv)]
    apply integral_eq_zero_of_ae
    filter_upwards [h] with x hx
    rcases hx with hx | hx <;> simp [val,hx]
  simpa only [D,PiLp.inner_apply,val,hi,hw,Finset.sum_const_zero,mul_zero,sub_zero,zero_mul] using
    D_expand hV gu gv 0 t

set_option maxHeartbeats 800000 in
lemma trials_of_far (hV : Well V)
    (h : ∀ r : ℝ, ∃ u ∈ tests, away r u ∧ Q V u < 0) : Trials V := by
  have he (s : Constraints) (r : ℝ) : ∃ u ∈ tests, free s u ∧ away r u ∧ Q V u < 0 := by
    induction s generalizing r with
    | nil =>
      obtain ⟨u,gu,hu,qu⟩ := h r
      exact ⟨u,gu,by simp [free],hu,qu⟩
    | cons a s ih =>
      obtain ⟨v,hv,fv,av,qv⟩ := ih r
      by_cases ha : ⟪val v,a⟫ = 0
      · exact ⟨v,hv,fun w hw => (List.mem_cons.mp hw).elim (by rintro rfl; exact ha) (fv w),av,qv⟩
      obtain ⟨φ,hp,hc,hφ⟩ := hv.2
      obtain ⟨R,_,hr⟩ := hc.isBounded.exists_pos_norm_lt
      obtain ⟨u,hu,fu,au,qu⟩ := ih (max R r)
      let t := ⟪val u,a⟫ / ⟪val v,a⟫
      refine ⟨u - t • v,tests.sub_mem hu (tests.smul_mem _ hv),?_,?_,?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · change ⟪val u-t • val v,_⟫ = 0
          rw [inner_sub_left,real_inner_smul_left]; exact sub_eq_zero.mpr (div_mul_cancel₀ _ ha).symm
        exact fu.sub (fv.smul t) w hw
      · have hl (i) : (u - t • v) i =ᵐ[volume] (fun x => u i x - t * v i x) :=
          (Lp.coeFn_sub (u i) (t • v i)).trans
            (EventuallyEq.sub (EventuallyEq.refl _ _) (Lp.coeFn_smul ..))
        filter_upwards [au,av,ae_all_iff.mpr hl] with x hx hy he' hx' i
        rw [he' i,hx (hx'.trans_le (le_max_right _ _)) i,hy hx' i,mul_zero,sub_zero]
      · have hd : ∀ᵐ x, (∀ i, u i x = 0) ∨ (∀ i, v i x = 0) := by
          filter_upwards [au,test_support hv.1 hp hc hφ] with x hx hy
          by_cases b : x ∈ tsupport φ
          · exact Or.inl (hx ((hr x b).trans_le (le_max_left ..)))
          exact Or.inr (hy b)
        rw [disjoint_Q hV hu.1 hv.1 hd]
        exact add_neg_of_neg_of_nonpos qu (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) qv.le)
  intro s
  obtain ⟨u,hu,fu,_,q⟩ := he s 0
  exact ⟨u,hu.1,fu,q⟩

set_option maxHeartbeats 800000 in
lemma dilation {φ : X → ℝ} (hp : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    {t : ℝ} (ht : 0 < t) :
    let ψ := fun x : X => φ (t⁻¹ • x)
    ∃ u ∈ tests, val u =ᵐ[volume] ψ ∧
      ‖val u‖^2 = t^3 * (∫ x, φ x ^ 2) ∧
      (∑ a, ‖grad u a‖^2) = t * ∑ a, ∫ x, pd φ (dir a) x ^ 2 := by
  intro ψ
  have hψ : ContDiff ℝ 1 ψ := hp.comp (contDiff_id.const_smul t⁻¹)
  have cs : HasCompactSupport ψ := hc.comp_smul (inv_ne_zero ht.ne')
  obtain ⟨u,gu,hu,gh⟩ := smoothJ hψ cs
  refine ⟨u,⟨gu,ψ,hψ,cs,hu⟩,hu,?_,?_⟩
  · rw [sq_raw hu]
    simpa [X,E3,smul_eq_mul] using
      Measure.integral_comp_inv_smul_of_nonneg volume (fun x => φ x ^ 2) ht.le
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [sq_raw (gh a)]
  have he (x : X) : pd ψ (dir a) x ^ 2 = (t⁻¹)^2 * pd φ (dir a) (t⁻¹ • x) ^ 2 := by
    simp only [pd,ψ,fderiv_comp_smul,smul_apply,smul_eq_mul,mul_pow]
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x => pd φ (dir a) x ^ 2) ht.le,smul_eq_mul]
  simp [X,E3]
  field_simp

set_option maxHeartbeats 800000 in
lemma far_trials {m : ℕ} {z : Fin m → ℝ} (hz : ∀ k, 0 < z k) (R : Fin m → X)
    (i : Fin m) : Trials (W z R) := by
  apply trials_of_far (well hz R)
  intro r
  let c := (3:ℝ) • dir 0
  have nc : ‖c‖ = 3 := by simp [c,norm_smul,dir]
  let φ : ContDiffBump c := ⟨1,2,one_pos,by norm_num⟩
  have hp : ContDiff ℝ 1 (φ : X → ℝ) := φ.contDiff (n := 1)
  let M := ∫ x, φ x ^ 2
  let H := ∑ a, ∫ x, pd φ (dir a) x ^ 2
  have hp2 : MemLp (φ : X → ℝ) 2 := hp.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have hm : 0 < M := integral_pos_of_integrable_nonneg_nonzero (x := c) (hp.continuous.pow 2)
    hp2.integrable_sq (fun _ => sq_nonneg _) (by
      rw [φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)]; norm_num)
  have hi := hz i
  obtain ⟨t,ht,ht1,ht2,ht3⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_gt_atTop r).and ((eventually_gt_atTop ‖R i‖).and
    (eventually_gt_atTop (4*H/(z i*M)))))).exists
  let ψ := fun x : X => φ (t⁻¹ • x)
  have hψ : ContDiff ℝ 1 ψ := hp.comp (contDiff_id.const_smul t⁻¹)
  have cs : HasCompactSupport ψ := φ.hasCompactSupport.comp_smul (inv_ne_zero ht.ne')
  obtain ⟨u,gu,hu,nu,du⟩ := dilation hp φ.hasCompactSupport ht
  have shell : tsupport ψ ⊆ {x | t ≤ ‖x‖ ∧ ‖x‖ ≤ 5*t} := by
    refine closure_minimal ?_ ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    intro x hx
    have hy : t⁻¹ • x ∈ Function.support (φ : X → ℝ) := hx
    rw [φ.support_eq,mem_ball,dist_eq_norm] at hy
    change ‖t⁻¹ • x - c‖ < 2 at hy
    have h1 := norm_sub_norm_le (t⁻¹ • x) c
    have h2 := norm_sub_norm_le c (t⁻¹ • x)
    rw [norm_sub_rev c, nc,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos ht] at h2
    rw [nc,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos ht] at h1
    exact ⟨by have := (le_inv_mul_iff₀ ht).mp (show 1 ≤ t⁻¹*‖x‖ by linarith); linarith,
      by have := (inv_mul_le_iff₀ ht).mp (show t⁻¹*‖x‖ ≤ 5 by linarith); linarith⟩
  refine ⟨u,gu,?_,?_⟩
  · filter_upwards [test_support gu.1 hψ cs hu] with x hx hx'
    exact hx (fun hh => (shell hh).1.not_gt (hx'.trans ht1))
  have lb : z i/(4*t) * ‖val u‖^2 ≤ P (W z R) u := by
    rw [sqL,← integral_const_mul]
    apply integral_mono_ae ((Lp.memLp (val u)).integrable_sq.const_mul _) ((well hz R).int gu.1)
    filter_upwards [hu] with x hx
    by_cases h : x ∈ tsupport ψ
    · have h1 := (shell h).1
      have h2 := (shell h).2
      have h3 : 0 < dist x (R i) := by
        rw [dist_eq_norm]
        linarith [norm_sub_norm_le x (R i)]
      have h4 : dist x (R i) ≤ 6*t := by rw [dist_eq_norm]; linarith [norm_sub_le x (R i)]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (Finset.single_le_sum
        (f := fun j => (2*z j)/dist x (R j)) (fun j _ => div_nonneg
          (by have := hz j; positivity) dist_nonneg) (Finset.mem_univ i))) (sq_nonneg _)
      rw [div_le_div_iff₀ (by positivity) h3]
      nlinarith [mul_le_mul_of_nonneg_left h4 hi.le]
    have hh : ψ x = 0 := image_eq_zero_of_notMem_tsupport h
    change φ (t⁻¹ • x) = 0 at hh
    simp [hx,hh]
  rw [Q,sqJ,du]
  change _ + t * H - _ - _ < 0
  rw [nu] at lb
  change z i / (4*t) * (t^3 * M) ≤ _ at lb
  have h4 := (div_lt_iff₀ (mul_pos hi hm)).mp ht3
  have hl : t*H < z i / (4*t) * (t^3 * M) := by
    field_simp
    linarith
  linarith

lemma ae_shift {f g : X → ℝ} (h : f =ᵐ[volume] g) (v : X) :
    ∀ᵐ x, f (x+v) = g (x+v) :=
  (measurePreserving_add_right volume v).quasiMeasurePreserving.ae h

set_option maxHeartbeats 800000 in
lemma absJ {u : J} (gu : good u) (V : X → ℝ) :
    ∃ v, good v ∧ val v =ᵐ[volume] (fun x => |val u x|) ∧
      ‖val v‖ = ‖val u‖ ∧ Q V v ≤ Q V u := by
  let f : L := (Lp.memLp (val u)).norm.toLp _
  have he : f =ᵐ[volume] (fun x => |val u x|) := (Lp.memLp (val u)).norm.coeFn_toLp
  have hb (a : A) (t : ℝ) : ‖shift (t • dir a) f - f‖ ≤ |t| * ‖grad u a‖ := by
    apply le_trans _ ((gu a).bound t)
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← (diff_sq ..).2, ← (diff_sq ..).2]
    apply integral_mono_ae (diff_sq ..).1 (diff_sq ..).1
    filter_upwards [he,ae_shift he (t • dir a)] with x hx hy
    rw [hx,hy]
    exact sq_le_sq.mpr (abs_abs_sub_abs_le _ _)
  obtain ⟨v,gv,hv,hg⟩ := mkJ hb
  have ev : val v =ᵐ[volume] (fun x => |val u x|) := hv.symm ▸ he
  have hs : ∀ᵐ x, val v x ^ 2 = val u x ^ 2 := by
    filter_upwards [ev] with x hx; rw [hx,sq_abs]
  have eq : ‖val v‖ = ‖val u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [sqL,sqL]
    exact integral_congr_ae hs
  refine ⟨v,gv,ev,eq,?_⟩
  have ep : P V v = P V u := integral_congr_ae (by
    filter_upwards [hs] with x hx; rw [hx])
  rw [Q,Q,ep,sqJ,sqJ,eq]
  gcongr with a
  exact hg a

lemma first_abs {e : J} (he : Low V [] e) :
    ∃ v, Low V [] v ∧ ∀ᵐ x, 0 ≤ val v x := by
  obtain ⟨v,hv,h,n,q⟩ := absJ he.1 V
  have hv' : ‖val v‖ = 1 := n.trans he.2.2.1
  have eq : Q V e = Q V v := le_antisymm
    (by simpa [hv'] using he.2.2.2.2 v hv (by simp [free])) q
  refine ⟨v,⟨hv,by simp [free],hv',eq ▸ he.2.2.2.1,?_⟩,?_⟩
  · rw [← eq]; exact he.2.2.2.2
  · filter_upwards [h] with x hx; rw [hx]; exact abs_nonneg _

set_option maxHeartbeats 800000 in
lemma weak_ae_limit {u : ℕ → J} {v : J} (hw : weak u v) {f : X → ℝ}
    (hf : MemLp f 2) (ht : ∀ᵐ x, Tendsto (fun n => val (u n) x) atTop (𝓝 (f x)))
    {g : X → ℝ} (hg : MemLp g 2) (hb : ∀ n, ∀ᵐ x, |val (u n) x| ≤ g x) :
    val v =ᵐ[volume] f := by
  have hi (w : L) : ⟪val v,w⟫ = ⟪hf.toLp _,w⟫ := by
    rw [ip_raw hf.coeFn_toLp (EventuallyEq.refl _ _)]
    apply tendsto_nhds_unique (hw.coord none w)
    simp_rw [ip]
    refine tendsto_integral_of_dominated_convergence (fun x => g x * ‖w x‖)
      (fun n => ((Lp.memLp _).integrable_mul (Lp.memLp w)).aestronglyMeasurable)
      (hg.integrable_mul (Lp.memLp w).norm) (fun n => ?_) ?_
    · filter_upwards [hb n] with x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    · filter_upwards [ht] with x hx using hx.mul_const _
  have eq : val v = hf.toLp _ := by
    apply sub_eq_zero.mp
    rw [← inner_self_eq_zero (𝕜 := ℝ),inner_sub_left,hi,sub_self]
  rw [eq]
  exact hf.coeFn_toLp

lemma sub_ae (u v : J) (t : ℝ) :
    val (u - t • v) =ᵐ[volume] (fun x => val u x - t * val v x) := by
  filter_upwards [Lp.coeFn_sub (val u) (t • val v),Lp.coeFn_smul t (val v)] with x hx hy
  exact hx.trans (congrArg (val u x - ·) hy)

def flipAt (e : J) (x : X) : ℝ := if val e x = 0 then 1 else -1

lemma flip_meas (e : J) : Measurable (flipAt e) := by
  unfold flipAt
  exact Measurable.ite (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable measurable_const)
    measurable_const measurable_const

set_option maxHeartbeats 800000 in
lemma flip_good (hV : Well V) {e : J} (he : Low V [] e) (hn : ∀ᵐ x, 0 ≤ val e x)
    {p : J} (gp : good p) (hp : ∀ᵐ x, 0 ≤ val p x) :
    ∃ v, good v ∧ val v =ᵐ[volume] (fun x => flipAt e x * val p x) := by
  let f := fun n : ℕ => p - (n:ℝ) • e
  have gf (n) : good (f n) := gp.sub (he.1.smul _)
  choose u gu hu nu qu using fun n => absJ (gf n) V
  let w := fun n : ℕ => u n - (n:ℝ) • e
  have gw (n) : good (w n) := (gu n).sub (he.1.smul _)
  have eq (n) : val (w n) =ᵐ[volume] (fun x => |val p x - (n:ℝ)*val e x| - (n:ℝ)*val e x) := by
    filter_upwards [sub_ae (u n) e (n:ℝ),hu n,sub_ae p e (n:ℝ)] with x h1 h2 h3
    exact h1.trans (by rw [h2,show val (f n) x = _ from h3])
  have hb (n) : ∀ᵐ x, |val (w n) x| ≤ ‖val p x‖ := by
    filter_upwards [eq n,hn] with x hx hy
    rw [hx]
    simpa only [abs_neg,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hy),sub_neg_eq_add,
      sub_add_cancel,Real.norm_eq_abs] using
      abs_abs_sub_abs_le (val p x - (n:ℝ)*val e x) (-((n:ℝ)*val e x))
  obtain ⟨M,hM,hm⟩ := lowerQ hV
  have bound (n) : ‖w n‖ ≤ Real.sqrt (2*(D V (Q V e) p + M*‖val p‖^2)) := by
    have h1 : ‖val (w n)‖^2 ≤ ‖val p‖^2 := by
      rw [sqL,sqL]
      exact integral_mono_ae (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq
        ((hb n).mono fun x hx => sq_le_sq.mpr hx)
    have h2 : D V (Q V e) (w n) ≤ D V (Q V e) p := by
      rw [he.split hV (gu n) (by simp [free]),← he.split hV gp (by simp [free]) (n:ℝ)]
      change D _ _ (u n) ≤ D _ _ (f n)
      rw [D,D,nu]
      linarith [qu n]
    have h3 : Q V (w n) ≤ D V (Q V e) (w n) := by
      unfold D; linarith [mul_nonpos_of_nonpos_of_nonneg he.2.2.2.1.le (sq_nonneg ‖val (w n)‖)]
    apply Real.le_sqrt_of_sq_le
    linarith [hm _ (gw n),mul_le_mul_of_nonneg_left h1 hM.le]
  obtain ⟨v,_,j,hj,hw⟩ := weak_subseq bound
  refine ⟨v,hw.good (fun n => gw _),weak_ae_limit hw ?_ ?_ (Lp.memLp (val p)).norm (fun n => hb _)⟩
  · refine (Lp.memLp (val p)).norm.mono' ((flip_meas e).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable _)) (ae_of_all _ fun x => ?_)
    unfold flipAt
    split <;> simp
  · filter_upwards [ae_all_iff.mpr eq,hn,hp] with x hx hy hz
    apply tendsto_const_nhds.congr'
    by_cases h : val e x = 0
    · exact Eventually.of_forall fun n => by
        change _ = val (w (j n)) x
        simp [hx,flipAt,h,abs_of_nonneg hz]
    have h' := lt_of_le_of_ne hy (Ne.symm h)
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hj.tendsto_atTop).eventually
      (eventually_ge_atTop (val p x / val e x))] with n hn'
    change _ = val (w (j n)) x
    change val p x / val e x ≤ (j n : ℝ) at hn'
    rw [hx,flipAt,if_neg h,abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ h').mp hn'))]
    ring

def mark (e : J) (x : X) : ℝ := if val e x = 0 then 0 else 1

set_option maxHeartbeats 800000 in
lemma mark_wd (hV : Well V) {e : J} (he : Low V [] e) (hn : ∀ᵐ x, 0 ≤ val e x)
    {f : L} (hf : f =ᵐ[volume] mark e) (a : A) : WD f 0 (dir a) := by
  intro φ hp hc
  have hφ : MemLp φ 2 := hp.continuous.memLp_of_hasCompactSupport hc
  let w := hφ.toLp _
  obtain ⟨R,hr,hR⟩ := hc.isBounded.exists_pos_norm_lt
  let ψ : ContDiffBump (0:X) := ⟨R+1,R+2,by linarith,by linarith⟩
  have hd : ContDiff ℝ 1 (ψ : X → ℝ) := ψ.contDiff (n := 1)
  obtain ⟨p,gp,hp',_⟩ := smoothJ hd ψ.hasCompactSupport
  obtain ⟨v,gv,hv⟩ := flip_good hV he hn gp (hp'.mono fun x hx => ψ.nonneg.trans hx.ge)
  have hv' : ∀ᵐ x, ‖x‖ ≤ R+1 → val v x = flipAt e x := by
    filter_upwards [hv,hp'] with x hx hy h
    rw [hx,hy,ψ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr h),mul_one]
  obtain ⟨M,hM⟩ := hp.continuous.bounded_above_of_compact_support hc
  have m : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have bound (t : ℝ) (ht : |t| ≤ 1) :
      ‖⟪shift (t • dir a) f - f, w⟫‖ ≤ M*(|t| * ‖grad v a‖)^2 := by
    let y := t • dir a
    have hyy : ‖y‖ ≤ 1 := by simpa [y,norm_smul,dir] using ht
    have ha : (shift y f - f : L) =ᵐ[volume] (fun x => mark e (x+y)-mark e x) := by
      filter_upwards [Lp.coeFn_sub (shift y f) f,shift_ae y f,ae_shift hf y,hf] with x hx hy hz h
      exact hx.trans (congrArg₂ (· - ·) (hy.trans hz) h)
    rw [ip_raw ha hφ.coeFn_toLp]
    apply le_trans (norm_integral_le_of_norm_le ((diff_sq (val v) y).1.const_mul M) ?_)
    · rw [integral_const_mul,(diff_sq ..).2]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((gv a).bound t) 2) m
    filter_upwards [hv',(measurePreserving_add_right volume y).quasiMeasurePreserving.ae hv']
      with x hx hy
    by_cases h : x ∈ tsupport φ
    · have hy' : val v (x+y) = flipAt e (x+y) := hy
        (by linarith [norm_add_le x y,hR x h])
      rw [hy',hx (by linarith [hR x h]),norm_mul,Real.norm_eq_abs (mark e _ - _)]
      unfold mark flipAt
      split_ifs <;> norm_num <;> linarith [show |φ x| ≤ M from hM x]
    rw [image_eq_zero_of_notMem_tsupport h,mul_zero,norm_zero]
    exact mul_nonneg m (sq_nonneg _)
  have hh := (shift_deriv hφ.coeFn_toLp hp hc f (dir a) 0).tendsto_slope_zero
  simp only [zero_smul,zero_add,shift_zero,neg_zero,corr_eq,add_zero,← inner_sub_left] at hh
  have h0 : Tendsto (fun t : ℝ => t⁻¹ • ⟪shift (t • dir a) f - f,w⟫)
      (𝓝[≠] 0) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun t : ℝ => |t| * (M*‖grad v a‖^2))
    · have ht0 : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1 := by
        filter_upwards [ball_mem_nhds (0:ℝ) one_pos] with t ht using by simpa [mem_ball,Real.dist_eq] using ht
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ht0] with t ht ht'
      rw [norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr (show t ≠ 0 from ht))]
      exact (bound t ht'.le).trans_eq (by ring)
    · have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using ht.abs.mul_const (M * ‖grad v a‖^2)
  rw [inner_zero_left,neg_zero,ip_raw (EventuallyEq.refl _ _) (MemLp.coeFn_toLp _)]
  exact neg_eq_zero.mp (tendsto_nhds_unique hh h0)

set_option maxHeartbeats 800000 in
lemma first_spread (hV : Well V) {e : J} (he : Low V [] e) (hn : ∀ᵐ x, 0 ≤ val e x) :
    spread (fun x => val e x ^ 2) := by
  intro b hb hh
  have hi : Integrable (mark e) := by
    have hm : Measurable (mark e) := Measurable.ite
      (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable measurable_const)
      measurable_const measurable_const
    refine hb.abs.mono' hm.aestronglyMeasurable ?_
    filter_upwards [hh] with x hx
    unfold mark
    split
    · simp
    next h => simpa using (hx (sq_pos_of_ne_zero h)).trans (le_abs_self _)
  have hl : MemLp (mark e) 2 := by
    rw [memLp_two_iff_integrable_sq hi.aestronglyMeasurable]
    exact hi.congr (ae_of_all _ fun x => by dsimp only [mark]; split <;> norm_num)
  let f := hl.toLp _
  let u : J := WithLp.toLp 2 (fun i => Option.elim i f (fun _ => 0))
  have gu : good u := fun a => mark_wd hV he hn hl.coeFn_toLp a
  have heq (v : X) : shift v f = f := by
    have hx : ‖shift v f - f‖ ≤ 0 := by
      have hv : ∑ a, v a • dir a = v := by ext i; simp [dir,Pi.single_apply]
      have h := shift_sum f Finset.univ (fun a => v a • dir a)
      rw [hv] at h
      exact h.trans (Finset.sum_nonpos fun a _ => ((gu a).bound (v a)).trans
        (by change |v a| * ‖(0 : L)‖ ≤ 0; simp))
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hx)
  have fi : Integrable (fun x => f (-x)) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable (hi.congr hl.coeFn_toLp.symm)
  have hz : ∀ᵐ x, f x = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero ((Lp.memLp f).locallyIntegrable (by norm_num))
    intro φ hp hc
    have hφ : MemLp φ 2 := hp.continuous.memLp_of_hasCompactSupport hc
    have h0 : Integrable (corr f φ) :=
      fi.integrable_convolution _ (hp.continuous.integrable_of_hasCompactSupport hc)
    have h1 : ⟪f,hφ.toLp _⟫ = 0 := by
      apply const_zero
      apply h0.congr
      filter_upwards with x
      simpa only [heq,neg_neg] using (shift_ip hφ.coeFn_toLp f (-x)).symm
    rw [ip_raw (EventuallyEq.refl _ _) hφ.coeFn_toLp] at h1
    simpa only [smul_eq_mul,mul_comm (φ _)] using h1
  have hv : val e = 0 := by
    apply Lp.ext
    filter_upwards [hz,hl.coeFn_toLp,Lp.coeFn_zero ℝ 2 (volume : Measure X)] with x h1 h2 h3
    rw [h3,Pi.zero_apply]
    have k : mark e x = 0 := h2.symm.trans h1
    simpa [mark] using k
  simpa [hv] using he.2.2.1

-- Passage from a kernel on the product space to one-variable weak derivatives.
abbrev Y := X × X
abbrev RK := Y → ℝ
abbrev CK := Y → ℂ

lemma section2 {E : Type} [NormedAddCommGroup E] {k : Y → E} (hk : MemLp k 2) :
    ∀ᵐ y, MemLp (fun x => k (x,y)) 2 := by
  have h : MemLp k 2 (volume.prod volume) := hk
  filter_upwards [h.aestronglyMeasurable.prodMk_right,h.norm.integrable_sq.prod_left_ae]
    with y h1 h2 using (memLp_two_iff_integrable_sq_norm h1).mpr h2

lemma tensor2 {f g : X → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) :
    MemLp (fun p : Y => f p.1 * g p.2) 2 := by
  apply (memLp_two_iff_integrable_sq
    (hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd)).mpr
  change Integrable (fun p : Y => (f p.1 * g p.2)^2)
  simp only [mul_pow]
  exact hf.integrable_sq.mul_prod hg.integrable_sq

def coef (k : RK) (φ : X → ℝ) (y : X) := ∫ x, k (x,y) * φ x

lemma coef2 {k : RK} (hk : MemLp k 2) {φ : X → ℝ} (hp : MemLp φ 2) :
    MemLp (coef k φ) 2 := by
  have h : MemLp k 2 (volume.prod volume) := hk
  have hm : AEStronglyMeasurable (coef k φ) :=
    (h.aestronglyMeasurable.mul hp.aestronglyMeasurable.comp_fst).prod_swap.integral_prod_right'
  rw [memLp_two_iff_integrable_sq hm]
  refine (h.integrable_sq.integral_prod_right.mul_const (‖hp.toLp _‖^2)).mono' (sq_meas hm) ?_
  filter_upwards [section2 hk] with y hy
  change ‖coef k φ y ^ 2‖ ≤ (∫ x, k (x,y)^2) * _
  rw [Real.norm_of_nonneg (sq_nonneg _),coef,← sq_raw hy.coeFn_toLp,
    ← ip_raw hy.coeFn_toLp hp.coeFn_toLp,← mul_pow]
  exact sq_le_sq.mpr ((abs_real_inner_le_norm ..).trans (le_abs_self _))

lemma coef_pair {k : RK} (hk : MemLp k 2) {φ ψ : X → ℝ} (hp : MemLp φ 2)
    (hq : MemLp ψ 2) :
    (∫ p : Y, k p * (φ p.1 * ψ p.2)) = ∫ y, coef k φ y * ψ y := by
  have hi : Integrable (fun p : Y => k p * (φ p.1 * ψ p.2)) (volume.prod volume) :=
    hk.integrable_mul (tensor2 hp hq)
  refine (integral_prod_symm _ hi).trans ?_
  simp only [coef,← integral_mul_const,mul_assoc]

set_option maxHeartbeats 800000 in
lemma prod_test {φ ψ : X → ℝ} (hp : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hq : ContDiff ℝ 1 ψ) (hd : HasCompactSupport ψ) (a : A) :
    let F := fun p : Y => φ p.1 * ψ p.2
    ContDiff ℝ 1 F ∧ HasCompactSupport F ∧ ∀ p, fderiv ℝ F p (dirX a) = pd φ (dir a) p.1 * ψ p.2 := by
  intro F
  refine ⟨(hp.comp contDiff_fst).mul (hq.comp contDiff_snd),?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (hc.prod hd)
    intro p h
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp (show φ p.1 * ψ p.2 ≠ 0 from h)
    exact ⟨subset_tsupport _ h1,subset_tsupport _ h2⟩
  intro p
  have hf := (hp.differentiable one_ne_zero p.1).hasFDerivAt.comp p (hasFDerivAt_fst ..)
  have hg := (hq.differentiable one_ne_zero p.2).hasFDerivAt.comp p (hasFDerivAt_snd ..)
  have h := (hf.mul hg).fderiv
  simp only [Function.comp_def] at h
  unfold F
  erw [h]
  simp [dirX,pd,dir,smul_eq_mul,mul_comm]

def weakPair (k d : RK) (a : A) :=
  ∀ (φ ψ : X → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
    ContDiff ℝ 1 ψ → HasCompactSupport ψ →
    (∫ p : Y, k p * (pd φ (dir a) p.1 * ψ p.2)) = -∫ p : Y, d p * (φ p.1 * ψ p.2)

set_option maxHeartbeats 800000 in
lemma weak_part {K : Ker} {G : A → Ker} (hk : MemLp (fun p : Y => K p.1 p.2) 2)
    (hg : ∀ a, MemLp (fun p : Y => G a p.1 p.2) 2) (hw : IsWeakGradX K G)
    (T : ℂ →L[ℝ] ℝ) (a : A) :
    weakPair (fun p => T (K p.1 p.2)) (fun p => T (G a p.1 p.2)) a := by
  intro φ ψ hp hc hq hd
  obtain ⟨hf,ht,he⟩ := prod_test hp hc hq hd a
  have h := congrArg T (hw _ hf ht a)
  simp_rw [he] at h
  have hψ : MemLp ψ 2 := hq.continuous.memLp_of_hasCompactSupport hd
  have hφ : MemLp φ 2 := hp.continuous.memLp_of_hasCompactSupport hc
  have h1 : Integrable (fun p : Y => K p.1 p.2 * ((pd φ (dir a) p.1 * ψ p.2 : ℝ) : ℂ)) :=
    hk.integrable_mul (tensor2 (pdLp hp hc _) hψ).ofReal
  have h2 : Integrable (fun p : Y => G a p.1 p.2 * ((φ p.1 * ψ p.2 : ℝ) : ℂ)) :=
    (hg a).integrable_mul (tensor2 hφ hψ).ofReal
  rw [map_neg,← T.integral_comp_comm h1,← T.integral_comp_comm h2] at h
  have eq (x : ℂ) (r : ℝ) : T (x * r) = T x * r := by
    rw [mul_comm x,← Complex.real_smul,map_smul,smul_eq_mul,mul_comm]
  simpa only [eq] using h

lemma weakPair.one {k d : RK} {a : A} (h : weakPair k d a)
    (hk : MemLp k 2) (hd : MemLp d 2)
    {φ : X → ℝ} (hp : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∀ᵐ y, coef k (pd φ (dir a)) y = -coef d φ y := by
  have hφ : MemLp φ 2 := hp.continuous.memLp_of_hasCompactSupport hc
  have hh := pdLp hp hc (dir a)
  apply ae_eq_of_integral_contDiff_smul_eq ((coef2 hk hh).locallyIntegrable (by simp))
    ((coef2 hd hφ).neg.locallyIntegrable (by simp))
  intro ψ hψ cs
  have hm : MemLp ψ 2 := hψ.continuous.memLp_of_hasCompactSupport cs
  have he := h φ ψ hp hc (hψ.of_le (by simp)) cs
  rw [coef_pair hk hh hm,coef_pair hd hφ hm] at he
  simpa only [smul_eq_mul,Pi.neg_apply,mul_neg,neg_mul,integral_neg,mul_comm (ψ _)] using he

def pairs (a : A) : Set (L × L) :=
  {p | ∃ φ : X → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
    p.1 =ᵐ[volume] φ ∧ p.2 =ᵐ[volume] pd φ (dir a)}

set_option maxHeartbeats 800000 in
lemma weakPair.slice {k d : RK} {a : A} (h : weakPair k d a)
    (hk : MemLp k 2) (hd : MemLp d 2) :
    ∀ᵐ y, ∀ u v : L, u =ᵐ[volume] (fun x => k (x,y)) →
      v =ᵐ[volume] (fun x => d (x,y)) → WD u v (dir a) := by
  have : TopologicalSpace.SeparableSpace L := inferInstance
  have : TopologicalSpace.SeparableSpace (L × L) := inferInstance
  obtain ⟨S,hs,hS,ds⟩ := (TopologicalSpace.IsSeparable.of_separableSpace (pairs a)).exists_countable_dense_subset
  have aux (p : pairs a) : ∀ᵐ y, ∀ u v : L, u =ᵐ[volume] (fun x => k (x,y)) →
      v =ᵐ[volume] (fun x => d (x,y)) → ⟪u,p.val.2⟫ = -⟪v,p.val.1⟫ := by
    obtain ⟨φ,hp,hc,h1,h2⟩ := p.prop
    filter_upwards [h.one hk hd hp hc] with y hy u v hu hv
    rw [ip_raw hu h2,ip_raw hv h1]
    exact hy
  filter_upwards [(ae_ball_iff hS).mpr (fun p hp => aux ⟨p,hs hp⟩)] with y hy u v hu hv
  have hall : ∀ p : pairs a, ⟪u,p.val.2⟫ = -⟪v,p.val.1⟫ := by
    intro p
    have cls : IsClosed {q : L × L | ⟪u,q.2⟫ = -⟪v,q.1⟫} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    exact cls.closure_subset_iff.mpr (fun q hq => hy q hq u v hu hv) (ds p.prop)
  intro φ hp hc
  have hφ : MemLp φ 2 := hp.continuous.memLp_of_hasCompactSupport hc
  exact hall ⟨(hφ.toLp _,(pdLp hp hc (dir a)).toLp _),
    φ,hp,hc,hφ.coeFn_toLp,(pdLp hp hc _).coeFn_toLp⟩

def RealGrad (k : RK) (d : A → RK) :=
  MemLp k 2 ∧ (∀ a, MemLp (d a) 2) ∧ ∀ a, weakPair k (d a) a

lemma RealGrad.slices {k : RK} {d : A → RK} (h : RealGrad k d) :
    ∀ᵐ y, ∃ u : J, good u ∧ val u =ᵐ[volume] (fun x => k (x,y)) ∧
      ∀ a, grad u a =ᵐ[volume] (fun x => d a (x,y)) := by
  obtain ⟨hk,hd,hw⟩ := h
  filter_upwards [section2 hk,ae_all_iff.mpr (fun a => section2 (hd a)),
    ae_all_iff.mpr (fun a => (hw a).slice hk (hd a))] with y hy hg he
  exact ⟨WithLp.toLp 2 (fun i => Option.elim i (hy.toLp _) (fun a => (hg a).toLp _)),
    fun a => he a _ _ hy.coeFn_toLp (hg a).coeFn_toLp,hy.coeFn_toLp,fun a => (hg a).coeFn_toLp⟩

set_option maxHeartbeats 800000 in
lemma RealGrad.weight {k : RK} {d : A → RK} (h : RealGrad k d) (hV : Well V) :
    Integrable (fun p : Y => V p.1 * k p ^ 2) (volume.prod volume) := by
  obtain ⟨M,hM,hl⟩ := hV.coercive
  let F := fun p : Y => V p.1 * k p ^ 2
  have hm : AEStronglyMeasurable F (volume.prod volume) :=
    hV.meas.aestronglyMeasurable.comp_fst.mul (sq_meas h.1.aestronglyMeasurable)
  apply (integrable_prod_iff' hm).mpr
  constructor
  · filter_upwards [h.slices] with y hy
    obtain ⟨u,gu,hu,_⟩ := hy
    exact (hV.int gu).congr (by filter_upwards [hu] with x hx; simp only [hx,F])
  have hi : Integrable (fun y => ∫ x, k (x,y)^2) :=
    Integrable.integral_prod_right (μ := volume) (ν := volume) h.1.integrable_sq
  have hg : Integrable (fun y => ∑ a, ∫ x, d a (x,y)^2) :=
    integrable_finsetSum _ (fun a _ => Integrable.integral_prod_right
      (μ := volume) (ν := volume) (h.2.1 a).integrable_sq)
  refine (((hi.add hg).const_mul (1/2:ℝ)).add (hi.const_mul M)).mono'
    hm.norm.prod_swap.integral_prod_right' ?_
  filter_upwards [h.slices] with y hy
  obtain ⟨u,gu,hu,hd⟩ := hy
  have eq : (∫ x, ‖V x * k (x,y)^2‖) = P V u := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    rw [hx,Real.norm_of_nonneg (mul_nonneg (hV.nn _) (sq_nonneg _))]
  have hh := hl _ gu
  rw [sqJ,sq_raw hu] at hh
  simp_rw [fun a => sq_raw (hd a)] at hh
  change ‖∫ x, ‖V x * k (x,y)^2‖‖ ≤ _
  rw [eq,Real.norm_of_nonneg (P_nn hV u)]
  exact hh

abbrev vol2 : Measure Y := volume.prod volume
def rSq (k : RK) := ∫ p, k p ^ 2 ∂vol2
def rPot (V : X → ℝ) (k : RK) := ∫ p, V p.1 * k p ^ 2 ∂vol2
def occ (k : RK) (f : L) := ∫ y, coef k f y ^ 2

set_option maxHeartbeats 800000 in
lemma RealGrad.lower {k : RK} {d : A → RK} (h : RealGrad k d) (hV : Well V)
    {n} {f : Fin n → J} {b} (hf : Filled V [] n f b) :
    b * rSq k ≤ (∑ a, rSq (d a)) - rPot V k +
      ∑ i, (b-Q V (f i)) * occ k (val (f i)) := by
  have ik : Integrable (fun p => k p ^ 2) vol2 := h.1.integrable_sq
  have ig (a) : Integrable (fun p => d a p ^ 2) vol2 := (h.2.1 a).integrable_sq
  have ipot := h.weight hV
  let G := fun a y => ∫ x, d a (x,y)^2
  let C := fun i y => (b-Q V (f i)) * coef k (val (f i)) y ^ 2
  have hi (i) : Integrable (C i) := (coef2 h.1 (Lp.memLp _)).integrable_sq.const_mul _
  have gi (a) : Integrable (G a) := (ig a).integral_prod_right
  have hg (a) : rSq (d a) = ∫ y, G a y := integral_prod_symm _ (ig a)
  have hc (i) : (b-Q V (f i))*occ k (val (f i)) = ∫ y, C i y := (integral_const_mul ..).symm
  simp_rw [hg,hc]
  rw [rSq,rPot,integral_prod_symm _ ik,integral_prod_symm _ ipot,
    ← integral_const_mul,← integral_finsetSum _ (fun a _ => gi a),
    ← integral_finsetSum _ (fun i _ => hi i)]
  have g1 : Integrable (fun y => ∑ a, G a y) := integrable_finsetSum _ (fun a _ => gi a)
  have c1 : Integrable (fun y => ∑ i, C i y) := integrable_finsetSum _ (fun i _ => hi i)
  erw [← integral_sub g1 ipot.integral_prod_right,
    ← integral_add (g1.sub ipot.integral_prod_right) c1]
  apply integral_mono_ae (ik.integral_prod_right.const_mul b)
    ((g1.sub ipot.integral_prod_right).add c1)
  filter_upwards [h.slices] with y hy
  obtain ⟨u,gu,hu,hd⟩ := hy
  have hp : P V u = ∫ x, V x * k (x,y)^2 := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx; rw [hx]
  have eq (i) : ⟪val u,val (f i)⟫ = coef k (val (f i)) y :=
    ip_raw hu (EventuallyEq.refl ..)
  have hh := hf.lower _ gu (by simp [free])
  rw [Q,sqJ,add_sub_cancel_left,hp,sq_raw hu] at hh
  simp_rw [fun a => sq_raw (hd a),eq] at hh
  exact hh

def cn (k : CK) := ∫ p, ‖k p‖ ^ 2 ∂vol2
def cp (V : X → ℝ) (k : CK) := ∫ p, V p.1 * ‖k p‖ ^ 2 ∂vol2
abbrev kre (k : CK) : RK := fun p => (k p).re
abbrev kim (k : CK) : RK := fun p => (k p).im

lemma c_sq (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]

lemma cn_parts {k : CK} (hk : MemLp k 2) : cn k = rSq (kre k) + rSq (kim k) := by
  have hr : MemLp (kre k) 2 vol2 := hk.re
  have hi : MemLp (kim k) 2 vol2 := hk.im
  unfold cn rSq
  rw [← integral_add hr.integrable_sq hi.integrable_sq]
  exact integral_congr_ae (ae_of_all _ fun p => c_sq _)

lemma cp_parts {k : CK} (hV : Well V) {d d' : A → RK}
    (hr : RealGrad (kre k) d) (hi : RealGrad (kim k) d') :
    Integrable (fun p => V p.1 * ‖k p‖^2) vol2 ∧ cp V k = rPot V (kre k) + rPot V (kim k) := by
  have e : (fun p => V p.1 * ‖k p‖^2) = (fun p => V p.1 * kre k p ^ 2) +
      (fun p => V p.1 * kim k p ^ 2) := by
    ext p
    simp only [Pi.add_apply,kre,kim,c_sq,mul_add]
  refine ⟨e.symm ▸ (hr.weight hV).add (hi.weight hV),?_⟩
  rw [cp,e,integral_add' (hr.weight hV) (hi.weight hV)]
  rfl

abbrev flat (K : Ker) : CK := fun p => K p.1 p.2

set_option maxHeartbeats 800000 in
lemma occ_bound {K : Ker} {n : ℝ} (hk : IsState K n)
    (f : L) (hn : ⟪f,f⟫ = 1) :
    occ (kre (flat K)) f + occ (kim (flat K)) f ≤ 1 := by
  let F := fun x => (f x : ℂ)
  have hf : MemLp F 2 := (Lp.memLp f).ofReal
  have hF : (∫ x, ‖F x‖^2) = 1 := by
    simpa only [F,Complex.norm_real,Real.norm_eq_abs,sq_abs,← sqL,real_inner_self_eq_norm_sq]
      using (show (∫ x, f x^2) = 1 from (sqL _).symm.trans
        ((real_inner_self_eq_norm_sq f).symm.trans hn))
  have hr : MemLp (kre (flat K)) 2 := hk.1.re
  have hi : MemLp (kim (flat K)) 2 := hk.1.im
  apply le_trans _ (((hk.2.2.1 F hf).2).trans hF.le)
  rw [occ,occ,← integral_add (coef2 hr (Lp.memLp f)).integrable_sq
    (coef2 hi (Lp.memLp f)).integrable_sq]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [section2 hk.1,Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume)
    hk.2.1] with y hy hy'
  let g := fun x => K x y * F x
  have hg : Integrable g := hy.integrable_mul hf
  have he : OMA.S_kohn_sham_gga_ground_state_many_electron_pairs.apply K F y =
      starRingEnd ℂ (∫ x, g x) := by
    rw [← integral_conj]
    apply integral_congr_ae
    filter_upwards [hy'] with x hx
    change K x y = starRingEnd ℂ (K y x) at hx
    simp [g,F,hx]
  have h1 : coef (kre (flat K)) f y = (∫ x, g x).re := by
    have e : (∫ x, (g x).re) = (∫ x, g x).re := integral_re hg
    rw [← e]
    simp [coef,kre,flat,g,F]
  have h2 : coef (kim (flat K)) f y = (∫ x, g x).im := by
    have e : (∫ x, (g x).im) = (∫ x, g x).im := integral_im hg
    rw [← e]
    simp [coef,kim,flat,g,F]
  rw [he,h1,h2]
  simp [c_sq]

set_option maxHeartbeats 800000 in
lemma cx_lower {K : Ker} {m : ℝ} (hk : IsState K m)
    {G : A → Ker} (hg : ∀ a, MemLp (flat (G a)) 2) (hw : IsWeakGradX K G)
    (hV : Well V) {n} {f : Fin n → J} {b} (hf : Filled V [] n f b) :
    Integrable (fun p => V p.1 * ‖flat K p‖^2) vol2 ∧
      b * m ≤ (∑ a, cn (flat (G a))) - cp V (flat K) + ∑ i, (b-Q V (f i)) := by
  have hr : RealGrad (kre (flat K)) (fun a => kre (flat (G a))) :=
    ⟨hk.1.re,fun a => (hg a).re,weak_part hk.1 hg hw Complex.reCLM⟩
  have hi : RealGrad (kim (flat K)) (fun a => kim (flat (G a))) :=
    ⟨hk.1.im,fun a => (hg a).im,weak_part hk.1 hg hw Complex.imCLM⟩
  obtain ⟨h,e⟩ := cp_parts hV hr hi
  refine ⟨h,?_⟩
  have hm : cn (flat K) = m := hk.2.2.2.1
  rw [← hm,cn_parts hk.1,e]
  simp_rw [fun a => cn_parts (hg a)]
  rw [Finset.sum_add_distrib]
  have hle : (∑ i, (b-Q V (f i)) * occ (kre (flat K)) (val (f i))) +
      (∑ i, (b-Q V (f i)) * occ (kim (flat K)) (val (f i))) ≤ ∑ i, (b-Q V (f i)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      rw [← mul_add]
      exact mul_le_of_le_one_right (sub_nonneg.mpr (hf.le i))
        (occ_bound hk _ (by simpa using hf.on i i))
  linarith [hr.lower hV hf,hi.lower hV hf]

lemma nuc_identity {m : ℕ} {z : Fin m → ℝ} {R : Fin m → X} {K : Ker}
    (h : Integrable (fun p => W z R p.1 * ‖flat K p‖^2) vol2) :
    Integrable (fun x => potential z R x * density K x) ∧
    (∫ x, potential z R x * density K x) = -cp (W z R) (flat K) := by
  have he : (fun x => potential z R x * density K x) =
      fun x => -(∫ y, W z R x * ‖K x y‖^2) := by
    funext x
    rw [integral_const_mul,density,W_eq]
    ring
  rw [he,integral_neg,cp,integral_prod _ h]
  exact ⟨h.integral_prod_left.neg,rfl⟩

def cost (G : A → Ker) := ∑ a, cn (flat (G a))

lemma kinetic_le {K : Ker} {G : A → Ker} (hg : ∀ a, MemLp (flat (G a)) 2)
    (hw : IsWeakGradX K G) : kinetic K ≤ cost G := by
  unfold kinetic
  refine csInf_le ?_ ?_
  swap; · exact ⟨G,hg,hw,rfl⟩
  use 0
  rintro _ ⟨g,_,_,rfl⟩
  exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

set_option maxHeartbeats 800000 in
lemma energy_lower {m : ℕ} {z : Fin m → ℝ} {R : Fin m → X} (hz : ∀ k, 0 < z k)
    {n} {f : Fin n → J} {b} (hf : Filled (W z R) [] n f b)
    {K : Ker} (hk : IsState K n) (h : ℝ → ℝ → ℝ) :
    (∑ i, Q (W z R) (f i)) ≤ energy h z R K := by
  obtain ⟨G,hg,hw⟩ := hk.2.2.2.2
  have hV := well hz R
  obtain ⟨hi,he⟩ := nuc_identity (cx_lower hk hg hw hV hf).1
  apply le_trans _ (energy_ge hz R K h hi)
  rw [linearEnergy,he,← sub_eq_add_neg,le_sub_iff_add_le]
  apply le_csInf
  · exact ⟨cost G,G,hg,hw,rfl⟩
  rintro _ ⟨g,hg',hw',rfl⟩
  have h1 := (cx_lower hk hg' hw' hV hf).2
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h1
  change _ ≤ ∑ a, cn (flat (g a))
  linarith

variable {n : ℕ}

def orbit (f : Fin n → J) (x : X) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => val (f i) x)

def rho (f : Fin n → J) (x : X) := 2 * ∑ i, val (f i) x^2

lemma orbit_sq (f : Fin n → J) (x : X) : ‖orbit f x‖^2 = ∑ i, val (f i) x^2 :=
  EuclideanSpace.real_norm_sq_eq _

lemma rho_mem {f : Fin n → J} (gf : ∀ i, good (f i)) : MemLp (rho f) 2 := by
  apply MemLp.const_mul
  apply memLp_finsetSum
  intro i _
  obtain ⟨C,_,h⟩ := fourth_uniform ‖f i‖
  obtain ⟨w,hw,_⟩ := h _ (gf i) le_rfl
  exact (Lp.memLp w).ae_eq hw

set_option maxHeartbeats 800000 in
lemma sqrt_grad (f : Fin n → J) (gf : ∀ i, good (f i)) :
    ∃ g : A → X → ℝ, (∀ a, MemLp (g a) 2) ∧ IsWeakGrad (fun x => Real.sqrt (rho f x)) g := by
  let U := fun x => Real.sqrt (rho f x)
  have e (x) : U x = Real.sqrt 2 * ‖orbit f x‖ := by
    simp [U,rho,← orbit_sq,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have e2 (x) : U x ^ 2 = rho f x := Real.sq_sqrt (by unfold rho; positivity)
  have hm : MemLp U 2 := by
    have h : AEStronglyMeasurable U :=
      (rho_mem gf).aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq h]
    simp_rw [e2]
    exact (integrable_finsetSum _ (fun i _ => (Lp.memLp (val (f i))).integrable_sq)).const_mul _
  let v := hm.toLp _
  have ev : v =ᵐ[volume] U := hm.coeFn_toLp
  have haux (a) (t : ℝ) : ‖shift (t • dir a) v - v‖ ≤
      |t| * Real.sqrt (2 * ∑ i, ‖grad (f i) a‖^2) := by
    let y := t • dir a
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),← (diff_sq ..).2,mul_pow,
      Real.sq_sqrt (by positivity)]
    let d := fun i x => (val (f i) (x+y) - val (f i) x)^2
    have di (i) : Integrable (d i) := (diff_sq _ _).1
    have h1 : (∫ x, (v (x+y)-v x)^2) ≤ ∫ x, 2 * ∑ i, d i x := by
      refine integral_mono_ae (diff_sq ..).1
        ((integrable_finsetSum _ (fun i _ => di i)).const_mul _) ?_
      filter_upwards [ev,ae_shift ev y] with x hx hy
      rw [hy,hx,e,e,← mul_sub,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      have hh := sq_le_sq.mpr
        ((abs_norm_sub_norm_le (orbit f (x+y)) (orbit f x)).trans (le_abs_self _))
      rw [EuclideanSpace.real_norm_sq_eq] at hh
      exact mul_le_mul_of_nonneg_left hh (by norm_num)
    refine h1.trans ?_
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => di i), mul_left_comm _ 2]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    change (∫ x, (val (f i) (x+y)-val (f i) x)^2) ≤ _
    rw [(diff_sq ..).2,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (((gf i) a).bound t) 2
  obtain ⟨u,gu,hu,_⟩ := mkJ haux
  refine ⟨fun a => grad u a,fun _ => Lp.memLp _,fun φ hp hc a => ?_⟩
  have h := (good_iff u).mp gu φ hp hc a
  rw [hu] at h
  exact (integral_congr_ae (EventuallyEq.mul ev.symm (EventuallyEq.refl _ _))).trans h

-- The finite-rank trial state and its weak gradient.
def outer (u w : Fin n → L) (x y : X) := ∑ i, u i x * w i y

lemma outer2 (u w : Fin n → L) : MemLp (fun p : Y => outer u w p.1 p.2) 2 :=
  memLp_finsetSum _ fun i _ => tensor2 (Lp.memLp (u i)) (Lp.memLp (w i))

lemma outer_sq (u w : Fin n → L) (hw : Orthonormal ℝ w) (x : X) :
    (∫ y, outer u w x y ^ 2) = ∑ i, u i x ^ 2 := by
  have he : (∑ i, u i x • w i : L) =ᵐ[volume] outer u w x := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => u i x • w i),
      ae_all_iff.mpr fun i => Lp.coeFn_smul (u i x) (w i)] with y hy h
    exact hy.trans (Finset.sum_congr rfl fun i _ => h i)
  rw [← sq_raw he,← real_inner_self_eq_norm_sq,hw.inner_sum]
  simp [sq]

lemma outer_total (u w : Fin n → L) (hw : Orthonormal ℝ w) :
    cn (fun p => (outer u w p.1 p.2 : ℂ)) = ∑ i, ‖u i‖^2 := by
  have hi : Integrable (fun p : Y => outer u w p.1 p.2 ^ 2) vol2 := (outer2 u w).integrable_sq
  simp only [cn,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [integral_prod _ hi]
  simp_rw [outer_sq u w hw]
  rw [integral_finsetSum _ (fun i _ => (Lp.memLp (u i)).integrable_sq)]
  simp_rw [sqL]

abbrev vals (f : Fin n → J) := fun i => val (f i)
def projK (f : Fin n → J) : Ker := fun x y => outer (vals f) (vals f) x y
def projG (f : Fin n → J) (a : A) : Ker := fun x y => outer (fun i => grad (f i) a) (vals f) x y

lemma proj_rho {f : Fin n → J} (hw : Orthonormal ℝ (vals f)) : density (projK f) = rho f := by
  ext x
  simp only [density,projK,Complex.norm_real,Real.norm_eq_abs,sq_abs,outer_sq _ _ hw,rho,vals]

set_option maxHeartbeats 800000 in
lemma proj_grad {f : Fin n → J} (gf : ∀ i, good (f i)) :
    IsWeakGradX (projK f) (projG f) := by
  intro φ hp hc a
  let Dφ := fun p => fderiv ℝ φ p (dirX a)
  have h1 : MemLp Dφ 2 vol2 :=
    ((hp.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk (continuous_const (y := dirX a)))).memLp_of_hasCompactSupport
        (hc.fderiv_apply ℝ _)
  have h2 : MemLp φ 2 vol2 := hp.continuous.memLp_of_hasCompactSupport hc
  let U := vals f
  let G := fun i => grad (f i) a
  have hi : Integrable (fun p : Y => outer U U p.1 p.2 * Dφ p) vol2 :=
    (outer2 U U).integrable_mul h1
  have hj : Integrable (fun p : Y => outer G U p.1 p.2 * φ p) vol2 :=
    (outer2 G U).integrable_mul h2
  have e : (∫ p, outer U U p.1 p.2 * Dφ p ∂vol2) =
      -∫ p, outer G U p.1 p.2 * φ p ∂vol2 := by
    rw [integral_prod_symm _ hi,integral_prod_symm _ hj,← integral_neg]
    apply integral_congr_ae
    filter_upwards with y
    let ψ := fun x => φ (x,y)
    have hψ : ContDiff ℝ 1 ψ := hp.comp (contDiff_id.prodMk contDiff_const)
    have cs : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact
      (hc.image continuous_fst) (fun x hx => ⟨(x,y),subset_tsupport _ hx,rfl⟩)
    have eq (x) : Dφ (x,y) = pd ψ (dir a) x := by
      have h := (hp.differentiable one_ne_zero (x,y)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
      exact (congrArg (fun T : X →L[ℝ] ℝ => T (dir a)) h.fderiv).symm
    have hψ2 : MemLp ψ 2 := hψ.continuous.memLp_of_hasCompactSupport cs
    have ul (i) : Integrable (fun x => U i x * U i y * Dφ (x,y)) := by
      simp_rw [eq,mul_right_comm _ (U i y)]
      exact ((Lp.memLp _).integrable_mul (pdLp hψ cs _)).mul_const _
    have gl (i) : Integrable (fun x => G i x * U i y * φ (x,y)) := by
      simp_rw [mul_right_comm _ (U i y)]
      exact ((Lp.memLp _).integrable_mul hψ2).mul_const _
    simp only [outer,Finset.sum_mul]
    rw [integral_finsetSum _ (fun i _ => ul i),integral_finsetSum _ (fun i _ => gl i),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [eq,mul_right_comm _ (U i y),integral_mul_const]
    exact (congrArg (· * U i y) ((good_iff _).mp (gf i) ψ hψ cs a)).trans (neg_mul ..)
  change (∫ p, (outer U U p.1 p.2 : ℂ) * (Dφ p : ℂ) ∂vol2) =
    -∫ p, (outer G U p.1 p.2 : ℂ) * (φ p : ℂ) ∂vol2
  simp only [← Complex.ofReal_mul,integral_complex_ofReal,e,Complex.ofReal_neg]

abbrev CL := Lp ℂ 2 (volume : Measure X)

def embed (u : L) : CL := ((Lp.memLp u).ofReal (K := ℂ)).toLp _

lemma embed_ae (u : L) : embed u =ᵐ[volume] (fun x => (u x : ℂ)) :=
  MemLp.coeFn_toLp _

lemma cip {u v : CL} {f g : X → ℂ} (hf : u =ᵐ[volume] f) (hg : v =ᵐ[volume] g) :
    inner ℂ u v = ∫ x, starRingEnd ℂ (f x) * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf,hg] with x hx hy
  rw [hx,hy,RCLike.inner_apply']

lemma cnorm {u : CL} {f : X → ℂ} (hf : u =ᵐ[volume] f) :
    (∫ x, ‖f x‖^2) = ‖u‖^2 := by
  have h := cip hf hf
  rw [inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  simpa only [RCLike.ofReal_eq_complex_ofReal,Complex.conj_mul',← Complex.ofReal_pow,integral_complex_ofReal] using h.symm

lemma embed_on {u : Fin n → L} (hu : Orthonormal ℝ u) :
    Orthonormal ℂ (fun i => embed (u i)) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  have e := orthonormal_iff_ite.mp hu i j
  rw [cip (embed_ae _) (embed_ae _)]
  simp only [Complex.conj_ofReal,← Complex.ofReal_mul,integral_complex_ofReal,← ip,e]
  split <;> simp

set_option maxHeartbeats 800000 in
lemma proj_apply (f : Fin n → J) {g : X → ℂ} (hg : MemLp g 2) :
    let U := vals f
    let c := fun i => inner ℂ (embed (U i)) (hg.toLp _)
    (∑ i, c i • embed (U i) : CL) =ᵐ[volume]
      OMA.S_kohn_sham_gga_ground_state_many_electron_pairs.apply (projK f) g := by
  intro U c
  have h (i) : c i = ∫ y, (U i y : ℂ) * g y := by
    simp only [c,cip (embed_ae _) hg.coeFn_toLp,Complex.conj_ofReal]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => c i • embed (U i)),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (c i) (embed (U i))),
    ae_all_iff.mpr (fun i => embed_ae (U i))] with x hx hs he
  rw [hx]
  change _ = ∫ y, (↑(∑ i, U i x * U i y) : ℂ) * g y
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,mul_assoc]
  have hi (i) : Integrable (fun y => (U i x : ℂ) * ((U i y : ℂ) * g y)) :=
    ((Lp.memLp (U i)).ofReal.integrable_mul hg).const_mul _
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [hs i,Pi.smul_apply,smul_eq_mul,he i,h,integral_const_mul,mul_comm]

set_option maxHeartbeats 800000 in
lemma proj_op {f : Fin n → J} (ho : Orthonormal ℝ (vals f)) (g : X → ℂ) (hg : MemLp g 2) :
    let A := OMA.S_kohn_sham_gga_ground_state_many_electron_pairs.apply (projK f) g
    0 ≤ (∫ x, starRingEnd ℂ (g x) * A x).re ∧
      (∫ x, ‖A x‖^2) ≤ ∫ x, ‖g x‖^2 := by
  intro A
  let U := fun i => embed (vals f i)
  let v := hg.toLp _
  let c := fun i => inner ℂ (U i) v
  let w := ∑ i, c i • U i
  have hw : w =ᵐ[volume] A := proj_apply f hg
  have hc := embed_on ho
  have eq : inner ℂ v w = inner ℂ w w := by
    unfold w
    rw [hc.inner_sum,inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_smul_right]
    change c i * inner ℂ v (U i) = starRingEnd ℂ (inner ℂ (U i) v) * c i
    rw [inner_conj_symm,mul_comm]
  rw [← cip hg.coeFn_toLp hw,eq,cnorm hw,cnorm hg.coeFn_toLp]
  constructor
  · rw [inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  · have hw2 : ‖w‖^2 = ∑ i, ‖c i‖^2 := by
      apply Complex.ofReal_injective
      have hs := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w
      rw [RCLike.ofReal_eq_complex_ofReal] at hs
      rw [Complex.ofReal_pow,← hs]
      unfold w
      rw [hc.inner_sum,Complex.ofReal_sum]
      simp only [Complex.conj_mul',Complex.ofReal_pow]
    rw [hw2]
    exact hc.sum_inner_products_le v

lemma proj_state {f : Fin n → J} (gf : ∀ i, good (f i)) (ho : Orthonormal ℝ (vals f)) :
    IsState (projK f) n := by
  refine ⟨(outer2 _ _).ofReal,?_,proj_op ho,?_,projG f,fun a => (outer2 _ _).ofReal,proj_grad gf⟩
  · filter_upwards with p
    simp only [projK,outer,Complex.conj_ofReal]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · change cn (fun p => (outer (vals f) (vals f) p.1 p.2 : ℂ)) = _
    rw [outer_total _ _ ho]
    simp [ho.norm_eq_one]

set_option maxHeartbeats 800000 in
lemma proj_upper {m : ℕ} {z : Fin m → ℝ} {R : Fin m → X} (hz : ∀ k, 0 < z k)
    {f : Fin n → J} (gf : ∀ i, good (f i)) (ho : Orthonormal ℝ (vals f))
    (hs : spread (rho f)) {h} (hh : IsAdmissibleGGA h) :
    energy h z R (projK f) ≤ ∑ i, Q (W z R) (f i) := by
  have hV := well hz R
  have hk := (proj_state gf ho).1
  obtain ⟨g,hg,hg'⟩ := sqrt_grad f gf
  have hn : ggaTerm h (projK f) ≠ 0 := by
    refine gga_ne hh (mass hk) ?_ ?_ hg ?_
    · rw [proj_rho ho]; exact (rho_mem gf).integrable_sq
    · rwa [proj_rho ho]
    · rwa [proj_rho ho]
  rw [energy_eq hk hn,linearEnergy,proj_rho ho]
  have k : cost (projG f) = ∑ i, ∑ a, ‖grad (f i) a‖^2 := by
    unfold cost
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i a => ‖grad (f i) a‖^2)]
    exact Finset.sum_congr rfl fun a _ => outer_total _ _ ho
  have pot : (∫ x, potential z R x * rho f x) = -∑ i, P (W z R) (f i) := by
    unfold P
    rw [← integral_finsetSum _ (fun i _ => hV.int (gf i)), ← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    rw [rho,← Finset.mul_sum,W_eq]
    ring
  apply le_trans (add_le_add_left (kinetic_le (G := projG f) (fun a => (outer2 _ _).ofReal)
    (proj_grad gf)) _)
  rw [k,pot,← sub_eq_add_neg,← Finset.sum_sub_distrib]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => by rw [Q,sqJ,add_sub_cancel_left])

set_option maxHeartbeats 800000 in
lemma full (hV : Well V) (ht : Trials V) (n : ℕ) :
    ∃ (f : Fin (n+1) → J) (b : ℝ), Filled V [] (n+1) f b ∧ spread (rho f) := by
  obtain ⟨e',he'⟩ := attain hV [] (ht [])
  obtain ⟨e,he,hn⟩ := first_abs he'
  obtain ⟨f,b,hf,w,hw,hl⟩ := fill hV ht n [val e]
  have hle : Q V e ≤ b := by
    have k := he.2.2.2.2 w hw.1 (by simp [free])
    simpa [hw.2.2.1] using k.trans hl
  refine ⟨Fin.cons e f,b,fill_add hV he hf hle,?_⟩
  intro g hg h
  apply first_spread hV he hn g hg
  filter_upwards [h] with x hx he0
  apply hx
  rw [rho,Fin.sum_univ_succ,Fin.cons_zero]
  exact mul_pos (by norm_num) (add_pos_of_pos_of_nonneg he0
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end KS

open KS

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_kohn_sham_gga_ground_state_many_electron_pairs.main := by
  intro h hh m z R hz N hN hZ
  have hm : 0 < m := by
    by_contra! hm
    have e : m = 0 := by omega
    subst m
    simp at hZ
    have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  cases N with
  | zero => omega
  | succ n =>
    obtain ⟨f,b,hf,hs⟩ := full (well hz R) (far_trials hz R ⟨0,hm⟩) n
    have ho : Orthonormal ℝ (vals f) := orthonormal_iff_ite.mpr hf.on
    exact ⟨projK f,proj_state hf.reg ho,fun k hk =>
      (proj_upper hz hf.reg ho hs hh).trans (energy_lower hz hf hk h)⟩

end
