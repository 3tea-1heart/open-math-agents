import OMAStatements.S_arxiv_1909_04872
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic
import Mathlib.Topology.UniformSpace.Uniformizable

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f623c861b3ab7d5e952fbefec9ec415b22ac43d1/reductions/arxiv-1909.04872.R1.lean (via LTS Wiki)

namespace OMA.R_arxiv_1909_04872_R1

open OMA.S_arxiv_1909_04872 MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff InnerProductSpace

noncomputable section

variable {n : ℕ} {Ω : Set (Space n)} {γ : ℝ} {f : Space n → ℝ → ℝ}

theorem distance_control (hn : 2 ≤ n) (hΩ : IsC2Domain Ω) :
    let μ := volume.restrict Ω
    let d := fun z => Metric.infDist z (frontier Ω)
    (∀ᵐ z ∂μ, 0 < d z) ∧ Integrable d μ ∧ Integrable (fun z => d z ^ 2) μ ∧
    0 < (∫ z in Ω, d z ^ 2) ∧ ∃ D : ℝ, 1 ≤ D ∧ ∀ᵐ z ∂μ, d z ≤ D := by
  intro μ d
  obtain ⟨ho, hcon, hb, _⟩ := hΩ
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hfr : (frontier Ω).Nonempty := nonempty_frontier_iff.mpr
    ⟨hcon.nonempty, fun e => NormedSpace.unbounded_univ ℝ (Space n) (e ▸ hb)⟩
  have hpos : ∀ z ∈ Ω, 0 < d z := by
    intro z hz
    apply (isClosed_frontier.notMem_iff_infDist_pos hfr).mp
    intro h
    exact h.2 (ho.interior_eq.symm ▸ hz)
  have hK : IsCompact (closure Ω) :=
    hb.isCompact_closure
  have hd : Continuous d := Metric.continuous_infDist_pt _
  have h1 : IntegrableOn d Ω volume :=
    (hd.continuousOn.integrableOn_compact hK).mono_set subset_closure
  have h2 : IntegrableOn (fun z => d z ^ 2) Ω volume :=
    ((hd.pow 2).continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hae : ∀ᵐ z ∂μ, z ∈ Ω := ae_restrict_mem ho.measurableSet
  refine ⟨hae.mono hpos, h1, h2, ?_, ?_⟩
  · apply (integral_pos_iff_support_of_nonneg (fun z => sq_nonneg (d z)) h2).mpr
    have hsub : Ω ⊆ Function.support (fun z => d z ^ 2) :=
      fun z hz => pow_ne_zero 2 (hpos z hz).ne'
    have ht : 0 < volume.restrict Ω Ω := by
      rw [Measure.restrict_apply_self]
      exact ho.measure_pos volume hcon.nonempty
    exact ht.trans_le (measure_mono hsub)
  · obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hd.continuousOn
    refine ⟨max 1 D, le_max_left _ _, hae.mono ?_⟩
    intro z hz
    exact (le_abs_self (d z)).trans ((show |d z| ≤ D by
      simpa only [Real.norm_eq_abs] using hD z (subset_closure hz)).trans (le_max_right _ _))

theorem nonnegative_reaction (hf : ReactionHypotheses Ω f) :
    ∀ᵐ z ∂volume.restrict Ω, ∀ x : ℝ, 0 ≤ x → 0 ≤ f z x := by
  obtain ⟨_, hzero, r, a, _, _, _, _, _, _, _, hglb, _⟩ := hf
  have hq : ∀ᵐ z ∂volume.restrict Ω, ∀ t : ℚ, (0 : ℝ) < t →
      ∀ x : ℝ, (t : ℝ) ≤ x → 0 ≤ f z x := by
    rw [ae_all_iff]
    intro t
    by_cases ht : (0 : ℝ) < t
    · obtain ⟨m, hm, he⟩ := hglb t ht
      filter_upwards [he] with z hz
      exact fun _ x hx => hm.le.trans (hz.1 ⟨x, hx, rfl⟩)
    · exact Eventually.of_forall fun _ h => (ht h).elim
  filter_upwards [hzero, hq] with z hz hqz
  intro x hx
  rcases hx.eq_or_lt with he | hp
  · rw [← he, hz.2]
  obtain ⟨t, ht, htx⟩ := exists_rat_btwn hp
  exact hqz t ht x htx.le

theorem eventual_linear (hf : ReactionHypotheses Ω f) (B : ℝ) :
    ∃ M > 0, ∀ᵐ z ∂volume.restrict Ω, ∀ x ≥ M, B * x ≤ f z x := by
  obtain ⟨_, _, r, a, _, _, _, _, hprim, ⟨τ, β, _, _, hβ, hlim⟩, _⟩ := hf
  obtain ⟨M, hM, hF⟩ := hprim (B / 2)
  obtain ⟨L, hL, hfF⟩ := hlim (β / 2) (by linarith)
  refine ⟨max M L, lt_max_of_lt_left hM, ?_⟩
  filter_upwards [hF, hfF] with z hz hzz
  intro x hx
  have hxM := (le_max_left _ _).trans hx
  have hxL := (le_max_right _ _).trans hx
  have hx0 := hM.trans_le hxM
  have h1 := (le_div_iff₀ (sq_pos_of_pos hx0)).mp (hz x hxM)
  have h2 : 0 ≤ f z x * x - 2 * primitive f z x := by
    have h := (le_div_iff₀ (Real.rpow_pos_of_pos hx0 τ)).mp (hzz x hxL)
    exact (mul_nonneg (by linarith : 0 ≤ β - β / 2) (Real.rpow_nonneg hx0.le τ)).trans h
  apply le_of_mul_le_mul_right _ hx0
  linarith only [h1, h2]

end

end OMA.R_arxiv_1909_04872_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1909.04872.R1.H2.lean (via LTS Wiki)

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Sing
open OMA.S_arxiv_1909_04872

section

open Metric
variable {n : ℕ}

structure Dom (n : ℕ) where
  Ω : Set (Space n)
  hn : 2 ≤ n
  reg : IsC2Domain Ω

abbrev grad := @OMA.S_arxiv_1909_04872.gradient n
abbrev Sc (n : ℕ) := Space n → ℝ
abbrev Vec (n : ℕ) := Space n → Space n
abbrev L {X : Type} [MeasurableSpace X] (μ : Measure X) (E : Type)
    [NormedAddCommGroup E] := Lp E 2 μ
abbrev N {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E] (μ : Measure X)
    (f : X → E) := lpNorm f 2 μ

namespace Dom
variable (D : Dom n)

lemma op : IsOpen D.Ω := D.reg.1
lemma bd : Bornology.IsBounded D.Ω := D.reg.2.2.1
lemma ms : MeasurableSet D.Ω := D.op.measurableSet
lemma ne : D.Ω.Nonempty := D.reg.2.1.nonempty
lemma cp : IsCompact (closure D.Ω) := D.bd.isCompact_closure
abbrev μ := volume.restrict D.Ω
instance fin : IsFiniteMeasure D.μ :=
  ⟨by rw [Measure.restrict_apply_univ]; exact D.bd.measure_lt_top⟩
lemma ae : ∀ᵐ x ∂D.μ, x ∈ D.Ω := ae_restrict_mem D.ms

def d (x : Space n) := infDist x (frontier D.Ω)
lemma dc : Continuous D.d := continuous_infDist_pt _
lemma dn (x) : 0 ≤ D.d x := infDist_nonneg
lemma fn : (frontier D.Ω).Nonempty := by
  have hn := D.hn
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  exact nonempty_frontier_iff.mpr
    ⟨D.ne,fun e => NormedSpace.unbounded_univ ℝ (Space n) (e ▸ D.bd)⟩
lemma pos {x} (hx : x ∈ D.Ω) : 0 < D.d x :=
  (isClosed_frontier.notMem_iff_infDist_pos D.fn).mp fun h => h.2 (D.op.interior_eq.symm ▸ hx)
lemma dp : ∀ᵐ x ∂D.μ, 0 < D.d x := D.ae.mono fun _ hx => D.pos hx
lemma dup : ∃ M : ℝ, 1 ≤ M ∧ ∀ᵐ x ∂D.μ, D.d x ≤ M :=
  (OMA.R_arxiv_1909_04872_R1.distance_control D.hn D.reg).2.2.2.2

abbrev U : TopologicalSpace.Opens (Space n) := ⟨D.Ω,D.op⟩
abbrev Test := TestFunction D.U ℝ ⊤

end Dom

variable {D : Dom n}

lemma fderiv_grad (u : Sc n) (x v : Space n) :
    fderiv ℝ u x v = ⟪grad u x,v⟫ := by
  let f := fderiv ℝ u x
  have eq : f = innerSL ℝ (grad u x) := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
    intro i
    simp [f,grad,OMA.S_arxiv_1909_04872.gradient,EuclideanSpace.inner_single_right]
  exact congrArg (fun l : Space n →L[ℝ] ℝ => l v) eq

lemma norm_fderiv_grad (u : Sc n) (x : Space n) :
    ‖fderiv ℝ u x‖ = ‖grad u x‖ := by
  have e : fderiv ℝ u x = InnerProductSpace.toDual ℝ (Space n) (grad u x) := by
    ext v
    rw [fderiv_grad,InnerProductSpace.toDual_apply_apply]
  rw [e,LinearIsometryEquiv.norm_map]

lemma grad_ct {u : Sc n} (h : ContDiff ℝ 1 u) : Continuous (grad u) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp (f:=fun x i => fderiv ℝ u x (EuclideanSpace.single i 1))
  exact continuous_pi fun i => (h.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma grad_ts (u : Sc n) : tsupport (grad u) ⊆ tsupport u := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra e
  have f : fderiv ℝ u x = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => e (tsupport_fderiv_subset ℝ h))
  exact hx (by ext; simp [grad,OMA.S_arxiv_1909_04872.gradient,f])

namespace Dom
variable {D : Dom n} (v : D.Test)
lemma tm (p : ℝ≥0∞) : MemLp v p D.μ :=
  v.continuous.memLp_of_hasCompactSupport v.hasCompactSupport
lemma gm : MemLp (grad v) 2 D.μ :=
  (grad_ct (v.contDiff.of_le (by simp))).memLp_of_hasCompactSupport
    (v.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (grad_ts _))
end Dom
end

section
section
variable {X E F : Type} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedAddCommGroup F]
abbrev ML (μ : Measure X) (f : X → E) := MemLp f 2 μ
variable {u : X → E} {v : X → F}

lemma nn (μ : Measure X) (u : X → E) : 0 ≤ N μ u := by
  unfold N lpNorm
  split <;> positivity

lemma nm (h : ML μ u) : ‖h.toLp u‖ = N μ u :=
  (Lp.norm_toLp _ _).trans (toReal_eLpNorm h.1)

lemma nlp (u : L μ E) : N μ u = ‖u‖ := by
  rw [← nm (Lp.memLp u), Lp.toLp_coeFn]

lemma nsq (h : ML μ u) : N μ u ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  have e : N μ u = N μ (fun x => ‖u x‖) := by
    rw [← nm h,← nm h.norm, Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm]
  rw [e,← nm h.norm,← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.norm.coeFn_toLp] with x hx
  rw [Real.inner_apply,hx,sq]

lemma nmono (hu : ML μ u) (hv : ML μ v) (h : ∀ᵐ x ∂μ, ‖u x‖ ≤ ‖v x‖) :
    N μ u ≤ N μ v := by
  rw [← nm hu,← nm hv,Lp.norm_toLp,Lp.norm_toLp]
  exact ENNReal.toReal_mono hv.2.ne (eLpNorm_mono_ae h)

lemma nsub {w : X → E} (hu : ML μ u) (hw : ML μ w) :
    N μ (u-w) ≤ N μ u + N μ w := by
  rw [← nm (hu.sub hw),← nm hu,← nm hw,MemLp.toLp_sub]
  exact norm_sub_le _ _

end

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}

lemma n2_eq (hf : ML μ f) : N μ f ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← nm hf,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [Real.inner_apply,hx,sq]

lemma n2_ip (hf : ML μ f) (hg : ML μ g) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [Real.inner_apply,hx,hy]

lemma n2_mul (hf : ML μ f) (hg : ML μ g) :
    |∫ x, f x * g x ∂μ| ≤ N μ f * N μ g := by
  rw [← n2_ip hf hg, ← nm hf, ← nm hg]
  exact abs_real_inner_le_norm _ _

lemma n2_restrict (hf : ML μ f) (s : Set X) : N (μ.restrict s) f ≤ N μ f := by
  unfold N
  rw [← toReal_eLpNorm (hf.restrict s).1,← toReal_eLpNorm hf.1]
  exact ENNReal.toReal_mono hf.2.ne (eLpNorm_mono_measure _ Measure.restrict_le_self)

end
end

section
open Metric
variable {n : ℕ}
structure Cutoff (a : Sc n) : Prop where
  cd : ContDiff ℝ 1 a
  cs : HasCompactSupport a
  rng : ∀ x, a x ∈ Icc (0:ℝ) 1

lemma glue (s : Set (Space n)) (hc : IsCompact s) (P : Sc n → Prop)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b))
    (loc : ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∀ φ : Sc n, Cutoff φ → tsupport φ ⊆ U → P φ) :
    ∃ θ : Sc n, (∀ x ∈ s, θ x = 1) ∧ P θ := by
  let R := fun a : Sc n => ∀ x, a x ∈ Icc (0:ℝ) 1
  let p := fun t : Set (Space n) => ∃ θ : Sc n,
      ContDiff ℝ 1 θ ∧ R θ ∧ (∀ x ∈ t, θ x = 1) ∧
      ∀ a : Sc n, ContDiff ℝ 1 a → R a → P (a*θ)
  suffices h : p s by
    obtain ⟨θ,_,_,e,f⟩ := h
    exact ⟨θ,e,by simpa using f 1 contDiff_const (fun _ => ⟨zero_le_one,le_rfl⟩)⟩
  have mul {a b : Sc n} (h : R a) (k : R b) : R (a*b) := fun x =>
    ⟨mul_nonneg (h x).1 (k x).1,mul_le_one₀ (h x).2 (k x).1 (k x).2⟩
  refine hc.induction_on (p:=p) ⟨0,contDiff_const,fun _ => ⟨le_rfl,zero_le_one⟩,
    by simp,fun a _ _ => by simpa using zero⟩ ?_ ?_ ?_
  · rintro t u h ⟨θ,hθ,k,e,f⟩
    exact ⟨θ,hθ,k,fun x hx => e x (h hx),f⟩
  · rintro t u ⟨a,ha,ka,ea,fa⟩ ⟨b,hb,kb,eb,fb⟩
    have j : R (1-a) := fun x => ⟨sub_nonneg.mpr (ka x).2,sub_le_self _ (ka x).1⟩
    refine ⟨a+(1-a)*b,ha.add ((contDiff_const.sub ha).mul hb),?_,?_,?_⟩
    · intro x
      refine ⟨add_nonneg (ka x).1 (mul j kb x).1,?_⟩
      exact (add_le_add_right (mul_le_of_le_one_right (j x).1 (kb x).2) _).trans_eq
        (add_sub_cancel _ _)
    · rintro x (hx|hx)
      · simp [ea _ hx]
      · simp [eb _ hx]
    intro c h k
    rw [mul_add,← mul_assoc]
    exact add _ _ (fa _ h k) (fb _ (h.mul (contDiff_const.sub ha)) (mul k j))
  · intro x hx
    obtain ⟨U,hU,H⟩ := loc x hx
    obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
    let b : ContDiffBump x := ⟨r/2,r,by linarith,by linarith⟩
    exact ⟨ball x b.rIn,mem_nhdsWithin_of_mem_nhds
        (ball_mem_nhds _ b.rIn_pos),b,b.contDiff,fun _ => ⟨b.nonneg,b.le_one⟩,
        fun _ h => (b.eventuallyEq_one_of_mem_ball h).self_of_nhds,
      fun a ha k => H (a*b) ⟨ha.mul b.contDiff,b.hasCompactSupport.mul_left,
        mul k (fun _ => ⟨b.nonneg,b.le_one⟩)⟩
        (tsupport_mul_subset_right.trans (by rw [b.tsupport_eq];exact hsub))⟩
end

section
open Metric
variable {n : ℕ}
namespace Dom
variable {D : Dom n} {x : Space n}

lemma smooth_mul {f g : Sc n} (h : ContDiff ℝ 1 f)
    (hg : ∀ y ∈ tsupport f, ContDiffAt ℝ 1 g y) : ContDiff ℝ 1 (f*g) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ tsupport f
  · exact h.contDiffAt.mul (hg y hy)
  · refine (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_tsupport f |>.isOpen_compl.mem_nhds hy] with z hz
    simp [image_eq_zero_of_notMem_tsupport (show z ∉ tsupport f from hz)]

lemma choose_defining (h : x ∈ frontier D.Ω) :
    ∃ r : Sc n, ContDiff ℝ 1 r ∧ fderiv ℝ r x ≠ 0 ∧
      (∀ᶠ y in 𝓝 x, y ∈ D.Ω → 0 < r y) ∧ (∀ y ∈ frontier D.Ω, r y = 0) ∧
      HasCompactSupport r := by
  obtain ⟨V,g,o,xV,c,_,d,e⟩ := D.reg.2.2.2 x h
  obtain ⟨a,p,s⟩ := nhds_basis_closedBall.mem_iff.mp (o.mem_nhds xV)
  let b : ContDiffBump x := ⟨a/2,a,by linarith,by linarith⟩
  have k : tsupport (b : Sc n) ⊆ V := by rw [b.tsupport_eq];exact s
  have b1 : (b : Sc n) =ᶠ[𝓝 x] 1 :=
    b.eventuallyEq_one_of_mem_ball (mem_ball_self b.rIn_pos)
  let r := (b : Sc n)*(-g)
  have eq : r =ᶠ[𝓝 x] -g := by filter_upwards [b1] with y hy; simp [r,hy]
  refine ⟨r,smooth_mul b.contDiff (fun y hy =>
    ((c.contDiffAt (o.mem_nhds (k hy))).of_le (by norm_num)).neg),?_,?_,?_,b.hasCompactSupport.mul_right⟩
  · rw [eq.fderiv_eq, fderiv_neg]
    exact neg_ne_zero.mpr d
  · filter_upwards [o.mem_nhds xV,eq] with y hy he
    intro hz
    rw [he,Pi.neg_apply]
    exact neg_pos.mpr ((e y hy).mp hz)
  · intro y hy
    by_cases hb : y ∈ tsupport (b : Sc n)
    · have v := k hb
      have l : 0 ≤ g y := le_of_not_gt fun h' => hy.2
        (D.op.interior_eq.symm ▸ (e y v).mpr h')
      have u : g y ≤ 0 := by
        by_contra! h'
        have ev : ∀ᶠ z in 𝓝 y, z ∈ V ∧ 0 < g z :=
          (eventually_mem_set.mpr (o.mem_nhds v)).and
            ((c.continuousOn.continuousAt (o.mem_nhds v)).eventually (lt_mem_nhds h'))
        obtain ⟨z,⟨zv,zp⟩,zm⟩ := mem_closure_iff_nhds.mp hy.1 _ ev
        exact zp.not_gt ((e z zv).mp zm)
      simp [r,le_antisymm u l]
    · simp [r,image_eq_zero_of_notMem_tsupport hb]

lemma local_rho (hx : x ∈ closure D.Ω) :
    ∃ (r : Sc n) (v : Space n), ContDiff ℝ 1 r ∧
    ∀ᶠ y in 𝓝 x, 1 ≤ fderiv ℝ r y v ∧ (y ∈ D.Ω → 0 < r y ∧ r y ≤ D.d y) := by
  by_cases h : x ∈ D.Ω
  · have hn := D.hn
    let i : Fin n := ⟨0,by omega⟩
    let l : Space n →L[ℝ] ℝ := EuclideanSpace.proj i
    let r := fun y => l y + (D.d x/2-l x)
    have c : ContDiff ℝ 1 r := l.contDiff.add contDiff_const
    refine ⟨r, EuclideanSpace.single i 1,c,?_⟩
    have a := D.pos h
    have k : 0 < r x := by unfold r;linarith
    have j : r x < D.d x := by unfold r;linarith
    filter_upwards [c.continuous.continuousAt.eventually (lt_mem_nhds k),
      (isOpen_lt c.continuous D.dc).mem_nhds j] with y hy hy'
    refine ⟨?_,fun _ => ⟨hy,le_of_lt hy'⟩⟩
    rw [show fderiv ℝ r y = l from (l.hasFDerivAt.add_const _).fderiv]
    simp [l]
  have y : x ∈ frontier D.Ω := ⟨hx,fun z => h (interior_subset z)⟩
  obtain ⟨r,c,b,p,e,cs⟩ := choose_defining y
  obtain ⟨K,k⟩ := ContDiff.lipschitzWith_of_hasCompactSupport cs c one_ne_zero
  let a := ((K:ℝ)+1)⁻¹
  have ha : 0 < a := by unfold a;positivity
  let w : Sc n := fun z => a*r z
  have cw : ContDiff ℝ 1 w := contDiff_const.mul c
  obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp b
  have hne : fderiv ℝ w x v ≠ 0 := by
    unfold w
    rw [fderiv_const_mul (c.differentiable one_ne_zero x)]
    exact mul_ne_zero ha.ne' hv
  let u := (2/fderiv ℝ w x v) • v
  have hw : 1 < fderiv ℝ w x u := by
    unfold u
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hne]
    norm_num
  refine ⟨w,u,cw,?_⟩
  filter_upwards [p,((cw.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const (y:=u))).continuousAt.eventually (lt_mem_nhds hw)] with z hz he
  refine ⟨le_of_lt he,fun zΩ => ⟨mul_pos ha (hz zΩ),?_⟩⟩
  obtain ⟨t,ht,eq⟩ := isClosed_frontier.exists_infDist_eq_dist D.fn z
  have g := k.dist_le_mul z t
  rw [e t ht,dist_zero_right,Real.norm_eq_abs,abs_of_pos (hz zΩ),← eq] at g
  unfold w a d
  exact (inv_mul_le_iff₀ (by positivity : 0 < (K:ℝ)+1)).mpr
    (by linarith [infDist_nonneg (x:=z) (s:=frontier D.Ω)])
end Dom
end

section
variable {n : ℕ}

section
variable {X F : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  [NormedAddCommGroup F]

lemma down {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hq : q ≠ ⊤) (hpq : p ≤ q) {u : X → F} (h : MemLp u q μ) :
    lpNorm u p μ ≤ lpNorm u q μ * (μ.real univ) ^ (1/p.toReal - 1/q.toReal) := by
  have b := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq h.1
  have hfin : μ univ ^ (1/p.toReal - 1/q.toReal) ≠ ⊤ := by
    have e := hp0
    have := ENNReal.toReal_mono hq hpq
    have ep := ENNReal.toReal_pos e (ne_top_of_le_ne_top hq hpq)
    have eq := ENNReal.toReal_pos (ne_of_gt ((pos_of_ne_zero e).trans_le hpq)) hq
    exact ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le ep this)) (measure_ne_top _ _)
  have r := ENNReal.toReal_mono (ENNReal.mul_ne_top h.2.ne hfin) b
  rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow,toReal_eLpNorm h.1,toReal_eLpNorm h.1] at r
  exact r
end

namespace Dom
variable (D : Dom n)

lemma exponents (hn : 2 ≤ n) :
    ∃ p q : ℝ, 1 < p ∧ p ≤ 2 ∧ 2 < q ∧ q⁻¹ = p⁻¹ - (n:ℝ)⁻¹ := by
  have h : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have a : 0 < (n:ℝ) := by linarith
  have b : 0 < (n:ℝ)-1 := by linarith
  refine ⟨2*n/(n+1),2*n/(n-1),?_,?_,?_,?_⟩
  · rw [lt_div_iff₀ (by positivity)];linarith
  · rw [div_le_iff₀ (by positivity)];linarith
  · rw [lt_div_iff₀ b];linarith
  · field_simp;ring

def Sq (q C : ℝ) : Prop :=
  2 < q ∧ 0 < C ∧ ∀ v : D.Test, lpNorm v (ENNReal.ofReal q) D.μ ≤ C * N D.μ (grad v)

lemma sob : ∃ q C, D.Sq q C := by
  obtain ⟨p,q,a,b,c,e⟩ := exponents D.hn
  have hp : 0 < p := by linarith
  have hq : 0 < q := by linarith
  have dim : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hn := D.hn
  have dimpos : 0 < Module.finrank ℝ (Space n) := by omega
  have hp' : 1 ≤ p.toNNReal := by exact_mod_cast
    (show (1:ℝ) ≤ (p.toNNReal:ℝ) by rw [Real.coe_toNNReal _ hp.le];exact a.le)
  have he : (q.toNNReal : ℝ)⁻¹ = (p.toNNReal : ℝ)⁻¹ -
      (Module.finrank ℝ (Space n) : ℝ)⁻¹ := by
    simpa only [Real.coe_toNNReal _ hp.le,Real.coe_toNNReal _ hq.le,dim] using e
  let S := SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Space n)) (p.toNNReal : ℝ)
  let M := (D.μ.real univ) ^ (1/(ENNReal.ofReal p).toReal - 1/(2:ℝ≥0∞).toReal)
  have hm : 0 ≤ M := by unfold M;positivity
  refine ⟨q,S*M+1,c,by positivity,fun v => ?_⟩
  have g := gm v
  have hf : MemLp (fderiv ℝ v) 2 D.μ :=
    g.mono ((v.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable)
      (.of_forall fun x => (norm_fderiv_grad v x).le)
  have le : ENNReal.ofReal p ≤ 2 := by exact_mod_cast ENNReal.ofReal_le_ofReal b
  have bnd : eLpNorm v (ENNReal.ofReal q) D.μ ≤
      (S:ℝ≥0∞) * eLpNorm (fderiv ℝ v) (ENNReal.ofReal p) D.μ := by
    refine (eLpNorm_mono_measure _ (Measure.restrict_le_self
      (μ:=volume) (s:=D.Ω))).trans ?_
    unfold μ
    rw [eLpNorm_restrict_eq_of_support_subset (f:=fderiv ℝ v) (s:=D.Ω) (((subset_tsupport _).trans
      (tsupport_fderiv_subset ℝ)).trans v.tsupport_subset)]
    exact eLpNorm_le_eLpNorm_fderiv_of_eq (p:=p.toNNReal) (p':=q.toNNReal) volume (v.contDiff.of_le (by simp))
      v.hasCompactSupport hp' dimpos he
  have k := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (hf.mono_exponent le).2.ne) bnd
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal,toReal_eLpNorm (tm v (ENNReal.ofReal q)).1,toReal_eLpNorm hf.1] at k
  have nd : N D.μ (fderiv ℝ v) ≤ N D.μ (grad v) :=
    nmono hf g (.of_forall fun x => (norm_fderiv_grad v x).le)
  have r := down (by positivity) (by norm_num) le hf
  exact k.trans ((mul_le_mul_of_nonneg_left
    (r.trans (mul_le_mul_of_nonneg_right nd hm)) S.coe_nonneg).trans
      (by nlinarith [nn D.μ (grad v)]))

lemma pc : ∃ C : ℝ, 0 < C ∧ ∀ v : D.Test, N D.μ v ≤ C * N D.μ (grad v) := by
  obtain ⟨q,C,c,hc,s⟩ := D.sob
  let M := (D.μ.real univ) ^ (1/(2:ℝ≥0∞).toReal - 1/(ENNReal.ofReal q).toReal)
  have hm : 0 ≤ M := by unfold M;positivity
  have b : (2:ℝ≥0∞) ≤ ENNReal.ofReal q := by exact_mod_cast ENNReal.ofReal_le_ofReal c.le
  refine ⟨C*M+1,by positivity,fun v => ?_⟩
  exact (down (by norm_num) ENNReal.ofReal_ne_top b (tm v _)).trans
    ((mul_le_mul_of_nonneg_right (s v) hm).trans (by nlinarith [nn D.μ (grad v)]))
end Dom
end

section
variable {n : ℕ} {u r : Sc n} {x : Space n}
def dd (v : Space n) (u : Sc n) (x : Space n) := fderiv ℝ u x v

lemma dd_ct (c : ContDiff ℝ 1 u) (v : Space n) : Continuous (dd v u) :=
  (c.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma dd_support (v : Space n) (u : Sc n) : tsupport (dd v u) ⊆ tsupport u :=
  tsupport_fderiv_apply_subset ℝ _

lemma dd_cs (h : HasCompactSupport u) (v : Space n) : HasCompactSupport (dd v u) :=
  h.of_isClosed_subset (isClosed_tsupport _) (dd_support _ _)

lemma dd_mul (c : ContDiff ℝ 1 u) (e : ContDiff ℝ 1 r) (v x : Space n) :
    dd v (u*r) x = u x * dd v r x + r x * dd v u x := by
  unfold dd
  rw [fderiv_mul (c.differentiable one_ne_zero x) (e.differentiable one_ne_zero x)]
  simp

lemma dd_int (c : ContDiff ℝ 1 u) (h : HasCompactSupport u) (v : Space n) :
    Integrable (dd v u) := (dd_ct c v).integrable_of_hasCompactSupport (dd_cs h v)

lemma dd_zero (c : ContDiff ℝ 1 u) (h : HasCompactSupport u) (v : Space n) :
    (∫ x, dd v u x) = 0 := by
  have f : Differentiable ℝ (fun _ : Space n => (1:ℝ)) := differentiable_const _
  have q := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ:=volume) (v:=v) (f:=fun _ : Space n => (1:ℝ)) (g:=u)
    (by simp) (by simpa only [one_mul] using! dd_int c h v)
    (by simpa only [one_mul] using c.continuous.integrable_of_hasCompactSupport h)
    (fun x _ => f x) (fun x _ => c.differentiable one_ne_zero x)
  simpa [dd] using q

lemma dd_bd (v : Space n) (u : Sc n) (x) :
    |dd v u x| ≤ ‖v‖ * ‖grad u x‖ := by
  rw [dd,fderiv_grad,mul_comm]
  exact abs_real_inner_le_norm _ _

lemma over_cd (c : ContDiff ℝ 1 u) (cr : ContDiff ℝ 1 r)
    (hp : ∀ x ∈ tsupport u, 0 < r x) : ContDiff ℝ 1 (u/r) := by
  rw [div_eq_mul_inv]
  exact Dom.smooth_mul c (g:=r⁻¹) (fun x hx => cr.contDiffAt.inv (hp x hx).ne')

lemma hardy_local (v : Space n) (c : ContDiff ℝ 1 u) (h : HasCompactSupport u)
    (cr : ContDiff ℝ 1 r) (hp : ∀ x ∈ tsupport u, 0 < r x)
    (hl : ∀ x ∈ tsupport u, 1 ≤ dd v r x) :
    N volume (u/r) ≤ 2*N volume (dd v u) := by
  let a := u/r
  have ca := over_cd c cr hp
  have ha : HasCompactSupport a := by
    rw [show a = u*r⁻¹ from div_eq_mul_inv _ _]
    exact h.mul_right
  have ma : ML volume a := ca.continuous.memLp_of_hasCompactSupport ha
  have md : ML volume (dd v u) := (dd_ct c v).memLp_of_hasCompactSupport (dd_cs h v)
  have e : r*a = u := by
    funext x
    by_cases b : x ∈ tsupport u
    · exact mul_div_cancel₀ (u x) (hp x b).ne'
    · simp [a,image_eq_zero_of_notMem_tsupport b]
  have bound (x : Space n) :
      a x ^ 2 ≤ 4*(dd v u x)^2 - 2*dd v (u*a) x := by
    have dl : dd v u x = r x * dd v a x + a x * dd v r x :=
      (congrArg (fun t => dd v t x) e.symm).trans (dd_mul cr ca v x)
    have ee : u x = r x * a x := congrFun e.symm x
    have da := dd_mul c ca v x
    have k : a x ^ 2 ≤ dd v r x * a x ^ 2 := by
      by_cases b : x ∈ tsupport u
      · exact le_mul_of_one_le_left (sq_nonneg _) (hl x b)
      · simp [a,image_eq_zero_of_notMem_tsupport b]
    have z : dd v (u*a) x = 2*a x*dd v u x - dd v r x*a x^2 := by
      rw [da,dl,ee]
      ring
    rw [z]
    nlinarith only [k,sq_nonneg (2*dd v u x - a x)]
  have it := integral_mono ma.integrable_sq
    ((md.integrable_sq.const_mul 4).sub ((dd_int (c.mul ca) h.mul_right v).const_mul 2)) bound
  simp only [Pi.sub_apply] at it
  rw [integral_sub (md.integrable_sq.const_mul _) ((dd_int (c.mul ca) h.mul_right v).const_mul _),
    integral_const_mul,integral_const_mul,dd_zero (c.mul ca) h.mul_right,
    ← n2_eq ma,← n2_eq md] at it
  change N volume a ≤ _
  nlinarith only [nn volume (dd v u),it]
end

section
variable {n : ℕ}

section
variable {X E F : Type} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
  [NormedAddCommGroup F] {v : X → E} {w : X → F}

lemma dom_norm {C : ℝ} (c : 0 ≤ C) (h : AEStronglyMeasurable v μ) (m : ML μ w)
    (b : ∀ᵐ x ∂μ, ‖v x‖ ≤ C * ‖w x‖) : ML μ v ∧ N μ v ≤ C*N μ w := by
  have g := m.norm.const_mul C
  have a : ML μ v := g.mono' h b
  have l := nmono a g (b.mono fun x hx => hx.trans (le_abs_self _))
  have e : N μ (fun x => C * ‖w x‖) = C*N μ w := by
    rw [show (fun x => C * ‖w x‖) = C • (fun x => ‖w x‖) from rfl]
    simp only [N,lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg c]
    rw [← toReal_eLpNorm m.norm.1,eLpNorm_norm,toReal_eLpNorm m.1]
  exact ⟨a,l.trans_eq e⟩

lemma n_same {s : Set X} (m : ML μ v) (a : Function.support v ⊆ s) :
    N (μ.restrict s) v = N μ v := by
  unfold N
  rw [← toReal_eLpNorm (m.restrict s).1,← toReal_eLpNorm m.1,eLpNorm_restrict_eq_of_support_subset a]
end

namespace Dom
variable {D : Dom n}

def HardOn (D : Dom n) (η : Sc n) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ u : D.Test,
    ML D.μ ((η*⇑u)/D.d) ∧ N D.μ ((η*⇑u)/D.d) ≤ C*N D.μ (grad u)

set_option maxHeartbeats 600000 in
lemma hard_patch {η r : Sc n} {v : Space n} (a : Cutoff η) (c : ContDiff ℝ 1 r)
    (h : ∀ x ∈ tsupport η, 1 ≤ dd v r x ∧ (x ∈ D.Ω → 0 < r x ∧ r x ≤ D.d x)) :
    D.HardOn η := by
  obtain ⟨C,p,pc⟩ := D.pc
  obtain ⟨M,b⟩ := D.cp.exists_bound_of_continuousOn (dd_ct a.cd v).continuousOn
  refine ⟨2*(‖v‖ + |M| * C),by positivity,fun u => ?_⟩
  let t := η * ⇑u
  have cu : ContDiff ℝ 1 ⇑u := u.contDiff.of_le (by simp)
  have ct : ContDiff ℝ 1 t := a.cd.mul cu
  have ht : HasCompactSupport t := a.cs.mul_right
  have ts : tsupport t ⊆ D.Ω := tsupport_mul_subset_right.trans u.tsupport_subset
  have tp (x) (hx : x ∈ tsupport t) := (h x (tsupport_mul_subset_left hx)).2 (ts hx)
  have tr := fun x hx => (tp x hx).1
  have mr : ML volume (t/r) :=
    (over_cd ct c tr).continuous.memLp_of_hasCompactSupport (by
      rw [div_eq_mul_inv]; exact ht.mul_right)
  have l := hardy_local v ct ht c tr (fun x hx => (h x (tsupport_mul_subset_left hx)).1)
  have j : ML volume (dd v t) := (dd_ct ct v).memLp_of_hasCompactSupport (dd_cs ht v)
  rw [← n_same j ((subset_tsupport _).trans ((dd_support v t).trans ts))] at l
  have g : ∀ᵐ x ∂D.μ, ‖(t/D.d) x‖ ≤ ‖(t/r) x‖ := by
    filter_upwards with x
    by_cases u : x ∈ tsupport t
    · have k := tp x u
      simp only [Pi.div_apply,norm_div,Real.norm_eq_abs,abs_of_pos k.1,
        abs_of_pos (k.1.trans_le k.2)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) k.1 k.2
    · simp [image_eq_zero_of_notMem_tsupport u]
  have m := (mr.restrict D.Ω).mono ((ct.continuous.measurable.div D.dc.measurable).aestronglyMeasurable) g
  refine ⟨m, (nmono m (mr.restrict D.Ω) g).trans ((n2_restrict mr D.Ω).trans (l.trans ?_))⟩
  have a1 := dom_norm (v:=η*(dd v ⇑u)) (norm_nonneg v)
    (a.cd.continuous.mul (dd_ct cu v)).aestronglyMeasurable (gm u) (by
      filter_upwards with x
      rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (a.rng x).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (a.rng x).2).trans (dd_bd _ _ _))
  have a2 := dom_norm (v:=⇑u*(dd v η)) (abs_nonneg M)
    (u.continuous.mul (dd_ct a.cd v)).aestronglyMeasurable (tm u 2) (by
      filter_upwards [D.ae] with x hx
      rw [Pi.mul_apply,norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right ((b x (subset_closure hx)).trans (le_abs_self _)) (norm_nonneg _))
  have ee : dd v t = η*(dd v ⇑u) + ⇑u*(dd v η) := funext (dd_mul a.cd cu v)
  rw [ee]
  have s := lpNorm_add_le a1.1 (g:=⇑u*(dd v η)) (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have z := a2.2.trans (mul_le_mul_of_nonneg_left (pc u) (abs_nonneg M))
  apply le_trans (mul_le_mul_of_nonneg_left (s.trans (add_le_add a1.2 z)) (by norm_num : (0:ℝ) ≤ 2))
  apply le_of_eq;ring

lemma hardy (D : Dom n) : ∃ C : ℝ, 0 < C ∧ ∀ u : D.Test, ML D.μ (⇑u/D.d) ∧
    N D.μ (⇑u/D.d) ≤ C*N D.μ (grad u) := by
  have h0 : D.HardOn 0 := by
    exact ⟨0,le_rfl,fun u => by simp [N,ML,div_eq_mul_inv]⟩
  have add (a b : Sc n) (h : D.HardOn a) (k : D.HardOn b) : D.HardOn (a+b) := by
    obtain ⟨C,c,p⟩ := h
    obtain ⟨B,f,t⟩ := k
    refine ⟨C+B,add_nonneg c f,fun u => ?_⟩
    have e (s t : Sc n) : (s+t)/D.d = s/D.d + t/D.d := by ext x; simp [add_div]
    rw [add_mul,e,add_mul]
    exact ⟨(p u).1.add (t u).1,(lpNorm_add_le (p u).1 (by norm_num)).trans
      (add_le_add (p u).2 (t u).2)⟩
  have loc (x) (hx : x ∈ closure D.Ω) :
      ∃ U ∈ 𝓝 x, ∀ φ : Sc n, Cutoff φ → tsupport φ ⊆ U → D.HardOn φ := by
    obtain ⟨r,v,c,h⟩ := local_rho hx
    exact ⟨_,h,fun φ a s => hard_patch (v:=v) a c (fun y hy => s hy)⟩
  obtain ⟨θ,e,C,c,p⟩ := glue _ D.cp _ h0 add loc
  refine ⟨C+1,by positivity,fun u => ?_⟩
  have eq : θ*⇑u = ⇑u := by
    ext x
    by_cases a : x ∈ D.Ω
    · simp [e x (subset_closure a)]
    · simp [image_eq_zero_of_notMem_tsupport (fun h => a (u.tsupport_subset h))]
  have b := p u
  rw [eq] at b
  exact ⟨b.1,b.2.trans (mul_le_mul_of_nonneg_right (by linarith) (nn _ _))⟩
end Dom
end

section

def kernel (γ ε t : ℝ) : ℝ := (t^2+ε)^(-γ/2)
def prim (γ ε t : ℝ) : ℝ := t * kernel γ ε t

variable {γ ε t : ℝ}

lemma kp (γ : ℝ) (he : 0 < ε) (t) : 0 < kernel γ ε t :=
  Real.rpow_pos_of_pos (by positivity) _

lemma kc (γ : ℝ) (he : 0 < ε) : ContDiff ℝ 1 (kernel γ ε) := by
  unfold kernel
  exact ((contDiff_id.pow 2).add contDiff_const).rpow_const_of_ne
    (fun x => (show x^2+ε ≠ 0 by positivity))

lemma prim_cd (γ : ℝ) (he : 0 < ε) : ContDiff ℝ 1 (prim γ ε) :=
  contDiff_id.mul (kc γ he)

lemma prim_der (g : γ ∈ Ioo (0:ℝ) 1) (he : 0 < ε) (t : ℝ) :
    ∃ a, (1-γ)*kernel γ ε t ≤ a ∧ HasDerivAt (prim γ ε) a t := by
  have h : 0 < t^2+ε := by positivity
  have der := (hasDerivAt_id' t).mul
    ((((hasDerivAt_id' t).pow 2).add_const ε).rpow_const (p := -γ/2) (Or.inl h.ne'))
  refine ⟨_,?_,der⟩
  simp only [kernel,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,one_mul]
  rw [Real.rpow_sub_one h.ne']
  have le := mul_nonneg g.1.le he.le
  field_simp
  nlinarith only [le]

lemma prim_bound (g : γ ∈ Ioo (0:ℝ) 1) (he : ε ∈ Ioc (0:ℝ) 1)
    {M : ℝ} (h : |t| ≤ M) : |prim γ ε t| ≤ (M^2+1)^((1-γ)/2) := by
  have p := he.1
  have pos : 0 < t^2+ε := by positivity
  rw [prim,abs_mul,abs_of_pos (kp γ p t)]
  calc
    _ ≤ (t^2+ε)^(1/(2:ℝ)) * kernel γ ε t := by
      apply mul_le_mul_of_nonneg_right _ (kp γ p t).le
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
    _ = (t^2+ε)^((1-γ)/2) := by
      rw [kernel,← Real.rpow_add pos]; congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow pos.le
      (add_le_add (by nlinarith [sq_abs t, abs_nonneg t]) he.2) (by linarith [g.2])

lemma kp_lim (γ : ℝ) (h : 0 < t) :
    Tendsto (fun ε => kernel γ ε t) (𝓝[>] (0:ℝ)) (𝓝 (t^(-γ))) := by
  have q : Tendsto (fun ε => t^2+ε) (𝓝[>] (0:ℝ)) (𝓝 (t^2)) := by
    simpa using (tendsto_const_nhds (x:=t^2)).add
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
  have k := q.rpow_const (p := -γ/2) (Or.inl (by positivity))
  have e : (t^2)^(-γ/2) = t^(-γ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul h.le]; congr 1; push_cast; ring
  exact e ▸ k
end

section
variable {n : ℕ} {γ : ℝ} {η r : Sc n} {v : Space n}

lemma prim_inc (c : ContDiff ℝ 1 r) (g : γ ∈ Ioo (0:ℝ) 1)
    {ε : ℝ} (he : 0 < ε) {x} (b : 1 ≤ dd v r x) :
    (1-γ)*kernel γ ε (r x) ≤ dd v (prim γ ε ∘ r) x := by
  obtain ⟨a,le,d⟩ := prim_der g he (r x)
  have gr := sub_nonneg.mpr g.2.le
  have e : dd v (prim γ ε ∘ r) x = a * dd v r x := by
    unfold dd
    rw [fderiv_comp x d.differentiableAt (c.differentiable one_ne_zero x),
      d.hasFDerivAt.fderiv]
    simp [mul_comm]
  rw [e]
  exact le.trans (le_mul_of_one_le_right ((mul_nonneg gr (kp γ he _).le).trans le) b)

lemma prim_budget (c : ContDiff ℝ 1 r) (g : γ ∈ Ioo (0:ℝ) 1)
    (a : Cutoff η) (h : ∀ x ∈ tsupport η, 1 ≤ dd v r x) :
    ∃ B : ℝ, ∀ ε ∈ Ioc (0:ℝ) 1,
      (∫ x, η x * kernel γ ε (r x)) ≤ B := by
  obtain ⟨M,k⟩ := a.cs.exists_bound_of_continuousOn c.continuous.continuousOn
  let C := (M^2+1)^((1-γ)/2)
  refine ⟨(C * ∫ x, |dd v η x|)/(1-γ),fun ε he => ?_⟩
  have cp := (prim_cd γ he.1).comp c
  have t := dd_int (a.cd.mul cp) a.cs.mul_right v
  have t₁ := (dd_int a.cd a.cs v).abs.const_mul C
  have i : Integrable (fun x => η x * kernel γ ε (r x)) :=
    (a.cd.continuous.mul ((kc γ he.1).continuous.comp c.continuous)).integrable_of_hasCompactSupport
      a.cs.mul_right
  apply (le_div_iff₀ (sub_pos.mpr g.2)).2
  rw [mul_comm,← integral_const_mul,← integral_const_mul,
    ← add_zero (∫ x, C * |dd v η x|),← dd_zero (a.cd.mul cp) a.cs.mul_right v,
    ← integral_add t₁ t]
  refine integral_mono (i.const_mul _) (t₁.add t) fun x => ?_
  change (1-γ)*(η x * kernel γ ε (r x)) ≤ C * |dd v η x| + dd v (η*(prim γ ε ∘ r)) x
  rw [dd_mul a.cd cp,Function.comp_apply]
  by_cases b : x ∈ tsupport η
  · have e := mul_le_mul_of_nonneg_left (prim_inc c g he.1 (h x b)) (a.rng x).1
    have o : |prim γ ε (r x)| ≤ C :=
      prim_bound g he (by simpa only [Real.norm_eq_abs] using k x b)
    have z := (neg_le_abs (prim γ ε (r x)*dd v η x)).trans
      ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right o (abs_nonneg _)))
    linarith only [e,z]
  · simp [image_eq_zero_of_notMem_tsupport b,
      image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (dd v η) from
        fun p => b (dd_support _ _ p))]

namespace Dom
variable {D : Dom n}

lemma sing_patch (c : ContDiff ℝ 1 r) (g : γ ∈ Ioo (0:ℝ) 1)
    (a : Cutoff η)
    (h : ∀ x ∈ tsupport η, 1 ≤ dd v r x ∧ (x ∈ D.Ω → 0 < r x ∧ r x ≤ D.d x)) :
    Integrable (fun x => η x * D.d x ^ (-γ)) D.μ := by
  obtain ⟨B,hB⟩ := prim_budget (v:=v) c g a (fun x hx => (h x hx).1)
  let f := fun (ε : ℝ) x => η x * kernel γ ε (D.d x)
  apply memLp_one_iff_integrable.mp
  refine ⟨a.cd.continuous.aestronglyMeasurable.mul
    (D.dc.measurable.pow_const _).aestronglyMeasurable,lt_of_le_of_lt
    (Lp.eLpNorm_le_of_ae_tendsto (C:=ENNReal.ofReal B) (f:=f) (u:=𝓝[>] (0:ℝ)) ?_ ?_ ?_)
      ENNReal.ofReal_lt_top⟩
  · filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one)] with ε he
    have i : Integrable (fun x => η x * kernel γ ε (r x)) :=
      (a.cd.continuous.mul ((kc γ he.1).continuous.comp c.continuous)).integrable_of_hasCompactSupport
        a.cs.mul_right
    have b : ∀ᵐ x ∂D.μ, ‖f ε x‖ ≤ η x * kernel γ ε (r x) := by
      filter_upwards [D.ae] with x hx
      simp only [f,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (a.rng x).1 (kp γ he.1 _).le)]
      by_cases k : x ∈ tsupport η
      · obtain ⟨p,l⟩ := (h x k).2 hx
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by have := he.1; positivity)
            (add_le_add_left (by nlinarith) _) (by linarith [g.1])) (a.rng x).1
      · simp [image_eq_zero_of_notMem_tsupport k]
    refine (eLpNorm_mono_ae (g:=fun x => η x * kernel γ ε (r x))
      (b.mono fun x e => e.trans (le_abs_self _))).trans ?_
    apply le_trans (eLpNorm_mono_measure _ Measure.restrict_le_self)
    rw [eLpNorm_one_eq_lintegral_enorm,← ofReal_integral_norm_eq_lintegral_enorm i]
    apply ENNReal.ofReal_le_ofReal
    convert hB ε he using 1
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (a.rng x).1 (kp γ he.1 _).le)])
  · intro ε
    exact (a.cd.continuous.measurable.mul
      (((D.dc.measurable.pow_const (2:ℕ)).add_const ε).pow_const _)).aestronglyMeasurable
  · filter_upwards [D.dp] with x hx
    exact tendsto_const_nhds.mul (kp_lim γ hx)

lemma sing (D : Dom n) (g : γ ∈ Ioo (0:ℝ) 1) :
    Integrable (fun x => D.d x ^ (-γ)) D.μ := by
  let P := fun η : Sc n => Integrable (fun x => η x * D.d x ^ (-γ)) D.μ
  have add (a b : Sc n) (h : P a) (k : P b) : P (a+b) := by
    simpa only [P,Pi.add_apply,add_mul] using! h.add k
  have loc (x) (hx : x ∈ closure D.Ω) :
      ∃ U ∈ 𝓝 x, ∀ φ : Sc n, Cutoff φ → tsupport φ ⊆ U → P φ := by
    obtain ⟨r,v,c,h⟩ := local_rho hx
    exact ⟨_,h,fun φ a s => sing_patch (v:=v) c g a (fun y hy => s hy)⟩
  obtain ⟨θ,e,i⟩ := glue _ D.cp P (by simp [P]) add loc
  exact i.congr (D.ae.mono fun x hx => by simp [e x (subset_closure hx)])
end Dom
end

section

variable {n : ℕ}

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

lemma mult_exists (w : X → ℝ) (m : AEStronglyMeasurable w μ)
    (b : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂μ, |w x| ≤ C) :
    ∃ T : L μ ℝ →L[ℝ] L μ ℝ, ∀ u, ⇑(T u) =ᵐ[μ] w * ⇑u := by
  obtain ⟨C,c,h⟩ := b
  have aux (u : L μ ℝ) : ML μ (w * ⇑u) ∧ N μ (w * ⇑u) ≤ C*N μ ⇑u := by
    refine dom_norm c (m.mul (Lp.memLp u).1) (Lp.memLp u) ?_
    filter_upwards [h] with x hx
    rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  let p := fun u => (aux u).1.toLp _
  have e (u) : ⇑(p u) =ᵐ[μ] w * ⇑u := (aux u).1.coeFn_toLp
  let a : L μ ℝ →ₗ[ℝ] L μ ℝ :=
    { toFun := p
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [e (u+v),e u,e v,Lp.coeFn_add u v,Lp.coeFn_add (p u) (p v)]
          with x h₁ h₂ h₃ h₄ h₅
        simp only [h₁,h₅,Pi.add_apply,Pi.mul_apply,h₂,h₃,h₄,mul_add]
      map_smul' := by
        intro k u
        simp only [RingHom.id_apply]
        apply Lp.ext
        filter_upwards [e (k • u),e u,Lp.coeFn_smul k u,Lp.coeFn_smul k (p u)]
          with x a b c d
        simp only [a,d,Pi.smul_apply,Pi.mul_apply,c,b,smul_eq_mul,mul_left_comm] }
  have ha (u : L μ ℝ) : ‖a u‖ ≤ C * ‖u‖ := by
    change ‖(aux u).1.toLp _‖ ≤ _
    rw [nm,← nlp u]
    exact (aux u).2
  exact ⟨a.mkContinuous C ha,e⟩
end

namespace Dom
variable (D : Dom n)
lemma dist_exists :
    ∃ T : L D.μ ℝ →L[ℝ] L D.μ ℝ, ∀ u, ⇑(T u) =ᵐ[D.μ] D.d * ⇑u := by
  obtain ⟨C,p,h⟩ := D.dup
  exact mult_exists _ D.dc.aestronglyMeasurable
    ⟨C,by linarith,h.mono fun x hx => by rw [abs_of_nonneg (D.dn x)]; exact hx⟩

def T := D.dist_exists.choose
lemma t_ae (u) : ⇑(D.T u) =ᵐ[D.μ] D.d * ⇑u := D.dist_exists.choose_spec u
end Dom
end

section
variable {n : ℕ}
namespace Dom

variable {D : Dom n}

lemma grad_add (u v : D.Test) :
    grad ⇑(u+v) = grad u + grad v := by
  funext x
  apply ext_inner_right ℝ
  intro w
  rw [Pi.add_apply,inner_add_left,← fderiv_grad,← fderiv_grad,← fderiv_grad]
  change fderiv ℝ (⇑u + ⇑v) x w = _
  rw [fderiv_add (u.contDiff.differentiable (by simp) x)
    (v.contDiff.differentiable (by simp) x)]
  rfl

lemma grad_smul (k : ℝ) (u : D.Test) :
    grad ⇑(k • u) = k • grad u := by
  funext x
  apply ext_inner_right ℝ
  intro w
  rw [Pi.smul_apply,real_inner_smul_left,← fderiv_grad,← fderiv_grad]
  change fderiv ℝ (k • ⇑u) x w = _
  rw [fderiv_const_smul (u.contDiff.differentiable (by simp) x)]
  rfl

lemma grad_sub (u v : D.Test) :
    grad ⇑(u-v) = grad u - grad v := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ v,grad_add,grad_smul,neg_one_smul,sub_eq_add_neg]

lemma wm (u : D.Test) : ML D.μ (⇑u/D.d) := (D.hardy.choose_spec.2 u).1

variable (D)
abbrev Pair := WithLp 2 (L D.μ (Space n) × L D.μ ℝ)

def G : D.Test →ₗ[ℝ] D.Pair where
  toFun u := WithLp.toLp 2 ((gm u).toLp _,(wm u).toLp _)
  map_add' u v := by
    apply (WithLp.equiv 2 _).injective
    change ((gm (u+v)).toLp _,(wm (u+v)).toLp _) =
      ((gm u).toLp _ + (gm v).toLp _, (wm u).toLp _ + (wm v).toLp _)
    refine Prod.ext ?_ ?_
    · exact (MemLp.toLp_congr (gm (u+v)) _ (Eventually.of_forall (congrFun (grad_add u v)))).trans
        (MemLp.toLp_add (gm u) (gm v))
    · have eq : ⇑(u+v)/D.d = ⇑u/D.d + ⇑v/D.d := by
        funext x
        exact add_div (u x) (v x) (D.d x)
      exact (MemLp.toLp_congr (wm (u+v)) _ (Eventually.of_forall (congrFun eq))).trans
        (MemLp.toLp_add (wm u) (wm v))
  map_smul' k u := by
    apply (WithLp.equiv 2 _).injective
    change ((gm (k • u)).toLp _,(wm (k • u)).toLp _) =
      (k • (gm u).toLp _, k • (wm u).toLp _)
    refine Prod.ext ?_ ?_
    · exact (MemLp.toLp_congr (gm (k • u)) _ (Eventually.of_forall (congrFun (grad_smul k u)))).trans
        (MemLp.toLp_const_smul k (gm u))
    · have eq : ⇑(k • u)/D.d = k • (⇑u/D.d) := by
        ext x
        change (k * u x)/D.d x = k * (u x / D.d x)
        exact mul_div_assoc _ _ _
      exact (MemLp.toLp_congr (wm (k • u)) _ (Eventually.of_forall (congrFun eq))).trans
        (MemLp.toLp_const_smul k (wm u))

def W : Submodule ℝ D.Pair := (LinearMap.range D.G).topologicalClosure

instance wc : CompleteSpace D.W :=
  (LinearMap.range D.G).isClosed_topologicalClosure.completeSpace_coe

def A : D.W →L[ℝ] L D.μ (Space n) :=
  (WithLp.fstL 2 ℝ _ _).comp D.W.subtypeL
def B : D.W →L[ℝ] L D.μ ℝ :=
  (WithLp.sndL 2 ℝ _ _).comp D.W.subtypeL
def J := D.T.comp D.B
def embed : D.Test →ₗ[ℝ] D.W := D.G.codRestrict D.W
  (fun u => Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ u))

lemma A_emb (u : D.Test) : D.A (D.embed u) = (gm u).toLp _ := rfl
lemma B_emb (u : D.Test) : D.B (D.embed u) = (wm u).toLp _ := rfl
lemma J_ae (u : D.W) : ⇑(D.J u) =ᵐ[D.μ] D.d * ⇑(D.B u) := D.t_ae _
lemma J_emb (u : D.Test) : D.J (D.embed u) = (tm u 2).toLp _ := by
  apply Lp.ext
  refine (D.J_ae _).trans (EventuallyEq.trans ?_ (tm u 2).coeFn_toLp.symm)
  rw [B_emb]
  filter_upwards [(wm u).coeFn_toLp,D.dp] with x h hx
  simp only [Pi.mul_apply,h,Pi.div_apply]
  exact mul_div_cancel₀ _ hx.ne'
end Dom
end

section
variable {n : ℕ}
namespace Dom
variable (D : Dom n)

lemma dense (u : D.W) : ∃ φ : ℕ → D.Test, Tendsto (D.embed ∘ φ) atTop (𝓝 u) := by
  have h : u.val ∈ closure (Set.range D.G) := u.property
  obtain ⟨z,e,t⟩ := mem_closure_iff_seq_limit.mp h
  choose φ j using e
  refine ⟨φ,tendsto_subtype_rng.mpr ?_⟩
  change Tendsto (fun i => D.G (φ i)) _ _
  simpa only [j] using t

lemma bw : ∃ C : ℝ, 0 < C ∧ ∀ u : D.W, ‖D.B u‖ ≤ C * ‖D.A u‖ := by
  obtain ⟨C,c,h⟩ := D.hardy
  refine ⟨C,c,fun u => ?_⟩
  obtain ⟨φ,t⟩ := D.dense u
  refine le_of_tendsto_of_tendsto (D.B.continuous.continuousAt.tendsto.comp t).norm
    (tendsto_const_nhds.mul (D.A.continuous.continuousAt.tendsto.comp t).norm) ?_
  filter_upwards with i
  change ‖D.B (D.embed (φ i))‖ ≤ C * ‖D.A (D.embed (φ i))‖
  rw [B_emb,A_emb,nm,nm]
  exact (h _).2

lemma control : ∃ C : ℝ, 0 < C ∧ ∀ u : D.W, ‖u‖ ≤ C * ‖D.A u‖ := by
  obtain ⟨C,c,b⟩ := D.bw
  refine ⟨1+C,by positivity,fun u => ?_⟩
  have eq : ‖u‖^2 = ‖D.A u‖^2 + ‖D.B u‖^2 := WithLp.prod_norm_sq_eq_of_L2 u.val
  have h : ‖u‖ ≤ ‖D.A u‖ + ‖D.B u‖ := by
    nlinarith only [eq,norm_nonneg (D.A u),norm_nonneg (D.B u),
      mul_nonneg (norm_nonneg (D.A u)) (norm_nonneg (D.B u))]
  linarith [b u]

def energy : D.W →L[ℝ] D.W →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp D.A D.A

lemma coercive : IsCoercive D.energy := by
  obtain ⟨C,c,h⟩ := D.control
  refine ⟨(C^2)⁻¹,by positivity,fun x => ?_⟩
  change _ ≤ ⟪D.A x,D.A x⟫
  rw [real_inner_self_eq_norm_sq,mul_assoc,← sq,inv_mul_le_iff₀ (sq_pos_of_pos c)]
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (h x) 2

def P : L D.μ ℝ →L[ℝ] D.W :=
  D.coercive.continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.adjoint D.B)

lemma weak (Y : L D.μ ℝ) (u : D.W) : ⟪D.A (D.P Y),D.A u⟫ = ⟪Y,D.B u⟫ := by
  let e := D.coercive.continuousLinearEquivOfBilin
  change D.energy (D.P Y) u = _
  rw [← D.coercive.continuousLinearEquivOfBilin_apply]
  change ⟪e (e.symm _),u⟫ = _
  rw [e.apply_symm_apply]
  exact ContinuousLinearMap.adjoint_inner_left D.B u Y

end Dom
end

section

variable {n : ℕ}
namespace Dom
variable (D : Dom n)

lemma closed_pair : IsClosed (range (D.J.prod D.A)) := by
  obtain ⟨C,c,h⟩ := D.control
  have a : AntilipschitzWith ⟨C,c.le⟩ (D.J.prod D.A) := by
    refine (antilipschitzWith_iff_le_mul_dist (f:=D.J.prod D.A) (K:=⟨C,c.le⟩)).mpr ?_
    intro x y
    rw [dist_eq_norm,dist_eq_norm,← map_sub,Prod.norm_def]
    exact (h (x-y)).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) c.le)
  exact a.isClosed_range (D.J.prod D.A).uniformContinuous

lemma lift_test {v : Sc n} {V : Vec n} (h : HasZeroTraceGradient D.Ω v V) :
    ∃ x : D.W, ⇑(D.J x) =ᵐ[D.μ] v ∧ ⇑(D.A x) =ᵐ[D.μ] V := by
  obtain ⟨m,p,t⟩ := h
  have e : (m.toLp v,p.toLp V) ∈ range (D.J.prod D.A) := by
    apply D.closed_pair.closure_subset
    rw [EMetric.mem_closure_iff]
    intro ε hε
    obtain ⟨φ,c,k,s,b,d⟩ := t ε hε
    let u : D.Test := ⟨φ,c,k,s⟩
    refine ⟨(D.J (D.embed u),D.A (D.embed u)),⟨D.embed u,rfl⟩,?_⟩
    rw [J_emb,A_emb,Prod.edist_eq]
    simp only [Lp.edist_toLp_toLp,max_lt_iff]
    exact ⟨b,d⟩
  obtain ⟨x,hx⟩ := e
  have a : D.J x = m.toLp v := congrArg Prod.fst hx
  have j : D.A x = p.toLp V := congrArg Prod.snd hx
  exact ⟨x,by rw [a];exact m.coeFn_toLp, by rw [j];exact p.coeFn_toLp⟩

lemma zero_trace (u : D.W) :
    HasZeroTraceGradient D.Ω (D.J u) (D.A u) := by
  obtain ⟨φ,t⟩ := D.dense u
  refine ⟨Lp.memLp _,Lp.memLp _,fun ε hε => ?_⟩
  have a := EMetric.tendsto_nhds.mp (D.J.continuous.continuousAt.tendsto.comp t) ε hε
  have b := EMetric.tendsto_nhds.mp (D.A.continuous.continuousAt.tendsto.comp t) ε hε
  obtain ⟨j,a',b'⟩ := (a.and b).exists
  refine ⟨φ j,(φ j).contDiff,(φ j).hasCompactSupport,(φ j).tsupport_subset,?_⟩
  change edist (D.J (D.embed (φ j))) (D.J u) < ε at a'
  change edist (D.A (D.embed (φ j))) (D.A u) < ε at b'
  rw [edist_comm,J_emb,← Lp.toLp_coeFn (D.J u) (Lp.memLp _),Lp.edist_toLp_toLp] at a'
  rw [edist_comm,A_emb,← Lp.toLp_coeFn (D.A u) (Lp.memLp _),Lp.edist_toLp_toLp] at b'
  exact ⟨a',b'⟩
end Dom
end

section
variable {n : ℕ}

def smoothBy (f κ : Sc n) := MeasureTheory.convolution f κ
  (ContinuousLinearMap.lsmul ℝ ℝ) volume

lemma smoothBy_eq (f κ : Sc n) (x : Space n) :
    smoothBy f κ x = ∫ z, f (x-z) * κ z := by
  rw [smoothBy, MeasureTheory.convolution_eq_swap]
  rfl

lemma smoothBy_int {f g κ : Sc n} (hf : Integrable f) (hg : Integrable g)
    (hc : Continuous κ) (hs : HasCompactSupport κ) :
    Integrable (Function.uncurry fun x z => f (x-z) * κ z * g x) (volume.prod volume) := by
  obtain ⟨c,hc'⟩ := hs.exists_bound_of_continuous hc
  have hi := hf.comp_neg
  have h := (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable (hg.mul_prod hi)
  have hg' := h.bdd_mul (show AEStronglyMeasurable (fun p : Space n × Space n => κ p.2) _
    from (hc.comp continuous_snd).aestronglyMeasurable) (ae_of_all _ (fun p => hc' p.2))
  refine hg'.congr (ae_of_all _ fun p => ?_)
  change κ p.2 * (g p.1 * f (-(p.2-p.1))) = f (p.1-p.2) * κ p.2 * g p.1
  rw [neg_sub]
  ring

structure Kernel (κ : Sc n) : Prop where
  sm : ContDiff ℝ (↑(⊤ : ℕ∞)) κ
  cs : HasCompactSupport κ
  nn : ∀ z, 0 ≤ κ z
  mass : ∫ z, κ z = 1

lemma Kernel.int {κ : Sc n} (k : Kernel κ) : Integrable κ :=
  k.sm.continuous.integrable_of_hasCompactSupport k.cs

lemma Kernel.smooth {κ f : Sc n} (k : Kernel κ) (hf : Integrable f) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (smoothBy f κ) :=
  k.cs.contDiff_convolution_right _ hf.locallyIntegrable k.sm

lemma smoothBy_pair {f g κ : Sc n} (k : Kernel κ)
    (hf : ML volume f) (hg : ML volume g) (fi : Integrable f) (gi : Integrable g) :
    (∫ x, (smoothBy f κ x-f x)*g x) =
    ∫ z, (∫ x, (f (x-z)-f x)*g x) * κ z := by
  have hi := (smoothBy_int fi gi k.sm.continuous k.cs).sub
    ((hf.integrable_mul hg).mul_prod k.int)
  let h := fun x z => f (x-z)*κ z*g x - f x*g x*κ z
  have hu : Integrable (Function.uncurry h) (volume.prod volume) := hi
  refine Eq.trans ?_ ((integral_integral_swap hu).trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    have hix : Integrable (fun z => f (x-z)*κ z) :=
      (hf.comp_measurePreserving (volume.measurePreserving_sub_left x)).integrable_mul
        (k.sm.continuous.memLp_of_hasCompactSupport k.cs : ML volume κ)
    unfold h
    rw [integral_sub (hix.mul_const _) (k.int.const_mul _),integral_mul_const,
      integral_const_mul,k.mass,smoothBy_eq]
    ring
  · apply integral_congr_ae
    filter_upwards with z
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    unfold h
    ring
end

section
variable {n : ℕ} {D : Dom n}
namespace Dom

lemma tmv (u : D.Test) : ML volume ⇑u :=
  u.continuous.memLp_of_hasCompactSupport u.hasCompactSupport

lemma tiv (u : D.Test) : Integrable ⇑u :=
  u.continuous.integrable_of_hasCompactSupport u.hasCompactSupport

lemma gmv (u : D.Test) : ML volume (grad u) :=
  (grad_ct (u.contDiff.of_le (by simp))).memLp_of_hasCompactSupport
    (u.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (grad_ts _))

lemma tv (u : D.Test) : N D.μ u = N volume u :=
  n_same (tmv _) ((subset_tsupport _).trans u.tsupport_subset)
lemma gv (u : D.Test) : N D.μ (grad u) = N volume (grad u) :=
  n_same (gmv _) ((subset_tsupport _).trans ((grad_ts _).trans u.tsupport_subset))

lemma shift_der (u : D.Test) (z : Space n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x, u (x + s • z) * u x)
      (∫ x, dd z u (x + t • z) * u x) t := by
  have c : ContDiff ℝ 1 ⇑u := u.contDiff.of_le (by simp)
  obtain ⟨K,h⟩ := ContDiff.lipschitzWith_of_hasCompactSupport u.hasCompactSupport c one_ne_zero
  have i (s : ℝ) : Integrable (fun x => u (x + s • z) * u x) :=
    ((tmv u).comp_measurePreserving (measurePreserving_add_right volume (s • z))).integrable_mul
      (tmv u)
  have b := (tiv u).norm.const_mul ((K:ℝ) * ‖z‖)
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (μ:=volume)
    (F:=fun s : ℝ => fun x => u (x + s • z)*u x)
    (F':=fun x => dd z u (x+t • z)*u x)
    univ_mem (.of_forall fun s => (i s).1) (i t)
    (((dd_ct c z).comp (continuous_id.add continuous_const)).mul u.continuous).aestronglyMeasurable
    ?_ b ?_).2
  · filter_upwards with x
    apply LipschitzOnWith.of_dist_le_mul
    intro a _ s _
    rw [dist_eq_norm,← sub_mul,norm_mul,← dist_eq_norm]
    refine (mul_le_mul_of_nonneg_right (h.dist_le_mul _ _) (norm_nonneg _)).trans ?_
    rw [dist_add_left,dist_eq_norm,← sub_smul,norm_smul,← dist_eq_norm]
    simp only [Real.coe_nnabs,abs_of_nonneg (show 0 ≤ (K:ℝ) * ‖z‖ * ‖u x‖ by positivity)]
    exact le_of_eq (by ring)
  · filter_upwards with x
    have j : HasDerivAt (fun s : ℝ => x+s • z) z t := by
      simpa using (((hasDerivAt_id' t).smul_const z).const_add x)
    exact (((c.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t j)).mul_const (u x)

lemma shift_pair (u : D.Test) (z : Space n) :
    |∫ x, (u (x-z)-u x)*u x| ≤ ‖z‖ * N volume (grad u) * N volume u := by
  let F := fun s : ℝ => ∫ x, u (x+s • (-z))*u x
  have b (s : ℝ) (_ : s ∈ Icc (0:ℝ) 1) :
      ‖deriv F s‖ ≤ ‖z‖ * N volume (grad u) * N volume u := by
    rw [show deriv F s = _ from (shift_der u (-z) s).deriv,Real.norm_eq_abs]
    have h := measurePreserving_add_right volume (s • (-z))
    have c := dd_ct (u.contDiff.of_le (by simp)) (-z)
    have m := (gmv u).comp_measurePreserving h
    have a := dom_norm (norm_nonneg z) (c.comp (continuous_id.add continuous_const)).aestronglyMeasurable
      m (ae_of_all _ fun x => by
        simpa only [Real.norm_eq_abs,norm_neg,Function.comp_apply,id_eq,Pi.add_apply] using dd_bd (-z) u (x + s • (-z)))
    have e : N volume (grad u ∘ (fun x => x+s • (-z))) = N volume (grad u) := by
      unfold N
      rw [← toReal_eLpNorm m.1,eLpNorm_comp_measurePreserving (gmv u).1 h,toReal_eLpNorm (gmv u).1]
    rw [← e]
    exact (n2_mul a.1 (tmv u)).trans (mul_le_mul_of_nonneg_right a.2 (nn _ _))
  have r := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (shift_der u (-z) s).differentiableAt) b (convex_Icc _ _)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simp only [sub_mul]
  have m : ML volume (fun x => u (x-z)) :=
    (tmv u).comp_measurePreserving (measurePreserving_sub_right volume z)
  erw [integral_sub (m.integrable_mul (tmv u)) ((tmv u).integrable_mul (tmv u))]
  simpa only [F,one_smul,zero_smul,add_zero,← sub_eq_add_neg,sub_zero,norm_one,mul_one,
    Real.norm_eq_abs,abs_one,Pi.mul_apply] using r
end Dom
end

section
variable {n : ℕ} {D : Dom n} {κ : Sc n}

lemma pick_kernel {r : ℝ} (p : 0 < r) :
    ∃ κ : Sc n, Kernel κ ∧ ∀ z ∈ tsupport κ, ‖z‖ ≤ r := by
  let b : ContDiffBump (0 : Space n) := ⟨r/2,r,by linarith,by linarith⟩
  exact ⟨b.normed volume,⟨b.contDiff_normed,b.hasCompactSupport_normed,
    b.nonneg_normed,b.integral_normed⟩,fun z hz => by
      rw [b.tsupport_normed_eq,Metric.mem_closedBall,dist_zero_right] at hz
      exact hz⟩

namespace Dom

def mass (D : Dom n) := N D.μ (fun _ => (1:ℝ))

lemma mass_nn (D : Dom n) : 0 ≤ D.mass := nn _ _

lemma l1 (u : D.Test) : (∫ x, ‖u x‖) ≤ N D.μ u * D.mass := by
  have e : (∫ x in D.Ω, ‖u x‖) = ∫ x, ‖u x‖ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (u.tsupport_subset h)),norm_zero])
  have b := n2_mul (tm u 2).norm (memLp_const (1:ℝ))
  simp only [mul_one] at b
  rw [← e]
  refine (le_abs_self _).trans (b.trans ?_)
  unfold mass N
  rw [← toReal_eLpNorm (tm u 2).norm.1,eLpNorm_norm,toReal_eLpNorm (tm u 2).1]

lemma pair_error (u : D.Test) (k : Kernel κ) {r : ℝ}
    (s : ∀ z ∈ tsupport κ, ‖z‖ ≤ r) :
    |∫ x, (smoothBy u κ x-u x)*u x| ≤ r * N D.μ (grad u) * N D.μ u := by
  rw [smoothBy_pair k (tmv u) (tmv u) (tiv u) (tiv u),← Real.norm_eq_abs,gv,tv]
  refine (norm_integral_le_of_norm_le (k.int.const_mul
    (r * N volume (grad u) * N volume u)) ?_).trans_eq
    (by rw [integral_const_mul,k.mass,mul_one])
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (k.nn z)]
  by_cases hx : z ∈ tsupport κ
  · exact mul_le_mul_of_nonneg_right ((shift_pair u z).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (s z hx) (nn _ _)) (nn _ _))) (k.nn z)
  · simp [image_eq_zero_of_notMem_tsupport hx]

lemma smooth_control (u : D.Test) (k : Kernel κ) {r δ : ℝ}
    (s : ∀ z ∈ tsupport κ, ‖z‖ ≤ r) (p : 0 < r) (d : 0 < δ)
    (b : ∀ x ∈ D.Ω, ‖smoothBy u κ x‖ ≤ δ) :
    N D.μ u ≤ r*N D.μ (grad u) + δ * D.mass := by
  have q : Integrable (fun x => smoothBy u κ x * u x) :=
    ((k.smooth (tiv u)).continuous.mul u.continuous).integrable_of_hasCompactSupport
      u.hasCompactSupport.mul_left
  have j : |∫ x, smoothBy u κ x * u x| ≤ δ * (N D.μ u * D.mass) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((tiv u).norm.const_mul δ) ?_).trans ?_
    · filter_upwards with x
      rw [norm_mul]
      by_cases h : x ∈ D.Ω
      · exact mul_le_mul_of_nonneg_right (b x h) (norm_nonneg _)
      · simp [image_eq_zero_of_notMem_tsupport (fun t => h (u.tsupport_subset t))]
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (l1 u) d.le
  have a := neg_le_of_abs_le (pair_error u k s)
  simp only [sub_mul] at a
  erw [integral_sub q ((tmv u).integrable_mul (tmv u))] at a
  have e : N D.μ u ^ 2 = ∫ x, (⇑u * ⇑u) x := by
    rw [tv,n2_eq (tmv u)]
    simp [sq]
  rcases (nn D.μ ⇑u).eq_or_lt with h|h
  · rw [← h]
    exact add_nonneg (mul_nonneg p.le (nn _ _)) (mul_nonneg d.le D.mass_nn)
  apply le_of_mul_le_mul_right _ h
  linarith only [e,a,le_of_abs_le j]

end Dom
end

section
open Metric
variable {n : ℕ}

lemma sample {X I : Type} [MetricSpace X] {s : Set X} (h : TotallyBounded s)
    (f : I → X → ℝ) {B C : ℝ} (b : 0 ≤ B) (_c : 0 ≤ C)
    (p : ∀ i x, ‖f i x‖ ≤ B) (l : ∀ i x y, dist (f i x) (f i y) ≤ C * dist x y)
    {δ : ℝ} (d : 0 < δ) :
    ∃ a : Set I, a.Finite ∧ ∀ i, ∃ j ∈ a, ∀ x ∈ s, dist (f i x) (f j x) ≤ δ := by
  classical
  let r := δ/3/(C+1)
  have hr : 0 < r := by unfold r;positivity
  obtain ⟨t,ht,hs⟩ := Metric.totallyBounded_iff.mp h r hr
  let := ht.fintype
  let F : I → t → ℝ := fun i y => f i y
  have k : TotallyBounded (range F) := by
    apply (isCompact_closedBall (0 : t → ℝ) B).totallyBounded.subset
    rintro _ ⟨i,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg b).mpr fun y => p i y
  obtain ⟨u,hu,fin,cover⟩ := finite_approx_of_totallyBounded k (δ/3) (by positivity)
  let := fin.fintype
  choose g e using fun y : u => hu y.property
  refine ⟨range g,finite_range g,fun i => ?_⟩
  obtain ⟨y,hy,hiy⟩ := mem_iUnion₂.mp (cover (mem_range_self i))
  let j := g ⟨y,hy⟩
  have eq : F j = y := e _
  have a : dist (F i) (F j) ≤ δ/3 := by rw [eq];exact (mem_ball.mp hiy).le
  refine ⟨j,mem_range_self _,fun x hx => ?_⟩
  obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (hs hx)
  have e' := (dist_le_pi_dist (F i) (F j) ⟨z,hz⟩).trans a
  have q (k) : dist (f k x) (f k z) ≤ δ/3 :=
    (l k _ _).trans ((mul_le_mul_of_nonneg_right
      (show C ≤ C+1 by linarith) dist_nonneg).trans
      (by rw [mul_comm];exact (le_div_iff₀ (by positivity : 0 < C+1)).mp (mem_ball.mp hxz).le))
  have v : dist (f i z) (f j z) ≤ δ/3 := e'
  linarith only [q i,q j,v,dist_triangle (f i x) (f i z) (f j z),
    dist_triangle (f i x) (f j z) (f j x),dist_comm (f j z) (f j x)]
end

section
variable {n : ℕ} {D : Dom n} {κ : Sc n}
namespace Dom

lemma smooth_pi (u : D.Test) (k : Kernel κ) (x : Space n) :
    Integrable (fun y => u y * κ (x-y)) :=
  (u.continuous.mul (k.sm.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    u.hasCompactSupport.mul_right

lemma smooth_sub (u w : D.Test) (k : Kernel κ) (x) :
    smoothBy ⇑(u-w) κ x = smoothBy u κ x - smoothBy w κ x := by
  change (∫ y, (u y - w y)*κ (x-y)) =
    (∫ y, u y * κ (x-y)) - ∫ y, w y * κ (x-y)
  simp only [sub_mul,integral_sub (smooth_pi u k x) (smooth_pi w k x)]

lemma smooth_sup (u : D.Test) {M : ℝ} (k : ∀ x, ‖κ x‖ ≤ M) (x : Space n) :
    ‖smoothBy u κ x‖ ≤ (∫ y, ‖u y‖) * M := by
  change ‖∫ y, u y * κ (x-y)‖ ≤ _
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((tiv u).norm.mul_const M) (ae_of_all _ fun y => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (k _) (norm_nonneg _)

lemma smooth_lip (u : D.Test) (k : Kernel κ) {L : ℝ≥0} (l : LipschitzWith L κ)
    (x z : Space n) :
    dist (smoothBy u κ x) (smoothBy u κ z) ≤ (∫ y, ‖u y‖) * L * dist x z := by
  rw [dist_eq_norm]
  change ‖(∫ y, u y * κ (x-y)) - ∫ y, u y * κ (z-y)‖ ≤ _
  rw [← integral_sub (smooth_pi u k x) (smooth_pi u k z),mul_assoc,← integral_mul_const]
  refine norm_integral_le_of_norm_le ((tiv u).norm.mul_const _) (ae_of_all _ fun y => ?_)
  rw [← mul_sub,norm_mul,← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left ((l.dist_le_mul _ _).trans_eq
    (by rw [dist_sub_right])) (norm_nonneg _)

lemma smooth_samples (k : Kernel κ) {δ M : ℝ} (p : 0 < δ) (q : 0 < M) :
    let s := {u : D.Test | N D.μ (grad u) ≤ M}
    ∃ a : Set s, a.Finite ∧ ∀ u : s, ∃ w ∈ a,
      ∀ x ∈ D.Ω, ‖smoothBy ⇑(u.val-w.val) κ x‖ ≤ δ := by
  intro s
  obtain ⟨B,b⟩ := k.cs.exists_bound_of_continuous k.sm.continuous
  obtain ⟨L,l⟩ := ContDiff.lipschitzWith_of_hasCompactSupport k.cs (k.sm.of_le (by simp)) one_ne_zero
  obtain ⟨C,c,m⟩ := D.pc
  let H := C * M * D.mass
  have o : 0 ≤ H := mul_nonneg (mul_nonneg c.le q.le) D.mass_nn
  have r (u : s) : (∫ x, ‖u.val x‖) ≤ H :=
    (l1 _).trans (mul_le_mul_of_nonneg_right ((m _).trans
      (mul_le_mul_of_nonneg_left u.property c.le)) D.mass_nn)
  have a := sample D.cp.totallyBounded (fun u : s => smoothBy u.val κ)
    (mul_nonneg o (abs_nonneg B)) (mul_nonneg o L.coe_nonneg)
    (fun u x => (smooth_sup u.val (fun y => (b y).trans (le_abs_self _)) x).trans
      (mul_le_mul_of_nonneg_right (r u) (abs_nonneg B)))
    (fun u x z => (smooth_lip u.val k l x z).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (r u) L.coe_nonneg) dist_nonneg)) p
  obtain ⟨t,fin,h⟩ := a
  refine ⟨t,fin,fun u => ?_⟩
  obtain ⟨w,hw,e⟩ := h u
  refine ⟨w,hw,fun x hx => ?_⟩
  rw [smooth_sub _ _ k,← dist_eq_norm]
  exact e x (subset_closure hx)
end Dom
end

section

open Metric
variable {n : ℕ}
namespace Dom
variable (D : Dom n)

lemma rellich_test {M : ℝ} (m : 0 < M) :
    TotallyBounded (range (fun u : {u : D.Test | N D.μ (grad u) ≤ M} =>
      D.J (D.embed u.val))) := by
  let s := {u : D.Test | N D.μ (grad u) ≤ M}
  rw [Metric.totallyBounded_iff]
  intro ε he
  let r := ε/3/(2*M)
  let δ := ε/3/(D.mass+1)
  have k := D.mass_nn
  have p : 0 < r := by unfold r; positivity
  have d : 0 < δ := by unfold δ; positivity
  obtain ⟨κ,h,hκ⟩ := pick_kernel (n:=n) p
  obtain ⟨a,fin,b⟩ := smooth_samples (D:=D) h d m
  refine ⟨(fun u : s => D.J (D.embed u.val)) '' a,fin.image _,?_⟩
  rintro _ ⟨u,rfl⟩
  obtain ⟨w,hw,e⟩ := b u
  refine mem_iUnion₂.mpr ⟨_,⟨w,hw,rfl⟩,?_⟩
  rw [mem_ball,dist_eq_norm,← map_sub,← map_sub,J_emb,nm]
  have g : N D.μ (grad ⇑(u.val-w.val)) ≤ 2*M := by
    rw [grad_sub]
    exact (nsub (gm _) (gm _)).trans (by rw [two_mul];exact add_le_add u.property w.property)
  have ra : r*(2*M) = ε/3 := div_mul_cancel₀ _ (by positivity)
  have db : δ*D.mass ≤ ε/3 :=
    (mul_le_mul_of_nonneg_left (show D.mass ≤ D.mass+1 by linarith) d.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  exact (smooth_control (u.val-w.val) h hκ p d e).trans_lt
    (by linarith only [he,ra,db,mul_le_mul_of_nonneg_left g p.le])

lemma rellich {M : ℝ} (m : 0 < M) :
    TotallyBounded (D.J '' {u : D.W | ‖D.A u‖ < M}) := by
  apply (D.rellich_test m).closure.subset
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨φ,t⟩ := D.dense u
  apply mem_closure_of_tendsto (D.J.continuous.continuousAt.tendsto.comp t)
  have g := (D.A.continuous.continuousAt.tendsto.comp t).norm
  filter_upwards [g.eventually (gt_mem_nhds (show ‖D.A u‖ < M from hu))] with j hj
  have e : N D.μ (grad (φ j)) ≤ M := by
    change ‖D.A (D.embed (φ j))‖ < M at hj
    rw [A_emb,nm] at hj
    exact hj.le
  exact ⟨⟨φ j,e⟩,rfl⟩

end Dom
end

section

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

lemma meas_substitution {f : X → ℝ → ℝ}
    (m : ∀ t, AEMeasurable (fun x => f x t) μ) (c : ∀ᵐ x ∂μ, Continuous (f x))
    {u : X → ℝ} (h : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun x => f x (u x)) μ := by
  classical
  have a (s : SimpleFunc X ℝ) : AEMeasurable (fun x => f x (s x)) μ := by
    let F := fun t : ℝ => {x | s x = t}.indicator (fun x => f x t)
    have q : (fun x => f x (s x)) = ∑ t ∈ s.range, F t := by
      funext x
      rw [Finset.sum_apply,Finset.sum_eq_single_of_mem (s x) (s.mem_range_self x)]
      · simp [F]
      · intro y _ hy
        exact indicator_of_notMem (show x ∉ {x | s x = y} from Ne.symm hy) _
    rw [q]
    exact Finset.aemeasurable_sum _ fun t _ =>
      (m t).indicator (s.measurable (measurableSet_singleton t))
  obtain ⟨v,⟨s,t⟩,e⟩ := h
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (fun i => (a (s i)).aestronglyMeasurable)
  filter_upwards [e,c] with x hx cx
  rw [hx]
  exact (cx.tendsto _).comp (t x)

lemma ess_bound {u : X → ℝ} (h : MemLp u ⊤ μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂μ, |u x| ≤ C := by
  refine ⟨(eLpNormEssSup u μ).toReal,ENNReal.toReal_nonneg,?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f:=u) (μ:=μ)] with x hx
  simpa only [toReal_enorm,Real.norm_eq_abs] using
    ENNReal.toReal_mono (show eLpNormEssSup u μ ≠ ⊤ from h.2.ne) hx
end

section
variable {X E : Type} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E]

lemma tend_L2 {f : ℕ → X → E} {g : X → E} (m : ∀ i, ML μ (f i)) (h : ML μ g)
    {a : X → ℝ} (b : ML μ a) (k : ∀ i, ∀ᵐ x ∂μ, ‖f i x - g x‖ ≤ a x)
    (t : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) atTop (𝓝 (g x))) :
    Tendsto (fun i => (m i).toLp _) atTop (𝓝 (h.toLp _)) := by
  have q : Tendsto (fun i => ∫ x, ‖(f i - g) x‖^2 ∂μ) atTop (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun i =>
      ((m i).sub h).norm.integrable_sq.1) b.integrable_sq ?_ ?_
    · intro i
      filter_upwards [k i] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hx _
    · filter_upwards [t] with x hx
      simpa only [Pi.sub_apply,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] using
        ((hx.sub (tendsto_const_nhds (x:=g x))).norm.pow 2)
  rw [integral_zero] at q
  have p := q.sqrt
  rw [Real.sqrt_zero] at p
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine p.congr (fun i => ?_)
  rw [← nsq ((m i).sub h),Real.sqrt_sq (nn _ _),← nm ((m i).sub h),MemLp.toLp_sub,dist_eq_norm]

end

section
variable {n : ℕ}

structure Data (D : Dom n) where
  γ : ℝ
  f : Space n → ℝ → ℝ
  R : ℝ
  K : ℝ
  hg : γ ∈ Ioo (0:ℝ) 1
  hf : ReactionHypotheses D.Ω f
  hr : 1 ≤ R
  hk : 1 ≤ K

namespace Data
variable {D : Dom n} (Q : Data D)

end Data
end

section
variable {n : ℕ} {D : Dom n}
namespace Data
variable (Q : Data D)

end Data
end

section
variable {n : ℕ} {D : Dom n}
namespace Data
variable (Q : Data D)

end Data
end

section

variable {X E : Type} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma prod_limit {u : ℕ → L μ E} {v : L μ E} (tu : Tendsto u atTop (𝓝 v))
    {a : ℕ → X → ℝ} {b : X → ℝ} (m : ∀ j, AEStronglyMeasurable (a j) μ)
    (mb : AEStronglyMeasurable b μ) (k : ∀ j x, |a j x| ≤ 2) (h : ∀ x, |b x| ≤ 2)
    (t : ∀ᵐ x ∂μ, Tendsto (fun j => a j x) atTop (𝓝 (b x))) (w : ℕ → L μ E)
    (e : ∀ j, ⇑(w j) =ᵐ[μ] fun x => a j x • u j x) :
    ∃ z : L μ E, ⇑z =ᵐ[μ] (fun x => b x • v x) ∧ Tendsto w atTop (𝓝 z) := by
  have p {f : X → ℝ} (q : AEStronglyMeasurable f μ) (r : ∀ x, |f x| ≤ 2) :
      ML μ (fun x => f x • v x) := by
    refine (dom_norm (by norm_num : (0:ℝ) ≤ 2) (q.smul (Lp.memLp v).1) (Lp.memLp v) ?_).1
    filter_upwards with x
    change ‖f x • v x‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (r _) (norm_nonneg _)
  let P := fun j => (p (m j) (k j)).toLp _
  let z := (p mb h).toLp _
  have r : Tendsto P atTop (𝓝 z) := by
    apply tend_L2 _ _ ((Lp.memLp v).norm.const_mul 4)
    · intro j
      filter_upwards with x
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
      linarith only [mul_le_mul_of_nonneg_right (k j x) (norm_nonneg (v x)),
        mul_le_mul_of_nonneg_right (h x) (norm_nonneg (v x))]
    · filter_upwards [t] with x hx
      exact hx.smul tendsto_const_nhds
  have l (j) : ‖w j - P j‖ ≤ 2 * ‖u j - v‖ := by
    rw [← nlp,← nlp (u j - v)]
    refine (dom_norm (by norm_num : (0:ℝ) ≤ 2) (Lp.memLp _).1 (Lp.memLp _) ?_).2
    filter_upwards [Lp.coeFn_sub (w j) (P j),e j,(p (m j) (k j)).coeFn_toLp,
      Lp.coeFn_sub (u j) v] with x hx ex px ux
    change P j x = a j x • v x at px
    simp only [hx,Pi.sub_apply,ex,px,ux,← smul_sub,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (k j x) (norm_nonneg _)
  have r' : Tendsto (fun j => w j - P j) atTop (𝓝 0) := by
    refine squeeze_zero_norm l ?_
    simpa using (tu.sub (tendsto_const_nhds (x:=v))).norm.const_mul (2:ℝ)
  exact ⟨z,(p mb h).coeFn_toLp,by simpa using r'.add r⟩
end

section
variable {n : ℕ} {D : Dom n}
namespace Dom

lemma dense_ae (u : D.W) : ∃ φ : ℕ → D.Test,
    Tendsto (D.embed ∘ φ) atTop (𝓝 u) ∧
    ∀ᵐ x ∂D.μ, Tendsto (fun i => D.J (D.embed (φ i)) x) atTop (𝓝 (D.J u x)) := by
  obtain ⟨a,t⟩ := D.dense u
  obtain ⟨s,p,h⟩ := (tendstoInMeasure_of_tendsto_Lp
    (D.J.continuous.continuousAt.tendsto.comp t)).exists_seq_tendsto_ae
  exact ⟨a ∘ s,t.comp p.tendsto_atTop,h⟩

variable {f : ℝ → ℝ}

def test_comp (c : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (h : f 0 = 0) (v : D.Test) : D.Test :=
  ⟨f ∘ ⇑v,c.comp v.contDiff,v.hasCompactSupport.comp_left h,
    (tsupport_comp_subset h _).trans v.tsupport_subset⟩

lemma grad_comp (c : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (h : f 0 = 0) (v : D.Test) (x) :
    grad (test_comp c h v) x = deriv f (v x) • grad v x := by
  apply ext_inner_right ℝ
  intro y
  rw [real_inner_smul_left,← fderiv_grad,← fderiv_grad]
  have p := (c.differentiable (by simp) (v x)).hasDerivAt
  change fderiv ℝ (f ∘ ⇑v) x y = _
  rw [(p.comp_hasFDerivAt x (v.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

lemma val_test (v : D.Test) : ⇑(D.J (D.embed v)) =ᵐ[D.μ] v := by
  rw [J_emb]; exact (tm v _).coeFn_toLp

lemma grad_test (v : D.Test) : ⇑(D.A (D.embed v)) =ᵐ[D.μ] grad v := by
  rw [A_emb]; exact (gm v).coeFn_toLp

lemma chain (u : D.W) (c : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (h : f 0 = 0)
    (b : ∀ t, |deriv f t| ≤ 2) :
    ∃ w : D.W, ⇑(D.J w) =ᵐ[D.μ] f ∘ ⇑(D.J u) ∧
      ⇑(D.A w) =ᵐ[D.μ] (fun x => deriv f (D.J u x) • D.A u x) := by
  obtain ⟨φ,t,r⟩ := dense_ae u
  let a := D.embed ∘ φ
  let z := fun j => D.embed (test_comp c h (φ j))
  have l : LipschitzWith 2 f :=
    lipschitzWith_of_nnnorm_deriv_le (c.differentiable (by simp))
      (fun x => by change ‖deriv f x‖ ≤ ((2:ℝ≥0):ℝ);simpa using b x)
  have eq (j) : D.J (z j) = l.compLp h (D.J (a j)) := by
    apply Lp.ext
    refine (val_test _).trans (EventuallyEq.trans ?_ (l.coeFn_compLp h _).symm)
    filter_upwards [val_test (φ j)] with x hx
    exact congrArg f hx.symm
  have tj : Tendsto (D.J ∘ z) atTop (𝓝 (l.compLp h (D.J u))) :=
    ((l.continuous_compLp h).continuousAt.tendsto.comp
      (D.J.continuous.continuousAt.tendsto.comp t)).congr (fun i => (eq i).symm)
  have m (v : D.W) : AEStronglyMeasurable (deriv f ∘ ⇑(D.J v)) D.μ :=
    (c.continuous_deriv (by simp)).comp_aestronglyMeasurable (Lp.memLp _).1
  have g : ∀ᵐ x ∂D.μ, Tendsto (fun j => deriv f (D.J (a j) x))
      atTop (𝓝 (deriv f (D.J u x))) :=
    r.mono fun x hx => ((c.continuous_deriv (by simp)).tendsto _).comp hx
  have e (i) : ⇑(D.A (z i)) =ᵐ[D.μ]
      fun x => deriv f (D.J (a i) x) • D.A (a i) x := by
    refine (grad_test (test_comp c h (φ i))).trans ?_
    filter_upwards [val_test (φ i),grad_test (φ i)] with x hx hy
    simp only [a,Function.comp_apply,hx,hy,grad_comp]
  obtain ⟨Z,ez,tz⟩ := prod_limit (D.A.continuous.continuousAt.tendsto.comp t)
    (fun j => m (a j)) (m u) (fun _ _ => b _) (fun _ => b _) g (D.A ∘ z) e
  have hz : (l.compLp h (D.J u),Z) ∈ range (D.J.prod D.A) :=
    D.closed_pair.closure_subset (mem_closure_of_tendsto (tj.prodMk_nhds tz)
      (Eventually.of_forall fun i => ⟨z i,rfl⟩))
  obtain ⟨w,hw⟩ := hz
  have x : D.J w = l.compLp h (D.J u) := congrArg Prod.fst hw
  have y : D.A w = Z := congrArg Prod.snd hw
  exact ⟨w,by rw [x];exact l.coeFn_compLp h _,by rw [y];exact ez⟩
end Dom
end

section
variable {n : ℕ}
namespace Dom
variable {D : Dom n} {q C : ℝ}

def high (u : D.W) (k : ℝ) := {x | k ≤ |D.J u x|}

lemma high_ms (u : D.W) (k) : MeasurableSet (high u k) :=
  measurableSet_le measurable_const (Lp.stronglyMeasurable (D.J u)).measurable.abs

lemma sob_limit (s : D.Sq q C) (u : D.W) {ε : ℝ} (p : 0 < ε) :
    eLpNorm (D.J u) (ENNReal.ofReal q) D.μ ≤ ENNReal.ofReal (C * ‖D.A u‖ + ε) := by
  obtain ⟨φ,t,r⟩ := dense_ae u
  have c := s.2.1
  refine Lp.eLpNorm_le_of_ae_tendsto ?_ (fun i => Lp.aestronglyMeasurable _) r
  have g := (D.A.continuous.continuousAt.tendsto.comp t).norm.const_mul C
  filter_upwards [g.eventually (gt_mem_nhds (lt_add_of_pos_right (C * ‖D.A u‖) p))] with i hi
  change C * ‖D.A (D.embed (φ i))‖ < _ at hi
  rw [A_emb,nm] at hi
  have m := tm (φ i) (ENNReal.ofReal q)
  rw [eLpNorm_congr_ae (val_test (φ i))]
  rw [ENNReal.le_ofReal_iff_toReal_le m.2.ne (by positivity),toReal_eLpNorm m.1]
  exact (s.2.2 _).trans hi.le

lemma sob_level (s : D.Sq q C) (w : D.W) {S : Set (Space n)} (m : MeasurableSet S)
    {h : ℝ} (p : 0 ≤ h) (a : ∀ᵐ x ∂D.μ, x ∈ S → h ≤ |D.J w x|) :
    h * D.μ.real S ^ (1/q) ≤ C * ‖D.A w‖ := by
  have q0 : 0 < q := by linarith [s.1]
  have c := s.2.1
  apply le_of_forall_pos_le_add
  intro ε he
  have b : eLpNorm (S.indicator (fun _ => h)) (ENNReal.ofReal q) D.μ ≤
      ENNReal.ofReal (C * ‖D.A w‖ + ε) := by
    refine (eLpNorm_mono_ae ?_).trans (sob_limit s w he)
    filter_upwards [a] with x hx
    by_cases k : x ∈ S
    · rw [indicator_of_mem k,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg p]
      exact hx k
    · rw [indicator_of_notMem k,norm_zero];exact norm_nonneg _
  rw [eLpNorm_indicator_const m (by positivity) ENNReal.ofReal_ne_top] at b
  have j := ENNReal.toReal_mono ENNReal.ofReal_ne_top b
  rwa [ENNReal.toReal_mul,toReal_enorm,Real.norm_eq_abs,abs_of_nonneg p,
    ← ENNReal.toReal_rpow,ENNReal.toReal_ofReal q0.le,ENNReal.toReal_ofReal (by positivity)] at j

end Dom
end

section
open intervalIntegral

lemma soft_plus {δ : ℝ} (p : 0 < δ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) f ∧
      (∀ x, deriv f x ∈ Icc (0:ℝ) 1) ∧ (∀ x ≤ 0, f x = 0) ∧
      ∀ x ≥ δ, x-δ ≤ f x := by
  let a := fun t : ℝ => Real.smoothTransition (t / δ)
  let f := fun t => ∫ s in (0:ℝ)..t, a s
  have c : ContDiff ℝ (↑(⊤ : ℕ∞)) a :=
    Real.smoothTransition.contDiff.comp (contDiff_id.div_const _)
  have ct := c.continuous
  have d (t) : HasDerivAt f (a t) t :=
    integral_hasDerivAt_right (ct.intervalIntegrable _ _)
      ct.stronglyMeasurable.stronglyMeasurableAtFilter ct.continuousAt
  have e : deriv f = a := funext fun t => (d t).deriv
  refine ⟨f,contDiff_infty_iff_deriv.mpr
    ⟨fun t => (d t).differentiableAt,by rw [e];exact c⟩,?_,?_,?_⟩
  · rw [e]
    exact fun x => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  · intro x hx
    have k : EqOn a (fun _ => 0) (uIcc 0 x) := by
      rw [uIcc_of_ge hx]
      exact fun s hs => Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg hs.2 p.le)
    unfold f
    rw [integral_congr k]
    simp
  · intro x hx
    have k : EqOn a (fun _ => 1) (uIcc δ x) := by
      rw [uIcc_of_le hx]
      exact fun s hs => Real.smoothTransition.one_of_one_le ((le_div_iff₀ p).mpr
        (by rw [one_mul];exact hs.1))
    have s : 0 ≤ ∫ y in (0:ℝ)..δ, a y :=
      intervalIntegral.integral_nonneg p.le (fun y _ => Real.smoothTransition.nonneg _)
    unfold f
    rw [← integral_add_adjacent_intervals (ct.intervalIntegrable 0 δ)
      (ct.intervalIntegrable δ x),integral_congr k,intervalIntegral.integral_const]
    simpa using s

lemma truncation {k l : ℝ} (p : 0 ≤ k) (q : k < l) :
    ∃ f : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) f ∧ f 0 = 0 ∧
      (∀ x, deriv f x ∈ Icc (0:ℝ) 2) ∧ (∀ x, |x| ≤ k → f x = 0) ∧
      ∀ x, l ≤ |x| → (l-k)/2 ≤ |f x| := by
  let δ := (l-k)/2
  obtain ⟨a,c,d,h,b⟩ := soft_plus (show 0 < δ by unfold δ;linarith)
  let f := fun x : ℝ => a (x-k) - a (-x-k)
  have m (x) (hx : |x| ≤ k) : f x = 0 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx
    unfold f
    rw [h _ (by linarith),h _ (by linarith),sub_self]
  refine ⟨f,(c.comp (contDiff_id.sub contDiff_const)).sub
    (c.comp (contDiff_id.neg.sub contDiff_const)),m 0 (by simpa),?_,m,?_⟩
  · intro x
    have r (t) := (c.differentiable (by simp) t).hasDerivAt
    have e : deriv f x = deriv a (x-k) * (1:ℝ) - deriv a (-x-k) * -1 :=
      (((r (x-k)).comp x ((hasDerivAt_id' x).sub_const k)).sub
        ((r (-x-k)).comp x ((hasDerivAt_id' x).neg.sub_const k))).deriv
    rw [e]
    constructor <;> linarith [(d (x-k)).1,(d (x-k)).2,(d (-x-k)).1,(d (-x-k)).2]
  · intro x hx
    unfold f
    rcases le_abs.mp hx with h₁|h₁
    · rw [h (-x-k) (by linarith),sub_zero]
      exact le_trans (by unfold δ; linarith) ((b (x-k) (by unfold δ;linarith)).trans (le_abs_self _))
    · rw [h (x-k) (by linarith),zero_sub,abs_neg]
      exact le_trans (by unfold δ; linarith) ((b (-x-k) (by unfold δ;linarith)).trans (le_abs_self _))
end

section
variable {n : ℕ}

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

lemma level_pair (Y w : L μ ℝ) {C : ℝ} (c : 0 ≤ C) (b : ∀ᵐ x ∂μ, ‖Y x‖ ≤ C)
    {s : Set X} (m : MeasurableSet s) (h : ∀ᵐ x ∂μ, x ∉ s → w x = 0) :
    ⟪Y,w⟫ ≤ C * μ.real s ^ (1/(2:ℝ)) * ‖w‖ := by
  have a : ML μ (s.indicator (fun _ => C)) := (memLp_const _).indicator m
  have e : N μ (s.indicator (fun _ => C)) = C * μ.real s ^ (1/(2:ℝ)) := by
    unfold N
    rw [← toReal_eLpNorm a.1,eLpNorm_indicator_const m (by norm_num) (by norm_num),
      ENNReal.toReal_mul,toReal_enorm,Real.norm_eq_abs,abs_of_nonneg c,
      ← ENNReal.toReal_rpow,ENNReal.toReal_ofNat]
    rfl
  have g := (Lp.memLp w).norm
  have r : N μ (fun x => ‖w x‖) = ‖w‖ := by
    unfold N
    rw [← toReal_eLpNorm g.1,eLpNorm_norm,toReal_eLpNorm (Lp.memLp w).1]
    exact nlp w
  rw [← e,← r,L2.inner_def]
  refine le_trans (b:=∫ x, s.indicator (fun _ => C) x * ‖w x‖ ∂μ)
    (integral_mono_ae (L2.integrable_inner _ _) (a.integrable_mul g) ?_)
    ((le_abs_self _).trans (n2_mul a g))
  filter_upwards [b,h] with x bx hx
  by_cases p : x ∈ s
  · rw [indicator_of_mem p]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right bx (norm_nonneg _))
  · simp [hx p]
end

namespace Dom
variable {D : Dom n}

lemma cutoff_energy {u w : D.W} {f : ℝ → ℝ} (b : ∀ x, deriv f x ∈ Icc (0:ℝ) 2)
    (g : ⇑(D.A w) =ᵐ[D.μ] (fun x => deriv f (D.J u x) • D.A u x)) :
    ‖D.A w‖ ^ 2 ≤ 2 * ⟪D.A u,D.A w⟫ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def,← integral_const_mul]
  refine integral_mono_ae (L2.integrable_inner _ _) ((L2.integrable_inner _ _).const_mul _) ?_
  filter_upwards [g] with x hx
  rw [hx,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  have a := b (D.J u x)
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right a.2 a.1) (sq_nonneg ‖D.A u x‖)]

lemma source_energy {u w : D.W} {Y : L D.μ ℝ} {k M B : ℝ}
    (sol : u = D.P Y) (c : 0 ≤ M) (e : ∀ᵐ x ∂D.μ, ‖Y x‖ ≤ M)
    (p : 0 < B) (a : ∀ v : D.W, ‖D.B v‖ ≤ B * ‖D.A v‖)
    (g : ‖D.A w‖ ^ 2 ≤ 2 * ⟪D.A u,D.A w⟫)
    (h : ∀ᵐ x ∂D.μ, |D.J u x| ≤ k → D.J w x = 0) :
    ‖D.A w‖ ≤ 2*M*B * D.μ.real (high u k) ^ (1/(2:ℝ)) := by
  have z : ∀ᵐ x ∂D.μ, x ∉ high u k → D.B w x = 0 := by
    filter_upwards [D.dp,D.J_ae w,h] with x hx j b
    intro l
    have s := b (not_le.mp l).le
    rw [j,Pi.mul_apply] at s
    exact (mul_eq_zero.mp s).resolve_left hx.ne'
  rw [sol,D.weak] at g
  have f := (level_pair _ _ c e (high_ms u k) z).trans
    (mul_le_mul_of_nonneg_left (a w) (by positivity))
  rcases (norm_nonneg (D.A w)).eq_or_lt with r|r
  · rw [← r];positivity
  exact le_of_mul_le_mul_right (by linarith only [g,f]) r
end Dom
end

section

lemma extinction {y : ℝ → ℝ} (a : Antitone y) (b : ∀ k, 0 ≤ y k)
    {p C : ℝ} (hp : 1 < p) (c : 0 < C)
    (h : ∀ k l : ℝ, 0 ≤ k → k < l → (l-k) * y l ≤ C * (y k)^p) :
    ∃ K : ℝ, y K = 0 := by
  let A := y 0 + 1
  have pa : 0 < A := by unfold A; linarith [b 0]
  let r := (2:ℝ)⁻¹
  have pr : 0 < r := by unfold r;norm_num
  have lr : r < 1 := by unfold r;norm_num
  let s := r ^ (p-1)
  have ps : 0 < s := by unfold s; positivity
  have ls : s < 1 := Real.rpow_lt_one pr.le lr (sub_pos.mpr hp)
  have eq : r^p = s*r := by
    rw [show s = r^p/r from Real.rpow_sub_one pr.ne' p, div_mul_cancel₀ _ pr.ne']
  let T := C * A^p / (A*r)
  have pt : 0 < T := by unfold T; positivity
  have et : T * (A*r) = C * A^p := div_mul_cancel₀ _ (by positivity)
  let K := T/(1-s)
  have pk : 0 < K := div_pos pt (sub_pos.mpr ls)
  have ek : K*(1-s) = T := div_mul_cancel₀ _ (sub_pos.mpr ls).ne'
  let k := fun n : ℕ => K * (1 - s^n)
  have kd (j) : k (j+1) - k j = T * s^j := by
    unfold k
    rw [pow_succ,← ek]
    ring
  have yk (j) : y (k j) ≤ A * r^j := by
    induction j with
    | zero => simp [k,A]
    | succ j ih =>
      have z : 0 ≤ k j := mul_nonneg pk.le (sub_nonneg.mpr (pow_le_one₀ ps.le ls.le))
      have l : 0 < k (j+1) - k j := by rw [kd];positivity
      apply le_of_mul_le_mul_left _ l
      refine (h _ _ z (sub_pos.mp l)).trans ?_
      refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (b _) ih (by linarith : 0 ≤ p)) c.le).trans ?_
      rw [Real.mul_rpow pa.le (by positivity),← Real.rpow_natCast_mul pr.le,
        mul_comm (j:ℝ), Real.rpow_mul_natCast pr.le,eq,mul_pow,kd,pow_succ]
      exact le_of_eq (by rw [← mul_assoc C,← et]; ring)
  refine ⟨K,le_antisymm ?_ (b _)⟩
  have t : Tendsto (fun j : ℕ => A*r^j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one pr.le lr).const_mul A
  refine ge_of_tendsto t (Eventually.of_forall fun j => (a ?_).trans (yk j))
  exact mul_le_of_le_one_right pk.le (sub_le_self _ (by positivity))
end

section
variable {n : ℕ}
namespace Dom
variable {D : Dom n}

lemma level_step {u : D.W} {Y : L D.μ ℝ} {q S M B : ℝ}
    (sol : u = D.P Y) (c : 0 ≤ M) (e : ∀ᵐ x ∂D.μ, ‖Y x‖ ≤ M)
    (p : 0 < B) (a : ∀ v : D.W, ‖D.B v‖ ≤ B * ‖D.A v‖)
    (s : D.Sq q S) (k l : ℝ) (hk : 0 ≤ k) (hl : k < l) :
    (l-k) * D.μ.real (high u l) ^ (1/q) ≤
      4*S*M*B * D.μ.real (high u k) ^ (1/(2:ℝ)) := by
  obtain ⟨f,d,z,r,i,j⟩ := truncation hk hl
  have b (x) : |deriv f x| ≤ 2 := by rw [abs_of_nonneg (r x).1];exact (r x).2
  obtain ⟨w,v,g⟩ := chain u d z b
  have m : ∀ᵐ x ∂D.μ, |D.J u x| ≤ k → D.J w x = 0 := by
    filter_upwards [v] with x hx
    rw [hx];exact i _
  have h := source_energy sol c e p a (cutoff_energy r g) m
  have t : ∀ᵐ x ∂D.μ, x ∈ high u l → (l-k)/2 ≤ |D.J w x| := by
    filter_upwards [v] with x hx
    rw [hx];exact j _
  have o := sob_level s w (high_ms u l) (by linarith : 0 ≤ (l-k)/2) t
  linarith only [o,mul_le_mul_of_nonneg_left h s.2.1.le]

lemma bounded {u : D.W} {Y : L D.μ ℝ} (sol : u = D.P Y)
    (e : ∃ M : ℝ, 0 < M ∧ ∀ᵐ x ∂D.μ, ‖Y x‖ ≤ M) : MemLp ⇑(D.J u) ⊤ D.μ := by
  obtain ⟨M,c,b⟩ := e
  obtain ⟨B,p,a⟩ := D.bw
  obtain ⟨q,S,s⟩ := D.sob
  have g := s.2.1
  have hq : 0 < q := by linarith [s.1]
  let y := fun t => D.μ.real (high u t) ^ (1/q)
  have y₀ (t) : 0 ≤ y t := by unfold y;positivity
  have ym : Antitone y := by
    intro k l h
    exact Real.rpow_le_rpow measureReal_nonneg
      (measureReal_mono (show high u l ⊆ high u k from fun _ hx => h.trans hx)) (by positivity)
  have r : ∀ k l : ℝ, 0 ≤ k → k < l → (l-k) * y l ≤ 4*S*M*B * (y k)^(q/2) := by
    intro k l hk hl
    unfold y
    rw [← Real.rpow_mul measureReal_nonneg,show 1/q*(q/2) = 1/(2:ℝ) by field_simp]
    exact level_step sol c.le b p a s k l hk hl
  obtain ⟨K,z⟩ := extinction ym y₀ (by linarith [s.1] : 1 < q/2)
    (by positivity : 0 < 4*S*M*B) r
  have f := (Real.rpow_eq_zero measureReal_nonneg (by positivity : (1:ℝ)/q ≠ 0)).mp z
  have hz : D.μ (high u K) = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp f
  refine MemLp.of_bound (Lp.memLp _).1 K ?_
  have q : ∀ᵐ x ∂D.μ, x ∉ high u K := ae_iff.mpr (by simpa using hz)
  filter_upwards [q] with x hx
  rw [Real.norm_eq_abs]
  exact (not_le.mp hx).le

end Dom
end

section

variable {n : ℕ} {D : Dom n}

namespace Data
variable (Q : Data D)

lemma weighted_integrable {v : Sc n} {w : D.W} (h : ⇑(D.J w) =ᵐ[D.μ] v)
    {f : Sc n} (m : ML D.μ (fun x => D.d x * f x)) :
    Integrable (fun x => f x * v x) D.μ := by
  refine (m.integrable_mul (Lp.memLp (D.B w))).congr ?_
  filter_upwards [h,D.J_ae w] with x hx e
  rw [Pi.mul_apply,← hx,e,Pi.mul_apply]
  ring

end Data
end

end Sing
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d00a857eccacecbc54fef7ad09e633d8b2a70f4a/proofs/arxiv-1909.04872.R1.H1.R1.H1.lean (via LTS Wiki)

namespace OMA.P_arxiv_1909_04872_R1_H1_R1_H1

open OMA.S_arxiv_1909_04872 OMA.R_arxiv_1909_04872_R1
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff InnerProductSpace Convolution

noncomputable section

variable {n : ℕ}

abbrev grad {n : ℕ} := @OMA.S_arxiv_1909_04872.gradient n

def coordDeriv (i : Fin n) (v : Space n → ℝ) (z : Space n) : ℝ :=
  fderiv ℝ v z (EuclideanSpace.single i 1)

def laplacian (v : Space n → ℝ) (z : Space n) : ℝ :=
  ∑ i : Fin n, coordDeriv i (coordDeriv i v) z

lemma gradient_apply (v : Space n → ℝ) (z : Space n) (i : Fin n) :
    grad v z i = coordDeriv i v z := rfl

lemma inner_gradient_eq_sum (u v : Space n → ℝ) (z : Space n) :
    ⟪grad u z, grad v z⟫_ℝ = ∑ i : Fin n, coordDeriv i u z * coordDeriv i v z := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [gradient_apply, mul_comm]

lemma inner_gradient_vec_eq_fderiv {v : Space n → ℝ} {z : Space n}
    (w : Space n) :
    ⟪grad v z, w⟫_ℝ = fderiv ℝ v z w := by
  have hw : w = ∑ i : Fin n, w i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hw]
  rw [map_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, gradient_apply, coordDeriv, RCLike.inner_apply, conj_trivial, mul_comm]

lemma norm_sq_gradient (v : Space n → ℝ) (z : Space n) :
    ‖grad v z‖ ^ 2 = ∑ i : Fin n, coordDeriv i v z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_gradient_eq_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma contDiff_coordDeriv {k : ℕ∞} {v : Space n → ℝ} (hv : ContDiff ℝ (k + 1) v) (i : Fin n) :
    ContDiff ℝ k (coordDeriv i v) := by
  have h1 : ContDiff ℝ k (fderiv ℝ v) := hv.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp h1

lemma contDiff_gradient {k : ℕ∞} {v : Space n → ℝ} (hv : ContDiff ℝ (k + 1) v) :
    ContDiff ℝ k (grad v) := by
  have h1 : ContDiff ℝ k (fun z (i : Fin n) => coordDeriv i v z) :=
    contDiff_pi.mpr fun i => contDiff_coordDeriv hv i
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.contDiff.comp h1

lemma continuous_laplacian {v : Space n → ℝ} (hv : ContDiff ℝ 2 v) :
    Continuous (laplacian v) := by
  unfold laplacian
  refine continuous_finset_sum _ fun i _ => ?_
  have h1 : ContDiff ℝ 1 (coordDeriv i v) := contDiff_coordDeriv (k := 1) hv i
  exact (contDiff_coordDeriv (k := 0) h1 i).continuous

lemma coordDeriv_mul {u v : Space n → ℝ} {z : Space n}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) (i : Fin n) :
    coordDeriv i (fun x => u x * v x) z = coordDeriv i u z * v z + u z * coordDeriv i v z := by
  unfold coordDeriv
  rw [fderiv_fun_mul hu hv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma coordDeriv_comp_real {f : ℝ → ℝ} {v : Space n → ℝ} {z : Space n}
    (hf : DifferentiableAt ℝ f (v z)) (hv : DifferentiableAt ℝ v z) (i : Fin n) :
    coordDeriv i (fun x => f (v x)) z = deriv f (v z) * coordDeriv i v z := by
  unfold coordDeriv
  have h := (hf.hasDerivAt.comp_hasFDerivAt z hv.hasFDerivAt).fderiv
  change fderiv ℝ (f ∘ v) z (EuclideanSpace.single i 1) = _
  rw [h]
  simp [smul_eq_mul, mul_comm]

lemma laplacian_comp_real {f : ℝ → ℝ} {v : Space n → ℝ} {z : Space n}
    (hf : ContDiff ℝ 2 f) (hv : ContDiff ℝ 2 v) :
    laplacian (fun x => f (v x)) z =
      deriv f (v z) * laplacian v z + deriv (deriv f) (v z) * ‖grad v z‖ ^ 2 := by
  have hv1 : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf' : Differentiable ℝ (deriv f) := by
    have h2 : (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 := rfl
    rw [h2, contDiff_succ_iff_deriv] at hf
    exact hf.2.2.differentiable one_ne_zero
  have hstep : ∀ i : Fin n, coordDeriv i (fun x => f (v x)) =
      fun x => deriv f (v x) * coordDeriv i v x := by
    intro i; ext x
    exact coordDeriv_comp_real (hf1 (v x)) (hv1 x) i
  unfold laplacian
  rw [norm_sq_gradient, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hstep i]
  have hci : DifferentiableAt ℝ (coordDeriv i v) z :=
    ((contDiff_coordDeriv (k := 1) hv i).differentiable (by norm_num)) z
  have hdfc : DifferentiableAt ℝ (fun x => deriv f (v x)) z := (hf' (v z)).comp z (hv1 z)
  rw [coordDeriv_mul hdfc hci i, coordDeriv_comp_real (hf' (v z)) (hv1 z) i]
  ring

lemma ball_infDist_subset {Ω : Set (Space n)} (hopen : IsOpen Ω) {z : Space n} (hz : z ∈ Ω) :
    Metric.ball z (Metric.infDist z (frontier Ω)) ⊆ Ω := by
  let B := Metric.ball z (Metric.infDist z (frontier Ω))
  have hdisj : Disjoint B (frontier Ω) := by
    rw [Set.disjoint_left]
    intro w hw hfr
    have hle : Metric.infDist z (frontier Ω) ≤ dist z w := Metric.infDist_le_dist_of_mem hfr
    rw [Metric.mem_ball, dist_comm] at hw
    exact not_le.mpr hw hle
  intro y hy
  by_contra hyΩ
  have hrad : 0 < Metric.infDist z (frontier Ω) :=
    lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hy)
  have hpc : IsPreconnected B := (convex_ball z _).isPreconnected
  have hsub : B ⊆ Ω ∪ (closure Ω)ᶜ := by
    intro w hw
    by_cases hwcl : w ∈ closure Ω
    · left
      by_contra hwΩ
      exact Set.disjoint_left.mp hdisj hw ⟨hwcl, fun h => hwΩ (interior_subset h)⟩
    · exact Or.inr hwcl
  have hne1 : (B ∩ Ω).Nonempty := ⟨z, Metric.mem_ball_self hrad, hz⟩
  have hne2 : (B ∩ (closure Ω)ᶜ).Nonempty := by
    refine ⟨y, hy, fun hycl => ?_⟩
    exact Set.disjoint_left.mp hdisj hy ⟨hycl, fun h => hyΩ (interior_subset h)⟩
  obtain ⟨w, _, hw1, hw2⟩ := hpc Ω (closure Ω)ᶜ hopen isClosed_closure.isOpen_compl hsub hne1 hne2
  exact hw2 (subset_closure hw1)

theorem exists_smooth_defining_fn (hn : 2 ≤ n) {Ω : Set (Space n)} (hΩ : IsC2Domain Ω) :
    let d := fun z => Metric.infDist z (frontier Ω)
    ∃ (ψ : Space n → ℝ) (c₀ C₀ c₁ M₀ δ₀ : ℝ),
      0 < c₀ ∧ 0 < C₀ ∧ 0 < c₁ ∧ 0 < M₀ ∧ 0 < δ₀ ∧
      ContDiff ℝ 2 ψ ∧
      (∀ z ∈ frontier Ω, ψ z = 0) ∧
      (∀ z ∈ Ω, c₀ * d z ≤ ψ z ∧ ψ z ≤ C₀ * d z) ∧
      (∀ z ∈ Ω, d z ≤ δ₀ → c₁ ≤ ‖grad ψ z‖) ∧
      (∀ z ∈ Ω, |laplacian ψ z| ≤ M₀) := by
  intro d
  obtain ⟨hopen, hconn, hbdd, hbdry⟩ := hΩ
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hfr_ne : (frontier Ω).Nonempty := nonempty_frontier_iff.mpr
    ⟨hconn.nonempty, fun e => NormedSpace.unbounded_univ ℝ (Space n) (e ▸ hbdd)⟩
  have hcl_compact : IsCompact (closure Ω) := hbdd.isCompact_closure
  have hfr_compact : IsCompact (frontier Ω) :=
    hcl_compact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfr_not_mem : ∀ z ∈ frontier Ω, z ∉ Ω := fun z hz h => hz.2 (hopen.interior_eq.symm ▸ h)
  have hchart : ∀ z ∈ frontier Ω, ∃ (V : Set (Space n)) (g : Space n → ℝ) (b : ContDiffBump z),
      IsOpen V ∧ z ∈ V ∧ Metric.closedBall z b.rOut ⊆ V ∧
      ContDiffOn ℝ 2 g V ∧ g z = 0 ∧
      (∀ y ∈ Metric.closedBall z b.rOut, fderiv ℝ g y ≠ 0) ∧
      (∀ y ∈ V, y ∈ Ω ↔ g y < 0) := by
    intro z hz
    obtain ⟨V, g, hVo, hzV, hgc, hgz, hgf, hiff⟩ := hbdry z hz
    have hcont_fd : ContinuousAt (fderiv ℝ g) z :=
      ((hgc.contDiffAt (hVo.mem_nhds hzV)).fderiv_right (m := 1) (by decide)).continuousAt
    have hnhds_ne : ∀ᶠ y in 𝓝 z, fderiv ℝ g y ≠ 0 :=
      hcont_fd.eventually (isOpen_ne.mem_nhds hgf)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hVo.mem_nhds hzV) hnhds_ne)
    refine ⟨V, g, ⟨r / 4, r / 2, by positivity, by linarith⟩, hVo, hzV, ?_, hgc, hgz, ?_, hiff⟩
    · intro y hy
      exact (hr_sub (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (by linarith))).1
    · intro y hy
      exact (hr_sub (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (by linarith))).2
  choose V g b hVo hzV hbV hgc hgz hgf hiff using hchart
  have hcov_fr : frontier Ω ⊆ ⋃ z : frontier Ω, Metric.ball (z : Space n) (b z.1 z.2).rIn := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (b z hz).rIn_pos⟩
  obtain ⟨S, hS⟩ := hfr_compact.elim_finite_subcover
    (fun z : frontier Ω => Metric.ball (z : Space n) (b z.1 z.2).rIn)
    (fun _ => Metric.isOpen_ball) hcov_fr
  have hpiece_cd : ∀ s : frontier Ω, ContDiff ℝ 2 (fun y => (b s.1 s.2) y * (-g s.1 s.2 y)) := by
    intro s
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ V s.1 s.2
    · exact (b s.1 s.2).contDiffAt.mul ((hgc s.1 s.2).contDiffAt ((hVo s.1 s.2).mem_nhds hy)).neg
    · have hnot : y ∉ Metric.closedBall s.1 (b s.1 s.2).rOut := fun h => hy (hbV s.1 s.2 h)
      have hev : (fun x => (b s.1 s.2) x * (-g s.1 s.2 x)) =ᶠ[𝓝 y] 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot] with x hx
        have hx' : (b s.1 s.2).rOut ≤ dist x s.1 := le_of_lt (not_le.mp hx)
        simp [(b s.1 s.2).zero_of_le_dist hx']
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  have hg_zero_fr : ∀ (s : frontier Ω) {y : Space n}, y ∈ V s.1 s.2 → y ∈ frontier Ω →
      g s.1 s.2 y = 0 := by
    intro s y hyV hyfr
    have hge : 0 ≤ g s.1 s.2 y := not_lt.mp ((hiff s.1 s.2 y hyV).not.mp (hfr_not_mem y hyfr))
    have hle : g s.1 s.2 y ≤ 0 := by
      have hcont : ContinuousAt (g s.1 s.2) y :=
        ((hgc s.1 s.2).continuousOn).continuousAt ((hVo s.1 s.2).mem_nhds hyV)
      have hmem : y ∈ closure Ω := hyfr.1
      rw [mem_closure_iff_seq_limit] at hmem
      obtain ⟨u, huΩ, hu_lim⟩ := hmem
      have hev : ∀ᶠ k in atTop, g s.1 s.2 (u k) ≤ 0 := by
        filter_upwards [hu_lim.eventually ((hVo s.1 s.2).mem_nhds hyV)] with k hk
        exact ((hiff s.1 s.2 (u k) hk).mp (huΩ k)).le
      exact le_of_tendsto (hcont.tendsto.comp hu_lim) hev
    exact le_antisymm hle hge
  let U_fr : Set (Space n) := ⋃ s ∈ S, Metric.ball (s : Space n) (b s.1 s.2).rIn
  let K_int : Set (Space n) := closure Ω \ U_fr
  have hU_fr_open : IsOpen U_fr := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hK_int_compact : IsCompact K_int := hcl_compact.diff hU_fr_open
  have hK_int_sub : K_int ⊆ Ω := by
    intro y ⟨hycl, hynU⟩
    by_contra hyΩ
    have hyfr : y ∈ frontier Ω := ⟨hycl, fun h => hyΩ (interior_subset h)⟩
    exact hynU (hS hyfr)
  have hint_bump : ∀ y ∈ K_int, ∃ bi : ContDiffBump y, Metric.closedBall y bi.rOut ⊆ Ω := by
    intro y hy
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen y (hK_int_sub hy)
    refine ⟨⟨r / 4, r / 2, by positivity, by linarith⟩, ?_⟩
    intro x hx
    exact hr_sub (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith))
  choose bi hbi_sub using hint_bump
  obtain ⟨T, hT⟩ := hK_int_compact.elim_finite_subcover
    (fun y : K_int => Metric.ball (y : Space n) (bi y.1 y.2).rIn)
    (fun _ => Metric.isOpen_ball)
    (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (bi y hy).rIn_pos⟩)
  let χ₀ : Space n → ℝ := fun y => ∑ t ∈ T, (bi t.1 t.2) y
  let ψ : Space n → ℝ := fun y => χ₀ y + ∑ s ∈ S, (b s.1 s.2) y * (-g s.1 s.2 y)
  have hχ₀_cd : ContDiff ℝ 2 χ₀ :=
    ContDiff.sum fun t _ => (bi t.1 t.2).contDiff
  have hψ_cd : ContDiff ℝ 2 ψ :=
    hχ₀_cd.add (ContDiff.sum fun s _ => hpiece_cd s)
  have hχ₀_zero_nhds : ∀ z ∈ frontier Ω, χ₀ =ᶠ[𝓝 z] 0 := by
    intro z hz
    have hnot : ∀ t ∈ T, z ∉ Metric.closedBall t.1 (bi t.1 t.2).rOut := fun t _ h =>
      hfr_not_mem z hz (hbi_sub t.1 t.2 h)
    have hopen_c : IsOpen (⋂ t ∈ T, (Metric.closedBall t.1 (bi t.1 t.2).rOut)ᶜ) :=
      isOpen_biInter_finset fun t _ => Metric.isClosed_closedBall.isOpen_compl
    have hz_mem : z ∈ ⋂ t ∈ T, (Metric.closedBall t.1 (bi t.1 t.2).rOut)ᶜ :=
      mem_iInter₂.mpr hnot
    filter_upwards [hopen_c.mem_nhds hz_mem] with y hy
    simp only [Pi.zero_apply, χ₀]
    refine Finset.sum_eq_zero fun t ht => ?_
    have hy' : y ∉ Metric.closedBall t.1 (bi t.1 t.2).rOut := by
      simpa using mem_iInter₂.mp hy t ht
    exact (bi t.1 t.2).zero_of_le_dist (le_of_lt (not_le.mp hy'))
  have hψ_fr : ∀ z ∈ frontier Ω, ψ z = 0 := by
    intro z hz
    have h0 : χ₀ z = 0 := (hχ₀_zero_nhds z hz).eq_of_nhds
    simp only [ψ, h0, zero_add]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : z ∈ Metric.closedBall s.1 (b s.1 s.2).rOut
    · rw [hg_zero_fr s (hbV s.1 s.2 hs) hz]; simp
    · rw [(b s.1 s.2).zero_of_le_dist (le_of_lt (not_le.mp hs))]; simp
  have hψ_pos : ∀ z ∈ Ω, 0 < ψ z := by
    intro z hz
    have hterm_χ₀ : ∀ t ∈ T, 0 ≤ (bi t.1 t.2) z := fun t _ => (bi t.1 t.2).nonneg
    have hterm_S : ∀ s ∈ S, 0 ≤ (b s.1 s.2) z * (-g s.1 s.2 z) := by
      intro s _
      by_cases hs : z ∈ Metric.closedBall s.1 (b s.1 s.2).rOut
      · exact mul_nonneg (b s.1 s.2).nonneg (neg_nonneg.mpr ((hiff s.1 s.2 z (hbV s.1 s.2 hs)).mp hz).le)
      · rw [(b s.1 s.2).zero_of_le_dist (le_of_lt (not_le.mp hs))]; simp
    by_cases hU : z ∈ U_fr
    · obtain ⟨s, hsS, hzb⟩ := mem_iUnion₂.mp hU
      have hpos_b : 0 < (b s.1 s.2) z :=
        (b s.1 s.2).pos_of_mem_ball (Metric.ball_subset_ball (b s.1 s.2).rIn_lt_rOut.le hzb)
      have hzV_s : z ∈ V s.1 s.2 :=
        hbV s.1 s.2 (Metric.ball_subset_closedBall (Metric.ball_subset_ball (b s.1 s.2).rIn_lt_rOut.le hzb))
      have hpos_g : 0 < -g s.1 s.2 z := neg_pos.mpr ((hiff s.1 s.2 z hzV_s).mp hz)
      have hsum_pos : 0 < ∑ s' ∈ S, (b s'.1 s'.2) z * (-g s'.1 s'.2 z) :=
        Finset.sum_pos' hterm_S ⟨s, hsS, mul_pos hpos_b hpos_g⟩
      exact lt_of_lt_of_le hsum_pos (le_add_of_nonneg_left (Finset.sum_nonneg hterm_χ₀))
    · have hzK : z ∈ K_int := ⟨subset_closure hz, hU⟩
      obtain ⟨t, htT, hzt⟩ := mem_iUnion₂.mp (hT hzK)
      have hpos_bi : 0 < (bi t.1 t.2) z :=
        (bi t.1 t.2).pos_of_mem_ball (Metric.ball_subset_ball (bi t.1 t.2).rIn_lt_rOut.le hzt)
      have hχ₀_pos : 0 < χ₀ z := Finset.sum_pos' hterm_χ₀ ⟨t, htT, hpos_bi⟩
      exact lt_of_lt_of_le hχ₀_pos (le_add_of_nonneg_right (Finset.sum_nonneg hterm_S))
  have hgrad_ne : ∀ z ∈ frontier Ω, grad ψ z ≠ 0 := by
    intro z hz
    obtain ⟨s₀, hs₀S, hzs₀⟩ := mem_iUnion₂.mp (hS hz)
    have hzs₀_out : z ∈ Metric.ball s₀.1 (b s₀.1 s₀.2).rOut :=
      Metric.ball_subset_ball (b s₀.1 s₀.2).rIn_lt_rOut.le hzs₀
    have hzs₀_cl : z ∈ Metric.closedBall s₀.1 (b s₀.1 s₀.2).rOut :=
      Metric.ball_subset_closedBall hzs₀_out
    have hzs₀V : z ∈ V s₀.1 s₀.2 := hbV s₀.1 s₀.2 hzs₀_cl
    have hb₀_pos : 0 < (b s₀.1 s₀.2) z := (b s₀.1 s₀.2).pos_of_mem_ball hzs₀_out
    have hgf_z : fderiv ℝ (g s₀.1 s₀.2) z ≠ 0 := hgf s₀.1 s₀.2 z hzs₀_cl
    obtain ⟨v, hv_ne⟩ : ∃ v, fderiv ℝ (g s₀.1 s₀.2) z v ≠ 0 := by
      by_contra h
      push Not at h
      exact hgf_z (ContinuousLinearMap.ext h)
    let w : Space n := if fderiv ℝ (g s₀.1 s₀.2) z v < 0 then v else -v
    have hw_neg : fderiv ℝ (g s₀.1 s₀.2) z w < 0 := by
      dsimp only [w]
      split_ifs with h
      · exact h
      · rw [map_neg]
        exact neg_lt_zero.mpr (lt_of_le_of_ne (not_lt.mp h) hv_ne.symm)
    have hg₀_diff : HasFDerivAt (g s₀.1 s₀.2) (fderiv ℝ (g s₀.1 s₀.2) z) z :=
      (((hgc s₀.1 s₀.2).contDiffAt ((hVo s₀.1 s₀.2).mem_nhds hzs₀V)).differentiableAt (by norm_num)).hasFDerivAt
    have hcurve_g₀ : HasDerivAt (fun t : ℝ => g s₀.1 s₀.2 (z + t • w)) (fderiv ℝ (g s₀.1 s₀.2) z w) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => z + t • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
      have hg₀_diff' : HasFDerivAt (g s₀.1 s₀.2) (fderiv ℝ (g s₀.1 s₀.2) z) (z + (0 : ℝ) • w) := by
        simpa using hg₀_diff
      exact hg₀_diff'.comp_hasDerivAt 0 hlin
    have hzero_g₀ : g s₀.1 s₀.2 (z + (0 : ℝ) • w) = 0 := by
      simpa using hg_zero_fr s₀ hzs₀V hz
    have hmem_Ω_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, z + t • w ∈ Ω := by
      have hslope : Tendsto (fun t : ℝ => (g s₀.1 s₀.2 (z + t • w) - 0) / t) (𝓝[>] 0)
          (𝓝 (fderiv ℝ (g s₀.1 s₀.2) z w)) := by
        have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hcurve_g₀).mono_left
          (nhdsWithin_mono 0 (fun t ht => ne_of_gt ht))
        refine hs.congr fun t => ?_
        rw [zero_add, hzero_g₀, smul_eq_mul, div_eq_inv_mul]
      have hV_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, z + t • w ∈ V s₀.1 s₀.2 := by
        have hcont_l : Continuous (fun t : ℝ => z + t • w) := by fun_prop
        have h0V : z + (0 : ℝ) • w ∈ V s₀.1 s₀.2 := by simpa using hzs₀V
        exact (hcont_l.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually ((hVo s₀.1 s₀.2).mem_nhds h0V)
      filter_upwards [hslope.eventually (gt_mem_nhds hw_neg), self_mem_nhdsWithin, hV_ev] with t ht htpos htV
      have hg_neg : g s₀.1 s₀.2 (z + t • w) < 0 := by
        have h1 : g s₀.1 s₀.2 (z + t • w) / t < 0 := by rwa [sub_zero] at ht
        have h2 := mul_lt_mul_of_pos_right h1 htpos
        rwa [div_mul_cancel₀ _ htpos.ne', zero_mul] at h2
      exact (hiff s₀.1 s₀.2 (z + t • w) htV).mpr hg_neg
    have hfd_χ₀ : fderiv ℝ χ₀ z = 0 := by
      rw [(hχ₀_zero_nhds z hz).fderiv_eq]
      exact fderiv_const_apply (0 : ℝ)
    have hfd_piece : ∀ s ∈ S, 0 ≤ fderiv ℝ (fun y => (b s.1 s.2) y * (-g s.1 s.2 y)) z w := by
      intro s _
      have hdiff_p : HasFDerivAt (fun y => (b s.1 s.2) y * (-g s.1 s.2 y))
          (fderiv ℝ (fun y => (b s.1 s.2) y * (-g s.1 s.2 y)) z) z :=
        ((hpiece_cd s).differentiable (by norm_num) z).hasFDerivAt
      have hcurve_p : HasDerivAt (fun t : ℝ => (b s.1 s.2) (z + t • w) * (-g s.1 s.2 (z + t • w)))
          (fderiv ℝ (fun y => (b s.1 s.2) y * (-g s.1 s.2 y)) z w) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => z + t • w) w 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
        have hdiff_p' : HasFDerivAt (fun y => (b s.1 s.2) y * (-g s.1 s.2 y))
            (fderiv ℝ (fun y => (b s.1 s.2) y * (-g s.1 s.2 y)) z) (z + (0 : ℝ) • w) := by
          simpa using hdiff_p
        exact hdiff_p'.comp_hasDerivAt 0 hlin
      have hp0 : (b s.1 s.2) z * (-g s.1 s.2 z) = 0 := by
        by_cases hs : z ∈ Metric.closedBall s.1 (b s.1 s.2).rOut
        · rw [hg_zero_fr s (hbV s.1 s.2 hs) hz]; simp
        · rw [(b s.1 s.2).zero_of_le_dist (le_of_lt (not_le.mp hs))]; simp
      have hslope : Tendsto (fun t : ℝ => ((b s.1 s.2) (z + t • w) * (-g s.1 s.2 (z + t • w)) - 0) / t)
          (𝓝[>] 0) (𝓝 (fderiv ℝ (fun y => (b s.1 s.2) y * (-g s.1 s.2 y)) z w)) := by
        have hp0' : (b s.1 s.2) (z + (0 : ℝ) • w) * (-g s.1 s.2 (z + (0 : ℝ) • w)) = 0 := by simpa using hp0
        have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hcurve_p).mono_left
          (nhdsWithin_mono 0 (fun t ht => ne_of_gt ht))
        refine hs.congr fun t => ?_
        rw [zero_add, hp0', smul_eq_mul, div_eq_inv_mul]
      refine ge_of_tendsto hslope ?_
      filter_upwards [hmem_Ω_ev, self_mem_nhdsWithin] with t htΩ htpos
      rw [sub_zero]
      apply div_nonneg _ htpos.le
      by_cases hs : z + t • w ∈ Metric.closedBall s.1 (b s.1 s.2).rOut
      · exact mul_nonneg (b s.1 s.2).nonneg
          (neg_nonneg.mpr ((hiff s.1 s.2 _ (hbV s.1 s.2 hs)).mp htΩ).le)
      · rw [(b s.1 s.2).zero_of_le_dist (le_of_lt (not_le.mp hs))]; simp
    have hfd_s₀ : 0 < fderiv ℝ (fun y => (b s₀.1 s₀.2) y * (-g s₀.1 s₀.2 y)) z w := by
      have hb_diff : DifferentiableAt ℝ (b s₀.1 s₀.2) z := ((b s₀.1 s₀.2).contDiffAt (n := 1)).differentiableAt one_ne_zero
      have hng_diff : DifferentiableAt ℝ (fun y => -g s₀.1 s₀.2 y) z := hg₀_diff.differentiableAt.neg
      rw [fderiv_fun_mul hb_diff hng_diff]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
        hg_zero_fr s₀ hzs₀V hz, neg_zero, zero_mul, add_zero, fderiv_fun_neg, ContinuousLinearMap.neg_apply]
      exact mul_pos hb₀_pos (neg_pos.mpr hw_neg)
    have hfd_ψ_pos : 0 < fderiv ℝ ψ z w := by
      have hsum_diff : DifferentiableAt ℝ (fun y => ∑ s ∈ S, (b s.1 s.2) y * (-g s.1 s.2 y)) z :=
        DifferentiableAt.fun_sum fun s _ => (hpiece_cd s).differentiable (by norm_num) z
      have hχ_diff : DifferentiableAt ℝ χ₀ z := hχ₀_cd.differentiable (by norm_num) z
      have hψ_fd : fderiv ℝ ψ z = fderiv ℝ χ₀ z + ∑ s ∈ S, fderiv ℝ (fun y => (b s.1 s.2) y * (-g s.1 s.2 y)) z := by
        show fderiv ℝ (fun y => χ₀ y + ∑ s ∈ S, (b s.1 s.2) y * (-g s.1 s.2 y)) z = _
        rw [fderiv_fun_add hχ_diff hsum_diff, fderiv_fun_sum fun s _ => (hpiece_cd s).differentiable (by norm_num) z]
      rw [hψ_fd, hfd_χ₀, zero_add, ContinuousLinearMap.sum_apply]
      exact Finset.sum_pos' hfd_piece ⟨s₀, hs₀S, hfd_s₀⟩
    intro hzero
    rw [← inner_gradient_vec_eq_fderiv w, hzero, inner_zero_left] at hfd_ψ_pos
    exact lt_irrefl 0 hfd_ψ_pos
  obtain ⟨M₀', hM₀'⟩ := hcl_compact.exists_bound_of_continuousOn (continuous_laplacian hψ_cd).continuousOn
  let M₀ := max 1 M₀'
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM₀_bound : ∀ z ∈ Ω, |laplacian ψ z| ≤ M₀ := fun z hz =>
    (show |laplacian ψ z| ≤ M₀' by simpa only [Real.norm_eq_abs] using hM₀' z (subset_closure hz)).trans
      (le_max_right _ _)
  have hcont_fdψ : Continuous (fderiv ℝ ψ) := (hψ_cd.fderiv_right (m := 1) (by decide)).continuous
  obtain ⟨L₀', hL₀'⟩ := hcl_compact.exists_bound_of_continuousOn hcont_fdψ.continuousOn
  let C₀ := max 1 L₀'
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨R_dom, hR_dom⟩ := hbdd.subset_closedBall (0 : Space n)
  have hcl_sub_ball : closure Ω ⊆ Metric.closedBall (0 : Space n) R_dom :=
    closure_minimal hR_dom Metric.isClosed_closedBall
  have hcomp_ball : IsCompact (Metric.closedBall (0 : Space n) R_dom) := isCompact_closedBall (0 : Space n) R_dom
  let hessNorm : Space n → ℝ := fun x => ∑ i : Fin n, ∑ j : Fin n, |coordDeriv i (coordDeriv j ψ) x|
  have hhess_cont : Continuous hessNorm :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      ((contDiff_coordDeriv (k := 0) (contDiff_coordDeriv (k := 1) hψ_cd j) i).continuous).abs
  obtain ⟨M₂', hM₂'⟩ := hcomp_ball.exists_bound_of_continuousOn hhess_cont.continuousOn
  have hM₂'_norm : ∀ x ∈ Metric.closedBall (0 : Space n) R_dom, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ M₂' := by
    intro x hx
    have hM₂'_ge : hessNorm x ≤ M₂' := by
      have hnn : 0 ≤ hessNorm x := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hb := hM₂' x hx
      rw [Real.norm_eq_abs, abs_of_nonneg hnn] at hb
      exact hb
    have hM₂'_nn : 0 ≤ M₂' := (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hM₂'_ge
    have hbasis : ∀ v : Space n, v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := fun v => by
      ext k; simp [WithLp.ofLp_sum, Finset.sum_apply, EuclideanSpace.single_apply, Pi.single_apply]
    have hfd_ij : ∀ i j : Fin n, fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        coordDeriv i (coordDeriv j ψ) x := fun i j => by
      have hdiff1 : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
        (hψ_cd.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero x
      have hcomp := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp x hdiff1.hasFDerivAt
      have heq : ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))) ∘ fderiv ℝ ψ) = coordDeriv j ψ := rfl
      rw [heq] at hcomp
      change _ = fderiv ℝ (coordDeriv j ψ) x (EuclideanSpace.single i 1)
      rw [hcomp.fderiv]
      rfl
    refine ContinuousLinearMap.opNorm_le_bound _ hM₂'_nn fun v => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM₂'_nn (norm_nonneg v)) fun w => ?_
    calc ‖fderiv ℝ (fderiv ℝ ψ) x v w‖
        = |∑ i : Fin n, ∑ j : Fin n, v i * w j * coordDeriv i (coordDeriv j ψ) x| := by
          rw [Real.norm_eq_abs]
          congr 1
          conv_lhs => rw [hbasis v]
          rw [map_sum, ContinuousLinearMap.sum_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
          conv_lhs => rw [hbasis w]
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, smul_eq_mul, hfd_ij i j]; ring
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |v i * w j * coordDeriv i (coordDeriv j ψ) x| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖v‖ * ‖w‖ * |coordDeriv i (coordDeriv j ψ) x| := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          have hvi : |v i| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
          have hwj : |w j| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w j
          exact mul_le_mul_of_nonneg_right (mul_le_mul hvi hwj (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
      _ = hessNorm x * ‖v‖ * ‖w‖ := by
          dsimp only [hessNorm]
          simp only [← Finset.mul_sum]; ring
      _ ≤ M₂' * ‖v‖ * ‖w‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM₂'_ge (norm_nonneg _)) (norm_nonneg _)
  let M₂ := max 1 M₂'
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcont_grad : Continuous (fun z => ‖grad ψ z‖) :=
    (contDiff_gradient (k := 1) hψ_cd).continuous.norm
  obtain ⟨z_min, hz_min_fr, hz_min⟩ := hfr_compact.exists_isMinOn hfr_ne hcont_grad.continuousOn
  let c₁_fr := ‖grad ψ z_min‖
  have hc₁_fr_pos : 0 < c₁_fr := norm_pos_iff.mpr (hgrad_ne z_min hz_min_fr)
  let c₁ := c₁_fr / 2
  have hc₁_pos : 0 < c₁ := by positivity
  have huc_grad : UniformContinuousOn (fun z => ‖grad ψ z‖) (closure Ω) :=
    hcl_compact.uniformContinuousOn_of_continuous hcont_grad.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc_grad
  obtain ⟨δ_g, hδ_g_pos, hδ_g⟩ := huc_grad c₁ hc₁_pos
  let δ₀ := min (δ_g / 2) (c₁ / (2 * M₂))
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  have hgrad_bdry : ∀ z ∈ Ω, d z ≤ δ₀ → c₁ ≤ ‖grad ψ z‖ := by
    intro z hz hdz
    obtain ⟨z₀, hz₀_fr, hdz₀⟩ := hfr_compact.exists_infDist_eq_dist hfr_ne z
    have hdist_lt : dist z z₀ < δ_g := by
      rw [← hdz₀]
      exact lt_of_le_of_lt (hdz.trans (min_le_left _ _)) (by linarith)
    have hclose := hδ_g z (subset_closure hz) z₀ (frontier_subset_closure hz₀_fr) hdist_lt
    rw [Real.dist_eq, abs_lt] at hclose
    have hz₀_ge : c₁_fr ≤ ‖grad ψ z₀‖ := hz_min hz₀_fr
    dsimp only [c₁] at *
    linarith
  have hψ_upper : ∀ z ∈ Ω, ψ z ≤ C₀ * d z := by
    intro z hz
    obtain ⟨z₀, hz₀_fr, hdz₀⟩ := hfr_compact.exists_infDist_eq_dist hfr_ne z
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, z₀ + t • (z - z₀) ∈ closure Ω := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · simpa using frontier_subset_closure hz₀_fr
      · apply subset_closure
        apply ball_infDist_subset hopen hz
        rw [Metric.mem_ball, dist_eq_norm]
        have heq : z₀ + t • (z - z₀) - z = -(1 - t) • (z - z₀) := by module
        rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith [ht.2]), ← dist_eq_norm,
          ← hdz₀]
        have hpos_d : 0 < d z := (isClosed_frontier.notMem_iff_infDist_pos hfr_ne).mp
          (fun h => hfr_not_mem z h hz)
        nlinarith
    let γ : ℝ → Space n := fun t => z₀ + t • (z - z₀)
    have hderiv_γ : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s => ψ (γ s)) (fderiv ℝ ψ (γ t) (z - z₀)) t := by
      intro t _
      have hlin : HasDerivAt γ (z - z₀) t := by
        have h := ((hasDerivAt_id t).smul_const (z - z₀)).const_add z₀
        rwa [one_smul] at h
      exact (hψ_cd.differentiable (by norm_num) (γ t)).hasFDerivAt.comp_hasDerivAt t hlin
    have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ ψ (γ t) (z - z₀)‖ ≤ C₀ * d z := by
      intro t ht
      have hfd_le : ‖fderiv ℝ ψ (γ t)‖ ≤ C₀ :=
        (hL₀' (γ t) (hseg t ht)).trans (le_max_right _ _)
      calc ‖fderiv ℝ ψ (γ t) (z - z₀)‖
          ≤ ‖fderiv ℝ ψ (γ t)‖ * ‖z - z₀‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C₀ * ‖z - z₀‖ := mul_le_mul_of_nonneg_right hfd_le (norm_nonneg _)
        _ = C₀ * d z := by rw [← dist_eq_norm, ← hdz₀]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => ψ (γ s)) (f' := fun s => fderiv ℝ ψ (γ s) (z - z₀))
      (s := Icc 0 1) (x := 0) (y := 1)
      (fun t ht => (hderiv_γ t ht).hasDerivWithinAt) hbound
      (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hγ0 : ψ (γ 0) = 0 := by simp [γ, hψ_fr z₀ hz₀_fr]
    have hγ1 : ψ (γ 1) = ψ z := by simp [γ]
    rw [hγ1, hγ0, sub_zero, Real.norm_eq_abs, sub_zero, norm_one, mul_one] at hmvt
    exact (le_abs_self _).trans hmvt
  have hψ_lower_near : ∀ z ∈ Ω, d z ≤ δ₀ → c₁ * d z ≤ ψ z := by
    intro z hz hdz
    have hpos_d : 0 < d z := (isClosed_frontier.notMem_iff_infDist_pos hfr_ne).mp
      (fun h => hfr_not_mem z h hz)
    obtain ⟨z₀, hz₀_fr, hdz₀⟩ := hfr_compact.exists_infDist_eq_dist hfr_ne z
    have hnorm_eq : ‖z - z₀‖ = d z := by rw [← dist_eq_norm, ← hdz₀]
    have hfd_pos_dir : ∀ v : Space n, 0 < ⟪v, z - z₀⟫_ℝ → 0 ≤ fderiv ℝ ψ z₀ v := by
      intro v hv
      have hcurve : HasDerivAt (fun t : ℝ => ψ (z₀ + t • v)) (fderiv ℝ ψ z₀ v) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => z₀ + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z₀
        have hψd : HasFDerivAt ψ (fderiv ℝ ψ z₀) (z₀ + (0 : ℝ) • v) := by
          simpa using (hψ_cd.differentiable (by norm_num) z₀).hasFDerivAt
        exact hψd.comp_hasDerivAt 0 hlin
      have hslope : Tendsto (fun t : ℝ => (ψ (z₀ + t • v) - 0) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ ψ z₀ v)) := by
        have h0 : ψ (z₀ + (0 : ℝ) • v) = 0 := by simpa using hψ_fr z₀ hz₀_fr
        have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hcurve).mono_left
          (nhdsWithin_mono 0 (fun t ht => ne_of_gt ht))
        refine hs.congr fun t => ?_
        rw [zero_add, h0, smul_eq_mul, div_eq_inv_mul]
      refine ge_of_tendsto hslope ?_
      have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t * ‖v‖ ^ 2 < 2 * ⟪v, z - z₀⟫_ℝ := by
        have ht0 : Tendsto (fun t : ℝ => t * ‖v‖ ^ 2) (𝓝[>] 0) (𝓝 (0 * ‖v‖ ^ 2)) :=
          (continuous_id.mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        rw [zero_mul] at ht0
        exact ht0.eventually (gt_mem_nhds (by linarith))
      filter_upwards [hsmall, self_mem_nhdsWithin] with t ht htpos
      have hin_ball : z₀ + t • v ∈ Metric.ball z (d z) := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsq : ‖z₀ + t • v - z‖ ^ 2 < (d z) ^ 2 := by
          have heq : z₀ + t • v - z = t • v - (z - z₀) := by module
          rw [heq, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos htpos,
            mul_pow, real_inner_smul_left, hnorm_eq]
          have hmul : t ^ 2 * ‖v‖ ^ 2 < 2 * (t * ⟪v, z - z₀⟫_ℝ) := by
            have h1 := mul_lt_mul_of_pos_left ht htpos
            linarith [show t * (t * ‖v‖ ^ 2) = t ^ 2 * ‖v‖ ^ 2 by ring,
              show t * (2 * ⟪v, z - z₀⟫_ℝ) = 2 * (t * ⟪v, z - z₀⟫_ℝ) by ring]
          linarith
        nlinarith [norm_nonneg (z₀ + t • v - z)]
      rw [sub_zero]
      exact div_nonneg (hψ_pos _ (ball_infDist_subset hopen hz hin_ball)).le htpos.le
    have hfd_orth : ∀ v : Space n, ⟪v, z - z₀⟫_ℝ = 0 → fderiv ℝ ψ z₀ v = 0 := by
      intro v hv
      have hge : ∀ w : Space n, ⟪w, z - z₀⟫_ℝ = 0 → 0 ≤ fderiv ℝ ψ z₀ w := by
        intro w hw
        have hlim : Tendsto (fun k : ℕ => fderiv ℝ ψ z₀ (w + ((k : ℝ) + 1)⁻¹ • (z - z₀))) atTop
            (𝓝 (fderiv ℝ ψ z₀ w)) := by
          have h1 : Tendsto (fun k : ℕ => w + ((k : ℝ) + 1)⁻¹ • (z - z₀)) atTop (𝓝 (w + (0 : ℝ) • (z - z₀))) :=
            tendsto_const_nhds.add ((tendsto_one_div_add_atTop_nhds_zero_nat.congr (fun k => one_div _)).smul_const _)
          rw [zero_smul, add_zero] at h1
          exact (fderiv ℝ ψ z₀).continuous.continuousAt.tendsto.comp h1
        refine ge_of_tendsto hlim (Eventually.of_forall fun k => hfd_pos_dir _ ?_)
        rw [inner_add_left, hw, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm_eq]
        positivity
      have h1 := hge v hv
      have h2 := hge (-v) (by rw [inner_neg_left, hv, neg_zero])
      rw [map_neg] at h2
      linarith
    have hfd_main : fderiv ℝ ψ z₀ (z - z₀) = ‖grad ψ z₀‖ * d z := by
      let u := grad ψ z₀
      let w₀ := (d z)⁻¹ • (z - z₀)
      have hw₀_norm : ‖w₀‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos_d), hnorm_eq, inv_mul_cancel₀ hpos_d.ne']
      let u_perp := u - ⟪u, w₀⟫_ℝ • w₀
      have horth : ⟪u_perp, z - z₀⟫_ℝ = 0 := by
        dsimp only [u_perp, w₀]
        rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hnorm_eq]
        field_simp [hpos_d.ne']
        ring
      have hu_perp_zero : u_perp = 0 := by
        have h0 : ⟪u, u_perp⟫_ℝ = 0 := by
          rw [inner_gradient_vec_eq_fderiv]; exact hfd_orth u_perp horth
        have hw₀_perp : ⟪w₀, u_perp⟫_ℝ = 0 := by
          dsimp only [w₀]
          rw [real_inner_smul_left, real_inner_comm, horth, mul_zero]
        have hsq : ‖u_perp‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq]
          calc ⟪u_perp, u_perp⟫_ℝ = ⟪u - ⟪u, w₀⟫_ℝ • w₀, u_perp⟫_ℝ := rfl
            _ = ⟪u, u_perp⟫_ℝ - ⟪u, w₀⟫_ℝ * ⟪w₀, u_perp⟫_ℝ := by
              rw [inner_sub_left, real_inner_smul_left]
            _ = 0 := by rw [h0, hw₀_perp, mul_zero, sub_zero]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      have hu_eq : u = ⟪u, w₀⟫_ℝ • w₀ := sub_eq_zero.mp hu_perp_zero
      have hge0 : 0 ≤ ⟪u, z - z₀⟫_ℝ := by
        rw [inner_gradient_vec_eq_fderiv]
        apply hfd_pos_dir
        rw [real_inner_self_eq_norm_sq, hnorm_eq]
        positivity
      have hcoeff_nn : 0 ≤ ⟪u, w₀⟫_ℝ := by
        dsimp only [w₀]
        rw [real_inner_smul_right]
        exact mul_nonneg (inv_nonneg.mpr hpos_d.le) hge0
      have hnorm_u : ‖u‖ = ⟪u, w₀⟫_ℝ := by
        conv_lhs => rw [hu_eq]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff_nn, hw₀_norm, mul_one]
      rw [← inner_gradient_vec_eq_fderiv]
      change ⟪u, z - z₀⟫_ℝ = ‖u‖ * d z
      rw [hnorm_u]
      dsimp only [w₀]
      rw [real_inner_smul_right]
      field_simp [hpos_d.ne']
    let γ : ℝ → Space n := fun t => z₀ + t • (z - z₀)
    have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall (0 : Space n) R_dom := by
      intro t ht
      have hmem0 : z₀ ∈ Metric.closedBall (0 : Space n) R_dom := hcl_sub_ball (frontier_subset_closure hz₀_fr)
      have hmem1 : z ∈ Metric.closedBall (0 : Space n) R_dom := hcl_sub_ball (subset_closure hz)
      have hconv := convex_closedBall (0 : Space n) R_dom
      have hγ_eq : γ t = (1 - t) • z₀ + t • z := by dsimp only [γ]; module
      rw [hγ_eq]
      exact hconv hmem0 hmem1 (by linarith [ht.2]) ht.1 (by ring)
    have hfd_lip : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ ψ (γ t) - fderiv ℝ ψ z₀‖ ≤ M₂ * d z := by
      intro t ht
      have hderiv_fd : ∀ s ∈ Icc (0 : ℝ) t,
          HasDerivAt (fun r => fderiv ℝ ψ (γ r)) (fderiv ℝ (fderiv ℝ ψ) (γ s) (z - z₀)) s := by
        intro s _
        have hlin : HasDerivAt γ (z - z₀) s := by
          have h := ((hasDerivAt_id s).smul_const (z - z₀)).const_add z₀
          rwa [one_smul] at h
        exact ((hψ_cd.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero (γ s)).hasFDerivAt.comp_hasDerivAt s hlin
      have hbound_fd : ∀ s ∈ Icc (0 : ℝ) t, ‖fderiv ℝ (fderiv ℝ ψ) (γ s) (z - z₀)‖ ≤ M₂ * d z := by
        intro s hs
        have hmem_s : γ s ∈ Metric.closedBall (0 : Space n) R_dom := hγ_ball s ⟨hs.1, hs.2.trans ht.2⟩
        have hle : ‖fderiv ℝ (fderiv ℝ ψ) (γ s)‖ ≤ M₂ := (hM₂'_norm (γ s) hmem_s).trans (le_max_right _ _)
        calc ‖fderiv ℝ (fderiv ℝ ψ) (γ s) (z - z₀)‖
            ≤ ‖fderiv ℝ (fderiv ℝ ψ) (γ s)‖ * ‖z - z₀‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ M₂ * ‖z - z₀‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
          _ = M₂ * d z := by rw [hnorm_eq]
      have hmvt_fd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r => fderiv ℝ ψ (γ r)) (f' := fun r => fderiv ℝ (fderiv ℝ ψ) (γ r) (z - z₀))
        (s := Icc 0 t) (x := 0) (y := t)
        (fun s hs => (hderiv_fd s hs).hasDerivWithinAt) hbound_fd
        (convex_Icc 0 t) (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
      have hγ0 : γ 0 = z₀ := by simp [γ]
      rw [hγ0, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at hmvt_fd
      exact hmvt_fd.trans (mul_le_of_le_one_right (by positivity) ht.2)
    let F : ℝ → ℝ := fun t => ψ (γ t) - t * fderiv ℝ ψ z₀ (z - z₀)
    have hderiv_F : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt F ((fderiv ℝ ψ (γ t) - fderiv ℝ ψ z₀) (z - z₀)) t := by
      intro t _
      have hlin : HasDerivAt γ (z - z₀) t := by
        have h := ((hasDerivAt_id t).smul_const (z - z₀)).const_add z₀
        rwa [one_smul] at h
      have h1 : HasDerivAt (fun s => ψ (γ s)) (fderiv ℝ ψ (γ t) (z - z₀)) t :=
        (hψ_cd.differentiable (by norm_num) (γ t)).hasFDerivAt.comp_hasDerivAt t hlin
      have h2 : HasDerivAt (fun s => s * fderiv ℝ ψ z₀ (z - z₀)) (fderiv ℝ ψ z₀ (z - z₀)) t := by
        simpa using (hasDerivAt_id t).mul_const (fderiv ℝ ψ z₀ (z - z₀))
      have h12 := h1.sub h2
      rw [← ContinuousLinearMap.sub_apply] at h12
      exact h12
    have hbound_F : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(fderiv ℝ ψ (γ t) - fderiv ℝ ψ z₀) (z - z₀)‖ ≤ M₂ * (d z) ^ 2 := by
      intro t ht
      calc ‖(fderiv ℝ ψ (γ t) - fderiv ℝ ψ z₀) (z - z₀)‖
          ≤ ‖fderiv ℝ ψ (γ t) - fderiv ℝ ψ z₀‖ * ‖z - z₀‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M₂ * d z) * d z := by rw [hnorm_eq]; exact mul_le_mul_of_nonneg_right (hfd_lip t ht) hpos_d.le
        _ = M₂ * (d z) ^ 2 := by ring
    have hmvt_F := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := F) (f' := fun t => (fderiv ℝ ψ (γ t) - fderiv ℝ ψ z₀) (z - z₀))
      (s := Icc 0 1) (x := 0) (y := 1)
      (fun t ht => (hderiv_F t ht).hasDerivWithinAt) hbound_F
      (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hF0 : F 0 = 0 := by simp [F, γ, hψ_fr z₀ hz₀_fr]
    have hF1 : F 1 = ψ z - fderiv ℝ ψ z₀ (z - z₀) := by simp [F, γ]
    rw [hF1, hF0, sub_zero, Real.norm_eq_abs, sub_zero, norm_one, mul_one, abs_le] at hmvt_F
    have hge_grad : c₁_fr ≤ ‖grad ψ z₀‖ := hz_min hz₀_fr
    have hdz_le : d z ≤ c₁ / (2 * M₂) := hdz.trans (min_le_right _ _)
    have hM2_d : M₂ * d z ≤ c₁ / 2 := by
      have := mul_le_mul_of_nonneg_left hdz_le hM₂_pos.le
      have heq : M₂ * (c₁ / (2 * M₂)) = c₁ / 2 := by field_simp [hM₂_pos.ne']
      linarith
    have hrem : M₂ * (d z) ^ 2 ≤ (c₁ / 2) * d z := by
      have : M₂ * (d z) ^ 2 = (M₂ * d z) * d z := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hM2_d hpos_d.le
    have hlin_ge : 2 * c₁ * d z ≤ fderiv ℝ ψ z₀ (z - z₀) := by
      rw [hfd_main]
      have : 2 * c₁ = c₁_fr := by dsimp only [c₁]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hge_grad hpos_d.le
    linarith [hmvt_F.1]
  let K_far : Set (Space n) := {z ∈ closure Ω | δ₀ ≤ d z}
  have hK_far_compact : IsCompact K_far :=
    hcl_compact.of_isClosed_subset
      (isClosed_closure.inter (isClosed_le continuous_const (Metric.continuous_infDist_pt _)))
      (fun _ h => h.1)
  have hK_far_sub : K_far ⊆ Ω := by
    intro z ⟨hzcl, hzd⟩
    by_contra hzΩ
    have hzfr : z ∈ frontier Ω := ⟨hzcl, fun h => hzΩ (interior_subset h)⟩
    have h0 : d z = 0 := Metric.infDist_zero_of_mem hzfr
    linarith
  obtain ⟨D_max', hD_max'⟩ := hcl_compact.exists_bound_of_continuousOn
    (Metric.continuous_infDist_pt (frontier Ω)).continuousOn
  let D_max := max 1 D_max'
  have hD_max_pos : 0 < D_max := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hd_le_D : ∀ z ∈ Ω, d z ≤ D_max := fun z hz =>
    (le_abs_self _).trans ((show |d z| ≤ D_max' by
      simpa only [Real.norm_eq_abs] using hD_max' z (subset_closure hz)).trans (le_max_right _ _))
  have hex_c₀ : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ z ∈ Ω, c₀ * d z ≤ ψ z := by
    by_cases hne : K_far.Nonempty
    · obtain ⟨z_f, hzf_mem, hzf_min⟩ := hK_far_compact.exists_isMinOn hne hψ_cd.continuous.continuousOn
      have hmf_pos : 0 < ψ z_f := hψ_pos z_f (hK_far_sub hzf_mem)
      refine ⟨min c₁ (ψ z_f / D_max), lt_min hc₁_pos (div_pos hmf_pos hD_max_pos), ?_⟩
      intro z hz
      by_cases hdz : d z ≤ δ₀
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) Metric.infDist_nonneg).trans
          (hψ_lower_near z hz hdz)
      · have hzK : z ∈ K_far := ⟨subset_closure hz, le_of_not_ge hdz⟩
        have hψ_ge : ψ z_f ≤ ψ z := hzf_min hzK
        calc min c₁ (ψ z_f / D_max) * d z
            ≤ (ψ z_f / D_max) * d z := mul_le_mul_of_nonneg_right (min_le_right _ _) Metric.infDist_nonneg
          _ ≤ (ψ z_f / D_max) * D_max := mul_le_mul_of_nonneg_left (hd_le_D z hz) (div_pos hmf_pos hD_max_pos).le
          _ = ψ z_f := div_mul_cancel₀ _ hD_max_pos.ne'
          _ ≤ ψ z := hψ_ge
    · refine ⟨c₁, hc₁_pos, fun z hz => hψ_lower_near z hz ?_⟩
      by_contra hgt
      exact hne ⟨z, subset_closure hz, le_of_not_ge hgt⟩
  obtain ⟨c₀, hc₀_pos, hψ_lower⟩ := hex_c₀
  exact ⟨ψ, c₀, C₀, c₁, M₀, δ₀, hc₀_pos, hC₀_pos, hc₁_pos, hM₀_pos, hδ₀_pos,
    hψ_cd, hψ_fr, fun z hz => ⟨hψ_lower z hz, hψ_upper z hz⟩, hgrad_bdry, hM₀_bound⟩

theorem ibp_compactSupport (hn : 2 ≤ n) {Ω : Set (Space n)} (hopen : IsOpen Ω)
    {φ w : Space n → ℝ} (hφ : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ) (hsub : tsupport φ ⊆ Ω)
    (hw : ContDiff ℝ 2 w) :
    ∫ z in Ω, ⟪grad φ z, grad w z⟫_ℝ = - ∫ z in Ω, φ z * laplacian w z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨R, hR_sub⟩ := hcs.isBounded.subset_closedBall (0 : Space (m + 1))
  let R' := max 1 R + 1
  have hR'_pos : 0 < R' := by positivity
  let a : Fin (m + 1) → ℝ := fun _ => -R'
  let b : Fin (m + 1) → ℝ := fun _ => R'
  have hab : a ≤ b := fun _ => by dsimp only [a, b]; linarith
  let eL : (Fin (m + 1) → ℝ) ≃L[ℝ] Space (m + 1) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).symm
  let F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ :=
    fun i x => φ (eL x) * coordDeriv i w (eL x)
  have hF_diff : ∀ i, Differentiable ℝ (F i) := fun i x =>
    (((hφ.differentiable one_ne_zero) (eL x)).comp x eL.differentiableAt).mul
      ((((contDiff_coordDeriv (k := 1) hw i).differentiable one_ne_zero) (eL x)).comp x eL.differentiableAt)
  have hdiv_eq : ∀ x, ∑ i : Fin (m + 1), fderiv ℝ (F i) x (Pi.single i 1) =
      ⟪grad φ (eL x), grad w (eL x)⟫_ℝ + φ (eL x) * laplacian w (eL x) := by
    intro x
    rw [inner_gradient_eq_sum, laplacian, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : HasFDerivAt (fun y => φ (eL y)) ((fderiv ℝ φ (eL x)).comp eL.toContinuousLinearMap) x :=
      ((hφ.differentiable one_ne_zero) (eL x)).hasFDerivAt.comp x eL.hasFDerivAt
    have h2 : HasFDerivAt (fun y => coordDeriv i w (eL y))
        ((fderiv ℝ (coordDeriv i w) (eL x)).comp eL.toContinuousLinearMap) x :=
      (((contDiff_coordDeriv (k := 1) hw i).differentiable one_ne_zero) (eL x)).hasFDerivAt.comp x eL.hasFDerivAt
    have hmul : HasFDerivAt (F i)
        (φ (eL x) • ((fderiv ℝ (coordDeriv i w) (eL x)).comp eL.toContinuousLinearMap) +
         coordDeriv i w (eL x) • ((fderiv ℝ φ (eL x)).comp eL.toContinuousLinearMap)) x := h1.mul h2
    rw [hmul.fderiv]
    have heL : eL (Pi.single i 1) = EuclideanSpace.single i 1 := by
      ext j
      simp [eL]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, heL]
    unfold coordDeriv
    ring
  have hdiv_cont : Continuous (fun x => ∑ i : Fin (m + 1), fderiv ℝ (F i) x (Pi.single i 1)) := by
    have hcont_rhs : Continuous (fun x => ⟪grad φ (eL x), grad w (eL x)⟫_ℝ +
        φ (eL x) * laplacian w (eL x)) := by
      have hgφ : Continuous (grad φ) := (contDiff_gradient (k := 0) hφ).continuous
      have hgw : Continuous (grad w) := (contDiff_gradient (k := 1) hw).continuous
      exact ((hgφ.comp eL.continuous).inner (hgw.comp eL.continuous)).add
        ((hφ.continuous.comp eL.continuous).mul ((continuous_laplacian hw).comp eL.continuous))
    exact hcont_rhs.congr (fun x => (hdiv_eq x).symm)
  have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b hab F
    (fun i x => fderiv ℝ (F i) x) ∅ countable_empty
    (fun i => (hF_diff i).continuous.continuousOn)
    (fun x _ i => (hF_diff i x).hasFDerivAt)
    (hdiv_cont.continuousOn.integrableOn_compact isCompact_Icc)

  have hF_zero_out : ∀ i (y : Fin (m + 1) → ℝ), R < ‖eL y‖ → F i y = 0 := by
    intro i y hy
    have hnot : eL y ∉ tsupport φ := fun h => by
      have hle : ‖eL y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR_sub h
      linarith
    have hφ0 : φ (eL y) = 0 := image_eq_zero_of_notMem_tsupport hnot
    simp [F, hφ0]
  have hrhs_zero : (∑ i : Fin (m + 1),
      ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F i (i.insertNth (b i) x)) -
       (∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F i (i.insertNth (a i) x)))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hfront : ∀ x, F i (i.insertNth (b i) x) = 0 := fun x => hF_zero_out i _ (by
      have hcoord : |eL (i.insertNth (b i) x) i| ≤ ‖eL (i.insertNth (b i) x)‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (eL (i.insertNth (b i) x)) i
      have hval : eL (i.insertNth (b i) x) i = R' := by simp [eL, b]
      rw [hval, abs_of_pos hR'_pos] at hcoord
      have : R < R' := lt_of_le_of_lt (le_max_right 1 R) (by linarith)
      linarith)
    have hback : ∀ x, F i (i.insertNth (a i) x) = 0 := fun x => hF_zero_out i _ (by
      have hcoord : |eL (i.insertNth (a i) x) i| ≤ ‖eL (i.insertNth (a i) x)‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (eL (i.insertNth (a i) x)) i
      have hval : eL (i.insertNth (a i) x) i = -R' := by simp [eL, a]
      rw [hval, abs_neg, abs_of_pos hR'_pos] at hcoord
      have : R < R' := lt_of_le_of_lt (le_max_right 1 R) (by linarith)
      linarith)
    simp [hfront, hback]
  rw [hrhs_zero] at hdiv

  let G : Space (m + 1) → ℝ := fun z => ⟪grad φ z, grad w z⟫_ℝ + φ z * laplacian w z
  have hbox_zero : ∫ z in eL '' Icc a b, G z = 0 := by
    have hmp : MeasurePreserving eL volume volume := PiLp.volume_preserving_toLp (Fin (m + 1))
    have hemb : MeasurableEmbedding eL := eL.toHomeomorph.measurableEmbedding
    rw [hmp.setIntegral_image_emb hemb]
    convert hdiv using 1
    exact setIntegral_congr_fun measurableSet_Icc fun x _ => (hdiv_eq x).symm

  have hG_supp : ∀ z, z ∉ tsupport φ → G z = 0 := by
    intro z hz
    have hφ0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
    have hgrad0 : grad φ z = 0 := by
      have hev : φ =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hfd : fderiv ℝ φ z = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
      ext i
      simp [grad, OMA.S_arxiv_1909_04872.gradient, hfd]
    simp [G, hφ0, hgrad0]
  have htsupp_box : tsupport φ ⊆ eL '' Icc a b := by
    intro z hz
    refine ⟨eL.symm z, ?_, eL.apply_symm_apply z⟩
    have hbd : ∀ i, |z i| ≤ R := fun i =>
      (show |z i| ≤ ‖z‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i).trans
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hR_sub hz)
    have hRlt : R ≤ R' := (le_max_right 1 R).trans (by linarith)
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := (abs_le.mp (hbd i)).1
      show -R' ≤ (eL.symm z) i
      have heq : (eL.symm z) i = z i := rfl
      rw [heq]; linarith
    · have := (abs_le.mp (hbd i)).2
      show (eL.symm z) i ≤ R'
      have heq : (eL.symm z) i = z i := rfl
      rw [heq]; linarith
  have hΩ_eq_box : ∫ z in Ω, G z = ∫ z in eL '' Icc a b, G z := by
    have h1 : ∫ z in Ω, G z = ∫ z, G z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => hG_supp z (fun h => hz (hsub h))
    have h2 : ∫ z in eL '' Icc a b, G z = ∫ z, G z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => hG_supp z (fun h => hz (htsupp_box h))
    rw [h1, h2]
  have hΩ_zero : ∫ z in Ω, G z = 0 := hΩ_eq_box.trans hbox_zero
  have hint1 : IntegrableOn (fun z => ⟪grad φ z, grad w z⟫_ℝ) Ω volume := by
    have hcont : Continuous (fun z => ⟪grad φ z, grad w z⟫_ℝ) :=
      (contDiff_gradient (k := 0) hφ).continuous.inner (contDiff_gradient (k := 1) hw).continuous
    have hsupp : HasCompactSupport (fun z => ⟪grad φ z, grad w z⟫_ℝ) := by
      refine HasCompactSupport.of_support_subset_isCompact hcs ?_
      intro z hz
      by_contra hnot
      have hev : φ =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hfd : fderiv ℝ φ z = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
      have hg0 : grad φ z = 0 := by ext i; simp [grad, OMA.S_arxiv_1909_04872.gradient, hfd]
      exact hz (by simp [hg0])
    exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn
  have hint2 : IntegrableOn (fun z => φ z * laplacian w z) Ω volume := by
    have hcont : Continuous (fun z => φ z * laplacian w z) :=
      hφ.continuous.mul (continuous_laplacian hw)
    exact (hcont.integrable_of_hasCompactSupport hcs.mul_right).integrableOn
  have hadd : (∫ z in Ω, ⟪grad φ z, grad w z⟫_ℝ) + (∫ z in Ω, φ z * laplacian w z) = 0 := by
    rw [← integral_add hint1 hint2]
    exact hΩ_zero
  linarith

theorem ibp_hasZeroTraceGradient (hn : 2 ≤ n) {Ω : Set (Space n)} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {u : Space n → ℝ} {Du : Space n → Space n}
    (hu : HasZeroTraceGradient Ω u Du) {w : Space n → ℝ} (hw : ContDiff ℝ 2 w) :
    ∫ z in Ω, ⟪Du z, grad w z⟫_ℝ = - ∫ z in Ω, u z * laplacian w z := by
  let μ := volume.restrict Ω
  obtain ⟨hu2, hDu2, happrox⟩ := hu
  have hcl_compact : IsCompact (closure Ω) := hbdd.isCompact_closure
  have hfin : μ univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hcl_compact.measure_lt_top
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hcl_compact.measure_lt_top⟩

  obtain ⟨M₁', hM₁'⟩ := hcl_compact.exists_bound_of_continuousOn
    (contDiff_gradient (k := 1) hw).continuous.continuousOn
  obtain ⟨M₂', hM₂'⟩ := hcl_compact.exists_bound_of_continuousOn
    (continuous_laplacian hw).continuousOn
  let M := max 1 (max M₁' M₂')
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hgw_mem : MemLp (grad w) 2 μ := by
    refine MemLp.of_bound (contDiff_gradient (k := 1) hw).continuous.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
    exact (hM₁' z (subset_closure hz)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hlap_mem : MemLp (laplacian w) 2 μ := by
    refine MemLp.of_bound (continuous_laplacian hw).aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
    exact (hM₂' z (subset_closure hz)).trans ((le_max_right _ _).trans (le_max_right _ _))

  suffices hzero : (∫ z in Ω, ⟪Du z, grad w z⟫_ℝ) + (∫ z in Ω, u z * laplacian w z) = 0 by linarith
  apply eq_of_forall_dist_le
  intro ε hε
  rw [dist_zero_right, Real.norm_eq_abs]

  let C_g := (eLpNorm (grad w) 2 μ).toReal + 1
  let C_l := (eLpNorm (laplacian w) 2 μ).toReal + 1
  have hCg_pos : 0 < C_g := by positivity
  have hCl_pos : 0 < C_l := by positivity
  let η : ℝ := ε / (C_g + C_l)
  have hη_pos : 0 < η := div_pos hε (by linarith)
  obtain ⟨φ, hφ_cd, hφ_cs, hφ_sub, hφ_u, hφ_Du⟩ := happrox (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη_pos)
  have hibp_φ : (∫ z in Ω, ⟪grad φ z, grad w z⟫_ℝ) + (∫ z in Ω, φ z * laplacian w z) = 0 := by
    have := ibp_compactSupport hn hopen (hφ_cd.of_le (by simp)) hφ_cs hφ_sub hw
    linarith
  obtain ⟨B_φ, hB_φ⟩ := hcl_compact.exists_bound_of_continuousOn hφ_cd.continuous.continuousOn
  have hφ_mem : MemLp φ 2 μ :=
    MemLp.of_bound hφ_cd.continuous.aestronglyMeasurable B_φ
      (by filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
          exact hB_φ z (subset_closure hz))
  obtain ⟨B_gφ, hB_gφ⟩ := hcl_compact.exists_bound_of_continuousOn
    (contDiff_gradient (k := 0) (hφ_cd.of_le (by simp))).continuous.continuousOn
  have hgφ_mem : MemLp (grad φ) 2 μ :=
    MemLp.of_bound (contDiff_gradient (k := 0) (hφ_cd.of_le (by simp))).continuous.aestronglyMeasurable B_gφ
      (by filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
          exact hB_gφ z (subset_closure hz))
  have hint_inner : ∀ {F G : Space n → Space n}, MemLp F 2 μ → MemLp G 2 μ →
      Integrable (fun z => ⟪F z, G z⟫_ℝ) μ := fun {F G} hF hG =>
    (hF.norm.integrable_mul hG.norm).mono'
      (continuous_inner.comp_aestronglyMeasurable (hF.aestronglyMeasurable.prodMk hG.aestronglyMeasurable))
      (Eventually.of_forall fun z => norm_inner_le_norm (F z) (G z))
  have hint_Du : Integrable (fun z => ⟪Du z, grad w z⟫_ℝ) μ := hint_inner hDu2 hgw_mem
  have hint_gφ : Integrable (fun z => ⟪grad φ z, grad w z⟫_ℝ) μ := hint_inner hgφ_mem hgw_mem
  have hint_u : Integrable (fun z => u z * laplacian w z) μ := hu2.integrable_mul hlap_mem
  have hint_φ : Integrable (fun z => φ z * laplacian w z) μ := hφ_mem.integrable_mul hlap_mem
  have hdiff1 : |(∫ z in Ω, ⟪Du z, grad w z⟫_ℝ) - (∫ z in Ω, ⟪grad φ z, grad w z⟫_ℝ)| ≤
      η * C_g := by
    rw [← integral_sub hint_Du hint_gφ]
    calc |∫ z, ⟪Du z, grad w z⟫_ℝ - ⟪grad φ z, grad w z⟫_ℝ ∂μ|
        ≤ ∫ z, |⟪Du z - grad φ z, grad w z⟫_ℝ| ∂μ := by
          refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
          congr 1; ext z; rw [inner_sub_left]
      _ ≤ ∫ z, ‖Du z - grad φ z‖ * ‖grad w z‖ ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            ((hDu2.sub hgφ_mem).norm.integrable_mul hgw_mem.norm) (Eventually.of_forall fun z => ?_)
          exact abs_real_inner_le_norm _ _
      _ ≤ (eLpNorm (fun z => Du z - grad φ z) 2 μ).toReal * (eLpNorm (grad w) 2 μ).toReal := by
          have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
            (f := fun z => ‖Du z - grad φ z‖ₑ) (g := fun z => ‖grad w z‖ₑ)
            (hDu2.sub hgφ_mem).aestronglyMeasurable.enorm hgw_mem.aestronglyMeasurable.enorm
          have h1 : ENNReal.ofReal (∫ z, ‖Du z - grad φ z‖ * ‖grad w z‖ ∂μ) =
              ∫⁻ z, ‖Du z - grad φ z‖ₑ * ‖grad w z‖ₑ ∂μ := by
            have hint_prod : Integrable (fun z => ‖Du z - grad φ z‖ * ‖grad w z‖) μ :=
              (hDu2.sub hgφ_mem).norm.integrable_mul hgw_mem.norm
            rw [ofReal_integral_eq_lintegral_ofReal hint_prod
              (Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            refine lintegral_congr fun z => ?_
            rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
          have hne1 : eLpNorm (fun z => Du z - grad φ z) 2 μ ≠ ⊤ := (hDu2.sub hgφ_mem).eLpNorm_lt_top.ne
          have hne2 : eLpNorm (grad w) 2 μ ≠ ⊤ := hgw_mem.eLpNorm_lt_top.ne
          have hle_e : ENNReal.ofReal (∫ z, ‖Du z - grad φ z‖ * ‖grad w z‖ ∂μ) ≤
              eLpNorm (fun z => Du z - grad φ z) 2 μ * eLpNorm (grad w) 2 μ := by
            rw [h1, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
              eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
            simpa [ENNReal.toReal_ofNat] using hcs
          have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top hne1 hne2) hle_e
          rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
            ENNReal.toReal_mul] at htr
      _ ≤ η * C_g := by
          have h1 : (eLpNorm (fun z => Du z - grad φ z) 2 μ).toReal ≤ η := by
            have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hφ_Du.le
            rwa [ENNReal.toReal_ofReal hη_pos.le] at this
          have h2 : (eLpNorm (grad w) 2 μ).toReal ≤ C_g := by dsimp [C_g]; linarith
          exact mul_le_mul h1 h2 ENNReal.toReal_nonneg hη_pos.le
  have hdiff2 : |(∫ z in Ω, u z * laplacian w z) - (∫ z in Ω, φ z * laplacian w z)| ≤ η * C_l := by
    rw [← integral_sub hint_u hint_φ]
    calc |∫ z, (u z * laplacian w z - φ z * laplacian w z) ∂μ|
        ≤ ∫ z, ‖u z - φ z‖ * ‖laplacian w z‖ ∂μ := by
          refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
          congr 1; ext z
          rw [← sub_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (eLpNorm (fun z => u z - φ z) 2 μ).toReal * (eLpNorm (laplacian w) 2 μ).toReal := by
          have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
            (f := fun z => ‖u z - φ z‖ₑ) (g := fun z => ‖laplacian w z‖ₑ)
            (hu2.sub hφ_mem).aestronglyMeasurable.enorm hlap_mem.aestronglyMeasurable.enorm
          have h1 : ENNReal.ofReal (∫ z, ‖u z - φ z‖ * ‖laplacian w z‖ ∂μ) =
              ∫⁻ z, ‖u z - φ z‖ₑ * ‖laplacian w z‖ₑ ∂μ := by
            have hint_prod : Integrable (fun z => ‖u z - φ z‖ * ‖laplacian w z‖) μ :=
              (hu2.sub hφ_mem).norm.integrable_mul hlap_mem.norm
            rw [ofReal_integral_eq_lintegral_ofReal hint_prod
              (Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            refine lintegral_congr fun z => ?_
            rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
          have hne1 : eLpNorm (fun z => u z - φ z) 2 μ ≠ ⊤ := (hu2.sub hφ_mem).eLpNorm_lt_top.ne
          have hne2 : eLpNorm (laplacian w) 2 μ ≠ ⊤ := hlap_mem.eLpNorm_lt_top.ne
          have hle_e : ENNReal.ofReal (∫ z, ‖u z - φ z‖ * ‖laplacian w z‖ ∂μ) ≤
              eLpNorm (fun z => u z - φ z) 2 μ * eLpNorm (laplacian w) 2 μ := by
            rw [h1, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
              eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
            simpa [ENNReal.toReal_ofNat] using hcs
          have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top hne1 hne2) hle_e
          rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
            ENNReal.toReal_mul] at htr
      _ ≤ η * C_l := by
          have h1 : (eLpNorm (fun z => u z - φ z) 2 μ).toReal ≤ η := by
            have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hφ_u.le
            rwa [ENNReal.toReal_ofReal hη_pos.le] at this
          have h2 : (eLpNorm (laplacian w) 2 μ).toReal ≤ C_l := by dsimp [C_l]; linarith
          exact mul_le_mul h1 h2 ENNReal.toReal_nonneg hη_pos.le
  have hsum_eq : (∫ z in Ω, ⟪Du z, grad w z⟫_ℝ) + (∫ z in Ω, u z * laplacian w z) =
      ((∫ z in Ω, ⟪Du z, grad w z⟫_ℝ) - (∫ z in Ω, ⟪grad φ z, grad w z⟫_ℝ)) +
      ((∫ z in Ω, u z * laplacian w z) - (∫ z in Ω, φ z * laplacian w z)) := by linarith [hibp_φ]
  rw [hsum_eq]
  calc |((∫ z in Ω, ⟪Du z, grad w z⟫_ℝ) - (∫ z in Ω, ⟪grad φ z, grad w z⟫_ℝ)) +
        ((∫ z in Ω, u z * laplacian w z) - (∫ z in Ω, φ z * laplacian w z))|
      ≤ |(∫ z in Ω, ⟪Du z, grad w z⟫_ℝ) - (∫ z in Ω, ⟪grad φ z, grad w z⟫_ℝ)| +
        |(∫ z in Ω, u z * laplacian w z) - (∫ z in Ω, φ z * laplacian w z)| := abs_add_le _ _
    _ ≤ η * C_g + η * C_l := add_le_add hdiff1 hdiff2
    _ = ε := by dsimp only [η]; field_simp [(by linarith : C_g + C_l ≠ 0)]

theorem hasZeroTraceGradient_of_contDiff_compactSupport {Ω : Set (Space n)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {f : Space n → ℝ} (hf : ContDiff ℝ 1 f) (hcs : HasCompactSupport f) (hsub : tsupport f ⊆ Ω) :
    HasZeroTraceGradient Ω f (grad f) := by
  let μ := volume.restrict Ω
  have hcl_compact : IsCompact (closure Ω) := hbdd.isCompact_closure
  have hμ_lt : μ univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hcl_compact.measure_lt_top
  have : IsFiniteMeasure μ := ⟨hμ_lt⟩
  obtain ⟨Bf, hBf⟩ := hcl_compact.exists_bound_of_continuousOn hf.continuous.continuousOn
  have hgf_cont : Continuous (grad f) := (contDiff_gradient (k := 0) hf).continuous
  obtain ⟨Bgf, hBgf⟩ := hcl_compact.exists_bound_of_continuousOn hgf_cont.continuousOn
  refine ⟨MemLp.of_bound hf.continuous.aestronglyMeasurable Bf
      (by filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz; exact hBf z (subset_closure hz)),
    MemLp.of_bound hgf_cont.aestronglyMeasurable Bgf
      (by filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz; exact hBgf z (subset_closure hz)), ?_⟩
  intro ε hε

  let vol_r : ℝ := (μ univ).toReal ^ (1 / 2 : ℝ) + 1
  have hvol_pos : 0 < vol_r := by positivity
  obtain ⟨η, hη_pos, hη_lt⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η * (μ univ) ^ (1 / 2 : ℝ) < ε := by
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact ⟨1, zero_lt_one, ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hμ_lt.ne)⟩
    · let εr : ℝ := ε.toReal
      have hεr_pos : 0 < εr := ENNReal.toReal_pos hε.ne' hε_top
      refine ⟨εr / (2 * vol_r), div_pos hεr_pos (by positivity), ?_⟩
      have hμr : (μ univ) ^ (1 / 2 : ℝ) = ENNReal.ofReal ((μ univ).toReal ^ (1 / 2 : ℝ)) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal hμ_lt.ne]
      rw [hμr, ← ENNReal.ofReal_mul (by positivity), show ε = ENNReal.ofReal εr from (ENNReal.ofReal_toReal hε_top).symm]
      apply (ENNReal.ofReal_lt_ofReal_iff hεr_pos).mpr
      have hle : (μ univ).toReal ^ (1 / 2 : ℝ) < vol_r := by dsimp [vol_r]; linarith
      have h1 : εr / (2 * vol_r) * (μ univ).toReal ^ (1 / 2 : ℝ) < εr / (2 * vol_r) * vol_r :=
        mul_lt_mul_of_pos_left hle (div_pos hεr_pos (by positivity))
      have h2 : εr / (2 * vol_r) * vol_r = εr / 2 := by field_simp [hvol_pos.ne']
      linarith

  have huc_f := hcs.uniformContinuous_of_continuous hf.continuous
  have hcs_gf : HasCompactSupport (grad f) := by
    refine HasCompactSupport.of_support_subset_isCompact hcs ?_
    intro z hz
    by_contra hnot
    have hev : f =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hfd : fderiv ℝ f z = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
    exact hz (by ext i; simp [grad, OMA.S_arxiv_1909_04872.gradient, hfd])
  have huc_gf := hcs_gf.uniformContinuous_of_continuous hgf_cont
  rw [Metric.uniformContinuous_iff] at huc_f huc_gf
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := huc_f η hη_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := huc_gf η hη_pos

  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ : ∃ δ₃ > 0, ∀ z ∈ tsupport f, Metric.closedBall z δ₃ ⊆ Ω := by
    have hcov : tsupport f ⊆ ⋃ z : tsupport f, Metric.ball (z : Space n)
        ((Classical.choose (Metric.isOpen_iff.mp hopen z.1 (hsub z.2))) / 2) := by
      intro z hz
      exact mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self
        (half_pos (Classical.choose_spec (Metric.isOpen_iff.mp hopen z (hsub hz))).1)⟩
    obtain ⟨U, hU⟩ := hcs.isCompact.elim_finite_subcover
      (fun z : tsupport f => Metric.ball (z : Space n)
        ((Classical.choose (Metric.isOpen_iff.mp hopen z.1 (hsub z.2))) / 2))
      (fun _ => Metric.isOpen_ball) hcov
    by_cases hUne : U.Nonempty
    · let rfun : tsupport f → ℝ := fun z =>
        (Classical.choose (Metric.isOpen_iff.mp hopen z.1 (hsub z.2))) / 4
      obtain ⟨z₀, hz₀U, hz₀_min⟩ := U.exists_min_image rfun hUne
      have hpos : 0 < rfun z₀ := by
        dsimp [rfun]; linarith [(Classical.choose_spec (Metric.isOpen_iff.mp hopen z₀.1 (hsub z₀.2))).1]
      refine ⟨rfun z₀, hpos, fun z hz y hy => ?_⟩
      obtain ⟨u, huU, hzu⟩ := mem_iUnion₂.mp (hU hz)
      have hspec := Classical.choose_spec (Metric.isOpen_iff.mp hopen u.1 (hsub u.2))
      apply hspec.2
      rw [Metric.mem_ball] at hzu ⊢
      have h1 : dist y z ≤ rfun u := (Metric.mem_closedBall.mp hy).trans (hz₀_min u huU)
      have h2 := dist_triangle y z u.1
      dsimp [rfun] at h1
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hUne
      refine ⟨1, zero_lt_one, fun z hz => ?_⟩
      have := hU hz
      simp [hUne] at this
  let δ := min (min (δ₁ / 2) (δ₂ / 2)) (δ₃ / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  let b : ContDiffBump (0 : Space n) := ⟨δ / 2, δ, by positivity, by linarith⟩
  let k : Space n → ℝ := b.normed volume
  let φ : Space n → ℝ := k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have hk_int : ∫ y, k y = 1 := b.integral_normed
  have hk_nn : ∀ y, 0 ≤ k y := fun y => b.nonneg_normed y
  have hk_supp : ∀ y, δ ≤ ‖y‖ → k y = 0 := fun y hy => by
    have hnot : y ∉ Function.support k := by
      rw [b.support_normed_eq, Metric.mem_ball, dist_zero_right]; linarith
    exact Function.notMem_support.mp hnot
  have hφ_cd : ContDiff ℝ ∞ φ :=
    b.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      b.contDiff_normed hf.continuous.locallyIntegrable
  have hφ_cs : HasCompactSupport φ :=
    b.hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hcs
  have hφ_sub : tsupport φ ⊆ Ω := by
    let S' : Set (Space n) := (fun p : Space n × Space n => p.1 + p.2) '' (Metric.closedBall 0 δ ×ˢ tsupport f)
    have hS'_compact : IsCompact S' :=
      ((isCompact_closedBall (0 : Space n) δ).prod hcs.isCompact).image continuous_add
    have hS'_sub : S' ⊆ Ω := by
      rintro z ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      apply hδ₃ y hy
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right]
      have hx_le : ‖x‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      exact hx_le.trans ((min_le_right _ _).trans (by linarith))
    have hsupp_sub : Function.support φ ⊆ S' := by
      intro z hz
      by_contra hz_not
      apply hz
      show ∫ t, (ContinuousLinearMap.lsmul ℝ ℝ) (k t) (f (z - t)) = 0
      refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, Pi.zero_apply]
      by_cases ht : ‖t‖ ≤ δ
      · have hzt : z - t ∉ tsupport f := fun hmem => hz_not
          ⟨(t, z - t), ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using ht, hmem⟩, add_sub_cancel t z⟩
        rw [image_eq_zero_of_notMem_tsupport hzt, mul_zero]
      · rw [hk_supp t (le_of_not_ge ht), zero_mul]
    exact (closure_minimal hsupp_sub hS'_compact.isClosed).trans hS'_sub

  have hbd_f : ∀ x : Space n, ‖f x - φ x‖ ≤ η := by
    intro x
    have hint1 : Integrable (fun y => k y * f (x - y)) volume :=
      ((b.contDiff_normed (n := 0)).continuous.mul (hf.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        b.hasCompactSupport_normed.mul_right
    have hint2 : Integrable (fun y => k y * f x) volume :=
      ((b.contDiff_normed (n := 0)).continuous.integrable_of_hasCompactSupport b.hasCompactSupport_normed).mul_const (f x)
    have hdiff : φ x - f x = ∫ y, k y * (f (x - y) - f x) := by
      have h1 : φ x = ∫ y, k y * f (x - y) := rfl
      have h2 : ∫ y, k y * f x = f x := by rw [integral_mul_const, hk_int, one_mul]
      have hsub : (∫ y, k y * f (x - y)) - (∫ y, k y * f x) = ∫ y, k y * (f (x - y) - f x) := by
        rw [← integral_sub hint1 hint2]; congr 1; ext y; ring
      rw [h1, ← hsub, h2]
    rw [norm_sub_rev, hdiff]
    calc ‖∫ y, k y * (f (x - y) - f x)‖
        ≤ ∫ y, ‖k y * (f (x - y) - f x)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, k y * η := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (((b.contDiff_normed (n := 0)).continuous.integrable_of_hasCompactSupport b.hasCompactSupport_normed).mul_const η)
            (Eventually.of_forall fun y => ?_)
          dsimp only
          by_cases hy : ‖y‖ < δ
          · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hk_nn y)]
            refine mul_le_mul_of_nonneg_left ?_ (hk_nn y)
            have hdist : dist (x - y) x < δ₁ := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
              exact hy.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (by linarith)))
            rw [← dist_eq_norm]
            exact (hδ₁ hdist).le
          · rw [hk_supp y (not_lt.mp hy)]; simp
      _ = η := by rw [integral_mul_const, hk_int, one_mul]

  have hbd_gf : ∀ x : Space n, ‖grad f x - grad φ x‖ ≤ η := by
    intro x
    have hk_cont : Continuous k := (b.contDiff_normed (μ := volume) (n := 0)).continuous
    have hfd_conv := hcs.hasFDerivAt_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ)
      (hk_cont.locallyIntegrable (μ := volume)) hf x
    have hgrad_eq : grad φ x = ∫ y, k y • grad f (x - y) := by
      have hconv_int : Integrable (fun y => k y • fderiv ℝ f (x - y)) volume := by
        have hcont : Continuous (fun y => k y • fderiv ℝ f (x - y)) :=
          (b.contDiff_normed (n := 0)).continuous.smul
            ((hf.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id))
        exact hcont.integrable_of_hasCompactSupport b.hasCompactSupport_normed.smul_right
      have hgrad_int : Integrable (fun y => k y • grad f (x - y)) volume := by
        have hcont : Continuous (fun y => k y • grad f (x - y)) :=
          (b.contDiff_normed (n := 0)).continuous.smul (hgf_cont.comp (continuous_const.sub continuous_id))
        exact hcont.integrable_of_hasCompactSupport b.hasCompactSupport_normed.smul_right
      ext i
      rw [gradient_apply, coordDeriv, hfd_conv.fderiv]
      change (((k ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompR (Space n), volume] fderiv ℝ f) x)
        (EuclideanSpace.single i 1)) = (∫ y, k y • grad f (x - y)) i
      have heval_l : ((k ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompR (Space n), volume] fderiv ℝ f) x)
          (EuclideanSpace.single i 1) =
          ∫ y, k y * fderiv ℝ f (x - y) (EuclideanSpace.single i 1) := by
        unfold convolution
        have hcongr : (fun t => ((ContinuousLinearMap.lsmul ℝ ℝ).precompR (Space n)) (k t) (fderiv ℝ f (x - t))) =
            fun t => k t • fderiv ℝ f (x - t) := by
          ext t v; simp [ContinuousLinearMap.precompR_apply, ContinuousLinearMap.lsmul_apply]
        rw [hcongr]
        let ev : (Space n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
        simpa [ev] using (ev.integral_comp_comm hconv_int).symm
      have heval_r : (∫ y, k y • grad f (x - y)) i =
          ∫ y, k y * fderiv ℝ f (x - y) (EuclideanSpace.single i 1) := by
        let proj : Space n →L[ℝ] ℝ := EuclideanSpace.proj i
        simpa [proj, gradient_apply, coordDeriv] using (proj.integral_comp_comm hgrad_int).symm
      rw [heval_l, heval_r]
    have hint1 : Integrable (fun y => k y • grad f (x - y)) volume :=
      ((b.contDiff_normed (n := 0)).continuous.smul (hgf_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        b.hasCompactSupport_normed.smul_right
    have hint2 : Integrable (fun y => k y • grad f x) volume :=
      ((b.contDiff_normed (n := 0)).continuous.integrable_of_hasCompactSupport b.hasCompactSupport_normed).smul_const (grad f x)
    have hdiff : grad φ x - grad f x = ∫ y, k y • (grad f (x - y) - grad f x) := by
      have h2 : ∫ y, k y • grad f x = grad f x := by rw [integral_smul_const, hk_int, one_smul]
      have hsub : (∫ y, k y • grad f (x - y)) - (∫ y, k y • grad f x) =
          ∫ y, k y • (grad f (x - y) - grad f x) := by
        rw [← integral_sub hint1 hint2]; congr 1; ext y; rw [smul_sub]
      rw [hgrad_eq, ← hsub, h2]
    rw [norm_sub_rev, hdiff]
    calc ‖∫ y, k y • (grad f (x - y) - grad f x)‖
        ≤ ∫ y, ‖k y • (grad f (x - y) - grad f x)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, k y * η := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (((b.contDiff_normed (n := 0)).continuous.integrable_of_hasCompactSupport b.hasCompactSupport_normed).mul_const η)
            (Eventually.of_forall fun y => ?_)
          dsimp only
          by_cases hy : ‖y‖ < δ
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hk_nn y)]
            refine mul_le_mul_of_nonneg_left ?_ (hk_nn y)
            have hdist : dist (x - y) x < δ₂ := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
              exact hy.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (by linarith)))
            rw [← dist_eq_norm]
            exact (hδ₂ hdist).le
          · rw [hk_supp y (not_lt.mp hy)]; simp
      _ = η := by rw [integral_mul_const, hk_int, one_mul]
  refine ⟨φ, hφ_cd, hφ_cs, hφ_sub, ?_, ?_⟩
  · have h1 := eLpNorm_le_of_ae_bound (p := 2) (μ := μ) (f := fun z => f z - φ z) (C := η)
      (Eventually.of_forall hbd_f)
    rw [ENNReal.toReal_ofNat, ← one_div, mul_comm] at h1
    exact h1.trans_lt hη_lt
  · have h1 := eLpNorm_le_of_ae_bound (p := 2) (μ := μ) (f := fun z => grad f z - grad φ z) (C := η)
      (Eventually.of_forall hbd_gf)
    rw [ENNReal.toReal_ofNat, ← one_div, mul_comm] at h1
    exact h1.trans_lt hη_lt

theorem hasZeroTraceGradient_comp_mul {Ω : Set (Space n)} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {u : Space n → ℝ} {Du : Space n → Space n}
    (hu : HasZeroTraceGradient Ω u Du) {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0)
    {L : ℝ} (hL : 0 ≤ L) (hF' : ∀ t, |deriv F t| ≤ L)
    {φ : Space n → ℝ} (hφ : ContDiff ℝ 2 φ) :
    HasZeroTraceGradient Ω (fun z => F (u z) * φ z)
      (fun z => (deriv F (u z) * φ z) • Du z + F (u z) • grad φ z) := by
  let μ := volume.restrict Ω
  obtain ⟨hu2, hDu2, happrox⟩ := hu
  have hcl_compact : IsCompact (closure Ω) := hbdd.isCompact_closure
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hcl_compact.measure_lt_top⟩
  have hF_lip : ∀ a b : ℝ, |F a - F b| ≤ L * |a - b| := by
    intro a b
    have hd : ∀ t ∈ Icc (min a b) (max a b), HasDerivWithinAt F (deriv F t) (Icc (min a b) (max a b)) t :=
      fun t _ => ((hF.differentiable (by norm_num)) t).hasDerivAt.hasDerivWithinAt
    have hbd : ∀ t ∈ Icc (min a b) (max a b), ‖deriv F t‖ ≤ L := fun t _ => by
      simpa only [Real.norm_eq_abs] using hF' t
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd (convex_Icc _ _)
      (show b ∈ Icc (min a b) (max a b) from ⟨min_le_right _ _, le_max_right _ _⟩)
      (show a ∈ Icc (min a b) (max a b) from ⟨min_le_left _ _, le_max_left _ _⟩)
    simpa only [Real.norm_eq_abs] using hm
  have hF_lin : ∀ a : ℝ, |F a| ≤ L * |a| := fun a => by simpa [hF0] using hF_lip a 0
  obtain ⟨Mφ', hMφ'⟩ := hcl_compact.exists_bound_of_continuousOn hφ.continuous.continuousOn
  obtain ⟨Mgφ', hMgφ'⟩ := hcl_compact.exists_bound_of_continuousOn
    (contDiff_gradient (k := 1) hφ).continuous.continuousOn
  let Mφ := max 1 Mφ'
  let Mgφ := max 1 Mgφ'
  have hMφ_pos : 0 < Mφ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMgφ_pos : 0 < Mgφ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hφ_bd : ∀ᵐ z ∂μ, |φ z| ≤ Mφ := by
    filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
    exact (show |φ z| ≤ Mφ' by simpa only [Real.norm_eq_abs] using hMφ' z (subset_closure hz)).trans (le_max_right _ _)
  have hgφ_bd : ∀ᵐ z ∂μ, ‖grad φ z‖ ≤ Mgφ := by
    filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
    exact (hMgφ' z (subset_closure hz)).trans (le_max_right _ _)

  let v := fun z => F (u z) * φ z
  let Dv := fun z => (deriv F (u z) * φ z) • Du z + F (u z) • grad φ z
  have hv_meas : AEStronglyMeasurable v μ :=
    (hF.continuous.comp_aestronglyMeasurable hu2.aestronglyMeasurable).mul hφ.continuous.aestronglyMeasurable
  have hv_mem : MemLp v 2 μ := by
    refine (hu2.norm.const_mul (L * Mφ)).mono' hv_meas ?_
    filter_upwards [hφ_bd] with z hz
    simp only [v, norm_mul, Real.norm_eq_abs]
    calc |F (u z)| * |φ z| ≤ (L * |u z|) * Mφ := mul_le_mul (hF_lin _) hz (abs_nonneg _) (mul_nonneg hL (abs_nonneg _))
      _ = L * Mφ * |u z| := by ring
  have hF'_cont : Continuous (deriv F) := hF.continuous_deriv (by norm_num)
  have hDv_meas : AEStronglyMeasurable Dv μ :=
    ((hF'_cont.comp_aestronglyMeasurable hu2.aestronglyMeasurable).mul hφ.continuous.aestronglyMeasurable).smul
      hDu2.aestronglyMeasurable |>.add
    ((hF.continuous.comp_aestronglyMeasurable hu2.aestronglyMeasurable).smul
      (contDiff_gradient (k := 1) hφ).continuous.aestronglyMeasurable)
  have hDv_mem : MemLp Dv 2 μ := by
    have h1 : MemLp (fun z => (deriv F (u z) * φ z) • Du z) 2 μ := by
      refine (hDu2.norm.const_mul (L * Mφ)).mono'
        (((hF'_cont.comp_aestronglyMeasurable hu2.aestronglyMeasurable).mul hφ.continuous.aestronglyMeasurable).smul
          hDu2.aestronglyMeasurable) ?_
      filter_upwards [hφ_bd] with z hz
      rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hF' _) hz (abs_nonneg _) hL) (norm_nonneg _)
    have h2 : MemLp (fun z => F (u z) • grad φ z) 2 μ := by
      refine (hu2.norm.const_mul (L * Mgφ)).mono'
        ((hF.continuous.comp_aestronglyMeasurable hu2.aestronglyMeasurable).smul
          (contDiff_gradient (k := 1) hφ).continuous.aestronglyMeasurable) ?_
      filter_upwards [hgφ_bd] with z hz
      simp only [norm_smul, Real.norm_eq_abs]
      calc |F (u z)| * ‖grad φ z‖ ≤ (L * |u z|) * Mgφ :=
            mul_le_mul (hF_lin _) hz (norm_nonneg _) (mul_nonneg hL (abs_nonneg _))
        _ = L * Mgφ * |u z| := by ring
    exact h1.add h2
  refine ⟨hv_mem, hDv_mem, ?_⟩

  have hseq : ∀ k : ℕ, ∃ ψk : Space n → ℝ, ContDiff ℝ ∞ ψk ∧ HasCompactSupport ψk ∧ tsupport ψk ⊆ Ω ∧
      eLpNorm (fun z => u z - ψk z) 2 μ < ENNReal.ofReal ((k : ℝ) + 1)⁻¹ ∧
      eLpNorm (fun z => Du z - grad ψk z) 2 μ < ENNReal.ofReal ((k : ℝ) + 1)⁻¹ :=
    fun k => happrox _ (ENNReal.ofReal_pos.mpr (by positivity))
  choose ψk hψk_cd hψk_cs hψk_sub hψk_u hψk_Du using hseq

  have htim : TendstoInMeasure μ ψk atTop u := by
    refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 2) (by norm_num) (by norm_num)
      (fun k => (hψk_cd k).continuous.aestronglyMeasurable) hu2.aestronglyMeasurable ?_
    have hlim0 : Tendsto (fun k : ℕ => ENNReal.ofReal (((k : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
      simpa [one_div, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
      (fun _ => bot_le) (fun k => ?_)
    have hrev : eLpNorm (ψk k - u) 2 μ = eLpNorm (fun z => u z - ψk k z) 2 μ := by
      have : (fun z => u z - ψk k z) = -(ψk k - u) := by ext z; simp
      rw [this, eLpNorm_neg]
    rw [hrev]
    exact (hψk_u k).le
  obtain ⟨ns, hns_mono, hns_ae⟩ := htim.exists_seq_tendsto_ae

  have hdct : Tendsto (fun j => eLpNorm
      (fun z => ((deriv F (ψk (ns j) z) - deriv F (u z)) * φ z) • Du z) 2 μ) atTop (𝓝 0) := by
    let g : ℕ → Space n → Space n := fun j z => ((deriv F (ψk (ns j) z) - deriv F (u z)) * φ z) • Du z
    have heq_lp : ∀ j, eLpNorm (g j) 2 μ = (∫⁻ z, ‖g j z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := fun j => by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      norm_num
    simp_rw [show (fun j => eLpNorm (fun z => ((deriv F (ψk (ns j) z) - deriv F (u z)) * φ z) • Du z) 2 μ) =
        fun j => (∫⁻ z, ‖g j z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) from funext heq_lp]
    have hbd_mem : MemLp (fun z => 2 * L * Mφ * ‖Du z‖) 2 μ := hDu2.norm.const_mul (2 * L * Mφ)
    have hbd_fin : ∫⁻ z, ‖2 * L * Mφ * ‖Du z‖‖ₑ ^ (2 : ℝ) ∂μ ≠ ⊤ := by
      have hlt := hbd_mem.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at hlt
      simp only [ENNReal.toReal_ofNat] at hlt
      intro htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt
      exact lt_irrefl ⊤ hlt
    have hmeas_g : ∀ j, AEMeasurable (fun z => ‖g j z‖ₑ ^ (2 : ℝ)) μ := fun j =>
      ((((hF'_cont.comp (hψk_cd (ns j)).continuous).aestronglyMeasurable.sub
        (hF'_cont.comp_aestronglyMeasurable hu2.aestronglyMeasurable)).mul
        hφ.continuous.aestronglyMeasurable).smul hDu2.aestronglyMeasurable).enorm.pow_const (2 : ℝ)
    have hlint : Tendsto (fun j => ∫⁻ z, ‖g j z‖ₑ ^ (2 : ℝ) ∂μ) atTop (𝓝 0) := by
      have hraw := tendsto_lintegral_of_dominated_convergence'
        (F := fun j z => ‖g j z‖ₑ ^ (2 : ℝ))
        (bound := fun z => ‖2 * L * Mφ * ‖Du z‖‖ₑ ^ (2 : ℝ))
        (f := fun _ => (0 : ℝ≥0∞))
        hmeas_g
        (fun j => by
          filter_upwards [hφ_bd] with z hz
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          rw [← ofReal_norm, ← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          change ‖((deriv F (ψk (ns j) z) - deriv F (u z)) * φ z) • Du z‖ ≤ 2 * L * Mφ * ‖Du z‖
          rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          have h1 : |deriv F (ψk (ns j) z) - deriv F (u z)| ≤ 2 * L :=
            (abs_sub _ _).trans (by linarith [hF' (ψk (ns j) z), hF' (u z)])
          calc |deriv F (ψk (ns j) z) - deriv F (u z)| * |φ z| * ‖Du z‖
              ≤ (2 * L) * Mφ * ‖Du z‖ := mul_le_mul_of_nonneg_right
                (mul_le_mul h1 hz (abs_nonneg _) (by positivity)) (norm_nonneg _)
            _ = 2 * L * Mφ * ‖Du z‖ := by ring)
        hbd_fin
        (by
          filter_upwards [hns_ae] with z hz
          have h0 : Tendsto (fun j => deriv F (ψk (ns j) z) - deriv F (u z)) atTop (𝓝 0) := by
            have h1 : Tendsto (fun j => deriv F (ψk (ns j) z)) atTop (𝓝 (deriv F (u z))) :=
              (hF'_cont.continuousAt.tendsto).comp hz
            have h2 := h1.sub (tendsto_const_nhds (x := deriv F (u z)))
            rwa [sub_self] at h2
          have hgz : Tendsto (fun j => g j z) atTop (𝓝 0) := by
            have h1 := (h0.mul (tendsto_const_nhds (x := φ z))).smul (tendsto_const_nhds (x := Du z))
            rwa [zero_mul, zero_smul] at h1
          have hen : Tendsto (fun j => ‖g j z‖ₑ) atTop (𝓝 0) := by
            have h1 := ENNReal.tendsto_ofReal hgz.norm
            rw [norm_zero, ENNReal.ofReal_zero] at h1
            exact h1.congr fun j => ofReal_norm (g j z)
          have hp2 := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp hen
          rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hp2
          exact hp2)
      rwa [lintegral_zero] at hraw
    have hp12 := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp hlint
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hp12
    exact hp12

  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hε6 : 0 < ε / 6 := ENNReal.div_pos hε.ne' (by norm_num)
  have hsmall_u : ∀ᶠ j in atTop,
      ENNReal.ofReal (L * Mφ) * eLpNorm (fun z => u z - ψk (ns j) z) 2 μ < ε / 2 ∧
      ENNReal.ofReal (L * Mgφ) * eLpNorm (fun z => u z - ψk (ns j) z) 2 μ < ε / 6 ∧
      ENNReal.ofReal (L * Mφ) * eLpNorm (fun z => Du z - grad (ψk (ns j)) z) 2 μ < ε / 6 := by
    have hlim_eps : Tendsto (fun j => ENNReal.ofReal (((ns j : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ => ENNReal.ofReal (((k : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
        simpa [one_div, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
      exact h0.comp hns_mono.tendsto_atTop
    have ht1 : Tendsto (fun j => eLpNorm (fun z => u z - ψk (ns j) z) 2 μ) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_eps
        (fun _ => bot_le) (fun j => (hψk_u (ns j)).le)
    have ht2 : Tendsto (fun j => eLpNorm (fun z => Du z - grad (ψk (ns j)) z) 2 μ) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_eps
        (fun _ => bot_le) (fun j => (hψk_Du (ns j)).le)
    have hA : Tendsto (fun j => ENNReal.ofReal (L * Mφ) * eLpNorm (fun z => u z - ψk (ns j) z) 2 μ) atTop (𝓝 0) := by
      simpa using (ENNReal.Tendsto.const_mul ht1 (Or.inr ENNReal.ofReal_ne_top))
    have hB : Tendsto (fun j => ENNReal.ofReal (L * Mgφ) * eLpNorm (fun z => u z - ψk (ns j) z) 2 μ) atTop (𝓝 0) := by
      simpa using (ENNReal.Tendsto.const_mul ht1 (Or.inr ENNReal.ofReal_ne_top))
    have hC : Tendsto (fun j => ENNReal.ofReal (L * Mφ) * eLpNorm (fun z => Du z - grad (ψk (ns j)) z) 2 μ) atTop (𝓝 0) := by
      simpa using (ENNReal.Tendsto.const_mul ht2 (Or.inr ENNReal.ofReal_ne_top))
    exact (hA.eventually (gt_mem_nhds hε2)).and ((hB.eventually (gt_mem_nhds hε6)).and (hC.eventually (gt_mem_nhds hε6)))
  obtain ⟨j, ⟨hj1, hj2, hj3⟩, hj4⟩ := (hsmall_u.and (hdct.eventually (gt_mem_nhds hε6))).exists
  let ψj := ψk (ns j)
  let wj : Space n → ℝ := fun z => F (ψj z) * φ z
  have hwj_cd : ContDiff ℝ 1 wj :=
    (hF.of_le (by decide)).comp ((hψk_cd (ns j)).of_le (by simp)) |>.mul (hφ.of_le (by decide))
  have hwj_cs : HasCompactSupport wj := by
    refine HasCompactSupport.of_support_subset_isCompact (hψk_cs (ns j)) ?_
    intro z hz
    by_contra hnot
    have h0 : ψj z = 0 := image_eq_zero_of_notMem_tsupport hnot
    exact hz (by simp [wj, h0, hF0])
  have hwj_sub : tsupport wj ⊆ Ω := by
    refine (closure_minimal ?_ (isClosed_tsupport ψj)).trans (hψk_sub (ns j))
    intro z hz
    by_contra hnot
    have h0 : ψj z = 0 := image_eq_zero_of_notMem_tsupport hnot
    exact hz (by simp [wj, h0, hF0])
  have hwj_grad : ∀ z, grad wj z = (deriv F (ψj z) * φ z) • grad ψj z + F (ψj z) • grad φ z := by
    intro z
    ext i
    rw [gradient_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, gradient_apply, gradient_apply]
    have h1 : DifferentiableAt ℝ (fun x => F (ψj x)) z :=
      (hF.differentiable (by norm_num) (ψj z)).comp z ((hψk_cd (ns j)).differentiable (by simp) z)
    have h2 : DifferentiableAt ℝ φ z := hφ.differentiable (by norm_num) z
    rw [coordDeriv_mul h1 h2 i, coordDeriv_comp_real (hF.differentiable (by norm_num) (ψj z))
      ((hψk_cd (ns j)).differentiable (by simp) z) i]
    simp only [smul_eq_mul]
    ring
  have hwj_htrace := hasZeroTraceGradient_of_contDiff_compactSupport hopen hbdd hwj_cd hwj_cs hwj_sub
  obtain ⟨ηφ, hηφ_cd, hηφ_cs, hηφ_sub, hηφ_w, hηφ_Dw⟩ := hwj_htrace.2.2 (ε / 2) hε2
  refine ⟨ηφ, hηφ_cd, hηφ_cs, hηφ_sub, ?_, ?_⟩
  ·
    have hvw : eLpNorm (fun z => v z - wj z) 2 μ < ε / 2 := by
      have hle : eLpNorm (fun z => v z - wj z) 2 μ ≤
          ENNReal.ofReal (L * Mφ) * eLpNorm (fun z => u z - ψj z) 2 μ := by
        rw [← Real.enorm_eq_ofReal (mul_nonneg hL hMφ_pos.le), ← eLpNorm_const_smul]
        refine eLpNorm_mono_ae ?_
        filter_upwards [hφ_bd] with z hz
        simp only [v, wj, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (mul_nonneg hL hMφ_pos.le)]
        rw [← sub_mul, abs_mul]
        calc |F (u z) - F (ψj z)| * |φ z| ≤ (L * |u z - ψj z|) * Mφ :=
              mul_le_mul (hF_lip _ _) hz (abs_nonneg _) (mul_nonneg hL (abs_nonneg _))
          _ = L * Mφ * |u z - ψj z| := by ring
      exact hle.trans_lt hj1
    have htri : eLpNorm (fun z => v z - ηφ z) 2 μ ≤
        eLpNorm (fun z => v z - wj z) 2 μ + eLpNorm (fun z => wj z - ηφ z) 2 μ := by
      have heq : (fun z => v z - ηφ z) = (fun z => v z - wj z) + (fun z => wj z - ηφ z) := by
        ext z; simp
      rw [heq]
      exact eLpNorm_add_le (hv_meas.sub hwj_cd.continuous.aestronglyMeasurable)
        (hwj_cd.continuous.aestronglyMeasurable.sub hηφ_cd.continuous.aestronglyMeasurable) one_le_two
    calc eLpNorm (fun z => v z - ηφ z) 2 μ
        ≤ eLpNorm (fun z => v z - wj z) 2 μ + eLpNorm (fun z => wj z - ηφ z) 2 μ := htri
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hvw hηφ_w
      _ = ε := ENNReal.add_halves ε
  ·
    let t1 : Space n → Space n := fun z => ((deriv F (u z) - deriv F (ψj z)) * φ z) • Du z
    let t2 : Space n → Space n := fun z => (deriv F (ψj z) * φ z) • (Du z - grad ψj z)
    let t3 : Space n → Space n := fun z => (F (u z) - F (ψj z)) • grad φ z
    have hsplit : (fun z => Dv z - grad wj z) = (t1 + t2) + t3 := by
      ext z i
      simp only [Dv, hwj_grad, t1, t2, t3, Pi.add_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have ht1_meas : AEStronglyMeasurable t1 μ :=
      (((hF'_cont.comp_aestronglyMeasurable hu2.aestronglyMeasurable).sub
        (hF'_cont.comp (hψk_cd (ns j)).continuous).aestronglyMeasurable).mul
        hφ.continuous.aestronglyMeasurable).smul hDu2.aestronglyMeasurable
    have ht2_meas : AEStronglyMeasurable t2 μ :=
      (((hF'_cont.comp (hψk_cd (ns j)).continuous).mul hφ.continuous).aestronglyMeasurable).smul
        (hDu2.aestronglyMeasurable.sub (contDiff_gradient (k := 0) ((hψk_cd (ns j)).of_le (by simp))).continuous.aestronglyMeasurable)
    have ht3_meas : AEStronglyMeasurable t3 μ :=
      ((hF.continuous.comp_aestronglyMeasurable hu2.aestronglyMeasurable).sub
        (hF.continuous.comp (hψk_cd (ns j)).continuous).aestronglyMeasurable).smul
        (contDiff_gradient (k := 1) hφ).continuous.aestronglyMeasurable
    have ht1_lt : eLpNorm t1 2 μ < ε / 6 := by
      have hneg : t1 = -(fun z => ((deriv F (ψj z) - deriv F (u z)) * φ z) • Du z) := by
        ext z i; simp [t1, Pi.neg_apply]; ring
      rw [hneg, eLpNorm_neg]
      exact hj4
    have ht2_lt : eLpNorm t2 2 μ < ε / 6 := by
      have hle : eLpNorm t2 2 μ ≤ ENNReal.ofReal (L * Mφ) * eLpNorm (fun z => Du z - grad ψj z) 2 μ := by
        rw [← Real.enorm_eq_ofReal (mul_nonneg hL hMφ_pos.le), ← eLpNorm_const_smul]
        refine eLpNorm_mono_ae ?_
        filter_upwards [hφ_bd] with z hz
        simp only [t2, Pi.smul_apply, norm_smul, norm_mul, Real.norm_eq_abs,
          abs_of_nonneg hL, abs_of_nonneg hMφ_pos.le]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hF' _) hz (abs_nonneg _) hL) (norm_nonneg _)
      exact hle.trans_lt hj3
    have ht3_lt : eLpNorm t3 2 μ < ε / 6 := by
      have hle : eLpNorm t3 2 μ ≤ ENNReal.ofReal (L * Mgφ) * eLpNorm (fun z => u z - ψj z) 2 μ := by
        rw [← Real.enorm_eq_ofReal (mul_nonneg hL hMgφ_pos.le), ← eLpNorm_const_smul]
        refine eLpNorm_mono_ae ?_
        filter_upwards [hgφ_bd] with z hz
        simp only [t3, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hL hMgφ_pos.le)]
        calc |F (u z) - F (ψj z)| * ‖grad φ z‖ ≤ (L * |u z - ψj z|) * Mgφ :=
              mul_le_mul (hF_lip _ _) hz (norm_nonneg _) (mul_nonneg hL (abs_nonneg _))
          _ = L * Mgφ * |u z - ψj z| := by ring
      exact hle.trans_lt hj2
    have hDw : eLpNorm (fun z => Dv z - grad wj z) 2 μ < ε / 2 := by
      have htri1 := eLpNorm_add_le (ht1_meas.add ht2_meas) ht3_meas one_le_two
      have htri2 := eLpNorm_add_le ht1_meas ht2_meas one_le_two
      rw [hsplit]
      have hsum3 : ε / 6 + ε / 6 + ε / 6 = ε / 2 := by
        rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← add_mul,
          show ε + ε + ε = ε * 3 by ring, mul_assoc]
        congr 1
        rw [show (6 : ℝ≥0∞) = 3 * 2 by norm_num,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      exact (htri1.trans (add_le_add htri2 le_rfl)).trans_lt
        ((ENNReal.add_lt_add (ENNReal.add_lt_add ht1_lt ht2_lt) ht3_lt).trans_eq hsum3)
    have htri : eLpNorm (fun z => Dv z - grad ηφ z) 2 μ ≤
        eLpNorm (fun z => Dv z - grad wj z) 2 μ + eLpNorm (fun z => grad wj z - grad ηφ z) 2 μ := by
      have heq : (fun z => Dv z - grad ηφ z) =
          (fun z => Dv z - grad wj z) + (fun z => grad wj z - grad ηφ z) := by
        ext z; simp
      rw [heq]
      exact eLpNorm_add_le (hDv_meas.sub (contDiff_gradient (k := 0) hwj_cd).continuous.aestronglyMeasurable)
        ((contDiff_gradient (k := 0) hwj_cd).continuous.aestronglyMeasurable.sub
          (contDiff_gradient (k := 0) (hηφ_cd.of_le (by simp))).continuous.aestronglyMeasurable) one_le_two
    exact htri.trans_lt ((ENNReal.add_lt_add hDw hηφ_Dw).trans_eq (ENNReal.add_halves ε))

theorem kato_inequality (hn : 2 ≤ n) {Ω : Set (Space n)} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {u g h : Space n → ℝ} {Du : Space n → Space n}
    (hu : HasZeroTraceGradient Ω u Du) (hh : MemLp h ⊤ (volume.restrict Ω))
    (hsign : ∀ᵐ z ∂volume.restrict Ω, 0 ≤ h z ∧ 0 ≤ g z)
    (hweak : ∀ (v : Space n → ℝ) (Dv : Space n → Space n), HasZeroTraceGradient Ω v Dv →
      Integrable (fun z => g z * v z) (volume.restrict Ω) ∧
      Integrable (fun z => h z * v z) (volume.restrict Ω) ∧
      (∫ z in Ω, ⟪Du z, Dv z⟫_ℝ) + (∫ z in Ω, g z * v z) = ℓ * (∫ z in Ω, h z * v z))
    {φ : Space n → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_nn : ∀ z ∈ Ω, 0 ≤ φ z) :
    ∫ z in Ω, max (u z) 0 * (-laplacian φ z) ≤ ℓ * ∫ z in Ω, h z * φ z := by
  let μ := volume.restrict Ω
  have hcl_compact : IsCompact (closure Ω) := hbdd.isCompact_closure
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hcl_compact.measure_lt_top⟩
  obtain ⟨Mφ', hMφ'⟩ := hcl_compact.exists_bound_of_continuousOn hφ.continuous.continuousOn
  obtain ⟨MΔ', hMΔ'⟩ := hcl_compact.exists_bound_of_continuousOn (continuous_laplacian hφ).continuousOn
  let Mφ := max 1 Mφ'
  let MΔ := max 1 MΔ'
  have hMφ_pos : 0 < Mφ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMΔ_pos : 0 < MΔ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

  let χ : ℝ → ℝ → ℝ := fun ε t => Real.smoothTransition (t / ε)
  let J : ℝ → ℝ → ℝ := fun ε t => ∫ s in (0 : ℝ)..t, χ ε s
  have hstep : ∀ ε : ℝ, 0 < ε → ∫ z in Ω, J ε (u z) * (-laplacian φ z) ≤ ℓ * ∫ z in Ω, h z * φ z := by
    intro ε hε
    have hχ_cd : ContDiff ℝ 2 (χ ε) :=
      Real.smoothTransition.contDiff.comp (contDiff_id.div_const ε)
    have hχ0 : χ ε 0 = 0 := by simp [χ]
    have hχ_nn : ∀ t, 0 ≤ χ ε t := fun t => Real.smoothTransition.nonneg _
    have hχ_le1 : ∀ t, χ ε t ≤ 1 := fun t => Real.smoothTransition.le_one _
    have hχ_mono : Monotone (χ ε) := fun a b hab =>
      Real.smoothTransition.monotone (div_le_div_of_nonneg_right hab hε.le)
    have hχ'_nn : ∀ t, 0 ≤ deriv (χ ε) t := fun t => hχ_mono.deriv_nonneg

    have hχ'_bd : ∃ L : ℝ, 0 ≤ L ∧ ∀ t, |deriv (χ ε) t| ≤ L := by
      have hcont : Continuous (deriv (χ ε)) := hχ_cd.continuous_deriv (by norm_num)
      obtain ⟨L', hL'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := ε)).exists_bound_of_continuousOn hcont.continuousOn
      refine ⟨max 0 L', le_max_left _ _, fun t => ?_⟩
      by_cases ht : t ∈ Icc (0 : ℝ) ε
      · exact (show |deriv (χ ε) t| ≤ L' by simpa only [Real.norm_eq_abs] using hL' t ht).trans (le_max_right _ _)
      · have hzero : deriv (χ ε) t = 0 := by
          rcases not_and_or.mp ht with hlt | hgt
          · have hlt' : t < 0 := not_le.mp hlt
            have hev : χ ε =ᶠ[𝓝 t] 0 := by
              filter_upwards [Iio_mem_nhds hlt'] with s hs
              exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (le_of_lt hs) hε.le)
            rw [hev.deriv_eq]; simp
          · have hgt' : ε < t := not_le.mp hgt
            have hev : χ ε =ᶠ[𝓝 t] 1 := by
              filter_upwards [Ioi_mem_nhds hgt'] with s hs
              exact Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr (le_of_lt hs))
            rw [hev.deriv_eq]; simp
        rw [hzero, abs_zero]; exact le_max_left _ _
    obtain ⟨L, hL_nn, hL_bd⟩ := hχ'_bd

    have hv_trace := hasZeroTraceGradient_comp_mul hopen hbdd hu hχ_cd hχ0 hL_nn hL_bd hφ
    obtain ⟨hgv, hhv, heq⟩ := hweak _ _ hv_trace

    have hJ_deriv : ∀ t, HasDerivAt (J ε) (χ ε t) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right (hχ_cd.continuous.intervalIntegrable 0 t)
        (hχ_cd.continuous.stronglyMeasurableAtFilter _ _) hχ_cd.continuous.continuousAt
    have hJ_deriv_eq : deriv (J ε) = χ ε := funext fun t => (hJ_deriv t).deriv
    have hJ_cd : ContDiff ℝ 2 (J ε) := by
      have h2 : (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 := rfl
      rw [h2, contDiff_succ_iff_deriv]
      exact ⟨fun t => (hJ_deriv t).differentiableAt, fun h => by simp at h, hJ_deriv_eq ▸ (hχ_cd.of_le (by decide))⟩
    have hJ0 : J ε 0 = 0 := by simp [J]
    have hJ'_bd : ∀ t, |deriv (J ε) t| ≤ 1 := fun t => by
      rw [hJ_deriv_eq, abs_of_nonneg (hχ_nn t)]; exact hχ_le1 t
    have hJ_trace := hasZeroTraceGradient_comp_mul hopen hbdd hu hJ_cd hJ0 zero_le_one hJ'_bd
      (contDiff_const (c := (1 : ℝ)))

    have hJ_ibp := ibp_hasZeroTraceGradient hn hopen hbdd hJ_trace hφ
    have hgrad1 : ∀ z, grad (fun _ : Space n => (1 : ℝ)) z = 0 := fun z => by
      ext i; simp [grad, OMA.S_arxiv_1909_04872.gradient]
    have hJ_ibp' : ∫ z in Ω, χ ε (u z) * ⟪Du z, grad φ z⟫_ℝ =
        ∫ z in Ω, J ε (u z) * (-laplacian φ z) := by
      have h1 : (fun z => ⟪(deriv (J ε) (u z) * 1) • Du z + J ε (u z) • grad (fun _ => (1 : ℝ)) z,
          grad φ z⟫_ℝ) = fun z => χ ε (u z) * ⟪Du z, grad φ z⟫_ℝ := by
        ext z
        rw [hJ_deriv_eq, mul_one, hgrad1, smul_zero, add_zero, real_inner_smul_left]
      have h2 : (fun z => J ε (u z) * 1 * laplacian φ z) = fun z => J ε (u z) * laplacian φ z := by
        ext z; ring
      rw [h1, h2] at hJ_ibp
      rw [hJ_ibp, ← integral_neg]
      congr 1; ext z; ring

    have hgv_nn : 0 ≤ ∫ z in Ω, g z * (χ ε (u z) * φ z) := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hsign, ae_restrict_mem hopen.measurableSet] with z ⟨_, hgz⟩ hz
      exact mul_nonneg hgz (mul_nonneg (hχ_nn _) (hφ_nn z hz))
    have hhv_le : ∫ z in Ω, h z * (χ ε (u z) * φ z) ≤ ∫ z in Ω, h z * φ z := by
      have hφ_int : Integrable (fun z => h z * φ z) μ := by
        have hφ_mem : MemLp φ 2 μ := MemLp.of_bound hφ.continuous.aestronglyMeasurable Mφ
          (by filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
              exact (show |φ z| ≤ Mφ' by simpa only [Real.norm_eq_abs] using hMφ' z (subset_closure hz)).trans (le_max_right _ _))
        exact (hh.mono_exponent (p := 2) le_top).integrable_mul hφ_mem
      refine integral_mono_ae hhv hφ_int ?_
      filter_upwards [hsign, ae_restrict_mem hopen.measurableSet] with z ⟨hhz, _⟩ hz
      have h1 : χ ε (u z) * φ z ≤ 1 * φ z := mul_le_mul_of_nonneg_right (hχ_le1 _) (hφ_nn z hz)
      rw [one_mul] at h1
      exact mul_le_mul_of_nonneg_left h1 hhz
    have hgrad_le : ∫ z in Ω, χ ε (u z) * ⟪Du z, grad φ z⟫_ℝ ≤
        ∫ z in Ω, ⟪Du z, (deriv (χ ε) (u z) * φ z) • Du z + χ ε (u z) • grad φ z⟫_ℝ := by
      have hint_inner : ∀ {F G : Space n → Space n}, MemLp F 2 μ → MemLp G 2 μ →
          Integrable (fun z => ⟪F z, G z⟫_ℝ) μ := fun {F G} hF hG =>
        (hF.norm.integrable_mul hG.norm).mono'
          (continuous_inner.comp_aestronglyMeasurable (hF.aestronglyMeasurable.prodMk hG.aestronglyMeasurable))
          (Eventually.of_forall fun z => norm_inner_le_norm (F z) (G z))
      have hint_l : Integrable (fun z => χ ε (u z) * ⟪Du z, grad φ z⟫_ℝ) μ := by
        have h1 : MemLp (fun z => χ ε (u z) • Du z) 2 μ :=
          MemLp.ae_eq (Eventually.of_forall fun z => by simp [hJ_deriv_eq, hgrad1]) hJ_trace.2.1
        have hgw_mem : MemLp (grad φ) 2 μ :=
          MemLp.of_bound (contDiff_gradient (k := 1) hφ).continuous.aestronglyMeasurable
            (Classical.choose (hcl_compact.exists_bound_of_continuousOn
              (contDiff_gradient (k := 1) hφ).continuous.continuousOn))
            (by filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
                exact Classical.choose_spec (hcl_compact.exists_bound_of_continuousOn
                  (contDiff_gradient (k := 1) hφ).continuous.continuousOn) z (subset_closure hz))
        simpa [real_inner_smul_left] using hint_inner h1 hgw_mem
      have hint_r : Integrable (fun z => ⟪Du z, (deriv (χ ε) (u z) * φ z) • Du z +
          χ ε (u z) • grad φ z⟫_ℝ) μ := hint_inner hu.2.1 hv_trace.2.1
      refine integral_mono_ae hint_l hint_r ?_
      filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have hnn : 0 ≤ deriv (χ ε) (u z) * φ z * ⟪Du z, Du z⟫_ℝ :=
        mul_nonneg (mul_nonneg (hχ'_nn _) (hφ_nn z hz)) real_inner_self_nonneg
      linarith
    rw [← hJ_ibp']
    calc ∫ z in Ω, χ ε (u z) * ⟪Du z, grad φ z⟫_ℝ
        ≤ ∫ z in Ω, ⟪Du z, (deriv (χ ε) (u z) * φ z) • Du z + χ ε (u z) • grad φ z⟫_ℝ := hgrad_le
      _ ≤ (∫ z in Ω, ⟪Du z, (deriv (χ ε) (u z) * φ z) • Du z + χ ε (u z) • grad φ z⟫_ℝ) +
          (∫ z in Ω, g z * (χ ε (u z) * φ z)) := le_add_of_nonneg_right hgv_nn
      _ = ℓ * ∫ z in Ω, h z * (χ ε (u z) * φ z) := heq
      _ ≤ ℓ * ∫ z in Ω, h z * φ z := mul_le_mul_of_nonneg_left hhv_le hℓ.le

  have hJ_approx : ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, |J ε t - max t 0| ≤ ε := by
    intro ε hε t
    by_cases ht : t ≤ 0
    · have hmax : max t 0 = 0 := max_eq_right ht
      have hJ0 : J ε t = 0 := by
        dsimp [J]
        have hcongr : ∀ s ∈ uIcc (0 : ℝ) t, χ ε s = 0 := fun s hs => by
          have hs0 : s ≤ 0 := (Set.uIcc_of_ge ht ▸ hs).2
          exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs0 hε.le)
        rw [intervalIntegral.integral_congr hcongr]
        simp
      rw [hmax, hJ0, sub_zero, abs_zero]
      exact hε.le
    · push Not at ht
      have hmax : max t 0 = t := max_eq_left ht.le
      rw [hmax]
      have h1 : t = ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by simp
      have hsub : J ε t - t = ∫ s in (0 : ℝ)..t, (χ ε s - 1) := by
        dsimp [J]
        have hχ_int : IntervalIntegrable (χ ε) volume 0 t :=
          (Real.smoothTransition.continuous.comp (continuous_id.div_const ε)).intervalIntegrable 0 t
        rw [intervalIntegral.integral_sub hχ_int intervalIntegrable_const]
        simp
      rw [hsub, abs_le]
      constructor
      · have hcont_sub : Continuous (fun s => χ ε s - 1) :=
          (Real.smoothTransition.continuous.comp (continuous_id.div_const ε)).sub continuous_const
        by_cases hte : t ≤ ε
        · have hle : ∫ _ in (0 : ℝ)..t, (-1 : ℝ) ≤ ∫ s in (0 : ℝ)..t, (χ ε s - 1) :=
            intervalIntegral.integral_mono_on ht.le intervalIntegrable_const
              (hcont_sub.intervalIntegrable (μ := volume) 0 t)
              (fun s _ => by linarith [Real.smoothTransition.nonneg (s / ε)])
          simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
          linarith
        · push Not at hte
          have hsplit := (intervalIntegral.integral_add_adjacent_intervals
            (hcont_sub.intervalIntegrable (μ := volume) 0 ε)
            (hcont_sub.intervalIntegrable (μ := volume) ε t)).symm
          rw [hsplit]
          have h1 : ∫ _ in (0 : ℝ)..ε, (-1 : ℝ) ≤ ∫ s in (0 : ℝ)..ε, (χ ε s - 1) :=
            intervalIntegral.integral_mono_on hε.le intervalIntegrable_const
              (hcont_sub.intervalIntegrable (μ := volume) 0 ε)
              (fun s _ => by linarith [Real.smoothTransition.nonneg (s / ε)])
          simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
          have h2 : ∫ s in ε..t, (χ ε s - 1) = 0 := by
            have hcongr : ∀ s ∈ uIcc ε t, χ ε s - 1 = 0 := fun s hs => by
              have hge : ε ≤ s := (Set.uIcc_of_le hte.le ▸ hs).1
              have h1' : χ ε s = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr hge)
              linarith
            rw [intervalIntegral.integral_congr hcongr]
            simp
          linarith
      · have hle : ∫ s in (0 : ℝ)..t, (χ ε s - 1) ≤ ∫ _ in (0 : ℝ)..t, (0 : ℝ) :=
          intervalIntegral.integral_mono_on ht.le
            (((Real.smoothTransition.continuous.comp (continuous_id.div_const ε)).sub continuous_const).intervalIntegrable (μ := volume) 0 t)
            intervalIntegrable_const
            (fun s _ => sub_nonpos.mpr (Real.smoothTransition.le_one _))
        simp at hle
        linarith
  have hlim : Tendsto (fun k : ℕ => ∫ z in Ω, J ((k : ℝ) + 1)⁻¹ (u z) * (-laplacian φ z)) atTop
      (𝓝 (∫ z in Ω, max (u z) 0 * (-laplacian φ z))) := by
    have hbound_dom : Integrable (fun z => (|u z| + 1) * MΔ) μ :=
      ((hu.1.integrable one_le_two).norm.add (integrable_const (1 : ℝ))).mul_const MΔ
    refine tendsto_integral_of_dominated_convergence (fun z => (|u z| + 1) * MΔ) ?_ hbound_dom ?_ ?_
    · intro k
      have hJ_cont : Continuous (J ((k : ℝ) + 1)⁻¹) :=
        (intervalIntegral.continuous_primitive (fun a b =>
          (Real.smoothTransition.continuous.comp (continuous_id.div_const _)).intervalIntegrable a b) 0)
      exact (hJ_cont.comp_aestronglyMeasurable hu.1.aestronglyMeasurable).mul
        (continuous_laplacian hφ).neg.aestronglyMeasurable
    · intro k
      filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
      have hεpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      have hεle1 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have hJa := hJ_approx _ hεpos (u z)
      have hJbd : |J ((k : ℝ) + 1)⁻¹ (u z)| ≤ |u z| + 1 := by
        have h1 : |J ((k : ℝ) + 1)⁻¹ (u z)| ≤ |max (u z) 0| + |J ((k : ℝ) + 1)⁻¹ (u z) - max (u z) 0| := by
          have := abs_add_le (max (u z) 0) (J ((k : ℝ) + 1)⁻¹ (u z) - max (u z) 0)
          rwa [add_sub_cancel] at this
        have h2 : |max (u z) 0| ≤ |u z| := by
          rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le (le_abs_self _) (abs_nonneg _)
        linarith
      have hΔbd : |-laplacian φ z| ≤ MΔ := by
        rw [abs_neg]
        exact (show |laplacian φ z| ≤ MΔ' by simpa only [Real.norm_eq_abs] using hMΔ' z (subset_closure hz)).trans (le_max_right _ _)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hJbd hΔbd (abs_nonneg _) (by positivity)
    · refine Eventually.of_forall fun z => ?_
      have hJ_lim : Tendsto (fun k : ℕ => J ((k : ℝ) + 1)⁻¹ (u z)) atTop (𝓝 (max (u z) 0)) := by
        rw [Metric.tendsto_atTop]
        intro r hr
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
        refine ⟨N, fun k hk => ?_⟩
        rw [Real.dist_eq]
        have h1 := hJ_approx _ (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹) (u z)
        have h2 : ((k : ℝ) + 1)⁻¹ ≤ 1 / ((N : ℝ) + 1) := by
          rw [one_div]; exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
        linarith
      exact hJ_lim.mul tendsto_const_nhds
  exact le_of_tendsto hlim (Eventually.of_forall fun k => hstep _ (by positivity))

lemma smoothTransition_one_sub (u : ℝ) :
    Real.smoothTransition (1 - u) + Real.smoothTransition u = 1 := by
  unfold Real.smoothTransition
  have hsub : 1 - (1 - u) = u := by ring
  rw [hsub]
  have hpos : 0 < expNegInvGlue u + expNegInvGlue (1 - u) := by
    by_cases hu : 0 < u
    · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos hu) (expNegInvGlue.nonneg _)
    · exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _) (expNegInvGlue.pos_of_pos (by linarith))
  have hne1 : expNegInvGlue u + expNegInvGlue (1 - u) ≠ 0 := hpos.ne'
  have hne2 : expNegInvGlue (1 - u) + expNegInvGlue u ≠ 0 := by linarith
  field_simp [hne1, hne2]
  all_goals ring

def smoothCap (a b t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, (1 - Real.smoothTransition ((s - a) / (b - a)))

lemma hasDerivAt_smoothCap (a b t : ℝ) :
    HasDerivAt (smoothCap a b) (1 - Real.smoothTransition ((t - a) / (b - a))) t := by
  have hcont : Continuous (fun s => 1 - Real.smoothTransition ((s - a) / (b - a))) :=
    continuous_const.sub (Real.smoothTransition.continuous.comp ((continuous_id.sub continuous_const).div_const _))
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

lemma deriv_smoothCap (a b t : ℝ) :
    deriv (smoothCap a b) t = 1 - Real.smoothTransition ((t - a) / (b - a)) :=
  (hasDerivAt_smoothCap a b t).deriv

lemma contDiff_smoothCap (a b : ℝ) : ContDiff ℝ 2 (smoothCap a b) := by
  have h2 : (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 := rfl
  rw [h2, contDiff_succ_iff_deriv]
  refine ⟨fun t => (hasDerivAt_smoothCap a b t).differentiableAt, fun h => by simp at h, ?_⟩
  have heq : deriv (smoothCap a b) = fun t => 1 - Real.smoothTransition ((t - a) / (b - a)) :=
    funext (deriv_smoothCap a b)
  rw [heq]
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

lemma deriv2_smoothCap_nonpos {a b : ℝ} (hab : a < b) (t : ℝ) :
    deriv (deriv (smoothCap a b)) t ≤ 0 := by
  have heq : deriv (smoothCap a b) = fun s => -(Real.smoothTransition ((s - a) / (b - a)) - 1) := by
    ext s; rw [deriv_smoothCap]; ring
  rw [heq, deriv.fun_neg]
  have hmono : Monotone (fun s => Real.smoothTransition ((s - a) / (b - a)) - 1) := fun x y hxy =>
    sub_le_sub_right (Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right hxy a) (sub_pos.mpr hab).le)) 1
  linarith [hmono.deriv_nonneg (x := t)]

lemma smoothCap_bounds {a b t : ℝ} (ht : 0 ≤ t) :
    0 ≤ smoothCap a b t ∧ smoothCap a b t ≤ t := by
  have hcont : Continuous (fun s => 1 - Real.smoothTransition ((s - a) / (b - a))) :=
    continuous_const.sub (Real.smoothTransition.continuous.comp ((continuous_id.sub continuous_const).div_const _))
  constructor
  · have h0 := intervalIntegral.integral_mono_on ht intervalIntegrable_const (hcont.intervalIntegrable (μ := volume) 0 t)
      (fun s _ => sub_nonneg.mpr (Real.smoothTransition.le_one _))
    simpa [smoothCap] using h0
  · have h1 := intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable (μ := volume) 0 t) intervalIntegrable_const
      (fun s _ => show 1 - Real.smoothTransition ((s - a) / (b - a)) ≤ 1 by linarith [Real.smoothTransition.nonneg ((s - a) / (b - a))])
    simpa [smoothCap] using h1

def smoothMin1 (t : ℝ) : ℝ :=
  - ∫ s in t..(1 : ℝ), (1 - Real.smoothTransition ((s + 1) / 2))

lemma hasDerivAt_smoothMin1 (t : ℝ) :
    HasDerivAt smoothMin1 (1 - Real.smoothTransition ((t + 1) / 2)) t := by
  have hcont : Continuous (fun s => 1 - Real.smoothTransition ((s + 1) / 2)) :=
    continuous_const.sub (Real.smoothTransition.continuous.comp ((continuous_id.add continuous_const).div_const _))
  have h := intervalIntegral.integral_hasDerivAt_left (hcont.intervalIntegrable t 1)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have h2 := h.neg
  rw [neg_neg] at h2
  exact h2

lemma deriv_smoothMin1 (t : ℝ) :
    deriv smoothMin1 t = 1 - Real.smoothTransition ((t + 1) / 2) :=
  (hasDerivAt_smoothMin1 t).deriv

lemma contDiff_smoothMin1 : ContDiff ℝ 2 smoothMin1 := by
  have h2 : (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 := rfl
  rw [h2, contDiff_succ_iff_deriv]
  refine ⟨fun t => (hasDerivAt_smoothMin1 t).differentiableAt, fun h => by simp at h, ?_⟩
  have heq : deriv smoothMin1 = fun t => 1 - Real.smoothTransition ((t + 1) / 2) :=
    funext deriv_smoothMin1
  rw [heq]
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _))

lemma deriv2_smoothMin1_nonpos (t : ℝ) : deriv (deriv smoothMin1) t ≤ 0 := by
  have heq : deriv smoothMin1 = fun s => -(Real.smoothTransition ((s + 1) / 2) - 1) := by
    ext s; rw [deriv_smoothMin1]; ring
  rw [heq, deriv.fun_neg]
  have hmono : Monotone (fun s => Real.smoothTransition ((s + 1) / 2) - 1) := fun x y hxy =>
    sub_le_sub_right (Real.smoothTransition.monotone (by linarith)) 1
  linarith [hmono.deriv_nonneg (x := t)]

lemma smoothMin1_integral_eq_one :
    ∫ s in (-1 : ℝ)..(1 : ℝ), (1 - Real.smoothTransition ((s + 1) / 2)) = 1 := by
  let f : ℝ → ℝ := fun s => 1 - Real.smoothTransition ((s + 1) / 2)
  have hf_cont : Continuous f :=
    continuous_const.sub (Real.smoothTransition.continuous.comp ((continuous_id.add continuous_const).div_const _))
  have hf_neg_cont : Continuous (fun s => f (-s)) := hf_cont.comp continuous_neg
  have hneg : ∫ s in (-1 : ℝ)..(1 : ℝ), f (-s) = ∫ s in (-1 : ℝ)..(1 : ℝ), f s := by
    simp [intervalIntegral.integral_comp_neg]
  have hsum : ∀ s, f s + f (-s) = 1 := fun s => by
    dsimp [f]
    have h1 : (-s + 1) / 2 = 1 - (s + 1) / 2 := by ring
    rw [h1]
    linarith [smoothTransition_one_sub ((s + 1) / 2)]
  have h2 : (∫ s in (-1 : ℝ)..(1 : ℝ), f s) + (∫ s in (-1 : ℝ)..(1 : ℝ), f (-s)) = 2 := by
    rw [← intervalIntegral.integral_add (hf_cont.intervalIntegrable _ _) (hf_neg_cont.intervalIntegrable _ _)]
    simp_rw [hsum]
    simp; norm_num
  linarith

lemma smoothMin1_of_le {t : ℝ} (ht : t ≤ -1) : smoothMin1 t = t := by
  have hf_cont : Continuous (fun s => 1 - Real.smoothTransition ((s + 1) / 2)) :=
    continuous_const.sub (Real.smoothTransition.continuous.comp ((continuous_id.add continuous_const).div_const _))
  unfold smoothMin1
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable t (-1)) (hf_cont.intervalIntegrable (-1) 1)]
  rw [smoothMin1_integral_eq_one]
  have hcongr : ∀ s ∈ uIcc t (-1), (1 - Real.smoothTransition ((s + 1) / 2)) = 1 := fun s hs => by
    have hle : s ≤ -1 := (Set.uIcc_of_le ht ▸ hs).2
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  rw [intervalIntegral.integral_congr hcongr]
  simp

lemma smoothMin1_of_ge {t : ℝ} (ht : 1 ≤ t) : smoothMin1 t = 0 := by
  unfold smoothMin1
  have hcongr : ∀ s ∈ uIcc t 1, (1 - Real.smoothTransition ((s + 1) / 2)) = 0 := fun s hs => by
    have hge : 1 ≤ s := (Set.uIcc_of_ge ht ▸ hs).1
    rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  rw [intervalIntegral.integral_congr hcongr]
  simp

lemma smoothMin1_bounds (t : ℝ) : min t 0 - 1 ≤ smoothMin1 t ∧ smoothMin1 t ≤ t ∧ smoothMin1 t ≤ 0 := by
  have hf_cont : Continuous (fun s => 1 - Real.smoothTransition ((s + 1) / 2)) :=
    continuous_const.sub (Real.smoothTransition.continuous.comp ((continuous_id.add continuous_const).div_const _))
  have hle0 : smoothMin1 t ≤ 0 := by
    by_cases ht : 1 ≤ t
    · rw [smoothMin1_of_ge ht]
    · push Not at ht
      unfold smoothMin1
      have hnn : 0 ≤ ∫ s in t..(1 : ℝ), (1 - Real.smoothTransition ((s + 1) / 2)) :=
        intervalIntegral.integral_nonneg ht.le (fun s _ => sub_nonneg.mpr (Real.smoothTransition.le_one _))
      linarith
  have hle_t : smoothMin1 t ≤ t := by
    by_cases ht : t ≤ -1
    · rw [smoothMin1_of_le ht]
    · push Not at ht
      have hdiff : smoothMin1 t - smoothMin1 (-1) = ∫ s in (-1 : ℝ)..t, (1 - Real.smoothTransition ((s + 1) / 2)) :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_smoothMin1 x)
          (hf_cont.intervalIntegrable _ _)).symm
      rw [smoothMin1_of_le le_rfl] at hdiff
      have hup := intervalIntegral.integral_mono_on ht.le (hf_cont.intervalIntegrable (μ := volume) (-1) t) intervalIntegrable_const
        (fun s _ => show 1 - Real.smoothTransition ((s + 1) / 2) ≤ 1 by linarith [Real.smoothTransition.nonneg ((s + 1) / 2)])
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hup
      linarith
  have hge : min t 0 - 1 ≤ smoothMin1 t := by
    by_cases ht : 1 ≤ t
    · rw [smoothMin1_of_ge ht]
      have : min t 0 = 0 := min_eq_right (by linarith)
      linarith
    · push Not at ht
      unfold smoothMin1
      have hup := intervalIntegral.integral_mono_on ht.le (hf_cont.intervalIntegrable (μ := volume) t 1) intervalIntegrable_const
        (fun s _ => show 1 - Real.smoothTransition ((s + 1) / 2) ≤ 1 by linarith [Real.smoothTransition.nonneg ((s + 1) / 2)])
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hup
      linarith [min_le_left t 0]
  exact ⟨hge, hle_t, hle0⟩

lemma laplacian_norm_sq (z : Space n) :
    laplacian (fun x : Space n => ‖x‖ ^ 2) z = 2 * (n : ℝ) := by
  have hcd : ∀ i : Fin n, coordDeriv i (fun x : Space n => ‖x‖ ^ 2) = fun x => 2 * x i := by
    intro i; ext x
    unfold coordDeriv
    have h1 := (hasFDerivAt_id (𝕜 := ℝ) x).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) x)
    have hsq : (fun y : Space n => ‖y‖ ^ 2) = fun y => ⟪id y, id y⟫_ℝ := funext fun y => (real_inner_self_eq_norm_sq y).symm
    rw [hsq, h1.fderiv]
    simp [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, two_mul]
  unfold laplacian
  have hsum : ∀ i : Fin n, coordDeriv i (coordDeriv i (fun x : Space n => ‖x‖ ^ 2)) z = 2 := by
    intro i
    rw [hcd i]
    unfold coordDeriv
    have hfd : HasFDerivAt (fun x : Space n => (2 : ℝ) * x i)
        ((2 : ℝ) • (EuclideanSpace.proj i : Space n →L[ℝ] ℝ)) z :=
      (EuclideanSpace.proj i : Space n →L[ℝ] ℝ).hasFDerivAt.const_mul (2 : ℝ)
    rw [hfd.fderiv]
    simp
  simp [hsum, mul_comm]

lemma laplacian_add {u v : Space n → ℝ} {z : Space n} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    laplacian (fun x => u x + v x) z = laplacian u z + laplacian v z := by
  have hcd : ∀ i : Fin n, coordDeriv i (fun x => u x + v x) = fun x => coordDeriv i u x + coordDeriv i v x := by
    intro i; ext x
    show fderiv ℝ (fun x => u x + v x) x (EuclideanSpace.single i 1) = _
    rw [fderiv_fun_add (hu.differentiable (by norm_num) x) (hv.differentiable (by norm_num) x)]; rfl
  unfold laplacian
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hcd i]
  show fderiv ℝ (fun x => coordDeriv i u x + coordDeriv i v x) z (EuclideanSpace.single i 1) = _
  rw [fderiv_fun_add ((contDiff_coordDeriv (k := 1) hu i).differentiable one_ne_zero z)
    ((contDiff_coordDeriv (k := 1) hv i).differentiable one_ne_zero z)]; rfl

lemma laplacian_sub {u v : Space n → ℝ} {z : Space n} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    laplacian (fun x => u x - v x) z = laplacian u z - laplacian v z := by
  have hcd : ∀ i : Fin n, coordDeriv i (fun x => u x - v x) = fun x => coordDeriv i u x - coordDeriv i v x := by
    intro i; ext x
    show fderiv ℝ (fun x => u x - v x) x (EuclideanSpace.single i 1) = _
    rw [fderiv_fun_sub (hu.differentiable (by norm_num) x) (hv.differentiable (by norm_num) x)]; rfl
  unfold laplacian
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hcd i]
  show fderiv ℝ (fun x => coordDeriv i u x - coordDeriv i v x) z (EuclideanSpace.single i 1) = _
  rw [fderiv_fun_sub ((contDiff_coordDeriv (k := 1) hu i).differentiable one_ne_zero z)
    ((contDiff_coordDeriv (k := 1) hv i).differentiable one_ne_zero z)]; rfl

lemma laplacian_const_mul {c : ℝ} {v : Space n → ℝ} {z : Space n} (hv : ContDiff ℝ 2 v) :
    laplacian (fun x => c * v x) z = c * laplacian v z := by
  have hcd : ∀ i : Fin n, coordDeriv i (fun x => c * v x) = fun x => c * coordDeriv i v x := by
    intro i; ext x
    show fderiv ℝ (fun x => c * v x) x (EuclideanSpace.single i 1) = _
    rw [fderiv_const_mul (hv.differentiable (by norm_num) x)]; rfl
  unfold laplacian
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hcd i]
  show fderiv ℝ (fun x => c * coordDeriv i v x) z (EuclideanSpace.single i 1) = _
  rw [fderiv_const_mul ((contDiff_coordDeriv (k := 1) hv i).differentiable one_ne_zero z)]; rfl

lemma laplacian_const (c : ℝ) (z : Space n) : laplacian (fun _ : Space n => c) z = 0 := by
  have hcd : ∀ i : Fin n, coordDeriv i (fun _ : Space n => c) = fun _ => 0 := by
    intro i; ext x; simp [coordDeriv, fderiv_const_apply]
  unfold laplacian
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hcd i]; simp [coordDeriv, fderiv_const_apply]

lemma laplacian_exp_barrier {A K : ℝ} {ψ : Space n → ℝ} (hψ : ContDiff ℝ 2 ψ) (z : Space n) :
    laplacian (fun x => A * (1 - Real.exp (-K * ψ x))) z =
      A * Real.exp (-K * ψ z) * (K * laplacian ψ z - K ^ 2 * ‖grad ψ z‖ ^ 2) := by
  let f : ℝ → ℝ := fun t => A * (1 - Real.exp (-K * t))
  have hf_cd : ContDiff ℝ 2 f :=
    contDiff_const.mul (contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
  have hf1 : ∀ t, HasDerivAt f (A * K * Real.exp (-K * t)) t := fun t => by
    have h1 : HasDerivAt (fun s => -K * s) (-K) t := by simpa using (hasDerivAt_id t).const_mul (-K)
    have h2 : HasDerivAt (fun s => Real.exp (-K * s)) (Real.exp (-K * t) * (-K)) t := h1.exp
    have h3 : HasDerivAt (fun s => 1 - Real.exp (-K * s)) (0 - Real.exp (-K * t) * (-K)) t :=
      (hasDerivAt_const t (1 : ℝ)).sub h2
    exact (show A * (0 - Real.exp (-K * t) * -K) = A * K * Real.exp (-K * t) by ring) ▸ h3.const_mul A
  have hf1_eq : deriv f = fun t => A * K * Real.exp (-K * t) := funext fun t => (hf1 t).deriv
  have hf2 : ∀ t, HasDerivAt (deriv f) (-A * K ^ 2 * Real.exp (-K * t)) t := fun t => by
    rw [hf1_eq]
    have h1 : HasDerivAt (fun s => -K * s) (-K) t := by simpa using (hasDerivAt_id t).const_mul (-K)
    exact (show A * K * (Real.exp (-K * t) * -K) = -A * K ^ 2 * Real.exp (-K * t) by ring) ▸ (h1.exp).const_mul (A * K)
  have hlap := laplacian_comp_real (f := f) (v := ψ) (z := z) hf_cd hψ
  rw [(hf2 (ψ z)).deriv, hf1_eq] at hlap
  dsimp only [f] at hlap
  rw [hlap]; ring

theorem exists_core_barrier (hn : 2 ≤ n) {Ω : Set (Space n)} (hΩ : IsC2Domain Ω) :
    let d := fun z => Metric.infDist z (frontier Ω)
    ∃ (w : Space n → ℝ) (C_core : ℝ), 0 < C_core ∧ ContDiff ℝ 2 w ∧
      (∀ z ∈ Ω, 0 ≤ w z ∧ w z ≤ C_core * d z) ∧
      (∀ z ∈ Ω, 1 ≤ -laplacian w z) := by
  intro d
  obtain ⟨ψ, c₀, C₀, c₁, M₀, δ₀, hc₀, hC₀, hc₁, hM₀, hδ₀, hψ_cd, hψ_fr, hψ_d, hψ_grad, hψ_lap⟩ :=
    exists_smooth_defining_fn hn hΩ
  obtain ⟨R_dom, hR_dom⟩ := hΩ.2.2.1.subset_closedBall (0 : Space n)
  let B₁ : Space n → ℝ := fun z => R_dom ^ 2 + 2 - ‖z‖ ^ 2
  have hnsq_cd : ContDiff ℝ 2 (fun x : Space n => ‖x‖ ^ 2) := by
    have heq : (fun x : Space n => ‖x‖ ^ 2) = fun x => ⟪x, x⟫_ℝ := funext fun x => (real_inner_self_eq_norm_sq x).symm
    rw [heq]; exact contDiff_id.inner ℝ contDiff_id
  have hB₁_cd : ContDiff ℝ 2 B₁ := contDiff_const.sub hnsq_cd
  have hB₁_lap : ∀ z, laplacian B₁ z = -(2 * (n : ℝ)) := fun z => by
    dsimp only [B₁]
    rw [laplacian_sub contDiff_const hnsq_cd, laplacian_const, laplacian_norm_sq, zero_sub]
  have hB₁_bounds : ∀ z ∈ Ω, 2 ≤ B₁ z ∧ B₁ z ≤ R_dom ^ 2 + 2 := fun z hz => by
    have hnorm : ‖z‖ ≤ R_dom := by simpa [Metric.mem_closedBall, dist_zero_right] using hR_dom hz
    have hR0 : 0 ≤ R_dom := (norm_nonneg z).trans hnorm
    have hsq : ‖z‖ ^ 2 ≤ R_dom ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hnorm 2
    exact ⟨by dsimp [B₁]; linarith, by dsimp [B₁]; nlinarith [sq_nonneg ‖z‖]⟩
  let K := max 1 ((M₀ + 1) / c₁ ^ 2)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK_ge : (M₀ + 1) / c₁ ^ 2 ≤ K := le_max_right _ _
  have hK_quad : ∀ z ∈ Ω, d z ≤ δ₀ → 1 ≤ K ^ 2 * ‖grad ψ z‖ ^ 2 - K * laplacian ψ z := by
    intro z hz hdz
    have hg : c₁ ≤ ‖grad ψ z‖ := hψ_grad z hz hdz
    have hg2 : c₁ ^ 2 ≤ ‖grad ψ z‖ ^ 2 := pow_le_pow_left₀ hc₁.le hg 2
    have hlap_le : laplacian ψ z ≤ M₀ := (le_abs_self _).trans (hψ_lap z hz)
    have h1 : M₀ + 1 ≤ K * c₁ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hc₁)).mp hK_ge
    have h2 : K * (M₀ + 1) ≤ K ^ 2 * c₁ ^ 2 := by nlinarith
    have h3 : K ^ 2 * c₁ ^ 2 ≤ K ^ 2 * ‖grad ψ z‖ ^ 2 := mul_le_mul_of_nonneg_left hg2 (sq_nonneg K)
    have h4 : K * laplacian ψ z ≤ K * M₀ := mul_le_mul_of_nonneg_left hlap_le hK_pos.le
    have hK1 : 1 ≤ K := le_max_left _ _
    nlinarith
  have h1m_pos : 0 < 1 - Real.exp (-K * c₀ * δ₀) := by
    have : Real.exp (-K * c₀ * δ₀) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hK_pos hc₀])
    linarith
  let A₂ := max (Real.exp (K * C₀ * δ₀)) ((R_dom ^ 2 + 3) / (1 - Real.exp (-K * c₀ * δ₀)))
  have hA₂_pos : 0 < A₂ := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  let B₂ : Space n → ℝ := fun z => A₂ * (1 - Real.exp (-K * ψ z))
  have hB₂_cd : ContDiff ℝ 2 B₂ :=
    contDiff_const.mul (contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul hψ_cd)))
  have hB₂_nn : ∀ z ∈ Ω, 0 ≤ B₂ z := fun z hz => by
    have hψ0 : 0 ≤ ψ z := (mul_nonneg hc₀.le Metric.infDist_nonneg).trans (hψ_d z hz).1
    have hexp : Real.exp (-K * ψ z) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact mul_nonneg hA₂_pos.le (by linarith)
  have hB₂_le : ∀ z ∈ Ω, B₂ z ≤ A₂ * K * C₀ * d z := fun z hz => by
    have hψ_le : ψ z ≤ C₀ * d z := (hψ_d z hz).2
    have h1 : 1 - Real.exp (-K * ψ z) ≤ K * ψ z := by linarith [Real.add_one_le_exp (-K * ψ z)]
    calc B₂ z = A₂ * (1 - Real.exp (-K * ψ z)) := rfl
      _ ≤ A₂ * (K * ψ z) := mul_le_mul_of_nonneg_left h1 hA₂_pos.le
      _ ≤ A₂ * (K * (C₀ * d z)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hψ_le hK_pos.le) hA₂_pos.le
      _ = A₂ * K * C₀ * d z := by ring
  have hB₂_lap : ∀ z ∈ Ω, d z ≤ δ₀ → 1 ≤ -laplacian B₂ z := by
    intro z hz hdz
    rw [laplacian_exp_barrier hψ_cd z]
    have hq := hK_quad z hz hdz
    have hψ_le : ψ z ≤ C₀ * δ₀ := (hψ_d z hz).2.trans (mul_le_mul_of_nonneg_left hdz hC₀.le)
    have hexp_ge : Real.exp (-K * C₀ * δ₀) ≤ Real.exp (-K * ψ z) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hA_ge : Real.exp (K * C₀ * δ₀) ≤ A₂ := le_max_left _ _
    have hprod : 1 ≤ A₂ * Real.exp (-K * ψ z) := by
      calc (1 : ℝ) = Real.exp (K * C₀ * δ₀) * Real.exp (-K * C₀ * δ₀) := by rw [← Real.exp_add]; simp
        _ ≤ A₂ * Real.exp (-K * ψ z) := mul_le_mul hA_ge hexp_ge (Real.exp_pos _).le hA₂_pos.le
    have hneg : -(A₂ * Real.exp (-K * ψ z) * (K * laplacian ψ z - K ^ 2 * ‖grad ψ z‖ ^ 2)) =
        (A₂ * Real.exp (-K * ψ z)) * (K ^ 2 * ‖grad ψ z‖ ^ 2 - K * laplacian ψ z) := by ring
    rw [hneg]
    nlinarith
  let w : Space n → ℝ := fun z => B₁ z + smoothMin1 (B₂ z - B₁ z)
  have hw_cd : ContDiff ℝ 2 w :=
    hB₁_cd.add (contDiff_smoothMin1.comp (hB₂_cd.sub hB₁_cd))
  refine ⟨w, A₂ * K * C₀, by positivity, hw_cd, ?_, ?_⟩
  · intro z hz
    obtain ⟨hge_m, hle_t, hle_0⟩ := smoothMin1_bounds (B₂ z - B₁ z)
    constructor
    · by_cases hB2_small : B₂ z ≤ 1
      · have hle_m1 : B₂ z - B₁ z ≤ -1 := by linarith [(hB₁_bounds z hz).1]
        have heq : w z = B₂ z := by dsimp [w]; rw [smoothMin1_of_le hle_m1]; ring
        rw [heq]; exact hB₂_nn z hz
      · dsimp [w]
        have hmin : min (B₂ z - B₁ z) 0 - 1 ≤ smoothMin1 (B₂ z - B₁ z) := hge_m
        by_cases hcmp : B₂ z ≤ B₁ z
        · have : min (B₂ z - B₁ z) 0 = B₂ z - B₁ z := min_eq_left (by linarith)
          linarith
        · have : min (B₂ z - B₁ z) 0 = 0 := min_eq_right (by linarith)
          linarith [(hB₁_bounds z hz).1]
    · calc w z = B₁ z + smoothMin1 (B₂ z - B₁ z) := rfl
        _ ≤ B₁ z + (B₂ z - B₁ z) := by linarith
        _ = B₂ z := by ring
        _ ≤ A₂ * K * C₀ * d z := hB₂_le z hz
  · intro z hz
    have hlap_w : laplacian w z = (1 - deriv smoothMin1 (B₂ z - B₁ z)) * laplacian B₁ z +
        deriv smoothMin1 (B₂ z - B₁ z) * laplacian B₂ z +
        deriv (deriv smoothMin1) (B₂ z - B₁ z) * ‖grad (fun x => B₂ x - B₁ x) z‖ ^ 2 := by
      dsimp only [w]
      have hsm_cd : ContDiff ℝ 2 (fun x => smoothMin1 (B₂ x - B₁ x)) :=
        contDiff_smoothMin1.comp (hB₂_cd.sub hB₁_cd)
      rw [laplacian_add hB₁_cd hsm_cd,
        laplacian_comp_real contDiff_smoothMin1 (hB₂_cd.sub hB₁_cd),
        laplacian_sub hB₂_cd hB₁_cd]
      ring
    have hB1_l : laplacian B₁ z ≤ -1 := by
      rw [hB₁_lap]
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hd1_nn : 0 ≤ deriv smoothMin1 (B₂ z - B₁ z) := by
      rw [deriv_smoothMin1]; exact sub_nonneg.mpr (Real.smoothTransition.le_one _)
    have hd1_le1 : deriv smoothMin1 (B₂ z - B₁ z) ≤ 1 := by
      rw [deriv_smoothMin1]; linarith [Real.smoothTransition.nonneg ((B₂ z - B₁ z + 1) / 2)]
    have hd2_np : deriv (deriv smoothMin1) (B₂ z - B₁ z) * ‖grad (fun x => B₂ x - B₁ x) z‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (deriv2_smoothMin1_nonpos _) (sq_nonneg _)
    by_cases hdz : d z ≤ δ₀
    · have hB2_l : laplacian B₂ z ≤ -1 := by linarith [hB₂_lap z hz hdz]
      have hconv : (1 - deriv smoothMin1 (B₂ z - B₁ z)) * laplacian B₁ z +
          deriv smoothMin1 (B₂ z - B₁ z) * laplacian B₂ z ≤ -1 := by nlinarith
      linarith
    · push Not at hdz
      have hψ_ge : c₀ * δ₀ ≤ ψ z := (mul_le_mul_of_nonneg_left hdz.le hc₀.le).trans (hψ_d z hz).1
      have hB2_ge : R_dom ^ 2 + 3 ≤ B₂ z := by
        have hA2_ge : (R_dom ^ 2 + 3) / (1 - Real.exp (-K * c₀ * δ₀)) ≤ A₂ := le_max_right _ _
        have hexp : Real.exp (-K * ψ z) ≤ Real.exp (-K * c₀ * δ₀) := Real.exp_le_exp.mpr (by nlinarith)
        calc R_dom ^ 2 + 3 = ((R_dom ^ 2 + 3) / (1 - Real.exp (-K * c₀ * δ₀))) * (1 - Real.exp (-K * c₀ * δ₀)) :=
              (div_mul_cancel₀ _ h1m_pos.ne').symm
          _ ≤ A₂ * (1 - Real.exp (-K * ψ z)) := mul_le_mul hA2_ge (by linarith) h1m_pos.le hA₂_pos.le
      have hdiff_ge : 1 ≤ B₂ z - B₁ z := by linarith [(hB₁_bounds z hz).2]
      have hd1_zero : deriv smoothMin1 (B₂ z - B₁ z) = 0 := by
        rw [deriv_smoothMin1, Real.smoothTransition.one_of_one_le (by linarith), sub_self]
      rw [hd1_zero, sub_zero, one_mul, zero_mul, add_zero] at hlap_w
      linarith

theorem exists_scale_barrier (hn : 2 ≤ n) {Ω : Set (Space n)} (hΩ : IsC2Domain Ω) :
    let d := fun z => Metric.infDist z (frontier Ω)
    ∃ (r_max C_scale : ℝ), 0 < r_max ∧ 0 < C_scale ∧
      ∀ r : ℝ, 0 < r → r < r_max →
        ∃ v : Space n → ℝ, ContDiff ℝ 2 v ∧
          (∀ z ∈ Ω, 0 ≤ v z ∧ v z ≤ C_scale * r * d z) ∧
          (∀ z ∈ Ω, 0 ≤ -laplacian v z) ∧
          (∀ z ∈ Ω, d z ≤ 3 * r → 1 ≤ -laplacian v z) := by
  intro d
  obtain ⟨ψ, c₀, C₀, c₁, M₀, δ₀, hc₀, hC₀, hc₁, hM₀, hδ₀, hψ_cd, _, hψ_d, hψ_grad, hψ_lap⟩ :=
    exists_smooth_defining_fn hn hΩ
  let K := max 1 ((M₀ + 1) / c₁ ^ 2)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK_ge : (M₀ + 1) / c₁ ^ 2 ≤ K := le_max_right _ _
  let r_max := min (c₀ * δ₀ / (6 * C₀)) 1
  have hr_max_pos : 0 < r_max := lt_min (by positivity) zero_lt_one
  let A := Real.exp (3 * K * C₀)
  have hA_pos : 0 < A := Real.exp_pos _
  refine ⟨r_max, A * K * C₀, hr_max_pos, by positivity, ?_⟩
  intro r hr_pos hr_lt
  have hr_le1 : r ≤ 1 := (hr_lt.trans_le (min_le_right _ _)).le
  have hr_bd : 3 * C₀ * r < c₀ * δ₀ := by
    have h1 : r < c₀ * δ₀ / (6 * C₀) := hr_lt.trans_le (min_le_left _ _)
    have h2 : 6 * C₀ * r < c₀ * δ₀ := by
      have := (lt_div_iff₀ (by positivity : 0 < 6 * C₀)).mp h1; linarith
    nlinarith [mul_pos hC₀ hr_pos]
  let a_r := 1 - Real.exp (-3 * K * C₀)
  let b_r := 1 - Real.exp (-K * c₀ * δ₀ / r)
  have hab : a_r < b_r := by
    dsimp [a_r, b_r]
    have h1 : -K * c₀ * δ₀ / r < -3 * K * C₀ := by
      rw [div_lt_iff₀ hr_pos]; nlinarith
    linarith [Real.exp_lt_exp.mpr h1]
  let w : Space n → ℝ := fun z => 1 - Real.exp (-(K / r) * ψ z)
  have hw_cd : ContDiff ℝ 2 w :=
    contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul hψ_cd))
  let v : Space n → ℝ := fun z => A * r ^ 2 * smoothCap a_r b_r (w z)
  have hv_cd : ContDiff ℝ 2 v :=
    contDiff_const.mul ((contDiff_smoothCap a_r b_r).comp hw_cd)
  have hw_lap : ∀ z ∈ Ω, d z ≤ δ₀ →
      laplacian w z ≤ -(Real.exp (-(K / r) * ψ z) / r ^ 2) := by
    intro z hz hdz
    have h1 := laplacian_exp_barrier (A := 1) (K := K / r) hψ_cd z
    simp only [one_mul] at h1
    have hweq : w = fun x => 1 * (1 - Real.exp (-(K / r) * ψ x)) := by ext x; simp [w]
    rw [hweq, laplacian_exp_barrier hψ_cd z]
    simp only [one_mul]
    have hg2 : c₁ ^ 2 ≤ ‖grad ψ z‖ ^ 2 := pow_le_pow_left₀ hc₁.le (hψ_grad z hz hdz) 2
    have hlap_le : laplacian ψ z ≤ M₀ := (le_abs_self _).trans (hψ_lap z hz)
    have hK1 : 1 ≤ K := le_max_left _ _
    have hKc : M₀ + 1 ≤ K * c₁ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hc₁)).mp hK_ge
    have hquad : 1 / r ^ 2 ≤ (K / r) ^ 2 * ‖grad ψ z‖ ^ 2 - (K / r) * laplacian ψ z := by
      have hnum : 1 ≤ K ^ 2 * ‖grad ψ z‖ ^ 2 - K * r * laplacian ψ z := by
        have h3 : K ^ 2 * c₁ ^ 2 ≤ K ^ 2 * ‖grad ψ z‖ ^ 2 := mul_le_mul_of_nonneg_left hg2 (sq_nonneg K)
        have h4 : K * r * laplacian ψ z ≤ K * M₀ := by
          have : r * laplacian ψ z ≤ M₀ := by
            by_cases hlp : 0 ≤ laplacian ψ z
            · exact (mul_le_of_le_one_left hlp hr_le1).trans hlap_le
            · linarith [mul_nonpos_of_nonneg_of_nonpos hr_pos.le (le_of_not_ge hlp)]
          nlinarith
        nlinarith
      have hrew : (K / r) ^ 2 * ‖grad ψ z‖ ^ 2 - (K / r) * laplacian ψ z =
          (K ^ 2 * ‖grad ψ z‖ ^ 2 - K * r * laplacian ψ z) / r ^ 2 := by field_simp [hr_pos.ne']
      rw [hrew]
      exact div_le_div_of_nonneg_right hnum (sq_nonneg r)
    have hexp_pos : 0 < Real.exp (-(K / r) * ψ z) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hquad hexp_pos.le
    have hrew2 : Real.exp (-(K / r) * ψ z) * (1 / r ^ 2) = Real.exp (-(K / r) * ψ z) / r ^ 2 := by ring
    linarith
  refine ⟨v, hv_cd, ?_, ?_, ?_⟩
  · intro z hz
    have hψ0 : 0 ≤ ψ z := (mul_nonneg hc₀.le Metric.infDist_nonneg).trans (hψ_d z hz).1
    have hw_nn : 0 ≤ w z := by
      dsimp [w]; linarith [Real.exp_le_one_iff.mpr (show -(K / r) * ψ z ≤ 0 by nlinarith [div_pos hK_pos hr_pos])]
    obtain ⟨hcap_nn, hcap_le⟩ := smoothCap_bounds (a := a_r) (b := b_r) hw_nn
    refine ⟨mul_nonneg (by positivity) hcap_nn, ?_⟩
    have hw_le : w z ≤ (K / r) * ψ z := by dsimp [w]; linarith [Real.add_one_le_exp (-(K / r) * ψ z)]
    calc v z = A * r ^ 2 * smoothCap a_r b_r (w z) := rfl
      _ ≤ A * r ^ 2 * w z := mul_le_mul_of_nonneg_left hcap_le (by positivity)
      _ ≤ A * r ^ 2 * ((K / r) * ψ z) := mul_le_mul_of_nonneg_left hw_le (by positivity)
      _ ≤ A * r ^ 2 * ((K / r) * (C₀ * d z)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hψ_d z hz).2 (div_pos hK_pos hr_pos).le) (by positivity)
      _ = A * K * C₀ * r * d z := by field_simp [hr_pos.ne']
  · intro z hz
    have hlap_v : laplacian v z = A * r ^ 2 *
        (deriv (smoothCap a_r b_r) (w z) * laplacian w z +
         deriv (deriv (smoothCap a_r b_r)) (w z) * ‖grad w z‖ ^ 2) := by
      dsimp only [v]
      have hcw : ContDiff ℝ 2 (fun x => smoothCap a_r b_r (w x)) := (contDiff_smoothCap a_r b_r).comp hw_cd
      rw [laplacian_const_mul hcw, laplacian_comp_real (contDiff_smoothCap a_r b_r) hw_cd]
    have hd2_np : deriv (deriv (smoothCap a_r b_r)) (w z) * ‖grad w z‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (deriv2_smoothCap_nonpos hab _) (sq_nonneg _)
    have hd1_nn : 0 ≤ deriv (smoothCap a_r b_r) (w z) := by
      rw [deriv_smoothCap]; exact sub_nonneg.mpr (Real.smoothTransition.le_one _)
    by_cases hdz : d z ≤ δ₀
    · have hwl := hw_lap z hz hdz
      have hwl_np : laplacian w z ≤ 0 := hwl.trans (neg_nonpos.mpr (div_nonneg (Real.exp_pos _).le (sq_nonneg r)))
      have hsum_np : deriv (smoothCap a_r b_r) (w z) * laplacian w z +
          deriv (deriv (smoothCap a_r b_r)) (w z) * ‖grad w z‖ ^ 2 ≤ 0 :=
        add_nonpos (mul_nonpos_of_nonneg_of_nonpos hd1_nn hwl_np) hd2_np
      have hv_np : laplacian v z ≤ 0 := by rw [hlap_v]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hsum_np
      linarith
    · push Not at hdz
      have hψ_ge : c₀ * δ₀ ≤ ψ z := (mul_le_mul_of_nonneg_left hdz.le hc₀.le).trans (hψ_d z hz).1
      have hw_ge : b_r ≤ w z := by
        dsimp [b_r, w]
        have h1 : -(K / r) * ψ z ≤ -K * c₀ * δ₀ / r := by
          have : -K * ψ z / r ≤ -K * (c₀ * δ₀) / r :=
            div_le_div_of_nonneg_right (by nlinarith) hr_pos.le
          linarith [show -(K / r) * ψ z = -K * ψ z / r by ring,
            show -K * c₀ * δ₀ / r = -K * (c₀ * δ₀) / r by ring]
        linarith [Real.exp_le_exp.mpr h1]
      have hd1_zero : deriv (smoothCap a_r b_r) (w z) = 0 := by
        rw [deriv_smoothCap, Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hab)).mpr (by linarith)), sub_self]
      have hv_np : laplacian v z ≤ 0 := by
        rw [hlap_v, hd1_zero, zero_mul, zero_add]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hd2_np
      linarith
  · intro z hz hdz3
    have hψ_le : ψ z ≤ 3 * C₀ * r := (hψ_d z hz).2.trans (by nlinarith)
    have hdz_le : d z ≤ δ₀ := by
      have : c₀ * d z ≤ c₀ * δ₀ := (hψ_d z hz).1.trans (hψ_le.trans hr_bd.le)
      exact le_of_mul_le_mul_left this hc₀
    have hw_le_ar : w z ≤ a_r := by
      dsimp [w, a_r]
      have h1 : -3 * K * C₀ ≤ -(K / r) * ψ z := by
        have : -(K / r) * (3 * C₀ * r) ≤ -(K / r) * ψ z := by nlinarith [div_pos hK_pos hr_pos]
        have heq : -(K / r) * (3 * C₀ * r) = -3 * K * C₀ := by field_simp [hr_pos.ne']
        linarith
      linarith [Real.exp_le_exp.mpr h1]
    have hd1_one : deriv (smoothCap a_r b_r) (w z) = 1 := by
      rw [deriv_smoothCap, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hab).le), sub_zero]
    have hd2_np : deriv (deriv (smoothCap a_r b_r)) (w z) * ‖grad w z‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (deriv2_smoothCap_nonpos hab _) (sq_nonneg _)
    have hlap_v : laplacian v z = A * r ^ 2 *
        (1 * laplacian w z + deriv (deriv (smoothCap a_r b_r)) (w z) * ‖grad w z‖ ^ 2) := by
      dsimp only [v]
      have hcw : ContDiff ℝ 2 (fun x => smoothCap a_r b_r (w x)) := (contDiff_smoothCap a_r b_r).comp hw_cd
      rw [laplacian_const_mul hcw, laplacian_comp_real (contDiff_smoothCap a_r b_r) hw_cd, hd1_one]
    have hwl := hw_lap z hz hdz_le
    have hexp_ge : Real.exp (-3 * K * C₀) ≤ Real.exp (-(K / r) * ψ z) := by
      apply Real.exp_le_exp.mpr
      have : -(K / r) * (3 * C₀ * r) ≤ -(K / r) * ψ z := by nlinarith [div_pos hK_pos hr_pos]
      have heq : -(K / r) * (3 * C₀ * r) = -3 * K * C₀ := by field_simp [hr_pos.ne']
      linarith
    have hprod : 1 ≤ A * r ^ 2 * (Real.exp (-(K / r) * ψ z) / r ^ 2) := by
      have hcancel : A * r ^ 2 * (Real.exp (-(K / r) * ψ z) / r ^ 2) = A * Real.exp (-(K / r) * ψ z) := by
        field_simp [hr_pos.ne']
      rw [hcancel]
      calc (1 : ℝ) = A * Real.exp (-3 * K * C₀) := by dsimp [A]; rw [← Real.exp_add]; simp
        _ ≤ A * Real.exp (-(K / r) * ψ z) := mul_le_mul_of_nonneg_left hexp_ge hA_pos.le
    rw [hlap_v]
    nlinarith [show 0 ≤ A * r ^ 2 by positivity]

def radBump (s : ℝ) : ℝ := 1 - Real.smoothTransition (2 * s - 1)

lemma contDiff_radBump : ContDiff ℝ 2 radBump :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

lemma radBump_nonneg (s : ℝ) : 0 ≤ radBump s :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

lemma radBump_le_one (s : ℝ) : radBump s ≤ 1 := by
  unfold radBump; linarith [Real.smoothTransition.nonneg (2 * s - 1)]

lemma radBump_of_le_half {s : ℝ} (hs : s ≤ 1 / 2) : radBump s = 1 := by
  unfold radBump
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

lemma radBump_of_one_le {s : ℝ} (hs : 1 ≤ s) : radBump s = 0 := by
  unfold radBump
  rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]

def radMass (n : ℕ) : ℝ := ∫ y : Space n, radBump ‖y‖
def radShellMass (n : ℕ) : ℝ := ∫ u in (0 : ℝ)..1, u ^ (n - 1) * radBump u

lemma radBump_hasCompactSupport : HasCompactSupport (fun y : Space n => radBump ‖y‖) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space n) 1) ?_
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  exact hy (radBump_of_one_le (le_of_not_ge hlt))

lemma radBump_integrable : Integrable (fun y : Space n => radBump ‖y‖) volume :=
  (contDiff_radBump.continuous.comp continuous_norm).integrable_of_hasCompactSupport radBump_hasCompactSupport

lemma radMass_pos (n : ℕ) : 0 < radMass n := by
  unfold radMass
  have hball_pos : 0 < (volume (Metric.ball (0 : Space n) (1 / 2))).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by positivity)).ne'
      (MeasureTheory.measure_ball_lt_top).ne
  have hle : ∫ y in Metric.ball (0 : Space n) (1 / 2), (1 : ℝ) ≤ ∫ y : Space n, radBump ‖y‖ := by
    calc ∫ y in Metric.ball (0 : Space n) (1 / 2), (1 : ℝ)
        = ∫ y in Metric.ball (0 : Space n) (1 / 2), radBump ‖y‖ := by
          refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y hy => ?_
          rw [Metric.mem_ball, dist_zero_right] at hy
          exact (radBump_of_le_half hy.le).symm
      _ ≤ ∫ y : Space n, radBump ‖y‖ :=
          setIntegral_le_integral radBump_integrable (Eventually.of_forall fun y => radBump_nonneg _)
  simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real] at hle
  linarith

lemma radShellMass_pos (hn : 2 ≤ n) : 0 < radShellMass n := by
  unfold radShellMass
  have hcont : Continuous (fun u : ℝ => u ^ (n - 1) * radBump u) :=
    (continuous_pow (n - 1)).mul contDiff_radBump.continuous
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (1 / 2))
    (hcont.intervalIntegrable (μ := volume) (1 / 2) 1)).symm
  rw [hsplit]
  have h1 : ∫ u in (0 : ℝ)..(1 / 2), u ^ (n - 1) * radBump u = (1 / 2 : ℝ) ^ n / (n : ℝ) := by
    have hcongr : ∀ u ∈ uIcc (0 : ℝ) (1 / 2), u ^ (n - 1) * radBump u = u ^ (n - 1) := fun u hu => by
      have hle : u ≤ 1 / 2 := (Set.uIcc_of_le (show (0 : ℝ) ≤ 1 / 2 by norm_num) ▸ hu).2
      rw [radBump_of_le_half hle, mul_one]
    rw [intervalIntegral.integral_congr hcongr, integral_pow]
    have hn1 : n - 1 + 1 = n := by omega
    have hn1r : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hn1
    rw [hn1, hn1r, zero_pow (by omega), sub_zero]
  have h2 : 0 ≤ ∫ u in (1 / 2 : ℝ)..1, u ^ (n - 1) * radBump u :=
    intervalIntegral.integral_nonneg (by norm_num) fun u hu =>
      mul_nonneg (pow_nonneg (by linarith [hu.1]) _) (radBump_nonneg _)
  have hpos1 : (0 : ℝ) < (1 / 2 : ℝ) ^ n / (n : ℝ) := by positivity
  linarith

def radFlux (n : ℕ) (ε r t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, u ^ (n - 1) * (ε⁻¹ ^ n * radBump (u / ε) - r⁻¹ ^ n * radBump (u / r))

lemma radFlux_scale_piece (hn : 2 ≤ n) {a t : ℝ} (ha : 0 < a) :
    ∫ u in (0 : ℝ)..t, u ^ (n - 1) * (a⁻¹ ^ n * radBump (u / a)) =
      ∫ v in (0 : ℝ)..(t / a), v ^ (n - 1) * radBump v := by
  have hrew : (fun u : ℝ => u ^ (n - 1) * (a⁻¹ ^ n * radBump (u / a))) =
      fun u => a⁻¹ * ((u / a) ^ (n - 1) * radBump (u / a)) := by
    ext u
    rw [div_pow, div_eq_mul_inv]
    have hpow : a⁻¹ * (a ^ (n - 1))⁻¹ = a⁻¹ ^ n := by
      rw [← inv_pow, ← pow_succ', show n - 1 + 1 = n by omega]
    calc u ^ (n - 1) * (a⁻¹ ^ n * radBump (u / a))
        = u ^ (n - 1) * ((a⁻¹ * (a ^ (n - 1))⁻¹) * radBump (u / a)) := by rw [hpow]
      _ = a⁻¹ * (u ^ (n - 1) * (a ^ (n - 1))⁻¹ * radBump (u / a)) := by ring
  rw [hrew, intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_div (f := fun v => v ^ (n - 1) * radBump v) (a := (0 : ℝ)) (b := t) ha.ne'
  rw [zero_div] at hcomp
  rw [hcomp, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

lemma radFlux_eq_interval (hn : 2 ≤ n) {ε r t : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    radFlux n ε r t = ∫ v in (t / r)..(t / ε), v ^ (n - 1) * radBump v := by
  unfold radFlux
  have hcont1 : Continuous (fun u : ℝ => u ^ (n - 1) * (ε⁻¹ ^ n * radBump (u / ε))) :=
    (continuous_pow _).mul (continuous_const.mul (contDiff_radBump.continuous.comp (continuous_id.div_const ε)))
  have hcont2 : Continuous (fun u : ℝ => u ^ (n - 1) * (r⁻¹ ^ n * radBump (u / r))) :=
    (continuous_pow _).mul (continuous_const.mul (contDiff_radBump.continuous.comp (continuous_id.div_const r)))
  have hsub : (fun u : ℝ => u ^ (n - 1) * (ε⁻¹ ^ n * radBump (u / ε) - r⁻¹ ^ n * radBump (u / r))) =
      fun u => u ^ (n - 1) * (ε⁻¹ ^ n * radBump (u / ε)) - u ^ (n - 1) * (r⁻¹ ^ n * radBump (u / r)) := by
    ext u; ring
  rw [hsub, intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 t) (hcont2.intervalIntegrable 0 t),
    radFlux_scale_piece hn hε, radFlux_scale_piece hn hr]
  have hcontv : Continuous (fun v : ℝ => v ^ (n - 1) * radBump v) :=
    (continuous_pow _).mul contDiff_radBump.continuous
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcontv.intervalIntegrable (μ := volume) 0 (t / r))
    (hcontv.intervalIntegrable (μ := volume) (t / r) (t / ε))
  linarith

lemma radFlux_bounds (hn : 2 ≤ n) {ε r t : ℝ} (hε : 0 < ε) (hεr : ε < r) (ht : 0 ≤ t) :
    0 ≤ radFlux n ε r t ∧ radFlux n ε r t ≤ radShellMass n := by
  have hr : 0 < r := hε.trans hεr
  rw [radFlux_eq_interval hn hε hr]
  have hle : t / r ≤ t / ε := div_le_div_of_nonneg_left ht hε hεr.le
  have hcontv : Continuous (fun v : ℝ => v ^ (n - 1) * radBump v) :=
    (continuous_pow _).mul contDiff_radBump.continuous
  constructor
  · exact intervalIntegral.integral_nonneg hle fun v hv =>
      mul_nonneg (pow_nonneg ((div_nonneg ht hr.le).trans hv.1) _) (radBump_nonneg _)
  ·
    have hsplit1 : ∫ v in (0 : ℝ)..(t / ε), v ^ (n - 1) * radBump v =
        (∫ v in (0 : ℝ)..(t / r), v ^ (n - 1) * radBump v) +
        (∫ v in (t / r)..(t / ε), v ^ (n - 1) * radBump v) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcontv.intervalIntegrable 0 (t / r)) (hcontv.intervalIntegrable (t / r) (t / ε))).symm
    have hnn1 : 0 ≤ ∫ v in (0 : ℝ)..(t / r), v ^ (n - 1) * radBump v :=
      intervalIntegral.integral_nonneg (div_nonneg ht hr.le) fun v hv =>
        mul_nonneg (pow_nonneg hv.1 _) (radBump_nonneg _)
    have hle_m : ∫ v in (0 : ℝ)..(t / ε), v ^ (n - 1) * radBump v ≤ radShellMass n := by
      unfold radShellMass
      by_cases h1 : t / ε ≤ 1
      · have hs := (intervalIntegral.integral_add_adjacent_intervals
          (hcontv.intervalIntegrable (μ := volume) 0 (t / ε))
          (hcontv.intervalIntegrable (μ := volume) (t / ε) 1)).symm
        have hnn2 : 0 ≤ ∫ v in (t / ε)..1, v ^ (n - 1) * radBump v :=
          intervalIntegral.integral_nonneg h1 fun v hv =>
            mul_nonneg (pow_nonneg ((div_nonneg ht hε.le).trans hv.1) _) (radBump_nonneg _)
        linarith
      · push Not at h1
        have hs := (intervalIntegral.integral_add_adjacent_intervals
          (hcontv.intervalIntegrable (μ := volume) 0 1)
          (hcontv.intervalIntegrable (μ := volume) 1 (t / ε))).symm
        have hz : ∫ v in (1 : ℝ)..(t / ε), v ^ (n - 1) * radBump v = 0 := by
          rw [intervalIntegral.integral_congr (fun v hv => by
            have hge : 1 ≤ v := (Set.uIcc_of_le h1.le ▸ hv).1
            rw [radBump_of_one_le hge, mul_zero])]
          simp
        linarith
    linarith

lemma radFlux_eq_zero_of_ge (hn : 2 ≤ n) {ε r t : ℝ} (hε : 0 < ε) (hεr : ε < r) (ht : r ≤ t) :
    radFlux n ε r t = 0 := by
  have hr : 0 < r := hε.trans hεr
  rw [radFlux_eq_interval hn hε hr]
  have h1 : 1 ≤ t / r := (one_le_div hr).mpr ht
  have hle : t / r ≤ t / ε := div_le_div_of_nonneg_left (hr.le.trans ht) hε hεr.le
  rw [intervalIntegral.integral_congr (fun v hv => by
    have hge : 1 ≤ v := h1.trans (Set.uIcc_of_le hle ▸ hv).1
    rw [radBump_of_one_le hge, mul_zero])]
  simp

lemma radFlux_of_le_half (hn : 2 ≤ n) {ε r t : ℝ} (hε : 0 < ε) (hεr : ε < r)
    (ht0 : 0 ≤ t) (ht : t ≤ ε / 2) :
    radFlux n ε r t = (ε⁻¹ ^ n - r⁻¹ ^ n) * t ^ n / (n : ℝ) := by
  unfold radFlux
  have hcongr : ∀ u ∈ uIcc (0 : ℝ) t,
      u ^ (n - 1) * (ε⁻¹ ^ n * radBump (u / ε) - r⁻¹ ^ n * radBump (u / r)) =
      (ε⁻¹ ^ n - r⁻¹ ^ n) * u ^ (n - 1) := by
    intro u hu
    have hu_le : u ≤ ε / 2 := (Set.uIcc_of_le ht0 ▸ hu).2.trans ht
    have h1 : radBump (u / ε) = 1 := radBump_of_le_half ((div_le_iff₀ hε).mpr (by linarith))
    have h2 : radBump (u / r) = 1 := radBump_of_le_half ((div_le_iff₀ (hε.trans hεr)).mpr (by linarith))
    rw [h1, h2]; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_pow]
  have hn1 : n - 1 + 1 = n := by omega
  have hn1r : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hn1
  rw [hn1, hn1r, zero_pow (by omega), sub_zero]
  ring

def radKernelIntegrand (n : ℕ) (ε r t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else t ^ (1 - (n : ℤ)) * radFlux n ε r t

def radKernelProfile (n : ℕ) (ε r s : ℝ) : ℝ :=
  (radMass n)⁻¹ * ∫ t in s..r, radKernelIntegrand n ε r t

lemma continuous_radKernelIntegrand (hn : 2 ≤ n) {ε r : ℝ} (hε : 0 < ε) (hεr : ε < r) :
    Continuous (radKernelIntegrand n ε r) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  by_cases ht₀ : 0 < t₀
  · have hev : radKernelIntegrand n ε r =ᶠ[𝓝 t₀] fun t => t ^ (1 - (n : ℤ)) * radFlux n ε r t := by
      filter_upwards [Ioi_mem_nhds ht₀] with t ht
      simp [radKernelIntegrand, not_le.mpr (Set.mem_Ioi.mp ht)]
    refine ContinuousAt.congr ?_ hev.symm
    have hQcont : Continuous (radFlux n ε r) := intervalIntegral.continuous_primitive (fun a b =>
      ((continuous_pow _).mul ((continuous_const.mul (contDiff_radBump.continuous.comp (continuous_id.div_const ε))).sub
        (continuous_const.mul (contDiff_radBump.continuous.comp (continuous_id.div_const r))))).intervalIntegrable a b) 0
    exact (continuousAt_zpow₀ t₀ (1 - (n : ℤ)) (Or.inl ht₀.ne')).mul hQcont.continuousAt
  · have hlt : t₀ < ε / 2 := lt_of_le_of_lt (not_lt.mp ht₀) (by positivity)
    let g : ℝ → ℝ := fun t => if t ≤ 0 then 0 else (ε⁻¹ ^ n - r⁻¹ ^ n) / (n : ℝ) * t
    have hev : radKernelIntegrand n ε r =ᶠ[𝓝 t₀] g := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      dsimp only [radKernelIntegrand, g]
      split_ifs with hle
      · rfl
      · push Not at hle
        rw [radFlux_of_le_half hn hε hεr hle.le ht.le]
        have hpow : t ^ (1 - (n : ℤ)) * t ^ n = t := by
          rw [← zpow_natCast t n, ← zpow_add₀ hle.ne']
          have : (1 - (n : ℤ)) + (n : ℤ) = 1 := by ring
          rw [this, zpow_one]
        calc t ^ (1 - (n : ℤ)) * ((ε⁻¹ ^ n - r⁻¹ ^ n) * t ^ n / (n : ℝ))
            = (ε⁻¹ ^ n - r⁻¹ ^ n) / (n : ℝ) * (t ^ (1 - (n : ℤ)) * t ^ n) := by ring
          _ = (ε⁻¹ ^ n - r⁻¹ ^ n) / (n : ℝ) * t := by rw [hpow]
    refine ContinuousAt.congr ?_ hev.symm
    have hg_eq : g = fun t => (ε⁻¹ ^ n - r⁻¹ ^ n) / (n : ℝ) * max t 0 := by
      ext t; dsimp [g]
      split_ifs with hle
      · rw [max_eq_right hle, mul_zero]
      · rw [max_eq_left (le_of_not_ge hle)]
    rw [hg_eq]
    exact (continuous_const.mul (continuous_id.max continuous_const)).continuousAt

lemma radKernelProfile_of_ge (hn : 2 ≤ n) {ε r s : ℝ} (hε : 0 < ε) (hεr : ε < r) (hs : r ≤ s) :
    radKernelProfile n ε r s = 0 := by
  unfold radKernelProfile
  have hcongr : ∀ t ∈ uIcc s r, radKernelIntegrand n ε r t = 0 := fun t ht => by
    have hge : r ≤ t := (Set.uIcc_of_ge hs ▸ ht).1
    have hpos : 0 < t := (hε.trans hεr).trans_le hge
    simp [radKernelIntegrand, not_le.mpr hpos, radFlux_eq_zero_of_ge hn hε hεr hge]
  rw [intervalIntegral.integral_congr hcongr]
  simp

lemma radKernelProfile_of_le_half (hn : 2 ≤ n) {ε r s : ℝ} (hε : 0 < ε) (hεr : ε < r)
    (hs0 : 0 ≤ s) (hs : s ≤ ε / 2) :
    radKernelProfile n ε r s = radKernelProfile n ε r (ε / 2) +
      (radMass n)⁻¹ * ((ε⁻¹ ^ n - r⁻¹ ^ n) / (2 * (n : ℝ))) * ((ε / 2) ^ 2 - s ^ 2) := by
  have hcont := continuous_radKernelIntegrand hn hε hεr
  unfold radKernelProfile
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable s (ε / 2)) (hcont.intervalIntegrable (ε / 2) r), mul_add]
  have hpiece : ∫ t in s..(ε / 2), radKernelIntegrand n ε r t =
      ((ε⁻¹ ^ n - r⁻¹ ^ n) / (2 * (n : ℝ))) * ((ε / 2) ^ 2 - s ^ 2) := by
    have hcongr : ∀ t ∈ uIcc s (ε / 2), radKernelIntegrand n ε r t =
        ((ε⁻¹ ^ n - r⁻¹ ^ n) / (n : ℝ)) * t := fun t ht => by
      have ht_mem := Set.uIcc_of_le hs ▸ ht
      rcases eq_or_lt_of_le (hs0.trans ht_mem.1) with rfl | htpos
      · simp [radKernelIntegrand]
      · simp only [radKernelIntegrand, not_le.mpr htpos, ↓reduceIte]
        rw [radFlux_of_le_half hn hε hεr htpos.le ht_mem.2]
        have hpow : t ^ (1 - (n : ℤ)) * t ^ n = t := by
          rw [← zpow_natCast t n, ← zpow_add₀ htpos.ne']
          have : (1 - (n : ℤ)) + (n : ℤ) = 1 := by ring
          rw [this, zpow_one]
        calc t ^ (1 - (n : ℤ)) * ((ε⁻¹ ^ n - r⁻¹ ^ n) * t ^ n / (n : ℝ))
            = (ε⁻¹ ^ n - r⁻¹ ^ n) / (n : ℝ) * (t ^ (1 - (n : ℤ)) * t ^ n) := by ring
          _ = (ε⁻¹ ^ n - r⁻¹ ^ n) / (n : ℝ) * t := by rw [hpow]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [hpiece]; ring

lemma laplacian_radial_at_ne {P : ℝ → ℝ} {x₀ y : Space n} (hne : y ≠ x₀)
    (hP : ContDiffOn ℝ 2 P (Ioi 0)) :
    ContDiffAt ℝ 2 (fun z => P ‖z - x₀‖) y ∧
    laplacian (fun z => P ‖z - x₀‖) y =
      deriv (deriv P) ‖y - x₀‖ + ((n : ℝ) - 1) / ‖y - x₀‖ * deriv P ‖y - x₀‖ := by
  have hsub_ne : y - x₀ ≠ 0 := sub_ne_zero.mpr hne
  have hs_pos : 0 < ‖y - x₀‖ := norm_pos_iff.mpr hsub_ne
  have hP_at : ContDiffAt ℝ 2 P ‖y - x₀‖ := hP.contDiffAt (isOpen_Ioi.mem_nhds hs_pos)
  have hnorm_cd : ContDiffAt ℝ 2 (fun z : Space n => ‖z - x₀‖) y :=
    (contDiffAt_norm ℝ hsub_ne).comp y (contDiffAt_id.sub contDiffAt_const)
  have hcomp_cd : ContDiffAt ℝ 2 (fun z : Space n => P ‖z - x₀‖) y := hP_at.comp y hnorm_cd
  refine ⟨hcomp_cd, ?_⟩
  have hcd_norm : ∀ᶠ z in 𝓝 y, ∀ i : Fin n,
      coordDeriv i (fun w : Space n => ‖w - x₀‖) z = (z i - x₀ i) / ‖z - x₀‖ := by
    filter_upwards [isOpen_ne.mem_nhds hne] with z hz i
    have hzne : z - x₀ ≠ 0 := sub_ne_zero.mpr hz
    have hsub : HasFDerivAt (fun w : Space n => w - x₀) (ContinuousLinearMap.id ℝ (Space n)) z := by
      have h := (hasFDerivAt_id (𝕜 := ℝ) z).sub (hasFDerivAt_const x₀ z)
      rwa [sub_zero] at h
    have hsq_raw := hsub.inner ℝ hsub
    have heq_sq : (fun w : Space n => ‖w - x₀‖ ^ 2) = fun w => ⟪w - x₀, w - x₀⟫_ℝ :=
      funext fun w => (real_inner_self_eq_norm_sq _).symm
    rw [← heq_sq] at hsq_raw
    have hsqrt := Real.hasDerivAt_sqrt (sq_pos_of_pos (norm_pos_iff.mpr hzne)).ne'
    have hc := hsqrt.comp_hasFDerivAt z hsq_raw
    have hrew : (Real.sqrt ∘ fun w : Space n => ‖w - x₀‖ ^ 2) = fun w => ‖w - x₀‖ :=
      funext fun w => Real.sqrt_sq (norm_nonneg _)
    rw [hrew, Real.sqrt_sq (norm_nonneg _)] at hc
    unfold coordDeriv
    rw [hc.fderiv]
    simp [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, PiLp.sub_apply]
    field_simp [(norm_pos_iff.mpr hzne).ne']
    all_goals ring
  have hcd_comp : ∀ i : Fin n,
      coordDeriv i (fun w : Space n => P ‖w - x₀‖) =ᶠ[𝓝 y]
      fun z => deriv P ‖z - x₀‖ * ((z i - x₀ i) / ‖z - x₀‖) := by
    intro i
    filter_upwards [hcd_norm, isOpen_ne.mem_nhds hne] with z hzn hzne
    have hz_pos : 0 < ‖z - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzne)
    have hPz : DifferentiableAt ℝ P ‖z - x₀‖ :=
      (hP.contDiffAt (isOpen_Ioi.mem_nhds hz_pos)).differentiableAt (by decide)
    have hnd : DifferentiableAt ℝ (fun w : Space n => ‖w - x₀‖) z :=
      ((contDiffAt_norm ℝ (sub_ne_zero.mpr hzne) : ContDiffAt ℝ 1 _ _).comp z
        (contDiffAt_id.sub contDiffAt_const)).differentiableAt one_ne_zero
    rw [coordDeriv_comp_real (v := fun w => ‖w - x₀‖) hPz hnd i, hzn i]
  have hP'_cd : ContDiffOn ℝ 1 (deriv P) (Ioi 0) := hP.deriv_of_isOpen isOpen_Ioi (by decide)
  have hP'_diff : DifferentiableAt ℝ (deriv P) ‖y - x₀‖ :=
    (hP'_cd.contDiffAt (isOpen_Ioi.mem_nhds hs_pos)).differentiableAt one_ne_zero
  have hnorm_diff : DifferentiableAt ℝ (fun w : Space n => ‖w - x₀‖) y := hnorm_cd.differentiableAt (by decide)
  have hnorm_cd_y : ∀ i : Fin n, coordDeriv i (fun w : Space n => ‖w - x₀‖) y = (y i - x₀ i) / ‖y - x₀‖ :=
    hcd_norm.self_of_nhds
  have hterm : ∀ i : Fin n, coordDeriv i (coordDeriv i (fun w : Space n => P ‖w - x₀‖)) y =
      deriv (deriv P) ‖y - x₀‖ * (y i - x₀ i) ^ 2 / ‖y - x₀‖ ^ 2 +
      deriv P ‖y - x₀‖ * (1 / ‖y - x₀‖ - (y i - x₀ i) ^ 2 / ‖y - x₀‖ ^ 3) := by
    intro i
    have heq_f : fderiv ℝ (coordDeriv i (fun w : Space n => P ‖w - x₀‖)) y =
        fderiv ℝ (fun z => deriv P ‖z - x₀‖ * ((z i - x₀ i) / ‖z - x₀‖)) y := (hcd_comp i).fderiv_eq
    change fderiv ℝ (coordDeriv i (fun w => P ‖w - x₀‖)) y (EuclideanSpace.single i 1) = _
    rw [heq_f]
    have h1 : DifferentiableAt ℝ (fun z : Space n => deriv P ‖z - x₀‖) y :=
      show DifferentiableAt ℝ (deriv P ∘ fun w : Space n => ‖w - x₀‖) y from hP'_diff.comp y hnorm_diff
    have hnum_diff : DifferentiableAt ℝ (fun z : Space n => z i - x₀ i) y :=
      (EuclideanSpace.proj i : Space n →L[ℝ] ℝ).differentiableAt.sub (differentiableAt_const _)
    have h2 : DifferentiableAt ℝ (fun z : Space n => (z i - x₀ i) / ‖z - x₀‖) y := by
      have hdiv : (fun z : Space n => (z i - x₀ i) / ‖z - x₀‖) = fun z => (z i - x₀ i) * ‖z - x₀‖⁻¹ :=
        funext fun z => div_eq_mul_inv _ _
      rw [hdiv]
      exact hnum_diff.mul (hnorm_diff.fun_inv hs_pos.ne')
    have hcd1 : coordDeriv i (fun z : Space n => deriv P ‖z - x₀‖) y =
        deriv (deriv P) ‖y - x₀‖ * ((y i - x₀ i) / ‖y - x₀‖) := by
      rw [coordDeriv_comp_real (v := fun z => ‖z - x₀‖) hP'_diff hnorm_diff i, hnorm_cd_y i]
    have hcd_num : fderiv ℝ (fun z : Space n => z i - x₀ i) y (EuclideanSpace.single i 1) = 1 := by
      have hfd : HasFDerivAt (fun z : Space n => z i - x₀ i) (EuclideanSpace.proj i : Space n →L[ℝ] ℝ) y := by
        have h := (EuclideanSpace.proj i : Space n →L[ℝ] ℝ).hasFDerivAt.sub (hasFDerivAt_const (x₀ i) y)
        rwa [sub_zero] at h
      rw [hfd.fderiv]; simp
    have hcd2 : coordDeriv i (fun z : Space n => (z i - x₀ i) / ‖z - x₀‖) y =
        1 / ‖y - x₀‖ - (y i - x₀ i) ^ 2 / ‖y - x₀‖ ^ 3 := by
      have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(‖y - x₀‖ ^ 2)⁻¹) ‖y - x₀‖ :=
        hasDerivAt_inv hs_pos.ne'
      have hinv_c : DifferentiableAt ℝ (fun z : Space n => ‖z - x₀‖⁻¹) y :=
        hnorm_diff.fun_inv hs_pos.ne'
      have hdiv_eq : (fun z : Space n => (z i - x₀ i) / ‖z - x₀‖) = fun z => (z i - x₀ i) * ‖z - x₀‖⁻¹ := by
        ext z; rw [div_eq_mul_inv]
      rw [hdiv_eq, coordDeriv_mul hnum_diff hinv_c i,
        coordDeriv_comp_real (v := fun z => ‖z - x₀‖) hinv.differentiableAt hnorm_diff i,
        hinv.deriv, hnorm_cd_y i]
      show (fderiv ℝ (fun z : Space n => z i - x₀ i) y (EuclideanSpace.single i 1)) * ‖y - x₀‖⁻¹ + _ = _
      rw [hcd_num]
      field_simp [hs_pos.ne']
      all_goals ring
    show coordDeriv i (fun z => deriv P ‖z - x₀‖ * ((z i - x₀ i) / ‖z - x₀‖)) y = _
    rw [coordDeriv_mul h1 h2 i, hcd1, hcd2]
    field_simp [hs_pos.ne']
  unfold laplacian
  have hsum_sq : ∑ i : Fin n, (y i - x₀ i) ^ 2 = ‖y - x₀‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  have hS1 : ∑ i : Fin n, deriv (deriv P) ‖y - x₀‖ * (y i - x₀ i) ^ 2 / ‖y - x₀‖ ^ 2 =
      deriv (deriv P) ‖y - x₀‖ := by
    have : ∀ i : Fin n, deriv (deriv P) ‖y - x₀‖ * (y i - x₀ i) ^ 2 / ‖y - x₀‖ ^ 2 =
        (deriv (deriv P) ‖y - x₀‖ / ‖y - x₀‖ ^ 2) * (y i - x₀ i) ^ 2 := fun i => by ring
    simp_rw [this, ← Finset.mul_sum, hsum_sq]
    field_simp [hs_pos.ne']
  have hS2 : ∑ i : Fin n, deriv P ‖y - x₀‖ * (1 / ‖y - x₀‖ - (y i - x₀ i) ^ 2 / ‖y - x₀‖ ^ 3) =
      ((n : ℝ) - 1) / ‖y - x₀‖ * deriv P ‖y - x₀‖ := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ∀ i : Fin n, (y i - x₀ i) ^ 2 / ‖y - x₀‖ ^ 3 = (‖y - x₀‖ ^ 3)⁻¹ * (y i - x₀ i) ^ 2 := fun i => by ring
    simp_rw [this, ← Finset.mul_sum, hsum_sq]
    field_simp [hs_pos.ne']
  rw [hS1, hS2]

def radPotentialBound (n : ℕ) (r s : ℝ) : ℝ :=
  if n = 2 then Real.log (r / s) else s ^ (2 - (n : ℤ)) / ((n : ℝ) - 2)

lemma radKernel_props (hn : 2 ≤ n) {ε r : ℝ} (hε : 0 < ε) (hεr : ε < r) (x₀ : Space n) :
    let φ : Space n → ℝ := fun y => radKernelProfile n ε r ‖y - x₀‖
    ContDiff ℝ 2 φ ∧
    (∀ y, 0 ≤ φ y) ∧
    (∀ y, r ≤ ‖y - x₀‖ → φ y = 0) ∧
    (∀ y, 0 < ‖y - x₀‖ → ‖y - x₀‖ < r → φ y ≤ (radShellMass n / radMass n) * radPotentialBound n r ‖y - x₀‖) ∧
    (∀ y, -laplacian φ y =
      (radMass n * ε ^ n)⁻¹ * radBump (‖y - x₀‖ / ε) -
      (radMass n * r ^ n)⁻¹ * radBump (‖y - x₀‖ / r)) := by
  intro φ
  have hr : 0 < r := hε.trans hεr
  have hIpos : 0 < radMass n := radMass_pos n
  have hcont_int := continuous_radKernelIntegrand hn hε hεr

  have hQ_deriv : ∀ t : ℝ, HasDerivAt (radFlux n ε r)
      (t ^ (n - 1) * (ε⁻¹ ^ n * radBump (t / ε) - r⁻¹ ^ n * radBump (t / r))) t := fun t => by
    have hc : Continuous (fun u : ℝ => u ^ (n - 1) * (ε⁻¹ ^ n * radBump (u / ε) - r⁻¹ ^ n * radBump (u / r))) :=
      (continuous_pow _).mul ((continuous_const.mul (contDiff_radBump.continuous.comp (continuous_id.div_const ε))).sub
        (continuous_const.mul (contDiff_radBump.continuous.comp (continuous_id.div_const r))))
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hP_deriv : ∀ s : ℝ, 0 < s → HasDerivAt (radKernelProfile n ε r)
      (-(radMass n)⁻¹ * (s ^ (1 - (n : ℤ)) * radFlux n ε r s)) s := fun s hs => by
    have h := intervalIntegral.integral_hasDerivAt_left (hcont_int.intervalIntegrable s r)
      (hcont_int.stronglyMeasurableAtFilter _ _) hcont_int.continuousAt
    have hcm : HasDerivAt (radKernelProfile n ε r) ((radMass n)⁻¹ * -(radKernelIntegrand n ε r s)) s :=
      h.const_mul (radMass n)⁻¹
    simp only [radKernelIntegrand, not_le.mpr hs, ↓reduceIte] at hcm
    have hmul : (radMass n)⁻¹ * -(s ^ (1 - (n : ℤ)) * radFlux n ε r s) =
        -(radMass n)⁻¹ * (s ^ (1 - (n : ℤ)) * radFlux n ε r s) := by ring
    exact hmul ▸ hcm
  have hP_cd_pos : ContDiffOn ℝ 2 (radKernelProfile n ε r) (Ioi 0) := by
    have h2 : (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 := rfl
    rw [h2, contDiffOn_succ_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
    refine ⟨fun s hs => (hP_deriv s hs).differentiableAt.differentiableWithinAt, fun h => by simp at h, ?_⟩
    have heq : EqOn (derivWithin (radKernelProfile n ε r) (Ioi 0))
        (fun s => -(radMass n)⁻¹ * (s ^ (1 - (n : ℤ)) * radFlux n ε r s)) (Ioi 0) := by
      intro s hs
      rw [derivWithin_of_isOpen isOpen_Ioi hs, (hP_deriv s hs).deriv]
    refine ContDiffOn.congr ?_ heq
    have hQ_cd : ContDiff ℝ 1 (radFlux n ε r) := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun t => (hQ_deriv t).differentiableAt, ?_⟩
      have hdq : deriv (radFlux n ε r) = fun t => t ^ (n - 1) * (ε⁻¹ ^ n * radBump (t / ε) - r⁻¹ ^ n * radBump (t / r)) :=
        funext fun t => (hQ_deriv t).deriv
      rw [hdq]
      exact (continuous_pow _).mul ((continuous_const.mul (contDiff_radBump.continuous.comp (continuous_id.div_const ε))).sub
        (continuous_const.mul (contDiff_radBump.continuous.comp (continuous_id.div_const r))))
    have hzpow : ContDiffOn ℝ 1 (fun s : ℝ => s ^ (1 - (n : ℤ))) (Ioi 0) := by
      have heq_z : EqOn (fun s : ℝ => s ^ (1 - (n : ℤ))) (fun s : ℝ => (s ^ (n - 1))⁻¹) (Ioi 0) := by
        intro s _
        dsimp only
        rw [show (1 - (n : ℤ)) = -((n - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      have hpow : ContDiffOn ℝ 1 (fun s : ℝ => s ^ (n - 1)) (Ioi 0) :=
        (contDiffOn_id (𝕜 := ℝ) (E := ℝ)).pow (n - 1)
      exact (hpow.inv (fun s (hs : 0 < s) => pow_ne_zero _ hs.ne')).congr heq_z
    exact contDiffOn_const.mul (hzpow.mul hQ_cd.contDiffOn)
  have hP_ode : ∀ s : ℝ, 0 < s →
      deriv (deriv (radKernelProfile n ε r)) s + ((n : ℝ) - 1) / s * deriv (radKernelProfile n ε r) s =
      -((radMass n * ε ^ n)⁻¹ * radBump (s / ε) - (radMass n * r ^ n)⁻¹ * radBump (s / r)) := by
    intro s hs
    have hev : deriv (radKernelProfile n ε r) =ᶠ[𝓝 s]
        fun t => -(radMass n)⁻¹ * (t ^ (1 - (n : ℤ)) * radFlux n ε r t) := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
      exact (hP_deriv t ht).deriv
    have h1 : HasDerivAt (fun t : ℝ => t ^ (1 - (n : ℤ))) ((1 - (n : ℝ)) * s ^ (-(n : ℤ))) s := by
      have hz := hasDerivAt_zpow (1 - (n : ℤ)) s (Or.inl hs.ne')
      have he1 : ((1 - (n : ℤ) : ℤ) : ℝ) = 1 - (n : ℝ) := by push_cast; ring
      have he2 : (1 - (n : ℤ)) - 1 = -(n : ℤ) := by ring
      rwa [he1, he2] at hz
    have h2 : HasDerivAt (fun t : ℝ => -(radMass n)⁻¹ * (t ^ (1 - (n : ℤ)) * radFlux n ε r t))
        (-(radMass n)⁻¹ * (((1 - (n : ℝ)) * s ^ (-(n : ℤ))) * radFlux n ε r s +
          s ^ (1 - (n : ℤ)) * (s ^ (n - 1) * (ε⁻¹ ^ n * radBump (s / ε) - r⁻¹ ^ n * radBump (s / r))))) s :=
      (h1.mul (hQ_deriv s)).const_mul (-(radMass n)⁻¹)
    have hd2 : deriv (deriv (radKernelProfile n ε r)) s =
        -(radMass n)⁻¹ * (((1 - (n : ℝ)) * s ^ (-(n : ℤ))) * radFlux n ε r s +
          s ^ (1 - (n : ℤ)) * (s ^ (n - 1) * (ε⁻¹ ^ n * radBump (s / ε) - r⁻¹ ^ n * radBump (s / r)))) := by
      rw [hev.deriv_eq, h2.deriv]
    rw [hd2, (hP_deriv s hs).deriv]
    have hp1 : s ^ (1 - (n : ℤ)) * s ^ (n - 1) = 1 := by
      rw [← zpow_natCast s (n - 1), ← zpow_add₀ hs.ne']
      have : (1 - (n : ℤ)) + ((n - 1 : ℕ) : ℤ) = 0 := by omega
      rw [this, zpow_zero]
    have hp2 : s ^ (1 - (n : ℤ)) / s = s ^ (-(n : ℤ)) := by
      rw [div_eq_mul_inv, ← zpow_neg_one s, ← zpow_add₀ hs.ne']
      congr 1; ring
    have hre1 : (radMass n)⁻¹ * ε⁻¹ ^ n = (radMass n * ε ^ n)⁻¹ := by rw [mul_inv, inv_pow]
    have hre2 : (radMass n)⁻¹ * r⁻¹ ^ n = (radMass n * r ^ n)⁻¹ := by rw [mul_inv, inv_pow]
    calc -(radMass n)⁻¹ * (((1 - (n : ℝ)) * s ^ (-(n : ℤ))) * radFlux n ε r s +
            s ^ (1 - (n : ℤ)) * (s ^ (n - 1) * (ε⁻¹ ^ n * radBump (s / ε) - r⁻¹ ^ n * radBump (s / r)))) +
          ((n : ℝ) - 1) / s * (-(radMass n)⁻¹ * (s ^ (1 - (n : ℤ)) * radFlux n ε r s))
        = -(radMass n)⁻¹ * ((1 - (n : ℝ)) * s ^ (-(n : ℤ)) * radFlux n ε r s +
            (s ^ (1 - (n : ℤ)) * s ^ (n - 1)) * (ε⁻¹ ^ n * radBump (s / ε) - r⁻¹ ^ n * radBump (s / r))) -
          (radMass n)⁻¹ * (((n : ℝ) - 1) * (s ^ (1 - (n : ℤ)) / s) * radFlux n ε r s) := by ring
      _ = -(radMass n)⁻¹ * (ε⁻¹ ^ n * radBump (s / ε) - r⁻¹ ^ n * radBump (s / r)) := by
          rw [hp1, hp2, one_mul]; ring
      _ = -((radMass n * ε ^ n)⁻¹ * radBump (s / ε) - (radMass n * r ^ n)⁻¹ * radBump (s / r)) := by
          rw [← hre1, ← hre2]; ring

  let c_q : ℝ := (radMass n)⁻¹ * ((ε⁻¹ ^ n - r⁻¹ ^ n) / (2 * (n : ℝ)))
  let poly : Space n → ℝ := fun y =>
    radKernelProfile n ε r (ε / 2) + c_q * ((ε / 2) ^ 2 - ‖y - x₀‖ ^ 2)
  have hpoly_cd : ContDiff ℝ 2 poly := by
    have hnsq : ContDiff ℝ 2 (fun y : Space n => ‖y - x₀‖ ^ 2) := by
      have heq : (fun y : Space n => ‖y - x₀‖ ^ 2) = fun y => ⟪y - x₀, y - x₀⟫_ℝ :=
        funext fun y => (real_inner_self_eq_norm_sq _).symm
      rw [heq]; exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
    exact contDiff_const.add (contDiff_const.mul (contDiff_const.sub hnsq))
  have hφ_eq_poly : ∀ᶠ y in 𝓝 x₀, φ y = poly y := by
    filter_upwards [Metric.ball_mem_nhds x₀ (half_pos hε)] with y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    exact radKernelProfile_of_le_half hn hε hεr (norm_nonneg _) hy.le
  have hφ_cd : ContDiff ℝ 2 φ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y = x₀
    · subst hy
      exact hpoly_cd.contDiffAt.congr_of_eventuallyEq hφ_eq_poly
    · exact (laplacian_radial_at_ne hy hP_cd_pos).1
  refine ⟨hφ_cd, ?_, ?_, ?_, ?_⟩
  · intro y
    by_cases hy : r ≤ ‖y - x₀‖
    · rw [show φ y = 0 from radKernelProfile_of_ge hn hε hεr hy]
    · push Not at hy
      unfold φ radKernelProfile
      apply mul_nonneg (inv_nonneg.mpr hIpos.le)
      refine intervalIntegral.integral_nonneg hy.le fun t ht => ?_
      dsimp [radKernelIntegrand]
      split_ifs with hle
      · exact le_rfl
      · push Not at hle
        exact mul_nonneg (zpow_nonneg hle.le _) (radFlux_bounds hn hε hεr hle.le).1
  · intro y hy
    exact radKernelProfile_of_ge hn hε hεr hy
  · intro y hy0 hyr
    unfold φ radKernelProfile
    have hle : ∫ t in ‖y - x₀‖..r, radKernelIntegrand n ε r t ≤
        ∫ t in ‖y - x₀‖..r, radShellMass n * t ^ (1 - (n : ℤ)) := by
      have hcont_r : ContinuousOn (fun t : ℝ => radShellMass n * t ^ (1 - (n : ℤ))) (uIcc ‖y - x₀‖ r) :=
        continuousOn_const.mul (ContinuousOn.zpow₀ continuousOn_id _ fun t ht =>
          Or.inl (ne_of_gt (lt_of_lt_of_le hy0 (Set.uIcc_of_le hyr.le ▸ ht).1)))
      refine intervalIntegral.integral_mono_on hyr.le (hcont_int.intervalIntegrable _ _)
        (hcont_r.intervalIntegrable) fun t ht => ?_
      have htpos : 0 < t := lt_of_lt_of_le hy0 ht.1
      simp only [radKernelIntegrand, not_le.mpr htpos, ↓reduceIte]
      rw [mul_comm (radShellMass n)]
      exact mul_le_mul_of_nonneg_left (radFlux_bounds hn hε hεr htpos.le).2 (zpow_nonneg htpos.le _)
    rw [intervalIntegral.integral_const_mul] at hle
    have hint_pow : ∫ t in ‖y - x₀‖..r, t ^ (1 - (n : ℤ)) ≤ radPotentialBound n r ‖y - x₀‖ := by
      by_cases hn2 : n = 2
      · subst hn2
        have h1 : ∀ t ∈ uIcc ‖y - x₀‖ r, t ^ (1 - ((2 : ℕ) : ℤ)) = t⁻¹ := fun t _ => by
          have : (1 - ((2 : ℕ) : ℤ)) = -1 := by norm_num
          rw [this, zpow_neg_one]
        rw [intervalIntegral.integral_congr h1, integral_inv_of_pos hy0 hr]
        simp [radPotentialBound]
      · have hne : (1 - (n : ℤ)) ≠ -1 := by omega
        have hint := integral_zpow (a := ‖y - x₀‖) (b := r) (n := 1 - (n : ℤ))
          (Or.inr ⟨hne, fun h0 => by linarith [(Set.uIcc_of_le hyr.le ▸ h0).1]⟩)
        rw [hint]
        simp only [radPotentialBound, hn2, ↓reduceIte]
        have he1 : (1 - (n : ℤ)) + 1 = 2 - (n : ℤ) := by ring
        have he2 : ((1 - (n : ℤ) : ℤ) : ℝ) + 1 = -((n : ℝ) - 2) := by push_cast; ring
        rw [he1, he2]
        have hn2' : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
        have hr_nn : 0 ≤ r ^ (2 - (n : ℤ)) := zpow_nonneg hr.le _
        have hrew : (r ^ (2 - (n : ℤ)) - ‖y - x₀‖ ^ (2 - (n : ℤ))) / -((n : ℝ) - 2) =
            ‖y - x₀‖ ^ (2 - (n : ℤ)) / ((n : ℝ) - 2) - r ^ (2 - (n : ℤ)) / ((n : ℝ) - 2) := by
          field_simp [(by linarith : (n : ℝ) - 2 ≠ 0)]; ring
        rw [hrew]
        linarith [div_nonneg hr_nn (by linarith : 0 ≤ (n : ℝ) - 2)]
    have hmul := mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_left hint_pow (radShellMass_pos hn).le))
      (inv_nonneg.mpr hIpos.le)
    calc (radMass n)⁻¹ * ∫ t in ‖y - x₀‖..r, radKernelIntegrand n ε r t
        ≤ (radMass n)⁻¹ * (radShellMass n * radPotentialBound n r ‖y - x₀‖) := hmul
      _ = (radShellMass n / radMass n) * radPotentialBound n r ‖y - x₀‖ := by ring
  · intro y
    by_cases hy : y = x₀
    · subst hy
      have hlap_eq : laplacian φ y = laplacian poly y := by
        have hcd_eq : ∀ i : Fin n, coordDeriv i φ =ᶠ[𝓝 y] coordDeriv i poly := fun i => by
          filter_upwards [hφ_eq_poly.eventually_nhds] with z hz
          show fderiv ℝ φ z (EuclideanSpace.single i 1) = fderiv ℝ poly z (EuclideanSpace.single i 1)
          rw [Filter.EventuallyEq.fderiv_eq hz]
        unfold laplacian
        refine Finset.sum_congr rfl fun i _ => ?_
        show fderiv ℝ (coordDeriv i φ) y (EuclideanSpace.single i 1) =
          fderiv ℝ (coordDeriv i poly) y (EuclideanSpace.single i 1)
        rw [Filter.EventuallyEq.fderiv_eq (hcd_eq i)]
      rw [hlap_eq]
      have hlap_nsq : laplacian (fun z : Space n => ‖z - y‖ ^ 2) y = 2 * (n : ℝ) := by
        have hcd : ∀ i : Fin n, coordDeriv i (fun z : Space n => ‖z - y‖ ^ 2) = fun z => 2 * (z i - y i) := by
          intro i; ext z; unfold coordDeriv
          have hsub_fd : HasFDerivAt (fun w : Space n => w - y) (ContinuousLinearMap.id ℝ (Space n)) z := by
            have h := (hasFDerivAt_id (𝕜 := ℝ) z).sub (hasFDerivAt_const y z)
            rw [sub_zero] at h
            exact h
          have h1 := hsub_fd.inner ℝ hsub_fd
          have hsq : (fun w : Space n => ‖w - y‖ ^ 2) = fun w => ⟪w - y, w - y⟫_ℝ :=
            funext fun w => (real_inner_self_eq_norm_sq _).symm
          rw [hsq, h1.fderiv]
          simp [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, two_mul, PiLp.sub_apply]
        unfold laplacian
        have hsum : ∀ i : Fin n, coordDeriv i (coordDeriv i (fun z : Space n => ‖z - y‖ ^ 2)) y = 2 := by
          intro i; rw [hcd i]; unfold coordDeriv
          have hfd : HasFDerivAt (fun z : Space n => (2 : ℝ) * (z i - y i))
              ((2 : ℝ) • (EuclideanSpace.proj i : Space n →L[ℝ] ℝ)) y := by
            have h := ((EuclideanSpace.proj i : Space n →L[ℝ] ℝ).hasFDerivAt.sub (hasFDerivAt_const (y i) y)).const_mul (2 : ℝ)
            rwa [sub_zero] at h
          rw [hfd.fderiv]; simp
        simp [hsum, mul_comm]
      have hnsq_cd : ContDiff ℝ 2 (fun z : Space n => ‖z - y‖ ^ 2) := by
        have heq : (fun z : Space n => ‖z - y‖ ^ 2) = fun z => ⟪z - y, z - y⟫_ℝ :=
          funext fun z => (real_inner_self_eq_norm_sq _).symm
        rw [heq]; exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
      dsimp only [poly]
      rw [laplacian_add contDiff_const (contDiff_const.mul (contDiff_const.sub hnsq_cd)),
        laplacian_const, zero_add, laplacian_const_mul (contDiff_const.sub hnsq_cd),
        laplacian_sub contDiff_const hnsq_cd, laplacian_const, zero_sub, hlap_nsq]
      simp only [sub_self, norm_zero, zero_div, radBump_of_le_half (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_one]
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hre1 : (radMass n)⁻¹ * ε⁻¹ ^ n = (radMass n * ε ^ n)⁻¹ := by rw [mul_inv, inv_pow]
      have hre2 : (radMass n)⁻¹ * r⁻¹ ^ n = (radMass n * r ^ n)⁻¹ := by rw [mul_inv, inv_pow]
      dsimp only [c_q]
      rw [← hre1, ← hre2]
      field_simp [hn0]
    · have hrad := (laplacian_radial_at_ne hy hP_cd_pos).2
      have hode := hP_ode ‖y - x₀‖ (norm_pos_iff.mpr (sub_ne_zero.mpr hy))
      linarith

lemma ball_diff_singleton_subset_dyadic (x₀ : Space n) {r : ℝ} (hr : 0 < r) :
    Metric.ball x₀ r \ {x₀} ⊆ ⋃ k : ℕ,
      Metric.ball x₀ ((2 : ℝ)⁻¹ ^ k * r) \ Metric.ball x₀ ((2 : ℝ)⁻¹ ^ (k + 1) * r) := by
  intro y ⟨hy_ball, hy_ne⟩
  have hy_pos : 0 < dist y x₀ := dist_pos.mpr hy_ne
  have hy_lt : dist y x₀ < r := Metric.mem_ball.mp hy_ball
  have hex : ∃ k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * r ≤ dist y x₀ := by
    have ht : Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 1) * r) atTop (𝓝 (0 * r)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)).mul_const r
    rw [zero_mul] at ht
    obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hy_pos)).exists
    exact ⟨k, hk.le⟩
  classical
  let k := Nat.find hex
  have hk_ge : (2 : ℝ)⁻¹ ^ (k + 1) * r ≤ dist y x₀ := Nat.find_spec hex
  have hk_lt : dist y x₀ < (2 : ℝ)⁻¹ ^ k * r := by
    cases hk0 : k with
    | zero => simpa using hy_lt
    | succ m =>
      have hnot := Nat.find_min hex (show m < k by omega)
      exact lt_of_not_ge hnot
  exact mem_iUnion.mpr ⟨k, Metric.mem_ball.mpr hk_lt, fun h => not_le_of_gt (Metric.mem_ball.mp h) hk_ge⟩

lemma volume_ball_scale (hn : 2 ≤ n) (x₀ : Space n) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x₀ r) = ENNReal.ofReal (r ^ n) * volume (Metric.ball (0 : Space n) 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h1 := Measure.addHaar_ball (μ := (volume : Measure (Space n))) (x := x₀) (r := r) hr
  have hfin : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
  rw [hfin] at h1
  rw [h1, ENNReal.ofReal_pow hr]

lemma integral_rpow_ball_le (hn : 3 ≤ n) (x₀ : Space n) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y : Space n => ‖y - x₀‖ ^ (2 - (n : ℤ))) (Metric.ball x₀ r) volume ∧
    ∫ y in Metric.ball x₀ r, ‖y - x₀‖ ^ (2 - (n : ℤ)) ≤
      (2 : ℝ) ^ (n - 2) * (4 / 3) * (volume (Metric.ball (0 : Space n) 1)).toReal * r ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let V₁ := volume (Metric.ball (0 : Space n) 1)
  have hV₁_lt : V₁ < ⊤ := MeasureTheory.measure_ball_lt_top
  have hS_bound : ∀ k : ℕ,
      ∫⁻ y in Metric.ball x₀ ((2 : ℝ)⁻¹ ^ k * r) \ Metric.ball x₀ ((2 : ℝ)⁻¹ ^ (k + 1) * r),
        ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (n - 2) * r ^ 2 * (1 / 4 : ℝ) ^ k) * V₁ := by
    intro k
    let S := Metric.ball x₀ ((2 : ℝ)⁻¹ ^ k * r) \ Metric.ball x₀ ((2 : ℝ)⁻¹ ^ (k + 1) * r)
    have hpt : ∀ y ∈ S, ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ))) ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((k + 1) * (n - 2)) * r ^ (2 - (n : ℤ))) := by
      intro y ⟨_, hge⟩
      have hge' : (2 : ℝ)⁻¹ ^ (k + 1) * r ≤ ‖y - x₀‖ := by
        rw [← dist_eq_norm]; exact le_of_not_gt (fun h => hge (Metric.mem_ball.mpr h))
      apply ENNReal.ofReal_le_ofReal
      have hpos_l : 0 < (2 : ℝ)⁻¹ ^ (k + 1) * r := by positivity
      have hpos_y : 0 < ‖y - x₀‖ := hpos_l.trans_le hge'
      have hexp : 2 - (n : ℤ) = -((n - 2 : ℕ) : ℤ) := by omega
      rw [hexp, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      have hpow_le : ((2 : ℝ)⁻¹ ^ (k + 1) * r) ^ (n - 2) ≤ ‖y - x₀‖ ^ (n - 2) :=
        pow_le_pow_left₀ hpos_l.le hge' _
      have hinv := inv_anti₀ (by positivity) hpow_le
      refine hinv.trans_eq ?_
      rw [mul_pow, mul_inv, ← pow_mul, inv_pow, inv_inv, mul_comm]
    calc ∫⁻ y in S, ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ)))
        ≤ ∫⁻ _ in S, ENNReal.ofReal ((2 : ℝ) ^ ((k + 1) * (n - 2)) * r ^ (2 - (n : ℤ))) :=
          setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall hpt)
      _ = ENNReal.ofReal ((2 : ℝ) ^ ((k + 1) * (n - 2)) * r ^ (2 - (n : ℤ))) * volume S := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((k + 1) * (n - 2)) * r ^ (2 - (n : ℤ))) *
          volume (Metric.ball x₀ ((2 : ℝ)⁻¹ ^ k * r)) := by
          gcongr; exact sdiff_subset
      _ = ENNReal.ofReal ((2 : ℝ) ^ (n - 2) * r ^ 2 * (1 / 4 : ℝ) ^ k) * V₁ := by
          rw [volume_ball_scale (by omega) x₀ (by positivity), ← mul_assoc,
            ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (zpow_nonneg hr.le _))]
          change ENNReal.ofReal _ * V₁ = ENNReal.ofReal _ * V₁
          congr 1; congr 1
          have hpow_r : r ^ (2 - (n : ℤ)) * r ^ n = r ^ 2 := by
            have h1 : r ^ n = r ^ (n : ℤ) := (zpow_natCast r n).symm
            rw [h1, ← zpow_add₀ hr.ne']
            have h2 : (2 - (n : ℤ)) + (n : ℤ) = (2 : ℕ) := by push_cast; ring
            rw [h2, zpow_natCast]
          have hpow_2 : (2 : ℝ) ^ ((k + 1) * (n - 2)) * (2 : ℝ)⁻¹ ^ (k * n) =
              (2 : ℝ) ^ (n - 2) * (1 / 4 : ℝ) ^ k := by
            have h1 : (2 : ℝ) ^ ((k + 1) * (n - 2)) = (2 : ℝ) ^ (n - 2) * (2 : ℝ) ^ (k * (n - 2)) := by
              rw [← pow_add]; congr 1; ring
            have h2 : (2 : ℝ)⁻¹ ^ (k * n) = ((2 : ℝ) ^ (k * (n - 2)))⁻¹ * ((2 : ℝ) ^ (2 * k))⁻¹ := by
              rw [inv_pow, ← mul_inv, ← pow_add]; congr 2
              have hkn : k * (n - 2) + 2 * k = k * n := by
                rw [Nat.mul_sub_left_distrib, Nat.mul_comm 2 k, Nat.sub_add_cancel (Nat.mul_le_mul_left k (by omega))]
              exact hkn.symm
            have h3 : ((2 : ℝ) ^ (2 * k))⁻¹ = (1 / 4 : ℝ) ^ k := by
              rw [pow_mul, ← inv_pow]; norm_num
            rw [h1, h2, h3]
            have hne : (2 : ℝ) ^ (k * (n - 2)) ≠ 0 := by positivity
            field_simp [hne]
          rw [mul_pow, ← pow_mul]
          calc (2 : ℝ) ^ ((k + 1) * (n - 2)) * r ^ (2 - (n : ℤ)) * ((2 : ℝ)⁻¹ ^ (k * n) * r ^ n)
              = ((2 : ℝ) ^ ((k + 1) * (n - 2)) * (2 : ℝ)⁻¹ ^ (k * n)) * (r ^ (2 - (n : ℤ)) * r ^ n) := by ring
            _ = (2 : ℝ) ^ (n - 2) * r ^ 2 * (1 / 4 : ℝ) ^ k := by rw [hpow_2, hpow_r]; ring
  have hlt_lintegral : ∫⁻ y in Metric.ball x₀ r, ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (n - 2) * (4 / 3) * r ^ 2) * V₁ := by
    have hdiff_le : ∫⁻ y in Metric.ball x₀ r, ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ))) ≤
        ∫⁻ y in Metric.ball x₀ r \ {x₀}, ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ))) := by
      have hsub : Metric.ball x₀ r ⊆ (Metric.ball x₀ r \ {x₀}) ∪ {x₀} := fun y hy => by
        by_cases h : y = x₀
        · exact Or.inr h
        · exact Or.inl ⟨hy, h⟩
      calc ∫⁻ y in Metric.ball x₀ r, ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ)))
          ≤ ∫⁻ y in (Metric.ball x₀ r \ {x₀}) ∪ {x₀}, ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ))) :=
            lintegral_mono_set hsub
        _ ≤ (∫⁻ y in Metric.ball x₀ r \ {x₀}, ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ)))) +
            (∫⁻ y in ({x₀} : Set (Space n)), ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ)))) := lintegral_union_le _ _ _
        _ = ∫⁻ y in Metric.ball x₀ r \ {x₀}, ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ))) := by
            rw [setLIntegral_measure_zero _ _ (measure_singleton x₀), add_zero]
    refine hdiff_le.trans ?_
    calc ∫⁻ y in Metric.ball x₀ r \ {x₀}, ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ)))
        ≤ ∫⁻ y in ⋃ k : ℕ, Metric.ball x₀ ((2 : ℝ)⁻¹ ^ k * r) \ Metric.ball x₀ ((2 : ℝ)⁻¹ ^ (k + 1) * r),
            ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ))) :=
          lintegral_mono_set (ball_diff_singleton_subset_dyadic x₀ hr)
      _ ≤ ∑' k : ℕ, ∫⁻ y in Metric.ball x₀ ((2 : ℝ)⁻¹ ^ k * r) \ Metric.ball x₀ ((2 : ℝ)⁻¹ ^ (k + 1) * r),
            ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ))) := lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (n - 2) * r ^ 2 * (1 / 4 : ℝ) ^ k) * V₁ := ENNReal.tsum_le_tsum hS_bound
      _ = (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (n - 2) * r ^ 2 * (1 / 4 : ℝ) ^ k)) * V₁ := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal ((2 : ℝ) ^ (n - 2) * (4 / 3) * r ^ 2) * V₁ := by
          congr 1
          have hsum : HasSum (fun k : ℕ => (2 : ℝ) ^ (n - 2) * r ^ 2 * (1 / 4 : ℝ) ^ k)
              ((2 : ℝ) ^ (n - 2) * r ^ 2 * (1 - (1 / 4 : ℝ))⁻¹) :=
            (hasSum_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum.summable, hsum.tsum_eq]
          congr 1; ring
  have hmeas : AEStronglyMeasurable (fun y : Space n => ‖y - x₀‖ ^ (2 - (n : ℤ))) (volume.restrict (Metric.ball x₀ r)) := by
    have heq : (fun y : Space n => ‖y - x₀‖ ^ (2 - (n : ℤ))) = fun y => (‖y - x₀‖ ^ (n - 2))⁻¹ := by
      ext y
      have hexp : 2 - (n : ℤ) = -((n - 2 : ℕ) : ℤ) := by omega
      rw [hexp, zpow_neg, zpow_natCast]
    rw [heq]
    exact (((continuous_norm.comp (continuous_id.sub continuous_const)).measurable.pow_const (n - 2)).inv).aestronglyMeasurable
  have hint : IntegrableOn (fun y : Space n => ‖y - x₀‖ ^ (2 - (n : ℤ))) (Metric.ball x₀ r) volume := by
    refine ⟨hmeas, ?_⟩
    unfold HasFiniteIntegral
    have hnorm : ∫⁻ y in Metric.ball x₀ r, ‖‖y - x₀‖ ^ (2 - (n : ℤ))‖ₑ =
        ∫⁻ y in Metric.ball x₀ r, ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ))) :=
      lintegral_congr fun y => by rw [Real.enorm_eq_ofReal (zpow_nonneg (norm_nonneg _) _)]
    rw [hnorm]
    exact hlt_lintegral.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV₁_lt)
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => zpow_nonneg (norm_nonneg _) _) hmeas]
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV₁_lt.ne) hlt_lintegral
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
  calc (∫⁻ y in Metric.ball x₀ r, ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ)))).toReal
      ≤ (2 : ℝ) ^ (n - 2) * (4 / 3) * r ^ 2 * V₁.toReal := htr
    _ = (2 : ℝ) ^ (n - 2) * (4 / 3) * V₁.toReal * r ^ 2 := by ring

lemma integral_log_ball_le (x₀ : Space 2) {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) :
    IntegrableOn (fun y : Space 2 => Real.log (s / ‖y - x₀‖)) (Metric.ball x₀ t) volume ∧
    ∫ y in Metric.ball x₀ t, Real.log (s / ‖y - x₀‖) ≤
      (4 / 3 * Real.log (s / t) + 4 * Real.log 2) * (volume (Metric.ball (0 : Space 2) 1)).toReal * t ^ 2 := by
  let V₁ := volume (Metric.ball (0 : Space 2) 1)
  have hV₁_lt : V₁ < ⊤ := MeasureTheory.measure_ball_lt_top
  have hlog_st_nn : 0 ≤ Real.log (s / t) := Real.log_nonneg ((one_le_div ht).mpr hts)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hS_bound : ∀ k : ℕ,
      ∫⁻ y in Metric.ball x₀ ((2 : ℝ)⁻¹ ^ k * t) \ Metric.ball x₀ ((2 : ℝ)⁻¹ ^ (k + 1) * t),
        ENNReal.ofReal (Real.log (s / ‖y - x₀‖)) ≤
      ENNReal.ofReal ((Real.log (s / t) * (1 / 4 : ℝ) ^ k + 2 * Real.log 2 * (1 / 2 : ℝ) ^ k) * t ^ 2) * V₁ := by
    intro k
    let S := Metric.ball x₀ ((2 : ℝ)⁻¹ ^ k * t) \ Metric.ball x₀ ((2 : ℝ)⁻¹ ^ (k + 1) * t)
    have hpt : ∀ y ∈ S, ENNReal.ofReal (Real.log (s / ‖y - x₀‖)) ≤
        ENNReal.ofReal (Real.log (s / t) + ((k : ℝ) + 1) * Real.log 2) := by
      intro y ⟨_, hge⟩
      have hge' : (2 : ℝ)⁻¹ ^ (k + 1) * t ≤ ‖y - x₀‖ := by
        rw [← dist_eq_norm]; exact le_of_not_gt (fun h => hge (Metric.mem_ball.mpr h))
      apply ENNReal.ofReal_le_ofReal
      have hpos_l : 0 < (2 : ℝ)⁻¹ ^ (k + 1) * t := by positivity
      have hs_pos : 0 < s := ht.trans_le hts
      have hdiv_le : s / ‖y - x₀‖ ≤ (s / t) * (2 : ℝ) ^ (k + 1) := by
        calc s / ‖y - x₀‖ ≤ s / ((2 : ℝ)⁻¹ ^ (k + 1) * t) := div_le_div_of_nonneg_left hs_pos.le hpos_l hge'
          _ = (s / t) * (2 : ℝ) ^ (k + 1) := by rw [inv_pow]; field_simp [ht.ne']
      calc Real.log (s / ‖y - x₀‖)
          ≤ Real.log ((s / t) * (2 : ℝ) ^ (k + 1)) := Real.log_le_log (div_pos hs_pos (hpos_l.trans_le hge')) hdiv_le
        _ = Real.log (s / t) + Real.log ((2 : ℝ) ^ (k + 1)) := Real.log_mul (div_pos hs_pos ht).ne' (by positivity)
        _ = Real.log (s / t) + ((k : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
    have hk_le : ((k : ℝ) + 1) * (1 / 4 : ℝ) ^ k ≤ 2 * (1 / 2 : ℝ) ^ k := by
      have h2k : (k : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ k := by
        have hnat : ∀ j : ℕ, j + 1 ≤ 2 * 2 ^ j := by
          intro j
          induction j with
          | zero => norm_num
          | succ m ih =>
            have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
            calc m + 1 + 1 ≤ 2 * 2 ^ m + 1 := Nat.add_le_add_right ih 1
              _ ≤ 2 * 2 ^ m + 2 * 2 ^ m := Nat.add_le_add_left (by omega) _
              _ = 2 * 2 ^ (m + 1) := by ring
        exact_mod_cast hnat k
      calc ((k : ℝ) + 1) * (1 / 4 : ℝ) ^ k
          ≤ (2 * (2 : ℝ) ^ k) * (1 / 4 : ℝ) ^ k := mul_le_mul_of_nonneg_right h2k (by positivity)
        _ = 2 * ((2 : ℝ) * (1 / 4 : ℝ)) ^ k := by rw [mul_pow]; ring
        _ = 2 * (1 / 2 : ℝ) ^ k := by norm_num
    calc ∫⁻ y in S, ENNReal.ofReal (Real.log (s / ‖y - x₀‖))
        ≤ ENNReal.ofReal (Real.log (s / t) + ((k : ℝ) + 1) * Real.log 2) * volume S := by
          rw [← setLIntegral_const]
          exact setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall hpt)
      _ ≤ ENNReal.ofReal (Real.log (s / t) + ((k : ℝ) + 1) * Real.log 2) *
          volume (Metric.ball x₀ ((2 : ℝ)⁻¹ ^ k * t)) := by
          gcongr; exact sdiff_subset
      _ ≤ ENNReal.ofReal ((Real.log (s / t) * (1 / 4 : ℝ) ^ k + 2 * Real.log 2 * (1 / 2 : ℝ) ^ k) * t ^ 2) * V₁ := by
          rw [volume_ball_scale (by omega) x₀ (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          change ENNReal.ofReal _ * V₁ ≤ ENNReal.ofReal _ * V₁
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          have hpow4 : ((2 : ℝ)⁻¹ ^ k * t) ^ 2 = (1 / 4 : ℝ) ^ k * t ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
          rw [hpow4]
          have hmul_k := mul_le_mul_of_nonneg_right hk_le hlog2_nn
          nlinarith [sq_nonneg t]
  have hlt_lintegral : ∫⁻ y in Metric.ball x₀ t, ENNReal.ofReal (Real.log (s / ‖y - x₀‖)) ≤
      ENNReal.ofReal ((4 / 3 * Real.log (s / t) + 4 * Real.log 2) * t ^ 2) * V₁ := by
    have hdiff_le : ∫⁻ y in Metric.ball x₀ t, ENNReal.ofReal (Real.log (s / ‖y - x₀‖)) ≤
        ∫⁻ y in Metric.ball x₀ t \ {x₀}, ENNReal.ofReal (Real.log (s / ‖y - x₀‖)) := by
      have hsub : Metric.ball x₀ t ⊆ (Metric.ball x₀ t \ {x₀}) ∪ {x₀} := fun y hy => by
        by_cases h : y = x₀
        · exact Or.inr h
        · exact Or.inl ⟨hy, h⟩
      calc ∫⁻ y in Metric.ball x₀ t, ENNReal.ofReal (Real.log (s / ‖y - x₀‖))
          ≤ ∫⁻ y in (Metric.ball x₀ t \ {x₀}) ∪ {x₀}, ENNReal.ofReal (Real.log (s / ‖y - x₀‖)) :=
            lintegral_mono_set hsub
        _ ≤ (∫⁻ y in Metric.ball x₀ t \ {x₀}, ENNReal.ofReal (Real.log (s / ‖y - x₀‖))) +
            (∫⁻ y in ({x₀} : Set (Space 2)), ENNReal.ofReal (Real.log (s / ‖y - x₀‖))) := lintegral_union_le _ _ _
        _ = ∫⁻ y in Metric.ball x₀ t \ {x₀}, ENNReal.ofReal (Real.log (s / ‖y - x₀‖)) := by
            rw [setLIntegral_measure_zero _ _ (measure_singleton x₀), add_zero]
    refine hdiff_le.trans ?_
    calc ∫⁻ y in Metric.ball x₀ t \ {x₀}, ENNReal.ofReal (Real.log (s / ‖y - x₀‖))
        ≤ ∑' k : ℕ, ENNReal.ofReal ((Real.log (s / t) * (1 / 4 : ℝ) ^ k + 2 * Real.log 2 * (1 / 2 : ℝ) ^ k) * t ^ 2) * V₁ :=
          ((lintegral_mono_set (ball_diff_singleton_subset_dyadic x₀ ht)).trans (lintegral_iUnion_le _ _)).trans
            (ENNReal.tsum_le_tsum hS_bound)
      _ = (∑' k : ℕ, ENNReal.ofReal ((Real.log (s / t) * (1 / 4 : ℝ) ^ k + 2 * Real.log 2 * (1 / 2 : ℝ) ^ k) * t ^ 2)) * V₁ :=
          ENNReal.tsum_mul_right
      _ = ENNReal.ofReal ((4 / 3 * Real.log (s / t) + 4 * Real.log 2) * t ^ 2) * V₁ := by
          congr 1
          have hs1 : HasSum (fun k : ℕ => Real.log (s / t) * (1 / 4 : ℝ) ^ k) (Real.log (s / t) * (1 - (1 / 4 : ℝ))⁻¹) :=
            (hasSum_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
          have hs2 : HasSum (fun k : ℕ => 2 * Real.log 2 * (1 / 2 : ℝ) ^ k) (2 * Real.log 2 * (1 - (1 / 2 : ℝ))⁻¹) :=
            (hasSum_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
          have hsum := (hs1.add hs2).mul_right (t ^ 2)
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum.summable, hsum.tsum_eq]
          congr 1; ring
  have hmeas : AEStronglyMeasurable (fun y : Space 2 => Real.log (s / ‖y - x₀‖)) (volume.restrict (Metric.ball x₀ t)) :=
    (Real.measurable_log.comp (measurable_const.div (continuous_norm.comp (continuous_id.sub continuous_const)).measurable)).aestronglyMeasurable
  have hnn_ae : ∀ᵐ y ∂volume.restrict (Metric.ball x₀ t), 0 ≤ Real.log (s / ‖y - x₀‖) := by
    have hnot_x0 : ∀ᵐ y ∂volume.restrict (Metric.ball x₀ t), y ≠ x₀ :=
      ae_restrict_of_ae (by rw [ae_iff]; simp [measure_singleton])
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hnot_x0] with y hy hne
    rw [Metric.mem_ball, dist_eq_norm] at hy
    exact Real.log_nonneg ((one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).mpr (hy.le.trans hts))
  have hint : IntegrableOn (fun y : Space 2 => Real.log (s / ‖y - x₀‖)) (Metric.ball x₀ t) volume := by
    refine ⟨hmeas, ?_⟩
    unfold HasFiniteIntegral
    have hnorm : ∫⁻ y in Metric.ball x₀ t, ‖Real.log (s / ‖y - x₀‖)‖ₑ =
        ∫⁻ y in Metric.ball x₀ t, ENNReal.ofReal (Real.log (s / ‖y - x₀‖)) :=
      lintegral_congr_ae (hnn_ae.mono fun y hy => Real.enorm_eq_ofReal hy)
    rw [hnorm]
    exact hlt_lintegral.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV₁_lt)
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn_ae hmeas]
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV₁_lt.ne) hlt_lintegral
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
  calc (∫⁻ y in Metric.ball x₀ t, ENNReal.ofReal (Real.log (s / ‖y - x₀‖))).toReal
      ≤ (4 / 3 * Real.log (s / t) + 4 * Real.log 2) * t ^ 2 * V₁.toReal := htr
    _ = (4 / 3 * Real.log (s / t) + 4 * Real.log 2) * V₁.toReal * t ^ 2 := by ring

lemma integral_radBump_scaled (x₀ : Space n) {ε : ℝ} (hε : 0 < ε) :
    ∫ y : Space n, (radMass n * ε ^ n)⁻¹ * radBump (‖y - x₀‖ / ε) = 1 := by
  rw [integral_const_mul, integral_sub_right_eq_self (fun y : Space n => radBump (‖y‖ / ε)) x₀]
  have hsmul : ∫ y : Space n, radBump (‖ε⁻¹ • y‖) =
      |(ε⁻¹) ^ Module.finrank ℝ (Space n)|⁻¹ * ∫ y : Space n, radBump ‖y‖ := by
    simpa [smul_eq_mul] using Measure.integral_comp_smul (μ := (volume : Measure (Space n)))
      (fun y : Space n => radBump ‖y‖) ε⁻¹
  have heq : (fun y : Space n => radBump (‖y‖ / ε)) = fun y => radBump ‖ε⁻¹ • y‖ := by
    ext y; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε), div_eq_inv_mul]
  rw [heq, hsmul, finrank_euclideanSpace_fin, abs_of_pos (by positivity), inv_pow, inv_inv]
  change (radMass n * ε ^ n)⁻¹ * (ε ^ n * radMass n) = 1
  have hne1 : radMass n ≠ 0 := (radMass_pos n).ne'
  have hne2 : ε ^ n ≠ 0 := (pow_pos hε n).ne'
  field_simp [hne1, hne2]

theorem radial_mean_value_ineq (hn : 2 ≤ n) {Ω : Set (Space n)} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {u g h : Space n → ℝ} {Du : Space n → Space n}
    (hu : HasZeroTraceGradient Ω u Du) (hh : MemLp h ⊤ (volume.restrict Ω))
    (hsign : ∀ᵐ z ∂volume.restrict Ω, 0 ≤ h z ∧ 0 ≤ g z)
    (hweak : ∀ (v : Space n → ℝ) (Dv : Space n → Space n), HasZeroTraceGradient Ω v Dv →
      Integrable (fun z => g z * v z) (volume.restrict Ω) ∧
      Integrable (fun z => h z * v z) (volume.restrict Ω) ∧
      (∫ z in Ω, ⟪Du z, Dv z⟫_ℝ) + (∫ z in Ω, g z * v z) = ℓ * (∫ z in Ω, h z * v z))
    {Λ : ℝ} (hΛ_nn : 0 ≤ Λ) (hΛ : ∀ᵐ z ∂volume.restrict Ω, ℓ * h z ≤ Λ) :
    ∀ᵐ x₀ ∂volume.restrict Ω, ∀ r : ℝ, 0 < r →
      max (u x₀) 0 ≤ (radMass n * r ^ n)⁻¹ * (∫ y in Ω ∩ Metric.ball x₀ r, max (u y) 0) +
        (radShellMass n / radMass n) * ∫ y in Ω ∩ Metric.ball x₀ r, (ℓ * h y) * radPotentialBound n r ‖y - x₀‖ := by
  let μ := volume.restrict Ω
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hcl_compact : IsCompact (closure Ω) := hbdd.isCompact_closure
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hcl_compact.measure_lt_top⟩
  let U_ext : Space n → ℝ := Ω.indicator (fun y => max (u y) 0)
  have hU_int_Ω : Integrable (fun y => max (u y) 0) μ :=
    (hu.1.integrable one_le_two).sup (integrable_const 0)
  have hU_int : Integrable U_ext volume := (integrable_indicator_iff hopen.measurableSet).mpr hU_int_Ω
  have hleb := (Besicovitch.vitaliFamily (volume : Measure (Space n))).ae_tendsto_average_norm_sub
    hU_int.locallyIntegrable
  have hleb_Ω : ∀ᵐ x₀ ∂μ, Tendsto (fun s => ⨍ y in s, ‖U_ext y - U_ext x₀‖)
      ((Besicovitch.vitaliFamily volume).filterAt x₀) (𝓝 0) :=
    ae_restrict_of_ae hleb
  filter_upwards [hleb_Ω, ae_restrict_mem hopen.measurableSet] with x₀ hx₀ hx₀Ω r hr

  let ε : ℕ → ℝ := fun k => r / ((k : ℝ) + 2)
  have hε_pos : ∀ k, 0 < ε k := fun k => by dsimp [ε]; positivity
  have hε_lt : ∀ k, ε k < r := fun k => by
    dsimp [ε]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hε_lim : Tendsto ε atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hε_pos⟩
    have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
      refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k => ?_
      simp only [Function.comp_apply, one_div]; push_cast; ring_nf
    simpa [ε, div_eq_mul_inv] using h1.const_mul r

  have hstep : ∀ k : ℕ,
      ∫ y : Space n, ((radMass n * (ε k) ^ n)⁻¹ * radBump (‖y - x₀‖ / ε k)) * U_ext y ≤
        (radMass n * r ^ n)⁻¹ * (∫ y in Ω ∩ Metric.ball x₀ r, max (u y) 0) +
        (radShellMass n / radMass n) * ∫ y in Ω ∩ Metric.ball x₀ r, (ℓ * h y) * radPotentialBound n r ‖y - x₀‖ := by
    intro k
    obtain ⟨hφ_cd, hφ_nn, hφ_zero, hφ_bd, hφ_lap⟩ := radKernel_props hn (hε_pos k) (hε_lt k) x₀
    let φ : Space n → ℝ := fun y => radKernelProfile n (ε k) r ‖y - x₀‖
    have hkato := kato_inequality hn hopen hbdd hℓ hu hh hsign hweak hφ_cd (fun z _ => hφ_nn z)

    have hge_int : Integrable (fun y => max (u y) 0 * ((radMass n * (ε k) ^ n)⁻¹ * radBump (‖y - x₀‖ / ε k))) μ := by
      refine (hU_int_Ω.const_mul (radMass n * (ε k) ^ n)⁻¹).mono' ?_ (Eventually.of_forall fun y => ?_)
      · exact hU_int_Ω.aestronglyMeasurable.mul (continuous_const.mul (contDiff_radBump.continuous.comp
            ((continuous_norm.comp (continuous_id.sub continuous_const)).div_const _))).aestronglyMeasurable
      · have hnn1 : 0 ≤ (radMass n * (ε k) ^ n)⁻¹ := inv_nonneg.mpr (by positivity [radMass_pos n])
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _),
          abs_of_nonneg (mul_nonneg hnn1 (radBump_nonneg _)), mul_comm]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hnn1 (radBump_le_one _)) (le_max_right _ _)
    have hgr_int : Integrable (fun y => max (u y) 0 * ((radMass n * r ^ n)⁻¹ * radBump (‖y - x₀‖ / r))) μ := by
      refine (hU_int_Ω.const_mul (radMass n * r ^ n)⁻¹).mono' ?_ (Eventually.of_forall fun y => ?_)
      · exact hU_int_Ω.aestronglyMeasurable.mul (continuous_const.mul (contDiff_radBump.continuous.comp
            ((continuous_norm.comp (continuous_id.sub continuous_const)).div_const _))).aestronglyMeasurable
      · have hnn1 : 0 ≤ (radMass n * r ^ n)⁻¹ := inv_nonneg.mpr (by positivity [radMass_pos n])
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _),
          abs_of_nonneg (mul_nonneg hnn1 (radBump_nonneg _)), mul_comm]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hnn1 (radBump_le_one _)) (le_max_right _ _)
    have hlhs_eq : ∫ y in Ω, max (u y) 0 * (-laplacian φ y) =
        (∫ y in Ω, max (u y) 0 * ((radMass n * (ε k) ^ n)⁻¹ * radBump (‖y - x₀‖ / ε k))) -
        (∫ y in Ω, max (u y) 0 * ((radMass n * r ^ n)⁻¹ * radBump (‖y - x₀‖ / r))) := by
      have hfn : (fun y => max (u y) 0 * (-laplacian φ y)) =
          fun y => max (u y) 0 * ((radMass n * (ε k) ^ n)⁻¹ * radBump (‖y - x₀‖ / ε k)) -
            max (u y) 0 * ((radMass n * r ^ n)⁻¹ * radBump (‖y - x₀‖ / r)) := by
        ext y; rw [hφ_lap y]; ring
      rw [hfn, integral_sub hge_int hgr_int]

    have hgr_le : ∫ y in Ω, max (u y) 0 * ((radMass n * r ^ n)⁻¹ * radBump (‖y - x₀‖ / r)) ≤
        (radMass n * r ^ n)⁻¹ * ∫ y in Ω ∩ Metric.ball x₀ r, max (u y) 0 := by
      have hsupp : ∫ y in Ω, max (u y) 0 * ((radMass n * r ^ n)⁻¹ * radBump (‖y - x₀‖ / r)) =
          ∫ y in Ω ∩ Metric.ball x₀ r, max (u y) 0 * ((radMass n * r ^ n)⁻¹ * radBump (‖y - x₀‖ / r)) := by
        rw [← integral_indicator hopen.measurableSet, ← integral_indicator (hopen.inter Metric.isOpen_ball).measurableSet]
        congr 1; ext y
        by_cases hyΩ : y ∈ Ω
        · by_cases hyb : y ∈ Metric.ball x₀ r
          · simp [hyΩ, hyb]
          · have hge : r ≤ ‖y - x₀‖ := by rw [← dist_eq_norm]; exact le_of_not_gt (fun h => hyb (Metric.mem_ball.mpr h))
            simp [hyΩ, hyb, radBump_of_one_le ((one_le_div hr).mpr hge)]
        · simp [hyΩ]
      rw [hsupp, ← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun y =>
          mul_nonneg (le_max_right _ _) (mul_nonneg (inv_nonneg.mpr (by positivity [radMass_pos n])) (radBump_nonneg _)))
        ((IntegrableOn.mono_set hU_int_Ω inter_subset_left).const_mul _)
        (Eventually.of_forall fun y => ?_)
      have hnn1 : 0 ≤ (radMass n * r ^ n)⁻¹ := inv_nonneg.mpr (by positivity [radMass_pos n])
      calc max (u y) 0 * ((radMass n * r ^ n)⁻¹ * radBump (‖y - x₀‖ / r))
          = (radMass n * r ^ n)⁻¹ * (radBump (‖y - x₀‖ / r) * max (u y) 0) := by ring
        _ ≤ (radMass n * r ^ n)⁻¹ * max (u y) 0 :=
            mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (le_max_right _ _) (radBump_le_one _)) hnn1

    have hforce_le : ℓ * ∫ y in Ω, h y * φ y ≤
        (radShellMass n / radMass n) * ∫ y in Ω ∩ Metric.ball x₀ r, (ℓ * h y) * radPotentialBound n r ‖y - x₀‖ := by
      have hsupp : ∫ y in Ω, h y * φ y = ∫ y in Ω ∩ Metric.ball x₀ r, h y * φ y := by
        rw [← integral_indicator hopen.measurableSet, ← integral_indicator (hopen.inter Metric.isOpen_ball).measurableSet]
        congr 1; ext y
        by_cases hyΩ : y ∈ Ω
        · by_cases hyb : y ∈ Metric.ball x₀ r
          · simp [hyΩ, hyb]
          · have hge : r ≤ ‖y - x₀‖ := by rw [← dist_eq_norm]; exact le_of_not_gt (fun h => hyb (Metric.mem_ball.mpr h))
            rw [Set.indicator_of_mem hyΩ, Set.indicator_of_notMem (fun h => hyb h.2), show φ y = 0 from hφ_zero y hge, mul_zero]
        · simp [hyΩ]
      rw [hsupp, ← integral_const_mul, ← integral_const_mul]

      have hpot_int : IntegrableOn (fun y => radPotentialBound n r ‖y - x₀‖) (Metric.ball x₀ r) volume := by
        by_cases hn2 : n = 2
        · subst hn2
          simpa [radPotentialBound] using (integral_log_ball_le x₀ hr le_rfl).1
        · have hn3 : 3 ≤ n := by omega
          have h1 := (integral_rpow_ball_le hn3 x₀ hr).1
          simp only [radPotentialBound, hn2, ↓reduceIte]
          exact h1.div_const ((n : ℝ) - 2)
      have hdom_int : IntegrableOn (fun y => (radShellMass n / radMass n) * ((ℓ * h y) * radPotentialBound n r ‖y - x₀‖))
          (Ω ∩ Metric.ball x₀ r) volume := by
        have hsub_int : IntegrableOn (fun y => radPotentialBound n r ‖y - x₀‖) (Ω ∩ Metric.ball x₀ r) volume :=
          hpot_int.mono_set inter_subset_right
        have hhh : IntegrableOn (fun y => (ℓ * h y) * radPotentialBound n r ‖y - x₀‖) (Ω ∩ Metric.ball x₀ r) volume := by
          refine (hsub_int.const_mul Λ).mono' ?_ ?_
          · exact ((hh.aestronglyMeasurable.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).const_mul ℓ).mul
              hsub_int.aestronglyMeasurable
          · have hae_h : ∀ᵐ y ∂volume.restrict (Ω ∩ Metric.ball x₀ r), 0 ≤ h y ∧ ℓ * h y ≤ Λ :=
              (ae_restrict_of_ae_restrict_of_subset (s := Ω ∩ Metric.ball x₀ r) inter_subset_left (hsign.and hΛ)).mono
                fun y ⟨⟨h0, _⟩, hL⟩ => ⟨h0, hL⟩
            have hnot_x0 : ∀ᵐ y ∂volume.restrict (Ω ∩ Metric.ball x₀ r), y ≠ x₀ :=
              ae_restrict_of_ae (by rw [ae_iff]; simp [measure_singleton])
            filter_upwards [hae_h, ae_restrict_mem (hopen.inter Metric.isOpen_ball).measurableSet, hnot_x0] with y ⟨hh0, hL⟩ ⟨_, hyb⟩ hne
            have hpb_nn : 0 ≤ radPotentialBound n r ‖y - x₀‖ := by
              have hypos : 0 < ‖y - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
              have hylt : ‖y - x₀‖ < r := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hyb
              by_cases hn2 : n = 2
              · simp [radPotentialBound, hn2]; exact Real.log_nonneg ((one_le_div hypos).mpr hylt.le)
              · simp only [radPotentialBound, hn2, ↓reduceIte]
                have hn2' : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
                exact div_nonneg (zpow_nonneg hypos.le _) (by linarith)
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hℓ.le hh0) hpb_nn)]
            exact mul_le_mul_of_nonneg_right hL hpb_nn
        exact hhh.const_mul _
      have hlhs_int : IntegrableOn (fun y => ℓ * (h y * φ y)) (Ω ∩ Metric.ball x₀ r) volume := by
        have hφ_mem : MemLp φ 2 μ := by
          obtain ⟨Bφ, hBφ⟩ := hcl_compact.exists_bound_of_continuousOn hφ_cd.continuous.continuousOn
          exact MemLp.of_bound hφ_cd.continuous.aestronglyMeasurable Bφ
            (by filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz; exact hBφ z (subset_closure hz))
        exact (IntegrableOn.mono_set ((hh.mono_exponent (p := 2) le_top).integrable_mul hφ_mem) inter_subset_left).const_mul ℓ
      refine integral_mono_ae hlhs_int hdom_int ?_
      have hnot_x0 : ∀ᵐ y ∂volume.restrict (Ω ∩ Metric.ball x₀ r), y ≠ x₀ :=
        ae_restrict_of_ae (by rw [ae_iff]; simp [measure_singleton])
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hsign,
        ae_restrict_mem (hopen.inter Metric.isOpen_ball).measurableSet, hnot_x0] with y ⟨hh0, _⟩ ⟨_, hyb⟩ hne
      have hypos : 0 < ‖y - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hylt : ‖y - x₀‖ < r := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hyb
      have h1 := hφ_bd y hypos hylt
      calc ℓ * (h y * φ y) = (ℓ * h y) * φ y := by ring
        _ ≤ (ℓ * h y) * ((radShellMass n / radMass n) * radPotentialBound n r ‖y - x₀‖) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hℓ.le hh0)
        _ = (radShellMass n / radMass n) * ((ℓ * h y) * radPotentialBound n r ‖y - x₀‖) := by ring

    have hind_eq : ∫ y : Space n, ((radMass n * (ε k) ^ n)⁻¹ * radBump (‖y - x₀‖ / ε k)) * U_ext y =
        ∫ y in Ω, max (u y) 0 * ((radMass n * (ε k) ^ n)⁻¹ * radBump (‖y - x₀‖ / ε k)) := by
      have : (fun y : Space n => ((radMass n * (ε k) ^ n)⁻¹ * radBump (‖y - x₀‖ / ε k)) * U_ext y) =
          Ω.indicator (fun y => max (u y) 0 * ((radMass n * (ε k) ^ n)⁻¹ * radBump (‖y - x₀‖ / ε k))) := by
        ext y; by_cases hy : y ∈ Ω <;> simp [U_ext, hy, mul_comm]
      rw [this, integral_indicator hopen.measurableSet]
    rw [hind_eq]
    linarith

  have hlim_lhs : Tendsto (fun k : ℕ =>
      ∫ y : Space n, ((radMass n * (ε k) ^ n)⁻¹ * radBump (‖y - x₀‖ / ε k)) * U_ext y)
      atTop (𝓝 (U_ext x₀)) := by
    have hV₁_pos : 0 < (volume (Metric.ball (0 : Space n) 1)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' MeasureTheory.measure_ball_lt_top.ne
    let C_bes : ℝ := (volume (Metric.ball (0 : Space n) 1)).toReal / radMass n
    have havg := (hx₀.comp (Besicovitch.tendsto_filterAt volume x₀)).comp hε_lim
    simpa only [smul_eq_mul] using tendsto_integral_smul_of_tendsto_average_norm_sub C_bes havg
      (Eventually.of_forall fun k => hU_int.integrableOn)
      (tendsto_const_nhds.congr fun k => (integral_radBump_scaled x₀ (hε_pos k)).symm)
      (Eventually.of_forall fun k => by
        intro y hy
        rw [Metric.mem_closedBall, dist_eq_norm]
        by_contra hgt
        push Not at hgt
        have h1 : 1 ≤ ‖y - x₀‖ / ε k := (one_le_div (hε_pos k)).mpr hgt.le
        exact hy (by simp [radBump_of_one_le h1]))
      (Eventually.of_forall fun k y => by
        rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity [radMass_pos n])) (radBump_nonneg _))]
        have hvol_eq : volume.real (Metric.closedBall x₀ (ε k)) = (ε k) ^ n * (volume (Metric.ball (0 : Space n) 1)).toReal := by
          rw [Measure.real, Measure.addHaar_closedBall_eq_addHaar_ball, volume_ball_scale hn x₀ (hε_pos k).le,
            ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
        rw [hvol_eq]
        dsimp [C_bes]
        have hbd1 : (radMass n * (ε k) ^ n)⁻¹ * radBump (‖y - x₀‖ / ε k) ≤ (radMass n * (ε k) ^ n)⁻¹ :=
          mul_le_of_le_one_right (inv_nonneg.mpr (by positivity [radMass_pos n])) (radBump_le_one _)
        refine hbd1.trans_eq ?_
        have hne1 : radMass n ≠ 0 := (radMass_pos n).ne'
        have hne2 : (ε k) ^ n ≠ 0 := (pow_pos (hε_pos k) n).ne'
        have hne3 : (volume (Metric.ball (0 : Space n) 1)).toReal ≠ 0 := hV₁_pos.ne'
        field_simp [hne1, hne2, hne3])
  have hUx₀ : U_ext x₀ = max (u x₀) 0 := Set.indicator_of_mem hx₀Ω _
  rw [← hUx₀]
  exact le_of_tendsto hlim_lhs (Eventually.of_forall hstep)

def potConst (n : ℕ) : ℝ :=
  let V₁ : ℝ := (volume (Metric.ball (0 : Space n) 1)).toReal
  if n = 2 then (4 * Real.log 2 + 4 / 3 * (3 / 2) + 3 / 2) * max 1 V₁
  else ((2 : ℝ) ^ (n - 2) * (4 / 3) * V₁ + 1) / ((n : ℝ) - 2)

lemma potConst_pos (hn : 2 ≤ n) : 0 < potConst n := by
  unfold potConst
  split_ifs with hn2
  · have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  · have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
    have : 0 ≤ (volume (Metric.ball (0 : Space n) 1)).toReal := ENNReal.toReal_nonneg
    positivity

lemma pot_same_r_le (hn : 2 ≤ n) {Ω : Set (Space n)} (hopen : IsOpen Ω)
    {ℓ Λ r : ℝ} (hℓ : 0 < ℓ) (hΛ_pos : 0 < Λ) (hr_pos : 0 < r)
    {h : Space n → ℝ} (hhb : MemLp h ⊤ (volume.restrict Ω))
    (hsign : ∀ᵐ z ∂volume.restrict Ω, 0 ≤ h z)
    (hΛ_ae : ∀ᵐ z ∂volume.restrict Ω, ℓ * h z ≤ Λ) (x₀ : Space n) :
    ∫ y in Ω ∩ Metric.ball x₀ r, (ℓ * h y) * radPotentialBound n r ‖y - x₀‖ ≤ potConst n * (Λ * r ^ 2) := by
  let V₁ : ℝ := (volume (Metric.ball (0 : Space n) 1)).toReal
  by_cases hn2 : n = 2
  · subst hn2
    obtain ⟨hlog_int, hlog_le⟩ := integral_log_ball_le x₀ hr_pos le_rfl
    have h1 : ∫ y in Ω ∩ Metric.ball x₀ r, (ℓ * h y) * radPotentialBound 2 r ‖y - x₀‖ ≤
        ∫ y in Metric.ball x₀ r, Λ * Real.log (r / ‖y - x₀‖) := by
      have hnot_x0 : ∀ᵐ y ∂volume.restrict (Metric.ball x₀ r), y ≠ x₀ :=
        ae_restrict_of_ae (by rw [ae_iff]; simp [measure_singleton])
      have hnn_b : ∀ᵐ y ∂volume.restrict (Metric.ball x₀ r), 0 ≤ Λ * Real.log (r / ‖y - x₀‖) := by
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hnot_x0] with y hy hne
        rw [Metric.mem_ball, dist_eq_norm] at hy
        exact mul_nonneg hΛ_pos.le (Real.log_nonneg ((one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).mpr hy.le))
      calc ∫ y in Ω ∩ Metric.ball x₀ r, (ℓ * h y) * radPotentialBound 2 r ‖y - x₀‖
          ≤ ∫ y in Ω ∩ Metric.ball x₀ r, Λ * Real.log (r / ‖y - x₀‖) := by
            have hl_int : IntegrableOn (fun y => (ℓ * h y) * radPotentialBound 2 r ‖y - x₀‖) (Ω ∩ Metric.ball x₀ r) volume := by
              refine ((hlog_int.mono_set inter_subset_right).const_mul Λ).mono' ?_ ?_
              · exact ((hhb.aestronglyMeasurable.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).const_mul ℓ).mul
                  (by simpa [radPotentialBound] using (hlog_int.mono_set inter_subset_right).aestronglyMeasurable)
              · filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (hsign.and hΛ_ae),
                  ae_restrict_of_ae_restrict_of_subset inter_subset_right hnn_b] with y ⟨hh0, hL⟩ hnn
                have hln : 0 ≤ Real.log (r / ‖y - x₀‖) := nonneg_of_mul_nonneg_right hnn hΛ_pos
                simp only [radPotentialBound, ↓reduceIte, Real.norm_eq_abs,
                  abs_of_nonneg (mul_nonneg (mul_nonneg hℓ.le hh0) hln)]
                exact mul_le_mul_of_nonneg_right hL hln
            refine integral_mono_ae hl_int ((hlog_int.mono_set inter_subset_right).const_mul Λ) ?_
            filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hΛ_ae,
              ae_restrict_of_ae_restrict_of_subset inter_subset_right hnn_b] with y hL hnn
            have hln : 0 ≤ Real.log (r / ‖y - x₀‖) := nonneg_of_mul_nonneg_right hnn hΛ_pos
            simpa [radPotentialBound] using mul_le_mul_of_nonneg_right hL hln
        _ ≤ ∫ y in Metric.ball x₀ r, Λ * Real.log (r / ‖y - x₀‖) :=
            setIntegral_mono_set (hlog_int.const_mul Λ) hnn_b (Eventually.of_forall inter_subset_right)
    rw [integral_const_mul] at h1
    have hlog1 : Real.log (r / r) = 0 := by rw [div_self hr_pos.ne', Real.log_one]
    rw [hlog1, mul_zero, zero_add] at hlog_le
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hlog_le hΛ_pos.le)
    have hC_ge : 4 * Real.log 2 * V₁ ≤ potConst 2 := by
      dsimp [potConst, V₁]
      have hV : (volume (Metric.ball (0 : Space 2) 1)).toReal ≤ max 1 (volume (Metric.ball (0 : Space 2) 1)).toReal := le_max_right _ _
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      nlinarith [show (0 : ℝ) ≤ max 1 (volume (Metric.ball (0 : Space 2) 1)).toReal by positivity]
    calc ∫ y in Ω ∩ Metric.ball x₀ r, (ℓ * h y) * radPotentialBound 2 r ‖y - x₀‖
        ≤ Λ * (4 * Real.log 2 * V₁ * r ^ 2) := h2
      _ = (4 * Real.log 2 * V₁) * (Λ * r ^ 2) := by ring
      _ ≤ potConst 2 * (Λ * r ^ 2) := mul_le_mul_of_nonneg_right hC_ge (by positivity)
  · have hn3 : 3 ≤ n := by omega
    have hn2r : (0 : ℝ) < (n : ℝ) - 2 := by
      have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
      linarith
    obtain ⟨hrp_int, hrp_le⟩ := integral_rpow_ball_le hn3 x₀ hr_pos
    have h1 : ∫ y in Ω ∩ Metric.ball x₀ r, (ℓ * h y) * radPotentialBound n r ‖y - x₀‖ ≤
        ∫ y in Metric.ball x₀ r, (Λ / ((n : ℝ) - 2)) * ‖y - x₀‖ ^ (2 - (n : ℤ)) := by
      have hnn_b : ∀ᵐ y ∂volume.restrict (Metric.ball x₀ r),
          0 ≤ (Λ / ((n : ℝ) - 2)) * ‖y - x₀‖ ^ (2 - (n : ℤ)) :=
        Eventually.of_forall fun y => mul_nonneg (div_pos hΛ_pos hn2r).le (zpow_nonneg (norm_nonneg _) _)
      calc ∫ y in Ω ∩ Metric.ball x₀ r, (ℓ * h y) * radPotentialBound n r ‖y - x₀‖
          ≤ ∫ y in Ω ∩ Metric.ball x₀ r, (Λ / ((n : ℝ) - 2)) * ‖y - x₀‖ ^ (2 - (n : ℤ)) := by
            have hl_int : IntegrableOn (fun y => (ℓ * h y) * radPotentialBound n r ‖y - x₀‖) (Ω ∩ Metric.ball x₀ r) volume := by
              refine ((hrp_int.mono_set inter_subset_right).const_mul (Λ / ((n : ℝ) - 2))).mono' ?_ ?_
              · exact ((hhb.aestronglyMeasurable.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).const_mul ℓ).mul
                  (by simpa [radPotentialBound, hn2] using ((hrp_int.mono_set inter_subset_right).div_const ((n : ℝ) - 2)).aestronglyMeasurable)
              · filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (hsign.and hΛ_ae)] with y ⟨hh0, hL⟩
                have hzn : 0 ≤ ‖y - x₀‖ ^ (2 - (n : ℤ)) := zpow_nonneg (norm_nonneg _) _
                simp only [radPotentialBound, hn2, ↓reduceIte, Real.norm_eq_abs,
                  abs_of_nonneg (mul_nonneg (mul_nonneg hℓ.le hh0) (div_nonneg hzn hn2r.le))]
                have hrew : (Λ / ((n : ℝ) - 2)) * ‖y - x₀‖ ^ (2 - (n : ℤ)) = Λ * (‖y - x₀‖ ^ (2 - (n : ℤ)) / ((n : ℝ) - 2)) := by ring
                rw [hrew]; exact mul_le_mul_of_nonneg_right hL (div_nonneg hzn hn2r.le)
            refine integral_mono_ae hl_int ((hrp_int.mono_set inter_subset_right).const_mul _) ?_
            filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hΛ_ae] with y hL
            simp only [radPotentialBound, hn2, ↓reduceIte]
            have hrew : (Λ / ((n : ℝ) - 2)) * ‖y - x₀‖ ^ (2 - (n : ℤ)) = Λ * (‖y - x₀‖ ^ (2 - (n : ℤ)) / ((n : ℝ) - 2)) := by ring
            rw [hrew]; exact mul_le_mul_of_nonneg_right hL (div_nonneg (zpow_nonneg (norm_nonneg _) _) hn2r.le)
        _ ≤ ∫ y in Metric.ball x₀ r, (Λ / ((n : ℝ) - 2)) * ‖y - x₀‖ ^ (2 - (n : ℤ)) :=
            setIntegral_mono_set (hrp_int.const_mul _) hnn_b (Eventually.of_forall inter_subset_right)
    rw [integral_const_mul] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hrp_le (div_pos hΛ_pos hn2r).le)
    have hC_ge : (2 : ℝ) ^ (n - 2) * (4 / 3) * V₁ / ((n : ℝ) - 2) ≤ potConst n := by
      unfold potConst
      rw [if_neg hn2]
      exact div_le_div_of_nonneg_right (by linarith) hn2r.le
    calc ∫ y in Ω ∩ Metric.ball x₀ r, (ℓ * h y) * radPotentialBound n r ‖y - x₀‖
        ≤ (Λ / ((n : ℝ) - 2)) * ((2 : ℝ) ^ (n - 2) * (4 / 3) * V₁ * r ^ 2) := h2
      _ = ((2 : ℝ) ^ (n - 2) * (4 / 3) * V₁ / ((n : ℝ) - 2)) * (Λ * r ^ 2) := by ring
      _ ≤ potConst n * (Λ * r ^ 2) := mul_le_mul_of_nonneg_right hC_ge (by positivity)

end

end OMA.P_arxiv_1909_04872_R1_H1_R1_H1

namespace Crit
open OMA.S_arxiv_1909_04872 MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff InnerProductSpace
open Sing (Dom)
noncomputable section
variable {n : ℕ}

def sg (D : Dom n) (γ : ℝ) (z : Space n) (t : ℝ) : ℝ := (max |t| (D.d z)) ^ (-γ)

def tr (f : Space n → ℝ → ℝ) (K : ℝ) (z : Space n) (t : ℝ) : ℝ := f z (max 0 (min K t))

def WeakEq (D : Dom n) (ℓ : ℝ) (u g h : Space n → ℝ) (Du : Space n → Space n) : Prop :=
  ∀ (v : Space n → ℝ) (Dv : Space n → Space n), HasZeroTraceGradient D.Ω v Dv →
    Integrable (fun z => g z * v z) D.μ ∧ Integrable (fun z => h z * v z) D.μ ∧
    (∫ z in D.Ω, ⟪Du z, Dv z⟫_ℝ) + (∫ z in D.Ω, g z * v z) = ℓ * (∫ z in D.Ω, h z * v z)

def Src (D : Dom n) (u q : Space n → ℝ) (Du : Space n → Space n) : Prop :=
  HasZeroTraceGradient D.Ω u Du ∧
  ∀ (v : Space n → ℝ) (Dv : Space n → Space n), HasZeroTraceGradient D.Ω v Dv →
    Integrable (fun z => q z * v z) D.μ ∧
    (∫ z in D.Ω, ⟪Du z, Dv z⟫_ℝ) = ∫ z in D.Ω, q z * v z

lemma l1n (D : Dom n) (f : Sing.L D.μ ℝ) : ∫ z, |f z| ∂D.μ ≤ ‖f‖ * D.mass := by
  have m := Lp.memLp f
  have a := Sing.n2_mul m.norm (memLp_const (1:ℝ))
  have b : Sing.N D.μ (fun z => ‖f z‖) ≤ Sing.N D.μ f :=
    Sing.nmono m.norm m (ae_of_all _ fun z => by simp)
  rw [Sing.nlp] at b
  simp only [mul_one, Real.norm_eq_abs] at a b
  exact (le_abs_self _).trans (a.trans (mul_le_mul_of_nonneg_right b D.mass_nn))

lemma wgt (D : Dom n) {γ : ℝ} (hγ : γ ∈ Ioo (0:ℝ) 1) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ᵐ z ∂D.μ, D.d z * D.d z ^ (-γ) ≤ M) := by
  obtain ⟨M,l,b⟩ := D.dup
  have p := zero_lt_one.trans_le l
  refine ⟨M^(-γ+1),by positivity,?_⟩
  filter_upwards [b,D.dp] with x hx d
  rw [mul_comm, ← Real.rpow_add_one d.ne']
  exact Real.rpow_le_rpow d.le hx (by linarith [hγ.2])

lemma wint (D : Dom n) {γ : ℝ} (hγ : γ ∈ Ioo (0:ℝ) 1) (φ : D.W) :
    Integrable (fun z => D.d z ^ (-γ) * |D.J φ z|) D.μ := by
  obtain ⟨M,hM,h⟩ := wgt D hγ
  refine (((Lp.memLp (D.B φ)).integrable one_le_two).abs.const_mul M).mono' ?_ ?_
  · exact ((D.dc.measurable.pow_const _).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable (D.J φ)).norm
  · filter_upwards [h, D.J_ae φ, D.dp] with z hz e p
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), e, Pi.mul_apply, abs_mul, abs_of_pos p]
    calc _ = D.d z * D.d z^(-γ) * |D.B φ z| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hz (abs_nonneg _)

lemma wbound (D : Dom n) {γ : ℝ} (hγ : γ ∈ Ioo (0:ℝ) 1) (φ : D.W) {δ : ℝ} (hδ : 0 < δ) :
    ∫ z, D.d z ^ (-γ) * |D.J φ z| ∂D.μ ≤
      δ ^ (-γ) * (‖D.J φ‖ * D.mass) + δ ^ (1-γ) * (‖D.B φ‖ * D.mass) := by
  have iJ := ((Lp.memLp (D.J φ)).integrable one_le_two).abs.const_mul (δ ^ (-γ))
  have iB := ((Lp.memLp (D.B φ)).integrable one_le_two).abs.const_mul (δ ^ (1-γ))
  have a := integral_mono_ae (wint D hγ φ) (iJ.add iB) (by
    filter_upwards [D.J_ae φ, D.dp] with z e p
    simp only [Pi.add_apply]
    rcases le_total δ (D.d z) with h | h
    · have := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hδ h (by linarith [hγ.1] : -γ ≤ 0))
        (abs_nonneg (D.J φ z))
      have q : 0 ≤ δ ^ (1-γ) * |D.B φ z| := by positivity
      linarith
    · have q : 0 ≤ δ ^ (-γ) * |D.J φ z| := by positivity
      have r : D.d z ^ (-γ) * |D.J φ z| = D.d z ^ (1-γ) * |D.B φ z| := by
        rw [e, Pi.mul_apply, abs_mul, abs_of_pos p, show 1-γ = -γ+1 by ring,
          Real.rpow_add_one p.ne']
        ring
      have := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow p.le h (by linarith [hγ.2] : 0 ≤ 1-γ)) (abs_nonneg (D.B φ z))
      linarith)
  have b := integral_add iJ iB
  simp only [Pi.add_apply] at a
  rw [b, integral_const_mul, integral_const_mul] at a
  refine a.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (l1n D _) (by positivity)
  · exact mul_le_mul_of_nonneg_left (l1n D _) (by positivity)

lemma prim_meas {X : Type} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ → ℝ}
    (m : ∀ t, AEMeasurable (fun x => g x t) μ) (c : ∀ᵐ x ∂μ, Continuous (g x)) (t : ℝ) :
    AEMeasurable (fun x => ∫ s in (0:ℝ)..t, g x s) μ := by
  have h : ∀ᵐ x ∂μ, Continuous (g x) ∧ ∀ q : ℚ, g x q = (m q).mk _ x :=
    c.and (ae_all_iff.mpr fun q => (m q).ae_eq_mk)
  obtain ⟨S, hS, mS, h⟩ := h.exists_measurable_mem
  let G : ℝ → X → ℝ := fun s => S.indicator (fun x => g x s)
  have Gc : ∀ x, Continuous fun s => G s x := by
    intro x
    by_cases hx : x ∈ S
    · simpa only [G, indicator_of_mem hx] using (h x hx).1
    · simp only [G, indicator_of_notMem hx]
      exact continuous_const
  have Gq : ∀ q : ℚ, Measurable (G q) := by
    intro q
    have e : G q = S.indicator ((m q).mk _) := indicator_congr fun x hx => (h x hx).2 q
    rw [e]
    exact (m q).measurable_mk.indicator mS
  have Gm : ∀ s, StronglyMeasurable (G s) := by
    intro s
    obtain ⟨q, _, _, hq⟩ := Real.exists_seq_rat_strictMono_tendsto s
    exact (measurable_of_tendsto_metrizable (f := fun i => G (q i)) (fun i => Gq (q i))
      (tendsto_pi_nhds.mpr fun x => ((Gc x).tendsto s).comp hq)).stronglyMeasurable
  have U := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable Gc Gm
  have V : StronglyMeasurable (Function.uncurry fun x s => G s x) :=
    U.comp_measurable measurable_swap
  refine ⟨fun x => ∫ s in (0:ℝ)..t, G s x, ?_, ?_⟩
  · simp only [intervalIntegral]
    exact (V.integral_prod_right.sub V.integral_prod_right).measurable
  · filter_upwards [hS] with x hx
    exact intervalIntegral.integral_congr fun s _ => (indicator_of_mem hx (fun x => g x s)).symm

structure Nem (D : Dom n) (γ : ℝ) (g : Space n → ℝ → ℝ) (C : ℝ) : Prop where
  m : ∀ t, AEMeasurable (fun z => g z t) D.μ
  c : ∀ᵐ z ∂D.μ, Continuous (g z)
  p : 0 ≤ C
  b : ∀ᵐ z ∂D.μ, ∀ t, 0 ≤ g z t ∧ g z t ≤ C * D.d z ^ (-γ)

def En (D : Dom n) (g : Space n → ℝ → ℝ) (u : D.W) : ℝ :=
  ∫ z, (∫ t in (0:ℝ)..D.J u z, g z t) ∂D.μ

lemma Nem.prm {D : Dom n} {γ C : ℝ} {g : Space n → ℝ → ℝ} (h : Nem D γ g C)
    {u : Space n → ℝ} (hu : AEStronglyMeasurable u D.μ) :
    AEStronglyMeasurable (fun z => ∫ t in (0:ℝ)..u z, g z t) D.μ :=
  Sing.meas_substitution (f := fun z s => ∫ t in (0:ℝ)..s, g z t) (prim_meas h.m h.c)
    (h.c.mono fun _ hz => intervalIntegral.continuous_primitive
      (fun a b => hz.intervalIntegrable a b) 0) hu

lemma Nem.diff {D : Dom n} {γ C : ℝ} {g : Space n → ℝ → ℝ} (h : Nem D γ g C) :
    ∀ᵐ z ∂D.μ, ∀ x y : ℝ, |(∫ t in (0:ℝ)..x, g z t) - ∫ t in (0:ℝ)..y, g z t| ≤
      C * (D.d z ^ (-γ) * |x - y|) := by
  filter_upwards [h.c, h.b] with z hc hb x y
  rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), ← mul_assoc, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hb t).1]
  exact (hb t).2

lemma Nem.dom {D : Dom n} {γ C : ℝ} {g : Space n → ℝ → ℝ} (h : Nem D γ g C) (u : D.W) :
    ∀ᵐ z ∂D.μ, ‖∫ t in (0:ℝ)..D.J u z, g z t‖ ≤ C * (D.d z ^ (-γ) * |D.J u z|) := by
  filter_upwards [h.diff] with z hz
  simpa using hz (D.J u z) 0

lemma Nem.int {D : Dom n} {γ C : ℝ} {g : Space n → ℝ → ℝ} (h : Nem D γ g C)
    (hγ : γ ∈ Ioo (0:ℝ) 1) (u : D.W) :
    Integrable (fun z => ∫ t in (0:ℝ)..D.J u z, g z t) D.μ :=
  ((wint D hγ u).const_mul C).mono' (h.prm (Lp.aestronglyMeasurable _)) (h.dom u)

lemma Nem.diffE {D : Dom n} {γ C : ℝ} {g : Space n → ℝ → ℝ} (h : Nem D γ g C)
    (hγ : γ ∈ Ioo (0:ℝ) 1) (u v : D.W) :
    |En D g u - En D g v| ≤ C * ∫ z, D.d z ^ (-γ) * |D.J (u-v) z| ∂D.μ := by
  rw [En, En, ← integral_sub (h.int hγ u) (h.int hγ v), ← integral_const_mul]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((wint D hγ (u-v)).const_mul C) ?_
  filter_upwards [h.diff, Lp.coeFn_sub (D.J u) (D.J v)] with z hz e
  rw [map_sub, e, Pi.sub_apply]
  exact hz _ _

lemma Nem.lb {D : Dom n} {γ C : ℝ} {g : Space n → ℝ → ℝ} (h : Nem D γ g C)
    (hγ : γ ∈ Ioo (0:ℝ) 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ u : D.W, |En D g u| ≤ K * ‖D.A u‖ := by
  obtain ⟨b, pb, hb⟩ := D.bw
  obtain ⟨c, pc, hc⟩ := D.control
  have m := D.mass_nn
  have := h.p
  refine ⟨C * ((‖D.J‖ * c + b) * D.mass), by positivity, fun u => ?_⟩
  have a : |En D g u| ≤ C * ∫ z, D.d z ^ (-γ) * |D.J u z| ∂D.μ := by
    rw [En, ← integral_const_mul, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le ((wint D hγ u).const_mul C) (h.dom u)
  refine a.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((wbound D hγ u one_pos).trans ?_) h.p
  rw [Real.one_rpow, Real.one_rpow, one_mul, one_mul, ← add_mul, mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ m
  rw [add_mul, mul_assoc]
  exact add_le_add ((D.J.le_opNorm u).trans (mul_le_mul_of_nonneg_left (hc u) (norm_nonneg D.J))) (hb u)

lemma Nem.conv {D : Dom n} {γ C : ℝ} {g : Space n → ℝ → ℝ} (h : Nem D γ g C)
    (hγ : γ ∈ Ioo (0:ℝ) 1) {l : Filter ℕ} {u : ℕ → D.W} {v : D.W} {M : ℝ}
    (hM : ∀ j, ‖D.B (u j - v)‖ ≤ M) (t : Tendsto (fun j => D.J (u j)) l (𝓝 (D.J v))) :
    Tendsto (fun j => En D g (u j)) l (𝓝 (En D g v)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have g0 : 0 < 1-γ := sub_pos.mpr hγ.2
  have q : Tendsto (fun δ : ℝ => C*(δ^(1-γ)*(M*D.mass))) (𝓝[>] 0) (𝓝 0) := by
    have c := (Real.continuousAt_rpow_const 0 (1-γ) (Or.inr g0.le)).tendsto
    have := ((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) c).mul_const (M*D.mass)).const_mul C
    simpa [Real.zero_rpow g0.ne'] using this
  obtain ⟨δ, hδ1, hδ⟩ := ((q.eventually (gt_mem_nhds (half_pos hε))).and self_mem_nhdsWithin).exists
  have r : Tendsto (fun j => C*(δ^(-γ)*(‖D.J (u j) - D.J v‖*D.mass))) l (𝓝 0) := by
    have := (((tendsto_iff_norm_sub_tendsto_zero.mp t).mul_const D.mass).const_mul
      (δ^(-γ))).const_mul C
    simpa using this
  filter_upwards [r.eventually (gt_mem_nhds (half_pos hε))] with j hj
  rw [Real.dist_eq]
  have hδ' : 0 < δ := hδ
  have a := h.diffE hγ (u j) v
  have b := wbound D hγ (u j - v) hδ'
  rw [map_sub D.J] at b
  have e : δ^(1-γ) * (‖D.B (u j - v)‖ * D.mass) ≤ δ^(1-γ) * (M * D.mass) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hM j) D.mass_nn) (by positivity)
  rw [map_sub D.J] at a
  have f := mul_le_mul_of_nonneg_left (b.trans (add_le_add le_rfl e)) h.p
  rw [mul_add] at f
  linarith

lemma Nem.gint {D : Dom n} {γ C : ℝ} {g : Space n → ℝ → ℝ} (h : Nem D γ g C)
    (hγ : γ ∈ Ioo (0:ℝ) 1) {w : Space n → ℝ} (hw : AEStronglyMeasurable w D.μ) (φ : D.W) :
    Integrable (fun z => g z (w z) * D.J φ z) D.μ := by
  refine ((wint D hγ φ).const_mul C).mono'
    ((Sing.meas_substitution h.m h.c hw).mul (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [h.b] with z hz
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hz _).1, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hz _).2 (abs_nonneg _)

lemma Nem.deriv {D : Dom n} {γ C : ℝ} {g : Space n → ℝ → ℝ} (h : Nem D γ g C)
    (hγ : γ ∈ Ioo (0:ℝ) 1) (u φ : D.W) :
    HasDerivAt (fun t : ℝ => En D g (u + t • φ)) (∫ z, g z (D.J u z) * D.J φ z ∂D.μ) 0 := by
  have e : (fun t : ℝ => En D g (u + t • φ)) =
      fun t : ℝ => ∫ z, (∫ s in (0:ℝ)..(D.J u z + t * D.J φ z), g z s) ∂D.μ := by
    funext t
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (D.J u) (t • D.J φ), Lp.coeFn_smul t (D.J φ)] with z h1 h2
    rw [map_add, map_smul, h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]
  rw [e]
  have mw : ∀ t : ℝ, AEStronglyMeasurable (fun z => D.J u z + t * D.J φ z) D.μ := fun t =>
    (Lp.aestronglyMeasurable _).add ((Lp.aestronglyMeasurable _).const_mul t)
  have k := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := D.μ) (x₀ := (0:ℝ))
    (F := fun t z => ∫ s in (0:ℝ)..(D.J u z + t * D.J φ z), g z s)
    (F' := fun t z => g z (D.J u z + t * D.J φ z) * D.J φ z)
    (bound := fun z => C * (D.d z ^ (-γ) * |D.J φ z|)) (s := univ) univ_mem
    (Eventually.of_forall fun t => h.prm (mw t))
    (by simpa using h.int hγ u)
    (h.gint hγ (mw 0) φ).1
    (by
      filter_upwards [h.b] with z hz t _
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hz _).1, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hz _).2 (abs_nonneg _))
    ((wint D hγ φ).const_mul C)
    (by
      filter_upwards [h.c] with z hz t _
      have a := (hz.integral_hasStrictDerivAt 0 (D.J u z + t * D.J φ z)).hasDerivAt
      exact a.comp t ((hasDerivAt_mul_const (D.J φ z)).const_add (D.J u z)))).2
  simpa using k

lemma Nem.lin {D : Dom n} {γ C : ℝ} {g : Space n → ℝ → ℝ} (h : Nem D γ g C)
    (hγ : γ ∈ Ioo (0:ℝ) 1) (u : D.W) :
    ∃ b : D.W →ₗ[ℝ] ℝ, ∀ φ, b φ = ∫ z, g z (D.J u z) * D.J φ z ∂D.μ := by
  have m := Lp.aestronglyMeasurable (D.J u)
  refine ⟨{ toFun := fun φ => ∫ z, g z (D.J u z) * D.J φ z ∂D.μ
            map_add' := ?_
            map_smul' := ?_ }, fun φ => rfl⟩
  · intro φ ψ
    rw [← integral_add (h.gint hγ m φ) (h.gint hγ m ψ)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (D.J φ) (D.J ψ)] with z e
    rw [map_add, e, Pi.add_apply, mul_add]
  · intro t φ
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul t (D.J φ)] with z e
    rw [map_smul, e, Pi.smul_apply, smul_eq_mul]
    ring

lemma weak_sub {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {u : ℕ → E} {M : ℝ} (U : Ultrafilter ℕ) (hM : ∀ j, ‖u j‖ ≤ M) :
    ∃ w : E, ∀ x, Tendsto (fun j => ⟪u j, x⟫_ℝ) U (𝓝 ⟪w, x⟫_ℝ) := by
  let f : ℕ → WeakDual ℝ E := fun j => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ E (u j))
  have k := WeakDual.isCompact_closedBall (𝕜 := ℝ) (0 : StrongDual ℝ E) M
  obtain ⟨L, _, hL⟩ := k.ultrafilter_le_nhds (U.map f) (by
    rw [le_principal_iff]
    change ∀ᶠ j in (U : Filter ℕ), f j ∈ _
    refine Eventually.of_forall fun j => ?_
    change InnerProductSpace.toDual ℝ E (u j) ∈ Metric.closedBall 0 M
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact hM j)
  have hL' : Tendsto f U (𝓝 L) := hL
  refine ⟨(InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual L), fun x => ?_⟩
  have h := ((WeakDual.eval_continuous x).tendsto L).comp hL'
  rw [InnerProductSpace.toDual_symm_apply]
  exact h

lemma weak_limit (D : Dom n) {u : ℕ → D.W} {v : Sing.L D.μ ℝ} {ρ M : ℝ} (U : Ultrafilter ℕ)
    (hM : ∀ j, ‖u j‖ ≤ M) (t : Tendsto (fun j => D.J (u j)) U (𝓝 v))
    (s : Tendsto (fun j => ‖D.A (u j)‖) U (𝓝 ρ)) : ∃ w : D.W, D.J w = v ∧ ‖D.A w‖ ≤ ρ := by
  obtain ⟨w, a⟩ := weak_sub U hM
  refine ⟨w, ?_, ?_⟩
  · refine ext_inner_right ℝ fun y => ?_
    have h1 := a (ContinuousLinearMap.adjoint D.J y)
    simp only [ContinuousLinearMap.adjoint_inner_right] at h1
    exact tendsto_nhds_unique h1 (t.inner tendsto_const_nhds)
  · have h1 := a (ContinuousLinearMap.adjoint D.A (D.A w))
    simp only [ContinuousLinearMap.adjoint_inner_right] at h1
    have h2 := le_of_tendsto_of_tendsto' h1 (s.mul_const ‖D.A w‖) fun j => real_inner_le_norm _ _
    rw [real_inner_self_eq_norm_mul_norm] at h2
    by_contra! c
    have p : 0 < ‖D.A w‖ := (ge_of_tendsto' s fun j => norm_nonneg _).trans_lt c
    nlinarith

lemma multiplier {V : Type} [AddCommGroup V] [Module ℝ V] (a b : V →ₗ[ℝ] ℝ)
    (h : ∀ φ, 0 < b φ → 0 ≤ a φ) (φ₀ : V) (h₀ : 0 < b φ₀) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ∀ φ, a φ = ℓ * b φ := by
  have key : ∀ ψ, b ψ = 0 → 0 ≤ a ψ := by
    intro ψ hψ
    by_contra! c
    have p := h φ₀ h₀
    have q : 0 < -a ψ / (2 * (a φ₀ + 1)) := div_pos (by linarith) (by linarith)
    have r := h (ψ + (-a ψ / (2 * (a φ₀ + 1))) • φ₀) (by
      rw [map_add, map_smul, hψ, zero_add, smul_eq_mul]
      exact mul_pos q h₀)
    rw [map_add, map_smul, smul_eq_mul, div_mul_eq_mul_div] at r
    have s : -a ψ * a φ₀ / (2 * (a φ₀ + 1)) < -a ψ := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  refine ⟨a φ₀ / b φ₀, div_nonneg (h φ₀ h₀) h₀.le, fun φ => ?_⟩
  have z : b (φ - (b φ / b φ₀) • φ₀) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ h₀.ne', sub_self]
  have z1 := key _ z
  have z2 := key (-(φ - (b φ / b φ₀) • φ₀)) (by rw [map_neg, z, neg_zero])
  rw [map_neg] at z2
  rw [map_sub, map_smul, smul_eq_mul] at z1 z2
  have z3 : a φ = b φ / b φ₀ * a φ₀ := by linarith
  rw [z3]
  ring

lemma sg_nem (D : Dom n) {γ : ℝ} (hγ : γ ∈ Ioo (0:ℝ) 1) : Nem D γ (sg D γ) 1 := by
  refine ⟨fun t => ?_, ?_, zero_le_one, ?_⟩
  · exact ((measurable_const.max D.dc.measurable).pow_const _).aemeasurable
  · filter_upwards [D.dp] with z p
    exact (continuous_abs.max continuous_const).rpow_const
      fun t => Or.inl (lt_max_of_lt_right p).ne'
  · filter_upwards [D.dp] with z p t
    refine ⟨Real.rpow_nonneg (le_max_of_le_right p.le) _, ?_⟩
    rw [one_mul]
    exact Real.rpow_le_rpow_of_nonpos p (le_max_right _ _) (by linarith [hγ.1])

lemma bd_nem (D : Dom n) {γ : ℝ} (hγ : γ ∈ Ioo (0:ℝ) 1) {k : Space n → ℝ → ℝ}
    (km : ∀ t, AEMeasurable (fun z => k z t) D.μ) (kc : ∀ᵐ z ∂D.μ, Continuous (k z))
    {B : ℝ} (kb : ∀ᵐ z ∂D.μ, ∀ t, 0 ≤ k z t ∧ k z t ≤ B) : ∃ C, Nem D γ k C := by
  obtain ⟨M,l,b⟩ := D.dup
  have p := zero_lt_one.trans_le l
  refine ⟨|B| * M ^ γ, km, kc, by positivity, ?_⟩
  filter_upwards [D.dp, b, kb] with z q hz h t
  refine ⟨(h t).1, (h t).2.trans ((le_abs_self B).trans ?_)⟩
  have r := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos q hz
    (by linarith [hγ.1] : -γ ≤ 0)) (by positivity : 0 ≤ M ^ γ)
  rw [← Real.rpow_add p, add_neg_cancel, Real.rpow_zero] at r
  have s := mul_le_mul_of_nonneg_left r (abs_nonneg B)
  rw [mul_one] at s
  rwa [mul_assoc]

lemma exists_min (D : Dom n) {γ C₁ C₂ R : ℝ} (hγ : γ ∈ Ioo (0:ℝ) 1) {s k : Space n → ℝ → ℝ}
    (hs : Nem D γ s C₁) (hk : Nem D γ k C₂) (u₀ : D.W) (h₀ : R ≤ En D k u₀) :
    ∃ u : D.W, R ≤ En D k u ∧ ∀ w : D.W, R ≤ En D k w →
      1 / 2 * ‖D.A u‖ ^ 2 + En D s u ≤ 1 / 2 * ‖D.A w‖ ^ 2 + En D s w := by
  let Φ : D.W → ℝ := fun u => 1 / 2 * ‖D.A u‖ ^ 2 + En D s u
  let S : Set ℝ := Φ '' {u | R ≤ En D k u}
  obtain ⟨K, K0, hK⟩ := hs.lb hγ
  have low : ∀ u, (‖D.A u‖ - K) ^ 2 ≤ 2 * Φ u + K ^ 2 := by
    intro u
    have := neg_le_of_abs_le (hK u)
    simp only [Φ]
    nlinarith
  have ne : S.Nonempty := ⟨_, u₀, h₀, rfl⟩
  have bb : BddBelow S := by
    refine ⟨-K ^ 2, ?_⟩
    rintro _ ⟨u, _, rfl⟩
    have := low u
    nlinarith [sq_nonneg (‖D.A u‖ - K), sq_nonneg K]
  obtain ⟨a, _, ta, ha⟩ := exists_seq_tendsto_sInf ne bb
  choose u hu hΦ using ha
  obtain ⟨m, hm⟩ := ta.bddAbove_range
  have hm' : ∀ j, Φ (u j) ≤ m := fun j => (hΦ j).trans_le (hm ⟨j, rfl⟩)
  let N := K + 2 * m + K ^ 2 + 1
  have hN : ∀ j, ‖D.A (u j)‖ ≤ N := by
    intro j
    have := low (u j)
    have := hm' j
    simp only [N]
    nlinarith [sq_nonneg (‖D.A (u j)‖ - K - 1), sq_nonneg (‖D.A (u j)‖ - K)]
  have N0 : 0 ≤ N := (norm_nonneg _).trans (hN 0)
  obtain ⟨b, pb, hb⟩ := D.bw
  obtain ⟨c, pc, hc⟩ := D.control
  let U := Filter.hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Filter.hyperfilter_le_cofinite
  have cp : IsCompact (closure (D.J '' {u : D.W | ‖D.A u‖ < N + 1})) :=
    isCompact_iff_totallyBounded_isComplete.mpr
      ⟨(D.rellich (by linarith)).closure, isClosed_closure.isComplete⟩
  obtain ⟨v, _, hv⟩ := cp.ultrafilter_le_nhds (U.map fun j => D.J (u j)) (by
    rw [le_principal_iff]
    change ∀ᶠ j in (U : Filter ℕ), D.J (u j) ∈ _
    exact Eventually.of_forall fun j => subset_closure ⟨u j, (hN j).trans_lt (lt_add_one N), rfl⟩)
  obtain ⟨ρ, _, hρ⟩ := (isCompact_Icc (a := (0:ℝ)) (b := N)).ultrafilter_le_nhds
    (U.map fun j => ‖D.A (u j)‖) (by
    rw [le_principal_iff]
    change ∀ᶠ j in (U : Filter ℕ), ‖D.A (u j)‖ ∈ _
    exact Eventually.of_forall fun j => ⟨norm_nonneg _, hN j⟩)
  have hv' : Tendsto (fun j => D.J (u j)) U (𝓝 v) := hv
  have hρ' : Tendsto (fun j => ‖D.A (u j)‖) U (𝓝 ρ) := hρ
  obtain ⟨w, hw, hwρ⟩ := weak_limit D U
    (fun j => (hc (u j)).trans (mul_le_mul_of_nonneg_left (hN j) pc.le)) hv' hρ'
  subst hw
  have bM : ∀ j, ‖D.B (u j - w)‖ ≤ b * (N + ‖D.A w‖) := by
    intro j
    refine (hb _).trans (mul_le_mul_of_nonneg_left ?_ pb.le)
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add (hN j) le_rfl)
  have t1 := hs.conv hγ bM hv'
  have t2 := hk.conv hγ bM hv'
  refine ⟨w, ge_of_tendsto' t2 hu, fun x hx => ?_⟩
  have t3 : Tendsto (fun j => Φ (u j)) U (𝓝 (1 / 2 * ρ ^ 2 + En D s w)) :=
    ((hρ'.pow 2).const_mul _).add t1
  have t4 : Tendsto (fun j => Φ (u j)) U (𝓝 (sInf S)) := by
    simp only [hΦ]
    exact ta.mono_left hU
  have e := tendsto_nhds_unique t3 t4
  have i : sInf S ≤ Φ x := csInf_le bb ⟨x, hx, rfl⟩
  have q : ‖D.A w‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwρ 2
  change _ ≤ Φ x
  linarith

set_option maxHeartbeats 800000 in
theorem minimizer (D : Dom n) {γ : ℝ} (hγ : γ ∈ Ioo (0:ℝ) 1) {k : Space n → ℝ → ℝ}
    (km : ∀ t, AEMeasurable (fun z => k z t) D.μ) (kc : ∀ᵐ z ∂D.μ, Continuous (k z))
    {B : ℝ} (kb : ∀ᵐ z ∂D.μ, ∀ t, 0 ≤ k z t ∧ k z t ≤ B)
    (k0 : ∀ᵐ z ∂D.μ, ∀ t ≤ 0, k z t = 0) (kp : ∀ᵐ z ∂D.μ, ∀ t > 0, 0 < k z t)
    {R : ℝ} (hR : 0 < R) (u₀ : D.W)
    (h₀ : R ≤ ∫ z, (∫ t in (0:ℝ)..D.J u₀ z, k z t) ∂D.μ) :
    ∃ (u : D.W) (ℓ : ℝ), 0 ≤ ℓ ∧ MemLp (D.J u) ⊤ D.μ ∧
      R ≤ ∫ z, (∫ t in (0:ℝ)..D.J u z, k z t) ∂D.μ ∧
      1 / 2 * ‖D.A u‖ ^ 2 + ∫ z, (∫ t in (0:ℝ)..D.J u z, sg D γ z t) ∂D.μ ≤
        1 / 2 * ‖D.A u₀‖ ^ 2 + ∫ z, (∫ t in (0:ℝ)..D.J u₀ z, sg D γ z t) ∂D.μ ∧
      WeakEq D ℓ (D.J u) (fun z => sg D γ z (D.J u z)) (fun z => k z (D.J u z)) (D.A u) := by
  have hs := sg_nem D hγ
  obtain ⟨C, hk⟩ := bd_nem D hγ km kc kb
  obtain ⟨u, hu, mn⟩ := exists_min D hγ hs hk u₀ h₀
  have mu := Lp.aestronglyMeasurable (D.J u)
  obtain ⟨b, hb⟩ := hk.lin hγ u
  obtain ⟨a₁, ha₁⟩ := hs.lin hγ u
  let a : D.W →ₗ[ℝ] ℝ := (innerSL ℝ (D.A u) ∘L D.A).toLinearMap + a₁
  have ha : ∀ φ, a φ = ⟪D.A u, D.A φ⟫_ℝ + a₁ φ := fun φ => rfl
  have var : ∀ φ, 0 < b φ → 0 ≤ a φ := by
    intro φ hφ
    have d1 := (hk.deriv hγ u φ).tendsto_slope_zero_right
    have d2 : HasDerivAt (fun t : ℝ => 1 / 2 * ‖D.A (u + t • φ)‖ ^ 2) ⟪D.A u, D.A φ⟫_ℝ 0 := by
      have e : (fun t : ℝ => 1 / 2 * ‖D.A (u + t • φ)‖ ^ 2) = fun t : ℝ =>
          1 / 2 * ‖D.A u‖ ^ 2 + t * ⟪D.A u, D.A φ⟫_ℝ + 1 / 2 * ‖D.A φ‖ ^ 2 * t ^ 2 := by
        funext t
        rw [map_add, map_smul, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow,
          Real.norm_eq_abs, sq_abs]
        ring
      rw [e]
      have := ((hasDerivAt_mul_const (x := (0:ℝ)) ⟪D.A u, D.A φ⟫_ℝ).const_add
        (1 / 2 * ‖D.A u‖ ^ 2)).add ((hasDerivAt_pow 2 (0:ℝ)).const_mul (1 / 2 * ‖D.A φ‖ ^ 2))
      exact this.congr_deriv (by simp)
    have d3 := (d2.add (hs.deriv hγ u φ)).tendsto_slope_zero_right
    rw [← ha₁, ← ha] at d3
    rw [← hb] at d1
    refine ge_of_tendsto d3 ?_
    filter_upwards [d1.eventually (lt_mem_nhds hφ), self_mem_nhdsWithin] with t h1 ht
    have ht' : 0 < t := ht
    simp only [Pi.add_apply, zero_add, zero_smul, add_zero, smul_eq_mul] at h1 ⊢
    have h2 := (pos_iff_pos_of_mul_pos h1).mp (inv_pos.mpr ht')
    have h3 := mn (u + t • φ) (by linarith)
    exact mul_nonneg (inv_pos.mpr ht').le (by linarith)
  have pos : 0 < b u := by
    rw [hb]
    have nn : 0 ≤ᵐ[D.μ] fun z => k z (D.J u z) * D.J u z := by
      filter_upwards [k0, kp] with z h0 h1
      rcases le_or_gt (D.J u z) 0 with h | h
      · simp [h0 _ h]
      · exact (mul_pos (h1 _ h) h).le
    refine lt_of_le_of_ne (integral_nonneg_of_ae nn) fun e => ?_
    have z0 := (integral_eq_zero_iff_of_nonneg_ae nn (hk.gint hγ mu u)).mp e.symm
    have : En D k u = 0 := by
      rw [En]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [k0, kp, z0] with z h0 h1 h2
      have le : D.J u z ≤ 0 := by
        by_contra! h
        exact (mul_pos (h1 _ h) h).ne' h2
      have e : ∫ t in (0:ℝ)..D.J u z, k z t = ∫ t in (0:ℝ)..D.J u z, (0:ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_ge le] at ht
        exact h0 t ht.2
      rw [e]
      simp
    linarith
  obtain ⟨ℓ, l0, hℓ⟩ := multiplier a b var u pos
  have eq : ∀ φ : D.W, ⟪D.A u, D.A φ⟫_ℝ + ∫ z, sg D γ z (D.J u z) * D.J φ z ∂D.μ =
      ℓ * ∫ z, k z (D.J u z) * D.J φ z ∂D.μ := by
    intro φ
    rw [← ha₁, ← hb, ← ha]
    exact hℓ φ
  obtain ⟨M, M0, hM⟩ := wgt D hγ
  let y : Space n → ℝ := fun z => D.d z * (ℓ * k z (D.J u z) - sg D γ z (D.J u z))
  have yb : ∀ᵐ z ∂D.μ, ‖y z‖ ≤ (ℓ * C + 1) * M := by
    filter_upwards [hM, hk.b, hs.b, D.dp] with z h1 h2 h3 p
    have h2 := h2 (D.J u z)
    have h3 := h3 (D.J u z)
    have q : |ℓ * k z (D.J u z) - sg D γ z (D.J u z)| ≤ (ℓ * C + 1) * D.d z ^ (-γ) := by
      have q1 := mul_le_mul_of_nonneg_left h2.2 l0
      have q2 := mul_nonneg l0 h2.1
      rw [abs_le]
      constructor
      · have : 0 ≤ ℓ * (C * D.d z ^ (-γ)) := q2.trans q1
        nlinarith
      · have : 0 ≤ D.d z ^ (-γ) := by positivity
        nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos p]
    have q3 : 0 ≤ ℓ * C + 1 := by
      have := mul_nonneg l0 hk.p
      linarith
    calc _ ≤ D.d z * ((ℓ * C + 1) * D.d z ^ (-γ)) := mul_le_mul_of_nonneg_left q p.le
      _ = (ℓ * C + 1) * (D.d z * D.d z ^ (-γ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 q3
  have ym : MemLp y 2 D.μ := MemLp.of_bound (D.dc.aestronglyMeasurable.mul
    (((Sing.meas_substitution hk.m hk.c mu).const_mul ℓ).sub
      (Sing.meas_substitution hs.m hs.c mu))) _ yb
  have sol : u = D.P (ym.toLp y) := by
    have key : ∀ φ : D.W, ⟪D.A (D.P (ym.toLp y)), D.A φ⟫_ℝ = ⟪D.A u, D.A φ⟫_ℝ := by
      intro φ
      rw [D.weak, eq_sub_of_add_eq (eq φ), ← integral_const_mul,
        ← integral_sub ((hk.gint hγ mu φ).const_mul ℓ) (hs.gint hγ mu φ), L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ym.coeFn_toLp, D.J_ae φ] with z q j
      rw [Real.inner_apply, q, j, Pi.mul_apply]
      simp only [y]
      ring
    obtain ⟨c, pc, hc⟩ := D.control
    have z0 : ‖D.A (u - D.P (ym.toLp y))‖ = 0 := by
      rw [← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
      nth_rewrite 1 [map_sub]
      rw [inner_sub_left, key, sub_self]
    have := hc (u - D.P (ym.toLp y))
    rw [z0, mul_zero] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  refine ⟨u, ℓ, l0, D.bounded sol ⟨(ℓ * C + 1) * M + 1, ?_, ?_⟩, hu, mn u₀ h₀, ?_⟩
  · have := mul_nonneg l0 hk.p
    positivity
  · filter_upwards [yb, ym.coeFn_toLp] with z h1 h2
    rw [h2]
    linarith
  · intro v Dv t
    obtain ⟨w, h, e⟩ := D.lift_test t
    refine ⟨(hs.gint hγ mu w).congr ?_, (hk.gint hγ mu w).congr ?_, ?_⟩
    · filter_upwards [h] with z hz
      rw [hz]
    · filter_upwards [h] with z hz
      rw [hz]
    · have e1 : (∫ z in D.Ω, ⟪D.A u z, Dv z⟫_ℝ) = ⟪D.A u, D.A w⟫_ℝ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [e] with z hz
        rw [hz]
      have e2 : (∫ z in D.Ω, sg D γ z (D.J u z) * v z) =
          ∫ z, sg D γ z (D.J u z) * D.J w z ∂D.μ := by
        apply integral_congr_ae
        filter_upwards [h] with z hz
        rw [hz]
      have e3 : (∫ z in D.Ω, k z (D.J u z) * v z) =
          ∫ z, k z (D.J u z) * D.J w z ∂D.μ := by
        apply integral_congr_ae
        filter_upwards [h] with z hz
        rw [hz]
      rw [e1, e2, e3]
      exact eq w

lemma F_mono {g : ℝ → ℝ} (hg : Continuous g) (gn : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : ∫ t in (0:ℝ)..x, g t ≤ ∫ t in (0:ℝ)..y, g t := by
  have e := intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable (μ := volume) 0 y)
    (hg.intervalIntegrable 0 x)
  have p := intervalIntegral.integral_nonneg (μ := volume) hxy
    fun t ht => gn t (hx.trans ht.1)
  linarith

lemma F_ratio {g : ℝ → ℝ} (hg : Continuous g) {M : ℝ} (hM : 0 < M)
    (h2 : ∀ x ≥ M, 2 * ∫ t in (0:ℝ)..x, g t ≤ g x * x) {x y : ℝ} (hx : M ≤ x) (hxy : x ≤ y) :
    (∫ t in (0:ℝ)..x, g t) * y ^ 2 ≤ (∫ t in (0:ℝ)..y, g t) * x ^ 2 := by
  have d : ∀ s : ℝ, 0 < s → HasDerivAt (fun s => (∫ t in (0:ℝ)..s, g t) / s ^ 2)
      ((g s * s ^ 2 - (∫ t in (0:ℝ)..s, g t) * (2 * s)) / (s ^ 2) ^ 2) s := by
    intro s hs
    have q : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    exact (hg.integral_hasStrictDerivAt 0 s).hasDerivAt.div q (by positivity)
  have mo : MonotoneOn (fun s => (∫ t in (0:ℝ)..s, g t) / s ^ 2) (Ici M) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici M)
      (fun s hs => (d s (hM.trans_le hs)).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ici]
      exact fun s hs => (d s (hM.trans hs)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro s hs
      have hs' : 0 < s := hM.trans hs
      rw [(d s hs').deriv]
      refine div_nonneg ?_ (by positivity)
      have := mul_le_mul_of_nonneg_right (h2 s (le_of_lt hs)) hs'.le
      nlinarith
  have hx0 := hM.trans_le hx
  have hy0 := hx0.trans_le hxy
  have r := mo hx (hx.trans hxy) hxy
  simp only at r
  rwa [div_le_div_iff₀ (by positivity) (by positivity)] at r

lemma F_key {g : ℝ → ℝ} (hg : Continuous g) {M : ℝ} (hM : 0 < M)
    (h2 : ∀ x ≥ M, 2 * ∫ t in (0:ℝ)..x, g t ≤ g x * x) {x c : ℝ} (hx : M ≤ x) (hc : 0 < c)
    (h : IsGLB (g '' Ici x) c) : ∫ t in (0:ℝ)..x, g t ≤ c * x := by
  obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := (isGLB_lt_iff h).mp (by linarith : c < 2 * c)
  have hy' : x ≤ y := hy
  have x0 := hM.trans_le hx
  have y0 := x0.trans_le hy'
  have r := F_ratio hg hM h2 hx hy'
  have s := h2 y (hx.trans hy')
  have t := mul_le_mul_of_nonneg_right hlt.le y0.le
  have u : (∫ t in (0:ℝ)..y, g t) * x ^ 2 ≤ (c * y) * x ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have v : ((∫ t in (0:ℝ)..x, g t) * y) * y ≤ (c * x ^ 2) * y := by linarith
  have w := le_of_mul_le_mul_right v y0
  have a : c * x ^ 2 ≤ (c * x) * y := by
    have := mul_le_mul_of_nonneg_left hy' (mul_pos hc x0).le
    linarith
  exact le_of_mul_le_mul_right (w.trans a) y0

lemma F_trunc {g : ℝ → ℝ} (hg : Continuous g) (g0 : g 0 = 0) {K : ℝ} (hK : 0 ≤ K) :
    (∀ x ≤ 0, ∫ t in (0:ℝ)..x, g (max 0 (min K t)) = 0) ∧
    (∀ x, 0 ≤ x → x ≤ K → ∫ t in (0:ℝ)..x, g (max 0 (min K t)) = ∫ t in (0:ℝ)..x, g t) ∧
    (∀ x ≥ K, ∫ t in (0:ℝ)..x, g (max 0 (min K t)) =
      (∫ t in (0:ℝ)..K, g t) + g K * (x - K)) := by
  have b : ∀ x, 0 ≤ x → x ≤ K →
      ∫ t in (0:ℝ)..x, g (max 0 (min K t)) = ∫ t in (0:ℝ)..x, g t := by
    intro x h1 h2
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le h1] at ht
    rw [min_eq_right (ht.2.trans h2), max_eq_right ht.1]
  refine ⟨fun x hx => ?_, b, fun x hx => ?_⟩
  · have e : ∫ t in (0:ℝ)..x, g (max 0 (min K t)) = ∫ t in (0:ℝ)..x, (0:ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_ge hx] at ht
      rw [min_eq_right (ht.2.trans hK), max_eq_left ht.2, g0]
    rw [e]
    simp
  · have c : Continuous fun t => g (max 0 (min K t)) :=
      hg.comp (continuous_const.max (continuous_const.min continuous_id))
    have e : ∫ t in K..x, g (max 0 (min K t)) = ∫ t in K..x, g K := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hx] at ht
      rw [min_eq_left ht.1, max_eq_right hK]
    rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 K)
      (c.intervalIntegrable K x), b K hK le_rfl, e, intervalIntegral.integral_const, smul_eq_mul]
    ring

lemma scale_up {g m : ℝ → ℝ} (hg : Continuous g) (gn : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x)
    {A η p : ℝ} (hA : 0 < A) (hη : η ∈ Ioo (0:ℝ) 1) (mA : 0 < m A) (hp : 0 < p)
    (k1 : ∫ t in (0:ℝ)..(η * A), g t ≤ m A * A * η) (k2 : ∫ t in (0:ℝ)..A, g t ≤ m A * A)
    (k3 : ∀ q : ℚ, A ≤ q → ∫ t in (0:ℝ)..(q:ℝ), g t ≤ m q * q)
    (mq : ∀ x ≥ A, m x ≤ 2 * m A * (x / A) ^ (p - 1)) {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0:ℝ)..x, g t ≤ m A * A * (η + η⁻¹ * (x / A) + 2 * 2 ^ p * (x / A) ^ p) := by
  have N0 : 0 < m A * A := mul_pos mA hA
  have e0 := hη.1
  have t1 : 0 ≤ η⁻¹ * (x / A) := by positivity
  have t2 : 0 ≤ 2 * 2 ^ p * (x / A) ^ p := by positivity
  rcases le_total x (η * A) with h | h
  · refine (F_mono hg gn hx h).trans (k1.trans (mul_le_mul_of_nonneg_left ?_ N0.le))
    linarith
  rcases le_total x A with h' | h'
  · refine (F_mono hg gn hx h').trans (k2.trans (le_mul_of_one_le_right N0.le ?_))
    have : 1 ≤ η⁻¹ * (x / A) := by
      rw [inv_mul_eq_div, le_div_iff₀ e0, le_div_iff₀ hA, one_mul]
      exact h
    linarith
  · have x0 := hA.trans_le h'
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn (by linarith : x < 2 * x)
    have q0 : (0:ℝ) < q := x0.trans q1
    have Aq : A ≤ q := h'.trans q1.le
    refine (F_mono hg gn hx q1.le).trans ((k3 q Aq).trans ?_)
    have s1 : m q * q ≤ 2 * m A * (q / A) ^ (p - 1) * q :=
      mul_le_mul_of_nonneg_right (mq q Aq) q0.le
    have s2 : 2 * m A * ((q:ℝ) / A) ^ (p - 1) * q = m A * A * (2 * (q / A) ^ p) := by
      have : ((q:ℝ) / A) ^ p = (q / A) ^ (p - 1) * (q / A) := by
        rw [← Real.rpow_add_one (div_pos q0 hA).ne', sub_add_cancel]
      rw [this]
      field_simp
    have s3 : ((q:ℝ) / A) ^ p ≤ 2 ^ p * (x / A) ^ p := by
      rw [← Real.mul_rpow zero_le_two (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ hp.le
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right q2.le hA.le
    refine s1.trans (s2.le.trans (mul_le_mul_of_nonneg_left ?_ N0.le))
    linarith

lemma scale_pick {m : ℝ → ℝ} {C₀ r p A₀ : ℝ} (mp : ∀ s, 0 < s → 0 < m s) (hC : 0 ≤ C₀)
    (mg : ∀ s, 0 < s → m s ≤ C₀ * (1 + s ^ (r - 1))) (hr : 1 < r) (hp : r < p)
    (hA : 1 ≤ A₀) : ∃ A ≥ A₀, ∀ x ≥ A, m x ≤ 2 * m A * (x / A) ^ (p - 1) := by
  let q : ℝ → ℝ := fun x => m x / x ^ (p - 1)
  have qb : ∀ x ≥ A₀, q x ≤ 2 * C₀ := by
    intro x hx
    have x1 : 1 ≤ x := hA.trans hx
    have x0 := one_pos.trans_le x1
    rw [div_le_iff₀ (by positivity)]
    have a := Real.one_le_rpow x1 (by linarith : 0 ≤ p - 1)
    have b := Real.rpow_le_rpow_of_exponent_le x1 (by linarith : r - 1 ≤ p - 1)
    have c := mul_le_mul_of_nonneg_left (add_le_add a b) hC
    linarith [mg x x0]
  have bd : BddAbove (q '' Ici A₀) := ⟨2 * C₀, by rintro _ ⟨x, hx, rfl⟩; exact qb x hx⟩
  have A0 := one_pos.trans_le hA
  have q0 : 0 < q A₀ := div_pos (mp _ A0) (by positivity)
  have s0 : 0 < sSup (q '' Ici A₀) := q0.trans_le (le_csSup bd ⟨A₀, self_mem_Ici, rfl⟩)
  obtain ⟨_, ⟨A, h1, rfl⟩, h2⟩ := exists_lt_of_lt_csSup (⟨_, A₀, self_mem_Ici, rfl⟩ :
    (q '' Ici A₀).Nonempty) (half_lt_self s0)
  refine ⟨A, h1, fun x hx => ?_⟩
  have A1 : 0 < A := A0.trans_le h1
  have x0 := A1.trans_le hx
  have h3 := le_csSup bd ⟨x, le_trans h1 hx, rfl⟩
  have h4 : q x ≤ 2 * q A := by linarith
  rw [div_le_iff₀ (by positivity)] at h4
  refine h4.trans_eq ?_
  rw [Real.div_rpow x0.le A1.le]
  simp only [q]
  ring

lemma scale_tail {C₀ r p A N K x c : ℝ} (hC : 0 ≤ C₀) (hr : 1 < r) (hp : r < p) (hA : 0 < A)
    (hN : 0 < N) (hK1 : 1 ≤ K) (hK : 2 * C₀ * A ^ p / N ≤ K ^ (p - r)) (hx : K ≤ x)
    (hc : c ≤ C₀ * (1 + K ^ (r - 1))) (hc0 : 0 ≤ c) : c * (x - K) ≤ N * (x / A) ^ p := by
  have K0 := one_pos.trans_le hK1
  have x0 := K0.trans_le hx
  have a := Real.one_le_rpow hK1 (by linarith : 0 ≤ r - 1)
  have b : c ≤ 2 * C₀ * K ^ (r - 1) := by
    have := mul_le_mul_of_nonneg_left a hC
    linarith
  have d : c * (x - K) ≤ 2 * C₀ * K ^ (r - 1) * x :=
    mul_le_mul b (by linarith) (by linarith) (hc0.trans b)
  refine d.trans ?_
  have e1 : x ^ p = x ^ (p - 1) * x := by
    rw [← Real.rpow_add_one x0.ne', sub_add_cancel]
  have e2 : K ^ (p - 1) = K ^ (p - r) * K ^ (r - 1) := by
    rw [← Real.rpow_add K0]
    congr 1
    ring
  have e3 := Real.rpow_le_rpow K0.le hx (by linarith : 0 ≤ p - 1)
  rw [div_le_iff₀ hN] at hK
  have Ap : 0 < A ^ p := by positivity
  rw [Real.div_rpow x0.le hA.le, ← mul_div_assoc, le_div_iff₀ Ap, e1]
  have f1 := mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ K ^ (r - 1) * x)
  have f2 := mul_le_mul_of_nonneg_left e3 (mul_pos hN x0).le
  rw [e2] at f2
  linarith

set_option maxHeartbeats 800000 in
theorem scale (D : Dom n) {f : Space n → ℝ → ℝ} (hf : ReactionHypotheses D.Ω f) :
    ∃ p C : ℝ, 2 < p ∧ ENNReal.ofReal p < sobolevExponent n ∧ 1 ≤ C ∧
      (∀ᵐ z ∂D.μ, ∀ x ≥ 0, f z x ≤ C * (1 + x ^ (p - 1))) ∧
      ∀ η ∈ Ioo (0:ℝ) 1, ∀ T : ℝ, ∃ A N K₀ : ℝ, T ≤ A ∧ 1 ≤ A ∧ T * A ^ 2 ≤ N ∧
        ∀ K ≥ K₀, ∀ᵐ z ∂D.μ,
          (∀ x, (∫ t in (0:ℝ)..x, tr f K z t) ≤
            N * (η + C * (η⁻¹ * (max x 0 / A) + (max x 0 / A) ^ p))) ∧
          (∀ x, (∫ t in (0:ℝ)..x, tr f K z t) ≤ tr f K z x * x + C) ∧
          N ≤ ∫ t in (0:ℝ)..(2 * A), tr f K z t := by
  have hn := OMA.R_arxiv_1909_04872_R1.nonnegative_reaction hf
  have hl := OMA.R_arxiv_1909_04872_R1.eventual_linear hf
  obtain ⟨-, hc, r, a, hr, hr', ha, hgr, -, ⟨τ, β₀, -, -, hβ, hlim⟩, -, hglb, -, -⟩ := hf
  obtain ⟨C₀, C0, hC⟩ := Sing.ess_bound ha
  have gr : ∀ᵐ z ∂D.μ, ∀ x : ℝ, 0 ≤ x → f z x ≤ C₀ * (1 + x ^ (r - 1)) := by
    filter_upwards [hgr, hC] with z h1 h2 x hx
    exact (h1 x hx).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans h2)
      (by positivity))
  obtain ⟨p, hp, hp'⟩ : ∃ p : ℝ, r < p ∧ ENNReal.ofReal p < sobolevExponent n := by
    obtain ⟨q, h1, h2⟩ := exists_between hr'
    have h3 : q ≠ ⊤ := (h2.trans_le le_top).ne
    refine ⟨q.toReal, (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) h3).mp h1, ?_⟩
    rwa [ENNReal.ofReal_toReal h3]
  obtain ⟨M₀, _, h2⟩ := hlim (β₀ / 2) (half_pos hβ)
  let M := max M₀ 1
  have M1 : 1 ≤ M := le_max_right _ _
  have M0 : 0 < M := one_pos.trans_le M1
  have h2 : ∀ᵐ z ∂D.μ, ∀ x ≥ M, 2 * ∫ t in (0:ℝ)..x, f z t ≤ f z x * x := by
    filter_upwards [h2] with z hz x hx
    have x0 : 0 < x := M0.trans_le hx
    have h := (le_div_iff₀ (Real.rpow_pos_of_pos x0 τ)).mp (hz x ((le_max_left _ _).trans hx))
    have h' : 0 ≤ (β₀ - β₀ / 2) * x ^ τ := mul_nonneg (by linarith) (by positivity)
    have := h'.trans h
    simp only [primitive] at this
    linarith
  have hm : ∀ s : ℝ, ∃ m : ℝ, 0 < s → 0 < m ∧ ∀ᵐ z ∂D.μ, IsGLB (f z '' Ici s) m := by
    intro s
    by_cases h : 0 < s
    · obtain ⟨m, h1, h2⟩ := hglb s h
      exact ⟨m, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose m hm using hm
  have : (ae D.μ).NeBot := ae_restrict_neBot.mpr (D.op.measure_pos volume D.ne).ne'
  have m1 : ∀ s t : ℝ, 0 < s → s ≤ t → m s ≤ m t := by
    intro s t hs hst
    obtain ⟨z, h1, h2⟩ := ((hm s hs).2.and (hm t (hs.trans_le hst)).2).exists
    exact h2.2 fun y hy => h1.1 (image_mono (Ici_subset_Ici.mpr hst) hy)
  have m2 : ∀ s : ℝ, 0 < s → m s ≤ C₀ * (1 + s ^ (r - 1)) := by
    intro s hs
    obtain ⟨z, h1, h2⟩ := ((hm s hs).2.and gr).exists
    exact (h1.1 ⟨s, self_mem_Ici, rfl⟩).trans (h2 s hs.le)
  have key : ∀ x ≥ M, ∀ᵐ z ∂D.μ, ∫ t in (0:ℝ)..x, f z t ≤ m x * x := by
    intro x hx
    have x0 : 0 < x := M0.trans_le hx
    filter_upwards [hc, h2, (hm x x0).2] with z h1 h2 h3
    exact F_key h1.1 M0 h2 hx (hm x x0).1 h3
  have mM := (hm M M0).1
  have p0 : 0 < p := by linarith
  refine ⟨p, 1 + 2 * C₀ + (2 * 2 ^ p + 1) + m M * M, by linarith, hp', ?_, ?_, ?_⟩
  · have : 0 ≤ (2:ℝ) * 2 ^ p := by positivity
    have := mul_pos mM M0
    linarith
  · filter_upwards [gr] with z hz x hx
    have q1 : x ^ (r - 1) ≤ 1 + x ^ (p - 1) := by
      rcases le_total x 1 with h | h
      · have := Real.rpow_le_one hx h (by linarith : 0 ≤ r - 1)
        have : 0 ≤ x ^ (p - 1) := by positivity
        linarith
      · have := Real.rpow_le_rpow_of_exponent_le h (by linarith : r - 1 ≤ p - 1)
        linarith
    have q2 : 0 ≤ x ^ (p - 1) := by positivity
    have q3 : C₀ * (1 + x ^ (r - 1)) ≤ 2 * C₀ * (1 + x ^ (p - 1)) := by
      have := mul_le_mul_of_nonneg_left q1 C0
      have := mul_nonneg C0 q2
      linarith
    refine (hz x hx).trans (q3.trans (mul_le_mul_of_nonneg_right ?_ (by linarith)))
    have : 0 ≤ (2:ℝ) * 2 ^ p := by positivity
    have := mul_pos mM M0
    linarith
  · intro η hη T
    obtain ⟨S, S0, hS⟩ := hl |T|
    have e0 := hη.1
    obtain ⟨A, hA, hq⟩ := scale_pick (m := m) (A₀ := max (max |T| 1) (max (M / η) S))
      (fun s hs => (hm s hs).1) C0 m2 (by linarith) hp ((le_max_right _ _).trans (le_max_left _ _))
    have AT : |T| ≤ A := ((le_max_left _ _).trans (le_max_left _ _)).trans hA
    have A1 : 1 ≤ A := ((le_max_right _ _).trans (le_max_left _ _)).trans hA
    have AM : M ≤ η * A := by
      have := ((le_max_left _ _).trans (le_max_right _ _)).trans hA
      rwa [div_le_iff₀' e0] at this
    have AS : S ≤ A := ((le_max_right _ _).trans (le_max_right _ _)).trans hA
    have A0 : 0 < A := one_pos.trans_le A1
    have eA : η * A ≤ A := by nlinarith [hη.2]
    have MA : M ≤ A := AM.trans eA
    have mA := (hm A A0).1
    have N0 : 0 < m A * A := mul_pos mA A0
    have TA : |T| * A ≤ m A := by
      obtain ⟨z, h1, h2⟩ := ((hm A A0).2.and hS).exists
      refine h1.2 ?_
      rintro _ ⟨y, hy, rfl⟩
      exact (mul_le_mul_of_nonneg_left hy (abs_nonneg T)).trans (h2 y (AS.trans hy))
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
      ((tendsto_rpow_atTop (by linarith : 0 < p - r)).eventually_ge_atTop
        (2 * C₀ * A ^ p / (m A * A)))
    have kq : ∀ᵐ z ∂D.μ, ∀ q : ℚ, A ≤ q → ∫ t in (0:ℝ)..(q:ℝ), f z t ≤ m q * q := by
      refine ae_all_iff.mpr fun q => ?_
      by_cases h : A ≤ (q:ℝ)
      · filter_upwards [key q (MA.trans h)] with z hz _ using hz
      · exact ae_of_all _ fun z h' => absurd h' h
    refine ⟨A, m A * A, max K₁ (2 * A), (le_abs_self T).trans AT, A1, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (le_abs_self T) A0.le).trans
        TA) A0.le
      linarith
    intro K hK
    have K2 : 2 * A ≤ K := (le_max_right _ _).trans hK
    have hK' := hK₁ K ((le_max_left _ _).trans hK)
    have K1 : 1 ≤ K := by linarith
    have K0 : 0 ≤ K := by linarith
    have MK : M ≤ K := by linarith
    filter_upwards [hc, hn, h2, gr, key _ AM, key A MA, key M le_rfl, kq, (hm A A0).2]
      with z z1 z2 z3 z4 z5 z6 z7 z8 z9
    obtain ⟨t1, t2, t3⟩ := F_trunc z1.1 z1.2 K0
    have up := fun x (hx : 0 ≤ x) => scale_up (m := m) z1.1 z2 A0 hη mA p0
      (z5.trans (by
        have := mul_le_mul_of_nonneg_right (m1 _ A (M0.trans_le AM) eA) (M0.trans_le AM).le
        linarith)) z6 z8 hq hx
    have g0 : 0 ≤ ∫ t in (0:ℝ)..A, f z t :=
      intervalIntegral.integral_nonneg A0.le fun t ht => z2 t ht.1
    have cc : 0 ≤ m M * M := (mul_pos mM M0).le
    have cp : 0 ≤ (2:ℝ) * 2 ^ p := by positivity
    have gK : 0 ≤ f z K := z2 K K0
    unfold tr
    refine ⟨fun x => ?_, fun x => ?_, ?_⟩
    · rcases le_total x 0 with h | h
      · rw [t1 x h, max_eq_right h, zero_div, Real.zero_rpow p0.ne', mul_zero, add_zero, mul_zero,
          add_zero]
        exact mul_nonneg N0.le e0.le
      rw [max_eq_left h]
      have w1 : 0 ≤ η⁻¹ * (x / A) := by positivity
      have w2 : 0 ≤ (x / A) ^ p := by positivity
      have last : m A * A * (η + η⁻¹ * (x / A) + 2 * 2 ^ p * (x / A) ^ p) +
          m A * A * (x / A) ^ p ≤ m A * A * (η + (1 + 2 * C₀ + (2 * 2 ^ p + 1) + m M * M) *
            (η⁻¹ * (x / A) + (x / A) ^ p)) := by
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ N0.le
        have v1 := mul_nonneg (by linarith : 0 ≤ 2 * C₀ + (2 * 2 ^ p + 1) + m M * M) w1
        have v2 := mul_nonneg (by linarith : 0 ≤ 1 + 2 * C₀ + m M * M) w2
        linarith
      refine le_trans ?_ last
      rcases le_total x K with h' | h'
      · rw [t2 x h h']
        have := mul_nonneg N0.le w2
        linarith [up x h]
      · rw [t3 x h']
        exact add_le_add ((F_mono z1.1 z2 K0 h').trans (up x h))
          (scale_tail C0 (by linarith) hp A0 N0 K1 hK' h' (z4 K K0) gK)
    · rcases le_total x 0 with h | h
      · rw [t1 x h, min_eq_right (h.trans K0), max_eq_left h, z1.2, zero_mul]
        linarith
      rcases le_total x K with h' | h'
      · rw [t2 x h h', min_eq_right h', max_eq_right h]
        have v := mul_nonneg (z2 x h) h
        rcases le_total x M with h'' | h''
        · have := F_mono z1.1 z2 h h''
          linarith
        · have w := z3 x h''
          linarith
      · rw [t3 x h', min_eq_left h', max_eq_right K0]
        have w := z3 K MK
        have v := mul_nonneg gK K0
        linarith
    · rw [t2 (2 * A) (by linarith) K2]
      have e := intervalIntegral.integral_interval_sub_left
        (z1.1.intervalIntegrable (μ := volume) 0 (2 * A)) (z1.1.intervalIntegrable 0 A)
      have i := intervalIntegral.integral_mono_on (μ := volume) (by linarith : A ≤ 2 * A)
        ((continuous_const (y := m A)).intervalIntegrable A (2 * A))
        (z1.1.intervalIntegrable A (2 * A)) fun t ht => z9.1 ⟨t, ht.1, rfl⟩
      rw [intervalIntegral.integral_const, smul_eq_mul] at i
      linarith

section Helper2
open Sing (grad)
open OMA.P_arxiv_1909_04872_R1_H1_R1_H1 (laplacian coordDeriv gradient_apply
  exists_smooth_defining_fn ibp_hasZeroTraceGradient
  hasZeroTraceGradient_of_contDiff_compactSupport contDiff_gradient continuous_laplacian
  laplacian_add laplacian_const_mul laplacian_exp_barrier exists_core_barrier exists_scale_barrier)

lemma zt_congr {D : Dom n} {v v' : Space n → ℝ} {V V' : Space n → Space n}
    (h : HasZeroTraceGradient D.Ω v V) (a : v =ᵐ[D.μ] v') (b : V =ᵐ[D.μ] V') :
    HasZeroTraceGradient D.Ω v' V' := by
  obtain ⟨m, p, t⟩ := h
  refine ⟨m.ae_eq a, p.ae_eq b, fun ε hε => ?_⟩
  obtain ⟨φ, c, k, s, x, y⟩ := t ε hε
  refine ⟨φ, c, k, s, ?_, ?_⟩
  · refine lt_of_eq_of_lt (eLpNorm_congr_ae ?_) x
    filter_upwards [a] with z hz
    rw [hz]
  · refine lt_of_eq_of_lt (eLpNorm_congr_ae ?_) y
    filter_upwards [b] with z hz
    rw [hz]

lemma zt_lin {D : Dom n} (a b : ℝ) {u v : Space n → ℝ} {U V : Space n → Space n}
    (hu : HasZeroTraceGradient D.Ω u U) (hv : HasZeroTraceGradient D.Ω v V) :
    HasZeroTraceGradient D.Ω (fun z => a * u z + b * v z) (fun z => a • U z + b • V z) := by
  obtain ⟨x, x1, x2⟩ := D.lift_test hu
  obtain ⟨y, y1, y2⟩ := D.lift_test hv
  have j : D.J (a • x + b • y) = a • D.J x + b • D.J y := by rw [map_add, map_smul, map_smul]
  have k : D.A (a • x + b • y) = a • D.A x + b • D.A y := by rw [map_add, map_smul, map_smul]
  refine zt_congr (D.zero_trace (a • x + b • y)) ?_ ?_
  · rw [j]
    filter_upwards [Lp.coeFn_add (a • D.J x) (b • D.J y), Lp.coeFn_smul a (D.J x),
      Lp.coeFn_smul b (D.J y), x1, y1] with z h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, h5, smul_eq_mul, smul_eq_mul]
  · rw [k]
    filter_upwards [Lp.coeFn_add (a • D.A x) (b • D.A y), Lp.coeFn_smul a (D.A x),
      Lp.coeFn_smul b (D.A y), x2, y2] with z h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, h5]

lemma inner_int {D : Dom n} {U V : Space n → Space n} (hU : MemLp U 2 D.μ) (hV : MemLp V 2 D.μ) :
    Integrable (fun z => ⟪U z, V z⟫_ℝ) D.μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hU.toLp U) (hV.toLp V)).congr ?_
  filter_upwards [hU.coeFn_toLp, hV.coeFn_toLp] with z a b
  rw [a, b]

lemma cont_memLp (D : Dom n) {E : Type} [NormedAddCommGroup E] {f : Space n → E}
    (h : Continuous f) (p : ℝ≥0∞) : MemLp f p D.μ := by
  obtain ⟨B, hB⟩ := D.cp.exists_bound_of_continuousOn h.continuousOn
  exact MemLp.of_bound h.aestronglyMeasurable B (D.ae.mono fun z hz => hB z (subset_closure hz))

lemma src_lin {D : Dom n} (a b : ℝ) {u v p q : Space n → ℝ} {U V : Space n → Space n}
    (hu : Src D u p U) (hv : Src D v q V) :
    Src D (fun z => a * u z + b * v z) (fun z => a * p z + b * q z)
      (fun z => a • U z + b • V z) := by
  refine ⟨zt_lin a b hu.1 hv.1, fun w W hw => ?_⟩
  obtain ⟨i1, e1⟩ := hu.2 w W hw
  obtain ⟨i2, e2⟩ := hv.2 w W hw
  have j1 := inner_int hu.1.2.1 hw.2.1
  have j2 := inner_int hv.1.2.1 hw.2.1
  refine ⟨((i1.const_mul a).add (i2.const_mul b)).congr (.of_forall fun z => ?_), ?_⟩
  · simp only [Pi.add_apply]
    ring
  · calc (∫ z in D.Ω, ⟪a • U z + b • V z, W z⟫_ℝ)
        = ∫ z in D.Ω, (a * ⟪U z, W z⟫_ℝ + b * ⟪V z, W z⟫_ℝ) := by
          congr 1
          funext z
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      _ = a * (∫ z in D.Ω, p z * w z) + b * ∫ z in D.Ω, q z * w z := by
          rw [integral_add (j1.const_mul a) (j2.const_mul b), integral_const_mul,
            integral_const_mul, e1, e2]
      _ = _ := by
          rw [← integral_const_mul, ← integral_const_mul,
            ← integral_add (i1.const_mul a) (i2.const_mul b)]
          congr 1
          funext z
          ring

lemma src_smooth {D : Dom n} {ζ : Space n → ℝ} (c : ContDiff ℝ 2 ζ)
    (h : HasZeroTraceGradient D.Ω ζ (grad ζ)) :
    Src D ζ (fun z => -laplacian ζ z) (grad ζ) := by
  refine ⟨h, fun v V hv =>
    ⟨(cont_memLp D (continuous_laplacian c).neg 2).integrable_mul hv.1, ?_⟩⟩
  have e := ibp_hasZeroTraceGradient D.hn D.op D.bd hv c
  calc (∫ z in D.Ω, ⟪grad ζ z, V z⟫_ℝ) = ∫ z in D.Ω, ⟪V z, grad ζ z⟫_ℝ := by
        congr 1
        funext z
        exact real_inner_comm _ _
    _ = _ := e
    _ = _ := by
        rw [← integral_neg]
        congr 1
        funext z
        ring

lemma src_solve {D : Dom n} {q : Space n → ℝ} (m : MemLp (fun z => D.d z * q z) 2 D.μ) :
    Src D (D.J (D.P (m.toLp _))) q (D.A (D.P (m.toLp _))) := by
  refine ⟨D.zero_trace _, fun v V hv => ?_⟩
  obtain ⟨w, h, e⟩ := D.lift_test hv
  refine ⟨Sing.Data.weighted_integrable h m, ?_⟩
  calc (∫ z in D.Ω, ⟪D.A (D.P (m.toLp _)) z, V z⟫_ℝ) = ⟪D.A (D.P (m.toLp _)), D.A w⟫_ℝ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [e] with x hx
        rw [hx]
    _ = ⟪m.toLp _, D.B w⟫_ℝ := D.weak _ _
    _ = _ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [m.coeFn_toLp, h, D.J_ae w] with x k hx j
        rw [Real.inner_apply, k, ← hx, j, Pi.mul_apply]
        ring

def sp (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, Real.smoothTransition s

lemma sp_i (a b : ℝ) : IntervalIntegrable Real.smoothTransition volume a b :=
  Real.smoothTransition.continuous.intervalIntegrable _ _

lemma sp_d (t : ℝ) : HasDerivAt sp (Real.smoothTransition t) t :=
  intervalIntegral.integral_hasDerivAt_right (sp_i _ _)
    Real.smoothTransition.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    Real.smoothTransition.continuous.continuousAt

lemma sp_e : deriv sp = Real.smoothTransition := funext fun t => (sp_d t).deriv

lemma sp_c : ContDiff ℝ (↑(⊤ : ℕ∞)) sp :=
  contDiff_infty_iff_deriv.mpr ⟨fun t => (sp_d t).differentiableAt, by
    rw [sp_e]
    exact Real.smoothTransition.contDiff⟩

lemma sp_z {t : ℝ} (h : t ≤ 0) : sp t = 0 := by
  have k : EqOn Real.smoothTransition (fun _ => 0) (uIcc 0 t) := by
    rw [uIcc_of_ge h]
    exact fun s hs => Real.smoothTransition.zero_of_nonpos hs.2
  unfold sp
  rw [intervalIntegral.integral_congr k]
  simp

lemma sp_p {t : ℝ} (h : 0 < t) : 0 < sp t :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (sp_i _ _)
    (fun _ hx => Real.smoothTransition.pos_of_pos hx.1) h

lemma sp_n (t : ℝ) : 0 ≤ sp t := by
  rcases le_or_gt t 0 with h | h
  · exact (sp_z h).ge
  · exact (sp_p h).le

lemma sp_up {t a : ℝ} (h : t ≤ a) (h0 : 0 ≤ a) : sp t ≤ a := by
  rcases le_or_gt t 0 with k | k
  · rw [sp_z k]
    exact h0
  · refine le_trans ?_ h
    have := intervalIntegral.integral_mono_on k.le (sp_i 0 t)
      (continuous_const.intervalIntegrable (μ := volume) 0 t)
      (fun x _ => Real.smoothTransition.le_one x)
    simpa [sp] using this

lemma sp_ge {t : ℝ} (h : 1 ≤ t) : t - 1 ≤ sp t := by
  have k : EqOn Real.smoothTransition (fun _ => 1) (uIcc 1 t) := by
    rw [uIcc_of_le h]
    exact fun s hs => Real.smoothTransition.one_of_one_le hs.1
  have s := sp_n 1
  unfold sp at s ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals (sp_i 0 1) (sp_i 1 t),
    intervalIntegral.integral_congr k, intervalIntegral.integral_const]
  simpa using s

theorem comparison (D : Dom n) {U q : Space n → ℝ} {DU : Space n → Space n}
    (h : Src D U q DU) (hq : ∀ᵐ z ∂D.μ, 0 < U z → q z ≤ 0) : ∀ᵐ z ∂D.μ, U z ≤ 0 := by
  obtain ⟨x, x1, x2⟩ := D.lift_test h.1
  obtain ⟨w, w1, w2⟩ := Dom.chain x sp_c (sp_z le_rfl) (fun t => by
    rw [sp_e, abs_of_nonneg (Real.smoothTransition.nonneg t)]
    linarith [Real.smoothTransition.le_one t])
  obtain ⟨i, e⟩ := h.2 _ _ (D.zero_trace w)
  have r : ∫ z in D.Ω, q z * D.J w z ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [hq, w1, x1] with z hz a b
    rw [a, Function.comp_apply, b]
    rcases le_or_gt (U z) 0 with k | k
    · simp [sp_z k]
    · exact mul_nonpos_of_nonpos_of_nonneg (hz k) (sp_n _)
  have l : ‖D.A w‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine le_trans ?_ (e.le.trans r)
    refine integral_mono_ae (L2.integrable_inner _ _) (inner_int h.1.2.1 (Lp.memLp _)) ?_
    filter_upwards [w2, x1, x2] with z a b c
    rw [a, b, c, sp_e, real_inner_smul_left, real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left real_inner_self_nonneg
      (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _)
  have z0 : D.A w = 0 :=
    norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (le_antisymm l (sq_nonneg _)))
  obtain ⟨C, hC, k⟩ := D.control
  have w0 : w = 0 := norm_le_zero_iff.mp (by simpa [z0] using k w)
  rw [w0, map_zero] at w1
  filter_upwards [w1, x1, Lp.coeFn_zero ℝ 2 D.μ] with z a b c
  by_contra hh
  have g := sp_p (not_le.mp hh)
  rw [c, Function.comp_apply, b, Pi.zero_apply] at a
  exact g.ne a

lemma zt_lim {D : Dom n} {f : ℕ → Space n → ℝ} {F : ℕ → Space n → Space n}
    {v : Space n → ℝ} {V : Space n → Space n}
    (h : ∀ j, HasZeroTraceGradient D.Ω (f j) (F j)) {B : ℝ}
    (m : MemLp v 2 D.μ) (M : MemLp V 2 D.μ)
    (b : ∀ j, ∀ᵐ z ∂D.μ, ‖f j z - v z‖ ≤ B ∧ ‖F j z - V z‖ ≤ B)
    (t : ∀ᵐ z ∂D.μ, Tendsto (fun j => f j z) atTop (𝓝 (v z)) ∧
      Tendsto (fun j => F j z) atTop (𝓝 (V z))) :
    HasZeroTraceGradient D.Ω v V := by
  have a := Sing.tend_L2 (fun j => (h j).1) m (memLp_const B)
    (fun j => (b j).mono fun z hz => hz.1) (t.mono fun z hz => hz.1)
  have c := Sing.tend_L2 (fun j => (h j).2.1) M (memLp_const B)
    (fun j => (b j).mono fun z hz => hz.2) (t.mono fun z hz => hz.2)
  have k : (m.toLp v, M.toLp V) ∈ range (D.J.prod D.A) := by
    refine D.closed_pair.closure_subset (mem_closure_of_tendsto (a.prodMk_nhds c)
      (Eventually.of_forall fun j => ?_))
    obtain ⟨x, x1, x2⟩ := D.lift_test (h j)
    refine ⟨x, Prod.ext ?_ ?_⟩
    · exact Lp.ext (x1.trans (MemLp.coeFn_toLp (h j).1).symm)
    · exact Lp.ext (x2.trans (MemLp.coeFn_toLp (h j).2.1).symm)
  obtain ⟨x, hx⟩ := k
  have p : D.J x = m.toLp v := congrArg Prod.fst hx
  have q : D.A x = M.toLp V := congrArg Prod.snd hx
  exact zt_congr (D.zero_trace x) (by rw [p]; exact m.coeFn_toLp) (by rw [q]; exact M.coeFn_toLp)

lemma grad_lin {u v : Space n → ℝ} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (K : ℝ)
    (z : Space n) : grad (fun z => u z + K * v z) z = grad u z + K • grad v z := by
  have e : fderiv ℝ (fun z => u z + K * v z) z = fderiv ℝ u z + K • fderiv ℝ v z :=
    ((hu z).hasFDerivAt.add ((hv z).hasFDerivAt.const_mul K)).fderiv
  ext i
  simp [grad, OMA.S_arxiv_1909_04872.gradient, e]

lemma zt_pos {D : Dom n} {ψ : Space n → ℝ} (c : ContDiff ℝ 2 ψ) {C : ℝ}
    (b : ∀ z ∈ D.Ω, 0 < ψ z ∧ ψ z ≤ C * D.d z) : HasZeroTraceGradient D.Ω ψ (grad ψ) := by
  have cl : ∀ z ∈ closure D.Ω, ψ z ≤ C * D.d z := fun z hz =>
    closure_minimal (fun y hy => (b y hy).2)
      (isClosed_le c.continuous (continuous_const.mul D.dc)) hz
  obtain ⟨B₁, hB₁⟩ := D.cp.exists_bound_of_continuousOn c.continuous.continuousOn
  have cg : Continuous (grad ψ) := (contDiff_gradient (k := 1) c).continuous
  obtain ⟨B₂, hB₂⟩ := D.cp.exists_bound_of_continuousOn cg.continuousOn
  let F : ℕ → ℝ → ℝ := fun j t => sp (((j:ℝ) + 1) * t - 1) / ((j:ℝ) + 1)
  have jp (j : ℕ) : (0:ℝ) < (j:ℝ) + 1 := by positivity
  have Fd (j : ℕ) (t : ℝ) :
      HasDerivAt (F j) (Real.smoothTransition (((j:ℝ) + 1) * t - 1)) t := by
    have h := ((sp_d (((j:ℝ) + 1) * t - 1)).comp t
      (((hasDerivAt_id t).const_mul ((j:ℝ) + 1)).sub_const 1)).div_const ((j:ℝ) + 1)
    have e : Real.smoothTransition (((j:ℝ) + 1) * t - 1) * (((j:ℝ) + 1) * 1) / ((j:ℝ) + 1) =
        Real.smoothTransition (((j:ℝ) + 1) * t - 1) := by
      rw [mul_one, mul_div_cancel_right₀ _ (jp j).ne']
    exact h.congr_deriv e
  have Fc (j : ℕ) : ContDiff ℝ 1 (F j) :=
    ((sp_c.of_le (by simp)).comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).div_const _
  let f : ℕ → Space n → ℝ := fun j => D.Ω.indicator (F j ∘ ψ)
  have key (j : ℕ) : HasZeroTraceGradient D.Ω (f j) (grad (f j)) := by
    let K := closure D.Ω ∩ {z | 1 / ((j:ℝ) + 1) ≤ ψ z}
    have Kc : IsCompact K := D.cp.inter_right (isClosed_le continuous_const c.continuous)
    have Ks : K ⊆ D.Ω := by
      intro z hz
      by_contra hn
      have fr : z ∈ frontier D.Ω := ⟨hz.1, by rwa [D.op.interior_eq]⟩
      have d0 : D.d z = 0 := Metric.infDist_zero_of_mem fr
      have l := cl z hz.1
      rw [d0, mul_zero] at l
      have h2 : 1 / ((j:ℝ) + 1) ≤ ψ z := hz.2
      have h3 : (0:ℝ) < 1 / ((j:ℝ) + 1) := by positivity
      linarith
    have z0 : ∀ z, z ∉ K → f j z = 0 := by
      intro z hz
      by_cases h : z ∈ D.Ω
      · have l : ψ z < 1 / ((j:ℝ) + 1) := by
          by_contra hh
          exact hz ⟨subset_closure h, not_lt.mp hh⟩
        rw [lt_div_iff₀ (jp j)] at l
        simp only [f, indicator_of_mem h, Function.comp_apply, F]
        rw [sp_z (by linarith), zero_div]
      · exact indicator_of_notMem h _
    have ts : tsupport (f j) ⊆ K :=
      closure_minimal (fun z hz => by_contra fun hh => hz (z0 z hh)) Kc.isClosed
    have cd : ContDiff ℝ 1 (f j) := by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases h : z ∈ D.Ω
      · refine ((Fc j).comp (c.of_le (by norm_num))).contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [D.op.mem_nhds h] with y hy
        exact indicator_of_mem hy _
      · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [Kc.isClosed.isOpen_compl.mem_nhds (fun hh => h (Ks hh))] with y hy
        exact z0 y hy
    exact hasZeroTraceGradient_of_contDiff_compactSupport D.op D.bd cd
      (Kc.of_isClosed_subset (isClosed_tsupport _) ts) (ts.trans Ks)
  have gr (j : ℕ) (z : Space n) (h : z ∈ D.Ω) : grad (f j) z =
      Real.smoothTransition (((j:ℝ) + 1) * ψ z - 1) • grad ψ z := by
    have e : f j =ᶠ[𝓝 z] F j ∘ ψ := by
      filter_upwards [D.op.mem_nhds h] with y hy
      exact indicator_of_mem hy _
    have k : fderiv ℝ (F j ∘ ψ) z =
        Real.smoothTransition (((j:ℝ) + 1) * ψ z - 1) • fderiv ℝ ψ z :=
      ((Fd j (ψ z)).comp_hasFDerivAt z (c.differentiable (by norm_num) z).hasFDerivAt).fderiv
    ext i
    simp [grad, OMA.S_arxiv_1909_04872.gradient, e.fderiv_eq, k]
  have fv (j : ℕ) (z : Space n) (h : z ∈ D.Ω) :
      f j z = sp (((j:ℝ) + 1) * ψ z - 1) / ((j:ℝ) + 1) := indicator_of_mem h _
  refine zt_lim key (B := max B₁ B₂) (cont_memLp D c.continuous 2) (cont_memLp D cg 2) ?_ ?_
  · intro j
    filter_upwards [D.ae] with z hz
    have p := (b z hz).1
    constructor
    · refine le_trans ?_ ((hB₁ z (subset_closure hz)).trans (le_max_left _ _))
      rw [fv j z hz, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos p, abs_le]
      have u1 : sp (((j:ℝ) + 1) * ψ z - 1) / ((j:ℝ) + 1) ≤ ψ z := by
        rw [div_le_iff₀ (jp j)]
        have := mul_pos (jp j) p
        exact sp_up (by linarith) (by linarith)
      have u2 : 0 ≤ sp (((j:ℝ) + 1) * ψ z - 1) / ((j:ℝ) + 1) := div_nonneg (sp_n _) (jp j).le
      constructor <;> linarith
    · refine le_trans ?_ ((hB₂ z (subset_closure hz)).trans (le_max_right _ _))
      rw [gr j z hz, show ∀ (a : ℝ) (g : Space n), a • g - g = (a - 1) • g from
        fun a g => by rw [sub_smul, one_smul], norm_smul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [Real.smoothTransition.nonneg (((j:ℝ) + 1) * ψ z - 1),
        Real.smoothTransition.le_one (((j:ℝ) + 1) * ψ z - 1)]
  · filter_upwards [D.ae] with z hz
    have p := (b z hz).1
    have ev : ∀ᶠ j : ℕ in atTop, 2 / ψ z ≤ (j:ℝ) + 1 := by
      filter_upwards [eventually_ge_atTop ⌈2 / ψ z⌉₊] with j hj
      have := (Nat.le_ceil (2 / ψ z)).trans (Nat.cast_le.mpr hj)
      linarith
    constructor
    · have l1 : Tendsto (fun j : ℕ => ψ z - 2 * (1 / ((j:ℝ) + 1))) atTop (𝓝 (ψ z)) := by
        simpa using tendsto_const_nhds.sub
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l1 tendsto_const_nhds ?_ ?_
      · filter_upwards [ev] with j hj
        rw [div_le_iff₀ p] at hj
        have s := sp_ge (show 1 ≤ ((j:ℝ) + 1) * ψ z - 1 by linarith)
        have q := jp j
        rw [fv j z hz, le_div_iff₀ q]
        have : (ψ z - 2 * (1 / ((j:ℝ) + 1))) * ((j:ℝ) + 1) = ((j:ℝ) + 1) * ψ z - 2 := by
          field_simp
        linarith
      · filter_upwards with j
        rw [fv j z hz, div_le_iff₀ (jp j)]
        have := mul_pos (jp j) p
        exact sp_up (by linarith) (by linarith)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [ev] with j hj
      rw [div_le_iff₀ p] at hj
      rw [gr j z hz, Real.smoothTransition.one_of_one_le (by linarith), one_smul]

lemma zt_abs {D : Dom n} {ψ : Space n → ℝ} (c : ContDiff ℝ 2 ψ) {C : ℝ}
    (b : ∀ z ∈ D.Ω, |ψ z| ≤ C * D.d z) : HasZeroTraceGradient D.Ω ψ (grad ψ) := by
  obtain ⟨φ, c₀, C₀, c₁, M₀, δ₀, hc₀, hC₀, hc₁, hM₀, hδ₀, cd, -, bd, -, -⟩ :=
    exists_smooth_defining_fn D.hn D.reg
  replace bd : ∀ z ∈ D.Ω, c₀ * D.d z ≤ φ z ∧ φ z ≤ C₀ * D.d z := bd
  let K := (|C| + 1) / c₀
  have hK : 0 < K := by positivity
  have kc : K * c₀ = |C| + 1 := div_mul_cancel₀ _ hc₀.ne'
  have p0 := zt_pos cd (C := C₀) (fun z hz =>
    ⟨lt_of_lt_of_le (mul_pos hc₀ (D.pos hz)) (bd z hz).1, (bd z hz).2⟩)
  have p1 := zt_pos (D := D) (ψ := fun z => ψ z + K * φ z) (c.add (contDiff_const.mul cd))
    (C := C + K * C₀) (fun z hz => by
      have d0 := D.pos hz
      obtain ⟨l, r⟩ := abs_le.mp (b z hz)
      have s := mul_le_mul_of_nonneg_left (bd z hz).1 hK.le
      have t := mul_le_mul_of_nonneg_left (bd z hz).2 hK.le
      rw [← mul_assoc, kc] at s
      have := mul_le_mul_of_nonneg_right (le_abs_self C) d0.le
      constructor <;> nlinarith)
  refine zt_congr (zt_lin 1 (-K) p1 p0) (.of_forall fun z => ?_) (.of_forall fun z => ?_)
  · change 1 * (ψ z + K * φ z) + -K * φ z = ψ z
    ring
  · change (1:ℝ) • grad (fun z => ψ z + K * φ z) z + (-K) • grad φ z = grad ψ z
    rw [grad_lin (c.differentiable (by norm_num)) (cd.differentiable (by norm_num)), one_smul,
      neg_smul, add_neg_cancel_right]

theorem collar (D : Dom n) : ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
    ∀ (u q : Space n → ℝ) (Du : Space n → Space n), Src D u q Du → (∀ᵐ z ∂D.μ, 0 ≤ q z) →
    ∀ M : ℝ, 0 ≤ M → (∀ᵐ z ∂D.μ, δ ≤ D.d z → M ≤ u z) → ∀ᵐ z ∂D.μ, c * M * D.d z ≤ u z := by
  obtain ⟨ψ, c₀, C₀, c₁, M₀, δ₀, hc₀, hC₀, hc₁, hM₀, hδ₀, cd, -, bd, gd, ld⟩ :=
    exists_smooth_defining_fn D.hn D.reg
  replace bd : ∀ z ∈ D.Ω, c₀ * D.d z ≤ ψ z ∧ ψ z ≤ C₀ * D.d z := bd
  replace gd : ∀ z ∈ D.Ω, D.d z ≤ δ₀ → c₁ ≤ ‖grad ψ z‖ := gd
  obtain ⟨B, hB⟩ := D.cp.exists_bound_of_continuousOn cd.continuous.continuousOn
  have pp : ∀ z ∈ D.Ω, 0 < ψ z := fun z hz =>
    lt_of_lt_of_le (mul_pos hc₀ (D.pos hz)) (bd z hz).1
  have pB : ∀ z ∈ D.Ω, ψ z ≤ B := fun z hz =>
    (le_abs_self _).trans (hB z (subset_closure hz))
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℝ, 0 < k ∧ k * c₁ ^ 2 = M₀ :=
    ⟨M₀ / c₁ ^ 2, by positivity, by field_simp⟩
  obtain ⟨S, hS, eS⟩ : ∃ S : ℝ, 0 < S ∧ S = Real.exp (k * B) := ⟨_, Real.exp_pos _, rfl⟩
  let β : Space n → ℝ := fun z => -(1 / S) * (1 - Real.exp (- -k * ψ z))
  have βc : ContDiff ℝ 2 β :=
    contDiff_const.mul (contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul cd)))
  have βe (z) : β z = (Real.exp (k * ψ z) - 1) / S := by
    change -(1 / S) * (1 - Real.exp (- -k * ψ z)) = _
    rw [neg_neg]
    ring
  have lap (z) : laplacian β z = -(1 / S) * Real.exp (- -k * ψ z) *
      (-k * laplacian ψ z - (-k) ^ 2 * ‖grad ψ z‖ ^ 2) := laplacian_exp_barrier cd z
  have ex : ∀ z ∈ D.Ω, Real.exp (k * ψ z) ≤ S := fun z hz => by
    rw [eS]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pB z hz) hk.le)
  have b1 : ∀ z ∈ D.Ω, k * c₀ / S * D.d z ≤ β z := fun z hz => by
    rw [βe, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hS.le
    have := mul_le_mul_of_nonneg_left (bd z hz).1 hk.le
    linarith [Real.add_one_le_exp (k * ψ z)]
  have b2 : ∀ z ∈ D.Ω, β z ≤ 1 := fun z hz => by
    rw [βe, div_le_one hS]
    linarith [ex z hz]
  have b3 : ∀ z ∈ D.Ω, β z ≤ k * C₀ * D.d z := fun z hz => by
    have x0 : 0 < k * ψ z := mul_pos hk (pp z hz)
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(k * ψ z)))
      (Real.exp_pos (k * ψ z)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
    have h2 := mul_le_mul_of_nonneg_left (ex z hz) x0.le
    have h3 := mul_le_mul_of_nonneg_left (bd z hz).2 hk.le
    have h4 : β z ≤ k * ψ z := by
      rw [βe, div_le_iff₀ hS]
      linarith
    linarith
  have pz : ∀ z ∈ D.Ω, 0 < β z := fun z hz =>
    lt_of_lt_of_le (mul_pos (by positivity) (D.pos hz)) (b1 z hz)
  have ls : ∀ z ∈ D.Ω, D.d z ≤ δ₀ → 0 ≤ laplacian β z := fun z hz h => by
    have g2 : c₁ ^ 2 ≤ ‖grad ψ z‖ ^ 2 := pow_le_pow_left₀ hc₁.le (gd z hz h) 2
    have l2 := (abs_le.mp (ld z hz)).1
    have g3 := mul_le_mul_of_nonneg_left g2 hk.le
    have e : laplacian β z = (1 / S) * Real.exp (- -k * ψ z) *
        (k * (laplacian ψ z + k * ‖grad ψ z‖ ^ 2)) := by
      rw [lap]
      ring
    rw [e]
    exact mul_nonneg (by positivity) (mul_nonneg hk.le (by linarith))
  have sβ := src_smooth βc (zt_pos βc (fun z hz => ⟨pz z hz, b3 z hz⟩))
  refine ⟨δ₀, k * c₀ / S, hδ₀, by positivity, fun u q Du h hq M hM hu => ?_⟩
  have co := comparison D (src_lin M (-1) sβ h) (by
    filter_upwards [D.ae, hq, hu] with z hz a b hh
    have dl : D.d z ≤ δ₀ := by
      by_contra hd
      have := b (not_le.mp hd).le
      have := mul_le_mul_of_nonneg_left (b2 z hz) hM
      linarith
    have := mul_nonneg hM (ls z hz dl)
    linarith)
  filter_upwards [D.ae, co] with z hz a
  have := mul_le_mul_of_nonneg_left (b1 z hz) hM
  linarith

lemma exps {p : ℝ} (hn : 2 ≤ n) (hp : 2 < p) (h : ENNReal.ofReal p < sobolevExponent n) :
    ∃ s : ℝ, 1 < s ∧ s ≤ 2 ∧ p⁻¹ = s⁻¹ - (n:ℝ)⁻¹ := by
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have p0 : 0 < p := by linarith
  have n0 : (0:ℝ) < n := by linarith
  have ip : 0 < p⁻¹ := inv_pos.mpr p0
  have iN : 0 < (n:ℝ)⁻¹ := inv_pos.mpr n0
  have a : 2⁻¹ ≤ p⁻¹ + (n:ℝ)⁻¹ := by
    unfold sobolevExponent at h
    split_ifs at h with e
    · rw [e]
      push_cast
      linarith
    · have n3 : (3:ℝ) ≤ n := by
        have : 3 ≤ n := by omega
        exact_mod_cast this
      have l := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg p0.le).mp h
      rw [lt_div_iff₀ (by linarith)] at l
      have e2 : p⁻¹ + (n:ℝ)⁻¹ - 2⁻¹ = (2 * n - p * (n - 2)) * (2 * p * n)⁻¹ := by
        field_simp
        ring
      have : 0 ≤ (2 * n - p * (n - 2)) * (2 * p * (n:ℝ))⁻¹ :=
        mul_nonneg (by linarith) (by positivity)
      linarith
  have b : p⁻¹ + (n:ℝ)⁻¹ < 1 := by
    have h3 : p⁻¹ < 2⁻¹ := inv_strictAnti₀ (by norm_num) hp
    have h4 : (n:ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h2
    have h5 : (2:ℝ)⁻¹ + 2⁻¹ = 1 := by norm_num
    linarith
  refine ⟨(p⁻¹ + (n:ℝ)⁻¹)⁻¹, ?_, ?_, by rw [inv_inv]; ring⟩
  · exact (one_lt_inv₀ (by positivity)).mpr b
  · rw [inv_le_comm₀ (by positivity) (by norm_num)]
    exact a

section
open Sing Sing.Dom
theorem sobolev_p (D : Dom n) {p : ℝ} (hp : 2 < p)
    (hp' : ENNReal.ofReal p < sobolevExponent n) : ∃ C, D.Sq p C := by
  obtain ⟨s, a, b, e⟩ := exps D.hn hp hp'
  have hs : 0 < s := by linarith
  have hq : 0 < p := by linarith
  have dim : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hn := D.hn
  have dimpos : 0 < Module.finrank ℝ (Space n) := by omega
  have hs' : 1 ≤ s.toNNReal := by exact_mod_cast
    (show (1:ℝ) ≤ (s.toNNReal:ℝ) by rw [Real.coe_toNNReal _ hs.le]; exact a.le)
  have he : (p.toNNReal : ℝ)⁻¹ = (s.toNNReal : ℝ)⁻¹ -
      (Module.finrank ℝ (Space n) : ℝ)⁻¹ := by
    simpa only [Real.coe_toNNReal _ hs.le, Real.coe_toNNReal _ hq.le, dim] using e
  let S := SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Space n)) (s.toNNReal : ℝ)
  let M := (D.μ.real univ) ^ (1 / (ENNReal.ofReal s).toReal - 1 / (2:ℝ≥0∞).toReal)
  have hm : 0 ≤ M := by unfold M; positivity
  refine ⟨S * M + 1, hp, by positivity, fun v => ?_⟩
  have g := Sing.Dom.gm v
  have hf : MemLp (fderiv ℝ v) 2 D.μ :=
    g.mono ((v.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable)
      (.of_forall fun x => (norm_fderiv_grad v x).le)
  have le : ENNReal.ofReal s ≤ 2 := by exact_mod_cast ENNReal.ofReal_le_ofReal b
  have bnd : eLpNorm v (ENNReal.ofReal p) D.μ ≤
      (S:ℝ≥0∞) * eLpNorm (fderiv ℝ v) (ENNReal.ofReal s) D.μ := by
    refine (eLpNorm_mono_measure _ (Measure.restrict_le_self
      (μ := volume) (s := D.Ω))).trans ?_
    unfold Sing.Dom.μ
    rw [eLpNorm_restrict_eq_of_support_subset (f := fderiv ℝ v) (s := D.Ω)
      (((subset_tsupport _).trans (tsupport_fderiv_subset ℝ)).trans v.tsupport_subset)]
    exact eLpNorm_le_eLpNorm_fderiv_of_eq (p := s.toNNReal) (p' := p.toNNReal) volume
      (v.contDiff.of_le (by simp)) v.hasCompactSupport hs' dimpos he
  have k := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (hf.mono_exponent le).2.ne) bnd
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eLpNorm (tm v (ENNReal.ofReal p)).1,
    toReal_eLpNorm hf.1] at k
  have nd : N D.μ (fderiv ℝ v) ≤ N D.μ (Sing.grad v) :=
    nmono hf g (.of_forall fun x => (norm_fderiv_grad v x).le)
  have r := down (by positivity) (by norm_num) le hf
  exact k.trans ((mul_le_mul_of_nonneg_left
    (r.trans (mul_le_mul_of_nonneg_right nd hm)) S.coe_nonneg).trans
      (by nlinarith [nn D.μ (Sing.grad v)]))
end

lemma zeta (D : Dom n) {γ : ℝ} (hγ : γ ∈ Ioo (0:ℝ) 1) : ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧
    ∀ N : ℕ, ∃ ζ : Space n → ℝ, ContDiff ℝ 2 ζ ∧
      (∀ z ∈ D.Ω, 0 ≤ ζ z ∧ ζ z ≤ C * D.d z) ∧ (∀ z ∈ D.Ω, 0 ≤ -laplacian ζ z) ∧
      (∀ z ∈ D.Ω, r₀ * (1 / 2) ^ N < D.d z → D.d z ^ (-γ) ≤ -laplacian ζ z) := by
  obtain ⟨w, Cc, hCc, wc, wb, wl⟩ := exists_core_barrier D.hn D.reg
  obtain ⟨rm, Cs, hrm, hCs, V⟩ := exists_scale_barrier D.hn D.reg
  replace wb : ∀ z ∈ D.Ω, 0 ≤ w z ∧ w z ≤ Cc * D.d z := wb
  obtain ⟨θ, θe⟩ : ∃ θ : ℝ, θ = (1 / 2 : ℝ) ^ (1 - γ) := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [θe]; positivity
  have θ1 : θ < 1 := by
    rw [θe]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith [hγ.2])
  have ho : 0 < 1 - θ := by linarith
  obtain ⟨P, Pe⟩ : ∃ P : ℝ, P = rm ^ (1 - γ) := ⟨_, rfl⟩
  have P0 : 0 < P := by rw [Pe]; positivity
  obtain ⟨S, S0, Se⟩ : ∃ S : ℝ, 0 < S ∧ S * (1 - θ) = Cs * P :=
    ⟨Cs * P / (1 - θ), by positivity, div_mul_cancel₀ _ ho.ne'⟩
  obtain ⟨Q, Qe⟩ : ∃ Q : ℝ, Q = rm ^ (-γ) := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [Qe]; positivity
  have main : ∀ N : ℕ, ∃ ζ : Space n → ℝ, ContDiff ℝ 2 ζ ∧
      (∀ z ∈ D.Ω, 0 ≤ ζ z ∧ ζ z ≤ (Q * Cc + S * (1 - θ ^ N)) * D.d z) ∧
      (∀ z ∈ D.Ω, 0 ≤ -laplacian ζ z) ∧
      (∀ z ∈ D.Ω, rm * (1 / 2) ^ N < D.d z → D.d z ^ (-γ) ≤ -laplacian ζ z) := by
    intro N
    induction N with
    | zero =>
      have l (z) (hz : z ∈ D.Ω) : Q ≤ -laplacian (fun x => Q * w x) z := by
        rw [laplacian_const_mul wc, ← mul_neg]
        exact le_mul_of_one_le_right Q0.le (wl z hz)
      refine ⟨fun x => Q * w x, contDiff_const.mul wc, fun z hz => ?_, fun z hz => ?_,
        fun z hz h => ?_⟩
      · obtain ⟨a, b⟩ := wb z hz
        refine ⟨mul_nonneg Q0.le a, ?_⟩
        rw [pow_zero, sub_self, mul_zero, add_zero, mul_assoc]
        exact mul_le_mul_of_nonneg_left b Q0.le
      · exact Q0.le.trans (l z hz)
      · rw [pow_zero, mul_one] at h
        refine le_trans ?_ (l z hz)
        rw [Qe]
        exact Real.rpow_le_rpow_of_nonpos hrm h.le (by linarith [hγ.1])
    | succ N ih =>
      obtain ⟨ζ, c, b, p, k⟩ := ih
      obtain ⟨r, re⟩ : ∃ r : ℝ, r = rm * (1 / 2) ^ (N + 1) := ⟨_, rfl⟩
      have r0 : 0 < r := by rw [re]; positivity
      have r1 : r < rm := by
        rw [re]
        exact mul_lt_of_lt_one_right hrm (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
      have r2 : rm * (1 / 2) ^ N = 2 * r := by rw [re, pow_succ]; ring
      obtain ⟨v, vc, vb, vp, vl⟩ := V r r0 r1
      replace vb : ∀ z ∈ D.Ω, 0 ≤ v z ∧ v z ≤ Cs * r * D.d z := vb
      replace vl : ∀ z ∈ D.Ω, D.d z ≤ 3 * r → 1 ≤ -laplacian v z := vl
      obtain ⟨R, Re⟩ : ∃ R : ℝ, R = r ^ (-γ) := ⟨_, rfl⟩
      have R0 : 0 < R := by rw [Re]; positivity
      have Rr : R * r = P * θ ^ (N + 1) := by
        rw [Re, Pe, θe, ← Real.rpow_add_one r0.ne', show -γ + 1 = 1 - γ by ring, re,
          Real.mul_rpow hrm.le (by positivity)]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), mul_comm]
      have l (z) : -laplacian (fun x => ζ x + R * v x) z =
          -laplacian ζ z + R * -laplacian v z := by
        rw [laplacian_add c (contDiff_const.mul vc), laplacian_const_mul vc]
        ring
      refine ⟨fun x => ζ x + R * v x, c.add (contDiff_const.mul vc), fun z hz => ?_,
        fun z hz => ?_, fun z hz h => ?_⟩
      · obtain ⟨a1, a2⟩ := b z hz
        obtain ⟨b1, b2⟩ := vb z hz
        refine ⟨add_nonneg a1 (mul_nonneg R0.le b1), ?_⟩
        have e1 : R * (Cs * r * D.d z) = S * (1 - θ) * θ ^ (N + 1) * D.d z := by
          rw [Se]
          linear_combination (Cs * D.d z) * Rr
        have e2 := mul_le_mul_of_nonneg_left b2 R0.le
        have e3 : S * (1 - θ) * θ ^ (N + 1) * D.d z ≤ S * (1 - θ) * θ ^ N * D.d z := by
          have := pow_le_pow_of_le_one θ0.le θ1.le (Nat.le_succ N)
          have := D.dn z
          gcongr
        have e4 : (Q * Cc + S * (1 - θ ^ (N + 1))) * D.d z =
            (Q * Cc + S * (1 - θ ^ N)) * D.d z + S * (1 - θ) * θ ^ N * D.d z := by ring
        rw [e4]
        linarith
      · rw [l]
        exact add_nonneg (p z hz) (mul_nonneg R0.le (vp z hz))
      · rw [l]
        rw [← re] at h
        by_cases hd : rm * (1 / 2) ^ N < D.d z
        · linarith [k z hz hd, mul_nonneg R0.le (vp z hz)]
        · rw [r2, not_lt] at hd
          have e1 : D.d z ^ (-γ) ≤ R := by
            rw [Re]
            exact Real.rpow_le_rpow_of_nonpos r0 h.le (by linarith [hγ.1])
          have e2 := le_mul_of_one_le_right R0.le (vl z hz (by linarith))
          linarith [p z hz]
  refine ⟨Q * Cc + S, rm, by positivity, hrm, fun N => ?_⟩
  obtain ⟨ζ, c, b, p, k⟩ := main N
  refine ⟨ζ, c, fun z hz => ⟨(b z hz).1, (b z hz).2.trans ?_⟩, p, k⟩
  refine mul_le_mul_of_nonneg_right ?_ (D.dn z)
  have := mul_pos S0 (pow_pos θ0 N)
  linarith

theorem barrier_w (D : Dom n) {γ : ℝ} (hγ : γ ∈ Ioo (0:ℝ) 1) :
    ∃ (w : Space n → ℝ) (Dw : Space n → Space n) (C : ℝ), 0 < C ∧
      Src D w (fun z => D.d z ^ (-γ)) Dw ∧ ∀ᵐ z ∂D.μ, 0 ≤ w z ∧ w z ≤ C * D.d z := by
  obtain ⟨C, r₀, hC, hr, Z⟩ := zeta D hγ
  obtain ⟨M, hM, bM⟩ := D.dup
  have dm : Measurable D.d := D.dc.measurable
  let g : ℕ → Space n → ℝ := fun N =>
    {z | r₀ * (1 / 2) ^ N < D.d z}.indicator (fun z => D.d z ^ (-γ))
  have gb (N : ℕ) (z : Space n) : 0 ≤ g N z ∧ g N z ≤ D.d z ^ (-γ) :=
    ⟨indicator_nonneg (fun z _ => Real.rpow_nonneg (D.dn z) _) z,
      indicator_le_self' (fun z _ => Real.rpow_nonneg (D.dn z) _) z⟩
  have qb : ∀ᵐ z ∂D.μ, D.d z * D.d z ^ (-γ) ≤ M ^ (1 - γ) := by
    filter_upwards [D.dp, bM] with z p q
    rw [mul_comm, ← Real.rpow_add_one p.ne', show -γ + 1 = 1 - γ by ring]
    exact Real.rpow_le_rpow p.le q (by linarith [hγ.2])
  have m : MemLp (fun z => D.d z * D.d z ^ (-γ)) 2 D.μ := by
    refine MemLp.of_bound (dm.mul (dm.pow_const _)).aestronglyMeasurable (M ^ (1 - γ)) ?_
    filter_upwards [qb] with z h
    rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (D.dn z) (Real.rpow_nonneg (D.dn z) _))]
  have mN (N : ℕ) : MemLp (fun z => D.d z * g N z) 2 D.μ := by
    refine MemLp.of_bound (dm.mul ((dm.pow_const _).indicator
      (measurableSet_lt measurable_const dm))).aestronglyMeasurable (M ^ (1 - γ)) ?_
    filter_upwards [qb] with z h
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (D.dn z) (gb N z).1)]
    exact (mul_le_mul_of_nonneg_left (gb N z).2 (D.dn z)).trans h
  have s := src_solve m
  have up (N : ℕ) : ∀ᵐ z ∂D.μ, D.J (D.P ((mN N).toLp _)) z ≤ C * D.d z := by
    obtain ⟨ζ, c, b, p, k⟩ := Z N
    have t := src_smooth c (zt_abs (D := D) c (C := C) (fun z hz => by
      rw [abs_of_nonneg (b z hz).1]
      exact (b z hz).2))
    have co := comparison D (src_lin 1 (-1) (src_solve (mN N)) t) (by
      filter_upwards [D.ae] with z hz _
      have : g N z ≤ -laplacian ζ z := by
        by_cases h : r₀ * (1 / 2) ^ N < D.d z
        · exact (gb N z).2.trans (k z hz h)
        · have e : g N z = 0 := indicator_of_notMem (s := {z | r₀ * (1 / 2) ^ N < D.d z}) h _
          rw [e]
          exact p z hz
      linarith)
    filter_upwards [D.ae, co] with z hz a
    linarith [(b z hz).2]
  have lim : Tendsto (fun N => (mN N).toLp _) atTop (𝓝 (m.toLp _)) := by
    refine Sing.tend_L2 mN m (memLp_const (M ^ (1 - γ))) (fun N => ?_) ?_
    · filter_upwards [qb] with z h
      have h1 := mul_le_mul_of_nonneg_left (gb N z).2 (D.dn z)
      have h2 := mul_nonneg (D.dn z) (gb N z).1
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · filter_upwards [D.dp] with z p
      refine tendsto_const_nhds.congr' ?_
      have l : Tendsto (fun N : ℕ => r₀ * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)).const_mul r₀
      filter_upwards [l.eventually (gt_mem_nhds p)] with N h
      have e : g N z = D.d z ^ (-γ) := indicator_of_mem (s := {z | r₀ * (1 / 2) ^ N < D.d z}) h _
      rw [e]
  have lJ : Tendsto (fun N => D.J (D.P ((mN N).toLp _))) atTop (𝓝 (D.J (D.P (m.toLp _)))) :=
    ((D.J.continuous.comp D.P.continuous).tendsto _).comp lim
  obtain ⟨σ, -, hσ⟩ := (tendstoInMeasure_of_tendsto_Lp lJ).exists_seq_tendsto_ae
  refine ⟨_, _, C, hC, s, ?_⟩
  have lo := comparison D (src_lin (-1) 0 s s) (.of_forall fun z _ => by
    linarith [Real.rpow_nonneg (D.dn z) (-γ)])
  filter_upwards [lo, hσ, ae_all_iff.mpr up] with z a t u
  exact ⟨by linarith, le_of_tendsto t (.of_forall fun i => u _)⟩

end Helper2

section Mean
open OMA.P_arxiv_1909_04872_R1_H1_R1_H1

theorem smv (D : Dom n) {u q : Space n → ℝ} {Du : Space n → Space n} (h : Src D u q Du)
    (hq : ∀ᵐ z ∂D.μ, 0 ≤ q z) (hu0 : ∀ᵐ z ∂D.μ, 0 ≤ u z) :
    ∀ᵐ x₀ ∂D.μ, ∀ r : ℝ, 0 < r → Metric.closedBall x₀ r ⊆ D.Ω →
      (radMass n * r ^ n)⁻¹ * (∫ y in Metric.ball x₀ (r / 2), u y) ≤ u x₀ := by
  have hn := D.hn
  have hopen := D.op
  have hI := radMass_pos n
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let U_ext : Space n → ℝ := D.Ω.indicator u
  have hU_int_Ω : Integrable u D.μ := h.1.1.integrable one_le_two
  have hU_int : Integrable U_ext volume :=
    (integrable_indicator_iff hopen.measurableSet).mpr hU_int_Ω
  have hleb := (Besicovitch.vitaliFamily (volume : Measure (Space n))).ae_tendsto_average_norm_sub
    hU_int.locallyIntegrable
  have hleb_Ω : ∀ᵐ x₀ ∂D.μ, Tendsto (fun s => ⨍ y in s, ‖U_ext y - U_ext x₀‖)
      ((Besicovitch.vitaliFamily volume).filterAt x₀) (𝓝 0) :=
    ae_restrict_of_ae hleb
  filter_upwards [hleb_Ω, D.ae] with x₀ hx₀ hx₀Ω r hr hrb
  let ε : ℕ → ℝ := fun k => r / ((k : ℝ) + 2)
  have hε_pos : ∀ k, 0 < ε k := fun k => by dsimp [ε]; positivity
  have hε_lt : ∀ k, ε k < r := fun k => by
    dsimp [ε]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hε_lim : Tendsto ε atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hε_pos⟩
    have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
      refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k => ?_
      simp only [Function.comp_apply, one_div]; push_cast; ring_nf
    simpa [ε, div_eq_mul_inv] using h1.const_mul r
  have hker : ∀ a : ℝ, 0 < a → Integrable (fun y => u y *
      ((radMass n * a ^ n)⁻¹ * radBump (‖y - x₀‖ / a))) D.μ := by
    intro a ha
    have hnn1 : 0 ≤ (radMass n * a ^ n)⁻¹ := by positivity
    refine (hU_int_Ω.norm.const_mul (radMass n * a ^ n)⁻¹).mono' ?_ (Eventually.of_forall fun y => ?_)
    · exact hU_int_Ω.aestronglyMeasurable.mul (continuous_const.mul (contDiff_radBump.continuous.comp
            ((continuous_norm.comp (continuous_id.sub continuous_const)).div_const _))).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs ((radMass n * a ^ n)⁻¹ * _),
        abs_of_nonneg (mul_nonneg hnn1 (radBump_nonneg _)), mul_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hnn1 (radBump_le_one _)) (norm_nonneg _)
  have hlow : (radMass n * r ^ n)⁻¹ * (∫ y in Metric.ball x₀ (r / 2), u y) ≤
      ∫ y in D.Ω, u y * ((radMass n * r ^ n)⁻¹ * radBump (‖y - x₀‖ / r)) := by
    have hsub : Metric.ball x₀ (r / 2) ⊆ D.Ω :=
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans hrb
    have e : (radMass n * r ^ n)⁻¹ * (∫ y in Metric.ball x₀ (r / 2), u y) =
        ∫ y in Metric.ball x₀ (r / 2), u y * ((radMass n * r ^ n)⁻¹ * radBump (‖y - x₀‖ / r)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y hy => ?_
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have : ‖y - x₀‖ / r ≤ 1 / 2 := by rw [div_le_iff₀ hr]; linarith
      simp only [radBump_of_le_half this]
      ring
    rw [e]
    refine setIntegral_mono_set (hker r hr) ?_ hsub.eventuallyLE
    filter_upwards [hu0] with y hy
    exact mul_nonneg hy (mul_nonneg (by positivity) (radBump_nonneg _))
  have hstep : ∀ k : ℕ, (radMass n * r ^ n)⁻¹ * (∫ y in Metric.ball x₀ (r / 2), u y) ≤
      ∫ y : Space n, ((radMass n * (ε k) ^ n)⁻¹ * radBump (‖y - x₀‖ / ε k)) * U_ext y := by
    intro k
    obtain ⟨hφ_cd, hφ_nn, hφ_zero, hφ_bd, hφ_lap⟩ := radKernel_props hn (hε_pos k) (hε_lt k) x₀
    let φ : Space n → ℝ := fun y => radKernelProfile n (ε k) r ‖y - x₀‖
    have hz0 : ∀ y, y ∉ Metric.closedBall x₀ r → φ y = 0 := by
      intro y hy
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
      exact hφ_zero y hy.le
    have hts : tsupport φ ⊆ D.Ω := by
      refine (closure_minimal ?_ Metric.isClosed_closedBall).trans hrb
      intro y hy
      by_contra hc
      exact hy (hz0 y hc)
    have hzt := hasZeroTraceGradient_of_contDiff_compactSupport hopen D.bd
      (hφ_cd.of_le one_le_two) (HasCompactSupport.intro (isCompact_closedBall x₀ r) hz0) hts
    have h1 := (h.2 _ _ hzt).2
    have h2 := ibp_hasZeroTraceGradient hn hopen D.bd h.1 hφ_cd
    have h3 : 0 ≤ ∫ z in D.Ω, q z * φ z := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hq] with y hy
      exact mul_nonneg hy (hφ_nn y)
    have h4 : ∫ y in D.Ω, u y * laplacian φ y =
        (∫ y in D.Ω, u y * ((radMass n * r ^ n)⁻¹ * radBump (‖y - x₀‖ / r))) -
        (∫ y in D.Ω, u y * ((radMass n * (ε k) ^ n)⁻¹ * radBump (‖y - x₀‖ / ε k))) := by
      rw [← integral_sub (hker r hr) (hker _ (hε_pos k))]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have := hφ_lap y
      have e : laplacian φ y = -((radMass n * ε k ^ n)⁻¹ * radBump (‖y - x₀‖ / ε k) -
          (radMass n * r ^ n)⁻¹ * radBump (‖y - x₀‖ / r)) := by
        rw [← this]; ring
      change u y * laplacian φ y = _
      rw [e]; ring
    have hind_eq : ∫ y : Space n, ((radMass n * (ε k) ^ n)⁻¹ * radBump (‖y - x₀‖ / ε k)) * U_ext y =
        ∫ y in D.Ω, u y * ((radMass n * (ε k) ^ n)⁻¹ * radBump (‖y - x₀‖ / ε k)) := by
      have : (fun y : Space n => ((radMass n * (ε k) ^ n)⁻¹ * radBump (‖y - x₀‖ / ε k)) * U_ext y) =
          D.Ω.indicator (fun y => u y * ((radMass n * (ε k) ^ n)⁻¹ * radBump (‖y - x₀‖ / ε k))) := by
        ext y; by_cases hy : y ∈ D.Ω <;> simp [U_ext, hy, mul_comm]
      rw [this, integral_indicator hopen.measurableSet]
    rw [hind_eq]
    have h5 : ∫ z in D.Ω, q z * φ z = - ∫ y in D.Ω, u y * laplacian φ y := h1.symm.trans h2
    linarith
  have hlim_lhs : Tendsto (fun k : ℕ =>
      ∫ y : Space n, ((radMass n * (ε k) ^ n)⁻¹ * radBump (‖y - x₀‖ / ε k)) * U_ext y)
      atTop (𝓝 (U_ext x₀)) := by
    have hV₁_pos : 0 < (volume (Metric.ball (0 : Space n) 1)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' MeasureTheory.measure_ball_lt_top.ne
    let C_bes : ℝ := (volume (Metric.ball (0 : Space n) 1)).toReal / radMass n
    have havg := (hx₀.comp (Besicovitch.tendsto_filterAt volume x₀)).comp hε_lim
    simpa only [smul_eq_mul] using tendsto_integral_smul_of_tendsto_average_norm_sub C_bes havg
      (Eventually.of_forall fun k => hU_int.integrableOn)
      (tendsto_const_nhds.congr fun k => (integral_radBump_scaled x₀ (hε_pos k)).symm)
      (Eventually.of_forall fun k => by
        intro y hy
        rw [Metric.mem_closedBall, dist_eq_norm]
        by_contra hgt
        push Not at hgt
        have h1 : 1 ≤ ‖y - x₀‖ / ε k := (one_le_div (hε_pos k)).mpr hgt.le
        exact hy (by simp [radBump_of_one_le h1]))
      (Eventually.of_forall fun k y => by
        rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity [radMass_pos n])) (radBump_nonneg _))]
        have hvol_eq : volume.real (Metric.closedBall x₀ (ε k)) = (ε k) ^ n * (volume (Metric.ball (0 : Space n) 1)).toReal := by
          rw [Measure.real, Measure.addHaar_closedBall_eq_addHaar_ball, volume_ball_scale hn x₀ (hε_pos k).le,
            ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
        rw [hvol_eq]
        dsimp [C_bes]
        have hbd1 : (radMass n * (ε k) ^ n)⁻¹ * radBump (‖y - x₀‖ / ε k) ≤ (radMass n * (ε k) ^ n)⁻¹ :=
          mul_le_of_le_one_right (inv_nonneg.mpr (by positivity [radMass_pos n])) (radBump_le_one _)
        refine hbd1.trans_eq ?_
        have hne1 : radMass n ≠ 0 := (radMass_pos n).ne'
        have hne2 : (ε k) ^ n ≠ 0 := (pow_pos (hε_pos k) n).ne'
        have hne3 : (volume (Metric.ball (0 : Space n) 1)).toReal ≠ 0 := hV₁_pos.ne'
        field_simp [hne1, hne2, hne3])
  have hUx₀ : U_ext x₀ = u x₀ := Set.indicator_of_mem hx₀Ω _
  rw [← hUx₀]
  exact ge_of_tendsto hlim_lhs (Eventually.of_forall hstep)

def SupS (D : Dom n) (u : Space n → ℝ) : Prop :=
  ∃ (q : Space n → ℝ) (Du : Space n → Space n), Src D u q Du ∧ (∀ᵐ z ∂D.μ, 0 ≤ q z) ∧
    ∀ᵐ z ∂D.μ, 0 ≤ u z

lemma SupS.nn {D : Dom n} {u : Space n → ℝ} (h : SupS D u) : ∀ᵐ z ∂D.μ, 0 ≤ u z := by
  obtain ⟨_, _, _, _, h⟩ := h
  exact h

lemma SupS.int {D : Dom n} {u : Space n → ℝ} (h : SupS D u) : IntegrableOn u D.Ω := by
  obtain ⟨_, _, h, _, _⟩ := h
  exact h.1.1.integrable one_le_two

lemma SupS.mono {D : Dom n} {u : Space n → ℝ} (h : SupS D u) {S T : Set (Space n)}
    (hST : S ⊆ T) (hT : T ⊆ D.Ω) : (∫ y in S, u y) ≤ ∫ y in T, u y :=
  setIntegral_mono_set (h.int.mono_set hT) (ae_restrict_of_ae_restrict_of_subset hT h.nn)
    hST.eventuallyLE

lemma SupS.pos {D : Dom n} {u : Space n → ℝ} (h : SupS D u) {T : Set (Space n)}
    (hT : T ⊆ D.Ω) : 0 ≤ ∫ y in T, u y :=
  integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset hT h.nn)

def Link (D : Dom n) (x y : Space n) : Prop :=
  ∃ s > 0, ∃ s' > 0, ∃ c > 0, Metric.ball y s' ⊆ D.Ω ∧ ∀ u : Space n → ℝ, SupS D u →
    ∀ᵐ z ∂D.μ, z ∈ Metric.ball x s → c * (∫ w in Metric.ball y s', u w) ≤ u z

lemma near (D : Dom n) {x a b : Space n} {ρ : ℝ} (hρ : 0 < ρ)
    (hx : Metric.closedBall x (4 * ρ) ⊆ D.Ω) (ha : dist a x < ρ / 4) (hb : dist b x < ρ / 4) :
    Link D a b := by
  have hI := radMass_pos n
  have hbΩ : Metric.ball b (ρ / 4) ⊆ D.Ω := by
    intro w hw
    apply hx
    rw [Metric.mem_ball] at hw
    rw [Metric.mem_closedBall]
    have := dist_triangle w b x
    linarith
  refine ⟨ρ / 4, by positivity, ρ / 4, by positivity, (radMass n * (2 * ρ) ^ n)⁻¹, by positivity,
    hbΩ, ?_⟩
  intro u hu
  obtain ⟨q, Du, h, hq, hu0⟩ := id hu
  filter_upwards [smv D h hq hu0] with z hz hza
  rw [Metric.mem_ball] at hza
  have hzx := dist_triangle z a x
  have h1 : Metric.closedBall z (2 * ρ) ⊆ D.Ω := by
    refine (Metric.closedBall_subset_closedBall' ?_).trans hx
    linarith
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans (hz (2 * ρ) (by positivity) h1)
  refine hu.mono (Metric.ball_subset_ball' ?_)
    ((Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans h1)
  have := dist_triangle b x z
  rw [dist_comm x z] at this
  linarith

lemma Link.trans {D : Dom n} {x y z : Space n} (h : Link D x y) (h' : Link D y z) :
    Link D x z := by
  obtain ⟨s, hs, s', hs', c, hc, hb, H⟩ := h
  obtain ⟨t, ht, t', ht', c', hc', hb', H'⟩ := h'
  have hm : 0 < min s' t := lt_min hs' ht
  have hV : 0 < volume.real (Metric.ball y (min s' t)) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume y hm).ne' measure_ball_lt_top.ne
  have hsub : Metric.ball y (min s' t) ⊆ Metric.ball y s' := Metric.ball_subset_ball (min_le_left _ _)
  refine ⟨s, hs, t', ht', c * (volume.real (Metric.ball y (min s' t)) * c'), by positivity, hb', ?_⟩
  intro u hu
  filter_upwards [H u hu] with a ha hax
  refine le_trans ?_ (ha hax)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (hu.mono hsub hb)) hc.le
  have e : (∫ _ in Metric.ball y (min s' t), c' * (∫ w in Metric.ball z t', u w)) =
      volume.real (Metric.ball y (min s' t)) * (c' * (∫ w in Metric.ball z t', u w)) := by
    rw [setIntegral_const, smul_eq_mul]
  rw [mul_assoc, ← e]
  refine integral_mono_ae (integrableOn_const measure_ball_lt_top.ne)
    (hu.int.mono_set (hsub.trans hb)) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub.trans hb) (H' u hu),
    ae_restrict_mem Metric.isOpen_ball.measurableSet] with w hw hwb
  exact hw (Metric.ball_subset_ball (min_le_right _ _) hwb)

lemma link_all (D : Dom n) {x y : Space n} (hx : x ∈ D.Ω) (hy : y ∈ D.Ω) : Link D x y := by
  refine D.reg.2.1.isPreconnected.induction₂' (Link D) ?_ (fun _ _ _ _ _ _ h h' => h.trans h') hx hy
  intro a ha
  obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (D.op.mem_nhds ha)
  have hρ : 0 < ε / 4 := by positivity
  have hb' : Metric.closedBall a (4 * (ε / 4)) ⊆ D.Ω := by
    rwa [show 4 * (ε / 4) = ε by ring]
  have ha0 : dist a a < ε / 4 / 4 := by rw [dist_self]; positivity
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a (show 0 < ε / 4 / 4 by positivity))]
    with b hb1
  exact ⟨near D hρ hb' ha0 hb1, near D hρ hb' hb1 ha0⟩

lemma cov (D : Dom n) {K : Set (Space n)} (hK : IsCompact K) (hKΩ : K ⊆ D.Ω) {x : Space n}
    (hx : x ∈ D.Ω) : ∃ s > 0, ∃ c > 0, ∀ u : Space n → ℝ, SupS D u →
      ∀ᵐ z ∂D.μ, z ∈ Metric.ball x s → c * (∫ w in K ∩ D.Ω, u w) ≤ u z := by
  refine hK.induction_on (p := fun S => ∃ s > 0, ∃ c > 0, ∀ u : Space n → ℝ, SupS D u →
      ∀ᵐ z ∂D.μ, z ∈ Metric.ball x s → c * (∫ w in S ∩ D.Ω, u w) ≤ u z) ?_ ?_ ?_ ?_
  · refine ⟨1, one_pos, 1, one_pos, fun u hu => ?_⟩
    filter_upwards [hu.nn] with z hz _
    simpa using hz
  · rintro S T hST ⟨s, hs, c, hc, H⟩
    refine ⟨s, hs, c, hc, fun u hu => ?_⟩
    filter_upwards [H u hu] with z hz hzs
    exact (mul_le_mul_of_nonneg_left (hu.mono (inter_subset_inter_left _ hST) inter_subset_right)
      hc.le).trans (hz hzs)
  · rintro S T ⟨s, hs, c, hc, H⟩ ⟨s', hs', c', hc', H'⟩
    refine ⟨min s s', lt_min hs hs', min c c' / 2, by have := lt_min hc hc'; positivity, fun u hu => ?_⟩
    have hadd : (∫ w in (S ∪ T) ∩ D.Ω, u w) ≤ (∫ w in S ∩ D.Ω, u w) + ∫ w in T ∩ D.Ω, u w := by
      have iS : Integrable u (volume.restrict (S ∩ D.Ω)) := hu.int.mono_set inter_subset_right
      have iT : Integrable u (volume.restrict (T ∩ D.Ω)) := hu.int.mono_set inter_subset_right
      rw [← integral_add_measure iS iT, union_inter_distrib_right]
      refine integral_mono_measure (Measure.restrict_union_le _ _) ?_ (iS.add_measure iT)
      exact ae_add_measure_iff.2 ⟨ae_restrict_of_ae_restrict_of_subset inter_subset_right hu.nn,
        ae_restrict_of_ae_restrict_of_subset inter_subset_right hu.nn⟩
    filter_upwards [H u hu, H' u hu] with z hz hz' hzs
    have h1 := hz (Metric.ball_subset_ball (min_le_left _ _) hzs)
    have h2 := hz' (Metric.ball_subset_ball (min_le_right _ _) hzs)
    have h3 := mul_le_mul_of_nonneg_right (min_le_left c c')
      (hu.pos (T := S ∩ D.Ω) inter_subset_right)
    have h4 := mul_le_mul_of_nonneg_right (min_le_right c c')
      (hu.pos (T := T ∩ D.Ω) inter_subset_right)
    have h5 := mul_le_mul_of_nonneg_left hadd (lt_min hc hc').le
    linarith
  · intro y hy
    obtain ⟨s, hs, s', hs', c, hc, hb, H⟩ := link_all D hx (hKΩ hy)
    refine ⟨Metric.ball y s', mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y hs'),
      s, hs, c, hc, ?_⟩
    rwa [inter_eq_self_of_subset_left hb]

theorem interior (D : Dom n) {x₀ : Space n} {r₀ : ℝ} (hr : 0 < r₀)
    (hb : Metric.closedBall x₀ r₀ ⊆ D.Ω) {δ : ℝ} (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧
    ∀ (u q : Space n → ℝ) (Du : Space n → Space n), Src D u q Du → (∀ᵐ z ∂D.μ, 0 ≤ q z) →
    (∀ᵐ z ∂D.μ, 0 ≤ u z) →
    ∀ᵐ z ∂D.μ, δ ≤ D.d z → c * (∫ y in Metric.ball x₀ r₀, u y) ≤ u z := by
  have hbb : Metric.ball x₀ r₀ ⊆ Metric.closedBall x₀ r₀ ∩ D.Ω :=
    subset_inter Metric.ball_subset_closedBall (Metric.ball_subset_closedBall.trans hb)
  have hK : IsCompact (closure D.Ω ∩ {z | δ ≤ D.d z}) :=
    D.cp.inter_right (isClosed_le continuous_const D.dc)
  have hKΩ : closure D.Ω ∩ {z | δ ≤ D.d z} ⊆ D.Ω := by
    rintro z ⟨hz, hd⟩
    by_contra hn
    have hf : z ∈ frontier D.Ω := by
      rw [D.op.frontier_eq]
      exact ⟨hz, hn⟩
    have : D.d z = 0 := Metric.infDist_zero_of_mem hf
    change δ ≤ D.d z at hd
    rw [this] at hd
    linarith
  have key : ∃ c > 0, ∀ u : Space n → ℝ, SupS D u → ∀ᵐ z ∂D.μ,
      z ∈ closure D.Ω ∩ {z | δ ≤ D.d z} → c * (∫ y in Metric.ball x₀ r₀, u y) ≤ u z := by
    refine hK.induction_on (p := fun S => ∃ c > 0, ∀ u : Space n → ℝ, SupS D u → ∀ᵐ z ∂D.μ,
      z ∈ S → c * (∫ y in Metric.ball x₀ r₀, u y) ≤ u z) ?_ ?_ ?_ ?_
    · exact ⟨1, one_pos, fun u _ => Eventually.of_forall fun z hz => hz.elim⟩
    · rintro S T hST ⟨c, hc, H⟩
      refine ⟨c, hc, fun u hu => ?_⟩
      filter_upwards [H u hu] with z hz hzs
      exact hz (hST hzs)
    · rintro S T ⟨c, hc, H⟩ ⟨c', hc', H'⟩
      refine ⟨min c c', lt_min hc hc', fun u hu => ?_⟩
      have hp := hu.pos (T := Metric.ball x₀ r₀) (hbb.trans inter_subset_right)
      filter_upwards [H u hu, H' u hu] with z hz hz' hzs
      rcases hzs with hzs | hzs
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hp).trans (hz hzs)
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hp).trans (hz' hzs)
    · intro y hy
      obtain ⟨s, hs, c, hc, H⟩ := cov D (isCompact_closedBall x₀ r₀) hb (hKΩ hy)
      refine ⟨Metric.ball y s, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y hs), c, hc,
        fun u hu => ?_⟩
      filter_upwards [H u hu] with z hz hzs
      exact (mul_le_mul_of_nonneg_left (hu.mono hbb inter_subset_right) hc.le).trans (hz hzs)
  obtain ⟨c, hc, H⟩ := key
  refine ⟨c, hc, fun u q Du h hq hu => ?_⟩
  filter_upwards [H u ⟨q, Du, h, hq, hu⟩, D.ae] with z hz hzΩ hd
  exact hz ⟨subset_closure hzΩ, hd⟩

end Mean

lemma zt_congr3 {D : Dom n} {v v' : Space n → ℝ} {G G' : Space n → Space n}
    (h : HasZeroTraceGradient D.Ω v G) (e : v =ᵐ[D.μ] v') (e' : G =ᵐ[D.μ] G') :
    HasZeroTraceGradient D.Ω v' G' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.ae_eq e, h2.ae_eq e', fun ε hε => ?_⟩
  obtain ⟨φ, a, b, c, d1, d2⟩ := h3 ε hε
  have e1 : (fun z => v z - φ z) =ᵐ[D.μ] fun z => v' z - φ z := by
    filter_upwards [e] with z hz
    rw [hz]
  have e2 : (fun z => G z - OMA.S_arxiv_1909_04872.gradient φ z) =ᵐ[D.μ] fun z => G' z - OMA.S_arxiv_1909_04872.gradient φ z := by
    filter_upwards [e'] with z hz
    rw [hz]
  exact ⟨φ, a, b, c, (eLpNorm_congr_ae e1).symm.trans_lt d1, (eLpNorm_congr_ae e2).symm.trans_lt d2⟩

lemma zt_add {D : Dom n} {u w : Space n → ℝ} {Du Dw : Space n → Space n}
    (hu : HasZeroTraceGradient D.Ω u Du) (hw : HasZeroTraceGradient D.Ω w Dw) :
    HasZeroTraceGradient D.Ω (fun z => u z + w z) (fun z => Du z + Dw z) := by
  obtain ⟨x, hx, hx'⟩ := D.lift_test hu
  obtain ⟨y, hy, hy'⟩ := D.lift_test hw
  refine zt_congr3 (D.zero_trace (x + y)) ?_ ?_
  · filter_upwards [Lp.coeFn_add (D.J x) (D.J y), hx, hy] with z h1 h2 h3
    rw [map_add, h1, Pi.add_apply, h2, h3]
  · filter_upwards [Lp.coeFn_add (D.A x) (D.A y), hx', hy'] with z h1 h2 h3
    rw [map_add, h1, Pi.add_apply, h2, h3]

lemma zt_neg {D : Dom n} {u : Space n → ℝ} {Du : Space n → Space n}
    (hu : HasZeroTraceGradient D.Ω u Du) :
    HasZeroTraceGradient D.Ω (fun z => -u z) (fun z => -Du z) := by
  obtain ⟨x, hx, hx'⟩ := D.lift_test hu
  refine zt_congr3 (D.zero_trace (-x)) ?_ ?_
  · filter_upwards [Lp.coeFn_neg (D.J x), hx] with z h1 h2
    rw [map_neg, h1, Pi.neg_apply, h2]
  · filter_upwards [Lp.coeFn_neg (D.A x), hx'] with z h1 h2
    rw [map_neg, h1, Pi.neg_apply, h2]

lemma src_neg {D : Dom n} {u q : Space n → ℝ} {Du : Space n → Space n} (h : Src D u q Du) :
    Src D (fun z => -u z) (fun z => -q z) (fun z => -Du z) := by
  refine ⟨zt_neg h.1, fun v Dv hv => ⟨?_, ?_⟩⟩
  · refine ((h.2 v Dv hv).1.neg).congr (Eventually.of_forall fun z => ?_)
    simp
  · simp only [inner_neg_left, neg_mul, integral_neg]
    rw [(h.2 v Dv hv).2]

lemma src_nonneg {D : Dom n} {u q : Space n → ℝ} {Du : Space n → Space n} (h : Src D u q Du)
    (hq : ∀ᵐ z ∂D.μ, 0 ≤ q z) : ∀ᵐ z ∂D.μ, 0 ≤ u z := by
  have h1 := comparison D (src_neg h) (by
    filter_upwards [hq] with z hz _
    linarith)
  filter_upwards [h1] with z hz
  linarith

lemma int_inner {D : Dom n} {A B : Space n → Space n} (hA : MemLp A 2 D.μ) (hB : MemLp B 2 D.μ) :
    Integrable (fun z => ⟪A z, B z⟫_ℝ) D.μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hA.toLp A) (hB.toLp B)).congr ?_
  filter_upwards [hA.coeFn_toLp, hB.coeFn_toLp] with z h1 h2
  rw [h1, h2]

lemma src_add {D : Dom n} {ℓ : ℝ} {u g h w k : Space n → ℝ} {Du Dw : Space n → Space n}
    (hu : HasZeroTraceGradient D.Ω u Du) (weak : WeakEq D ℓ u g h Du) (hw : Src D w k Dw) :
    Src D (fun z => u z + w z) (fun z => ℓ * h z - g z + k z) (fun z => Du z + Dw z) := by
  refine ⟨zt_add hu hw.1, fun v Dv hv => ?_⟩
  obtain ⟨ig, ih, e⟩ := weak v Dv hv
  obtain ⟨ik, e'⟩ := hw.2 v Dv hv
  have eq : (fun z => (ℓ * h z - g z + k z) * v z) =
      fun z => ℓ * (h z * v z) - g z * v z + k z * v z := by
    funext z
    ring
  rw [eq]
  have i1 : Integrable (fun z => ℓ * (h z * v z)) D.μ := ih.const_mul ℓ
  have i2 : Integrable (fun z => ℓ * (h z * v z) - g z * v z) D.μ := i1.sub ig
  refine ⟨i2.add ik, ?_⟩
  rw [integral_add i2 ik, integral_sub i1 ig, integral_const_mul]
  simp only [inner_add_left]
  rw [integral_add (int_inner hu.2.1 hv.2.1) (int_inner hw.1.2.1 hv.2.1)]
  linarith

lemma green (D : Dom n) {x₀ : Space n} {r₀ : ℝ} (hr : 0 < r₀)
    (hb : Metric.closedBall x₀ r₀ ⊆ D.Ω) : ∃ (G : Space n → ℝ) (DG : Space n → Space n),
    Src D G ((Metric.ball x₀ r₀).indicator fun _ => 1) DG ∧ 0 < ∫ y in Metric.ball x₀ r₀, G y := by
  let one : Space n → ℝ := (Metric.ball x₀ r₀).indicator fun _ => 1
  have hBm : MeasurableSet (Metric.ball x₀ r₀) := Metric.isOpen_ball.measurableSet
  have hBΩ : Metric.ball x₀ r₀ ⊆ D.Ω := Metric.ball_subset_closedBall.trans hb
  have m1 : AEStronglyMeasurable one D.μ := (measurable_const.indicator hBm).aestronglyMeasurable
  obtain ⟨M, hM1, hM⟩ := D.dup
  have mY : MemLp (fun z => D.d z * one z) 2 D.μ := by
    refine MemLp.of_bound (D.dc.aestronglyMeasurable.mul m1) M ?_
    filter_upwards [hM] with z hz
    by_cases hzb : z ∈ Metric.ball x₀ r₀
    · simp only [one, indicator_of_mem hzb, mul_one, Real.norm_eq_abs, abs_of_nonneg (D.dn z)]
      exact hz
    · simp only [one, indicator_of_notMem hzb, mul_zero, norm_zero]
      linarith
  have hone : ∀ v : Space n → ℝ, (fun z => one z * v z) = (Metric.ball x₀ r₀).indicator v := by
    intro v
    funext z
    by_cases hz : z ∈ Metric.ball x₀ r₀ <;> simp [one, hz]
  have eB : ∀ v : Space n → ℝ, ∫ z in D.Ω, one z * v z = ∫ z in Metric.ball x₀ r₀, v z := by
    intro v
    rw [hone v, setIntegral_indicator hBm, inter_eq_self_of_subset_right hBΩ]
  let p := D.P (mY.toLp _)
  have key : ∀ (v : Space n → ℝ) (Dv : Space n → Space n), HasZeroTraceGradient D.Ω v Dv →
      Integrable (fun z => one z * v z) D.μ ∧
      (∫ z in D.Ω, ⟪D.A p z, Dv z⟫_ℝ) = ∫ z in D.Ω, one z * v z := by
    intro v Dv hv
    constructor
    · rw [hone v]
      exact (hv.1.integrable one_le_two).indicator hBm
    · obtain ⟨y, hy, hy'⟩ := D.lift_test hv
      have e := D.weak (mY.toLp _) y
      rw [L2.inner_def, L2.inner_def] at e
      have e1 : (∫ z in D.Ω, ⟪D.A p z, Dv z⟫_ℝ) = ∫ z in D.Ω, ⟪D.A p z, D.A y z⟫_ℝ := by
        refine integral_congr_ae ?_
        filter_upwards [hy'] with z hz
        rw [hz]
      rw [e1]
      refine e.trans (integral_congr_ae ?_)
      filter_upwards [mY.coeFn_toLp, hy, D.J_ae y] with z h1 h2 h3
      rw [h1, ← h2, h3, Pi.mul_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
  refine ⟨D.J p, D.A p, ⟨D.zero_trace p, key⟩, ?_⟩
  have e0 := (key _ _ (D.zero_trace p)).2
  rw [eB, ← L2.inner_def (𝕜 := ℝ), real_inner_self_eq_norm_sq] at e0
  rw [← e0]
  by_contra hc
  have hA : D.A p = 0 := by
    have : ‖D.A p‖ = 0 := by nlinarith [norm_nonneg (D.A p), sq_nonneg ‖D.A p‖]
    exact norm_eq_zero.1 this
  let f : ContDiffBump x₀ := ⟨r₀ / 2, r₀, by positivity, by linarith⟩
  have hf := OMA.P_arxiv_1909_04872_R1_H1_R1_H1.hasZeroTraceGradient_of_contDiff_compactSupport
    D.op D.bd (f.contDiff (n := 1)) f.hasCompactSupport (by rw [f.tsupport_eq]; exact hb)
  have h1 := (key _ _ hf).2
  rw [eB, hA] at h1
  have h2 : (∫ z in D.Ω, ⟪(0 : Lp (Space n) 2 D.μ) z,
      OMA.P_arxiv_1909_04872_R1_H1_R1_H1.grad f z⟫_ℝ) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero (Space n) 2 D.μ] with z hz
    rw [hz]
    simp
  have h3 : ∫ z in Metric.ball x₀ r₀, f z = ∫ z, f z := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    refine Function.notMem_support.1 ?_
    rw [f.support_eq]
    exact hz
  have h4 : 0 < ∫ z, f z := f.integral_pos
  rw [h2, h3] at h1
  linarith

theorem hopf (D : Dom n) {γ : ℝ} (hγ : γ ∈ Ioo (0:ℝ) 1) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (ℓ : ℝ), 0 ≤ ℓ → ∀ (u g h : Space n → ℝ) (Du : Space n → Space n),
      HasZeroTraceGradient D.Ω u Du → MemLp h ⊤ D.μ →
      (∀ᵐ z ∂D.μ, 0 ≤ h z ∧ 0 ≤ g z ∧ g z ≤ D.d z ^ (-γ)) →
      WeakEq D ℓ u g h Du →
      ∀ᵐ z ∂D.μ, (c * (ℓ * ∫ y, D.d y * h y ∂D.μ) - C) * D.d z ≤ u z := by
  obtain ⟨x₀, hx₀⟩ := D.ne
  obtain ⟨r₀, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (D.op.mem_nhds hx₀)
  obtain ⟨w, Dw, Cw, hCw, hw, hwb⟩ := barrier_w D hγ
  obtain ⟨δ, cc, hδ, hcc, hcol⟩ := collar D
  obtain ⟨ci, hci, hint⟩ := interior D hr hb hδ
  obtain ⟨G, DG, hG, hm⟩ := green D hr hb
  have h1nn : ∀ᵐ z ∂D.μ, 0 ≤ (Metric.ball x₀ r₀).indicator (fun _ => (1 : ℝ)) z :=
    Eventually.of_forall fun z => indicator_nonneg (fun _ _ => zero_le_one) z
  have hGnn := src_nonneg hG h1nn
  have hGlow := hcol G _ DG hG h1nn (ci * ∫ y in Metric.ball x₀ r₀, G y) (by positivity)
    (hint G _ DG hG h1nn hGnn)
  have hc1 : 0 < cc * (ci * ∫ y in Metric.ball x₀ r₀, G y) := by positivity
  generalize cc * (ci * ∫ y in Metric.ball x₀ r₀, G y) = c₁ at hGlow hc1
  refine ⟨cc * ci * c₁, Cw, by positivity, hCw, ?_⟩
  intro ℓ hℓ u g h Du hu hh hs hweak
  have hv := src_add hu hweak hw
  have hqge : ∀ᵐ z ∂D.μ, ℓ * h z ≤ ℓ * h z - g z + D.d z ^ (-γ) := by
    filter_upwards [hs] with z hz
    linarith [hz.2.2]
  have hqnn : ∀ᵐ z ∂D.μ, 0 ≤ ℓ * h z - g z + D.d z ^ (-γ) := by
    filter_upwards [hs, hqge] with z hz hz'
    exact (mul_nonneg hℓ hz.1).trans hz'
  have hvnn := src_nonneg hv hqnn
  have hI : c₁ * (ℓ * ∫ y, D.d y * h y ∂D.μ) ≤ ∫ y in Metric.ball x₀ r₀, (u y + w y) := by
    have e1 := (hG.2 _ _ hv.1).2
    have e2 := (hv.2 _ _ hG.1)
    have e3 : (∫ z in D.Ω, (Metric.ball x₀ r₀).indicator (fun _ => (1 : ℝ)) z * (u z + w z)) =
        ∫ y in Metric.ball x₀ r₀, (u y + w y) := by
      have : (fun z => (Metric.ball x₀ r₀).indicator (fun _ => (1 : ℝ)) z * (u z + w z)) =
          (Metric.ball x₀ r₀).indicator (fun z => u z + w z) := by
        funext z
        by_cases hz : z ∈ Metric.ball x₀ r₀ <;> simp [hz]
      rw [this, setIntegral_indicator Metric.isOpen_ball.measurableSet,
        inter_eq_self_of_subset_right (Metric.ball_subset_closedBall.trans hb)]
    have e4 : (∫ z in D.Ω, ⟪DG z, Du z + Dw z⟫_ℝ) = ∫ z in D.Ω, ⟪Du z + Dw z, DG z⟫_ℝ := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      exact real_inner_comm _ _
    rw [← e3, ← e1, e4, e2.2]
    have e5 : c₁ * (ℓ * ∫ y, D.d y * h y ∂D.μ) = ∫ y, (ℓ * h y) * (c₁ * D.d y) ∂D.μ := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      ring
    rw [e5]
    refine integral_mono_of_nonneg ?_ e2.1 ?_
    · filter_upwards [hs] with z hz
      exact mul_nonneg (mul_nonneg hℓ hz.1) (mul_nonneg hc1.le (D.dn z))
    · filter_upwards [hs, hqge, hqnn, hGlow] with z h1 h2 h3 h4
      exact mul_le_mul h2 h4 (mul_nonneg hc1.le (D.dn z)) h3
  have hR : 0 ≤ ∫ y, D.d y * h y ∂D.μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hs] with z hz
    exact mul_nonneg (D.dn z) hz.1
  have hlow := hcol _ _ _ hv hqnn (ci * (c₁ * (ℓ * ∫ y, D.d y * h y ∂D.μ))) (by positivity) (by
    filter_upwards [hint _ _ _ hv hqnn hvnn] with z hz hd
    exact (mul_le_mul_of_nonneg_left hI hci.le).trans (hz hd))
  filter_upwards [hlow, hwb] with z h1 h2
  have e : (cc * ci * c₁ * (ℓ * ∫ y, D.d y * h y ∂D.μ) - Cw) * D.d z =
      cc * (ci * (c₁ * (ℓ * ∫ y, D.d y * h y ∂D.μ))) * D.d z - Cw * D.d z := by ring
  rw [e]
  linarith [h2.2]

lemma linf_num {p c A : ℝ} {n : ℕ} (hp : 2 < p) (hpn : p * ((n : ℝ) - 2) < 2 * n) (hc : 0 < c)
    (hA : 0 ≤ A) : ∃ K : ℝ, 1 ≤ K ∧ ∀ U ≥ K, ∃ r > 0,
      A * (r ^ n) ^ (-(1 / p)) + c * (U ^ (p - 1) * r ^ 2) ≤ 3 / 4 * U := by
  have hp0 : 0 < p := by linarith
  obtain ⟨ρ, hρ, hρ2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ^ 2 = 1 / (4 * c) :=
    ⟨Real.sqrt (1 / (4 * c)), Real.sqrt_pos.2 (by positivity), Real.sq_sqrt (by positivity)⟩
  obtain ⟨θ, hθe⟩ : ∃ θ : ℝ, θ = (p - 2) * n / (2 * p) := ⟨_, rfl⟩
  have hθ : θ < 1 := by
    rw [hθe, div_lt_one (by positivity)]
    nlinarith
  obtain ⟨B, hBe⟩ : ∃ B : ℝ, B = A * (ρ ^ n) ^ (-(1 / p)) := ⟨_, rfl⟩
  have hB : 0 ≤ B := by rw [hBe]; positivity
  refine ⟨max 1 ((2 * B) ^ (1 / (1 - θ))), le_max_left _ _, fun U hU => ?_⟩
  have hU1 : 1 ≤ U := (le_max_left _ _).trans hU
  have hU0 : 0 < U := by linarith
  refine ⟨ρ * U ^ (-(p - 2) / 2), by positivity, ?_⟩
  have e1 : (U ^ (-(p - 2) / 2)) ^ 2 = U ^ (-(p - 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hU0.le]
    congr 1
    push_cast
    ring
  have e2 : c * (U ^ (p - 1) * (ρ * U ^ (-(p - 2) / 2)) ^ 2) = U / 4 := by
    have h : U ^ (p - 1) * U ^ (-(p - 2)) = U := by
      rw [← Real.rpow_add hU0, show p - 1 + -(p - 2) = 1 by ring, Real.rpow_one]
    rw [mul_pow, e1, hρ2]
    calc c * (U ^ (p - 1) * (1 / (4 * c) * U ^ (-(p - 2)))) =
        c * (1 / (4 * c)) * (U ^ (p - 1) * U ^ (-(p - 2))) := by ring
      _ = U / 4 := by rw [h]; field_simp
  have e3 : ((ρ * U ^ (-(p - 2) / 2)) ^ n) ^ (-(1 / p)) = (ρ ^ n) ^ (-(1 / p)) * U ^ θ := by
    rw [mul_pow, Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hU0.le, ← Real.rpow_mul hU0.le, hθe]
    congr 1
    field_simp
  have h4 : 2 * B ≤ U ^ (1 - θ) := by
    have h := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hU)
      (show 0 ≤ 1 - θ by linarith)
    rwa [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ (by linarith), Real.rpow_one] at h
  have h5 : 2 * B * U ^ θ ≤ U := by
    have h := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hU0.le θ)
    rwa [← Real.rpow_add hU0, sub_add_cancel, Real.rpow_one] at h
  rw [e2, e3, ← mul_assoc, ← hBe]
  linarith

section Linf
open OMA.P_arxiv_1909_04872_R1_H1_R1_H1

lemma ball_mass (D : Dom n) {p E : ℝ} (hp : 2 < p) (hE : 0 ≤ E) {u : Space n → ℝ}
    (hub : MemLp u ⊤ D.μ) (hL : eLpNorm u (ENNReal.ofReal p) D.μ ≤ ENNReal.ofReal E)
    (x₀ : Space n) {r : ℝ} (hr : 0 < r) :
    ∫ y in D.Ω ∩ Metric.ball x₀ r, max (u y) 0 ≤
      E * (r ^ n * (volume (Metric.ball (0 : Space n) 1)).toReal) ^ (1 - 1 / p) := by
  let ν := volume.restrict (D.Ω ∩ Metric.ball x₀ r)
  have hle : ν ≤ D.μ := Measure.restrict_mono inter_subset_left le_rfl
  have hfin : IsFiniteMeasure ν := ⟨(hle univ).trans_lt (measure_lt_top D.μ univ)⟩
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hm : MemLp u (ENNReal.ofReal p) ν := (hub.mono_exponent le_top).mono_measure hle
  have hi : Integrable u ν := hm.integrable h1p
  have h1 := Sing.down one_ne_zero ENNReal.ofReal_ne_top h1p hm
  rw [lpNorm_one_eq_integral_norm hm.1, ENNReal.toReal_one, div_one,
    ENNReal.toReal_ofReal (by linarith)] at h1
  have h2 : lpNorm u (ENNReal.ofReal p) ν ≤ E := by
    rw [← toReal_eLpNorm hm.1]
    exact ENNReal.toReal_le_of_le_ofReal hE ((eLpNorm_mono_measure u hle).trans hL)
  have h3 : ν.real univ ≤ r ^ n * (volume (Metric.ball (0 : Space n) 1)).toReal := by
    have e : ν.real univ = volume.real (D.Ω ∩ Metric.ball x₀ r) := by
      simp only [ν, Measure.real, Measure.restrict_apply_univ]
    have e' : volume.real (Metric.ball x₀ r) =
        r ^ n * (volume (Metric.ball (0 : Space n) 1)).toReal := by
      rw [Measure.real, volume_ball_scale D.hn x₀ hr.le, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
    rw [e, ← e']
    exact measureReal_mono inter_subset_right measure_ball_lt_top.ne
  have h0 : 0 ≤ 1 - 1 / p := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  calc ∫ y in D.Ω ∩ Metric.ball x₀ r, max (u y) 0 ≤ ∫ y, ‖u y‖ ∂ν := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun y => le_max_right _ _) hi.norm
          (Eventually.of_forall fun y => max_le (le_abs_self _) (abs_nonneg _))
    _ ≤ _ := h1
    _ ≤ _ := mul_le_mul h2 (Real.rpow_le_rpow measureReal_nonneg h3 h0)
        (Real.rpow_nonneg measureReal_nonneg _) hE

theorem linf (D : Dom n) {p : ℝ} (hp : 2 < p) (hp' : ENNReal.ofReal p < sobolevExponent n)
    {C E : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) : ∃ K₀ : ℝ, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 →
    ∀ (u g h : Space n → ℝ) (Du : Space n → Space n), HasZeroTraceGradient D.Ω u Du →
      MemLp u ⊤ D.μ → MemLp h ⊤ D.μ → (∀ᵐ z ∂D.μ, 0 ≤ h z ∧ 0 ≤ g z) →
      (∀ᵐ z ∂D.μ, h z ≤ C * (1 + (max (u z) 0) ^ (p - 1))) →
      WeakEq D ℓ u g h Du → eLpNorm Du 2 D.μ ≤ ENNReal.ofReal E → ∀ᵐ z ∂D.μ, u z ≤ K₀ := by
  obtain ⟨C₁, hS⟩ := sobolev_p D hp hp'
  have hC1 : 0 < C₁ := hS.2.1
  have hI := radMass_pos n
  have hJ := radShellMass_pos D.hn
  have hP := potConst_pos D.hn
  have hpn : p * ((n : ℝ) - 2) < 2 * n := by
    have hn := D.hn
    by_cases h2 : n = 2
    · subst h2
      norm_num
    · have h3 : (2 : ℝ) < n := by exact_mod_cast (by omega : 2 < n)
      have h4 : 0 < (n : ℝ) - 2 := by linarith
      rw [sobolevExponent, if_neg h2, ENNReal.ofReal_lt_ofReal_iff (by positivity),
        lt_div_iff₀ h4] at hp'
      exact hp'
  obtain ⟨V, hVe⟩ : ∃ V : ℝ, V = (volume (Metric.ball (0 : Space n) 1)).toReal := ⟨_, rfl⟩
  have hV : 0 ≤ V := by rw [hVe]; exact ENNReal.toReal_nonneg
  have hE' : 0 ≤ C₁ * E + 1 := by positivity
  obtain ⟨K, hK1, hK⟩ := linf_num (n := n) (c := (radShellMass n / radMass n) * (potConst n * (2 * (C + 1))))
    (A := (radMass n)⁻¹ * ((C₁ * E + 1) * V ^ (1 - 1 / p))) hp hpn (by positivity) (by positivity)
  refine ⟨K, fun ℓ hℓ hℓ1 u g h Du hu hub hhb hsign hgrow hweak hEu => ?_⟩
  have hL : eLpNorm u (ENNReal.ofReal p) D.μ ≤ ENNReal.ofReal (C₁ * E + 1) := by
    obtain ⟨x, hx, hx'⟩ := D.lift_test hu
    have h1 := Sing.Dom.sob_limit hS x one_pos
    rw [eLpNorm_congr_ae hx] at h1
    have h2 : ‖D.A x‖ ≤ E := by
      rw [Lp.norm_def, eLpNorm_congr_ae hx']
      exact ENNReal.toReal_le_of_le_ofReal hE hEu
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have := mul_le_mul_of_nonneg_left h2 hC1.le
    linarith
  have step : ∀ U ≥ K, (∀ᵐ z ∂D.μ, u z ≤ U) → ∀ᵐ z ∂D.μ, u z ≤ 3 / 4 * U := by
    intro U hU hUb
    have hU1 : 1 ≤ U := hK1.trans hU
    have hU0 : 0 < U := by linarith
    obtain ⟨r, hr, hrU⟩ := hK U hU
    have hΛ : ∀ᵐ z ∂D.μ, ℓ * h z ≤ 2 * (C + 1) * U ^ (p - 1) := by
      filter_upwards [hsign, hgrow, hUb] with z h1 h2 h3
      have a1 : (max (u z) 0) ^ (p - 1) ≤ U ^ (p - 1) :=
        Real.rpow_le_rpow (le_max_right _ _) (max_le h3 hU0.le) (by linarith)
      have a2 : 1 ≤ U ^ (p - 1) := Real.one_le_rpow hU1 (by linarith)
      have a3 : ℓ * h z ≤ h z := mul_le_of_le_one_left h1.1 hℓ1
      have a4 := mul_le_mul_of_nonneg_left (add_le_add a2 a1) hC
      linarith
    have hΛ0 : 0 < 2 * (C + 1) * U ^ (p - 1) := by positivity
    filter_upwards [radial_mean_value_ineq D.hn D.op D.bd hℓ hu hhb hsign hweak hΛ0.le hΛ] with x₀ hx
    have h1 := hx r hr
    have h2 := pot_same_r_le D.hn D.op hℓ hΛ0 hr hhb (hsign.mono fun _ h => h.1) hΛ x₀
    have h3 := ball_mass D hp hE' hub hL x₀ hr
    rw [← hVe] at h3
    have hs : 0 < r ^ n := by positivity
    have h4 : (radMass n * r ^ n)⁻¹ * ((C₁ * E + 1) * (r ^ n * V) ^ (1 - 1 / p)) =
        (radMass n)⁻¹ * ((C₁ * E + 1) * V ^ (1 - 1 / p)) * (r ^ n) ^ (-(1 / p)) := by
      rw [Real.mul_rpow hs.le hV, show -(1 / p) = -1 + (1 - 1 / p) by ring, Real.rpow_add hs,
        Real.rpow_neg_one, mul_inv]
      ring
    have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ radShellMass n / radMass n by positivity)
    have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (radMass n * r ^ n)⁻¹ by positivity)
    rw [h4] at h6
    have h7 : radShellMass n / radMass n * (potConst n * (2 * (C + 1) * U ^ (p - 1) * r ^ 2)) =
        radShellMass n / radMass n * (potConst n * (2 * (C + 1))) * (U ^ (p - 1) * r ^ 2) := by ring
    rw [h7] at h5
    refine le_trans (le_max_left (u x₀) 0) ?_
    linarith
  obtain ⟨U₀, hU₀, hb⟩ := Sing.ess_bound hub
  have it : ∀ k : ℕ, ∀ᵐ z ∂D.μ, u z ≤ max K ((3 / 4) ^ k * U₀) := by
    intro k
    induction k with
    | zero =>
      filter_upwards [hb] with z hz
      rw [pow_zero, one_mul]
      exact ((le_abs_self _).trans hz).trans (le_max_right _ _)
    | succ k ih =>
      filter_upwards [step _ (le_max_left _ _) ih] with z hz
      refine hz.trans ?_
      rcases max_cases K ((3 / 4) ^ k * U₀) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
        exact le_trans (by linarith) (le_max_left _ _)
      · rw [h]
        refine le_trans (le_of_eq ?_) (le_max_right _ _)
        rw [pow_succ]
        ring
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < K / (U₀ + 1) by positivity)
    (show (3 / 4 : ℝ) < 1 by norm_num)
  have hk' : (3 / 4 : ℝ) ^ k * U₀ ≤ K := by
    rw [lt_div_iff₀ (by positivity)] at hk
    have : (0 : ℝ) ≤ (3 / 4) ^ k := by positivity
    linarith
  filter_upwards [it k] with z hz
  rwa [max_eq_left hk'] at hz

end Linf

lemma wlin (D : Dom n) {γ : ℝ} (hγ : γ ∈ Ioo (0:ℝ) 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ u : D.W,
    ∫ z, D.d z ^ (-γ) * |D.J u z| ∂D.μ ≤ K * ‖D.A u‖ := by
  obtain ⟨b, pb, hb⟩ := D.bw
  obtain ⟨c, pc, hc⟩ := D.control
  have m := D.mass_nn
  refine ⟨(‖D.J‖ * c + b) * D.mass, by positivity, fun u => ?_⟩
  refine (wbound D hγ u one_pos).trans ?_
  rw [Real.one_rpow, Real.one_rpow, one_mul, one_mul, ← add_mul, mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ m
  rw [add_mul, mul_assoc]
  exact add_le_add ((D.J.le_opNorm u).trans
    (mul_le_mul_of_nonneg_left (hc u) (norm_nonneg D.J))) (hb u)

lemma mass_of (D : Dom n) : ∃ c : ℝ, 0 < c ∧ ∀ (ℓ : ℝ), 0 < ℓ →
    ∀ (u g h : Space n → ℝ) (Du : Space n → Space n), HasZeroTraceGradient D.Ω u Du →
      MemLp h ⊤ D.μ → (∀ᵐ z ∂D.μ, 0 ≤ h z ∧ 0 ≤ g z) → WeakEq D ℓ u g h Du →
      c * ∫ z, max (u z) 0 ∂D.μ ≤ ℓ * ∫ z, D.d z * h z ∂D.μ := by
  obtain ⟨w, C, hC, hw, hwd, hl⟩ :=
    OMA.P_arxiv_1909_04872_R1_H1_R1_H1.exists_core_barrier D.hn D.reg
  refine ⟨C⁻¹, by positivity, ?_⟩
  intro ℓ hℓ u g h Du hu hh hs he
  have k := OMA.P_arxiv_1909_04872_R1_H1_R1_H1.kato_inequality D.hn D.op D.bd hℓ hu hh hs he hw
    (fun z hz => (hwd z hz).1)
  have i1 : Integrable (fun z => max (u z) 0) D.μ :=
    (hu.1.integrable one_le_two).pos_part
  have i2 : Integrable (fun z => max (u z) 0 *
      (-OMA.P_arxiv_1909_04872_R1_H1_R1_H1.laplacian w z)) D.μ := by
    have m := cont_memLp D
      (OMA.P_arxiv_1909_04872_R1_H1_R1_H1.continuous_laplacian hw).neg ⊤
    convert i1.mul_of_top_right m using 1
    ext z
    exact mul_comm _ _
  have hi : Integrable h D.μ := hh.integrable le_top
  have i3 : Integrable (fun z => h z * w z) D.μ := by
    convert hi.mul_of_top_right (cont_memLp D hw.continuous ⊤) using 1
    ext z
    exact mul_comm _ _
  have i4 : Integrable (fun z => D.d z * h z) D.μ :=
    hi.mul_of_top_right (cont_memLp D D.dc ⊤)
  have a := integral_mono_ae i1 i2 (by
    filter_upwards [D.ae] with z hz
    have := mul_le_mul_of_nonneg_left (hl z hz) (le_max_right (u z) 0)
    simpa using this)
  have b := integral_mono_ae i3 (i4.const_mul C) (by
    filter_upwards [D.ae, hs] with z hz h0
    have := mul_le_mul_of_nonneg_left (hwd z hz).2 h0.1
    refine this.trans (le_of_eq ?_)
    change h z * (C * D.d z) = _
    ring)
  rw [integral_const_mul] at b
  rw [inv_mul_le_iff₀ hC]
  calc _ ≤ _ := a
    _ ≤ _ := k
    _ ≤ ℓ * (C * ∫ z, D.d z * h z ∂D.μ) := mul_le_mul_of_nonneg_left b hℓ.le
    _ = _ := by ring

lemma pow_split {p q L w : ℝ} (hp : 1 < p) (hq : p < q) (hL : 0 < L) (hw : 0 ≤ w) :
    w ^ p ≤ L ^ (p - 1) * w + L ^ (p - q) * w ^ q := by
  rcases hw.eq_or_lt with rfl | h
  · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    simp
  rcases le_total w L with k | k
  · have a : w ^ p = w ^ (p - 1) * w := by
      rw [← Real.rpow_add_one h.ne', sub_add_cancel]
    have := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hw k (by linarith : 0 ≤ p - 1)) hw
    have : 0 ≤ L ^ (p - q) * w ^ q := by positivity
    linarith
  · have a : w ^ p = w ^ (p - q) * w ^ q := by
      rw [← Real.rpow_add h, sub_add_cancel]
    have := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hL k (by linarith : p - q ≤ 0))
      (by positivity : 0 ≤ w ^ q)
    have : 0 ≤ L ^ (p - 1) * w := by positivity
    linarith

lemma interp (D : Dom n) {p : ℝ} (hp : 2 < p) (hp' : ENNReal.ofReal p < sobolevExponent n)
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) : ∃ L : ℝ, 0 ≤ L ∧ ∀ (u : D.W) (A : ℝ), 0 < A →
      ‖D.A u‖ ≤ M * A →
      Integrable (fun z => (max (D.J u z) 0 / A) ^ p) D.μ ∧
      ∫ z, (max (D.J u z) 0 / A) ^ p ∂D.μ ≤ L * ∫ z, max (D.J u z) 0 / A ∂D.μ + ε := by
  obtain ⟨q, q0, hq, hq'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hp'
  have pq : p < q := by
    by_contra! h
    exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal h)) hq
  have q2 : 0 < q := by linarith
  obtain ⟨C, hs⟩ := sobolev_p D (hp.trans pq) hq'
  have hC := hs.2.1
  let S := C * M + 1
  have hS : 0 < S := by unfold S; positivity
  obtain ⟨L, L1, L2⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_neg_atTop (sub_pos.mpr pq)).eventually
      (ge_mem_nhds (show 0 < ε / S ^ q by positivity)))).exists
  have hL : 0 < L := by linarith
  rw [neg_sub, le_div_iff₀ (by positivity)] at L2
  refine ⟨L ^ (p - 1), by positivity, fun u A hA ha => ?_⟩
  have e := Sing.Dom.sob_limit hs u hA
  have mu : MemLp (D.J u) (ENNReal.ofReal q) D.μ :=
    ⟨Lp.aestronglyMeasurable _, e.trans_lt ENNReal.ofReal_lt_top⟩
  have iq : Integrable (fun z => |D.J u z| ^ q) D.μ := by
    have := mu.integrable_norm_rpow (by simpa using q2) ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal q0, Real.norm_eq_abs] using this
  have bq : ∫ z, |D.J u z| ^ q ∂D.μ ≤ (S * A) ^ q := by
    rw [mu.eLpNorm_eq_integral_rpow_norm (by simpa using q2) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal q0] at e
    simp only [Real.norm_eq_abs] at e
    have t : C * ‖D.A u‖ + A ≤ S * A := by
      have := mul_le_mul_of_nonneg_left ha hC.le
      unfold S
      linarith
    have e2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp e
    have n0 : 0 ≤ ∫ z, |D.J u z| ^ q ∂D.μ := integral_nonneg fun z => by positivity
    have := Real.rpow_le_rpow (by positivity) (e2.trans t) q0
    rwa [← Real.rpow_mul n0, inv_mul_cancel₀ q2.ne', Real.rpow_one] at this
  have i1 : Integrable (fun z => max (D.J u z) 0 / A) D.μ :=
    ((Lp.memLp (D.J u)).integrable one_le_two).pos_part.div_const A
  have w0 (z) : 0 ≤ max (D.J u z) 0 / A := by positivity
  have pt (z) : (max (D.J u z) 0 / A) ^ p ≤
      L ^ (p - 1) * (max (D.J u z) 0 / A) + L ^ (p - q) * ((A ^ q)⁻¹ * |D.J u z| ^ q) := by
    refine (pow_split (by linarith) pq hL (w0 z)).trans (add_le_add le_rfl ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.div_rpow (le_max_right _ _) hA.le, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_max_right _ _) ?_ q0) (by positivity)
    exact max_le (le_abs_self _) (abs_nonneg _)
  have ib := (i1.const_mul (L ^ (p - 1))).add ((iq.const_mul (A ^ q)⁻¹).const_mul (L ^ (p - q)))
  have i2 : Integrable (fun z => (max (D.J u z) 0 / A) ^ p) D.μ := by
    refine ib.mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (i1.aestronglyMeasurable.aemeasurable.pow_const p).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (w0 z) p)]
      exact pt z
  refine ⟨i2, (integral_mono i2 ib pt).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (i1.const_mul _) ((iq.const_mul _).const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul]
  refine add_le_add le_rfl ?_
  calc _ ≤ L ^ (p - q) * ((A ^ q)⁻¹ * (S * A) ^ q) := by gcongr
    _ = L ^ (p - q) * S ^ q := by
      rw [Real.mul_rpow hS.le hA.le]
      field_simp
    _ ≤ ε := L2

lemma fpos {D : Dom n} {f : Space n → ℝ → ℝ} (hf : ReactionHypotheses D.Ω f) :
    ∀ᵐ z ∂D.μ, ∀ x : ℝ, 0 < x → 0 < f z x := by
  obtain ⟨_, _, r, a, _, _, _, _, _, _, _, hglb, _⟩ := hf
  have hq : ∀ᵐ z ∂D.μ, ∀ t : ℚ, (0 : ℝ) < t → ∀ x : ℝ, (t : ℝ) ≤ x → 0 < f z x := by
    rw [ae_all_iff]
    intro t
    by_cases ht : (0 : ℝ) < t
    · obtain ⟨m, hm, he⟩ := hglb t ht
      filter_upwards [he] with z hz
      exact fun _ x hx => hm.trans_le (hz.1 ⟨x, hx, rfl⟩)
    · exact Eventually.of_forall fun _ h => (ht h).elim
  filter_upwards [hq] with z hz x hx
  obtain ⟨t, ht, htx⟩ := exists_rat_btwn hx
  exact hz t ht x htx.le

lemma bump (D : Dom n) : ∃ (e : D.W) (S : Set (Space n)), MeasurableSet S ∧ 0 < D.μ.real S ∧
    (∀ᵐ z ∂D.μ, 0 ≤ D.J e z) ∧ ∀ᵐ z ∂D.μ, z ∈ S → D.J e z = 1 := by
  obtain ⟨x, hx⟩ := D.ne
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp D.op x hx
  let φ : ContDiffBump x := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hs : tsupport φ ⊆ D.Ω := by
    rw [φ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show r / 2 < r by linarith)).trans hb
  let t : D.Test := ⟨φ, φ.contDiff, φ.hasCompactSupport, hs⟩
  have v := Sing.Dom.val_test t
  refine ⟨D.embed t, Metric.ball x (r / 4), measurableSet_ball, ?_, ?_, ?_⟩
  · refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    unfold Dom.μ
    rw [Measure.restrict_apply measurableSet_ball, inter_eq_self_of_subset_left
      ((Metric.ball_subset_ball (by linarith)).trans hb)]
    exact (Metric.measure_ball_pos volume x (by linarith)).ne'
  · filter_upwards [v] with z hz
    rw [hz]
    exact φ.nonneg
  · filter_upwards [v] with z hz h
    rw [hz]
    exact φ.one_of_mem_closedBall (Metric.ball_subset_closedBall h)

set_option maxHeartbeats 4000000 in
theorem small (D : Dom n) {γ : ℝ} (hγ : γ ∈ Ioo (0:ℝ) 1) {f : Space n → ℝ → ℝ}
    (hf : ReactionHypotheses D.Ω f) {b : ℝ} (hb : 0 < b) :
    ∃ ℓ ∈ admissible D.Ω f γ, ℓ < b := by
  obtain ⟨p, C, hp, hp', hC, hfb, hsc⟩ := scale D hf
  obtain ⟨c₁, C₁, hc₁, hC₁, hop⟩ := hopf D hγ
  obtain ⟨c₂, hc₂, hmass⟩ := mass_of D
  have snem := sg_nem D hγ
  obtain ⟨K₁, hK₁, hlb⟩ := snem.lb hγ
  obtain ⟨K₂, hK₂, hwl⟩ := wlin D hγ
  obtain ⟨e, S, hSm, hθ, he0, he1⟩ := bump D
  have hfn := OMA.R_arxiv_1909_04872_R1.nonnegative_reaction hf
  have hfp := fpos hf
  have hf0 := hf.2.1
  set θ := D.μ.real S with hθd
  set V := D.μ.real univ with hVd
  have hV : 0 ≤ V := measureReal_nonneg
  set E := ‖D.A e‖ with hEd
  have hE : 0 ≤ E := norm_nonneg _
  let M := 4 * (E + K₁) + 1
  have hM : 0 < M := by unfold M; positivity
  let m := min 1 b
  have hm : 0 < m := lt_min one_pos hb
  have hC0 : 0 < C := by linarith
  let η := min (1 / 2) (θ / (4 * (V + 1)))
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hηV : η * V ≤ θ / 4 := by
    have : η ≤ θ / (4 * (V + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨L, hL, hint⟩ := interp D hp hp' hM.le (show 0 < θ / (4 * C) by positivity)
  let c₃ := θ / (2 * C * (η⁻¹ + L))
  have hc₃ : 0 < c₃ := by unfold c₃; positivity
  let T := max 1 (max (2 * C * V / θ) (max (2 * (M ^ 2 + K₂ * M) / (m * θ) + 1)
    ((C₁ + 1) / (c₁ * c₂ * c₃))))
  have T1 : 1 ≤ T := le_max_left _ _
  have T2 : 2 * C * V / θ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have T3 : 2 * (M ^ 2 + K₂ * M) / (m * θ) + 1 ≤ T :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have T4 : (C₁ + 1) / (c₁ * c₂ * c₃) ≤ T :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨A, N, K₀, hTA, hA, hTN, hK⟩ := hsc η ⟨hη0, hη1⟩ T
  have hA0 : 0 < A := by linarith
  have hN : 0 < N := lt_of_lt_of_le (by positivity) hTN
  have hTN' : T ≤ N := by nlinarith [one_le_pow₀ (n := 2) hA]
  obtain ⟨K', hK'⟩ := linf D hp hp' hC0.le (show 0 ≤ M * A by positivity)
  let K := max 1 (max K₀ K')
  have K1 : 1 ≤ K := le_max_left _ _
  have K2 : K₀ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have K3 : K' ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have Kp : 0 < K := by linarith
  have hKK := hK K K2
  have km : ∀ t, AEMeasurable (fun z => tr f K z t) D.μ := fun t => hf.1 _
  have kc : ∀ᵐ z ∂D.μ, Continuous (tr f K z) := by
    filter_upwards [hf0] with z hz
    exact hz.1.comp (continuous_const.max (continuous_const.min continuous_id))
  have kb : ∀ᵐ z ∂D.μ, ∀ t, 0 ≤ tr f K z t ∧ tr f K z t ≤ C * (1 + K ^ (p - 1)) := by
    filter_upwards [hfn, hfb] with z h1 h2 t
    have x0 : 0 ≤ max 0 (min K t) := le_max_left _ _
    refine ⟨h1 _ x0, (h2 _ x0).trans ?_⟩
    have : max 0 (min K t) ≤ K := max_le Kp.le (min_le_left _ _)
    have := Real.rpow_le_rpow x0 this (by linarith : 0 ≤ p - 1)
    exact mul_le_mul_of_nonneg_left (by linarith) hC0.le
  have k0 : ∀ᵐ z ∂D.μ, ∀ t ≤ 0, tr f K z t = 0 := by
    filter_upwards [hf0] with z hz t ht
    rw [tr, max_eq_left ((min_le_right _ _).trans ht), hz.2]
  have kp : ∀ᵐ z ∂D.μ, ∀ t > 0, 0 < tr f K z t := by
    filter_upwards [hfp] with z hz t ht
    exact hz _ (lt_max_of_lt_right (lt_min Kp ht))
  obtain ⟨Ck, knem⟩ := bd_nem D hγ km kc kb
  let u₀ : D.W := (2 * A) • e
  have hJ0 : ∀ᵐ z ∂D.μ, D.J u₀ z = 2 * A * D.J e z := by
    have : D.J u₀ = (2 * A) • D.J e := map_smul _ _ _
    rw [this]
    filter_upwards [Lp.coeFn_smul (2 * A) (D.J e)] with z hz
    rw [hz, Pi.smul_apply, smul_eq_mul]
  have hA0' : ‖D.A u₀‖ = 2 * A * E := by
    have : D.A u₀ = (2 * A) • D.A e := map_smul _ _ _
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h₀ : θ * N ≤ ∫ z, (∫ t in (0:ℝ)..D.J u₀ z, tr f K z t) ∂D.μ := by
    have a := integral_mono_ae ((integrable_const N).indicator hSm) (knem.int hγ u₀) (by
      filter_upwards [hJ0, he0, he1, hKK, kb] with z h1 h2 h3 h4 h5
      have pn : 0 ≤ ∫ t in (0:ℝ)..D.J u₀ z, tr f K z t := by
        rw [h1]
        exact intervalIntegral.integral_nonneg (by positivity) fun t _ => (h5 t).1
      by_cases hz : z ∈ S
      · rw [indicator_of_mem hz, h1, h3 hz, mul_one]
        exact h4.2.2
      · rw [indicator_of_notMem hz]
        exact pn)
    rwa [integral_indicator_const _ hSm, smul_eq_mul] at a
  obtain ⟨u, ℓ, hℓ, hub, hR, hen, hw⟩ :=
    minimizer D hγ km kc kb k0 kp (mul_pos hθ hN) u₀ h₀
  have hz := D.zero_trace u
  set a := ‖D.A u‖ with had
  have ha0 : 0 ≤ a := norm_nonneg _
  have haM : a ≤ M * A := by
    have l1 := hlb u
    have l2 := hlb u₀
    rw [hA0'] at l2
    unfold En at l1 l2
    rw [hA0'] at hen
    have l3 := (abs_le.mp l1).1
    have l4 := (abs_le.mp l2).2
    by_contra! hc
    have e1 : 0 ≤ (E + K₁) := by positivity
    have e2 : 0 < a := lt_of_le_of_lt (by positivity) hc
    have e3 : 4 * (E + K₁) * A < a := by
      refine lt_of_le_of_lt ?_ hc
      unfold M
      nlinarith
    have e4 : a * (4 * (E + K₁) * A) < a * a := mul_lt_mul_of_pos_left e3 e2
    have e5 : 4 * (E + K₁) * A * (E * A) ≤ a * (E * A) :=
      mul_le_mul_of_nonneg_right e3.le (by positivity)
    have e6 : K₁ * a ≤ K₁ * a * A := le_mul_of_one_le_right (by positivity) hA
    have e7 : K₁ * (2 * A * E) ≤ K₁ * (2 * A * E) * A := le_mul_of_one_le_right (by positivity) hA
    have e8 : 0 ≤ E * K₁ * A ^ 2 := by positivity
    have e9 : 0 ≤ E ^ 2 * A ^ 2 := by positivity
    nlinarith
  have hsum : θ * N / 2 ≤ ∫ z, tr f K z (D.J u z) * D.J u z ∂D.μ := by
    have a1 := integral_mono_ae (knem.int hγ u)
      ((knem.gint hγ (Lp.aestronglyMeasurable (D.J u)) u).add (integrable_const C)) (by
        filter_upwards [hKK] with z h4
        exact h4.2.1 _)
    simp only [Pi.add_apply] at a1
    rw [integral_add (knem.gint hγ (Lp.aestronglyMeasurable (D.J u)) u) (integrable_const C),
      integral_const, smul_eq_mul] at a1
    have a2 : 2 * C * V ≤ N * θ := (div_le_iff₀ hθ).mp (T2.trans hTN')
    change _ ≤ _ + V * C at a1
    linarith
  have hℓm : ℓ < m := by
    obtain ⟨i1, i2, i3⟩ := hw _ _ hz
    have b1 : (∫ z in D.Ω, ⟪D.A u z, D.A u z⟫_ℝ) = a ^ 2 := by
      rw [had, ← real_inner_self_eq_norm_sq, L2.inner_def]
    have b2 : (∫ z in D.Ω, sg D γ z (D.J u z) * D.J u z) ≤ K₂ * a := by
      refine (integral_mono_ae i1 (wint D hγ u) ?_).trans (hwl u)
      filter_upwards [snem.b] with z h
      have := h (D.J u z)
      rw [one_mul] at this
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) this.1).trans
        (mul_le_mul_of_nonneg_right this.2 (abs_nonneg _))
    rw [b1] at i3
    have b3 : ℓ * (θ * N / 2) ≤ a ^ 2 + K₂ * a :=
      (mul_le_mul_of_nonneg_left hsum hℓ).trans (by rw [← i3]; linarith)
    have b4 : a ^ 2 + K₂ * a ≤ (M ^ 2 + K₂ * M) * A ^ 2 := by
      have c1 : a ^ 2 ≤ (M * A) ^ 2 := pow_le_pow_left₀ ha0 haM 2
      have c2 : K₂ * a ≤ K₂ * (M * A) := mul_le_mul_of_nonneg_left haM hK₂
      have c3 : K₂ * M * A ≤ K₂ * M * A ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      nlinarith
    by_contra! hc
    have d1 : m * (θ * (T * A ^ 2) / 2) ≤ (M ^ 2 + K₂ * M) * A ^ 2 := by
      refine le_trans ?_ (b3.trans b4)
      refine mul_le_mul hc ?_ (by positivity) hℓ
      have := mul_le_mul_of_nonneg_left hTN hθ.le
      linarith
    have d2 : 2 * (M ^ 2 + K₂ * M) / (m * θ) < T := by linarith
    rw [div_lt_iff₀ (by positivity)] at d2
    have d3 : 0 < A ^ 2 := by positivity
    have d4 := mul_lt_mul_of_pos_right d2 d3
    linarith
  have hI : c₃ * A ≤ ∫ z, max (D.J u z) 0 ∂D.μ := by
    obtain ⟨j1, j2⟩ := hint u A hA0 haM
    have j0 : Integrable (fun z => max (D.J u z) 0 / A) D.μ :=
      ((Lp.memLp (D.J u)).integrable one_le_two).pos_part.div_const A
    set I := ∫ z, max (D.J u z) 0 / A ∂D.μ with hId
    have j3 : Integrable (fun z => C * (η⁻¹ * (max (D.J u z) 0 / A) +
        (max (D.J u z) 0 / A) ^ p)) D.μ := ((j0.const_mul η⁻¹).add j1).const_mul C
    have j4 : Integrable (fun z => N * (η + C * (η⁻¹ * (max (D.J u z) 0 / A) +
        (max (D.J u z) 0 / A) ^ p))) D.μ := ((integrable_const η).add j3).const_mul N
    have q1 := integral_mono_ae (knem.int hγ u) j4 (by
        filter_upwards [hKK] with z h4
        exact h4.1 _)
    have q2 : (∫ z, N * (η + C * (η⁻¹ * (max (D.J u z) 0 / A) + (max (D.J u z) 0 / A) ^ p)) ∂D.μ)
        = N * (V * η + C * (η⁻¹ * I + ∫ z, (max (D.J u z) 0 / A) ^ p ∂D.μ)) := by
      rw [integral_const_mul, integral_add (integrable_const η) j3, integral_const, smul_eq_mul,
        integral_const_mul, integral_add (j0.const_mul η⁻¹) j1, integral_const_mul]
    have q3 := hR.trans (q1.trans_eq q2)
    rw [mul_comm θ N] at q3
    have q4 := le_of_mul_le_mul_left q3 hN
    have q5 : C * (∫ z, (max (D.J u z) 0 / A) ^ p ∂D.μ) ≤ C * L * I + θ / 4 := by
      refine (mul_le_mul_of_nonneg_left j2 hC0.le).trans (le_of_eq ?_)
      field_simp
    have q6 : θ / 2 ≤ C * (η⁻¹ + L) * I := by nlinarith
    have q7 : I = (∫ z, max (D.J u z) 0 ∂D.μ) / A := integral_div _ _
    have q8 : c₃ ≤ I := by
      unfold c₃
      rw [div_le_iff₀ (by positivity)]
      linarith
    rw [q7, le_div_iff₀ hA0] at q8
    exact q8
  have hsgn : ∀ᵐ z ∂D.μ, 0 ≤ tr f K z (D.J u z) ∧ 0 ≤ sg D γ z (D.J u z) ∧
      sg D γ z (D.J u z) ≤ D.d z ^ (-γ) := by
    filter_upwards [kb, snem.b] with z h1 h2
    have := h2 (D.J u z)
    rw [one_mul] at this
    exact ⟨(h1 _).1, this⟩
  have hhm : MemLp (fun z => tr f K z (D.J u z)) ⊤ D.μ := by
    refine MemLp.of_bound (Sing.meas_substitution km kc (Lp.aestronglyMeasurable (D.J u)))
      (C * (1 + K ^ (p - 1))) ?_
    filter_upwards [kb] with z h
    rw [Real.norm_eq_abs, abs_of_nonneg (h _).1]
    exact (h _).2
  have hℓ0 : 0 < ℓ := by
    rcases hℓ.eq_or_lt with h | h
    · exfalso
      have src : Src D (D.J u) (fun z => -sg D γ z (D.J u z)) (D.A u) := by
        refine ⟨hz, fun v Dv hv => ?_⟩
        obtain ⟨i1, _, i3⟩ := hw v Dv hv
        simp only [neg_mul]
        refine ⟨i1.neg, ?_⟩
        rw [integral_neg]
        rw [← h, zero_mul] at i3
        linarith
      have := comparison D src (by
        filter_upwards [hsgn] with z h1 _
        linarith [h1.2.1])
      have t : ∫ z, max (D.J u z) 0 ∂D.μ = 0 := by
        rw [integral_congr_ae (g := fun _ => (0:ℝ)) (by
          filter_upwards [this] with z h1
          exact max_eq_right h1), integral_zero]
      rw [t] at hI
      have : 0 < c₃ * A := by positivity
      linarith
    · exact h
  have hms := hmass ℓ hℓ0 _ _ _ _ hz hhm (hsgn.mono fun z h => ⟨h.1, h.2.1⟩) hw
  have hlow := hop ℓ hℓ _ _ _ _ hz hhm hsgn hw
  have hbig : 1 ≤ c₁ * (ℓ * ∫ y, D.d y * tr f K y (D.J u y) ∂D.μ) - C₁ := by
    have r1 : C₁ + 1 ≤ A * (c₁ * c₂ * c₃) := (div_le_iff₀ (by positivity)).mp (T4.trans hTA)
    have r2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hI hc₂.le).trans hms) hc₁.le
    linarith
  have hdu : ∀ᵐ z ∂D.μ, D.d z ≤ D.J u z := by
    filter_upwards [hlow, D.dp] with z h1 h2
    exact (le_mul_of_one_le_left h2.le hbig).trans h1
  have hup : ∀ᵐ z ∂D.μ, D.J u z ≤ K := by
    have := hK' ℓ hℓ0 (hℓm.le.trans (min_le_left _ _)) _ _ _ _ hz hub hhm
      (hsgn.mono fun z h => ⟨h.1, h.2.1⟩) (by
        filter_upwards [hfb] with z h
        refine (h _ (le_max_left _ _)).trans ?_
        have : max 0 (min K (D.J u z)) ≤ max (D.J u z) 0 := by
          rw [max_comm]
          exact max_le_max (min_le_right _ _) le_rfl
        have := Real.rpow_le_rpow (le_max_left _ _) this (by linarith : 0 ≤ p - 1)
        exact mul_le_mul_of_nonneg_left (by linarith) hC0.le) hw (by
        rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (D.A u)), ← Lp.norm_def]
        exact ENNReal.ofReal_le_ofReal haM)
    exact this.mono fun z h => h.trans K3
  have eg : (fun z => sg D γ z (D.J u z)) =ᵐ[D.μ] fun z => D.J u z ^ (-γ) := by
    filter_upwards [hdu, D.dp] with z h1 h2
    simp only [sg]
    rw [abs_of_nonneg (h2.le.trans h1), max_eq_left h1]
  have eh : (fun z => tr f K z (D.J u z)) =ᵐ[D.μ] fun z => f z (D.J u z) := by
    filter_upwards [hdu, D.dp, hup] with z h1 h2 h3
    simp only [tr]
    rw [min_eq_right h3, max_eq_right (h2.le.trans h1)]
  refine ⟨ℓ, ⟨hℓ0, D.J u, D.A u, hz, hub, ?_, ?_, ⟨1, one_pos, ?_⟩, ?_⟩,
    hℓm.trans_le (min_le_right _ _)⟩
  · filter_upwards [hdu, D.dp] with z h1 h2
    exact h2.trans_le h1
  · refine Integrable.congr ?_ eg
    refine (D.sing hγ).mono' (Sing.meas_substitution snem.m snem.c
      (Lp.aestronglyMeasurable (D.J u))) ?_
    filter_upwards [hsgn] with z h
    rw [Real.norm_eq_abs, abs_of_nonneg h.2.1]
    exact h.2.2
  · filter_upwards [hdu] with z h
    rw [one_mul]
    exact h
  · intro v Dv hv
    obtain ⟨i1, i2, i3⟩ := hw v Dv hv
    have g1 : (fun z => sg D γ z (D.J u z) * v z) =ᵐ[D.μ] fun z => D.J u z ^ (-γ) * v z :=
      eg.mono fun z h => congrArg (fun a => a * v z) h
    have g2 : (fun z => tr f K z (D.J u z) * v z) =ᵐ[D.μ] fun z => f z (D.J u z) * v z :=
      eh.mono fun z h => congrArg (fun a => a * v z) h
    refine ⟨i1.congr g1, i2.congr g2, ?_⟩
    rw [← integral_congr_ae g1, ← integral_congr_ae g2]
    exact i3

end
end Crit

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_04872.main := by
  intro n hn Ω hΩ γ hγ f hf hcrit
  obtain ⟨ℓ, hℓ, hlt⟩ := Crit.small (⟨Ω, hn, hΩ⟩ : Sing.Dom n) hγ hf hcrit.1
  exact absurd (csInf_le ⟨0, fun _ h => h.1.le⟩ hℓ) (not_le.mpr hlt)
