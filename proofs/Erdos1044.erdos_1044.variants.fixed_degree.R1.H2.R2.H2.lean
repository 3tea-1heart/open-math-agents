import OMAReductions.R_Erdos1044_erdos_1044_variants_fixed_degree_R1_H2_R2

-- Credit: @mjkang-estrella
-- Connected-lemniscate theorem of Ch. Pommerenke (1959), Theorem 2
-- https://erdosproblems.ai/wiki/library/analysis/pommerenke_1959_some_problems_erdos_herzog_piranian/theorem_2
-- Erdős, Herzog and Piranian, https://www.erdosproblems.com/1044 and
-- Formal Conjectures. Fixed-degree variant suggested by Quanyu Tang.
-- Exterior map idea and step by @bennybuoy, difficulties noted by @justinehler
-- https://lefttosolve.com/p/Erdos1044.erdos_1044.variants.fixed_degree.R1.H2.R2.H2
-- Adapted chord comparison and removable singularities method from
-- @ksepehr, https://github.com/lefttosolve2/open-math-agents/pull/299707
-- (R2 of the fixed-degree variant). The connected-arc lemma there
-- references the proof of mo-453030
-- https://github.com/lefttosolve2/open-math-agents/blob/c52913e9ca86b2b5676162851feb4bc34c55d936/proofs/mo-453030.lean#L2145-L2154
--
-- Construct a normalized exterior coordinate by moving the roots inside
-- the connected sublevel set. Count fibres by the polynomial degree,
-- including on the boundary. Compare polygonal chord sums directly with
-- those of the circle by the maximum modulus principle.

open Polynomial Set Metric Filter Topology MeasureTheory MeasureTheory.Measure Erdos1044
open scoped Real

namespace Connected1044

noncomputable section

private def flip (a z : ℂ) : ℂ := a + z⁻¹
private def extSet (a : ℂ) (S : Set ℂ) := {z | z = 0 ∨ flip a z ∉ S}

private lemma flip_inj (a : ℂ) : Function.Injective (flip a) := by
  intro x y he
  simpa [flip] using he

private lemma flip_cont (a : ℂ) {z : ℂ} (hz : z ≠ 0) : ContinuousAt (flip a) z :=
  continuousAt_const.add (continuousAt_id.inv₀ hz)

private lemma ext_compact {a : ℂ} {S : Set ℂ} (hs : IsOpen S) (ha : a ∈ S) :
    IsCompact (extSet a S) := by
  have closed : IsClosed (extSet a S) := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro z hz
    have h : z ≠ 0 ∧ flip a z ∈ S := by simpa [extSet] using hz
    filter_upwards [eventually_ne_nhds h.1, (flip_cont a h.1).preimage_mem_nhds
      (hs.mem_nhds h.2)] with w hw hw'
    exact fun he => he.elim hw (fun e => e hw')
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp hs a ha
  apply IsCompact.of_isClosed_subset (isCompact_closedBall (0:ℂ) r⁻¹) closed
  intro z hz
  rw [mem_closedBall_zero_iff]
  by_contra! he
  have hn : z ≠ 0 := norm_ne_zero_iff.mp ((inv_pos.mpr hr).trans he).ne'
  apply hz.resolve_left hn
  apply hr'
  rw [mem_ball,dist_eq_norm,flip,add_sub_cancel_left,norm_inv]
  exact (inv_lt_comm₀ ((inv_pos.mpr hr).trans he) hr).mpr he

private def lin (a b z : ℂ) : ℂ := 1+(a-b)*z

private lemma lin_ne {a b z : ℂ} {S : Set ℂ} (hb : b ∈ S) (hz : z ∈ extSet a S) :
    lin a b z ≠ 0 := by
  by_cases h : z = 0
  · simp [lin,h]
  have hn : flip a z ≠ b := fun e => (hz.resolve_left h) (e ▸ hb)
  rw [show lin a b z = (flip a z - b)*z by unfold lin flip; field_simp; ring]
  exact mul_ne_zero (sub_ne_zero.mpr hn) h

private def logAt (a : ℂ) (D : Set ℂ) (b : ℂ) : Prop :=
  ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f D ∧ f 0 = 0 ∧ ∀ z ∈ D, Complex.exp (f z) = lin a b z

private lemma logLocal {a b : ℂ} {S : Set ℂ} (hd : IsCompact (extSet a S)) (hb : b ∈ S) :
    ∀ᶠ c in 𝓝 b, logAt a (extSet a S) b ↔ logAt a (extSet a S) c := by
  have h : ∀ᶠ c in 𝓝 b, ∀ z ∈ extSet a S, lin a c z / lin a b z ∈ Complex.slitPlane := by
    apply hd.eventually_forall_of_forall_eventually
    intro z hz
    have hn := lin_ne hb hz
    have hc : ContinuousAt (fun q : ℂ × ℂ => lin a q.1 q.2 / lin a b q.2) (b,z) := by
      apply ContinuousAt.div
      · unfold lin; fun_prop
      · unfold lin; fun_prop
      · exact hn
    exact hc (Complex.isOpen_slitPlane.mem_nhds (by simp [hn]))
  filter_upwards [h] with c hc
  let g := fun z => Complex.log (lin a c z / lin a b z)
  have ga : AnalyticOnNhd ℂ g (extSet a S) := by
    intro z hz
    have hn : AnalyticAt ℂ (lin a c) z := by unfold lin; fun_prop
    have hm : AnalyticAt ℂ (lin a b) z := by unfold lin; fun_prop
    exact (hn.div hm (lin_ne hb hz)).clog (hc z hz)
  have ge (z) (hz : z ∈ extSet a S) : Complex.exp (g z) * lin a b z = lin a c z := by
    rw [show g z = _ from rfl,Complex.exp_log (Complex.slitPlane_ne_zero (hc z hz))]
    exact div_mul_cancel₀ _ (lin_ne hb hz)
  constructor
  · rintro ⟨f,hf,h0,he⟩
    refine ⟨fun z => g z+f z,ga.add hf,by simp [g,lin,h0],?_⟩
    intro z hz
    rw [Complex.exp_add,he z hz,ge z hz]
  · rintro ⟨f,hf,h0,he⟩
    refine ⟨fun z => f z-g z,hf.sub ga,by simp [g,lin,h0],?_⟩
    intro z hz
    rw [Complex.exp_sub,he z hz,← ge z hz]
    exact mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)

private lemma logAll {a : ℂ} {S : Set ℂ} (hs : IsOpen S) (hp : IsPreconnected S)
    (ha : a ∈ S) : ∀ b ∈ S, logAt a (extSet a S) b := by
  let U := S ∩ {b | logAt a (extSet a S) b}
  have h := ext_compact hs ha
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro b hb
    filter_upwards [hs.mem_nhds hb.1, logLocal h hb.1] with c h1 h2
    exact ⟨h1,h2.mp hb.2⟩
  have haa : a ∈ U := ⟨ha, fun _ => 0, analyticOnNhd_const, rfl, by simp [lin]⟩
  have hu : closure U ∩ S ⊆ U := by
    intro b hb
    obtain ⟨c,hc,hco⟩ := mem_closure_iff_frequently.mp hb.1 |>.and_eventually
      (logLocal h hb.2) |>.exists
    exact ⟨hb.2,hco.mpr hc.2⟩
  intro b hb
  exact (hp.subset_of_closure_inter_subset ho ⟨a,ha,haa⟩ hu hb).2

private def inside (p : ℂ[X]) := {z | ‖p.eval z‖ < 1}

private structure Exterior (p : ℂ[X]) where
  n : ℕ
  hn : 0 < n
  deg : p.natDegree = n
  a : ℂ
  compact : IsCompact (extSet a (inside p))
  e : ℂ → ℂ
  an : AnalyticOnNhd ℂ e (extSet a (inside p))
  e0 : e 0 = 1
  ene : ∀ z : ℂ, e z ≠ 0
  eqn : ∀ z ∈ extSet a (inside p), z ≠ 0 → p.eval (flip a z) * (z*e z)^n = 1

private lemma construct {p : ℂ[X]} (hp : IsAdmissible p) (hs : IsConnected (inside p)) :
    Nonempty (Exterior p) := by
  obtain ⟨n,hn,r,_,h⟩ := hp
  have deg : p.natDegree = n := by rw [h]; simp
  have roots (i : Fin n) : r i ∈ inside p := by
    have hr : p.eval (r i) = 0 := by
      rw [h,eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    simp [inside,hr]
  let a := r ⟨0,hn⟩
  have ha : a ∈ inside p := roots _
  have op : IsOpen (inside p) := isOpen_lt p.continuous.norm continuous_const
  choose L hL h0 hExp using fun i => logAll op hs.isPreconnected ha _ (roots i)
  let e (z : ℂ) := Complex.exp (-(∑ i, L i z)/(n:ℂ))
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨⟨n,hn,deg,a,ext_compact op ha,e,?_,?_,fun _ => Complex.exp_ne_zero _,?_⟩⟩
  · intro z hz
    have hh : AnalyticAt ℂ (fun y => ∑ i, L i y) z :=
      Finset.analyticAt_fun_sum _ fun i _ => hL i z hz
    exact (hh.neg.div analyticAt_const hn').cexp
  · simp [e,h0]
  · intro z hz hz'
    have he : p.eval (flip a z) * z^n = Complex.exp (∑ i, L i z) := by
      rw [h,eval_prod,show z^n = ∏ _ : Fin n, z by simp,
        ← Finset.prod_mul_distrib, Complex.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hExp i z hz,eval_sub,eval_X,eval_C]
      unfold lin flip
      field_simp
      ring
    rw [mul_pow,← mul_assoc,he]
    unfold e
    rw [← Complex.exp_nat_mul,mul_div_cancel₀ _ hn',← Complex.exp_add,
      add_neg_cancel,Complex.exp_zero]

namespace Exterior

variable {p : ℂ[X]} (s : Exterior p)

private abbrev D := extSet s.a (inside p)
private def h (z : ℂ) := z*s.e z

private lemma ha : AnalyticOnNhd ℂ s.h s.D :=
  fun z hz => analyticAt_id.mul (s.an z hz)

private lemma h0 : s.h 0 = 0 := by simp [h]

private lemma zero_mem : 0 ∈ s.D := Or.inl rfl

private lemma zero_iff (z : ℂ) : s.h z = 0 ↔ z = 0 := by simp [h,s.ene]

private lemma relation {z : ℂ} (hz : z ∈ s.D) (hz' : z ≠ 0) :
    p.eval (flip s.a z) = ((s.h z)^s.n)⁻¹ :=
  eq_inv_of_mul_eq_one_left (s.eqn z hz hz')

private lemma norm_eq {z : ℂ} (hz : z ∈ s.D) (hz' : z ≠ 0) :
    ‖p.eval (flip s.a z)‖*‖s.h z‖^s.n = 1 := by
  rw [← norm_pow,← norm_mul]
  exact (congrArg norm (s.eqn z hz hz')).trans norm_one

private lemma hmem {z : ℂ} (hz : z ∈ s.D) : s.h z ∈ closedBall (0:ℂ) 1 := by
  rw [mem_closedBall_zero_iff]
  by_cases hz' : z=0
  · simp [hz',s.h0]
  have hp : 1 ≤ ‖p.eval (flip s.a z)‖ := le_of_not_gt (hz.resolve_left hz')
  by_contra! bad
  have hh := one_lt_pow₀ bad s.hn.ne'
  exact hh.not_ge (by
    calc
      _ ≤ ‖p.eval (flip s.a z)‖ * ‖s.h z‖^s.n :=
        le_mul_of_one_le_left (by positivity) hp
      _ = _ := s.norm_eq hz hz')

private def fibre (w : ℂ) := {z ∈ s.D | s.h z ^ s.n = w ^ s.n}

private lemma small {w : ℂ} (hw : w ≠ 0) :
    (s.fibre w).Finite ∧ (s.fibre w).ncard ≤ s.n := by
  classical
  let P := p-C ((w^s.n)⁻¹)
  have hd : P.natDegree = s.n := by rw [natDegree_sub_C,s.deg]
  have hp : P ≠ 0 := by
    intro he
    rw [he,natDegree_zero] at hd
    exact s.hn.ne hd
  have hf : MapsTo (flip s.a) (s.fibre w) (↑P.roots.toFinset : Set ℂ) := by
    rintro z ⟨hz,he⟩
    have h : z ≠ 0 := by
      intro h0
      rw [h0,s.h0,zero_pow s.hn.ne'] at he
      exact pow_ne_zero s.n hw he.symm
    rw [Finset.mem_coe, Multiset.mem_toFinset,mem_roots hp,IsRoot.def]
    unfold P
    rw [eval_sub,eval_C,s.relation hz h,he,sub_self]
  have hi := (flip_inj s.a).injOn (s:=s.fibre w)
  refine ⟨((P.roots.toFinset.finite_toSet.subset hf.image_subset).of_finite_image hi),
    (ncard_le_ncard_of_injOn _ hf hi P.roots.toFinset.finite_toSet).trans ?_⟩
  rw [ncard_coe_finset,← hd]
  exact (Multiset.toFinset_card_le _).trans (card_roots' _)

private lemma interiorD {z : ℂ} (hz : z ∈ s.D) (hw : ‖s.h z‖ < 1) :
    s.D ∈ 𝓝 z := by
  by_cases h0 : z=0
  · subst z
    have hdeg : 0 < p.degree := by
      exact natDegree_pos_iff_degree_pos.mp (s.deg.symm ▸ s.hn)
    have hc := (p.isProperMap_eval hdeg).isCompact_preimage (isCompact_closedBall (0:ℂ) 1)
    obtain ⟨r,hr,hsub⟩ := hc.isBounded.subset_closedBall_lt 0 s.a
    filter_upwards [ball_mem_nhds (0:ℂ) (inv_pos.mpr hr)] with w hw
    by_cases hw' : w=0
    · exact Or.inl hw'
    right
    intro he
    have hl := hsub (show flip s.a w ∈ p.eval ⁻¹' closedBall (0:ℂ) 1 by
      exact mem_closedBall_zero_iff.mpr (le_of_lt he))
    rw [mem_closedBall,dist_eq_norm,flip,add_sub_cancel_left,norm_inv] at hl
    rw [mem_ball_zero_iff] at hw
    exact hl.not_gt ((lt_inv_comm₀ (norm_pos_iff.mpr hw') hr).mp hw)
  have hb : 1 < ‖p.eval (flip s.a z)‖ := by
    by_contra! h
    have h' := pow_lt_one₀ (norm_nonneg _) hw s.hn.ne'
    exact h'.not_ge ((s.norm_eq hz h0).symm.le.trans (mul_le_of_le_one_left (by positivity) h))
  have hc : ContinuousAt (fun w => ‖p.eval (flip s.a w)‖) z :=
    (p.continuous.continuousAt.comp (flip_cont s.a h0)).norm
  filter_upwards [hc.eventually (lt_mem_nhds hb)] with w hw'
  exact Or.inr (not_lt.mpr hw'.le)

private lemma openAt {z : ℂ} (hz : z ∈ s.D) (hw : s.h z ∈ ball (0:ℂ) 1) :
    s.h z ∈ interior (s.h '' s.D) := by
  have hmem := s.interiorD hz (mem_ball_zero_iff.mp hw)
  rw [mem_interior_iff_mem_nhds]
  rcases (s.ha z hz).eventually_constant_or_nhds_le_map_nhds with bad|open_map
  · have small : {x ∈ s.D | s.h x = s.h z}.Finite := by
      by_cases he : s.h z = 0
      · refine (finite_singleton (0:ℂ)).subset fun x hx => ?_
        exact (s.zero_iff x).mp (hx.2.trans he)
      · exact (s.small he).1.subset fun x hx => ⟨hx.1,congrArg (· ^ s.n) hx.2⟩
    exact False.elim ((infinite_of_mem_nhds _ (inter_mem hmem bad)) small)
  · exact open_map (image_mem_map hmem)

private lemma onto : s.h '' s.D = closedBall (0:ℂ) 1 := by
  have hc : IsClosed (s.h '' s.D) := (s.compact.image_of_continuousOn s.ha.continuousOn).isClosed
  have hb : (ball (0:ℂ) 1) ⊆ interior (s.h '' s.D) := by
    apply (convex_ball (0:ℂ) 1).isPreconnected.subset_of_closure_inter_subset isOpen_interior
    · have hh : s.h 0 ∈ ball (0:ℂ) 1 := by simp [s.h0]
      exact ⟨_,hh,s.openAt s.zero_mem hh⟩
    · intro w hw
      obtain ⟨z,hz,rfl⟩ := closure_minimal interior_subset hc hw.1
      exact s.openAt hz hw.2
  refine Subset.antisymm (fun _ ⟨z,hz,he⟩ => he ▸ s.hmem hz) ?_
  rw [← closure_ball _ one_ne_zero]
  exact closure_minimal (hb.trans interior_subset) hc

private lemma injective : InjOn s.h s.D := by
  classical
  intro x hx y hy e
  let w := s.h x
  by_cases hw : w=0
  · exact ((s.zero_iff x).mp hw).trans ((s.zero_iff y).mp (e.symm.trans hw)).symm
  obtain ⟨hf,hc⟩ := s.small hw
  have subset : (nthRootsFinset s.n (w^s.n) : Set ℂ) ⊆ s.h '' s.fibre w := by
    intro t ht
    have he := (mem_nthRootsFinset s.hn _).mp ht
    have hn : ‖t‖ = ‖w‖ := by
      apply pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) s.hn.ne' |>.mp
      rw [← norm_pow,← norm_pow,he]
    have hm : t ∈ s.h '' s.D := by
      rw [s.onto,mem_closedBall_zero_iff,hn]
      exact mem_closedBall_zero_iff.mp (s.hmem hx)
    obtain ⟨z,hz,rfl⟩ := hm
    exact ⟨z,⟨hz,he⟩,rfl⟩
  have hcard := ncard_le_ncard subset (hf.image s.h)
  have hp := Complex.isPrimitiveRoot_exp s.n s.hn.ne'
  rw [ncard_coe_finset,nthRootsFinset,Multiset.toFinset_card_of_nodup
    (hp.nthRoots_nodup (pow_ne_zero _ hw)),hp.card_nthRoots,if_pos ⟨w,rfl⟩] at hcard
  have hi := injOn_of_ncard_image_eq ((ncard_image_le hf).antisymm (hc.trans hcard)) hf
  exact hi ⟨hx,rfl⟩ ⟨hy,congrArg (·^s.n) e.symm⟩ e

private def g := Function.invFunOn s.h s.D

private lemma left : LeftInvOn s.g s.h s.D := s.injective.leftInvOn_invFunOn

private lemma right {w : ℂ} (hw : w ∈ closedBall (0:ℂ) 1) : s.h (s.g w) = w :=
  (show SurjOn s.h s.D (closedBall (0:ℂ) 1) from s.onto.ge).rightInvOn_invFunOn hw

private lemma gmem {w : ℂ} (hw : w ∈ closedBall (0:ℂ) 1) : s.g w ∈ s.D := by
  rw [← s.onto] at hw
  obtain ⟨z,hz,rfl⟩ := hw
  rwa [s.left hz]

private lemma gc : ContinuousOn s.g (closedBall 0 1) := by
  rw [← s.onto]
  refine continuousOn_iff_isClosed.mpr fun t ht =>
    ⟨s.h '' (t ∩ s.D), ?_, ?_⟩
  · exact ((s.compact.inter_left ht).image_of_continuousOn
      (s.ha.continuousOn.mono inter_subset_right)).isClosed
  · rw [inter_eq_self_of_subset_left (image_mono inter_subset_right), s.left.image_inter']

private lemma gne {w : ℂ} (hw : w ∈ closedBall (0:ℂ) 1) (hne : w ≠ 0) : s.g w ≠ 0 := by
  rw [Ne,← s.zero_iff,s.right hw]
  exact hne

private def f (w : ℂ) := flip s.a (s.g w)
private def F (w : ℂ) := s.e (s.g w)

private lemma fc : ContinuousOn s.f (sphere 0 1) := by
  intro w hw
  have hw' := sphere_subset_closedBall hw
  exact (flip_cont s.a (s.gne hw' (norm_ne_zero_iff.mp
    ((mem_sphere_zero_iff_norm.mp hw).trans_ne one_ne_zero)))).comp_continuousWithinAt
    ((s.gc.mono sphere_subset_closedBall) w hw)

private lemma fi : InjOn s.f (closedBall 0 1) := by
  intro x hx y hy h
  exact (s.right hx).symm.trans ((congrArg s.h ((flip_inj _) h)).trans (s.right hy))

private lemma Fc : ContinuousOn s.F (closedBall 0 1) :=
  s.an.continuousOn.comp s.gc (fun _ => s.gmem)

private lemma F0 : s.F 0 = 1 := by
  have e := s.left s.zero_mem
  rw [s.h0] at e
  rw [F,e,s.e0]

private lemma f_rel {w : ℂ} (hw : w ∈ closedBall (0:ℂ) 1) (hne : w ≠ 0) :
    p.eval (s.f w) = (w^s.n)⁻¹ := by
  rw [f,s.relation (s.gmem hw) (s.gne hw hne),s.right hw]

private lemma F_rel {w : ℂ} (hw : w ∈ closedBall (0:ℂ) 1) (hne : w ≠ 0) :
    s.F w = w*(s.f w-s.a) := by
  rw [F,f,flip,add_sub_cancel_left,← div_eq_mul_inv]
  exact (eq_div_iff (s.gne hw hne)).mpr ((mul_comm _ _).trans (s.right hw))

private lemma Fa : AnalyticOnNhd ℂ s.F (ball 0 1) := by
  let T := {w ∈ closedBall (0:ℂ) 1 | p.derivative.IsRoot (s.f w)}
  have hdeg : 0 < p.natDegree := s.deg.symm ▸ s.hn
  have ht : T.Finite := by
    apply Finite.of_finite_image _ (s.fi.mono (show T ⊆ _ from inter_subset_left))
    exact (finite_setOfPred_isRoot (derivative_ne_zero.mpr hdeg.ne')).subset
      (fun _ ⟨w,hw,he⟩ => he ▸ hw.2)
  have hdiff : ∀ w ∈ ball (0:ℂ) 1 \ insert 0 T, DifferentiableAt ℂ s.F w := by
    rintro w ⟨hw,hout⟩
    have h0 : w ≠ 0 := fun he => hout (Or.inl he)
    have hw' := ball_subset_closedBall hw
    have hd : p.derivative.eval (s.f w) ≠ 0 := fun he => hout (Or.inr ⟨hw',he⟩)
    have hne : ∀ᶠ v in 𝓝 w, v ∈ closedBall (0:ℂ) 1 ∧ v ≠ 0 :=
      (eventually_mem_set.mpr (closedBall_mem_nhds_of_mem hw)).and (eventually_ne_nhds h0)
    have hc : ContinuousAt s.f w := (flip_cont s.a (s.gne hw' h0)).comp
      (s.gc.continuousAt (closedBall_mem_nhds_of_mem hw))
    have hp := p.hasStrictDerivAt (s.f w)
    let ψ := HasStrictDerivAt.localInverse _ _ _ hp hd
    have hψ : DifferentiableAt ℂ ψ ((w^s.n)⁻¹) := by
      rw [← s.f_rel hw' h0]
      exact (hp.to_localInverse hd).hasDerivAt.differentiableAt
    have hg : DifferentiableAt ℂ (fun v : ℂ => (v^s.n)⁻¹) w :=
      (differentiableAt_id.pow _).inv (pow_ne_zero _ h0)
    have hf : DifferentiableAt ℂ s.f w := by
      apply (hψ.comp w hg).congr_of_eventuallyEq
      filter_upwards [hne,hc.eventually (hp.eventually_left_inverse hd)] with v hv he
      change s.f v = ψ ((v^s.n)⁻¹)
      rw [← s.f_rel hv.1 hv.2]
      exact he.symm
    apply (differentiableAt_id.mul (hf.sub_const s.a)).congr_of_eventuallyEq
    exact hne.mono fun v hv => s.F_rel hv.1 hv.2
  have an := (Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable
    (R:=1) (ht.insert 0).countable s.Fc hdiff one_pos).analyticOnNhd
  rwa [Metric.eball_coe,NNReal.coe_one] at an

private lemma boundary : s.f '' sphere 0 1 ⊆ frontier (inside p) := by
  have ho : IsOpenMap p.eval := by
    rcases (AnalyticOnNhd.eval_polynomial p).is_constant_or_isOpenMap with ⟨w,h⟩|h
    · have hp : p = C w := Polynomial.funext (by simpa using h)
      have hd := (s.deg.symm.trans (congrArg natDegree hp)).trans (natDegree_C w)

      exact False.elim (s.hn.ne' hd)
    · exact h
  rintro _ ⟨w,hw,rfl⟩
  have he := mem_sphere_zero_iff_norm.mp hw
  have h : ‖p.eval (s.f w)‖ = 1 := by
    rw [s.f_rel (sphere_subset_closedBall hw) (norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)),
      norm_inv,norm_pow,he,one_pow,inv_one]
  rw [show inside p = p.eval ⁻¹' ball (0:ℂ) 1 by ext; simp [inside], frontier,
    (isOpen_ball.preimage p.continuous).interior_eq]
  refine ⟨ho.preimage_closure_subset_closure_preimage ?_,?_⟩
  · rw [closure_ball _ one_ne_zero]
    exact mem_closedBall_zero_iff.mpr h.le
  · exact fun hx => h.not_lt (mem_ball_zero_iff.mp hx)

end Exterior
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c52913e9ca86b2b5676162851feb4bc34c55d936/proofs/mo-453030.lean#L2145-L2154 (via LTS Wiki)
private theorem chord_le_arc_length {A : Set ℂ} (conn : IsPreconnected A)
    {x y : ℂ} (hx : x ∈ A) (hy : y ∈ A) : edist x y ≤ μH[1] A := by
  let f := dist x
  have lip : LipschitzWith 1 f := LipschitzWith.dist_right x
  have c := conn.image f lip.continuous.continuousOn
  have h0 : (0:ℝ) ∈ f '' A := ⟨x,hx,dist_self x⟩
  have hd : dist x y ∈ f '' A := ⟨y,hy,rfl⟩
  have lower : μH[1] (Icc 0 (dist x y)) ≤ μH[1] (f '' A) := measure_mono (c.Icc_subset h0 hd)
  rw [hausdorffMeasure_real,Real.volume_Icc,sub_zero,← edist_dist] at lower
  exact lower.trans (by simpa using lip.hausdorffMeasure_image_le (d:=1) (by norm_num) A)

/-- Any nondecreasing list of parameters on an injective arc
gives a lower bound on the one-dimensional Hausdorff measure. -/
private lemma chords {f : ℝ → ℂ} {u : ℕ → ℝ} (mono : Monotone u) (k : ℕ)
    (hc : ContinuousOn f (Icc (u 0) (u k))) (hi : InjOn f (Icc (u 0) (u k))) :
    ∑ j ∈ Finset.range k, edist (f (u (j+1))) (f (u j)) ≤ μH[1] (f '' Icc (u 0) (u k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have le1 : u 0 ≤ u k := mono (Nat.zero_le _)
    have le2 : u k ≤ u (k+1) := mono (Nat.le_succ _)
    have L : Icc (u 0) (u k) ⊆ Icc (u 0) (u (k+1)) := Icc_subset_Icc le_rfl le2
    have R : Icc (u k) (u (k+1)) ⊆ Icc (u 0) (u (k+1)) := Icc_subset_Icc le1 le_rfl
    let A := f '' Icc (u 0) (u k)
    let B := f '' Icc (u k) (u (k+1))
    have conn : IsPreconnected B := isPreconnected_Icc.image f (hc.mono R)
    have measurable : MeasurableSet B :=
      (isCompact_Icc.image_of_continuousOn (hc.mono R)).measurableSet
    have overlap : A ∩ B ⊆ {f (u k)} := by
      rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, he⟩⟩
      have e := hi (R hy) (L hx) he
      have xk : x = u k := le_antisymm hx.2 (e ▸ hy.1)
      exact congrArg f xk
    let _ := nullSingletonClass_hausdorff ℂ (d := 1) one_pos
    have zero : μH[1] (A ∩ B) = 0 := measure_mono_null overlap (measure_singleton _)
    have add := measure_union_add_inter (μ := μH[1]) A measurable
    rw [zero, add_zero] at add
    have cover : f '' Icc (u 0) (u (k+1)) = A ∪ B := by
      rw [← Icc_union_Icc_eq_Icc le1 le2, image_union]
    rw [Finset.sum_range_succ, cover, add]
    exact add_le_add (ih (hc.mono L) (hi.mono L))
      (chord_le_arc_length conn ⟨_, right_mem_Icc.mpr le2, rfl⟩ ⟨_, left_mem_Icc.mpr le2, rfl⟩)

private lemma rotatedChords {g : ℂ → ℂ} (gc : ContinuousOn g (sphere 0 1))
    (hi : InjOn g (sphere 0 1)) (w : ℂ) (hw : w ∈ sphere (0 : ℂ) 1)
    {u : ℕ → ℝ} (mono : Monotone u) (mem : ∀ i, u i ∈ Ico 0 (2 * π)) (k : ℕ) :
    ∑ j ∈ Finset.range k, edist (g (w * Circle.exp (u (j+1)))) (g (w * Circle.exp (u j))) ≤
      μH[1] (g '' sphere 0 1) := by
  let v : ℝ → ℂ := fun t => w * Circle.exp t
  have vw : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have vv (t : ℝ) : v t ∈ sphere (0 : ℂ) 1 := by
    simp [v, vw]
  have vo : MapsTo v (Icc (u 0) (u k)) (sphere (0 : ℂ) 1) :=
    fun t _ => vv t
  have vi : InjOn v (Icc (u 0) (u k)) := by
    have wne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [vw]; exact one_ne_zero)
    have ran : Icc (u 0) (u k) ⊆ Ico 0 (2*π) :=
      fun t ht => ⟨(mem 0).1.trans ht.1, ht.2.trans_lt (mem k).2⟩
    intro x hx y hy e
    exact (Circle.exp_injOn_Ico (by simp : 2*π - 0 ≤ 2*π)) (ran hx) (ran hy)
      (Subtype.ext (mul_left_cancel₀ wne e))
  have vc : Continuous v := continuous_const.mul (continuous_subtype_val.comp Circle.exp.continuous)
  refine (chords mono k (gc.comp vc.continuousOn vo) (hi.comp vi vo)).trans ?_
  exact measure_mono (fun _ ⟨t, _, e⟩ => ⟨v t, vv t, e⟩)

/-- A scalar supporting functional for the polygonal length. -/
private lemma direction (u : ℂ) : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ c * u = ↑‖u‖ := by
  by_cases h : u = 0
  · exact ⟨0, by simp, by simp [h]⟩
  exact ⟨↑‖u‖ / u, by simp [div_self (norm_ne_zero_iff.mpr h)], div_mul_cancel₀ _ h⟩


private lemma comparison {p : ℂ[X]} (s : Exterior p)
    {L : ℝ} (hL : Erdos1041.length (frontier (inside p)) ≤ ENNReal.ofReal L)
    (hpos : 0 ≤ L) {u : ℕ → ℝ} (mono : Monotone u)
    (mem : ∀ i, u i ∈ Ico 0 (2 * π)) (k : ℕ) :
    ∑ i ∈ Finset.range k,
      ‖(Circle.exp (u (i+1)) : ℂ)⁻¹ - (Circle.exp (u i) : ℂ)⁻¹‖ ≤ L := by
  let v (i : ℕ) : ℂ := Circle.exp (u i)
  let a (j : ℕ) (w : ℂ) := (v j)⁻¹ * s.F (w*v j)
  let d (j : ℕ) (w : ℂ) := a (j+1) w - a j w
  choose c hc ec using fun i => direction (d i 0)
  let G (w : ℂ) := ∑ i ∈ Finset.range k, c i * d i w
  have ca (i : ℕ) : DiffContOnCl ℂ (a i) (ball 0 1) := by
    have h : DiffContOnCl ℂ s.F (ball 0 1) :=
      ⟨s.Fa.differentiableOn, by rw [closure_ball _ one_ne_zero]; exact s.Fc⟩
    exact (h.comp ((differentiable_id.mul_const (v i)).diffContOnCl)
      (fun w hw => by simpa [v] using hw)).const_smul (v i)⁻¹
  have cf : DiffContOnCl ℂ G (ball 0 1) := by
    refine ⟨DifferentiableOn.fun_sum (A := fun i w => c i * d i w) fun i _ => ?_,
      continuousOn_finsetSum (Finset.range k) fun i _ => ?_⟩
    · exact (((ca (i+1)).sub (ca i)).const_smul (c i)).1
    · exact continuousOn_const.mul ((ca (i+1)).2.sub (ca i).2)
  have bd (w : ℂ) (hw : w ∈ sphere (0 : ℂ) 1) : ‖G w‖ ≤ L := by
    have h1 := mem_sphere_zero_iff_norm.mp hw
    have eq (i : ℕ) : a i w = w * (s.f (w*v i) - s.a) := by
      have hh : ‖w*v i‖ = 1 := by simp [v,h1]
      have hn : v i ≠ 0 := by simp [v]
      unfold a
      rw [s.F_rel (mem_closedBall_zero_iff.mpr hh.le)
        (norm_ne_zero_iff.mp (hh.trans_ne one_ne_zero)),← mul_assoc,mul_comm w,inv_mul_cancel_left₀ hn]
    have de (i : ℕ) :
        ‖d i w‖ = ‖s.f (w*v (i+1)) - s.f (w*v i)‖ := by
      unfold d
      rw [eq,eq,← mul_sub,sub_sub_sub_cancel_right,
        norm_mul,h1,one_mul]
    calc
      ‖G w‖ ≤ ∑ i ∈ Finset.range k, ‖c i * d i w‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range k, ‖d i w‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hc i)
      _ ≤ L := by
        apply (ENNReal.ofReal_le_ofReal_iff hpos).mp
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
        simp_rw [de]
        simpa only [edist_dist,dist_eq_norm,v] using
          (rotatedChords s.fc (s.fi.mono sphere_subset_closedBall) w hw mono mem k).trans
            ((measure_mono (μ:=μH[1]) s.boundary).trans hL)
  have val : G 0 = ↑(∑ i ∈ Finset.range k, ‖d i 0‖) := by
    simp only [G, ec, Complex.ofReal_sum]
  have bound : ‖G 0‖ ≤ L :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball cf
      (fun x hx => bd x (frontier_ball_subset_sphere hx)) (subset_closure (mem_ball_self one_pos))
  rw [val,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at bound
  simpa only [d,a,zero_mul,s.F0,mul_one,v] using bound

private lemma step_le (x t : ℝ) :
    Real.sin t ≤ ‖(Circle.exp (x+t) : ℂ)⁻¹ - (Circle.exp x : ℂ)⁻¹‖ := by
  rw [Circle.exp_add,Circle.coe_mul,mul_inv,← mul_sub_one,norm_mul]
  simp only [norm_inv,Circle.norm_coe,inv_one,one_mul]
  apply le_trans _ (Complex.abs_im_le_norm _)
  rw [← Circle.coe_inv,← Circle.exp_neg,Circle.coe_exp,Complex.sub_im,
    Complex.one_im,sub_zero,Complex.exp_ofReal_mul_I_im,Real.sin_neg,abs_neg]
  exact le_abs_self _

private lemma arc {p : ℂ[X]} (s : Exterior p)
    {L : ℝ} (hL : Erdos1041.length (frontier (inside p)) ≤ ENNReal.ofReal L)
    (hpos : 0 ≤ L) {A : ℝ} (hA : 0<A) (hA' : A<2*π)
    {k : ℕ} (hk : 0<k) : (k:ℝ)*Real.sin (A/k) ≤ L := by
  let t := A / (k:ℝ)
  have h : 0 < t := by unfold t; positivity
  let u := fun i : ℕ => (min i k : ℕ)*t
  have hu : Monotone u := by
    intro i j hij
    unfold u
    gcongr
  have hm (i : ℕ) : u i ∈ Ico 0 (2*π) := by
    refine ⟨by unfold u; positivity,lt_of_le_of_lt ?_ hA'⟩
    calc
      u i ≤ (k:ℝ)*t := by unfold u; gcongr; exact min_le_right _ _
      _ = A := mul_div_cancel₀ _ (by positivity)
  apply le_trans _ (comparison s hL hpos hu hm k)
  rw [show (k:ℝ)*Real.sin (A/k) = ∑ _ ∈ Finset.range k, Real.sin t by simp [t]]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [show u (i+1) = u i+t by
    simp only [u,min_eq_left hi'.le,min_eq_left (show i+1 ≤ k from hi'),Nat.cast_add,
      Nat.cast_one,add_mul,one_mul]]
  exact step_le _ _

private lemma lower {p : ℂ[X]} (s : Exterior p)
    {L : ℝ} (hL : Erdos1041.length (frontier (inside p)) ≤ ENNReal.ofReal L)
    (hpos : 0 ≤ L) : 2*π ≤ L := by
  by_contra! h
  obtain ⟨A,hA,hA'⟩ := exists_between h
  have ha : 0 < A := hpos.trans_lt hA
  have ht : Tendsto (fun k : ℕ => A/(k:ℝ)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    · filter_upwards [eventually_gt_atTop 0] with k hk
      exact (by positivity : A/(k:ℝ) ≠ 0)
  have he := ((Real.hasDerivAt_sin 0).tendsto_slope_zero.comp ht).const_mul A
  simp only [Function.comp_def,zero_add,Real.sin_zero,sub_zero,smul_eq_mul,
    Real.cos_zero,mul_one] at he
  apply hA.not_ge
  apply le_of_tendsto he
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [←mul_assoc,show A*(A/(k:ℝ))⁻¹=(k:ℝ) by field_simp]
  exact arc s hL hpos ha hA' hk

end
end Connected1044

theorem OMA.solution : OMA.R_Erdos1044_erdos_1044_variants_fixed_degree_R1_H2_R2.H2 := by
  intro p hp hc
  obtain ⟨s⟩ := Connected1044.construct hp hc
  let L := Erdos1041.length (frontier (Connected1044.inside p))
  change _ ≤ L
  by_cases h : L = ⊤
  · exact h ▸ le_top
  have he : L ≤ ENNReal.ofReal L.toReal := (ENNReal.ofReal_toReal h).symm.le
  exact (ENNReal.ofReal_le_ofReal (Connected1044.lower s he ENNReal.toReal_nonneg)).trans
    (ENNReal.ofReal_toReal h).le
