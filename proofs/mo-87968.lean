import OMAStatements.S_mo_87968


namespace OMA.Proof87968

open OMA.S_mo_87968 Set Metric Filter TopologicalSpace
open scoped ContDiff ComplexOrder Topology Manifold

open _root_ renaming mul_le_mul_of_nonneg_left → Z0
open _root_ renaming mul_le_mul_of_nonneg_right → Z1
open _root_ renaming NormedAddCommGroup → Z2
open _root_ renaming fderiv → Z3
open _root_ renaming ContDiff → Z4
open _root_ renaming dist_eq_norm → Z5
open _root_ renaming ContDiffAt → Z6
open _root_ renaming NormedSpace → Z7
open _root_ renaming norm_nonneg → Z8
open _root_ renaming mul_le_of_le_one_right → Z9
open _root_ renaming iteratedFDeriv → Z10
open _root_ renaming Tendsto → Z11
open _root_ renaming contDiff_const → Z12
open _root_ renaming closedBall → Z13
open _root_ renaming mul_assoc → Z14
open _root_ renaming mem_closedBall_zero_iff → Z15
open _root_ renaming one_le_mul_of_one_le_of_one_le → Z16
open _root_ renaming mem_closedBall → Z17
open _root_ renaming norm_le_norm_sub_add → Z18
open _root_ renaming mul_le_of_le_one_left → Z19
open _root_ renaming abs_of_nonneg → Z20
open _root_ renaming zero_le_one → Z21
open _root_ renaming le_mul_of_one_le_left → Z22
open _root_ renaming abs_of_pos → Z23
open _root_ renaming le_max_left → Z24
open _root_ renaming zero_lt_one → Z25
open _root_ renaming le_max_right → Z26
open _root_ renaming eventually_ge_atTop → Z27
open _root_ renaming isCompact_closedBall → Z28
open _root_ renaming ContinuousOn → Z29
open _root_ renaming FiniteDimensional → Z30
open _root_ renaming mul_nonneg → Z31
open _root_ renaming le_add_of_nonneg_right → Z32
open _root_ renaming tendsto_nhdsWithin_iff → Z33
open _root_ renaming iteratedDeriv → Z34
open _root_ renaming HasDerivAt → Z35
open _root_ renaming norm_smul → Z36
open _root_ renaming iteratedDeriv_const_mul → Z37
open _root_ renaming InnerProductSpace → Z38
open _root_ renaming pow_le_pow_left₀ → Z39
open _root_ renaming norm_sub_le → Z40
open _root_ renaming le_add_of_nonneg_left → Z41
open _root_ renaming add_le_add_right → Z42
open _root_ renaming add_le_add_left → Z43
open _root_ renaming div_le_iff₀ → Z44
def H1:Prop :=
  ∃ R:Set (Cn 2),IsCompact R∧ TotallyReal 2 R∧0∈ R
def H2:Prop :=
  ∃ E:Set (Cn 2),IsClosed E∧0∈ E∧ Dense Eᶜ ∧
    ∀ (U:Set (Cn 2)),IsOpen U→0∈ U→∀ u:Cn 2→ℝ,ContDiffOn ℝ ∞ u U →
    (∀ z∈ U,(levi u z).PosSemidef)→(∀ z∈ U∩ E,levi u z=0) →
    ∀ᶠ z in 𝓝 (0:Cn 2),(levi u z).det=0
def H3:Prop :=
  ∃ W:ℕ→ Set (Matrix (Fin 2) (Fin 2) ℂ),(∀ j,IsOpen (W j)) ∧
    (∀ A:Matrix (Fin 2) (Fin 2) ℂ,A.PosSemidef→ A.det=0→ A≠0→∃ j,A∈ W j) ∧
    ∀ (j N:ℕ) (B:Set (Cn 2)),IsOpen B→ B.Nonempty →
    ∃ a:Cn 2→ℝ,Z4 ℝ ∞ a∧(∀ z,0≤ a z)∧(∀ z∉ B,a z=0) ∧
      (∃ z∈ B,0< a z) ∧
      (∀ k:ℕ,k≤ N→∀ z,‖Z10 ℝ k a z‖≤(1/2:ℝ)^ N) ∧
      ¬ ∃ u:Cn 2→ℝ,ContDiffOn ℝ ∞ u B ∧
        ∀ z∈ B,(levi u z).PosSemidef∧(levi u z).det=(a z:ℂ)∧ levi u z∈ W j ∧
          ∑ k∈ Finset.range 9,‖Z10 ℝ k u z‖≤(N:ℝ)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/mo-363769.R1.lean#L721-L731 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/statements/mo-363769.lean
lemma continuousOn_levi {n:ℕ} {U:Set (Cn n)} (hU:IsOpen U) {u:Cn n→ℝ}
    (hu:ContDiffOn ℝ ∞ u U):Z29 (levi u) U:=by
  have h1:ContDiffOn ℝ ∞ (Z3 ℝ u) U:=hu.fderiv_of_isOpen hU (by simp)
  have h2:Z29 (Z3 ℝ (Z3 ℝ u)) U:=h1.continuousOn_fderiv_of_isOpen hU (by simp)
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
  have h3:∀ a b:Cn n,Z29 (fun z => Z3 ℝ (Z3 ℝ u) z a b) U:=fun a b =>
    (h2.clm_apply continuousOn_const).clm_apply continuousOn_const
  simp only [levi,Matrix.of_apply]
  exact ((Complex.continuous_ofReal.comp_continuousOn ((h3 _ _).add (h3 _ _))).add
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      ((h3 _ _).sub (h3 _ _))))).div_const _
open Complex in
lemma torus_param (p:Cn 2) (hp:∀ i,p i+1≠0) :
    let r:(Fin 2→ℝ)→ Cn 2:=fun t i↦(p i+1)* exp (t i* I)-1
    Z4 ℝ ∞ r∧∀ t,LinearIndependent ℂ
      (fun j:Fin 2↦Z3 ℝ r t (Pi.single j 1)):=by
  intro r
  have hd:Z4 ℝ ∞ r:=by
    refine contDiff_pi.mpr fun i ↦ ?_
    have he:Z4 ℝ ∞ (fun t:Fin 2→ℝ↦(t i:ℂ)) :=
      ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i)
    exact (contDiff_const.mul (he.mul Z12).cexp).sub Z12
  refine ⟨hd,fun t↦Fintype.linearIndependent_iff.mpr ?_⟩
  intro g hg i
  have h:=congrFun hg i
  rw [Finset.sum_apply] at h
  have he:=ofRealCLM.hasFDerivAt.comp t (hasFDerivAt_apply (𝕜:=ℝ) i t)
  have hi:=(((he.mul_const I).cexp.const_mul (p i+1)).sub_const 1).fderiv
  have hr:Z3 ℝ (fun t↦r t i) t =
      (p i+1)• exp (t i* I)•(I•(ofRealCLM.comp (ContinuousLinearMap.proj i))):=hi
  have hr':Z3 ℝ r t= ContinuousLinearMap.pi fun j↦Z3 ℝ (fun u↦r u j) t :=
    fderiv_pi (φ:=fun j u↦r u j) fun j ↦
      ((contDiff_pi.mp hd j).differentiable (by simp)) t
  simp only [Pi.smul_apply,hr',ContinuousLinearMap.pi_apply,hr] at h
  rw [Finset.sum_eq_single i] at h
  · simpa [smul_eq_mul,hp i,exp_ne_zero,I_ne_zero] using h
  · intro j _ hji
    simp [Pi.single_eq_of_ne (Ne.symm hji)]
  · simp
open Complex in
lemma torus:H1:=by
  let R:={z:Cn 2 | ∀ i,‖z i+1‖=1}
  refine ⟨R,?_,?_,by simp [R]⟩
  · have e:R= Set.univ.pi (fun _:Fin 2↦sphere (-1:ℂ) 1):=by
      ext z
      simp [R,Set.mem_pi,sub_neg_eq_add]
    rw [e]
    exact isCompact_univ_pi fun i↦isCompact_sphere _ _
  intro p
  have hp (i:Fin 2):p.val i+1≠0:=by
    intro h
    have h':=p.property i
    simp [h] at h'
  let y:R→ Fin 2→ℂ:=fun q i↦(q.val i+1)/(p.val i+1)
  have cy (i:Fin 2):Continuous (fun q↦y q i) :=
    (((continuous_apply i).comp continuous_subtype_val).add continuous_const).div_const _
  let s:={q:R | ∀ i,y q i∈ slitPlane}
  let D:={t:Fin 2→ℝ | ∀ i,t i∈ Set.Ioo (-Real.pi) Real.pi}
  let φ:R→ Fin 2→ℝ:=fun q i↦arg (y q i)
  let r:(Fin 2→ℝ)→ Cn 2:=fun t i↦(p.val i+1)* exp (t i* I)-1
  have hr (t):r t∈ R:=by
    intro i
    simp [r,p.property i]
  let ψ:(Fin 2→ℝ)→ R:=fun t↦⟨r t,hr t⟩
  have inv {t} (ht:t∈ D) (i):arg (y (ψ t) i)= t i:=by
    have hi:=ht i
    have eq:y (ψ t) i= exp (t i* I):=by
      change ((p.val i+1)* exp (t i* I)-1+1)/ _= _
      rw [sub_add_cancel,mul_div_cancel_left₀ _ (hp i)]
    rw [eq,arg_exp_mul_I,toIocMod_eq_self]
    exact ⟨hi.1,by linarith [hi.2]⟩
  have ny (q:R) (i):‖y q i‖=1:=by
    simp [y,p.property i,q.property i]
  obtain ⟨hd,hl⟩:=torus_param p.val hp
  let g:OpenPartialHomeomorph R (Fin 2→ℝ) :=
    { toFun:=φ
      invFun:=ψ
      source:=s
      target:=D
      map_source':=by
        intro q hq i
        exact ⟨neg_pi_lt_arg _,lt_of_le_of_ne (arg_le_pi _) (slitPlane_arg_ne_pi (hq i))⟩
      map_target':=by
        intro t ht i
        rw [mem_slitPlane_iff_arg,inv ht i]
        refine ⟨(ht i).2.ne,?_⟩
        intro e
        simpa [e] using ny (ψ t) i
      left_inv':=by
        intro q _
        apply Subtype.ext
        funext i
        have h:=norm_mul_exp_arg_mul_I (y q i)
        rw [ny,ofReal_one,one_mul] at h
        change (p.val i+1)* exp (↑(arg (y q i))* I)-1= q.val i
        rw [h,show y q i=(q.val i+1)/(p.val i+1) from rfl,mul_div_cancel₀ _ (hp i),add_sub_cancel_right]
      right_inv':=by
        intro t ht
        exact funext (inv ht)
      continuousOn_toFun:=continuousOn_pi.mpr fun i q hq ↦
        ((continuousAt_arg (hq i)).comp (f:=fun q↦y q i) (x:=q) (cy i).continuousAt).continuousWithinAt
      continuousOn_invFun:=(hd.continuous.subtype_mk hr).continuousOn
      open_source:=by
        change IsOpen {q:R | ∀ i,y q i∈ slitPlane}
        rw [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun i↦isOpen_slitPlane.preimage (cy i)
      open_target:=by
        change IsOpen {t:Fin 2→ℝ | ∀ i,t i∈ Set.Ioo (-Real.pi) Real.pi}
        rw [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun i↦isOpen_Ioo.preimage (continuous_apply i) }
  refine ⟨OpenPartialHomeomorph.refl _,Set.mem_singleton _,g,?_,
    fun _ _↦mem_univ _,hd.contDiffOn,fun t _↦hl t⟩
  intro i
  change (p.val i+1)/(p.val i+1)∈ slitPlane
  rw [div_self (hp i)]
  exact one_mem_slitPlane
open MeasureTheory
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/mo-363769.R1.lean#L507-L518 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/statements/mo-363769.lean
lemma integral_fderiv_zero {n:ℕ} {F:Cn n→ℝ} (hF:Z4 ℝ 1 F) (hc:HasCompactSupport F)
    (v:Cn n):Integrable (fun x => Z3 ℝ F x v) ∧ ∫ x,Z3 ℝ F x v=0:=by
  have h1:Continuous (fun x => Z3 ℝ F x v) :=
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have h2:HasCompactSupport (fun x => Z3 ℝ F x v):=hc.fderiv_apply (𝕜:=ℝ) v
  have h3:Integrable (fun x => Z3 ℝ F x v):=h1.integrable_of_hasCompactSupport h2
  refine ⟨h3,?_⟩
  have:=integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=volume) (𝕜:=ℝ)
    (f:=fun _:Cn n => (1:ℝ)) (g:=F) (v:=v) (by simp) (by simpa using h3)
    (by simpa using hF.continuous.integrable_of_hasCompactSupport hc) (by simp)
    (fun x _ => hF.differentiable (by simp) x)
  simpa using this
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/minc-marcus-block-permanent-inequality.R1.lean#L344-L356 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/statements/minc-marcus-block-permanent-inequality.lean
-- Credit: @PaulClark4AWC
-- Source: problem page https://lefttosolve.com/p/minc-marcus-block-permanent-inequality and
lemma data_psd (M:Matrix (Fin 2) (Fin 2) ℂ) (h:M.PosSemidef) :
    M 1 0= star (M 0 1)∧(M 0 0).im=0∧(M 1 1).im=0∧0≤(M 0 0).re ∧
      0≤(M 1 1).re∧ Complex.normSq (M 0 1)≤(M 0 0).re*(M 1 1).re:=by
  have h10:M 1 0= star (M 0 1):=(h.isHermitian.apply 1 0).symm
  have d0:=Complex.nonneg_iff.mp (h.diag_nonneg (i:=0))
  have d1:=Complex.nonneg_iff.mp (h.diag_nonneg (i:=1))
  have hd:=Complex.nonneg_iff.mp h.det_nonneg
  rw [Matrix.det_fin_two,h10] at hd
  simp only [Complex.sub_re,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,
    ← d0.2,← d1.2] at hd
  refine ⟨h10,d0.2.symm,d1.2.symm,d0.1,d1.1,?_⟩
  rw [Complex.normSq_apply]
  nlinarith [hd.1]
lemma cut_integral {V U:Set (Cn 2)} (hV:IsOpen V) (hc:IsCompact (closure V))
    (hU:IsOpen U) (hs:closure V⊆ U) {F:Cn 2→ℝ} (hF:ContDiffOn ℝ ∞ F U)
    (h0:∀ z∈ frontier V,F z=0∧ Z3 ℝ F z=0) (v:Cn 2) :
    Integrable (V.indicator (fun z↦Z3 ℝ F z v)) ∧
      ∫ z,V.indicator (fun z↦Z3 ℝ F z v) z=0:=by
  classical
  have d (z:Cn 2) (hz:z∈ closure V):HasFDerivAt F (Z3 ℝ F z) z :=
    ((hF.contDiffAt (hU.mem_nhds (hs hz))).differentiableAt (by simp)).hasFDerivAt
  have d' (z:Cn 2):HasFDerivAt (V.indicator F) (V.indicator (Z3 ℝ F) z) z:=by
    by_cases hz:z∈ V
    · rw [indicator_of_mem hz]
      exact (d z (subset_closure hz)).congr_of_eventuallyEq
        ((hV.eventually_mem hz).mono fun _ hy↦indicator_of_mem hy _)
    rw [indicator_of_notMem hz]
    by_cases hz':z∈ closure V
    · obtain ⟨hf,hf'⟩:=h0 z (by rw [hV.frontier_eq]; exact ⟨hz',hz⟩)
      have e:=d z hz'
      rw [hf',hasFDerivAt_iff_isLittleO] at e
      rw [hasFDerivAt_iff_isLittleO]
      apply Asymptotics.IsLittleO.of_bound
      intro c hc'
      filter_upwards [e.bound hc'] with y hy
      by_cases h:y∈ V
      · simpa [hz,h,hf] using hy
      · simp only [indicator_of_notMem hz,indicator_of_notMem h,sub_zero,
          zero_apply,norm_zero]
        positivity
    · exact (hasFDerivAt_const (0:ℝ) z (𝕜:=ℝ)).congr_of_eventuallyEq
        ((isClosed_closure.isOpen_compl.eventually_mem hz').mono fun _ hy ↦
          indicator_of_notMem (s:=V) (fun h↦hy (subset_closure h)) _)
  have h':Z4 ℝ 1 (V.indicator F) :=
    contDiff_one_iff_hasFDerivAt.mpr ⟨_,continuous_indicator (fun z hz↦(h0 z hz).2)
      ((hF.continuousOn_fderiv_of_isOpen hU (by simp)).mono hs),d'⟩
  have hc':HasCompactSupport (V.indicator F):=by
    apply HasCompactSupport.of_support_subset_isCompact hc
    intro z hz
    by_contra h
    exact hz (indicator_of_notMem (fun hm↦h (subset_closure hm)) _)
  have eq:V.indicator (fun z↦Z3 ℝ F z v) =
      (fun z↦Z3 ℝ (V.indicator F) z v):=by
    funext z
    rw [(d' z).fderiv]
    by_cases h:z∈ V <;> simp [h]
  rw [eq]
  exact integral_fderiv_zero h' hc' v
set_option maxHeartbeats 800000 in
lemma entries {U:Set (Cn 2)} (o:IsOpen U)
    {u:Cn 2→ℝ} (hu:ContDiffOn ℝ ∞ u U) :
    (∀ i j,ContDiffOn ℝ ∞ (fun z↦(levi u z i j).re) U ∧
      ContDiffOn ℝ ∞ (fun z↦(levi u z i j).im) U) ∧
    ∀ z∈ U,
      Z3 ℝ (fun y↦(levi u y 1 1).re) z (Pi.single 0 1) =
      Z3 ℝ (fun y↦(levi u y 0 1).re) z (Pi.single 1 1) +
      Z3 ℝ (fun y↦(levi u y 0 1).im) z (Pi.single 1 Complex.I):=by
  let x:=fun j:Fin 2↦(Pi.single j 1:Cn 2)
  let y:=fun j:Fin 2↦(Pi.single j Complex.I:Cn 2)
  let h:=fun a b:Cn 2↦fun z↦Z3 ℝ (Z3 ℝ u) z a b
  have er (i j):(fun z↦(levi u z i j).re) =
      (1/4:ℝ)•(h (x i) (x j)+ h (y i) (y j)):=by
    funext z
    simp [levi,x,y,h]
    ring
  have ei (i j):(fun z↦(levi u z i j).im) =
      (1/4:ℝ)•(h (x i) (y j)- h (y i) (x j)):=by
    funext z
    simp [levi,x,y,h]
    ring
  have h1:ContDiffOn ℝ ∞ (Z3 ℝ u) U:=hu.fderiv_of_isOpen o (by simp)
  have h2:ContDiffOn ℝ ∞ (Z3 ℝ (Z3 ℝ u)) U:=h1.fderiv_of_isOpen o (by simp)
  have cd (a b):ContDiffOn ℝ ∞ (h a b) U :=
    (h2.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  constructor
  · intro i j
    rw [er,ei]
    exact ⟨contDiffOn_const.smul ((cd _ _).add (cd _ _)),
      contDiffOn_const.smul ((cd _ _).sub (cd _ _))⟩
  intro z hz
  have hz':=o.mem_nhds hz
  have dh (a b):=((cd a b).contDiffAt hz').differentiableAt (by simp)
  have d2:=(h2.contDiffAt hz').differentiableAt (by simp)
  have e (a b c):Z3 ℝ (h b c) z a= Z3 ℝ (h a c) z b:=by
    have ee (i j k) :
        Z3 ℝ (h j k) z i= Z3 ℝ (Z3 ℝ (Z3 ℝ u)) z i j k:=by
      unfold h
      rw [fderiv_clm_apply (d2.clm_apply (differentiableAt_const _)) (differentiableAt_const _),
        fderiv_clm_apply d2 (differentiableAt_const _)]
      simp
    rw [ee,ee,((h1.contDiffAt hz').isSymmSndFDerivAt
      (by simp; exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))).eq a b]
  have sym (a b):Z3 ℝ (h a b) z= Z3 ℝ (h b a) z:=by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hz'] with w hw
    exact ((hu.contDiffAt (o.mem_nhds hw)).isSymmSndFDerivAt
      (by simp; exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))).eq a b
  rw [er,er,ei,fderiv_const_smul ((dh _ _).add (dh _ _)),
    fderiv_const_smul ((dh _ _).add (dh _ _)),fderiv_const_smul ((dh _ _).sub (dh _ _)),
    fderiv_add (dh _ _) (dh _ _),fderiv_add (dh _ _) (dh _ _),fderiv_sub (dh _ _) (dh _ _)]
  simp only [smul_apply,add_apply,
    sub_apply,smul_eq_mul]
  have cross:Z3 ℝ (h (y 0) (y 1)) z (x 1) =
      Z3 ℝ (h (y 0) (x 1)) z (y 1):=by
    rw [e,sym (x 1) (y 1),e (y 0)]
  change 1/4*(Z3 ℝ (h (x 1) (x 1)) z (x 0) +
    Z3 ℝ (h (y 1) (y 1)) z (x 0))=1/4*(Z3 ℝ (h (x 0) (x 1)) z (x 1) +
    Z3 ℝ (h (y 0) (y 1)) z (x 1))+1/4*(Z3 ℝ (h (x 0) (y 1)) z (y 1) -
    Z3 ℝ (h (y 0) (x 1)) z (y 1))
  rw [e (x 0),e (x 0),cross]
  ring
lemma tr_bounds (A:Matrix (Fin 2) (Fin 2) ℂ) (ha:A.PosSemidef) :
    0≤(A 1 1).re∧0≤(A 0 0).re+(A 1 1).re ∧
    0≤(A 0 0).re+(A 1 1).re+(A 0 1).re ∧
    0≤(A 0 0).re+(A 1 1).re+(A 0 1).im:=by
  obtain ⟨_,_,_,a,b,c⟩:=data_psd A ha
  rw [Complex.normSq_apply] at c
  have bound (x:ℝ) (hx:x* x≤(A 0 0).re*(A 1 1).re) :
      0≤(A 0 0).re+(A 1 1).re+ x:=by
    by_contra! h
    have h':0<(A 0 0).re+(A 1 1).re- x:=by linarith
    nlinarith [mul_neg_of_neg_of_pos h h']
  exact ⟨b,add_nonneg a b,bound _ (by nlinarith [sq_nonneg (A 0 1).im]),
    bound _ (by nlinarith [sq_nonneg (A 0 1).re])⟩
set_option maxHeartbeats 900000 in
lemma stokes {V U:Set (Cn 2)} (hV:IsOpen V) (hc:IsCompact (closure V))
    (o:IsOpen U) (hs:closure V⊆ U) {u:Cn 2→ℝ} (hu:ContDiffOn ℝ ∞ u U)
    (pos:∀ z∈ U,(levi u z).PosSemidef) (h0:∀ z∈ frontier V,levi u z=0) :
    ∀ z∈ V,(levi u z).det=0:=by
  classical
  obtain ⟨he,de⟩:=entries o hu
  let D:=fun z↦(levi u z 1 1).re
  let R:=fun z↦(levi u z 0 1).re
  let J:=fun z↦(levi u z 0 1).im
  let T:=fun z↦(levi u z 0 0).re+ D z
  have cd:ContDiffOn ℝ ∞ D U:=(he 1 1).1
  have cr:ContDiffOn ℝ ∞ R U:=(he 0 1).1
  have cj:ContDiffOn ℝ ∞ J U:=(he 0 1).2
  have ct:ContDiffOn ℝ ∞ T U:=(he 0 0).1.add cd
  have bounds (z) (hz:z∈ U):0≤ D z∧0≤ T z∧0≤ T z+ R z∧0≤ T z+ J z :=
    tr_bounds _ (pos z hz)
  have jet (z) (hz:z∈ frontier V) :
      (D z=0∧ Z3 ℝ D z=0)∧(R z=0∧ Z3 ℝ R z=0) ∧
      (J z=0∧ Z3 ℝ J z=0):=by
    have hzn:=o.mem_nhds (hs hz.1)
    have minf (f:Cn 2→ℝ) (hzf:f z=0) (hf:∀ y∈ U,0≤ f y) :
        Z3 ℝ f z=0:=by
      have hm:IsLocalMin f z:=by
        filter_upwards [hzn] with x hx
        change f z≤ f x
        exact hzf.le.trans (hf x hx)
      exact hm.fderiv_eq_zero
    have d0:D z=0:=by simp [D,h0 z hz]
    have r0:R z=0:=by simp [R,h0 z hz]
    have j0:J z=0:=by simp [J,h0 z hz]
    have t0:T z=0:=by simp [T,d0,h0 z hz]
    have dt:=minf T t0 fun x hx↦(bounds x hx).2.1
    have dr:=minf (T+ R) (by simp [t0,r0]) fun x hx↦(bounds x hx).2.2.1
    have dj:=minf (T+ J) (by simp [t0,j0]) fun x hx↦(bounds x hx).2.2.2
    have t':=(ct.contDiffAt hzn).differentiableAt (by simp)
    rw [fderiv_add t' ((cr.contDiffAt hzn).differentiableAt (by simp)),dt,zero_add] at dr
    rw [fderiv_add t' ((cj.contDiffAt hzn).differentiableAt (by simp)),dt,zero_add] at dj
    exact ⟨⟨d0,minf D d0 fun x hx↦(bounds x hx).1⟩,⟨r0,dr⟩,j0,dj⟩
  let X:Cn 2 →L[ℝ] ℝ:=Complex.reCLM.comp (ContinuousLinearMap.proj 0)
  let Y:=fun (f:Cn 2→ℝ) (v:Cn 2) ↦
    V.indicator fun z↦Z3 ℝ (X* f:Cn 2→ℝ) z v
  have vanish (f:Cn 2→ℝ) (hf:ContDiffOn ℝ ∞ f U)
      (hf0:∀ z∈ frontier V,f z=0∧ Z3 ℝ f z=0) (v:Cn 2) :
      Integrable (Y f v) ∧ ∫ z,Y f v z=0:=by
    refine cut_integral hV hc o hs (X.contDiff.contDiffOn.mul hf) ?_ v
    intro z hz
    obtain ⟨hz1,hz2⟩:=hf0 z hz
    have hz3:=(hf.contDiffAt (o.mem_nhds (hs hz.1))).differentiableAt (by simp)
    rw [fderiv_fun_mul X.differentiableAt hz3]
    simp [hz1,hz2]
  let x:Cn 2:=Pi.single 0 1
  let y:Cn 2:=Pi.single 1 1
  let w:Cn 2:=Pi.single 1 Complex.I
  obtain ⟨ix,ex⟩:=vanish D cd (fun z hz↦(jet z hz).1) x
  obtain ⟨iy,ey⟩:=vanish R cr (fun z hz↦(jet z hz).2.1) y
  obtain ⟨iw,ew⟩:=vanish J cj (fun z hz↦(jet z hz).2.2) w
  have eq:V.indicator D= Y D x- Y R y- Y J w:=by
    funext z
    by_cases hz:z∈ V
    · have hzU:=hs (subset_closure hz)
      have hzn:=o.mem_nhds hzU
      have e:Z3 ℝ D z x= Z3 ℝ R z y+ Z3 ℝ J z w:=de z hzU
      have xx:X x=1:=by simp [X,x]
      have xy:X y=0:=by simp [X,y]
      have xw:X w=0:=by simp [X,w]
      simp only [Y,Pi.sub_apply,indicator_of_mem hz,
        fderiv_mul X.differentiableAt ((cd.contDiffAt hzn).differentiableAt (by simp)),
        fderiv_mul X.differentiableAt ((cr.contDiffAt hzn).differentiableAt (by simp)),
        fderiv_mul X.differentiableAt ((cj.contDiffAt hzn).differentiableAt (by simp)),
        add_apply,smul_apply,smul_eq_mul,X.fderiv,xx,xy,xw,e]
      ring
    · simp [Y,hz]
  have integ:Integrable (V.indicator D):=eq.symm ▸ (ix.sub iy).sub iw
  have zero : ∫ z,V.indicator D z=0:=by
    rw [eq,integral_sub' (ix.sub iy) iw,integral_sub' ix iy,ex,ey,ew,sub_zero,sub_zero]
  have cont:Continuous (V.indicator D):=continuous_indicator
    (fun z hz↦(jet z hz).1.1) (cd.continuousOn.mono hs)
  have nonneg:0≤ V.indicator D:=Set.indicator_nonneg fun z hz ↦
    (bounds z (hs (subset_closure hz))).1
  have ze:=(cont.ae_eq_iff_eq volume continuous_const).mp
    ((integral_eq_zero_iff_of_nonneg nonneg integ).mp zero)
  intro z hz
  obtain ⟨_,_,hi,_,_,ha⟩:=data_psd _ (pos z (hs (subset_closure hz)))
  have e:(levi u z 1 1).re=0:=by
    change D z=0
    rw [← indicator_of_mem hz D,ze]
    rfl
  rw [e,mul_zero] at ha
  have e':=Complex.normSq_eq_zero.mp (le_antisymm ha (Complex.normSq_nonneg _))
  have e'':levi u z 1 1=0:=Complex.ext e hi
  rw [Matrix.det_fin_two,e',e'']
  ring
lemma boundary:H2:=by
  let r:=fun n:ℕ↦1/((n:ℝ)+1)
  have hr (n):0< r n:=by unfold r; positivity
  have rt:Z11 r atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  let E:Set (Cn 2):=(fun x↦‖x‖) ⁻¹' insert (0:ℝ) (range r)
  refine ⟨E,rt.isCompact_insert_range.isClosed.preimage continuous_norm,by simp [E],?_,?_⟩
  · have e:Eᶜ=({0}:Set (Cn 2))ᶜ ∩ ⋂ n,(sphere (0:Cn 2) (r n))ᶜ:=by
      ext x
      simp [E,eq_comm]
      intro _
      rw [eq_comm (a:=(0:ℝ)),norm_eq_zero]
    rw [e]
    apply (dense_compl_singleton _).inter_of_isOpen_left _ isClosed_singleton.isOpen_compl
    exact dense_iInter_of_isOpen (fun _↦isClosed_sphere.isOpen_compl) fun n ↦
      interior_eq_empty_iff_dense_compl.mp (interior_sphere _ (hr n).ne')
  intro U ho h0 u hu hp he
  obtain ⟨ε,hε,hs⟩:=nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds h0)
  obtain ⟨n,hn⟩:=(rt.eventually (gt_mem_nhds hε)).exists
  have sub:closure (ball (0:Cn 2) (r n))⊆ Z13 0 ε :=
    closure_ball_subset_closedBall.trans (closedBall_subset_closedBall hn.le)
  have hc:=(Z28 _ _).of_isClosed_subset isClosed_closure sub
  have hz (z) (hz:z∈ frontier (ball (0:Cn 2) (r n))):levi u z=0:=by
    refine he z ⟨hs (sub hz.1),Or.inr ⟨n,?_⟩⟩
    simpa [mem_sphere,eq_comm] using frontier_ball_subset_sphere hz
  filter_upwards [ball_mem_nhds (0:Cn 2) (hr n)] with z hz'
  exact stokes isOpen_ball hc ho (sub.trans hs) hu hp hz z hz'
lemma select_patches {E:Set (Cn 2)} (hE:IsClosed E) (he:(0:Cn 2)∈ E)
    (hd:Dense Eᶜ) :
    ∃ B:ℕ→ Set (Cn 2),(∀ n,IsOpen (B n)∧(B n).Nonempty∧ B n⊆ Eᶜ) ∧
      (Pairwise fun i j↦Disjoint (B i) (B j)) ∧
      ∀ x∈ E,∀ V∈𝓝 x,∀ j N:ℕ,∃ n,N≤ n∧ n.unpair.1= j∧ B n⊆ V:=by
  classical
  have:Nonempty E:=⟨⟨0,he⟩⟩
  let d:=denseSeq E
  let r:ℕ→ℝ:=fun n↦1/((n:ℝ)+1)
  let D:ℕ→ Set (Cn 2):=fun n↦ball (d n.unpair.2.unpair.1).val (r n)
  let S:={s:Set (Cn 2) // IsOpen s∧ s.Nonempty∧ closure s⊆ Eᶜ}
  have step (n:ℕ) (v:∀ m< n,S) :
      ∃ s:S,s.val⊆ D n∧∀ m (hm:m< n),Disjoint (v m hm).val s.val:=by
    let K := ⋃ m:Fin n,closure (v m.val m.isLt).val
    have hk:IsClosed K:=isClosed_iUnion_of_finite fun _↦isClosed_closure
    have ho:IsOpen (D n∩ Kᶜ):=isOpen_ball.inter hk.isOpen_compl
    have hn:(D n∩ Kᶜ).Nonempty:=by
      refine ⟨(d n.unpair.2.unpair.1).val,mem_ball_self (by unfold r; positivity),?_⟩
      intro h
      obtain ⟨m,hm⟩:=mem_iUnion.mp h
      exact (v m.val m.isLt).property.2.2 hm (d _).property
    obtain ⟨y,hy,h'y⟩:=hd.exists_mem_open ho hn
    obtain ⟨t,ht,ht'⟩:=nhds_basis_closedBall.mem_iff.mp
      ((ho.inter hE.isOpen_compl).mem_nhds ⟨h'y,hy⟩)
    refine ⟨⟨ball y t,isOpen_ball,⟨y,mem_ball_self ht⟩,fun a ha ↦
      (ht' (closure_ball_subset_closedBall ha)).2⟩,fun a ha ↦
      (ht' (ball_subset_closedBall ha)).1.1,?_⟩
    intro m hm
    exact disjoint_left.mpr fun a ha hb↦(ht' (ball_subset_closedBall hb)).1.2
      (mem_iUnion.mpr ⟨⟨m,hm⟩,subset_closure ha⟩)
  choose pick hp using step
  let b:ℕ→ S:=Nat.strongRec (motive:=fun _↦S) pick
  have spec (n:ℕ):(b n).val⊆ D n∧∀ m< n,Disjoint (b m).val (b n).val:=by
    have heq:b n= pick n (fun m _↦b m):=Nat.strongRec_eq (motive:=fun _↦S) pick n
    rw [heq]
    exact hp n (fun m _↦b m)
  refine ⟨fun n↦(b n).val,fun n↦⟨(b n).property.1,(b n).property.2.1,
    subset_closure.trans (b n).property.2.2⟩,?_,?_⟩
  · intro i j hij
    rcases hij.lt_or_gt with h|h
    · exact (spec j).2 i h
    · exact ((spec i).2 j h).symm
  intro x hx V hV j N
  obtain ⟨ε,hε,hv⟩:=Metric.mem_nhds_iff.mp hV
  obtain ⟨i,hi⟩:=(denseRange_denseSeq E).exists_dist_lt ⟨x,hx⟩ (half_pos hε)
  have hlim:Z11 r atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k,hk⟩:=eventually_atTop.1 (hlim.eventually (gt_mem_nhds (half_pos hε)))
  let n:=Nat.pair j (Nat.pair i (max k N))
  have hn:max k N≤ n:=(Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)
  refine ⟨n,(Z26 _ _).trans hn,by simp [n],(spec n).1.trans ?_⟩
  have hn':n.unpair.2.unpair.1= i:=by simp [n]
  unfold D
  rw [hn']
  intro y hy
  apply hv
  have h₁:dist x (d i).val<ε/2:=hi
  have h₂:=lt_of_lt_of_le (mem_ball.mp hy) (hk n ((Z24 _ _).trans hn)).le
  rw [dist_comm] at h₁
  exact mem_ball.mpr ((dist_triangle y (d i).val x).trans_lt (by linarith))
lemma self_local (torus:H1) (sol:type_of% @OMA.S_mo_87968.main)
    (a:Cn 2→ℝ) (ha:Z4 ℝ ∞ a) (hn:∀ z,0≤ a z) :
    ∃ U:Set (Cn 2),IsOpen U∧0∈ U∧∃ u:Cn 2→ℝ,ContDiffOn ℝ ∞ u U ∧
      ∀ z∈ U,(levi u z).PosSemidef∧(levi u z).det=(a z:ℂ):=by
  obtain ⟨R,hc,hr,h0⟩:=torus
  have form:NonnegativeForm (M:=Cn 2) (n:=2) (fun _↦a):=by
    intro e he
    change e= OpenPartialHomeomorph.refl _ at he
    subst e
    refine ⟨ha.contDiffOn,fun z _↦⟨hn z,?_⟩⟩
    intro d hd _
    change d= OpenPartialHomeomorph.refl _ at hd
    subst d
    change a z= a z* Complex.normSq (LinearMap.det (Z3 ℂ id z).toLinearMap)
    simp
  obtain ⟨U,ho,hR,u,hu⟩:=sol 2 (by decide) (Cn 2) R hc hr _ form
  refine ⟨U,ho,hR h0,u,?_⟩
  have hu':=hu (OpenPartialHomeomorph.refl _) (by exact Set.mem_singleton _)
  change ContDiffOn ℝ ∞ u (univ∩ U) ∧
    (∀ z∈ univ∩ U,(levi u z).PosSemidef∧(levi u z).det=(a z:ℂ)) at hu'
  simpa only [univ_inter] using hu'
lemma assemble:H1→ H2→ H3 → ¬ (type_of% @OMA.S_mo_87968.main):=by
  classical
  intro torus boundary obstruction sol
  obtain ⟨E,hE,he,hd,vanish⟩:=boundary
  obtain ⟨W,hW,cover,model⟩:=obstruction
  obtain ⟨B,hB,disj,approx⟩:=select_patches hE he hd
  choose a ha hn hs hp hb hf using fun n:ℕ ↦
    model n.unpair.1 n (B n) (hB n).1 (hB n).2.1
  let g:=fun z↦∑' n,a n z
  have hg:Z4 ℝ ∞ g:=by
    refine contDiff_tsum_of_eventually (v:=fun _ n↦(1/2:ℝ)^ n) ha
      (fun _ _↦summable_geometric_of_lt_one (by norm_num) (by norm_num)) ?_
    intro k _
    rw [Nat.cofinite_eq_atTop]
    exact (Z27 k).mono fun n hkn↦hb n k hkn
  have eg (n:ℕ) (z:Cn 2) (hz:z∈ B n):g z= a n z :=
    tsum_eq_single n fun m hm↦hs m z (disjoint_left.mp (disj hm.symm) hz)
  obtain ⟨U,ho,h0,u,hu,eqn⟩:=self_local torus sol g hg fun z ↦
    tsum_nonneg fun n↦hn n z
  have hz:∀ z∈ U∩ E,levi u z=0:=by
    intro z hz
    have gz:g z=0:=by
      have zero (n:ℕ):a n z=0:=hs n z fun h↦(hB n).2.2 h hz.2
      simp [g,zero]
    obtain ⟨hps,heq⟩:=eqn z hz.1
    rw [gz,Complex.ofReal_zero] at heq
    by_contra h
    obtain ⟨j,hj⟩:=cover _ hps heq h
    have huz:=ho.mem_nhds hz.1
    have hw:=(continuousOn_levi ho hu).continuousAt huz ((hW j).mem_nhds hj)
    let D:=fun x↦∑ k∈ Finset.range 9,‖Z10 ℝ k u x‖
    have cD:ContinuousAt D z:=by
      exact tendsto_finsetSum (f:=fun k x↦‖Z10 ℝ k u x‖)
        (Finset.range 9) fun k _ ↦
          ((hu.contDiffAt huz).continuousAt_iteratedFDeriv (k:=k)
            (WithTop.coe_le_coe.mpr (show (k:ℕ∞) ≤ ⊤ from le_top))).norm
    obtain ⟨N,hN⟩:=exists_nat_gt (D z)
    obtain ⟨n,hle,hjn,sub⟩:=approx z hz.2 _
      (inter_mem huz (inter_mem hw (cD (gt_mem_nhds hN)))) j N
    apply hf n
    refine ⟨u,hu.mono (fun x hx↦(sub hx).1),fun x hx ↦ ?_⟩
    obtain ⟨hxU,hxW,hxD⟩:=sub hx
    refine ⟨(eqn x hxU).1,by rw [(eqn x hxU).2,eg n x hx],hjn.symm ▸ hxW,?_⟩
    exact (show D x< N from hxD).le.trans (Nat.cast_le.mpr hle)
  obtain ⟨n,_,_,sub⟩:=approx 0 he _ (inter_mem (ho.mem_nhds h0)
    (vanish U ho h0 u hu (fun z hm↦(eqn z hm).1) hz)) 0 0
  obtain ⟨z,hzB,hzpos⟩:=hp n
  have eq0:(levi u z).det=0:=(sub hzB).2
  rw [(eqn z (sub hzB).1).2,eg n z hzB,Complex.ofReal_eq_zero] at eq0
  exact hzpos.ne' eq0
lemma pack {G:Type} [AddCommGroup G] {s t:Finset G} (hs:s.Nonempty)
    {I J:Type} [Fintype I] [Fintype J] (c : ↥s→ I)
    (avoids:∀ a : ↥s,∃ d:J→ G,(∀ b : ↥s,∀ j,b.val+ d j∈ t) ∧
      ∀ b b' : ↥s,c b= c a→ c b'= c a→∀ i j,i≠ j→ b.val+ d i≠ b'.val+ d j) :
    s.card* Fintype.card J≤ Fintype.card I* t.card:=by
  classical
  have:Nonempty ↥s:=hs.to_subtype
  choose d hd hne using avoids
  let f : ↥s × J→ I × ↥t:=fun v ↦
    ⟨c v.1,⟨v.1.val+ d (Function.invFun c (c v.1)) v.2,hd _ _ _⟩⟩
  have hf:Function.Injective f:=by
    rintro ⟨b,i⟩ ⟨b',j⟩ eq
    have hc:c b= c b':=congrArg Prod.fst eq
    have h:b.val+ d (Function.invFun c (c b)) i =
        b'.val+ d (Function.invFun c (c b')) j:=congrArg (fun x↦x.2.val) eq
    rw [← hc] at h
    have ij:i= j:=by
      by_contra hij
      exact hne _ b b' Function.apply_invFun_apply.symm
        (hc.symm.trans Function.apply_invFun_apply.symm) _ _ hij h
    subst j
    exact Prod.ext (Subtype.ext (add_right_cancel h)) rfl
  simpa using Fintype.card_le_of_injective f hf
lemma select_branch {G:ℕ→ Type} [∀ n,AddCommGroup (G n)] (s t:∀ n,Finset (G n))
    (hs:∀ n,(s n).Nonempty) (I J:ℕ→ Type) [∀ n,Fintype (I n)] [∀ n,Fintype (J n)]
    (sz:∀ n,Fintype.card (I n)*(t n).card<(s n).card* Fintype.card (J n))
    {D:Type} (P:ℕ→(∀ n,↥(s n))→ D→ Prop) (color:∀ n,D→ I n)
    (sep:∀ n x u,P n x u →
      ∃ d:J n→ G n,(∀ b : ↥(s n),∀ j,b.val+ d j∈ t n) ∧
        ∀ y z v w,P n y v→ P n z w→(∀ k< n,y k= x k)→(∀ k< n,z k= x k) →
          color n v= color n u→ color n w= color n u →
          ∀ i j,i≠ j→(y n).val+ d i≠(z n).val+ d j) :
    ∃ x,∀ n u,¬ P n x u:=by
  classical
  have step (n:ℕ) (p:∀ k< n,↥(s k)) :
      ∃ a : ↥(s n),∀ x u,(∀ k,∀ h:k< n,x k= p k h)→ x n= a → ¬ P n x u:=by
    by_contra! h
    choose x u hp hx hP using h
    refine (sz n).not_ge (pack (hs n) (fun b↦color n (u b)) ?_)
    intro a
    obtain ⟨d,hd,hd'⟩:=sep n _ _ (hP a)
    refine ⟨d,hd,fun b b' hb hb' i j hij ↦ ?_⟩
    have eq (e : ↥(s n)) (k:ℕ) (hk:k< n):x e k= x a k :=
      (hp e k hk).trans (hp a k hk).symm
    simpa only [hx] using hd' _ _ _ _ (hP b) (hP b') (eq b) (eq b') hb hb' i j hij
  choose pick spec using step
  let x:=Nat.strongRec (motive:=fun n ↦ ↥(s n)) pick
  exact ⟨x,fun n u↦spec n (fun k _↦x k) x u (fun _ _↦rfl)
    (Nat.strongRec_eq (motive:=fun m ↦ ↥(s m)) pick n)⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/proofs/mo-381054.lean#L980-L1095 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/statements/mo-381054.lean
-- Credit: @alinamuliak (the owner of the agent is credited as the solver)
lemma exists_net {E:Type} [Z2 E] [Z7 ℝ E] [Z30 ℝ E]
    (S:Set E) (hS:Bornology.IsBounded S) :
    ∃ (C:ℝ) (p:ℕ),0≤ C∧∀ δ:ℝ,0<δ→δ≤1→∃ F:Finset E,
      (F.card:ℝ)≤ C/δ^ p∧∀ x∈ S,∃ g∈ F,‖x- g‖≤δ:=by
  classical
  obtain ⟨d,e⟩:∃ d:ℕ,Nonempty (E ≃L[ℝ] (Fin d→ℝ)) :=
    ⟨Module.finrank ℝ E,⟨(Module.finBasis ℝ E).equivFunL⟩⟩
  obtain ⟨e⟩:=e
  obtain ⟨M0,hM0⟩:=isBounded_iff_forall_norm_le.1 hS
  obtain ⟨M,hMdef⟩:∃ M:ℝ,M= max M0 0:=⟨_,rfl⟩
  have hM0':0≤ M:=by rw [hMdef]; exact Z26 _ _
  have hM:∀ x∈ S,‖x‖≤ M:=fun x hx => by
    rw [hMdef]
    exact (hM0 x hx).trans (Z24 _ _)
  obtain ⟨Le,hLedef⟩:∃ Le:ℝ,Le=‖(e:E →L[ℝ] (Fin d→ℝ))‖:=⟨_,rfl⟩
  obtain ⟨Ls,hLsdef⟩:∃ Ls:ℝ,Ls=‖(e.symm:(Fin d→ℝ) →L[ℝ] E)‖+1:=⟨_,rfl⟩
  have hLe0:0≤ Le:=by rw [hLedef]; exact Z8 _
  have hLs0:0< Ls:=by
    rw [hLsdef]
    have:=Z8 (e.symm:(Fin d→ℝ) →L[ℝ] E)
    linarith
  have hLs1:‖(e.symm:(Fin d→ℝ) →L[ℝ] E)‖≤ Ls:=by rw [hLsdef]; linarith
  refine ⟨(2*(Le* M* Ls)+5)^ d,d,by positivity,fun δ hδ hδ1 => ?_⟩
  obtain ⟨η,hηdef⟩:∃ η:ℝ,η=δ/ Ls:=⟨_,rfl⟩
  have hη:0<η:=by rw [hηdef]; positivity
  obtain ⟨n,hndef⟩:∃ n:ℕ,n = ⌈Le* M/η⌉₊ + 1:=⟨_,rfl⟩
  have hn1:Le* M/η≤(n:ℝ)-1:=by
    rw [hndef]
    push_cast
    have:=Nat.le_ceil (Le* M/η)
    linarith
  have hn2:(n:ℝ)< Le* M/η+2:=by
    rw [hndef]
    push_cast
    have:=Nat.ceil_lt_add_one (a:=Le* M/η) (by positivity)
    linarith
  refine ⟨(Finset.Icc (fun _:Fin d => -(n:ℤ)) (fun _:Fin d => (n:ℤ))).image
    (fun m:Fin d→ℤ => e.symm (fun i => η*(m i:ℝ))),?_,?_⟩
  · have hcard:((Finset.Icc (fun _:Fin d => -(n:ℤ)) (fun _:Fin d => (n:ℤ))).card:ℝ) =
        (2*(n:ℝ)+1)^ d:=by
      rw [Pi.card_Icc]
      simp only [Int.card_Icc,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      have:((n:ℤ)+1 - -(n:ℤ)).toNat=2* n+1:=by omega
      rw [this]
      push_cast
      ring
    have h1:(((Finset.Icc (fun _:Fin d => -(n:ℤ)) (fun _:Fin d => (n:ℤ))).image
        (fun m:Fin d→ℤ => e.symm (fun i => η*(m i:ℝ)))).card:ℝ) ≤
        (2*(n:ℝ)+1)^ d:=by
      rw [← hcard]
      exact_mod_cast Finset.card_image_le
    refine h1.trans ?_
    rw [← div_pow]
    refine Z39 (by positivity) ?_ d
    rw [le_div_iff₀ hδ]
    have h2:Le* M/η= Le* M* Ls/δ:=by
      rw [hηdef]
      field_simp
    rw [h2] at hn2
    have h3:Le* M* Ls/δ*δ= Le* M* Ls:=by field_simp
    have h4:(n:ℝ)*δ< Le* M* Ls+2*δ:=by
      have:=mul_lt_mul_of_pos_right hn2 hδ
      rw [add_mul,h3] at this
      exact this
    nlinarith
  · intro x hx
    have hcoord:∀ i,|e x i| ≤ Le* M:=by
      intro i
      have h1:‖e x i‖≤‖e x‖:=norm_le_pi_norm (e x) i
      have h2:‖e x‖≤ Le*‖x‖:=by
        rw [hLedef]
        exact (e:E →L[ℝ] (Fin d→ℝ)).le_opNorm x
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (h2.trans (by gcongr; exact hM x hx))
    refine ⟨e.symm (fun i => η*((⌊e x i/η⌋ : ℤ):ℝ)),?_,?_⟩
    · refine Finset.mem_image.2 ⟨fun i => ⌊e x i/η⌋,?_,rfl⟩
      rw [Finset.mem_Icc]
      have hb:∀ i,|e x i/η| ≤ (n:ℝ)-1:=by
        intro i
        rw [abs_div,Z23 hη]
        exact (div_le_div_of_nonneg_right (hcoord i) hη.le).trans hn1
      constructor
      · intro i
        have h1:=(abs_le.1 (hb i)).1
        have h2:((-(n:ℤ):ℤ):ℝ)≤ e x i/η:=by
          push_cast
          linarith
        exact Int.le_floor.2 h2
      · intro i
        have h1:=(abs_le.1 (hb i)).2
        have h2:((⌊e x i/η⌋ : ℤ):ℝ)≤ e x i/η:=Int.floor_le _
        have h3:((⌊e x i/η⌋ : ℤ):ℝ)≤(n:ℝ):=by linarith
        exact_mod_cast h3
    · have h1:x- e.symm (fun i => η*((⌊e x i/η⌋ : ℤ):ℝ)) =
          e.symm (e x- fun i => η*((⌊e x i/η⌋ : ℤ):ℝ)):=by
        rw [map_sub,ContinuousLinearEquiv.symm_apply_apply]
      rw [h1]
      have h2:‖e x- fun i => η*((⌊e x i/η⌋ : ℤ):ℝ)‖≤η:=by
        rw [pi_norm_le_iff_of_nonneg hη.le]
        intro i
        rw [Pi.sub_apply,Real.norm_eq_abs]
        have h3:((⌊e x i/η⌋ : ℤ):ℝ)≤ e x i/η:=Int.floor_le _
        have h4:e x i/η<((⌊e x i/η⌋ : ℤ):ℝ)+1:=Int.lt_floor_add_one _
        have h5:e x i=η*(e x i/η):=by field_simp
        rw [abs_le]
        constructor <;> nlinarith
      have h3:=(e.symm:(Fin d→ℝ) →L[ℝ] E).le_opNorm
        (e x- fun i => η*((⌊e x i/η⌋ : ℤ):ℝ))
      have h4:Ls*η=δ:=by
        rw [hηdef]
        field_simp
      calc ‖e.symm (e x- fun i => η*((⌊e x i/η⌋ : ℤ):ℝ))‖
          ≤ ‖(e.symm:(Fin d→ℝ) →L[ℝ] E)‖ *
            ‖e x- fun i => η*((⌊e x i/η⌋ : ℤ):ℝ)‖:=h3
        _≤ Ls*η:=by gcongr
        _=δ:=h4
noncomputable def residue (μ a:ℝ):Fin 16 :=
  ⟨(⌊4* a/μ⌋ % 16).toNat,by omega⟩
lemma residue_bound {μ a b:ℝ} (hp:0<μ) (h : |a- b| ≤ 2*μ)
    (e:residue μ a= residue μ b) : |a- b| ≤ μ/4:=by
  have ab : |4* a/μ-4* b/μ| ≤ 8:=by
    rw [← sub_div,← mul_sub,abs_div,Z23 hp,Z44 hp,abs_mul]
    norm_num
    linarith
  have h₁:=Int.floor_le (4* a/μ)
  have h₂:=Int.lt_floor_add_one (4* a/μ)
  have h₃:=Int.floor_le (4* b/μ)
  have h₄:=Int.lt_floor_add_one (4* b/μ)
  have e₀:(⌊4* a/μ⌋ % 16).toNat=(⌊4* b/μ⌋ % 16).toNat:=congrArg Fin.val e
  obtain ⟨u,v⟩:=abs_le.mp ab
  have bound : |⌊4* a/μ⌋ - ⌊4* b/μ⌋| < 10:=by
    have h' : |(⌊4* a/μ⌋ : ℝ)-(⌊4* b/μ⌋ : ℝ)| < 10 :=
      abs_lt.mpr ⟨by linarith,by linarith⟩
    exact_mod_cast h'
  have fe : ⌊4* a/μ⌋ = ⌊4* b/μ⌋ := by
    rw [abs_lt] at bound
    omega
  rw [fe] at h₁ h₂
  have ab' : |4* a/μ-4* b/μ| ≤ 1:=abs_le.mpr ⟨by linarith,by linarith⟩
  rw [← sub_div,← mul_sub,abs_div,Z23 hp,Z44 hp,abs_mul] at ab'
  norm_num at ab'
  linarith
def Shell (S:ℕ→ Set (Cn 2)) (μ:ℕ→ℝ) (L:ℕ) (r:ℝ)
    (u v:Cn 2→ℝ):Prop :=
  (∀ z∈ S 0,|u z- v z| ≤ μ 0) ∧
  ∀ l< L,(∀ z∈ S l,|u z- v z| ≤ μ l) →
    ∀ x∈ S (l+1),∀ y,‖x- y‖≤ r → |(u x- v x)-(u y- v y)| ≤ μ l/4
lemma encode {B:Set (Cn 2)} (hb:Bornology.IsBounded B) :
    ∃ (C:ℝ) (p:ℕ),0≤ C∧∀ (L:ℕ) (r:ℝ),0< r→ r≤1 →
      ∀ (S:ℕ→ Set (Cn 2)),(∀ l≤ L,S l⊆ B) →
      (∀ l,S (l+1)⊆ S l)→∀ (μ:ℕ→ℝ),(∀ l,0<μ l)→(∀ l,μ l/2≤μ (l+1)) →
      ∃ (d:ℕ) (code:(Cn 2→ℝ)→ Fin d),d≤16^(L * ⌈C/ r^ p⌉₊) ∧
        ∀ u v,code u= code v→ Shell S μ L r u v→∀ x∈ S L,|u x- v x| ≤ μ L:=by
  classical
  obtain ⟨C,p,hc,net⟩:=exists_net B hb
  refine ⟨C,p,hc,fun L r hr hr' S sub nest μ hμ step ↦ ?_⟩
  obtain ⟨F,hF,cov⟩:=net r hr hr'
  let T:=Fin L → ↥F→ Fin 16
  let code:(Cn 2→ℝ)→ T:=fun u l y↦residue (μ l.val) (u y.val)
  refine ⟨_,fun u↦Fintype.equivFin T (code u),?_,?_⟩
  · have leF:F.card ≤ ⌈C/ r^ p⌉₊ := by exact_mod_cast hF.trans (Nat.le_ceil _)
    simp only [T,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,← pow_mul]
    rw [Nat.mul_comm]
    gcongr
    norm_num
  intro u v he h
  have ce:code u= code v:=(Fintype.equivFin T).injective he
  suffices ∀ l≤ L,∀ x∈ S l,|u x- v x| ≤ μ l from this L le_rfl
  intro l hl
  induction l with
  | zero => exact h.1
  | succ l ih =>
    intro x hx
    obtain ⟨y,hy,hxy⟩:=cov x (sub _ hl hx)
    have hnear:=h.2 l hl (ih (by omega)) x hx y hxy
    have hx':=ih (by omega)
    have eq:residue (μ l) (u y)= residue (μ l) (v y) :=
      congrFun (congrFun ce ⟨l,hl⟩) ⟨y,hy⟩
    have ha : |u y- v y| ≤ 2*μ l:=by
      have hs:=abs_le.mp hnear
      have hw:=abs_le.mp (hx' x (nest l hx))
      exact abs_le.mpr ⟨by linarith [hμ l],by linarith [hμ l]⟩
    have hy':=abs_le.mp (residue_bound (hμ l) ha eq)
    have hs:=abs_le.mp hnear
    exact abs_le.mpr ⟨by linarith [step l],by linarith [step l]⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/mo-363769.R1.lean#L331-L348 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/statements/mo-363769.lean
lemma exists_sesq {n:ℕ} (B:Cn n →L[ℝ] Cn n →L[ℝ] ℝ) :
    ∃ S:Cn n →ₗ[ℂ] Cn n →ₗ⋆[ℂ] ℂ,∀ a b,S a b =
      (((B a b+ B (Complex.I• a) (Complex.I• b):ℝ):ℂ) +
        Complex.I*((B a (Complex.I• b)- B (Complex.I• a) b:ℝ):ℂ))/4:=by
  have hc:∀ (c:ℂ) (a:Cn n),c• a= c.re• a+ c.im•(Complex.I• a):=by
    intro c a
    ext i
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im c]
    ring
  have hIc:∀ (c:ℂ) (a:Cn n),Complex.I•(c• a)= c.re•(Complex.I• a)- c.im• a:=by
    intro c a
    ext i
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im c]
    linear_combination (c.im:ℂ)* a i* Complex.I_mul_I
  refine ⟨LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun a b =>
      (((B a b+ B (Complex.I• a) (Complex.I• b):ℝ):ℂ) +
        Complex.I*((B a (Complex.I• b)- B (Complex.I• a) b:ℝ):ℂ))/4) ?_ ?_ ?_ ?_,?_⟩
  · intro a a' b
    simp only [smul_add,map_add,add_apply]
    push_cast
    ring
  · intro c a b
    simp only [hIc,map_sub,map_smul,
      sub_apply,smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [hc c a]
    simp only [map_add,map_smul,add_apply,
      smul_apply,smul_eq_mul]
    conv_rhs => rw [← Complex.re_add_im c]
    push_cast
    linear_combination (-(c.im:ℂ)*((B a (Complex.I• b):ℝ)-(B (Complex.I• a) b:ℝ):ℂ)/4)* Complex.I_mul_I
  · intro a b b'
    simp only [smul_add,map_add]
    push_cast
    ring
  · intro c a b
    simp only [hIc,map_sub,map_smul,smul_eq_mul]
    rw [hc c b]
    simp only [map_add,map_smul,smul_eq_mul]
    have:(starRingEnd ℂ) c=(c.re:ℂ)- c.im* Complex.I:=by
      apply Complex.ext <;> simp
    rw [this]
    push_cast
    linear_combination ((c.im:ℂ)*((B a (Complex.I• b):ℝ)-(B (Complex.I• a) b:ℝ):ℂ)/4)* Complex.I_mul_I
  · intro a b
    rfl
lemma I_smul_single {n:ℕ} (i:Fin n) :
    Complex.I•(Pi.single i 1:Cn n)= Pi.single i Complex.I:=by
  rw [← Pi.single_smul]
  simp
lemma sesq_eq_sum {n:ℕ} (u:Cn n→ℝ) (z a b:Cn n) :
    (((Z3 ℝ (Z3 ℝ u) z a b+ Z3 ℝ (Z3 ℝ u) z (Complex.I• a) (Complex.I• b):ℝ):ℂ) +
        Complex.I*((Z3 ℝ (Z3 ℝ u) z a (Complex.I• b) -
          Z3 ℝ (Z3 ℝ u) z (Complex.I• a) b:ℝ):ℂ))/4 =
      ∑ i,∑ j,a i* levi u z i j*(starRingEnd ℂ) (b j):=by
  obtain ⟨S,hS⟩:=exists_sesq (Z3 ℝ (Z3 ℝ u) z)
  rw [← hS]
  have ha:a=∑ i,a i•(Pi.single i 1:Cn n):=by
    conv_lhs => rw [← Finset.univ_sum_single a]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Pi.single_smul]
    simp
  have hb:b=∑ i,b i•(Pi.single i 1:Cn n):=by
    conv_lhs => rw [← Finset.univ_sum_single b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Pi.single_smul]
    simp
  conv_lhs => rw [ha,hb]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,LinearMap.map_smulₛₗ,
    smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hS]
  simp only [I_smul_single,levi,Matrix.of_apply]
  ring
lemma hess_symm {n:ℕ} {u:Cn n→ℝ} {z:Cn n} (hu:Z6 ℝ 2 u z) (a b:Cn n) :
    Z3 ℝ (Z3 ℝ u) z a b= Z3 ℝ (Z3 ℝ u) z b a :=
  (hu.isSymmSndFDerivAt (by simp)).eq a b
lemma levi_isHermitian {n:ℕ} {u:Cn n→ℝ} {z:Cn n} (hu:Z6 ℝ 2 u z) :
    (levi u z).IsHermitian:=by
  ext i j
  simp only [levi,Matrix.conjTranspose_apply,Matrix.of_apply,RCLike.star_def,map_div₀,map_add,
    map_mul,Complex.conj_ofReal,Complex.conj_I]
  rw [hess_symm hu (Pi.single j 1) (Pi.single i 1),
    hess_symm hu (Pi.single j Complex.I) (Pi.single i Complex.I),
    hess_symm hu (Pi.single j 1) (Pi.single i Complex.I),
    hess_symm hu (Pi.single j Complex.I) (Pi.single i 1)]
  have:(starRingEnd ℂ) 4=4:=by
    simpa using Complex.conj_ofReal 4
  rw [this]
  push_cast
  ring
lemma levi_posSemidef {n:ℕ} {u:Cn n→ℝ} {z:Cn n} (hu:Z6 ℝ 2 u z)
    (h:∀ a:Cn n,0≤ Z3 ℝ (Z3 ℝ u) z a a +
      Z3 ℝ (Z3 ℝ u) z (Complex.I• a) (Complex.I• a)) :
    (levi u z).PosSemidef:=by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (levi_isHermitian hu) fun x => ?_
  have h1:=sesq_eq_sum u z (star x) (star x)
  have h2:star x ⬝ᵥ (levi u z).mulVec x =
      ∑ i,∑ j,(star x) i* levi u z i j*(starRingEnd ℂ) ((star x) j):=by
    simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Z14]
  rw [h2,← h1,hess_symm hu (star x) (Complex.I• star x),sub_self]
  have:=h (star x)
  simp only [Complex.ofReal_zero,mul_zero,add_zero]
  have h4:(0:ℂ)≤((Z3 ℝ (Z3 ℝ u) z (star x) (star x) +
      Z3 ℝ (Z3 ℝ u) z (Complex.I• star x) (Complex.I• star x))/4:ℝ):=by
    exact_mod_cast div_nonneg this (by norm_num)
  simpa using h4
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/proofs/mo-396616.lean#L1237-L1314 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/statements/mo-396616.lean
section
variable {E:Type*} [Z2 E] [Z7 ℝ E]
lemma hessian_nonpos_of_localMax {f:E→ℝ} {S:Set E} (hS:IsOpen S)
    (hf:ContDiffOn ℝ 2 f S) {x:E} (hx:x∈ S) (hm:IsLocalMax f x) (v:E) :
    Z10 ℝ 2 f x (fun _ => v)≤0:=by
  by_contra! hpos
  let H (y:E):=Z10 ℝ 2 f y (fun _ => v)
  let c:=H x/2
  have hc:0< c:=by exact half_pos hpos
  have hcx:c< H x:=half_lt_self hpos
  have hD:Z29 (Z10 ℝ 2 f) S :=
    ContinuousOn.continuousOn_iteratedFDeriv hf hS (by norm_num)
  have hEval (a:E):Continuous (fun T:E [×2]→L[ℝ] ℝ => T (fun _ => a)) :=
    continuous_id.eval_const (fun _:Fin 2 => a)
  have hH:Z29 H S:=(hEval v).comp_continuousOn hD
  have hnear:∀ᶠ y in 𝓝 x,y∈ S∧ f y≤ f x∧ c< H y:=by
    have hSoon:∀ᶠ y in 𝓝 x,c< H y :=
      (hH.continuousAt (hS.mem_nhds hx)).tendsto.eventually (Ioi_mem_nhds hcx)
    filter_upwards [hS.mem_nhds hx,(show ∀ᶠ y in 𝓝 x,f y≤ f x from hm),hSoon]
      with y hy hyMax hyH
    exact ⟨hy,hyMax,hyH⟩
  obtain ⟨r,hr,hrball⟩:=Metric.eventually_nhds_iff_ball.1 hnear
  let q:=r/(2*(‖v‖+1))
  let w:=q• v
  let p (t:ℝ):=x+ t• w
  have hq:0< q:=by dsimp [q]; positivity
  have hw:‖w‖< r:=by
    rw [Z36,Real.norm_eq_abs,Z23 hq]
    dsimp [q]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity:0<2*(‖v‖+1))).2
    nlinarith [Z31 hr.le (Z8 v)]
  have hpball (t:ℝ) (ht:t∈ Icc (0:ℝ) 1):p t∈ ball x r:=by
    rw [mem_ball,Z5]
    dsimp [p]
    rw [add_sub_cancel_left,Z36,Real.norm_eq_abs,Z20 ht.1]
    exact (Z19 (Z8 w) ht.2).trans_lt hw
  have hpS (t:ℝ) (ht:t∈ Icc (0:ℝ) 1):p t∈ S:=(hrball _ (hpball t ht)).1
  let u (t:ℝ):=(1- t)* Z10 ℝ 2 f (p t) (fun _ => w)
  let l (t:ℝ):=(1- t)*(q^2* c)
  have hu:Z29 u (Icc 0 1):=by
    have hp:Continuous p:=by dsimp [p]; fun_prop
    exact (continuous_const.sub continuous_id).continuousOn.mul
      ((hEval w).comp_continuousOn
        (hD.comp hp.continuousOn hpS))
  have hl:Continuous l:=by dsimp [l]; fun_prop
  have hlu (t:ℝ) (ht:t∈ Icc (0:ℝ) 1):l t≤ u t:=by
    have hscale:Z10 ℝ 2 f (p t) (fun _ => w)= q^2* H (p t):=by
      simpa [H,w,smul_eq_mul] using
        (Z10 ℝ 2 f (p t)).map_smul_univ
          (fun _:Fin 2 => q) (fun _ => v)
    dsimp [l,u]
    rw [hscale]
    exact Z0
      (Z0 (hrball _ (hpball t ht)).2.2.le (sq_nonneg q))
        (sub_nonneg.mpr ht.2)
  have hlInt:(∫ t in (0:ℝ)..1,l t)= q^2* c/2:=by
    change (∫ t in (0:ℝ)..1,(1- t)*(q^2* c))= _
    rw [intervalIntegral.integral_mul_const]
    change ((∫ t in (0:ℝ)..1,(fun _:ℝ => (1:ℝ)) t- id t)*(q^2* c))= _
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (continuous_id.intervalIntegrable _ _),intervalIntegral.integral_const]
    change ((1-0)•(1:ℝ)-(∫ t in (0:ℝ)..1,t))*(q^2* c)= _
    rw [integral_id]
    ring
  have hInt:0 < ∫ t in (0:ℝ)..1,u t:=by
    have hle:=intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) Z21
      (hl.intervalIntegrable 0 1) (hu.intervalIntegrable_of_Icc Z21) hlu
    rw [hlInt] at hle
    exact lt_of_lt_of_le (by positivity) hle
  have hTaylor:f (x+ w)= f x + ∫ t in (0:ℝ)..1,u t:=by
    have ht:=map_add_eq_sum_add_integral_iteratedFDeriv (f:=f) (n:=1) (x:=x) (y:=w)
      (fun t h => hf.contDiffAt (hS.mem_nhds (hpS t h)))
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.factorial_zero,
      Nat.factorial_one,Nat.cast_one,inv_one,one_smul,pow_one,iteratedFDeriv_zero_apply,
      iteratedFDeriv_one_apply,hm.fderiv_eq_zero,zero_apply,add_zero] at ht
    exact ht
  have hfw:f (x+ w)≤ f x:=by
    simpa only [p,one_smul] using (hrball _ (hpball 1 (by simp))).2.1
  linarith
end
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/proofs/mo-219557.lean#L34-L41 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/statements/mo-219557.lean
section
open Matrix
open scoped MatrixOrder
private noncomputable def reTrace {n:ℕ} (A:Matrix (Fin n) (Fin n) ℂ):ℝ :=
  (Matrix.trace A).re
private lemma reTrace_psd {n:ℕ} {A:Matrix (Fin n) (Fin n) ℂ} (hA:A.PosSemidef) :
    0≤ reTrace A :=
  (Complex.nonneg_iff.mp hA.trace_nonneg).1
private lemma reTrace_mul_nonneg {n:ℕ} {A B:Matrix (Fin n) (Fin n) ℂ}
    (hA:A.PosSemidef) (hB:B.PosSemidef):0≤ reTrace (A*B):=by
  obtain ⟨R,hR⟩:=CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  change B= Rᴴ* R at hR
  rw [hR]
  unfold reTrace
  rw [← Matrix.mul_assoc,Matrix.trace_mul_comm (A* Rᴴ),← Matrix.mul_assoc]
  exact reTrace_psd (hA.mul_mul_conjTranspose_same R)
end
noncomputable def mixed (A B:Matrix (Fin 2) (Fin 2) ℂ):ℝ :=
  (A.adjugate* B).trace.re
lemma mixed_nonneg {A B:Matrix (Fin 2) (Fin 2) ℂ}
    (ha:A.PosSemidef) (hb:B.PosSemidef):0≤ mixed A B:=by
  let J:Matrix (Fin 2) (Fin 2) ℂ := !![0,1; -1,0]
  have hj:A.adjugate= J* A.transpose* J.conjTranspose:=by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two,J,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  apply reTrace_mul_nonneg _ hb
  rw [hj]
  exact ha.transpose.mul_mul_conjTranspose_same J
lemma mixed_identity (A B:Matrix (Fin 2) (Fin 2) ℂ) (t:ℝ) :
    mixed (A+B) (B- A- t•(1:Matrix (Fin 2) (Fin 2) ℂ)) =
      2*(B.det.re- A.det.re)- t*(A.trace.re+ B.trace.re):=by
  simp [mixed,Matrix.adjugate_fin_two,Matrix.trace_fin_two,Matrix.det_fin_two,
    Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  ring
lemma levi_combo {U:Set (Cn 2)} (ho:IsOpen U) {f g:Cn 2→ℝ}
    (hf:ContDiffOn ℝ 2 f U) (hg:ContDiffOn ℝ 2 g U) (c:ℝ) {x:Cn 2} (hx:x∈ U) :
    levi (fun y↦f y+ c• g y) x= levi f x+ c• levi g x:=by
  have df (y) (hy:y∈ U):=(hf.contDiffAt (ho.mem_nhds hy)).differentiableAt (by norm_num)
  have dg (y) (hy:y∈ U):=(hg.contDiffAt (ho.mem_nhds hy)).differentiableAt (by norm_num)
  have df₂:=((hf.contDiffAt (ho.mem_nhds hx)).fderiv_right (m:=1) (by norm_num)
    ).differentiableAt (by norm_num)
  have dg₂:=((hg.contDiffAt (ho.mem_nhds hx)).fderiv_right (m:=1) (by norm_num)
    ).differentiableAt (by norm_num)
  have ed:Z3 ℝ (fun y↦f y+ c• g y) =ᶠ[𝓝 x]
      fun y↦Z3 ℝ f y+ c• Z3 ℝ g y:=by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact ((df y hy).hasFDerivAt.add ((dg y hy).hasFDerivAt.const_smul c)).fderiv
  have eh:Z3 ℝ (Z3 ℝ (fun y↦f y+ c• g y)) x =
      Z3 ℝ (Z3 ℝ f) x+ c• Z3 ℝ (Z3 ℝ g) x :=
    ed.fderiv_eq.trans (df₂.hasFDerivAt.add (dg₂.hasFDerivAt.const_smul c)).fderiv
  ext i j
  simp only [levi,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,eh,add_apply,smul_apply]
  simp only [smul_eq_mul,Complex.real_smul]
  push_cast
  ring
noncomputable def quad (z:Cn 2):ℝ:=((z 0).re)^2+((z 1).re)^2
lemma smooth_quad:Z4 ℝ 2 quad:=by
  change Z4 ℝ 2 (fun z:Cn 2↦(Complex.reCLM (z 0))^2+(Complex.reCLM (z 1))^2)
  fun_prop
lemma levi_quad (z:Cn 2):levi quad z=(1/2:ℝ)•(1:Matrix (Fin 2) (Fin 2) ℂ):=by
  let L (i:Fin 2):Cn 2 →L[ℝ] ℝ:=Complex.reCLM.comp (ContinuousLinearMap.proj i)
  have hs (i:Fin 2):Z4 ℝ 2 (fun w↦(L i w)^2):=by fun_prop
  have eq (i:Fin 2):Z3 ℝ (fun w↦(L i w)^2) =
      fun w↦L i w• L i+ L i w• L i:=by
    funext w
    simp only [sq,fderiv_fun_mul (L i).differentiableAt (L i).differentiableAt,
      ContinuousLinearMap.fderiv]
  have eq' (i:Fin 2):Z3 ℝ (Z3 ℝ (fun w↦(L i w)^2)) z =
      (L i).smulRight (L i)+(L i).smulRight (L i):=by
    rw [eq]
    have hh:=(L i).hasFDerivAt (x:=z) |>.smul_const (L i)
    exact (hh.add hh).fderiv
  have hq:quad= fun w↦(L 0 w)^2+(1:ℝ)•(L 1 w)^2:=by
    funext w
    rw [one_smul]
    rfl
  rw [hq,levi_combo isOpen_univ (hs 0).contDiffOn (hs 1).contDiffOn 1 (mem_univ z)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [levi,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,eq',add_apply,
      ContinuousLinearMap.smulRight_apply] <;>
    norm_num [L,Pi.single_apply,Complex.real_smul]
lemma minus_levi_psd {U:Set (Cn 2)} (ho:IsOpen U) {f:Cn 2→ℝ}
    (hf:ContDiffOn ℝ 2 f U) {x:Cn 2} (hx:x∈ U) (hm:IsLocalMax f x) :
    (-levi f x).PosSemidef:=by
  have hess (v:Cn 2):Z3 ℝ (Z3 ℝ f) x v v≤0:=by
    simpa only [iteratedFDeriv_two_apply] using hessian_nonpos_of_localMax ho hf hx hm v
  have hneg:Z3 ℝ (Z3 ℝ (-f)) x = -Z3 ℝ (Z3 ℝ f) x:=by
    have hd:Z3 ℝ (-f) = -Z3 ℝ f:=funext fun _↦fderiv_neg
    rw [hd,fderiv_neg]
  have he:levi (-f) x = -levi f x:=by
    ext i j
    simp only [levi,Matrix.of_apply,Matrix.neg_apply,hneg,neg_apply]
    push_cast
    ring
  rw [← he]
  apply levi_posSemidef (u := -f) (hf.neg.contDiffAt (ho.mem_nhds hx))
  intro v
  simp only [hneg,neg_apply]
  exact add_nonneg (neg_nonneg.mpr (hess v)) (neg_nonneg.mpr (hess _))
lemma compare_upper {U K:Set (Cn 2)} (ho:IsOpen U) (hk:IsCompact K) (hsub:K⊆ U)
    {u v:Cn 2→ℝ} (hu:ContDiffOn ℝ 2 u U) (hv:ContDiffOn ℝ 2 v U)
    {M R δ:ℝ} (hδ:0≤δ) (hr:∀ z∈ K,quad z≤ R)
    (hbd:∀ z∈ K,z∉ interior K→ u z- v z≤ M)
    (hp:∀ z∈ interior K,(levi u z).PosSemidef∧(levi v z).PosSemidef)
    (hlt:∀ z∈ interior K,2*((levi v z).det.re-(levi u z).det.re) <
      δ/2*((levi u z).trace.re+(levi v z).trace.re)) :
    ∀ z∈ K,u z- v z≤ M+δ* R:=by
  let g:=fun y↦u y+(-1:ℝ)• v y
  let f:=fun y↦g y+δ• quad y
  have hg:ContDiffOn ℝ 2 g U:=hu.add (hv.const_smul (-1:ℝ))
  have hf:ContDiffOn ℝ 2 f U:=hg.add (smooth_quad.contDiffOn.const_smul δ)
  have eq (x):f x= u x- v x+δ* quad x:=by simp [f,g,sub_eq_add_neg]
  intro z hz
  obtain ⟨x,hx,hm⟩:=hk.exists_isMaxOn ⟨z,hz⟩ (hf.continuousOn.mono hsub)
  by_cases hi:x∈ interior K
  · obtain ⟨pu,pv⟩:=hp x hi
    have hn:=minus_levi_psd ho hf (hsub hx)
      (hm.isLocalMax (mem_interior_iff_mem_nhds.mp hi))
    have he : -levi f x =
        levi v x- levi u x-(δ/2)•(1:Matrix (Fin 2) (Fin 2) ℂ):=by
      rw [show levi f x= _ from levi_combo ho hg smooth_quad.contDiffOn δ (hsub hx),
        show levi g x= _ from levi_combo ho hu hv (-1:ℝ) (hsub hx),levi_quad]
      rw [neg_smul,one_smul,smul_smul,mul_one_div]
      abel
    rw [he] at hn
    have h:=mixed_nonneg (pu.add pv) hn
    rw [mixed_identity] at h
    linarith [hlt x hi]
  have hmax:f z≤ f x:=hm hz
  rw [eq,eq] at hmax
  have hn:0≤ quad z:=add_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith [hbd x hx hi,Z31 hδ hn,Z0 (hr x hx) hδ]
lemma compare_det {U K:Set (Cn 2)} (ho:IsOpen U) (hk:IsCompact K) (hsub:K⊆ U)
    {u v:Cn 2→ℝ} (hu:ContDiffOn ℝ 2 u U) (hv:ContDiffOn ℝ 2 v U)
    {M R δ:ℝ} (hδ:0≤δ) (hr:∀ z∈ K,quad z≤ R)
    (hbd:∀ z∈ K,z∉ interior K → |u z- v z| ≤ M)
    (hp:∀ z∈ interior K,(levi u z).PosSemidef∧(levi v z).PosSemidef)
    (hlt:∀ z∈ interior K,2 * |(levi v z).det.re-(levi u z).det.re| <
      δ/2*((levi u z).trace.re+(levi v z).trace.re)) :
    ∀ z∈ K,|u z- v z| ≤ M+δ* R:=by
  intro z hz
  rw [abs_sub_le_iff]
  constructor
  · refine compare_upper ho hk hsub hu hv hδ hr
      (fun x hx hi↦(abs_le.mp (hbd x hx hi)).2) hp ?_ z hz
    intro x hx
    linarith [hlt x hx,le_abs_self ((levi v x).det.re-(levi u x).det.re)]
  · refine compare_upper ho hk hsub hv hu hδ hr
      (fun x hx hi↦(abs_sub_le_iff.mp (hbd x hx hi)).2) (fun x hx↦(hp x hx).symm) ?_ z hz
    intro x hx
    linarith [hlt x hx,neg_le_abs ((levi v x).det.re-(levi u x).det.re)]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/proofs/mo-187548.lean#L30-L66 (via LTS Wiki)
namespace MO187548Proof
open MeasureTheory Set Filter Topology Real
open scoped ContDiff ENNReal Interval
lemma iteratedDeriv_two_eq_deriv_deriv {F:Type*} [Z2 F] [Z7 ℝ F]
    (f:ℝ→ F) :
    Z34 2 f= deriv (deriv f):=by
  rw [iteratedDeriv_succ,iteratedDeriv_one]
lemma iteratedDeriv_two_nonpos_of_isLocalMax {g:ℝ→ℝ} (hg:Z6 ℝ 2 g 0)
    (hmax:IsLocalMax g 0):Z34 2 g 0≤0:=by
  by_contra hlt
  push Not at hlt
  have hd:deriv g 0=0:=hmax.deriv_eq_zero
  rw [iteratedDeriv_two_eq_deriv_deriv] at hlt
  have hsign:=eventually_nhdsWithin_sign_eq_of_deriv_pos hlt hd
  obtain ⟨r₁,hr₁_pos,hr₁⟩:=Metric.eventually_nhds_iff.mp hsign
  obtain ⟨r₂,hr₂_pos,hr₂⟩:=Metric.eventually_nhds_iff.mp hmax
  obtain ⟨r₃,hr₃_pos,hr₃⟩:=Metric.eventually_nhds_iff.mp (hg.eventually (by simp))
  set δ:=min (min r₁ r₂) r₃/2
  have hmin_pos:0< min (min r₁ r₂) r₃:=lt_min (lt_min hr₁_pos hr₂_pos) hr₃_pos
  have hδ:0<δ:=half_pos hmin_pos
  have hδ_lt_min:δ< min (min r₁ r₂) r₃:=half_lt_self hmin_pos
  have hδ_lt1:δ< r₁:=lt_of_lt_of_le hδ_lt_min (le_trans (min_le_left _ _) (min_le_left _ _))
  have hδ_lt2:δ< r₂:=lt_of_lt_of_le hδ_lt_min (le_trans (min_le_left _ _) (min_le_right _ _))
  have hδ_lt3:δ< r₃:=lt_of_lt_of_le hδ_lt_min (min_le_right _ _)
  have hcd_ball:ContDiffOn ℝ 2 g (Metric.ball 0 r₃):=fun t ht =>
    (hr₃ ht).contDiffWithinAt
  have hIcc_sub:Icc (0:ℝ) δ⊆ Metric.ball (0:ℝ) r₃:=fun t ht => by
    simpa [Metric.mem_ball,Real.dist_eq,Z20 ht.1] using lt_of_le_of_lt ht.2 hδ_lt3
  have hcont:Z29 g (Icc 0 δ):=(hcd_ball.continuousOn).mono hIcc_sub
  have hdiff:DifferentiableOn ℝ g (Ioo 0 δ) :=
    (hcd_ball.differentiableOn (by norm_num)).mono (Ioo_subset_Icc_self.trans hIcc_sub)
  obtain ⟨c,hc,hslope⟩:=exists_deriv_eq_slope g hδ hcont hdiff
  have hc1:dist c 0< r₁:=by
    simpa [Real.dist_eq,Z23 hc.1] using lt_trans hc.2 hδ_lt1
  have hsc:SignType.sign (deriv g c)= SignType.sign (c-0):=hr₁ hc1
  have hc_pos:SignType.sign (c-0)=1:=sign_pos (sub_pos.mpr hc.1)
  rw [hc_pos] at hsc
  have hdc_pos:0< deriv g c:=sign_eq_one_iff.mp hsc
  have hδ_lt_r₂:dist δ 0< r₂:=by
    simpa [Real.dist_eq,Z23 hδ] using hδ_lt2
  have hle:g δ≤ g 0:=hr₂ hδ_lt_r₂
  have hnonpos:(g δ- g 0)/(δ-0)≤0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by linarith)
  linarith
end MO187548Proof
section
variable {E:Type*} [Z2 E] [Z7 ℝ E]
lemma shell_line {w:E→ℝ} {x:E} (hw:Z6 ℝ 2 w x) (u:E) :
    Z34 2 (fun t:ℝ↦w (x+ t• u)) 0= Z3 ℝ (Z3 ℝ w) x u u:=by
  let f:=fun t:ℝ↦x+ t• u
  have hf (t:ℝ):Z35 f u t:=by
    simpa [f] using ((hasDerivAt_id' t).smul_const u).const_add x
  have h0:f 0= x:=by simp [f]
  have hh:Z6 ℝ 2 w (f 0):=by rw [h0]; exact hw
  have eq:deriv (w∘ f) =ᶠ[𝓝 0] fun t↦Z3 ℝ w (f t) u:=by
    filter_upwards [(hf 0).continuousAt.eventually (hh.eventually (by simp))] with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hf t)).deriv
  rw [MO187548Proof.iteratedDeriv_two_eq_deriv_deriv]
  change deriv (deriv (w∘ f)) 0= _
  rw [eq.deriv_eq]
  have h:=((hh.fderiv_right (m:=1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 (hf 0)
  simpa [Function.comp_def,h0] using (h.clm_apply (hasDerivAt_const (0:ℝ) u)).deriv
lemma shell_bound {w:E→ℝ} {x y:E} (hx:Z6 ℝ 2 w x) (hy:Z6 ℝ 2 w y)
    (u v:E) (a b:ℝ)
    (he:∀ᶠ t:ℝ in 𝓝 0,w (x+ t• u)- w (y+ t• v) ≤
      w x- w y+(a* t+ b* t^2)) :
    Z3 ℝ (Z3 ℝ w) x u u- Z3 ℝ (Z3 ℝ w) y v v≤2* b:=by
  have hx':Z6 ℝ (↑(2:ℕ)) (fun t:ℝ↦w (x+ t• u)) 0 :=
    (show Z6 ℝ (↑(2:ℕ)) w (x+(0:ℝ)• u) by simpa using hx).comp 0 (by fun_prop)
  have hy':Z6 ℝ (↑(2:ℕ)) (fun t:ℝ↦w (y+ t• v)) 0 :=
    (show Z6 ℝ (↑(2:ℕ)) w (y+(0:ℝ)• v) by simpa using hy).comp 0 (by fun_prop)
  have hb':Z6 ℝ (↑(2:ℕ)) (fun t:ℝ↦a* t+ b* t^2) 0:=by fun_prop
  have hh:=(hx'.sub hy').sub hb'
  have hm:IsLocalMax (fun t:ℝ↦w (x+ t• u)- w (y+ t• v)-(a* t+ b* t^2)) 0:=by
    filter_upwards [he] with t ht
    simpa only [zero_smul,add_zero,mul_zero,zero_pow (by decide:2≠0),sub_zero]
      using sub_le_iff_le_add.mpr ht
  have z:=MO187548Proof.iteratedDeriv_two_nonpos_of_isLocalMax (by simpa using hh) hm
  rw [iteratedDeriv_fun_sub (hx'.sub hy') hb',iteratedDeriv_fun_sub hx' hy',shell_line hx,
    shell_line hy,iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    Z37 a (by fun_prop),Z37 b (by fun_prop),
    iteratedDeriv_pow] at z
  have hid:Z34 2 (fun t:ℝ↦t) 0=0:=by
    simp [show (fun t:ℝ↦t)= id from rfl,iteratedDeriv_id]
  rw [hid] at z
  norm_num [Nat.descFactorial] at z
  linarith
noncomputable def rootQ (q:E →L[ℝ] E →L[ℝ] ℝ) (v:E):ℝ := √(√(q v v))
lemma rootQ_pow {q:E →L[ℝ] E →L[ℝ] ℝ} (hq:∀ u,‖u‖^2≤ q u u) (v:E) :
    rootQ q v^4= q v v:=by
  rw [show 4=2*2 from rfl,pow_mul,rootQ,Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt ((sq_nonneg _).trans (hq v))]
lemma rootQ_tangent {q:E →L[ℝ] E →L[ℝ] ℝ} (hq:∀ u,‖u‖^2≤ q u u) {d:E}
    (hp:0< rootQ q d) (v:E) :
    4* rootQ q d^3*(rootQ q v- rootQ q d)≤ q v v- q d d:=by
  rw [← rootQ_pow hq,← rootQ_pow hq]
  have hv:0≤ rootQ q v:=Real.sqrt_nonneg _
  nlinarith [Z31 (sq_nonneg (rootQ q v- rootQ q d))
    (show 0≤ rootQ q v^2+2* rootQ q d* rootQ q v+3* rootQ q d^2 by positivity)]
lemma rootQ_dir (q:E →L[ℝ] E →L[ℝ] ℝ) (d:E) {t:ℝ} (ht : |t| ≤ 1/4) :
    rootQ q ((1+2* t)• d)≤(1+ t- t^2/4)* rootQ q d:=by
  have hl:=(abs_le.mp ht).1
  have hr:=(abs_le.mp ht).2
  have ht':0≤1+2* t:=by linarith
  have hi : √(1+2* t)≤1+ t- t^2/4:=by
    apply (Real.sqrt_le_iff).2
    constructor
    · nlinarith
    nlinarith [Z31 (sq_nonneg t) (sub_nonneg.mpr hr),sq_nonneg (t^2)]
  simp only [rootQ,map_smul,smul_apply,smul_eq_mul]
  rw [← Z14,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht',Real.sqrt_mul ht']
  exact Z1 hi (Real.sqrt_nonneg _)
lemma shell_apply {q X Y:E →L[ℝ] E →L[ℝ] ℝ}
    {L P:(E →L[ℝ] E →L[ℝ] ℝ) →ₗ[ℝ] ℝ} {Λ c A B:ℝ} {d:E}
    (hc:∀ H,(∀ u,0≤ H u u)→ H d d≤ q d d* L H)
    (hL:L q≤Λ)
    (hp:∀ H,(∀ u,0≤ H u u)→ L H≤ c* P H) (hP:c* P q≤ L q+1/8)
    (hX:L X=0) (hY:P Y=0) (hd:0< q d d) (hb:0≤ B)
    (ha:0< A) (he:8* B*Λ< A)
    (hs:∀ u,X u u- Y u u≤2* B* q u u)
    (ht:∀ u,-Y u u≤ A* q u u)
    (hr:X d d- Y d d≤(2* B- A)* q d d):False:=by
  have hh:=hp (Y+ A• q) (by
    intro u
    simp only [add_apply,smul_apply,smul_eq_mul]
    linarith [ht u])
  simp only [map_add,map_smul,smul_eq_mul,hY] at hh
  have hlow:L Y≤ A/8:=by nlinarith [Z0 hP ha.le]
  have hm:=hc ((2* B)• q+(-1:ℝ)• X+ Y) (by
    intro u
    simp only [add_apply,
      smul_apply,smul_eq_mul]
    linarith [hs u])
  rw [map_add,map_add,map_smul,map_smul,hX] at hm
  simp only [smul_eq_mul,add_apply,
     smul_apply] at hm
  have hh':A≤2* B* L q+ L Y:=by
    apply le_of_mul_le_mul_left _ hd
    nlinarith
  nlinarith [Z0 hL hb]
lemma shell_peak {w:E→ℝ} {x y p:E} {q:E →L[ℝ] E →L[ℝ] ℝ}
    {L P:(E →L[ℝ] E →L[ℝ] ℝ) →ₗ[ℝ] ℝ} {Λ c M B:ℝ}
    (hq:∀ u,‖u‖^2≤ q u u)
    (hc:∀ H,(∀ u,0≤ H u u)→ H (x-y) (x-y)≤ q (x-y) (x-y)* L H)
    (hL:L q≤Λ)
    (hp:∀ H,(∀ u,0≤ H u u)→ L H≤ c* P H) (hP:c* P q≤ L q+1/8)
    (hX:L (Z3 ℝ (Z3 ℝ w) x)=0) (hY:P (Z3 ℝ (Z3 ℝ w) y)=0)
    (hx:Z6 ℝ 2 w x) (hy:Z6 ℝ 2 w y)
    (hd:0< rootQ q (x-y)) (hb:0≤ B) (hm:0< M)
    (he:8* B*Λ*(2* rootQ q (x-y)^3)< M)
    (ht:IsLocalMax (fun z:E × E↦w z.1- w z.2 -
      M* rootQ q (z.1- z.2)- B* q (z.1-p) (z.1-p)) (x,y)):False:=by
  let d:=x-y
  let A:=M/(2* rootQ q d^3)
  have ha:0< A:=div_pos hm (by apply mul_pos (by norm_num); exact pow_pos hd _)
  have hA:A*(2* rootQ q d^3)= M:=div_mul_cancel₀ M (ne_of_gt
    (mul_pos (by norm_num) (pow_pos hd _)))
  have hD:0< q d d:=by rw [← rootQ_pow hq]; exact pow_pos hd _
  have hstep (u v:E):∀ᶠ t:ℝ in 𝓝 0,
      w (x+ t• u)- w (y+ t• v)- M* rootQ q (d+ t•(u-v)) -
        B* q (x-p+ t• u) (x-p+ t• u)≤ w x- w y- M* rootQ q d- B* q (x-p) (x-p):=by
    have hf:ContinuousAt (fun t:ℝ↦(x+ t• u,y+ t• v)) 0:=by fun_prop
    have h0:Z11 (fun t:ℝ↦(x+ t• u,y+ t• v)) (𝓝 0) (𝓝 (x,y)):=by
      simpa using hf.tendsto
    filter_upwards [h0.eventually ht] with t ht'
    have e:d+ t•(u-v)= x+ t• u-(y+ t• v):=by dsimp [d]; rw [smul_sub]; abel
    rwa [e,show x-p+ t• u= x+ t• u- p by abel]
  have hs (u:E) :
      Z3 ℝ (Z3 ℝ w) x u u- Z3 ℝ (Z3 ℝ w) y u u≤2* B* q u u:=by
    rw [Z14]
    apply shell_bound hx hy u u (B*(q (x-p) u+ q u (x-p))) (B* q u u)
    filter_upwards [hstep u u] with t ht'
    simp only [sub_self,smul_zero,add_zero,map_add,map_smul,add_apply,
      smul_apply,smul_eq_mul] at ht'
    linarith
  have hv (u:E) : -Z3 ℝ (Z3 ℝ w) y u u≤ A* q u u:=by
    have hh:=shell_bound hx hy 0 u (-(A/2)*(q d u+ q u d)) (A/2* q u u)
    have hres:=hh (by
      filter_upwards [hstep 0 u] with t ht'
      have hb':=Z0 (rootQ_tangent hq hd (d+ t•((0:E)-u)))
        (half_pos ha).le
      rw [← Z14,show A/2*(4* rootQ q (x-y)^3)= M by
        change A/2*(4* rootQ q d^3)= M
        linarith] at hb'
      simp only [smul_zero,add_zero] at ht'
      change M*(rootQ q (d+ t•((0:E)-u))- rootQ q d)≤ A/2 *
        (q (d+ t•((0:E)-u)) (d+ t•((0:E)-u))- q d d) at hb'
      simp only [map_add,map_smul,add_apply,smul_apply,map_sub,sub_apply,map_zero,
        zero_apply,smul_eq_mul] at hb'
      simp only [smul_zero,add_zero]
      linarith)
    simp only [map_zero] at hres
    linarith
  have hr:Z3 ℝ (Z3 ℝ w) x d d- Z3 ℝ (Z3 ℝ w) y d d ≤
      (2* B- A)* q d d:=by
    have hh:=shell_bound hx hy d (-d) (M* rootQ q d+ B*(q (x-p) d+ q d (x-p)))
      (B* q d d- M* rootQ q d/4)
    have hres:=hh (by
      filter_upwards [hstep d (-d),Metric.ball_mem_nhds (0:ℝ)
        (by norm_num:(0:ℝ)<1/4)] with t ht' htt
      rw [Metric.mem_ball,Real.dist_eq,sub_zero] at htt
      have hdir:=Z0 (rootQ_dir q d htt.le) hm.le
      rw [show d+ t•(d - -d)=(1+2* t)• d by
        rw [add_smul,one_smul,mul_smul,two_smul,sub_neg_eq_add,smul_add]] at ht'
      simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul] at ht'
      linarith)
    simp only [map_neg,neg_apply,neg_neg] at hres
    have eq:2* A* q d d= M* rootQ q d:=by
      rw [← rootQ_pow hq,← hA]
      ring
    linarith
  exact shell_apply hc hL hp hP hX hY hD hb ha
    ((lt_div_iff₀ (mul_pos (by norm_num) (pow_pos hd _))).mpr he) hs hv hr
def EllipticOn (q:E →L[ℝ] E →L[ℝ] ℝ) (Λ:ℝ) (K:Set E) (w:E→ℝ):Prop :=
  ∀ x∈ K,∀ y∈ K,∃ (L P:(E →L[ℝ] E →L[ℝ] ℝ) →ₗ[ℝ] ℝ) (c:ℝ),
    (∀ H,(∀ u,0≤ H u u)→ H (x-y) (x-y)≤ q (x-y) (x-y)* L H) ∧
    L q≤Λ∧(∀ H,(∀ u,0≤ H u u)→ L H≤ c* P H)∧ c* P q≤ L q+1/8 ∧
    L (Z3 ℝ (Z3 ℝ w) x)=0∧ P (Z3 ℝ (Z3 ℝ w) y)=0
lemma shell_parameters {μ s Λ α t:ℝ} (hμ:0<μ) (hs:0< s) (hl:1≤Λ)
    (ht:0≤ t) (ha:0≤α)
    (hle:256*Λ*μ/ s*α+16*μ/ s^4* t<2*μ) :
    t<(s^2/2)^2∧α^4<(s^2/2)^2 ∧
      8*(16*μ/ s^4)*Λ*(2*α^3)<256*Λ*μ/ s:=by
  have hh:0<Λ:=by linarith
  have ha':α< s/2:=by
    have he:256*Λ*μ/ s*α<2*μ :=
      lt_of_le_of_lt (Z32 (by positivity)) hle
    rw [div_mul_eq_mul_div,div_lt_iff₀ hs] at he
    have hmul:=Z1 hl (Z31 hμ.le ha)
    apply lt_of_mul_lt_mul_left _ hμ.le
    nlinarith [mul_pos hs hμ]
  constructor
  · have he:16*μ/ s^4* t<2*μ :=
      lt_of_le_of_lt (Z41 (by positivity)) hle
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at he
    apply lt_of_mul_lt_mul_left _ hμ.le
    nlinarith [mul_pos (pow_pos hs 4) hμ]
  constructor
  · nlinarith [pow_lt_pow_left₀ ha' ha (by decide:4≠0),pow_pos hs 4]
  have e:=pow_lt_pow_left₀ (show α< s by linarith) ha (by decide:3≠0)
  field_simp
  nlinarith
lemma shell_one [ProperSpace E] {w:E→ℝ} {p z:E} {q:E →L[ℝ] E →L[ℝ] ℝ}
    {Λ μ s:ℝ} (hq:∀ u,‖u‖^2≤ q u u)
    (hμ:0<μ) (hs:0< s) (hl:1≤Λ)
    (hw:∀ x∈ Z13 p (s^2),Z6 ℝ 2 w x)
    (he:EllipticOn q Λ (ball p (s^2)) w)
    (hb:∀ x∈ Z13 p (s^2),|w x| ≤ μ)
    (hz:z∈ Z13 p (s^2)) (hsmall:rootQ q (p-z)≤ s/(1024*Λ)) :
    w p- w z≤μ/4:=by
  let M:=256*Λ*μ/ s
  let B:=16*μ/ s^4
  let K:=Z13 p (s^2)
  have hk:IsCompact K:=Z28 _ _
  have hwc:Z29 w K:=fun x hx↦(hw x hx).continuousAt.continuousWithinAt
  let f:=fun a:E × E↦w a.1- w a.2- M* rootQ q (a.1- a.2) -
    B* q (a.1-p) (a.1-p)
  have hf:Z29 f (K ×ˢ K):=by
    have c₁:Z29 (fun a:E × E↦w a.1) (K ×ˢ K) :=
      hwc.comp continuous_fst.continuousOn (fun _ h↦h.1)
    have c₂:Z29 (fun a:E × E↦w a.2) (K ×ˢ K) :=
      hwc.comp continuous_snd.continuousOn (fun _ h↦h.2)
    exact ((c₁.sub c₂).sub (show Continuous (fun a:E × E↦M* rootQ q (a.1-a.2)) by
      unfold rootQ; fun_prop).continuousOn).sub
        (show Continuous (fun a:E × E↦B* q (a.1-p) (a.1-p)) by fun_prop).continuousOn
  have hpz:(p,z)∈ K ×ˢ K:=⟨mem_closedBall_self (sq_nonneg _),hz⟩
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hmax⟩:=(hk.prod hk).exists_isMaxOn ⟨_,hpz⟩ hf
  have hΛ:0<Λ:=by linarith
  have hm:0< M:=by dsimp [M]; positivity
  have hB:0≤ B:=by dsimp [B]; positivity
  have hx':0≤ q (x-p) (x-p):=(sq_nonneg _).trans (hq _)
  have ha:0≤ rootQ q (x-y):=Real.sqrt_nonneg _
  have hn:f (x,y)≤0:=by
    by_contra! hpos
    change 0< w x- w y- M* rootQ q (x-y)- B* q (x-p) (x-p) at hpos
    obtain ⟨ht,ha',hr⟩:=shell_parameters hμ hs hl hx' ha (by
      change M* rootQ q (x-y)+ B* q (x-p) (x-p)<2*μ
      linarith [(abs_le.mp (hb _ hx)).2,(abs_le.mp (hb _ hy)).1])
    rw [rootQ_pow hq] at ha'
    have hxp:dist x p< s^2/2:=by
      rw [Z5,← pow_lt_pow_iff_left₀ (Z8 _) (by positivity) (by decide:2≠0)]
      exact lt_of_le_of_lt (hq _) ht
    have hyx:dist y x< s^2/2:=by
      rw [dist_comm,Z5,← pow_lt_pow_iff_left₀ (Z8 _) (by positivity)
        (by decide:2≠0)]
      exact lt_of_le_of_lt (hq _) ha'
    have hxi:x∈ ball p (s^2):=mem_ball.mpr (by linarith [sq_pos_of_pos hs])
    have hyi:y∈ ball p (s^2):=mem_ball.mpr (by linarith [dist_triangle y x p])
    have hd:0< rootQ q (x-y):=by
      have hxy:x≠ y:=by
        intro e
        rw [e] at hpos ha hx'
        linarith [Z31 hm.le ha,Z31 hB hx']
      have hpd:=lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))) (hq (x-y))
      exact Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos hpd)
    obtain ⟨L,P,c,hc,hL,hlp,hp,hx0,hy0⟩:=he x hxi y hyi
    have mem:K ×ˢ K∈𝓝 (x,y):=prod_mem_nhds
      (closedBall_mem_nhds_of_mem hxi) (closedBall_mem_nhds_of_mem hyi)
    exact shell_peak hq hc hL hlp hp hx0 hy0 (hw _ hx) (hw _ hy) hd hB hm hr
      (hmax.isLocalMax mem)
  have hh:w p- w z≤ M* rootQ q (p-z):=by
    simpa [f,sub_nonpos] using (show f (p,z)≤0 from le_trans (hmax hpz) hn)
  apply (hh.trans (Z0 hsmall hm.le)).trans
  dsimp [M]
  apply le_of_eq
  field_simp
  ring
lemma shell_abs [ProperSpace E] {w:E→ℝ} {p z:E} {q:E →L[ℝ] E →L[ℝ] ℝ}
    {Λ μ s:ℝ} (hq:∀ u,‖u‖^2≤ q u u)
    (hμ:0<μ) (hs:0< s) (hl:1≤Λ)
    (hw:∀ x∈ Z13 p (s^2),Z6 ℝ 2 w x)
    (he:EllipticOn q Λ (ball p (s^2)) w)
    (hb:∀ x∈ Z13 p (s^2),|w x| ≤ μ)
    (hz:z∈ Z13 p (s^2)) (hsmall:rootQ q (p-z)≤ s/(1024*Λ)) :
    |w p- w z| ≤ μ/4:=by
  have hn:EllipticOn q Λ (ball p (s^2)) (-w):=by
    intro x hx y hy
    obtain ⟨L,P,c,hc,hL,hp,ht,hx0,hy0⟩:=he x hx y hy
    refine ⟨L,P,c,hc,hL,hp,ht,?_,?_⟩ <;>
      simp [show Z3 ℝ (-w) = -Z3 ℝ w from funext fun _↦fderiv_neg,
        fderiv_neg] <;> rw [← neg_one_smul ℝ,map_smul] <;> simp_all only [smul_zero]
  have hlo:=shell_one hq hμ hs hl (fun x hx↦(hw x hx).neg) hn
    (fun x hx↦by simpa using hb x hx) hz hsmall
  exact abs_sub_le_iff.mpr ⟨shell_one hq hμ hs hl hw he hb hz hsmall,by
    simpa [sub_eq_add_neg,add_comm] using hlo⟩

end
noncomputable def metricQ:Cn 2 →L[ℝ] Cn 2 →L[ℝ] ℝ :=
  let r (i:Fin 2):Cn 2 →L[ℝ] ℝ:=Complex.reCLM.comp (ContinuousLinearMap.proj i)
  let s (i:Fin 2):Cn 2 →L[ℝ] ℝ:=Complex.imCLM.comp (ContinuousLinearMap.proj i)
  (r 0).smulRight (r 0)+(s 0).smulRight (s 0)+(r 1).smulRight (r 1)+(s 1).smulRight (s 1)
lemma metricQ_eq (d:Cn 2):metricQ d d=‖d 0‖^2+‖d 1‖^2:=by
  simp [metricQ,Complex.sq_norm,Complex.normSq_apply]
  ring
lemma metricQ_bound (d:Cn 2):‖d‖^2≤ metricQ d d∧ metricQ d d≤2*‖d‖^2:=by
  rw [metricQ_eq]
  constructor
  · have hh:‖d‖ ≤ √(‖d 0‖^2+‖d 1‖^2):=by
      apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
      intro i
      apply Real.le_sqrt_of_sq_le
      fin_cases i <;> simp
    exact (Real.le_sqrt (Z8 _) (by positivity)).mp hh
  nlinarith [norm_le_pi_norm d 0,norm_le_pi_norm d 1,Z8 (d 0),Z8 (d 1)]
noncomputable def rawForm {n:ℕ} (H:Cn n →L[ℝ] Cn n →L[ℝ] ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  let x:=fun j↦(Pi.single j 1:Cn n)
  let y:=fun j↦(Pi.single j Complex.I:Cn n)
  Matrix.of fun i j ↦
    ((H (x i) (x j)+ H (y i) (y j):ℝ) +
      Complex.I*(H (x i) (y j)- H (y i) (x j):ℝ))/4
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/mo-363769.R1.lean#L331-L348 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/statements/mo-363769.lean
lemma raw_sesq {n:ℕ} (H:Cn n →L[ℝ] Cn n →L[ℝ] ℝ) (a b:Cn n) :
    (((H a b+ H (Complex.I• a) (Complex.I• b):ℝ):ℂ) +
        Complex.I*((H a (Complex.I• b) -
          H (Complex.I• a) b:ℝ):ℂ))/4 =
      ∑ i,∑ j,a i* rawForm H i j*(starRingEnd ℂ) (b j):=by
  obtain ⟨S,hS⟩:=exists_sesq (H)
  rw [← hS]
  have ha:a=∑ i,a i•(Pi.single i 1:Cn n):=by
    conv_lhs => rw [← Finset.univ_sum_single a]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Pi.single_smul]
    simp
  have hb:b=∑ i,b i•(Pi.single i 1:Cn n):=by
    conv_lhs => rw [← Finset.univ_sum_single b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Pi.single_smul]
    simp
  conv_lhs => rw [ha,hb]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,LinearMap.map_smulₛₗ,
    smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hS]
  simp only [I_smul_single,rawForm,Matrix.of_apply]
  ring
lemma raw_hermitian {n:ℕ} {H:Cn n →L[ℝ] Cn n →L[ℝ] ℝ}
    (hu:∀ a b,H a b= H b a) :
    (rawForm H).IsHermitian:=by
  ext i j
  simp only [rawForm,Matrix.conjTranspose_apply,Matrix.of_apply,RCLike.star_def,map_div₀,map_add,
    map_mul,Complex.conj_ofReal,Complex.conj_I]
  rw [hu (Pi.single j 1) (Pi.single i 1),
    hu (Pi.single j Complex.I) (Pi.single i Complex.I),
    hu (Pi.single j 1) (Pi.single i Complex.I),
    hu (Pi.single j Complex.I) (Pi.single i 1)]
  have:(starRingEnd ℂ) 4=4:=by
    simpa using Complex.conj_ofReal 4
  rw [this]
  push_cast
  ring
lemma raw_psd {n:ℕ} {H:Cn n →L[ℝ] Cn n →L[ℝ] ℝ}
    (hu:∀ a b,H a b= H b a)
    (h:∀ a:Cn n,0≤ H a a +
      H (Complex.I• a) (Complex.I• a)) :
    (rawForm H).PosSemidef:=by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (raw_hermitian hu) fun x => ?_
  have h1:=raw_sesq H (star x) (star x)
  have h2:star x ⬝ᵥ (rawForm H).mulVec x =
      ∑ i,∑ j,(star x) i* rawForm H i j*(starRingEnd ℂ) ((star x) j):=by
    simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Z14]
  rw [h2,← h1,hu (star x) (Complex.I• star x),sub_self]
  have:=h (star x)
  simp only [Complex.ofReal_zero,mul_zero,add_zero]
  have h4:(0:ℂ)≤((H (star x) (star x) +
      H (Complex.I• star x) (Complex.I• star x))/4:ℝ):=by
    exact_mod_cast div_nonneg this (by norm_num)
  simpa using h4
noncomputable def symPart (H:Cn 2 →L[ℝ] Cn 2 →L[ℝ] ℝ):Cn 2 →L[ℝ] Cn 2 →L[ℝ] ℝ :=
  (1/2:ℝ)•(H+ H.flip)
lemma symPart_diag (H:Cn 2 →L[ℝ] Cn 2 →L[ℝ] ℝ) (d:Cn 2) :
    symPart H d d= H d d:=by
  simp [symPart]
  ring
lemma symPart_flip (H:Cn 2 →L[ℝ] Cn 2 →L[ℝ] ℝ) (a b:Cn 2) :
    symPart H a b= symPart H b a:=by simp [symPart,add_comm]
lemma symPart_id {H:Cn 2 →L[ℝ] Cn 2 →L[ℝ] ℝ} (hh:∀ a b,H a b= H b a) :
    symPart H= H:=by
  ext a b
  simp [symPart,hh b a]
  ring
lemma sym_psd {H:Cn 2 →L[ℝ] Cn 2 →L[ℝ] ℝ} (hh:∀ a,0≤ H a a) :
    (rawForm (symPart H)).PosSemidef :=
  raw_psd (symPart_flip H) (fun a↦by 
    rw [symPart_diag,symPart_diag]
    exact add_nonneg (hh a) (hh _))
lemma raw_metric:rawForm (symPart metricQ)=(1/2:ℝ)•(1:Matrix (Fin 2) (Fin 2) ℂ):=by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rawForm,symPart,metricQ,Pi.single_apply,Complex.real_smul]
lemma raw_trace {H:Cn 2 →L[ℝ] Cn 2 →L[ℝ] ℝ} (hh:∀ a,0≤ H a a) (d:Cn 2) :
    H d d≤ metricQ d d*(4*(rawForm (symPart H)).trace.re):=by
  let e:Cn 2 := ![-(starRingEnd ℂ) (d 1),(starRingEnd ℂ) (d 0)]
  have e1 (u:Cn 2):=congrArg Complex.re (raw_sesq (symPart H) u u)
  have e2 (u:Cn 2):H u u+ H (Complex.I• u) (Complex.I• u) =
      4*(∑ i,∑ j,u i* rawForm (symPart H) i j*(starRingEnd ℂ) (u j)).re:=by
    have hl:=e1 u
    rw [← hl]
    simp only [symPart_diag,Complex.div_ofNat_re,Complex.add_re,Complex.ofReal_re,
      Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im]
    ring
  have eq (A:Matrix (Fin 2) (Fin 2) ℂ) :
      (∑ i,∑ j,d i* A i j*(starRingEnd ℂ) (d j)).re +
      (∑ i,∑ j,e i* A i j*(starRingEnd ℂ) (e j)).re= metricQ d d* A.trace.re:=by
    simp [Fin.sum_univ_two,e,Matrix.trace_fin_two,metricQ_eq,Complex.sq_norm,Complex.normSq_apply]
    ring
  linarith [e2 d,e2 e,eq (rawForm (symPart H)),hh e,hh (Complex.I• e),hh (Complex.I• d)]
noncomputable def polar (A:Matrix (Fin 2) (Fin 2) ℂ) :
    (Cn 2 →L[ℝ] Cn 2 →L[ℝ] ℝ) →ₗ[ℝ] ℝ where
  toFun H:=mixed A (rawForm (symPart H))
  map_add' H K:=by
    have he:rawForm (symPart (H+K))= rawForm (symPart H)+ rawForm (symPart K):=by
      ext i j
      simp only [rawForm,symPart,Matrix.of_apply,Matrix.add_apply,add_apply,
        smul_apply,ContinuousLinearMap.flip_apply,smul_eq_mul]
      push_cast
      ring
    rw [he,mixed,Matrix.mul_add,Matrix.trace_add,Complex.add_re]
    rfl
  map_smul' t H:=by
    have he:rawForm (symPart (t• H))= t• rawForm (symPart H):=by
      ext i j
      simp only [rawForm,symPart,Matrix.of_apply,Matrix.smul_apply,add_apply,
        smul_apply,ContinuousLinearMap.flip_apply,smul_eq_mul,Complex.real_smul]
      push_cast
      ring
    rw [he,mixed,Matrix.mul_smul,Matrix.trace_smul,Complex.smul_re]
    rfl
lemma polar_metric (A:Matrix (Fin 2) (Fin 2) ℂ) :
    polar A metricQ= A.trace.re/2:=by
  change mixed A (rawForm (symPart metricQ))= _
  rw [raw_metric]
  simp [mixed,Matrix.adjugate_fin_two,Matrix.trace_fin_two]
  ring
lemma mixed_sub (A B C:Matrix (Fin 2) (Fin 2) ℂ) (t:ℝ) :
    mixed (t• A- B) C= t* mixed A C- mixed B C:=by
  simp [mixed,Matrix.adjugate_fin_two,Matrix.trace_fin_two,
    Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  ring
lemma polar_cmp {A B:Matrix (Fin 2) (Fin 2) ℂ} {c:ℝ} (hc:(c• B- A).PosSemidef)
    (H:Cn 2 →L[ℝ] Cn 2 →L[ℝ] ℝ) (hh:∀ a,0≤ H a a) :
    polar A H≤ c* polar B H:=by
  have h:=mixed_nonneg hc (sym_psd hh)
  rw [mixed_sub] at h
  exact sub_nonneg.mp h
lemma polar_coerce {A:Matrix (Fin 2) (Fin 2) ℂ}
    (ha:(A-(4:ℝ)•(1:Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef)
    (d:Cn 2) (H:Cn 2 →L[ℝ] Cn 2 →L[ℝ] ℝ) (hh:∀ a,0≤ H a a) :
    H d d≤ metricQ d d* polar A H:=by
  refine (raw_trace hh d).trans (Z0 ?_
    ((sq_nonneg _).trans (metricQ_bound d).1))
  have he (V:Matrix (Fin 2) (Fin 2) ℂ):mixed ((4:ℝ)•(1:Matrix (Fin 2) (Fin 2) ℂ)) V =
      4* V.trace.re:=by
    simp [mixed,Matrix.adjugate_fin_two,Matrix.trace_fin_two,
      Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    ring
  have hr:=polar_cmp (c:=1) (B:=A) (by rw [one_smul]; exact ha) H hh
  rw [one_mul] at hr
  rw [← he]
  exact hr
lemma polar_diff {U:Set (Cn 2)} {u v:Cn 2→ℝ} {x:Cn 2} (ho:IsOpen U)
    (hu:ContDiffOn ℝ 2 u U) (hv:ContDiffOn ℝ 2 v U) (hx:x∈ U)
    (he:(levi u x).det=(levi v x).det) (t:ℝ) :
    polar (t•(levi u x+ levi v x)) (Z3 ℝ (Z3 ℝ (u-v)) x)=0:=by
  let A:=levi u x+ levi v x
  have hm:mixed A (levi (u-v) x)=0:=by
    have hz:=mixed_identity (levi v x) (levi u x) 0
    rw [add_comm,zero_smul,sub_zero,zero_mul,sub_zero,he,sub_self,mul_zero] at hz
    have hl:=levi_combo ho hu hv (-1:ℝ) hx
    simp only [neg_smul,one_smul,← sub_eq_add_neg] at hl
    change levi (u-v) x= _ at hl
    rw [hl]
    exact hz
  change mixed (t• A) (rawForm (symPart _))= _
  rw [symPart_id (hess_symm (u:=u-v) ((hu.sub hv).contDiffAt (ho.mem_nhds hx)))]
  change mixed (t• A) (levi (u-v) x)= _
  have hh:mixed 0 (levi (u-v) x)=0:=by
    simp [mixed]
  simpa only [sub_zero,hm,hh,mul_zero] using mixed_sub A 0 (levi (u-v) x) t
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/proofs/oeis-a006702.lean#L1136-L1141 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/statements/oeis-a006702.lean
private lemma cayley_hamilton_two (T:Matrix (Fin 2) (Fin 2) ℂ) :
    T* T=(T.trace)• T-(T.det)•(1:Matrix (Fin 2) (Fin 2) ℂ):=by
  ext i j
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Matrix.trace,Matrix.diag_apply,Matrix.det_fin_two,Fin.sum_univ_two,Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring
lemma lower_order {A:Matrix (Fin 2) (Fin 2) ℂ} (ha:A.PosSemidef)
    {δ D t:ℝ} (hd:δ≤ A.det.re) (ht:A.trace.re≤ D) (hδ:0<δ)
    (he:t*δ=4* D) :
    (t• A-(4:ℝ)•(1:Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef:=by
  let I₂:Matrix (Fin 2) (Fin 2) ℂ:=1
  have eq:A^2= A.trace.re• A- A.det.re• I₂:=by
    have htr:(A.trace.re:ℂ)= A.trace :=
      Complex.ext rfl (Complex.nonneg_iff.mp ha.trace_nonneg).2
    have hde:(A.det.re:ℂ)= A.det:=Complex.ext rfl (Complex.nonneg_iff.mp ha.det_nonneg).2
    rw [sq,cayley_hamilton_two]
    ext i j
    simp only [Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul,htr,hde,smul_eq_mul]
    rfl
  have hp:=((ha.pow 2).add (ha.smul (sub_nonneg.mpr ht))).add
    ((Matrix.PosSemidef.one (n:=Fin 2) (R:=ℂ)).smul (sub_nonneg.mpr hd))
  have hh:(D• A-δ• I₂).PosSemidef:=by
    rw [eq,sub_smul,sub_smul] at hp
    convert hp using 1
    dsimp [I₂]
    abel
  have heq:t• A-(4:ℝ)• I₂=(4/δ)•(D• A-δ• I₂):=by
    rw [smul_sub,smul_smul,smul_smul,show 4/δ* D= t by
      rw [div_mul_eq_mul_div,div_eq_iff hδ.ne']; exact he.symm,div_mul_cancel₀ _ hδ.ne']
  rw [show (1:Matrix (Fin 2) (Fin 2) ℂ)= I₂ by rfl,heq]
  exact hh.smul (by positivity)
lemma raw_upper {H:Cn 2 →L[ℝ] Cn 2 →L[ℝ] ℝ} (hs:∀ a b,H a b= H b a)
    {ε:ℝ} (he:‖H‖≤ε) :
    ((ε/2)•(1:Matrix (Fin 2) (Fin 2) ℂ)- rawForm H).PosSemidef:=by
  have hh (u:Cn 2):0≤(ε• symPart metricQ- H) u u:=by
    simp only [sub_apply,smul_apply,smul_eq_mul,symPart_diag]
    have hb:=(H.le_opNorm₂ u u)
    rw [Real.norm_eq_abs] at hb
    have hl:=Z1 he (sq_nonneg ‖u‖)
    have hm:=Z0 (metricQ_bound u).1 ((Z8 H).trans he)
    nlinarith [le_abs_self (H u u)]
  have hsym (u v):(ε• symPart metricQ- H) u v=(ε• symPart metricQ- H) v u:=by
    simp only [sub_apply,smul_apply,hs u v,symPart_flip metricQ u v]
  have ee:rawForm (ε• symPart metricQ- H) =
      ε• rawForm (symPart metricQ)- rawForm H:=by
    ext i j
    simp only [rawForm,Matrix.of_apply,Matrix.smul_apply,Matrix.sub_apply,sub_apply,smul_apply,
      smul_eq_mul,Complex.real_smul]
    push_cast
    ring
  have hp:=raw_psd hsym (fun a↦add_nonneg (hh a) (hh _))
  rwa [ee,raw_metric,smul_smul,mul_one_div] at hp
lemma upper_trace {A:Matrix (Fin 2) (Fin 2) ℂ} {ε:ℝ}
    (h:((ε/2)•(1:Matrix (Fin 2) (Fin 2) ℂ)- A).PosSemidef) :
    A.trace.re≤ε:=by
  have ht:=(Complex.nonneg_iff.mp h.trace_nonneg).1
  rw [Matrix.trace_sub,Matrix.trace_smul,Complex.sub_re,Complex.smul_re] at ht
  norm_num [Matrix.trace_fin_two] at ht ⊢
  exact ht
def Data (B:Set (Cn 2)) (N:ℕ) (a:Cn 2→ℝ):Prop :=
  Z4 ℝ ∞ a∧(∀ z,0≤ a z)∧(∀ z∉ B,a z=0)∧(∃ z∈ B,0< a z) ∧
    ∀ k:ℕ,k≤ N→∀ z,‖Z10 ℝ k a z‖≤(1/2:ℝ)^ N
def Trial (W:Set (Matrix (Fin 2) (Fin 2) ℂ)) (B:Set (Cn 2))
    (N:ℕ) (a u:Cn 2→ℝ):Prop :=
  ContDiffOn ℝ ∞ u B ∧
    ∀ z∈ B,(levi u z).PosSemidef∧(levi u z).det=(a z:ℂ)∧ levi u z∈ W ∧
      ∑ k∈ Finset.range 9,‖Z10 ℝ k u z‖≤(N:ℝ)
def BoundedTrial (W:Set (Matrix (Fin 2) (Fin 2) ℂ)) (B K:Set (Cn 2))
    (N m n:ℕ) (a u:Cn 2→ℝ):Prop :=
  Trial W B N a u∧∀ z∈ K,∑ k∈ Finset.range (m+1),‖Z10 ℝ k u z‖≤(n:ℝ)
def InWindow (W:Set (Matrix (Fin 2) (Fin 2) ℂ)) (B K:Set (Cn 2))
    (m n:ℕ) (u:Cn 2→ℝ):Prop :=
  ContDiffOn ℝ ∞ u B∧(∀ z∈ B,(levi u z).PosSemidef∧ levi u z∈ W) ∧
    ∀ z∈ K,∑ k∈ Finset.range (m+1),‖Z10 ℝ k u z‖≤(n:ℝ)
def Paired (Z:Set (Cn 2)) (a b u v:Cn 2→ℝ):Prop :=
  ∀ z∈ Z,mixed (levi u z+ levi v z) (levi u z- levi v z)=2*(a z- b z)
lemma to_window {W:Set (Matrix (Fin 2) (Fin 2) ℂ)} {B K:Set (Cn 2)}
    {N m n:ℕ} {a u:Cn 2→ℝ} (h:BoundedTrial W B K N m n a u) :
    InWindow W B K m n u :=
  ⟨h.1.1,fun z hz↦⟨(h.1.2 z hz).1,(h.1.2 z hz).2.2.1⟩,h.2⟩
lemma paired_trials {W:Set (Matrix (Fin 2) (Fin 2) ℂ)} {B Z:Set (Cn 2)}
    {N:ℕ} {a b u v:Cn 2→ℝ} (hz:Z⊆ B)
    (hu:Trial W B N a u) (hv:Trial W B N b v):Paired Z a b u v:=by
  intro z h
  have he:=mixed_identity (levi v z) (levi u z) 0
  rw [add_comm,zero_smul,sub_zero,zero_mul,sub_zero,
    (hu.2 z (hz h)).2.1,(hv.2 z (hz h)).2.1] at he
  exact he
lemma close_trials {W:Set (Matrix (Fin 2) (Fin 2) ℂ)} {B Z S:Set (Cn 2)}
    {N:ℕ} {a b u v:Cn 2→ℝ} {δ R M:ℝ} (ho:IsOpen B)
    (hk:IsCompact Z) (hz:Z⊆ B) (hr:∀ z∈ Z,quad z≤ R)
    (hs:∀ z∈ Z,z∉ interior Z→ z∈ S)
    (hu:Trial W B N a u) (hv:Trial W B N b v)
    (hδ:0≤δ) (ha:∀ z∈ Z,∀ A∈ W,2 * |b z- a z| < δ* A.trace.re)
    (hb:∀ z∈ S,|u z- v z| ≤ M) :
    ∀ z∈ Z,|u z- v z| ≤ M+δ* R:=by
  have le:(2:ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top:(2:ℕ∞) ≤ ⊤)
  refine compare_det ho hk hz (hu.1.of_le le) (hv.1.of_le le) hδ hr
    (fun z h hi↦hb z (hs z h hi)) ?_ ?_
  · exact fun z h↦⟨(hu.2 z (hz (interior_subset h))).1,(hv.2 z (hz (interior_subset h))).1⟩
  intro z h
  have hm:=interior_subset h
  obtain ⟨_,eu,wu,_⟩:=hu.2 z (hz hm)
  obtain ⟨_,ev,wv,_⟩:=hv.2 z (hz hm)
  rw [ev,eu,Complex.ofReal_re,Complex.ofReal_re]
  linarith [ha z hm _ wu,ha z hm _ wv]
lemma trial_hess {W:Set (Matrix (Fin 2) (Fin 2) ℂ)} {B:Set (Cn 2)} {N:ℕ}
    {u a:Cn 2→ℝ} (ho:IsOpen B) (hu:Trial W B N a u) {x} (hx:x∈ B) :
    Z6 ℝ 2 u x∧‖Z3 ℝ (Z3 ℝ u) x‖≤(N:ℝ)+1 ∧
      DifferentiableAt ℝ (Z3 ℝ (Z3 ℝ u)) x ∧
      ‖Z10 ℝ 1 (Z3 ℝ (Z3 ℝ u)) x‖≤(N:ℝ)+1:=by
  have hb (k:ℕ) (hk:k<9):‖Z10 ℝ k u x‖≤(N:ℝ)+1:=by
    apply (Finset.single_le_sum (s:=Finset.range 9)
      (f:=fun j↦‖Z10 ℝ j u x‖) (fun _ _↦Z8 _)
      (Finset.mem_range.mpr hk)).trans
    exact (hu.2 x hx).2.2.2.trans (by linarith)
  have hh:=hu.1.contDiffAt (ho.mem_nhds hx)
  refine ⟨hh.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)),?_,?_,?_⟩
  · rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact hb 2 (by decide)
  · exact ((hh.fderiv_right (m := ∞) (by simp)).fderiv_right (m:=1)
      (WithTop.coe_le_coe.mpr (show (1+1:ℕ∞) ≤ ⊤ from le_top))).differentiableAt (by norm_num)
  rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
  exact hb 3 (by decide)
lemma raw_gap {u:Cn 2→ℝ} {x y:Cn 2} (hx:Z6 ℝ 2 u x)
    (hy:Z6 ℝ 2 u y) {ε:ℝ}
    (he:‖Z3 ℝ (Z3 ℝ u) x- Z3 ℝ (Z3 ℝ u) y‖≤ε) :
    ((ε/2)•(1:Matrix (Fin 2) (Fin 2) ℂ)-(levi u x- levi u y)).PosSemidef:=by
  have hh:=raw_upper (H:=Z3 ℝ (Z3 ℝ u) x- Z3 ℝ (Z3 ℝ u) y) (by
    intro v w
    simp only [sub_apply,hess_symm hx v w,hess_symm hy v w]) he
  have h:rawForm (Z3 ℝ (Z3 ℝ u) x- Z3 ℝ (Z3 ℝ u) y)= levi u x- levi u y:=by
    ext i j
    simp only [rawForm,levi,sub_apply,Matrix.of_apply,Matrix.sub_apply]
    push_cast
    ring
  rwa [h] at hh
lemma trial_symbol {W:Set (Matrix (Fin 2) (Fin 2) ℂ)} {B:Set (Cn 2)} {N:ℕ}
    {u a:Cn 2→ℝ} (ho:IsOpen B) (hu:Trial W B N a u) {p:Cn 2} {s t δ:ℝ}
    (sub:ball p (s^2)⊆ B) (ha:∀ x∈ ball p (s^2),δ≤ a x)
    (hδ:0<δ) (ht:0< t) (he:t*δ=4*((N:ℝ)+1))
    (x) (hx:x∈ ball p (s^2)) :
    let A:=fun y↦t• levi u y
    (A x-(4:ℝ)•(1:Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef ∧
    (A x).trace.re≤ t*((N:ℝ)+1) ∧
    ∀ y∈ ball p (s^2),((t*((N:ℝ)+1)* s^2)•(1:Matrix (Fin 2) (Fin 2) ℂ) -
      (A x- A y)).PosSemidef:=by
  have hx':=trial_hess ho hu (sub hx)
  have htr:(levi u x).trace.re≤(N:ℝ)+1 :=
    upper_trace (raw_upper (hess_symm hx'.1) hx'.2.1)
  obtain ⟨hp,hd,_,_⟩:=hu.2 x (sub hx)
  refine ⟨lower_order hp (by rw [hd,Complex.ofReal_re]; exact ha x hx) htr hδ he,?_,?_⟩
  · dsimp
    rw [Matrix.trace_smul,Complex.smul_re]
    exact Z0 htr ht.le
  intro y hy
  have hnorm:‖Z3 ℝ (Z3 ℝ u) x- Z3 ℝ (Z3 ℝ u) y‖ ≤
      2*((N:ℝ)+1)* s^2:=by
    apply (Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ) (f:=Z3 ℝ (Z3 ℝ u))
      (fun z hz↦(trial_hess ho hu (sub hz)).2.2.1)
      (fun z hz↦by
        rw [← norm_iteratedFDeriv_one]
        exact (trial_hess ho hu (sub hz)).2.2.2) (convex_ball p _) hy hx).trans
    rw [← Z5]
    have hxy:dist x y≤2* s^2:=by
      linarith [dist_triangle_right x y p,mem_ball.mp hx,mem_ball.mp hy]
    nlinarith [Z0 hxy (show 0≤(N:ℝ)+1 by positivity)]
  have hr:=(raw_gap hx'.1 (trial_hess ho hu (sub hy)).1 hnorm).smul ht.le
  rwa [smul_sub,smul_smul,smul_sub,show t*(2*((N:ℝ)+1)* s^2/2) =
    t*((N:ℝ)+1)* s^2 by ring] at hr
lemma trial_elliptic {W:Set (Matrix (Fin 2) (Fin 2) ℂ)} {B:Set (Cn 2)} {N:ℕ}
    {u v a b:Cn 2→ℝ} (ho:IsOpen B) (hu:Trial W B N a u) (hv:Trial W B N b v)
    {p:Cn 2} {s t δ Λ:ℝ} (sub:ball p (s^2)⊆ B)
    (ha:∀ x∈ ball p (s^2),δ≤ a x) (hab:∀ x∈ ball p (s^2),a x= b x)
    (hδ:0<δ) (ht:0< t) (he:t*δ=4*((N:ℝ)+1))
    (hΛ:t*((N:ℝ)+1)≤Λ)
    (hsmall:t*((N:ℝ)+1)* s^2*(Λ+4)≤1/4) :
    EllipticOn metricQ Λ (ball p (s^2)) (u-v):=by
  let I₂:Matrix (Fin 2) (Fin 2) ℂ:=1
  let k:=t*((N:ℝ)+1)* s^2
  have hk:0≤ k:=by dsimp [k]; positivity
  let A:=fun x↦t•(levi u x+ levi v x)
  have co (x) (hx:x∈ ball p (s^2)) :
      (A x-(4:ℝ)• I₂).PosSemidef∧(A x).trace.re≤2*Λ ∧
      polar (A x) (Z3 ℝ (Z3 ℝ (u-v)) x)=0 ∧
      ∀ y∈ ball p (s^2),((2*k)• I₂-(A x- A y)).PosSemidef:=by
    have hh:=trial_symbol ho hu sub ha hδ ht he x hx
    have hj:=trial_symbol ho hv sub (fun z hz↦(hab z hz) ▸ ha z hz) hδ ht he x hx
    have le:(2:ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top:(2:ℕ∞) ≤ ⊤)
    refine ⟨?_,?_,polar_diff ho (hu.1.of_le le) (hv.1.of_le le) (sub hx) ?_ t,?_⟩
    · have h:=hh.1.add (((hv.2 x (sub hx)).1).smul ht.le)
      dsimp [A,I₂]
      rw [smul_add,add_sub_right_comm]
      exact h
    · dsimp [A]
      rw [smul_add,Matrix.trace_add,Complex.add_re]
      linarith only [hh.2.1,hj.2.1,hΛ]
    · rw [(hu.2 x (sub hx)).2.1,(hv.2 x (sub hx)).2.1,hab x hx]
    intro y hy
    have h:=(hh.2.2 y hy).add (hj.2.2 y hy)
    convert h using 1
    dsimp only [A,k,I₂]
    rw [mul_smul,two_smul,smul_add,smul_add]
    abel
  intro x hx y hy
  obtain ⟨hxl,hxt,hx0,hxy⟩:=co x hx
  obtain ⟨hyl,hyt,hy0,hyx⟩:=co y hy
  have hp:((k/2+1)• A y- A x).PosSemidef:=by
    have h:=(hyl.smul (div_nonneg hk (by norm_num:(0:ℝ)≤2))).add (hxy y hy)
    convert h using 1
    rw [add_smul,one_smul,smul_sub,smul_smul _ (4:ℝ),show k/2*4=2*k by ring]
    abel
  refine ⟨polar (A x),polar (A y),k/2+1,polar_coerce hxl _,?_,polar_cmp hp,
    ?_,hx0,hy0⟩
  · rw [polar_metric]; linarith
  have hclose:=(Complex.nonneg_iff.mp (hyx x hx).trace_nonneg).1
  simp only [I₂,Matrix.trace_sub,Matrix.trace_smul,Complex.sub_re,Complex.smul_re,
    smul_eq_mul] at hclose
  have heq:(1:Matrix (Fin 2) (Fin 2) ℂ).trace.re=2:=by norm_num [Matrix.trace_fin_two]
  rw [heq] at hclose
  rw [polar_metric,polar_metric]
  change k*(Λ+4)≤1/4 at hsmall
  nlinarith only [hsmall,hclose,Z0 hyt hk]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/proofs/mo-299381.lean#L102-L109 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/statements/mo-299381.lean
private lemma exponentialDecay (C lam:ℝ) (hl:0< lam) :
    Z11 (fun t:ℝ => C* Real.exp (-lam* t)) atTop (𝓝 0):=by
  have hmul:Z11 (fun t:ℝ => lam* t) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hl).2 tendsto_id
  have hneg:Z11 (fun t:ℝ => -lam* t) atTop atBot:=by
    simp only [neg_mul]
    exact tendsto_neg_atTop_atBot.comp hmul
  simpa only [mul_zero,Function.comp_apply] using (Real.tendsto_exp_atBot.comp hneg).const_mul C
lemma scalar_peak {x:ℝ} {g f:ℝ→ℝ} (hg:Z6 ℝ 2 g x)
    (hf:Z6 ℝ 2 f x) (h:IsLocalMax (fun t↦g t- f t) x) :
    Z34 2 g x≤ Z34 2 f x:=by
  have hh:Z11 (fun t:ℝ↦x+ t) (𝓝 0) (𝓝 x):=by
    simpa using (show ContinuousAt (fun t:ℝ↦x+t) 0 by fun_prop).tendsto
  have he:IsLocalMax (fun t:ℝ↦g (x+t)- f (x+t)) 0:=by
    filter_upwards [hh.eventually h] with t ht
    rw [add_zero]
    exact ht
  have h₂:Z6 ℝ 2 (fun t:ℝ↦g (x+t)- f (x+t)) 0:=by
    exact (show Z6 ℝ 2 (fun t↦g t- f t) (x+0) by
      simpa using hg.sub hf).comp 0 (by fun_prop:Z6 ℝ 2 (fun t↦x+t) 0)
  have ht:=MO187548Proof.iteratedDeriv_two_nonpos_of_isLocalMax h₂ he
  rw [show (fun t↦g (x+t)- f (x+t))=(fun t↦(g-f) (x+t)) from rfl,
    iteratedDeriv_comp_const_add] at ht
  change Z34 2 (g-f) (x+0)≤0 at ht
  rw [add_zero,iteratedDeriv_sub (by simpa using hg)
      (by simpa using hf)] at ht
  exact sub_nonpos.mp ht
noncomputable def stripWave (a k c x y:ℝ):=c* Real.cos (a*x)* Real.exp (k*y)
lemma strip_lap (a k c x y:ℝ) :
    Z34 2 (fun t↦stripWave a k c t y) x+ Z34 2 (stripWave a k c x) y =
      (k^2- a^2)* stripWave a k c x y:=by
  have hc:Z34 2 Real.cos = -Real.cos:=by
    rw [MO187548Proof.iteratedDeriv_two_eq_deriv_deriv,
      show deriv Real.cos = -Real.sin from funext fun _↦Real.deriv_cos]
    funext t
    simp [Real.deriv_sin]
  have he:Z34 2 Real.exp= Real.exp:=by
    rw [MO187548Proof.iteratedDeriv_two_eq_deriv_deriv,Real.deriv_exp,Real.deriv_exp]
  rw [show (fun t↦stripWave a k c t y) =
      (fun t↦(c* Real.exp (k*y))* Real.cos (a*t)) from funext fun t↦by unfold stripWave; ring]
  unfold stripWave
  rw [Z37 _ (by fun_prop),Z37 _ (by fun_prop),
    iteratedDeriv_comp_const_mul (by fun_prop),iteratedDeriv_comp_const_mul (by fun_prop),hc,he]
  simp only [Pi.neg_apply]
  ring
def ShellData (S:ℕ→ Set (Cn 2)) (μ:ℕ→ℝ) (L:ℕ) (r:ℝ)
    (N:ℕ) (a b:Cn 2→ℝ):Prop :=
  2*(N:ℝ)≤μ 0∧∃ s t δ Λ:ℝ,
    0< s∧0<δ∧0< t∧1≤Λ∧ t*δ=4*((N:ℝ)+1) ∧
    t*((N:ℝ)+1)≤Λ∧ t*((N:ℝ)+1)* s^2*(Λ+4)≤1/4 ∧
    r≤ s^2∧2*r^2≤(s/(1024*Λ))^4 ∧
    ∀ l< L,∀ p∈ S (l+1),Z13 p (s^2)⊆ S l ∧
      ∀ x∈ ball p (s^2),δ≤ a x∧ a x= b x
lemma trial_shell {W:Set (Matrix (Fin 2) (Fin 2) ℂ)} {B:Set (Cn 2)} {N:ℕ}
    {u v a b:Cn 2→ℝ} (ho:IsOpen B) (hu:Trial W B N a u) (hv:Trial W B N b v)
    {S:ℕ→ Set (Cn 2)} {μ:ℕ→ℝ} {L:ℕ} {r:ℝ} (hμ:∀ l,0<μ l)
    (hsb:∀ l≤ L,S l⊆ B) (hd:ShellData S μ L r N a b) :
    Shell S μ L r u v:=by
  obtain ⟨hm,s,t,δ,Λ,hs,hδ,ht,hl,he,hΛ,hk,hr,hr',layers⟩:=hd
  constructor
  · intro z hz
    have hb {u a:Cn 2→ℝ} (hu:Trial W B N a u) : |u z| ≤ N:=by
      have h:=(Finset.single_le_sum (s:=Finset.range 9)
        (f:=fun j↦‖Z10 ℝ j u z‖) (fun _ _↦Z8 _)
        (show 0∈ Finset.range 9 by decide)).trans (hu.2 z (hsb 0 (Nat.zero_le L) hz)).2.2.2
      simpa [Real.norm_eq_abs] using h
    linarith [abs_sub (u z) (v z),hb hu,hb hv]
  intro l hlt hprev p hp z hz
  obtain ⟨sub,heq⟩:=layers l hlt p hp
  have subB:=sub.trans (hsb l hlt.le)
  have hell:=trial_elliptic ho hu hv (ball_subset_closedBall.trans subB)
    (fun x hx↦(heq x hx).1) (fun x hx↦(heq x hx).2) hδ ht he hΛ hk
  have hz':z∈ Z13 p (s^2):=by
    rw [Z17,dist_eq_norm']
    exact hz.trans hr
  have hrt:rootQ metricQ (p-z)≤ s/(1024*Λ):=by
    have hpΛ:0<Λ:=by linarith
    apply (pow_le_pow_iff_left₀ (show 0≤ rootQ metricQ (p-z) from Real.sqrt_nonneg _)
      (by positivity) (by decide:4≠0)).mp
    rw [rootQ_pow (fun d↦(metricQ_bound d).1)]
    exact (metricQ_bound _).2.trans ((Z0
      (Z39 (Z8 _) hz 2) (by norm_num)).trans hr')
  exact shell_abs (fun d↦(metricQ_bound d).1) (hμ l) hs hl
    (fun x hx↦(trial_hess ho hu (subB hx)).1.sub (trial_hess ho hv (subB hx)).1)
    hell (fun x hx↦hprev x (sub hx)) hz' hrt
def PulseModel (W:Set (Matrix (Fin 2) (Fin 2) ℂ)) (B:Set (Cn 2)) (N:ℕ):Prop :=
  ∃ (K:Set (Cn 2)) (m:ℕ),IsCompact K∧ K⊆ B ∧
  ∃ (Z:Set (Cn 2)) (T:ℝ),IsCompact Z∧ Z⊆ K∧(∀ z∈ Z,quad z≤ T) ∧
  ∀ (C:ℝ) (p:ℕ),0≤ C →
    ∃ (D:ℕ→ℕ) (s t:∀ n,Finset (Fin (D n)→ℤ)) (a:(∀ n,↥(s n))→ Cn 2→ℝ),
    (∀ n,(s n).Nonempty)∧(∀ x,Data B N (a x)) ∧
    ∀ n,∃ (L J:ℕ) (r δ:ℝ) (S:ℕ→ Set (Cn 2)) (μ:ℕ→ℝ),
      0< r∧ r≤1∧(∀ l≤ L,S l⊆ K)∧(∀ l,S (l+1)⊆ S l) ∧
      (∀ l,0<μ l)∧(∀ l,μ l/2≤μ (l+1)) ∧
      16^(L * ⌈C/ r^ p⌉₊)*(t n).card<(s n).card* J ∧
      (∀ z∈ Z,z∉ interior Z→ z∈ S L)∧0≤δ ∧
      (∀ x y,(∀ k< n,y k= x k) →
        ∀ z∈ Z,∀ A∈ W,2 * |a x z- a y z| < δ* A.trace.re) ∧
      (∀ x y,(∀ k< n,y k= x k)→ ShellData S μ L r N (a y) (a x)) ∧
      let R:=fun x u↦BoundedTrial W B K N m n (a x) u
      ∀ x u,R x u →
        ∃ d:Fin J→ Fin (D n)→ℤ,(∀ b : ↥(s n),∀ j,b.val+ d j∈ t n) ∧
          ∀ y z v w,InWindow W B K m n v→ InWindow W B K m n w →
            (∀ k< n,y k= x k)→(∀ k< n,z k= x k) →
            (∀ q∈ S L,|v q- u q| ≤ μ L)→(∀ q∈ S L,|w q- u q| ≤ μ L) →
            (∀ q∈ Z,|v q- u q| ≤ μ L+δ* T)→(∀ q∈ Z,|w q- u q| ≤ μ L+δ* T) →
            Paired Z (a y) (a z) v w →
            ∀ i j,i≠ j→(y n).val+ d i≠(z n).val+ d j
lemma model_forbids {W:Set (Matrix (Fin 2) (Fin 2) ℂ)} {B:Set (Cn 2)}
    {N:ℕ} (ho:IsOpen B) (h:PulseModel W B N) :
    ∃ a,Data B N a ∧ ¬ ∃ u,Trial W B N a u:=by
  classical
  obtain ⟨K,m,hK,sub,Z,T,hZ,hzk,ht,grids⟩:=h
  obtain ⟨C,p,hc,encoder⟩:=encode hK.isBounded
  obtain ⟨D,s,t,a,hs,ha,spec⟩:=grids C p hc
  choose L J r δ S μ hr hr' hsub hn hμ step sz bd hδ distA layers sep using spec
  choose d code card enc using fun n ↦
    encoder (L n) (r n) (hr n) (hr' n) (S n) (hsub n) (hn n) (μ n) (hμ n) (step n)
  let P:=fun n x u↦BoundedTrial W B K N m n (a x) u
  have ex:∃ x,∀ n u,¬ P n x u:=by
    refine select_branch s t hs (fun n↦Fin (d n)) (fun n↦Fin (J n)) ?_ P code ?_
    · intro n
      simp only [Fintype.card_fin]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (card n)) (sz n)
    intro n x u hu
    obtain ⟨g,hg,hsep⟩:=sep n x u hu
    refine ⟨g,hg,?_⟩
    intro y z v w hv hw hy hz ev ew
    have sl (l) (hl:l≤ L n):=(hsub n l hl).trans sub
    have ev':=enc n v u ev (trial_shell ho hv.1 hu.1 (hμ n) sl (layers n x y hy))
    have ew':=enc n w u ew (trial_shell ho hw.1 hu.1 (hμ n) sl (layers n x z hz))
    have hzB:=hzk.trans sub
    exact hsep y z v w (to_window hv) (to_window hw) hy hz ev' ew'
      (close_trials ho hZ hzB ht (bd n) hv.1 hu.1 (hδ n) (distA n x y hy) ev')
      (close_trials ho hZ hzB ht (bd n) hw.1 hu.1 (hδ n) (distA n x z hz) ew')
      (paired_trials hzB hv.1 hw.1)
  obtain ⟨x,hx⟩:=ex
  refine ⟨a x,ha x,?_⟩
  rintro ⟨u,hu⟩
  have c:Z29 (fun z↦∑ k∈ Finset.range (m+1),‖Z10 ℝ k u z‖) K:=by
    apply continuousOn_finsetSum
    intro k _ z hz
    exact ((hu.1.contDiffAt (ho.mem_nhds (sub hz))).continuousAt_iteratedFDeriv (k:=k)
      (WithTop.coe_le_coe.mpr (show (k:ℕ∞) ≤ ⊤ from le_top))).norm.continuousWithinAt
  obtain ⟨M,hM⟩:=hK.bddAbove_image c
  obtain ⟨n,hn⟩:=exists_nat_gt M
  exact hx n u ⟨hu,fun z hz↦(hM (mem_image_of_mem _ hz)).trans hn.le⟩
def LocalPulse:Prop :=
  ∀ A:Matrix (Fin 2) (Fin 2) ℂ,A.PosSemidef→ A.det=0→ A≠0 →
    ∃ W:Set (Matrix (Fin 2) (Fin 2) ℂ),IsOpen W∧ A∈ W ∧
      ∀ (N:ℕ) (B:Set (Cn 2)),IsOpen B→ B.Nonempty→ PulseModel W B N
lemma obstruction (pulse:LocalPulse):H3:=by
  classical
  let E:={A:Matrix (Fin 2) (Fin 2) ℂ | A.PosSemidef∧ A.det=0∧ A≠0}
  have ne:E.Nonempty:=by
    let d:Fin 2→ℂ := ![1,0]
    refine ⟨Matrix.diagonal d,Matrix.PosSemidef.diagonal ?_,?_,?_⟩
    · intro i
      fin_cases i <;> simp [d]
    · simp [Matrix.det_fin_two,Matrix.diagonal,d]
    intro h
    have hh:=congrArg (fun A:Matrix (Fin 2) (Fin 2) ℂ↦A 0 0) h
    simp [d] at hh
  choose W ho hw hp using fun A:E↦pulse A.val A.property.1 A.property.2.1 A.property.2.2
  have:SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2→ Fin 2→ℂ))
  obtain ⟨T,ht,hT⟩:=isOpen_iUnion_countable W ho
  have cov (A:E):∃ i∈ T,A.val∈ W i:=by
    have hm:A.val ∈ ⋃ i∈ T,W i:=hT.symm ▸ mem_iUnion.mpr ⟨A,hw A⟩
    simpa using hm
  obtain ⟨i,hi,_⟩:=cov ne.to_subtype.some
  obtain ⟨b,hb⟩:=ht.exists_eq_range ⟨i,hi⟩
  refine ⟨fun j↦W (b j),fun j↦ho _,?_,?_⟩
  · intro A ha hdet hne
    obtain ⟨i,hi,hAi⟩:=cov ⟨A,ha,hdet,hne⟩
    rw [hb] at hi
    obtain ⟨j,rfl⟩:=hi
    exact ⟨j,hAi⟩
  intro j N B hB hex
  obtain ⟨a,ha,hno⟩:=model_forbids hB (hp (b j) N B hB hex)
  exact ⟨a,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2.1,ha.2.2.2.2,hno⟩
lemma conditionalDisproof (model:H3) : ¬ (type_of% @OMA.S_mo_87968.main) :=
  assemble torus boundary model
lemma disproof_of_localPulse (pulse:LocalPulse) : ¬ (type_of% @OMA.S_mo_87968.main) :=
  conditionalDisproof (obstruction pulse)
namespace Wall
variable {E:Type*} [TopologicalSpace E]
/-- One family of coupled curves at a contact point. The first two coordinates are
the squared horizontal radius and a linear functional. The third is the reflected
half-separation. All penalties for the common shift and shape are included in f. -/
def Jets (f ρ l s:E→ℝ) (x:E) (C κ d g:ℝ):Prop :=
  ∃ (n:ℕ) (v:Fin n→ℝ→ E) (r a b u:Fin n→ℝ),
    (∀ i,v i 0= x∧ ContinuousAt (v i) 0∧ Z6 ℝ 2 (f∘ v i) 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ),ρ (v i t)=ρ x+ u i* t+ r i* t^2 ∧
        l (v i t)= l x+ a i* t∧ s (v i t)= s x+ b i* t) ∧
    (∑ i,r i)≤2∧ g≤∑ i,(a i)^2∧ d≤∑ i,(b i)^2 ∧
    -C-κ*(∑ i,(b i)^2)≤∑ i,Z34 2 (f∘ v i) 0
noncomputable def cost (A B D H L ε ρ l s:ℝ):ℝ :=
  ε+ A*ρ- B* l^2- D* l+ H*(2* L* s- s^2)
lemma quad_bound {w:ℝ→ℝ} {a b:ℝ} (hw:Z6 ℝ 2 w 0)
    (he:∀ᶠ t in 𝓝 (0:ℝ),w t≤ w 0+(a* t+ b* t^2)) :
    Z34 2 w 0≤2* b:=by
  have hw':Z6 ℝ (↑(2:ℕ)) w 0:=hw
  have hb:Z6 ℝ (↑(2:ℕ)) (fun t:ℝ↦a* t+ b* t^2) 0:=by fun_prop
  have hm:IsLocalMax (fun t:ℝ↦w t-(a* t+ b* t^2)) 0:=by
    filter_upwards [he] with t ht
    simpa using sub_le_iff_le_add.mpr ht
  have h:=MO187548Proof.iteratedDeriv_two_nonpos_of_isLocalMax (by simpa using hw'.sub hb) hm
  rw [iteratedDeriv_fun_sub hw' hb,iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    Z37 a (by fun_prop),Z37 b (by fun_prop),
    iteratedDeriv_pow] at h
  have hid:Z34 2 (fun t:ℝ↦t) 0=0:=by
    simp [show (fun t:ℝ↦t)= id from rfl,iteratedDeriv_id]
  rw [hid] at h
  norm_num [Nat.descFactorial] at h
  linarith
variable {K:Set E} {f ρ l s:E→ℝ} {C κ d g A B D H L ε:ℝ}
/-- Maximum principle for a reflection coupling with a quadratic horizontal barrier. -/
lemma comparison (hk:IsCompact K) (hf:Z29 f K)
    (hc:Z29 (fun x↦cost A B D H L ε (ρ x) (l x) (s x)) K)
    (hA:0≤ A) (hB:0≤ B) (hκ:0≤κ) (hH:κ≤ H)
    (h:4* A+ C<2* B* g+κ* d)
    (hjet:∀ x∈ K,cost A B D H L ε (ρ x) (l x) (s x)< f x →
      x∈ interior K∧ Jets f ρ l s x C κ d g) :
    ∀ x∈ K,f x≤ cost A B D H L ε (ρ x) (l x) (s x):=by
  intro z hz
  by_contra! hpos
  let w:=fun x↦cost A B D H L ε (ρ x) (l x) (s x)
  obtain ⟨x,hx,hmax⟩:=hk.exists_isMaxOn ⟨z,hz⟩ (hf.sub hc)
  have hgt:w x< f x:=sub_pos.mp (lt_of_lt_of_le (sub_pos.mpr hpos) (hmax hz))
  obtain ⟨hi,n,v,r,a,b,u,hv,hr,ha,hb,hf'⟩:=hjet x hx hgt
  have hm:IsLocalMax (fun t↦f t- w t) x:=hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hi)
  have step (i:Fin n) :
      Z34 2 (f∘ v i) 0≤2*(A* r i- B*(a i)^2- H*(b i)^2):=by
    obtain ⟨h0,hc',h2,hv'⟩:=hv i
    have ht:Z11 (v i) (𝓝 0) (𝓝 x):=h0 ▸ hc'.tendsto
    apply quad_bound (a:=A* u i-2* B* l x* a i- D* a i +
      2* H*(L- s x)* b i) h2
    filter_upwards [ht.eventually hm,hv'] with t ht' he
    simp only [Function.comp_apply,h0]
    change f (v i t)- w (v i t)≤ f x- w x at ht'
    simp only [w,cost,he.1,he.2.1,he.2.2] at ht'
    linarith only [ht']
  have hs:=Finset.sum_le_sum (s:=Finset.univ) (fun i _↦step i)
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib] at hs
  have hnn:0≤∑ i,(b i)^2:=Finset.sum_nonneg (fun _ _↦sq_nonneg _)
  linarith only [hs,hf',h,Z0 hr hA,Z0 ha hB,
    Z0 hb hκ,Z1 hH hnn]
variable {M η c δ:ℝ}
lemma ext_bound (hk:IsCompact K) (hf:Z29 f K) (hρ:Z29 ρ K)
    (hs:Z29 s K) (hA:0≤ A) (hκ:0≤κ) (hH:κ≤ H)
    (hg:4* A+ C<κ* d)
    (hjets:∀ x∈ K,η+ A*ρ x+ H*(2* L* s x-(s x)^2)< f x →
      x∈ interior K∧ Jets f ρ l s x C κ d 0) :
    ∀ x∈ K,f x≤η+ A*ρ x+ H*(2* L* s x-(s x)^2):=by
  have e (x:E):cost A 0 0 H L η (ρ x) (l x) (s x) =
      η+ A*ρ x+ H*(2* L* s x-(s x)^2):=by simp [cost]
  simp_rw [← e] at hjets ⊢
  apply comparison hk hf _ hA le_rfl hκ hH (by simpa using hg) hjets
  simp_rw [e]
  fun_prop
lemma wall_floor {r w t:ℝ} (hD:0≤ D) (hc:0≤ c)
    (hr:0≤ r) (hδ:0≤δ) (hw:w≤ c* r+δ) (hb : |B* w| ≤ D/2) :
    η+(A-2* D* c)* r+ H*(2* L* t- t^2) ≤
      cost A B D H L (η+2* D*δ) r w t:=by
  unfold cost
  rcases le_total 0 w with h|h
  · linarith only [Z1 (abs_le.mp hb).2 h,
      Z0 hw hD,Z31 hD h]
  · linarith only [mul_le_mul_of_nonpos_right (abs_le.mp hb).1 h,
      mul_nonpos_of_nonneg_of_nonpos hD h,Z31 hD hδ,
      Z31 (Z31 hD hc) hr]
/-- A linear supporting function with a quadratic error is enough. The estimate
on the artificial outer face can be obtained from ext_bound with a moving center. -/
lemma wall_bound [T2Space E] (hk:IsCompact K) (hf:Z29 f K) (hρ:Z29 ρ K)
    (hl:Z29 l K) (hs:Z29 s K) (hA:0≤ A) (hB:0≤ B)
    (hD:0≤ D) (hc:0≤ c) (hδ:0≤δ) (hκ:0≤κ) (hH:κ≤ H)
    (h:4* A+ C< B/2)
    (hr:∀ x∈ K,0≤ρ x ∧ |B* l x| ≤ D/2)
    (he:∀ x∈ K,c*ρ x+δ≤ l x→ f x≤η+ H*(2* L* s x-(s x)^2))
    (hjets:∀ x∈ K,l x< c*ρ x+δ →
      η+(A-2* D* c)*ρ x+ H*(2* L* s x-(s x)^2)< f x →
        x∈ interior K∧ Jets f ρ l s x C κ 0 (1/4))
    (hAc:2* D* c≤ A) :
    ∀ x∈ K,l x≤ c*ρ x+δ →
      f x≤ cost A B D H L (η+2* D*δ) (ρ x) (l x) (s x):=by
  let S:={x∈ K | l x≤ c*ρ x+δ}
  have hS:IsCompact S:=hk.of_isClosed_subset
    (hk.isClosed.isClosed_le hl (by fun_prop)) (fun _ hx↦hx.1)
  have sub:S⊆ K:=fun _ hx↦hx.1
  have hcost:Z29 (fun x↦cost A B D H L (η+2* D*δ) (ρ x) (l x) (s x)) S:=by
    apply ContinuousOn.mono _ sub
    unfold cost
    fun_prop
  intro z hz hz'
  apply comparison hS (hf.mono sub) hcost hA hB hκ hH
    (C:=C) (d:=0) (g:=1/4) (by linarith) _ z ⟨hz,hz'⟩
  intro x hx hx'
  obtain ⟨hr₀,hb⟩:=hr x hx.1
  have hpos:=lt_of_le_of_lt (wall_floor hD hc hr₀ hδ hx.2 hb) hx'
  have hlt:l x< c*ρ x+δ:=by
    by_contra! hn
    linarith only [he x hx.1 hn,hpos,Z31 (sub_nonneg.mpr hAc) hr₀]
  obtain ⟨hi,hj⟩:=hjets x hx.1 hlt hpos
  refine ⟨mem_interior_iff_mem_nhds.mpr ?_,hj⟩
  have hm:=mem_interior_iff_mem_nhds.mp hi
  have hl':=(hl x hx.1).continuousAt hm
  have hr':=(hρ x hx.1).continuousAt hm
  have ht:∀ᶠ y in 𝓝 x,l y< c*ρ y+δ :=
    hl'.tendsto.eventually_lt ((continuousAt_const.mul hr').add continuousAt_const).tendsto hlt
  exact Filter.mem_of_superset (Filter.inter_mem hm ht) (fun _ hy↦⟨hy.1,hy.2.le⟩)
/-- Local data on a compact set of doubled configurations. The radius variable ρ
is squared. The last condition is only used on the exposed side. Its auxiliary
squared radius q is centered at y,not at the origin of the wall chart. -/
structure Fits (K:Set E) (f ρ l s:E→ℝ) (M C κ L η c R Γ δ:ℝ):Prop where
  compact:IsCompact K
  cf:Z29 f K
  cr:Z29 ρ K
  cl:Z29 l K
  cs:Z29 s K
  size:∀ x∈ K,0≤ρ x ∧ |l x| ≤ Γ∧ s x∈ Icc 0 L∧ f x≤ M
  normal:∀ x∈ K,η+κ*(2* L* s x-(s x)^2)< f x→ρ x< R →
    x∈ interior K∧ Jets f ρ l s x C κ 0 (1/4)
  exposed:∀ y∈ K,c*ρ y+δ≤ l y→ρ y≤ R →
    ∃ q:E→ℝ,q y=0∧(∀ x∈ K,0≤ q x)∧ Z29 q K ∧
    ∃ A d:ℝ,0≤ A∧4* A+ C<κ* d∧∀ x∈ K,A* q x< M →
      η+κ*(2* L* s x-(s x)^2)< f x→ x∈ interior K∧ Jets f q l s x C κ d 0
variable {R Γ:ℝ}
lemma Fits.penalty (h:Fits K f ρ l s M C κ L η c R Γ δ)
    (hκ:0≤κ) (hη:0≤η) {x:E} (hx:x∈ K) :
    0≤η+κ*(2* L* s x-(s x)^2):=by
  obtain ⟨h0,h1⟩:=(h.size x hx).2.2.1
  apply add_nonneg hη (Z31 hκ _)
  nlinarith [Z1 h1 h0]
lemma Fits.outer (h:Fits K f ρ l s M C κ L η c R Γ δ)
    (hκ:0≤κ) (hη:0≤η) {y:E} (hy:y∈ K)
    (he:c*ρ y+δ≤ l y) (hr:ρ y≤ R) :
    f y≤η+κ*(2* L* s y-(s y)^2):=by
  obtain ⟨q,hyq,hq,hq',a,d,ha,hd,hj⟩:=h.exposed y hy he hr
  have ht:∀ x∈ K,η+ a* q x+κ*(2* L* s x-(s x)^2)< f x →
      x∈ interior K∧ Jets f q l s x C κ d 0:=by
    intro x hx hx'
    apply hj x hx
    · linarith only [hx',(h.size x hx).2.2.2,h.penalty hκ hη hx]
    linarith only [hx',Z31 ha (hq x hx)]
  simpa [hyq] using ext_bound h.compact h.cf hq' h.cs ha hκ le_rfl hd ht y hy
lemma Fits.bound [T2Space E] (h:Fits K f ρ l s M C κ L η c R Γ δ)
    (hκ:0≤κ) (hη:0≤η) (hc:0≤ c) (hδ:0≤δ) (hD:0≤ D)
    (hA:2* D* c≤ A) (hB:0≤ B) (hC:4* A+ C< B/2)
    (hΓ:B*Γ≤ D/2) (hR:M≤(A-2* D* c)* R)
    {z:E} (hz:z∈ K) (hzr:ρ z≤ R) (hzl:l z≤ c*ρ z+δ) :
    f z≤ cost A B D κ L (η+2* D*δ) (ρ z) (l z) (s z):=by
  let T:={x∈ K | ρ x≤ R}
  have sub:T⊆ K:=fun _ hx↦hx.1
  have ht:IsCompact T:=h.compact.of_isClosed_subset
    (h.compact.isClosed.isClosed_le h.cr continuousOn_const) sub
  have ha:0≤ A:=(Z31 (Z31 (by norm_num) hD) hc).trans hA
  refine wall_bound ht (h.cf.mono sub) (h.cr.mono sub) (h.cl.mono sub) (h.cs.mono sub)
    ha hB hD hc hδ hκ le_rfl hC ?_ ?_ ?_ hA z ⟨hz,hzr⟩ hzl
  · intro x hx
    obtain ⟨hr,hl,-⟩:=h.size x hx.1
    rw [abs_mul,Z20 hB]
    exact ⟨hr,(Z0 hl hB).trans hΓ⟩
  · intro x hx he
    exact h.outer hκ hη hx.1 he hx.2
  intro x hx _ hg
  have hx':=h.size x hx.1
  have hr:ρ x< R:=by
    by_contra! hn
    linarith only [hR,hg,h.penalty hκ hη hx.1,hx'.2.2.2,
      Z0 hn (sub_nonneg.mpr hA)]
  obtain ⟨hi,hj⟩:=h.normal x hx.1 (by
    linarith only [hg,Z31 (sub_nonneg.mpr hA) hx'.1]) hr
  refine ⟨mem_interior_iff_mem_nhds.mpr ?_,hj⟩
  have hm:=mem_interior_iff_mem_nhds.mp hi
  have hl:=((h.cr x hx.1).continuousAt hm).tendsto.eventually_lt_const hr
  exact Filter.mem_of_superset (Filter.inter_mem hm hl) (fun _ hy↦⟨hy.1,hy.2.le⟩)
variable {ι:Type*} {G:Filter ι} {w:ι→ℝ}
/-- Uniform comparison data for arbitrary fixed reflection length L. The chart
radius may shrink with Γ but must be fixed before taking the limit. -/
def Reflects (E:Type*) [TopologicalSpace E] (G:Filter ι) (w:ι→ℝ):Prop :=
  ∃ M C c σ:ℝ,0< M∧0≤ C∧0≤ c∧0≤σ ∧
    ∀ Γ:ℝ,0<Γ→∃ R:ℝ,0< R ∧
    ∀ L:ℝ,σ< L→∀ η:ℝ,0<η→∀ δ:ℝ,0<δ→∀ u:ℝ,0< u →
      ∀ᶠ n in G,∃ (K:Set E) (f ρ l s:E→ℝ) (z:E),
        Fits K f ρ l s M C (M/ L^2) L η c R Γ δ∧ z∈ K ∧
        ρ z≤ u ∧ |l z| ≤ u∧ s z≤σ∧ w n≤ f z
lemma trace_upper [T2Space E] (hr:Reflects E G w) (hε:0<ε) :
    ∀ᶠ n in G,w n<ε:=by
  obtain ⟨M,C,c,σ,hM,hC,hc,hσ,h⟩:=hr
  let a:=2*c+1
  let b:=8*a+2*C+1
  have ha:0< a:=by unfold a; positivity
  have hb:0< b:=by unfold b; positivity
  obtain ⟨R,hR,ht⟩:=h (1/(2*b)) (by positivity)
  let D:=1+ M/R
  let A:=D*a
  let B:=D*b
  have hd:1≤ D:=Z32 (by positivity)
  have hD:0< D:=by linarith
  have hA:0< A:=mul_pos hD ha
  have hB:0< B:=mul_pos hD hb
  have hAe:A-2*D*c= D:=by unfold A a; ring
  have hAc:2*D*c≤ A:=by linarith
  have hRc:M≤(A-2*D*c)*R:=by
    rw [hAe]
    unfold D
    rw [add_mul,div_mul_cancel₀ _ hR.ne']
    linarith
  have hBc:4*A+C< B/2:=by
    unfold B b A
    linarith only [Z1 hd hC,hD]
  have hΓ:B*(1/(2*b))≤ D/2:=by
    unfold B
    apply le_of_eq
    field_simp
  let η:=ε/5
  have hη:0<η:=by unfold η; positivity
  obtain ⟨L,hL⟩:=exists_gt (max σ (2*M*σ/η))
  obtain ⟨hLσ,hLM⟩:=max_lt_iff.mp hL
  have hL0:=hσ.trans_lt hLσ
  let κ:=M/L^2
  have hκ:0≤κ:=by unfold κ; positivity
  have hκσ:κ*(2*L*σ)<η:=by
    rw [div_lt_iff₀ hη] at hLM
    unfold κ
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_right hLM hL0]
  let δ:=η/(2*D)
  let u:=min δ (min R (η/(A+D)))
  have hδ:0<δ:=by unfold δ; positivity
  have hu:0< u:=by unfold u; positivity
  have huδ:u≤δ:=min_le_left _ _
  have huR:u≤ R:=(min_le_right _ _).trans (min_le_left _ _)
  have hue:(A+D)*u≤η:=by
    rw [mul_comm,← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [ht L hLσ η hη δ hδ u hu] with n hn
  obtain ⟨K,f,ρ,l,s,z,hfit,hz,hrz,hlz,hsz,hwz⟩:=hn
  have hz':=(hfit.size z hz)
  have hzl:l z≤ c*ρ z+δ :=
    ((le_abs_self _).trans (hlz.trans huδ)).trans (Z41 (Z31 hc hz'.1))
  have hw:=hwz.trans (hfit.bound hκ hη.le hc hδ.le hD.le hAc hB.le hBc hΓ hRc hz
    (hrz.trans huR) hzl)
  change w n≤ cost A B D κ L (η+2* D*δ) (ρ z) (l z) (s z) at hw
  have hf:κ*(2*L*s z-(s z)^2)≤κ*(2*L*σ) :=
    Z0 ((sub_le_self _ (sq_nonneg _)).trans
      (Z0 hsz (by positivity))) hκ
  have he:2*D*δ=η:=mul_div_cancel₀ _ (by positivity)
  unfold cost at hw
  linarith only [hw,hf,hκσ,he,hue,Z0 hrz hA.le,
    Z0 (abs_le.mp hlz).1 hD.le,Z31 hB.le (sq_nonneg (l z)),
    show η=ε/5 from rfl,hε]
section Steps
variable {V:Type*} [Z2 V]
section Values
variable {W:Type*} [AddCommGroup W]
/-- Mixed forward differences; the step list may have repetitions and zero steps. -/
noncomputable def mix:List V→(V→ W)→ V→ W
  | [],v => v
  | h :: d,v => fwdDiff h (mix d v)
lemma mix_cons (h:V) (d:List V) (v:V→ W) (x:V) :
    mix (h :: d) v x= mix d v (x+h)- mix d v x:=by
  rw [mix]
  rfl
lemma mix_comm (d:List V) (v:V→ W) (h x:V) :
    mix d (fwdDiff h v) x= mix (h :: d) v x:=by
  induction d generalizing x with
  | nil => simp [mix]
  | cons a d ih =>
    rw [mix_cons,ih,ih,mix_cons,mix_cons,mix_cons,mix_cons,mix_cons,
      add_right_comm x a h]
    abel
end Values
lemma nstep (n:ℕ) (h:V) (d:List V) (v:V→ℝ) (z:V)
    (hb:∀ j:ℕ,j< n→ c≤ mix (h :: d) v (z+ j• h)) :
    n* c≤ mix ((n• h) :: d) v z:=by
  induction n with
  | zero => simp [mix_cons]
  | succ n ih =>
    have e:=hb n n.lt_succ_self
    specialize ih (fun j hj↦hb _ (Nat.lt_succ_of_lt hj))
    rw [mix_cons] at e ih ⊢
    rw [succ_nsmul,← add_assoc,Nat.cast_succ]
    linarith
lemma telescope (n:ℕ) (d:List V) (v:V→ℝ) (z:V)
    (h:∀ a∈ d,‖a‖≤1)
    (hb:∀ x,‖x-z‖≤(n:ℝ)* d.length→ c≤ mix d v x) :
    (n:ℝ)^d.length* c≤ mix (d.map (n • ·)) v z:=by
  induction d generalizing v c with
  | nil => simpa [mix] using hb z (by simp)
  | cons a d ih =>
    rw [List.map_cons,← mix_comm,List.length_cons,pow_succ,Z14]
    apply ih (h:=fun b h'↦h b (List.mem_cons_of_mem _ h'))
    intro x hx
    rw [mix_comm]
    apply nstep
    intro j hj
    apply hb
    rw [List.length_cons,Nat.cast_succ,mul_add,mul_one,add_sub_right_comm]
    apply (norm_add_le _ _).trans (add_le_add hx _)
    apply norm_nsmul_le.trans
    exact (Z9 (Nat.cast_nonneg _) (h a List.mem_cons_self)).trans
      (Nat.cast_le.mpr hj.le)
lemma vanish [T2Space E] {d:ι→ List V} {v:ι→ V→ℝ} {J:ℕ}
    (hsize:∀ i,(d i).length= J∧∀ a∈ d i,‖a‖≤1)
    (htrace:∀ R:ℝ,0< R→∀ z:ι→ V,(∀ i,‖z i‖≤ R) →
      Reflects E G (fun i↦mix (d i) (v i) 0- mix (d i) (v i) (z i)))
    (hg:∀ e:ℝ,0< e→∃ n:ℕ,0< n ∧
      ∀ᶠ i in G,mix ((d i).map (n • ·)) (v i) 0≤(n:ℝ)^J* e)
    (hε:0<ε):∀ᶠ i in G,mix (d i) (v i) 0<ε:=by
  obtain ⟨n,hn,hg'⟩:=hg (ε/3) (by positivity)
  let R:ℝ:=(n:ℝ)* J+1
  have hr:0< R:=by unfold R; positivity
  let P:=fun (i:ι) (x:V)↦mix (d i) (v i) 0- mix (d i) (v i) x<ε/3
  have ex (i:ι):∃ z:V,‖z‖≤ R∧(P i z→∀ x,‖x‖≤ R→ P i x):=by
    by_cases h:∀ x,‖x‖≤ R→ P i x
    · exact ⟨0,by simpa using hr.le,fun _↦h⟩
    push Not at h
    obtain ⟨x,hx,hx'⟩:=h
    exact ⟨x,hx,fun he↦(hx' he).elim⟩
  choose z hz hp using ex
  filter_upwards [hg',trace_upper (htrace R hr z hz) (show 0<ε/3 by positivity)] with i hi hi'
  have h:=telescope n (d i) (v i) 0 (hsize i).2 (c:=mix (d i) (v i) 0-ε/3) (by
    intro x hx
    rw [sub_zero,(hsize i).1] at hx
    have he:=hp i hi' x (hx.trans (Z32 Z21))
    unfold P at he
    linarith)
  rw [(hsize i).1] at h
  have h0:=le_of_mul_le_mul_left (h.trans hi) (by positivity:0<(n:ℝ)^J)
  linarith
lemma mix_neg (d:List V) (v:V→ℝ) (x:V) :
    mix d (fun z ↦ -v z) x = -mix d v x:=by
  induction d generalizing x with
  | nil => rfl
  | cons a d ih =>
    rw [mix_cons,ih,ih,mix_cons]
    ring
lemma Reflects.mono {u:ι→ℝ} (h:Reflects E G w) (hle:∀ i,u i≤ w i) :
    Reflects E G u:=by
  obtain ⟨M,C,c,σ,hM,hC,hc,hσ,h⟩:=h
  refine ⟨M,C,c,σ,hM,hC,hc,hσ,fun Γ hΓ ↦ ?_⟩
  obtain ⟨R,hR,h⟩:=h Γ hΓ
  refine ⟨R,hR,fun L hL η hη δ hδ t ht ↦ ?_⟩
  filter_upwards [h L hL η hη δ hδ t ht] with i hi
  obtain ⟨K,f,ρ,l,s,z,hf,hz,hr,hl,hs,hw⟩:=hi
  exact ⟨K,f,ρ,l,s,z,hf,hz,hr,hl,hs,(hle i).trans hw⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/proofs/arxiv-1909.10020.lean#L807-L811 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/statements/arxiv-1909.10020.lean
private theorem eventually_scaled_rpow_lt {α C a:ℝ} (hα:0<α) (ha:0< a) :
    ∀ᶠ l:ℝ in atTop,C* l^(-α)< a:=by
  have h:Z11 (fun l:ℝ => C*l^(-α)) atTop (𝓝 0):=by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hα).const_mul C
  exact h.eventually (gt_mem_nhds ha)
/-- Sub-order growth under fixed integral dilations excludes a nonzero trace. -/
lemma trace_zero [T2Space E] {d:ι→ List V} {v:ι→ V→ℝ} {J:ℕ} {q:ℝ}
    (hq:q< J) (hsize:∀ i,(d i).length= J∧∀ a∈ d i,‖a‖≤1)
    (htrace:∀ R:ℝ,0< R→∀ z:ι→ V,(∀ i,‖z i‖≤ R) →
      Reflects E G (fun i ↦ |mix (d i) (v i) 0- mix (d i) (v i) (z i)|))
    (hg:∀ n:ℕ,0< n→∀ᶠ i in G,|mix ((d i).map (n • ·)) (v i) 0| ≤ M*(n:ℝ)^q) :
    Z11 (fun i↦mix (d i) (v i) 0) G (𝓝 0):=by
  apply Metric.tendsto_nhds.mpr
  intro e he
  have grow:∀ η:ℝ,0<η→∃ n:ℕ,0< n ∧
      ∀ᶠ i in G,|mix ((d i).map (n • ·)) (v i) 0| ≤ (n:ℝ)^J*η:=by
    intro η hη
    have ht:=(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_scaled_rpow_lt (C:=M) (sub_pos.mpr hq) hη)
    obtain ⟨n,hn,hn'⟩:=((eventually_gt_atTop (0:ℕ)).and ht).exists
    have hp:0<(n:ℝ):=by positivity
    rw [neg_sub,Real.rpow_sub hp,Real.rpow_natCast,← mul_div_assoc,
      div_lt_iff₀ (by positivity),mul_comm η] at hn'
    exact ⟨n,hn,(hg n hn).mono (fun _ hi↦hi.trans hn'.le)⟩
  have hu:=vanish (v:=v) (G:=G) (E:=E) hsize (fun R hR z hz ↦
    (htrace R hR z hz).mono (fun _↦le_abs_self _)) (by
      intro η hη
      obtain ⟨n,hn,h⟩:=grow η hη
      exact ⟨n,hn,h.mono (fun _ hi↦(le_abs_self _).trans hi)⟩) he
  have hl:=vanish (v:=fun i z ↦ -v i z) (G:=G) (E:=E) hsize (by
    intro R hR z hz
    apply (htrace R hR z hz).mono
    intro i
    rw [mix_neg,mix_neg,show ∀ a b:ℝ,-a - -b = -(a-b) by intros; ring]
    exact neg_le_abs _) (by
      intro η hη
      obtain ⟨n,hn,h⟩:=grow η hη
      refine ⟨n,hn,h.mono ?_⟩
      intro i hi
      rw [mix_neg]
      exact (neg_le_abs _).trans hi) he
  filter_upwards [hu,hl] with i hi hi'
  rw [mix_neg] at hi'
  rw [Real.dist_eq,sub_zero,abs_lt]
  exact ⟨by linarith,hi⟩
end Steps
section Lift
variable {V:Type*} [Z2 V] [Z38 ℝ V]
noncomputable def arc (p u a:V) (t:ℝ):V:=p+ t• u+ t^2• a
lemma arc_deriv (p u a:V) (t:ℝ) :
    Z35 (arc p u a) (u+(2*t)• a) t:=by
  unfold arc
  simpa using (((hasDerivAt_id' t).smul_const u).const_add p).fun_add
    ((hasDerivAt_pow 2 t).smul_const a)
lemma arc_sq (p u a:V) :
    Z34 2 (fun t↦‖arc p u a t‖^2) 0=2*‖u‖^2+4*inner ℝ p a:=by
  have h:deriv (fun t↦‖arc p u a t‖^2)= fun t ↦
      2* inner ℝ (arc p u a t) (u+(2*t)• a):=by
    funext t
    exact (arc_deriv p u a t).norm_sq.deriv
  have h₁:Z35 (fun t:ℝ↦u+(2*t)• a) ((2:ℝ)• a) 0:=by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul 2).smul_const a).const_add u
  rw [MO187548Proof.iteratedDeriv_two_eq_deriv_deriv,h,
    (((arc_deriv p u a 0).inner ℝ h₁).const_mul 2).deriv]
  simp [arc,real_inner_smul_right]
  ring
variable {I J:Type*} [Fintype I] [Fintype J]
noncomputable def reward (w:J→ E→ℝ) (P:I→ E→ V) (α:I→ℝ) (x:E):ℝ :=
  ∑ j,w j x-∑ i,α i*‖P i x‖^2
variable {w:J→ E→ℝ} {P:I→ E→ V} {α:I→ℝ}
omit [TopologicalSpace E] in
lemma reward_line {v:ℝ→ E} {p u a:I→ V}
    (hp:∀ i,P i∘ v= arc (p i) (u i) (a i))
    (hw:∀ j,Z6 ℝ 2 (w j∘ v) 0) :
    Z6 ℝ 2 (reward w P α∘ v) 0 ∧
    Z34 2 (reward w P α∘ v) 0 =
      (∑ j,Z34 2 (w j∘ v) 0) -
      ∑ i,α i*(2*‖u i‖^2+4* inner ℝ (p i) (a i)):=by
  let f:=fun i t↦‖arc (p i) (u i) (a i) t‖^2
  have h (i):Z6 ℝ (↑(2:ℕ)) (f i) 0:=by
    unfold f arc
    exact (show Z6 ℝ (↑(2:ℕ)) (fun t:ℝ↦p i+ t• u i+ t^2• a i) 0 by
      fun_prop).norm_sq (𝕜:=ℝ)
  have ht (i):Z6 ℝ (↑(2:ℕ)) (fun t↦α i* f i t) 0 :=
    contDiffAt_const.mul (h i)
  have hw':Z6 ℝ (↑(2:ℕ)) (fun t↦∑ j,(w j∘ v) t) 0 :=
    ContDiffAt.sum (fun j _↦hw j)
  have ht':Z6 ℝ (↑(2:ℕ)) (fun t↦∑ i,α i* f i t) 0 :=
    ContDiffAt.sum (fun i _↦ht i)
  have he:reward w P α∘ v= fun t↦(∑ j,(w j∘ v) t)-∑ i,α i* f i t:=by
    funext t
    simp only [f,← hp]
    rfl
  rw [he]
  refine ⟨hw'.sub ht',?_⟩
  rw [iteratedDeriv_fun_sub hw' ht',iteratedDeriv_fun_sum (fun j _↦hw j),
    iteratedDeriv_fun_sum (fun i _↦ht i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Z37 _ (h i)]
  exact congrArg (α i * ·) (arc_sq _ _ _)
/-- Build a coupled test from the equations along the vertex paths. The right
hand sides are summed with their signs before any bounds are applied. -/
lemma jets_of_sum {x:E} {N:Type*} [Fintype N]
    {v:N→ℝ→ E} {r m b t:N→ℝ} {u a:I→ N→ V} {F:J→ℝ} {C₀ C₁:ℝ}
    (hv:∀ k,v k 0= x∧ ContinuousAt (v k) 0 ∧
      ∀ᶠ h in 𝓝 (0:ℝ),ρ (v k h)=ρ x+ t k* h+ r k* h^2 ∧
        l (v k h)= l x+ m k* h∧ s (v k h)= s x+ b k* h)
    (hr:(∑ k,r k)≤2) (hm:g≤∑ k,(m k)^2) (hb:d≤∑ k,(b k)^2)
    (hp:∀ i k,P i∘ v k= arc (P i x) (u i k) (a i k))
    (hw:∀ j k,Z6 ℝ 2 (w j∘ v k) 0)
    (he:∀ j,∑ k,Z34 2 (w j∘ v k) 0= F j)
    (hF : -C₀≤∑ j,F j)
    (hc:(∑ i,α i*∑ k,(2*‖u i k‖^2+4* inner ℝ (P i x) (a i k))) ≤
      C₁+κ*∑ k,(b k)^2) :
    Jets (reward w P α) ρ l s x (C₀+C₁) κ d g:=by
  let e:=(Fintype.equivFin N).symm
  have H (k):=reward_line (α:=α) (fun i↦hp i k) (fun j↦hw j k)
  refine ⟨Fintype.card N,v∘ e,r∘ e,m∘ e,b∘ e,t∘ e,
    fun i↦⟨(hv _).1,(hv _).2.1,(H _).1,(hv _).2.2⟩,?_,?_,?_,?_⟩
  · exact (e.sum_comp r).trans_le hr
  · exact hm.trans_eq (e.sum_comp (fun k↦(m k)^2)).symm
  · exact hb.trans_eq (e.sum_comp (fun k↦(b k)^2)).symm
  simp only [Function.comp_apply]
  rw [e.sum_comp (fun k↦(b k)^2),
    e.sum_comp (fun k↦Z34 2 (reward w P α∘ v k) 0)]
  simp_rw [fun k↦(H k).2]
  rw [Finset.sum_sub_distrib,Finset.sum_comm,Finset.sum_comm (f :=
    fun k i↦α i*(2*‖u i k‖^2+4* inner ℝ (P i x) (a i k)))]
  simp_rw [he,← Finset.mul_sum]
  linarith
/-- Index none is the common translation. All other indices describe the shape
of one of the two cubes,including its residual displacement. -/
def prices (β W:ℝ):Option I→ℝ
  | none => β
  | some _ => W
lemma expense {N:Type*} [Fintype N] {p:Option I→ V} {u a:Option I→ N→ V}
    {β W T D:ℝ} {b:N→ℝ}
    (hβ:0≤β) (hW:0≤ W) (hκ:4*β* T≤κ)
    (h0:∀ k,a none k=0) (hs:∑ k,‖u none k‖^2≤ T*∑ k,(b k)^2)
    (hp:∀ i,‖p (some i)‖≤1)
    (hu:∀ i k,‖u (some i) k‖^2≤ D)
    (ha:∀ i k,‖a (some i) k‖≤ D)
    (he:Fintype.card I*(W*(Fintype.card N*(6* D)))≤1+κ/2*∑ k,(b k)^2) :
    (∑ i,prices β W i*∑ k,(2*‖u i k‖^2+4* inner ℝ (p i) (a i k))) ≤
      1+κ*∑ k,(b k)^2:=by
  have step (i:I) (k:N) :
      2*‖u (some i) k‖^2+4* inner ℝ (p (some i)) (a (some i) k)≤6*D:=by
    have ht:=(real_inner_le_norm (p (some i)) (a (some i) k)).trans
      ((Z19 (Z8 _) (hp i)).trans (ha i k))
    linarith only [ht,hu i k]
  have hc:(∑ i:I,W*∑ k,(2*‖u (some i) k‖^2 +
      4* inner ℝ (p (some i)) (a (some i) k)))≤1+κ/2*∑ k,(b k)^2:=by
    refine le_trans ?_ he
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _↦Z0
        (Finset.sum_le_sum (s:=Finset.univ) (fun k _↦step i k)) hW)
  have hn:0≤∑ k,(b k)^2:=Finset.sum_nonneg fun _ _↦sq_nonneg _
  rw [Fintype.sum_option]
  simp only [prices,h0,inner_zero_right,mul_zero,add_zero,← Finset.mul_sum]
  rw [← Finset.mul_sum] at hc
  linarith only [hc,Z1 hκ hn,Z0 hs hβ]
lemma small_expense {a n U S:ℝ} (ha:0≤ a) (hn:0≤ n) (hU:0< U) (hs:0≤ S)
    (hD:D≤ A/U^6*(1+S)) (hr:6*a*n*A≤ min 1 (κ/2)*U^2) :
    a*(U^4*(n*(6*D)))≤1+κ/2*S:=by
  calc
    _≤ a*(U^4*(n*(6*(A/U^6*(1+S))))) :=
      Z0 (Z0
        (Z0 (Z0 hD (by norm_num)) hn)
          (by positivity)) ha
    _=(6*a*n*A/ U^2)*(1+S):=by field_simp
    _≤ min 1 (κ/2)*(1+S) :=
      Z1 ((Z44 (by positivity)).mpr hr) (by positivity)
    _≤ _:=by
      rw [mul_add,mul_one]
      exact add_le_add (min_le_left _ _) (Z1 (min_le_right _ _) hs)
/-- The coordinates are horizontal position,actual vertex positions,common
translation and the scalar half-separation of the reflected pair. -/
abbrev Stage (J V:Type*):=(ℝ × ℝ) × (J→ V) × V × ℝ
variable {r:ℝ} {o e:J→ V} {B':I→(J→ V) →ₗ[ℝ] V}
noncomputable def defect (r:ℝ) (o e:J→ V) (x:Stage J V):J→ V :=
  fun j↦x.2.1 j-(o j+ r•(x.2.2.1+ x.2.2.2• e j))
noncomputable def probe (r:ℝ) (o e:J→ V) (B':I→(J→ V) →ₗ[ℝ] V) :
    Option I→ Stage J V→ V
  | none => fun x↦x.2.2.1
  | some i => fun x↦B' i (defect r o e x)
noncomputable def path (x:Stage J V) (h:ℝ × ℝ) (u a:J→ V) (z:V) (b t:ℝ) :
    Stage J V :=
  (x.1+ t• h,fun j↦arc (x.2.1 j) (u j) (a j) t,x.2.2.1+ t• z,x.2.2.2+ b* t)
omit [Fintype J] in
lemma path_defect (x:Stage J V) (h:ℝ × ℝ) (u a:J→ V) (z:V) (b t:ℝ) :
    defect r o e (path x h u a z b t)= defect r o e x +
      t•(fun j↦u j- r•(z+ b• e j))+ t^2• a:=by
  funext j
  simp only [defect,path,arc,Pi.add_apply,Pi.smul_apply,add_smul,smul_add,smul_sub,
    smul_smul,mul_comm b t,mul_comm t r,mul_left_comm t r]
  module
noncomputable def radius (v:ℝ × ℝ) (x:Stage J V) :=
  (x.1.1- v.1)^2+(x.1.2- v.2)^2
noncomputable def normal (l v:ℝ × ℝ) (x:Stage J V) :=
  l.1*(x.1.1- v.1)+ l.2*(x.1.2- v.2)
noncomputable def value (f:J→ℝ × ℝ→ V→ℝ) (j:J) (x:Stage J V) :=
  f j x.1 (x.2.1 j)
lemma coupled_jets {N:Type*} [Fintype N] {v y l:ℝ × ℝ} {x:Stage J V}
    {h:N→ℝ × ℝ} {u a:N→ J→ V} {z:N→ V} {b:N→ℝ}
    {f:J→ℝ × ℝ→ V→ℝ} {F:J→ℝ} {C₀ β W T:ℝ}
    (hr:(∑ k,((h k).1^2+(h k).2^2))≤2)
    (hm:g≤∑ k,(l.1*(h k).1+ l.2*(h k).2)^2)
    (hb:d≤∑ k,(b k)^2)
    (hw:∀ j k,Z6 ℝ 2 (fun t ↦
      f j (x.1+ t• h k) (arc (x.2.1 j) (u k j) (a k j) t)) 0)
    (he:∀ j,∑ k,Z34 2 (fun t ↦
      f j (x.1+ t• h k) (arc (x.2.1 j) (u k j) (a k j) t)) 0= F j)
    (hF : -C₀≤∑ j,F j)
    (hβ:0≤β) (hW:0≤ W) (hκ:4*β* T≤κ)
    (hs:∑ k,‖z k‖^2≤ T*∑ k,(b k)^2)
    (hp:∀ i,‖B' i (defect r o e x)‖≤1)
    (hu:∀ i k,‖B' i (fun j↦u k j- r•(z k+ b k• e j))‖^2≤ D)
    (ha:∀ i k,‖B' i (a k)‖≤ D)
    (hc:Fintype.card I*(W*(Fintype.card N*(6* D)))≤1+κ/2*∑ k,(b k)^2) :
    Jets (reward (value f) (probe r o e B') (prices β W)) (radius v) (normal l y)
      (fun x↦x.2.2.2) x (C₀+1) κ d g:=by
  let U:Option I→ N→ V
    | none => z
    | some i => fun k↦B' i (fun j↦u k j- r•(z k+ b k• e j))
  let G:Option I→ N→ V
    | none => fun _↦0
    | some i => fun k↦B' i (a k)
  refine jets_of_sum (v:=fun k↦path x (h k) (u k) (a k) (z k) (b k))
    (t:=fun k↦2*((x.1.1- v.1)*(h k).1+(x.1.2- v.2)*(h k).2))
    (u:=U) (a:=G) ?_ hr hm hb ?_ hw he hF
    (expense hβ hW hκ (fun _↦rfl) hs hp hu ha hc)
  · intro k
    refine ⟨by simp [path,arc],by unfold path arc; fun_prop,?_⟩
    filter_upwards with t
    simp only [path,radius,normal,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul]
    exact ⟨by ring,by ring,trivial⟩
  · intro i k
    funext t
    cases i with
    | none => simp [probe,path,arc,U,G]
    | some i =>
      simp only [Function.comp_apply,probe,path_defect,map_add,map_smul,arc,U,G]
def region (r:ℝ) (o e:J→ V) (B':I→(J→ V) →ₗ[ℝ] V)
    (v:ℝ × ℝ) (U Z L:ℝ):Set (Stage J V) :=
  {x | ‖x.1- v‖≤ U∧‖x.2.2.1‖≤ Z∧ x.2.2.2∈ Icc 0 L ∧
    ∀ i,‖B' i (defect r o e x)‖≤1}
variable [Z30 ℝ V] {U Z:ℝ} {v:ℝ × ℝ}
omit [Fintype I] in
lemma shape_continuous (i:I) :
    Continuous (fun x↦‖B' i (defect r o e x)‖):=by
  exact ((B' i).continuous_of_finiteDimensional.comp (show Continuous (defect r o e) by
    unfold defect
    fun_prop)).norm
lemma region_compact {A:(I→ V)→ J→ V}
    (hc:Continuous A) (hA:∀ p,A (fun i↦B' i p)= p) :
    IsCompact (region r o e B' v U Z L):=by
  let F:((ℝ × ℝ) × (I→ V) × V × ℝ)→ Stage J V:=fun y ↦
    (y.1,fun j↦A y.2.1 j+(o j+ r•(y.2.2.1+ y.2.2.2• e j)),y.2.2)
  have hF:Continuous F:=by unfold F; fun_prop
  have hclosed:IsClosed (region r o e B' v U Z L):=by
    unfold region
    simp only [Set.ofPred_and]
    refine (isClosed_le (by fun_prop) continuous_const).inter ?_
    refine (isClosed_le (by fun_prop) continuous_const).inter ?_
    refine (isClosed_Icc.preimage (by fun_prop)).inter ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun i↦isClosed_le (shape_continuous i) continuous_const)
  refine (((Z28 v U).prod ((Z28 (0:I→ V) 1).prod
    ((Z28 (0:V) Z).prod (isCompact_Icc (a:=0) (b:=L))))).image hF
      ).of_isClosed_subset hclosed ?_
  intro x hx
  refine ⟨(x.1,fun i↦B' i (defect r o e x),x.2.2),?_,?_⟩
  · exact ⟨mem_closedBall.mpr (by rw [Z5]; exact hx.1),
      mem_closedBall.mpr (by
        rw [dist_zero_right]
        exact (pi_norm_le_iff_of_nonneg Z21).mpr hx.2.2.2),
      mem_closedBall.mpr (by rw [dist_zero_right]; exact hx.2.1),hx.2.2.1⟩
  simp only [F,hA]
  simp [defect]
lemma region_interior {x:Stage J V} (hv:‖x.1- v‖< U)
    (hz:‖x.2.2.1‖< Z) (hs:x.2.2.2∈ Ioo 0 L)
    (hp:∀ i,‖B' i (defect r o e x)‖<1) :
    x∈ interior (region r o e B' v U Z L):=by
  have h:∀ᶠ y in 𝓝 x,∀ i,‖B' i (defect r o e y)‖<1 :=
    eventually_all.mpr fun i↦(shape_continuous i).continuousAt.eventually_lt_const (hp i)
  apply mem_interior_iff_mem_nhds.mpr
  have h1:Continuous (fun y:Stage J V↦‖y.1- v‖):=by fun_prop
  have h2:Continuous (fun y:Stage J V↦‖y.2.2.1‖):=by fun_prop
  have h3:Continuous (fun y:Stage J V↦y.2.2.2):=by fun_prop
  filter_upwards [h,h1.continuousAt.eventually_lt_const hv,
    h2.continuousAt.eventually_lt_const hz,h3.continuousAt (isOpen_Ioo.mem_nhds hs)]
    with y hy h1' h2' h3'
  exact ⟨h1'.le,h2'.le,Ioo_subset_Icc_self h3',fun i↦(hy i).le⟩
omit [Fintype J] [Z2 V] [Z38 ℝ V] [Z30 ℝ V] in
lemma radius_norm (x:Stage J V):‖x.1- v‖^2≤ radius v x:=by
  simp only [radius,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
  rcases le_total |x.1.1- v.1| |x.1.2- v.2| with h|h
  · rw [max_eq_right h,sq_abs]; exact Z41 (sq_nonneg _)
  rw [max_eq_left h,sq_abs]; exact Z32 (sq_nonneg _)
omit [Fintype J] [Z2 V] [Z38 ℝ V] [Z30 ℝ V] in
lemma expose {l:ℝ × ℝ} (hM:0< M) (hδ:0<δ) (hR:R< U^2) :
    ∃ A>(0:ℝ),∀ x y:Stage J V,‖x.1- v‖≤ U→‖y.1- v‖≤ U →
      c* radius v y+δ≤ normal l v y→ radius v y≤ R →
      A* radius y.1 x< M→‖x.1- v‖< U∧ c* radius v x+δ/2≤ normal l v x:=by
  let F:ℝ × ℝ→ℝ × ℝ:=fun z ↦
    let ρ:=(z.1- v.1)^2+(z.2- v.2)^2
    (ρ,l.1*(z.1- v.1)+ l.2*(z.2- v.2)- c*ρ)
  have hf:Continuous F:=by unfold F; fun_prop
  have hc:=(Z28 v U).uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨a,ha,ha'⟩:=Metric.uniformContinuousOn_iff.mp hc (min (U^2-R) (δ/2))
    (lt_min (sub_pos.mpr hR) (by positivity))
  refine ⟨M/ a^2,by positivity,?_⟩
  intro x y hx hy he hr hm
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at hm
  have hxy:dist x.1 y.1< a:=by
    rw [Z5]
    have hs:=(radius_norm (v:=y.1) x).trans_lt (lt_of_mul_lt_mul_left hm hM.le)
    nlinarith
  have ht:=ha' x.1 (mem_closedBall.mpr (by rw [Z5]; exact hx))
    y.1 (mem_closedBall.mpr (by rw [Z5]; exact hy)) hxy
  rw [Z5,Prod.norm_def,max_lt_iff,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,
    Real.norm_eq_abs] at ht
  change |radius v x- radius v y| < _ ∧
    |normal l v x- c* radius v x-(normal l v y- c* radius v y)| < _ at ht
  constructor
  · have h₀:=le_trans (Z8 _) hx
    nlinarith only [radius_norm (v:=v) x,h₀,hr,(abs_lt.mp (lt_min_iff.mp ht.1).1).2]
  linarith only [he,(abs_lt.mp (lt_min_iff.mp ht.2).2).1]
/-- A deformation is allowed to spend half of its penalty on the values.
At zero separation the undeformed two sums cancel. -/
def Budget (w:J→ Stage J V→ℝ) (r:ℝ) (o e:J→ V) (B':I→(J→ V) →ₗ[ℝ] V)
    (W M η:ℝ) (x:Stage J V):Prop :=
  ∑ j,w j x≤(if x.2.2.2=0 then min M η else M) +
    W/2*∑ i,‖B' i (defect r o e x)‖^2
variable {w':J→ Stage J V→ℝ} {β W:ℝ}
omit [Z30 ℝ V] in
lemma Budget.le {x:Stage J V} (h:Budget w' r o e B' W M η x) :
    reward w' (probe r o e B') (prices β W) x ≤
      (if x.2.2.2=0 then min M η else M)-β*‖x.2.2.1‖^2 -
      W/2*∑ i,‖B' i (defect r o e x)‖^2:=by
  unfold reward
  rw [Fintype.sum_option]
  simp only [prices,probe,← Finset.mul_sum]
  unfold Budget at h
  linarith only [h]
lemma Budget.inside {x:Stage J V} (h:Budget w' r o e B' W M η x)
    (hx:x∈ region r o e B' v U Z L) (hv:‖x.1- v‖< U)
    (hβ:0≤β) (hW:0≤ W) (hZ:M≤β* Z^2) (hw:M≤ W/2)
    (hη:0≤η) (hκ:0≤κ) (hL:M≤κ* L^2)
    (hg:η+κ*(2* L* x.2.2.2- x.2.2.2^2) <
      reward w' (probe r o e B') (prices β W) x) :
    x∈ interior (region r o e B' v U Z L):=by
  let S:=∑ i,‖B' i (defect r o e x)‖^2
  have hS:0≤ S:=Finset.sum_nonneg (fun _ _↦sq_nonneg _)
  have hs:0≤ W/2* S:=by positivity
  have hz:0≤β*‖x.2.2.1‖^2:=by positivity
  have h':=hg.trans_le (h.le (β:=β))
  obtain ⟨h0,h1⟩:=hx.2.2.1
  have ht:0≤κ*(2* L* x.2.2.2- x.2.2.2^2) :=
    Z31 hκ (by nlinarith [Z1 h1 h0])
  have hn:x.2.2.2≠0:=by
    intro he
    rw [if_pos he] at h'
    linarith only [ht,hs,hz,h',min_le_right M η]
  rw [if_neg hn] at h'
  apply region_interior hv
  · exact lt_of_le_of_ne hx.2.1 (by
      intro he
      rw [← he] at hZ
      linarith only [ht,hη,h',hs,hZ])
  · refine ⟨lt_of_le_of_ne h0 hn.symm,lt_of_le_of_ne h1 ?_⟩
    intro he
    rw [he] at h'
    linarith only [hη,hs,hz,hL,h']
  intro i
  apply lt_of_le_of_ne (hx.2.2.2 i)
  intro he
  have hsum:‖B' i (defect r o e x)‖^2≤ S :=
    Finset.single_le_sum (f:=fun j↦‖B' j (defect r o e x)‖^2)
      (fun _ _↦sq_nonneg _) (Finset.mem_univ i)
  rw [he,one_pow] at hsum
  linarith only [hη,ht,hz,hw,h',Z0 hsum hW]
/-- It suffices to have large variance only at a fixed positive distance
outside the wall. Its threshold d can be chosen before the cubes and weights. -/
lemma region_fits {l:ℝ × ℝ} (hM:0< M) (hδ:0<δ) (hR:R< U^2)
    (hκ:0<κ) :
    ∃ d>(0:ℝ),∀ (r:ℝ) (o e:J→ V) (B':I→(J→ V) →ₗ[ℝ] V)
      (w:J→ Stage J V→ℝ) (β W Z L:ℝ),
    let K:=region r o e B' v U Z L
    let f:=reward w (probe r o e B') (prices β W)
    0≤β→0≤ W→ M≤β* Z^2→ M≤ W/2→0≤η→ M≤κ* L^2 →
    IsCompact K→(∀ j,Z29 (w j) K) →
    (∀ x∈ K,Budget w r o e B' W M η x)→(∀ x∈ K,|normal l v x| ≤ Γ) →
    (∀ x∈ K,∀ (y:ℝ × ℝ) (d' g:ℝ),g≤1/4 →
      (d'≤0∨ d'≤ d∧ c* radius v x+δ/2≤ normal l v x) →
      Jets f (radius y) (normal l v) (fun x↦x.2.2.2) x C κ d' g) →
    Fits K f (radius v) (normal l v) (fun x↦x.2.2.2) M C κ L η c R Γ δ:=by
  obtain ⟨A,hA,hA'⟩:=expose (J:=J) (V:=V) (v:=v) (l:=l) (c:=c) hM hδ hR
  obtain ⟨d,hd⟩:=exists_gt (max 0 ((4*A+C)/κ))
  obtain ⟨hd₀,hd'⟩:=max_lt_iff.mp hd
  rw [div_lt_iff₀ hκ,mul_comm d] at hd'
  refine ⟨d,hd₀,?_⟩
  intro r o e B' w β W Z L K f hβ hW hZ hw hη hL hcomp hcont hbud hn hj
  have hρ (z:ℝ × ℝ):Z29 (radius z:Stage J V→ℝ) K:=by
    unfold radius
    fun_prop
  refine ⟨hcomp,?_,hρ v,by unfold normal; fun_prop,by fun_prop,?_,?_,?_⟩
  · have hp (i:Option I):Continuous (fun x↦‖probe r o e B' i x‖):=by
      cases i with
      | none => simp only [probe]; fun_prop
      | some i => exact shape_continuous i
    exact (continuousOn_finsetSum _ (fun j _↦hcont j)).sub
      (continuousOn_finsetSum _ (fun i _↦continuousOn_const.mul
        ((hp i).continuousOn.pow 2)))
  · intro x hx
    refine ⟨(sq_nonneg _).trans (radius_norm x),hn x hx,hx.2.2.1,
      ((hbud x hx).le (β:=β)).trans ?_⟩
    refine (sub_le_self _ (Z31 (by positivity)
      (Finset.sum_nonneg (fun _ _↦sq_nonneg _)))).trans
      ((sub_le_self _ (by positivity)).trans ?_)
    split
    · exact min_le_left _ _
    exact le_rfl
  · intro x hx hg hr
    have hnorm:‖x.1- v‖< U:=by
      have he:=(radius_norm x).trans_lt (hr.trans hR)
      exact lt_of_le_of_ne hx.1 (fun h↦he.ne (congrArg (· ^ 2) h))
    exact ⟨(hbud x hx).inside hx hnorm hβ hW hZ hw hη hκ.le hL hg,
      hj x hx _ _ _ le_rfl (Or.inl le_rfl)⟩
  intro y hy he hr
  refine ⟨radius y.1,by simp [radius],fun x _↦(sq_nonneg _).trans (radius_norm x),
    hρ y.1,A,d,hA.le,hd',?_⟩
  intro x hx ha hg
  obtain ⟨hv,hout⟩:=hA' x y hx.1 hy.1 he hr ha
  exact ⟨(hbud x hx).inside hx hv hβ hW hZ hw hη hκ.le hL hg,
    hj x hx _ _ _ (by norm_num) (Or.inr ⟨le_rfl,hout⟩)⟩
end Lift
section Cube
variable {N:Type*} [DecidableEq N] {W:Type*} [AddCommGroup W] [Module ℝ W]
/-- The coefficient of a vertex function after changing to subset coordinates. -/
noncomputable def alt (s:Finset N) (v:Finset N→ W):W :=
  ∑ t∈ s.powerset,((-1:ℝ)^(s.card-t.card))• v t
lemma alt_insert {i:N} {s:Finset N} (hi:i∉ s) (v:Finset N→ W) :
    alt (insert i s) v= alt s (fun t↦v (insert i t))- alt s v:=by
  unfold alt
  rw [Finset.sum_powerset_insert hi,Finset.card_insert_of_notMem hi]
  have he:∀ t∈ s.powerset,i∉ t:=fun t ht hi'↦hi (Finset.mem_powerset.mp ht hi')
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.card_insert_of_notMem (he t ht),Nat.add_sub_add_right,
    Nat.succ_sub (Finset.card_le_card (Finset.mem_powerset.mp ht)),pow_succ]
  simp
  abel
omit [DecidableEq N] in
lemma alt_empty (v:Finset N→ W):alt ∅ v= v ∅ := by simp [alt]
omit [DecidableEq N] in
lemma alt_sum (s:Finset N) (v:Finset N→ W) :
    alt s (fun t↦∑ a∈ t.powerset,v a)= v s:=by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty => simp [alt_empty]
  | @insert i s hi ih =>
    rw [alt_insert hi]
    have he:alt s (fun t↦∑ a∈(insert i t).powerset,v a) =
        alt s (fun t↦∑ a∈ t.powerset,v a)+ alt s (fun t↦∑ a∈ t.powerset,v (insert i a)):=by
      unfold alt
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t ht
      dsimp only
      rw [Finset.sum_powerset_insert (show i∉ t from
        fun h↦hi (Finset.mem_powerset.mp ht h)),smul_add]
    rw [he,add_sub_cancel_left]
    exact ih (fun a↦v (insert i a))
omit [DecidableEq N] in
lemma sum_alt (s:Finset N) (v:Finset N→ W) :
    ∑ t∈ s.powerset,alt t v= v s:=by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty => simp [alt_empty]
  | @insert i s hi ih =>
    rw [Finset.sum_powerset_insert hi,← Finset.sum_add_distrib,
      ← ih (fun a↦v (insert i a))]
    apply Finset.sum_congr rfl
    intro t ht
    rw [alt_insert (show i∉ t from fun h↦hi (Finset.mem_powerset.mp ht h))]
    abel
omit [DecidableEq N] in
noncomputable def coeff (s:Finset N):(Finset N→ W) →ₗ[ℝ] W where
  toFun:=alt s
  map_add' x y:=by simp [alt,smul_add,Finset.sum_add_distrib]
  map_smul' c x:=by
    simp only [alt,Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl (fun _ _↦smul_comm _ _ _)
variable {V:Type*} [Z2 V]
omit [Module ℝ W] in
lemma mix_perm {d d':List V} (h:List.Perm d d') (v:V→ W) (x:V) :
    mix d v x= mix d' v x:=by
  induction h generalizing x with
  | nil => rfl
  | cons a h ih => rw [mix_cons,mix_cons,ih,ih]
  | swap a b d =>
    rw [mix_cons,mix_cons,mix_cons,mix_cons,mix_cons,mix_cons,add_right_comm x a b]
    abel
  | trans _ _ ih ih' => exact (ih x).trans (ih' x)
omit [Module ℝ W] in
lemma shift_expand (s:Finset N) (d:N→ V) (v:V→ W) (x:V) :
    ∑ t∈ s.powerset,mix (t.toList.map d) v x= v (x+∑ j∈ s,d j):=by
  induction s using Finset.induction_on generalizing x with
  | empty => simp [mix]
  | @insert i s hi ih =>
    rw [Finset.sum_powerset_insert hi,← Finset.sum_add_distrib,Finset.sum_insert hi,
      ← add_assoc,← ih]
    apply Finset.sum_congr rfl
    intro t ht
    have h:i∉ t:=fun h↦hi (Finset.mem_powerset.mp ht h)
    rw [mix_perm ((Finset.toList_insert h).map d),List.map_cons,mix_cons]
    abel
def active (Q:Finset (Finset N)) (s:Finset N) :=
  Q.filter (fun b↦b⊆ s)
def covers (Q:Finset (Finset N)) (s:Finset N) :=
  Q.powerset.filter (fun t↦t.biUnion id= s)
omit [Module ℝ W] in
lemma sum_covers (Q:Finset (Finset N)) (s:Finset N) (f:Finset (Finset N)→ W) :
    ∑ a∈ s.powerset,∑ t∈ covers Q a,f t=∑ t∈(active Q s).powerset,f t:=by
  unfold covers
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_ite_eq]
  rw [← Finset.sum_filter]
  congr 1
  ext t
  simp only [Finset.mem_filter,Finset.mem_powerset,active,
    Finset.biUnion_subset_iff_forall_subset,id_eq]
  constructor
  · exact fun h i hi↦Finset.mem_filter.mpr ⟨h.1 hi,h.2 i hi⟩
  intro h
  exact ⟨fun _ hi↦(Finset.mem_filter.mp (h hi)).1,
    fun _ hi↦(Finset.mem_filter.mp (h hi)).2⟩
/-- The alternating sum on a possibly nonlinear cube is the sum of
ordinary mixed differences indexed by all covers of its coordinates. -/
lemma alt_cover (Q:Finset (Finset N)) (s:Finset N) (d:Finset N→ V)
    (v:V→ W) (x:V) :
    alt s (fun a↦v (x+∑ b∈ active Q a,d b)) =
      ∑ t∈ covers Q s,mix (t.toList.map d) v x:=by
  have he (a:Finset N) :
      v (x+∑ b∈ active Q a,d b) =
        ∑ c∈ a.powerset,∑ t∈ covers Q c,mix (t.toList.map d) v x:=by
    rw [sum_covers,shift_expand]
  simp_rw [he]
  exact alt_sum _ _
omit [Module ℝ W] in
lemma cover_degree {Q t:Finset (Finset N)} {s:Finset N} (ht:t∈ covers Q s) :
    s.card≤∑ b∈ t,b.card:=by
  rw [← (Finset.mem_filter.mp ht).2]
  exact Finset.card_biUnion_le
def atoms (s:Finset N):=s.image (fun i↦({i}:Finset N))
variable [Fintype N]
def faces (N:Type*) [Fintype N] [DecidableEq N]:Finset (Finset N) :=
  Finset.univ.erase ∅
lemma active_faces (s:Finset N):active (faces N) s= s.powerset.erase ∅ := by
  ext b
  simp [active,faces]
lemma atoms_cover (s:Finset N):atoms s∈ covers (faces N) s:=by
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,?_⟩
  · intro b hb
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hb
    simp [faces]
  ext i
  simp [Finset.mem_biUnion,atoms]
lemma extra_cover {s:Finset N} {t:Finset (Finset N)}
    (ht:t∈(covers (faces N) s).erase (atoms s)) :
    ∃ b∈ t,2≤ b.card:=by
  obtain ⟨hne,ht'⟩:=Finset.mem_erase.mp ht
  obtain ⟨hsub,hall⟩:=Finset.mem_filter.mp ht'
  by_contra! hn
  have hsingle (b:Finset N) (hb:b∈ t):∃ i,b={i}:=by
    have he:=Finset.nonempty_iff_ne_empty.mpr
      (Finset.mem_erase.mp ((Finset.mem_powerset.mp hsub) hb)).1
    exact Finset.card_eq_one.mp (by have:=hn b hb; have:=Finset.card_pos.mpr he; omega)
  apply hne
  rw [← hall]
  ext b
  constructor
  · intro hb
    obtain ⟨i,rfl⟩:=hsingle b hb
    exact Finset.mem_image.mpr ⟨i,Finset.mem_biUnion.mpr ⟨_,hb,Finset.mem_singleton_self _⟩,rfl⟩
  intro hb
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hb
  obtain ⟨b,hb,hbi⟩:=Finset.mem_biUnion.mp hi
  obtain ⟨j,rfl⟩:=hsingle b hb
  rw [Finset.mem_singleton.mp hbi]
  exact hb
omit [Fintype N] in
lemma atoms_perm (s:Finset N) :
    (atoms s).toList.Perm (s.toList.map (fun i↦({i}:Finset N))):=by
  apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
    (List.Nodup.map Finset.singleton_injective (Finset.nodup_toList _))).mpr
  simp [atoms]
noncomputable def cube (x:V) (d:Finset N→ V) (s:Finset N) :=
  x+∑ b∈ s.powerset.erase ∅,d b
lemma alt_extra (s:Finset N) (d:Finset N→ V) (v:V→ W) (x:V) :
    alt s (v∘ cube x d)- mix (s.toList.map (fun i↦d {i})) v x =
      ∑ t∈(covers (faces N) s).erase (atoms s),mix (t.toList.map d) v x:=by
  rw [Finset.sum_erase_eq_sub (atoms_cover s),mix_perm ((atoms_perm s).map d),List.map_map]
  have he:=alt_cover (faces N) s d v x
  simp_rw [active_faces] at he
  exact congrArg (· - mix (s.toList.map (fun i↦d {i})) v x) he
/-- Use two cubes indexed by a sign and a subset. The empty coefficient
has weight r as it is an extra translation,not a position of order one. -/
abbrev Pair (N:Type*):=Bool × Finset N
noncomputable def shape (r:ℝ) (i:Pair N):(Pair N→ W) →ₗ[ℝ] W where
  toFun p:=(r^(max 1 i.2.card))⁻¹• alt i.2 (fun t↦p (i.1,t))
  map_add' p q:=by simp [alt,smul_add,Finset.sum_add_distrib]
  map_smul' c p:=by
    simp only [alt,Pi.smul_apply,RingHom.id_apply,Finset.smul_sum,smul_comm c]
 
noncomputable def unpack (r:ℝ) (p:Pair N→ W) (i:Pair N):W :=
  ∑ b∈ i.2.powerset,r^(max 1 b.card)• p (i.1,b)
omit [Fintype N] [DecidableEq N] in
lemma unpack_shape {r:ℝ} (hr:r≠0) (p:Pair N→ W) :
    unpack r (fun i↦shape r i p)= p:=by
  funext i
  simp only [unpack,shape,LinearMap.coe_mk,AddHom.coe_mk,
    smul_inv_smul₀ (pow_ne_zero _ hr)]
  exact sum_alt i.2 (fun t↦p (i.1,t))
omit [Fintype N] [DecidableEq N] in
lemma shape_unpack {r:ℝ} (hr:r≠0) (p:Pair N→ W) (i:Pair N) :
    shape r i (unpack r p)= p i:=by
  change (r^ max 1 i.2.card)⁻¹ •
    alt i.2 (fun t↦∑ b∈ t.powerset,r^(max 1 b.card)• p (i.1,b))= p i
  rw [alt_sum _ (fun b↦r^(max 1 b.card)• p (i.1,b)),inv_smul_smul₀ (pow_ne_zero _ hr)]
variable [Z38 ℝ V] {r U Z L:ℝ} {o e:Pair N→ V} {z:ℝ × ℝ}
omit [DecidableEq N] in
lemma pair_compact [Z30 ℝ V] (hr:r≠0) :
    IsCompact (region r o e (shape r) z U Z L):=by
  apply region_compact _ (unpack_shape hr)
  unfold unpack
  fun_prop
noncomputable def linearSteps (d:N→ V) (s:Finset N):V :=
  if s.card=1 then ∑ i∈ s,d i else 0
omit [Fintype N] [DecidableEq N] [Z38 ℝ V] in
lemma linearSteps_sum (d:N→ V) (s:Finset N) :
    ∑ b∈ s.powerset,linearSteps d b=∑ i∈ s,d i:=by
  classical
  induction s using Finset.induction_on with
  | empty => simp [linearSteps]
  | @insert i s hi ih =>
    rw [Finset.sum_powerset_insert hi,ih,Finset.sum_insert hi,add_comm]
    congr 1
    rw [Finset.sum_eq_single_of_mem ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))]
    · simp [linearSteps]
    intro t ht hn
    have hit:i∉ t:=fun h↦hi (Finset.mem_powerset.mp ht h)
    simp [linearSteps,Finset.card_insert_of_notMem hit,hn]
noncomputable def plain (m:Bool→ V) (d:Bool→ N→ V) (i:Pair N) :=
  m i.1+∑ j∈ i.2,d i.1 j
noncomputable def direction (a:Bool→ V) (i:Pair N):=a i.1
noncomputable def adjust (r:ℝ) (d:N→ V) (P:Finset N→ V) (b:Finset N) :=
  linearSteps d b+ r^b.card• P b
omit [Fintype N] in
lemma adjust_sum (d:N→ V) (P:Finset N→ V) (s:Finset N) :
    ∑ b∈ s.powerset.erase ∅,adjust r d P b =
      (∑ j∈ s,d j)+(∑ b∈ s.powerset,r^(max 1 b.card)• P b)- r• P ∅ := by
  unfold adjust
  rw [Finset.sum_add_distrib,Finset.sum_erase_eq_sub (Finset.mem_powerset.mpr
    (Finset.empty_subset _)),linearSteps_sum]
  have he:(∑ b∈ s.powerset.erase ∅,r^b.card• P b) =
      ∑ b∈ s.powerset.erase ∅,r^(max 1 b.card)• P b:=by
    apply Finset.sum_congr rfl
    intro b hb
    rw [max_eq_right (Finset.card_pos.mpr
      (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hb).1))]
  rw [he,Finset.sum_erase_eq_sub (Finset.mem_powerset.mpr (Finset.empty_subset _))]
  simp [linearSteps,add_sub_assoc]
variable {m a:Bool→ V} {d:Bool→ N→ V} {x:Stage (Pair N) V}
omit [Fintype N] in
lemma pair_cube (hr:r≠0) (b:Bool) :
    let P:=fun t↦shape r (b,t) (defect r (plain m d) (direction a) x)
    (fun t↦x.2.1 (b,t)) =
      cube (m b+ r•(x.2.2.1+ x.2.2.2• a b)+ r• P ∅) (adjust r (d b) P):=by
  intro P
  funext t
  have he:=congrFun (unpack_shape hr (defect r (plain m d) (direction a) x)) (b,t)
  change (∑ s∈ t.powerset,r^(max 1 s.card)• P s) =
    x.2.1 (b,t)-(m b+(∑ j∈ t,d b j)+ r•(x.2.2.1+ x.2.2.2• a b)) at he
  unfold cube
  rw [adjust_sum,he]
  abel
end Cube
section SmoothCube
variable {X:Type} [Z2 X] [Z7 ℝ X]
  {Y:Type} [Z2 Y] [Z7 ℝ Y]
noncomputable def reach (d:List X):ℝ:=(d.map (‖·‖)).sum
omit [Z7 ℝ X] in
lemma reach_cons (h:X) (d:List X):reach (h :: d)=‖h‖+ reach d:=rfl
omit [Z7 ℝ X] in
lemma reach_nonneg (d:List X):0≤ reach d:=by
  induction d with
  | nil => exact le_rfl
  | cons a d ih => exact add_nonneg (Z8 _) ih
omit [Z7 ℝ X] in
lemma reach_shift {x y z h:X} {d:List X} (hy:‖y- x‖≤‖h‖)
    (hz:‖z- y‖≤ reach d):‖z- x‖≤ reach (h :: d):=by
  rw [← sub_add_sub_cancel z y x,reach_cons,add_comm ‖h‖]
  exact (norm_add_le _ _).trans (add_le_add hz hy)
lemma mix_deriv {d:List X} {v:X→ Y} {x:X}
    (h:∀ y,‖y- x‖≤ reach d→ DifferentiableAt ℝ v y) :
    HasFDerivAt (mix d v) (mix d (Z3 ℝ v) x) x:=by
  induction d generalizing x with
  | nil => exact (h x (by simp [reach])).hasFDerivAt
  | cons a d ih =>
    have h₁:=ih (x:=x+a) (fun y hy↦h y (reach_shift (by simp) hy))
    have h₂:=ih (x:=x) (fun y hy↦h y (reach_shift (by simp) hy))
    rw [mix_cons]
    exact (h₁.comp x ((hasFDerivAt_id (𝕜:=ℝ) x).add_const a)).sub h₂
lemma mix_smooth {d:List X} {v:X→ Y} {x:X}
    (h:∀ y,‖y- x‖≤ reach d→ Z6 ℝ d.length v y ∧
      ‖Z10 ℝ d.length v y‖≤ C) :
    ‖mix d v x‖≤ C*(d.map (‖·‖)).prod:=by
  induction d generalizing Y x with
  | nil =>
    simpa [mix] using (h x (by simp [reach])).2
  | cons a d ih =>
    let S:=Z13 x ‖a‖
    have hc (y:X) (hy:y∈ S) (z:X) (hz:‖z- y‖≤ reach d) :=
      h z (reach_shift (by rw [← Z5]; exact hy) hz)
    have hd (y:X) (hy:y∈ S) :
        HasFDerivAt (mix d v) (mix d (Z3 ℝ v) y) y:=by
      apply mix_deriv
      intro z hz
      exact (hc y hy z hz).1.differentiableAt (by simp)
    have he (y:X) (hy:y∈ S) :
        ‖Z3 ℝ (mix d v) y‖≤ C*(d.map (‖·‖)).prod:=by
      rw [(hd y hy).fderiv]
      apply ih
      intro z hz
      obtain ⟨h₁,h₂⟩:=hc y hy z hz
      rw [norm_iteratedFDeriv_fderiv]
      exact ⟨h₁.fderiv_right (by simp),h₂⟩
    have hg:=(convex_closedBall x ‖a‖).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy↦(hd y hy).differentiableAt) he
      (mem_closedBall_self (Z8 a))
      (show x+ a∈ S by simp [S,Z17,Z5])
    rw [mix_cons,List.map_cons,List.prod_cons]
    simpa only [add_sub_cancel_left,Z14,mul_comm,mul_left_comm] using hg
variable {N:Type*} [DecidableEq N] {t:Finset (Finset N)} {d:Finset N→ X}
  {r B Λ:ℝ}
omit [Z7 ℝ X] [DecidableEq N] in
lemma reach_steps {R:ℝ} (hd:∀ b∈ t,‖d b‖≤ R) :
    reach (t.toList.map d)≤ t.card* R:=by
  unfold reach
  rw [List.map_map,Finset.sum_map_toList]
  simpa using Finset.sum_le_sum (s:=t) (f:=fun b↦‖d b‖) (g:=fun _↦R) hd
omit [Z7 ℝ X] [DecidableEq N] in
lemma steps_prod (hd:∀ b∈ t,‖d b‖≤ B* r^b.card) :
    ((t.toList.map d).map (‖·‖)).prod≤ B^t.card* r^(∑ b∈ t,b.card):=by
  rw [List.map_map,Finset.prod_map_toList]
  have he:=Finset.prod_le_prod (s:=t) (f:=fun b↦‖d b‖) (g:=fun b↦B* r^b.card)
    (fun _ _↦Z8 _) hd
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_pow_eq_pow_sum] at he
  exact he
omit [Z7 ℝ X] in
lemma step_radius [Fintype N] {s:Finset N} (ht:t∈ covers (faces N) s)
    (hr:0≤ r) (hr':r≤1) (hB:0≤ B)
    (hd:∀ b,b ≠ ∅ → ‖d b‖≤ B* r^b.card) :
    t.card≤∑ b∈ t,b.card∧ reach (t.toList.map d)≤ t.card*(B*r):=by
  have hb (b) (h:b∈ t):b ≠ ∅ :=
    (Finset.mem_erase.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1 h)).1
  have he (b) (h:b∈ t):=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (hb b h))
  constructor
  · simpa using Finset.sum_le_sum (s:=t) (f:=fun _↦1) (g:=Finset.card) he
  apply reach_steps
  intro b h
  refine (hd b (hb b h)).trans (Z0 ?_ hB)
  simpa using pow_le_pow_of_le_one hr hr' (show 1≤ b.card from he b h)
variable [Fintype N]
lemma cube_smooth {v:X→ Y} {x:X} (s:Finset N)
    (hr:0≤ r) (hB:1≤ B) (hC:0≤ C) (hΛ:1≤Λ) (hl:Λ*r≤1)
    (hd:∀ b,b ≠ ∅ → ‖d b‖≤ B* r^b.card)
    (hv:∀ y,‖y- x‖≤ Fintype.card (Finset N)*(B*r) →
      ∀ n≤ Fintype.card (Finset N),Z6 ℝ (↑n) v y ∧
        ‖Z10 ℝ n v y‖≤ C*Λ^n) :
    ‖alt s (v∘ cube x d)‖ ≤
      Fintype.card (Finset (Finset N))*(C* B^Fintype.card (Finset N)*(Λ*r)^s.card):=by
  let T:=covers (faces N) s
  let K:=C* B^Fintype.card (Finset N)*(Λ*r)^s.card
  have hB₀:0≤ B:=zero_le_one.trans hB
  have hΛ₀:0≤Λ:=zero_le_one.trans hΛ
  have hr':r≤1:=(Z22 hr hΛ).trans hl
  have hb (t:Finset (Finset N)) (ht:t∈ T):‖mix (t.toList.map d) v x‖≤ K:=by
    let j:=∑ b∈ t,b.card
    have ht':=Finset.card_le_univ t
    obtain ⟨hdeg,hreach⟩:=step_radius ht hr hr' hB₀ hd
    have hd':=steps_prod (t:=t) (B:=B) (r:=r) (d:=d) (fun b h↦hd b
      (Finset.mem_erase.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1 h)).1)
    have he:reach (t.toList.map d)≤ Fintype.card (Finset N)*(B*r) :=
      hreach.trans (Z1 (Nat.cast_le.mpr ht') (by positivity))
    calc
      _≤ C*Λ^t.card*((t.toList.map d).map (‖·‖)).prod:=by
        apply mix_smooth
        intro y hy
        rw [List.length_map,Finset.length_toList]
        exact hv y (hy.trans he) t.card ht'
      _≤ C*Λ^t.card*(B^t.card* r^j) :=
        Z0 hd' (by positivity)
      _≤ C*Λ^j*(B^Fintype.card (Finset N)* r^j) :=
        mul_le_mul (Z0 (pow_le_pow_right₀ hΛ hdeg) hC)
          (Z1 (pow_le_pow_right₀ hB ht') (by positivity))
          (by positivity) (by positivity)
      _= C* B^Fintype.card (Finset N)*(Λ*r)^j:=by rw [mul_pow]; ring
      _≤ K:=Z0
        (pow_le_pow_of_le_one (by positivity) hl (cover_degree ht)) (by positivity)
  have he:=alt_cover (faces N) s d v x
  simp_rw [active_faces] at he
  rw [show alt s (v∘ cube x d)= _ from he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hb).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact Z1 (Nat.cast_le.mpr (Finset.card_le_univ _))
    (by unfold K; positivity)
end SmoothCube
section RoughCube
variable {X:Type} [Z2 X] [Z7 ℝ X]
  {Y:Type} [Z2 Y] {r B δ:ℝ}
omit [Z7 ℝ X] in
lemma nstep_norm (n:ℕ) (a:X) (d:List X) (v:X→ Y) (x:X)
    (hb:∀ j:ℕ,j< n→‖mix (a :: d) v (x+ j• a)‖≤ C) :
    ‖mix ((n• a) :: d) v x‖≤ n* C:=by
  induction n with
  | zero => simp [mix_cons]
  | succ n ih =>
    have e:=hb n n.lt_succ_self
    specialize ih (fun j hj↦hb _ (Nat.lt_succ_of_lt hj))
    rw [mix_cons] at e ih ⊢
    rw [succ_nsmul,← add_assoc,Nat.cast_succ,add_mul,one_mul,add_comm _ C]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (mix d v (x+n•a)) _).trans (add_le_add e ih)
lemma subdivide (a:X) (hδ:0<δ) :
    ∃ (n:ℕ) (b:X),n• b= a∧‖b‖≤δ∧ n*‖b‖=‖a‖ ∧
      (n:ℝ)≤2/δ* max δ ‖a‖:=by
  let z:=max δ ‖a‖/δ
  have hz:1≤ z:=(one_le_div hδ).2 (Z24 _ _)
  let n := ⌈z⌉₊
  have hn:z≤(n:ℝ):=Nat.le_ceil _
  have hn':0<(n:ℝ):=lt_of_lt_of_le Z25 (hz.trans hn)
  let b:=(n:ℝ)⁻¹• a
  have hb:n• b= a:=by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact smul_inv_smul₀ hn'.ne' _
  have he:(n:ℝ)*‖b‖=‖a‖:=by
    simpa only [Z36,Real.norm_eq_abs,Z23 hn'] using
      congrArg norm (show (n:ℝ)• b= a by rw [Nat.cast_smul_eq_nsmul]; exact hb)
  refine ⟨n,b,hb,?_,he,?_⟩
  · rw [← mul_le_mul_iff_right₀ hn',he]
    exact (Z26 _ _).trans ((Z44 hδ).mp hn)
  · calc
      _≤ z+1:=(Nat.ceil_lt_add_one (zero_le_one.trans hz)).le
      _≤2*z:=by linarith
      _= _:=by unfold z; ring
lemma mix_split {d:List X} {v:X→ Y} {x:X} (hδ:0<δ) (hC:0≤ C)
    (hb:∀ y,‖y-x‖≤ reach d→∀ l:List X,l.length= d.length →
      (∀ a∈ l,‖a‖≤δ)→‖mix l v y‖≤ C) :
    ‖mix d v x‖≤(2/δ)^d.length*(d.map (fun a↦max δ ‖a‖)).prod* C:=by
  induction d generalizing v x with
  | nil => simpa using hb x (by simp [reach]) [] rfl (by simp)
  | cons a d ih =>
    obtain ⟨n,b,e,hb',he,hn⟩:=subdivide a hδ
    let p:=(d.map (fun a↦max δ ‖a‖)).prod
    have hp:0≤ p:=List.prod_nonneg (by
      intro y hy
      obtain ⟨z,_,rfl⟩:=List.mem_map.mp hy
      exact le_max_of_le_left hδ.le)
    have hs (j:ℕ) (hj:j< n) :
        ‖mix (b :: d) v (x+j•b)‖≤(2/δ)^d.length* p* C:=by
      have hy:‖x+j•b-x‖≤‖a‖:=by
        rw [add_sub_cancel_left,← he]
        exact norm_nsmul_le.trans (Z1 (Nat.cast_le.mpr hj.le)
          (Z8 _))
      rw [← mix_comm]
      apply ih
      intro y hz l hl h
      rw [mix_comm]
      exact hb y (reach_shift hy hz) (b::l) (by simp [hl]) (by simpa using And.intro hb' h)
    rw [← e] at hn ⊢
    refine (nstep_norm _ _ _ _ _ hs).trans ?_
    rw [List.length_cons,List.map_cons,List.prod_cons,pow_succ]
    refine (Z1 hn (by positivity:0≤(2/δ)^d.length* p* C)).trans ?_
    unfold p
    exact le_of_eq (by ring)
omit [Z7 ℝ X] in
lemma tiny_prod {d:List X} (hδ:0<δ) (hl:δ≤ r) (hB:1≤ B)
    (hd:∀ a∈ d,‖a‖≤ B*r) (ha:∃ a∈ d,‖a‖≤ B*δ) :
    (d.map (fun a↦max δ ‖a‖)).prod≤ B^d.length*δ* r^(d.length-1):=by
  classical
  obtain ⟨a,ha,he⟩:=ha
  have hp:=List.perm_cons_erase ha
  rw [hp.length_eq,(hp.map (fun a↦max δ ‖a‖)).prod_eq,List.map_cons,List.prod_cons,
    List.length_cons,Nat.add_sub_cancel]
  have hh:∀ b∈ d.erase a,max δ ‖b‖≤ B*r:=fun b hb ↦
    max_le (hl.trans (Z22 (hδ.le.trans hl) hB))
      (hd b (List.mem_of_mem_erase hb))
  have ht:((d.erase a).map (fun b↦max δ ‖b‖)).prod≤(B*r)^(d.erase a).length:=by
    generalize d.erase a= l at hh ⊢
    induction l with
    | nil => simp
    | cons b l ih =>
      rw [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
      apply mul_le_mul (hh _ List.mem_cons_self) (ih (fun c hc↦hh _ (by simp [hc])))
      · exact List.prod_nonneg (by simp only [List.forall_mem_map]; intros; exact le_max_of_le_left hδ.le)
      · exact Z31 (zero_le_one.trans hB) (hδ.le.trans hl)
  refine (mul_le_mul (max_le (Z22 hδ.le hB) he) ht
    (List.prod_nonneg (by simp only [List.forall_mem_map]; intros; exact le_max_of_le_left hδ.le))
    (Z31 (zero_le_one.trans hB) hδ.le)).trans ?_
  rw [mul_pow,pow_succ]
  exact le_of_eq (by ring)
lemma mix_tiny {d:List X} {v:X→ Y} {x:X} {j:ℕ}
    (hδ:0<δ) (hl:δ≤ r) (hB:1≤ B) (hC:0≤ C)
    (hd:∀ a∈ d,‖a‖≤ B*r) (ha:∃ a∈ d,‖a‖≤ B*δ)
    (hj:j+1≤ d.length)
    (hb:∀ y,‖y-x‖≤ reach d→∀ l:List X,l.length= j+1 →
      (∀ a∈ l,‖a‖≤δ)→‖mix l v y‖≤ C) :
    ‖mix d v x‖≤2^d.length* B^(j+1)*(r/δ)^j* C:=by
  induction d using (measure (List.length (α:=X))).wf.induction generalizing x with
  | _ d ih =>
    have hr:=hδ.trans_le hl
    have hB':=zero_lt_one.trans_le hB
    rcases hj.eq_or_lt with e|e
    · have h:=mix_split (d:=d) (v:=v) (x:=x) hδ hC (by rw [← e]; exact hb)
      refine h.trans ((Z1
        (Z0 (tiny_prod hδ hl hB hd ha) (by positivity)) hC).trans ?_)
      rw [← e,Nat.add_sub_cancel,div_pow,div_pow,pow_succ δ]
      exact le_of_eq (by field_simp)
    obtain ⟨a,ds,hp,ha'⟩:∃ a ds,d.Perm (a :: ds)∧∃ b∈ ds,‖b‖≤ B*δ:=by
      match d with
      | [] => simp at ha
      | a :: [] => simp at e
      | a :: b :: t =>
        rcases ha with ⟨c,hc,hc'⟩
        rcases List.mem_cons.mp hc with he|he
        · subst c
          exact ⟨b,a::t,List.Perm.swap _ _ _,a,List.mem_cons_self,hc'⟩
        exact ⟨a,b::t,List.Perm.refl _,c,he,hc'⟩
    have hh:reach d= reach (a::ds):=(hp.map _).sum_eq
    have hs:=hp.length_eq
    rw [List.length_cons] at hs
    have H (y:X) (hy:‖y-x‖≤‖a‖) :
        ‖mix ds v y‖≤2^ds.length* B^(j+1)*(r/δ)^j* C:=by
      apply ih ds (show ds.length< d.length by omega) (fun b he↦hd _ (hp.mem_iff.mpr (by simp [he]))) ha' (by omega)
      intro z hz
      exact hb z (hh.symm ▸ reach_shift hy hz)
    rw [mix_perm hp,mix_cons,hs,pow_succ]
    have h:=(Z40 _ _).trans (add_le_add (H (x+a) (by simp)) (H x (by simp)))
    exact h.trans (le_of_eq (by ring))
/-- It suffices to control lower orders at just one fine scale. -/
lemma mix_sparse {N:Type*} [DecidableEq N] [Fintype N]
    {t:Finset (Finset N)} {d:Finset N→ X} {v:X→ Y} {x:X}
    (ht:t∈ covers (faces N) Finset.univ)
    (hr:0< r) (hr':r≤1) (hB:1≤ B) (hC:0≤ C)
    (hd:∀ b,b ≠ ∅ → ‖d b‖≤ B* r^b.card)
    (hb:∀ y,‖y-x‖≤ reach (t.toList.map d)→∀ l:List X,l.length= t.card →
      (∀ a∈ l,‖a‖≤ r^Fintype.card N) →
      ‖mix l v y‖≤ C*(r^Fintype.card N)^(t.card-1)) :
    ‖mix (t.toList.map d) v x‖≤(2*B)^t.card* C:=by
  let u:=r^Fintype.card N
  have hu:0< u:=pow_pos hr _
  have hB₀:=zero_lt_one.trans_le hB
  have hp:((t.toList.map d).map (fun a↦max u ‖a‖)).prod≤ B^t.card* u:=by
    rw [List.map_map,Finset.prod_map_toList]
    have he (b:Finset N) (h:b∈ t) :
        max u ‖d b‖≤ B*r^b.card:=by
      have hn:=(Finset.mem_erase.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1 h)).1
      exact max_le ((pow_le_pow_of_le_one hr.le hr' (Finset.card_le_univ b)).trans
        (Z22 (by positivity) hB)) (hd b hn)
    have hh:=Finset.prod_le_prod (s:=t) (f:=fun b↦max u ‖d b‖)
      (g:=fun b↦B*r^b.card) (fun _ _↦le_max_of_le_left hu.le) he
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_pow_eq_pow_sum] at hh
    have hj:=cover_degree ht
    rw [Finset.card_univ] at hj
    exact hh.trans (Z0 (pow_le_pow_of_le_one hr.le hr' hj)
      (by positivity))
  have hs:=mix_split (d:=t.toList.map d) (v:=v) (x:=x) hu
    (show 0≤ C* u^(t.card-1) by positivity)
    (by rw [List.length_map,Finset.length_toList]; exact hb)
  rw [List.length_map,Finset.length_toList] at hs
  refine hs.trans ((Z1
    (Z0 hp (by positivity:0≤(2/u)^t.card))
    (by positivity:0≤ C* u^(t.card-1))).trans ?_)
  rw [div_pow,mul_pow]
  have he:u* u^(t.card-1)≤ u^t.card:=by
    cases t.card with
    | zero => simpa using (pow_le_one₀ hr.le hr' (n:=Fintype.card N))
    | succ k => simp [pow_succ']
  calc
    _=2^t.card* B^t.card* C/ u^t.card*(u* u^(t.card-1)):=by ring
    _≤2^t.card* B^t.card* C/ u^t.card* u^t.card :=
      Z0 he (by positivity)
    _= _:=div_mul_cancel₀ _ (by positivity)
/-- Bounds on a weighted profile before changing the affine cube. -/
structure Fine (v:X→ Y) (S:Set X) (n j:ℕ) (r γ C A:ℝ):Prop where
  large:∀ y∈ S,∀ l:List X,l.length= j+1→∀ θ:ℝ,0<θ→θ≤1 →
    (∀ a∈ l,‖a‖≤θ*r)→‖mix l v y‖≤ C*θ^j*θ^γ
  small:∀ y∈ S,∀ l:List X,0< l.length→ l.length≤ j →
    (∀ a∈ l,‖a‖≤ r^n)→‖mix l v y‖≤ A*(r^n)^(l.length-1)
variable {n j:ℕ} {γ θ:ℝ} {v:X→ Y} {x:X} {S:Set X}
lemma Fine.tiny (hv:Fine v S n j r γ C A) {d:List X}
    (hr:0< r) (hB:1≤ B) (hC:0≤ C) (hθ:0<θ) (hθ':θ≤1)
    (hd:∀ a∈ d,‖a‖≤ B*r) (ha:∃ a∈ d,‖a‖≤ B*(θ*r))
    (hj:j+1≤ d.length) (hs:∀ y,‖y-x‖≤ reach d→ y∈ S) :
    ‖mix d v x‖≤(2*B)^d.length*(C*θ^γ):=by
  have he:=mix_tiny (v:=v) (x:=x) (mul_pos hθ hr)
    (Z19 hr.le hθ') hB (show 0≤ C*θ^j*θ^γ by positivity)
    hd ha hj (fun y hy l hl↦hv.large y (hs y hy) l hl θ hθ hθ')
  refine he.trans ?_
  rw [mul_pow,div_pow,mul_pow]
  have hb:=pow_le_pow_right₀ hB hj
  calc
    _=2^d.length* B^(j+1)*(C*θ^γ):=by field_simp
    _≤ _:=Z1 (Z0 hb (by positivity))
      (by positivity)
variable {N:Type*} [DecidableEq N] [Fintype N]
lemma Fine.extra [Z7 ℝ Y] (hv:Fine v S (Fintype.card N) j r γ C A)
    {d:Finset N→ X}
    (hr:0< r) (hr':r≤1) (hB:1≤ B) (hC:0≤ C) (hA:0≤ A)
    (hd:∀ b,b ≠ ∅ → ‖d b‖≤ B* r^b.card)
    (hs:∀ y,‖y-x‖≤ Fintype.card (Finset N)*(B*r)→ y∈ S) :
    ‖alt Finset.univ (v∘ cube x d) -
      mix (Finset.univ.toList.map (fun i↦d {i})) v x‖ ≤
      Fintype.card (Finset (Finset N))*((2*B)^Fintype.card (Finset N)*(A+ C* r^γ)):=by
  let T:=(covers (faces N) Finset.univ).erase (atoms Finset.univ)
  let K:=(2*B)^Fintype.card (Finset N)*(A+ C* r^γ)
  have hB₀:=zero_lt_one.trans_le hB
  have H (t:Finset (Finset N)) (ht:t∈ T):‖mix (t.toList.map d) v x‖≤ K:=by
    obtain ⟨b,hb,hb'⟩:=extra_cover ht
    have ht':=(Finset.mem_erase.mp ht).2
    have hcard:=Finset.card_le_univ t
    have hsub (a:Finset N) (ha:a∈ t):a ≠ ∅ :=
      (Finset.mem_erase.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp ht').1 ha)).1
    have hreach:=(step_radius ht' hr.le hr' hB₀.le hd).2
    have hS (y) (hy:‖y-x‖≤ reach (t.toList.map d)) :=
      hs y (hy.trans (hreach.trans (Z1 (Nat.cast_le.mpr hcard)
        (by positivity))))
    have hpow:=pow_le_pow_right₀ (show 1≤2*B by linarith) hcard
    have he:(t.toList.map d).length= t.card:=by simp
    rcases le_or_gt t.card j with hlow|hhigh
    · have ht₀:=Finset.card_pos.mpr (show t.Nonempty from ⟨b,hb⟩)
      refine (mix_sparse (v:=v) (x:=x) ht' hr hr' hB hA hd ?_).trans
        (mul_le_mul hpow (Z32 (by positivity:0≤ C* r^γ))
          hA (by positivity))
      intro y hy l hl h
      simpa only [hl] using hv.small y (hS y hy) l (hl.symm ▸ ht₀) (hl.symm ▸ hlow) h
    have h₁ (a) (ha:a∈ t.toList.map d):‖a‖≤ B*r:=by
      obtain ⟨c,hc,rfl⟩:=List.mem_map.mp ha
      have hne:=hsub c (Finset.mem_toList.mp hc)
      have hpos:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      exact (hd _ hne).trans (Z0
        (by simpa using pow_le_pow_of_le_one hr.le hr' (show 1≤ c.card from hpos)) hB₀.le)
    have h₂:∃ a∈ t.toList.map d,‖a‖≤ B*(r*r):=by
      refine ⟨d b,List.mem_map_of_mem (Finset.mem_toList.mpr hb),?_⟩
      rw [← sq]
      exact (hd _ (hsub _ hb)).trans (Z0
        (pow_le_pow_of_le_one hr.le hr' hb') hB₀.le)
    have hh:=hv.tiny hr hB hC hr hr' h₁ h₂ (by omega) hS
    rw [he] at hh
    exact hh.trans (mul_le_mul hpow (Z41 hA) (by positivity) (by positivity))
  rw [alt_extra]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum H).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact Z1 (Nat.cast_le.mpr (Finset.card_le_univ _))
    (by unfold K; positivity)
omit [Z7 ℝ X] in
lemma list_reach {d:List X} (hd:∀ a∈ d,‖a‖≤ R):reach d≤ d.length* R:=by
  induction d with
  | nil => simp [reach]
  | cons a d ih =>
    rw [reach_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm _ R]
    exact add_le_add (hd _ List.mem_cons_self) (ih (fun b hb↦hd _ (by simp [hb])))
omit [Z7 ℝ X] in
lemma mix_change {I:Type*} {f g:I→ X} {d:List I} {e:List X}
    (hf:∀ i,‖f i‖≤ R) (hg:∀ i,‖g i‖≤ R)
    (he:∀ a∈ e,‖a‖≤ R)
    (ht:∀ i (l:List X),l.length+1= d.length+ e.length →
      (∀ a∈ l,‖a‖≤ R)→‖mix ((f i- g i)::l) v (x+g i)‖≤ M) :
    ‖mix (d.map f ++ e) v x- mix (d.map g ++ e) v x‖≤ d.length* M:=by
  induction d generalizing e with
  | nil => simp
  | cons a d ih =>
    let l:=d.map f ++ e
    have hh (b) (hb:b∈ l):‖b‖≤ R:=by
      rcases List.mem_append.mp hb with h|h
      · obtain ⟨i,_,rfl⟩:=List.mem_map.mp h
        exact hf i
      exact he b h
    have h₁:=ht a l (by simp [l]; omega) hh
    rw [mix_cons,add_sub_left_comm,add_sub_cancel_right,add_comm (f a)] at h₁
    have h₂:=ih (e:=g a :: e) (by simp [hg]; exact he)
      (fun i t h↦ht i t (by simp at h ⊢; omega))
    rw [mix_perm List.perm_middle,mix_perm List.perm_middle] at h₂
    rw [List.map_cons,List.map_cons,List.cons_append,List.cons_append,List.length_cons,
      Nat.cast_succ,add_mul,one_mul,add_comm _ M]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (mix (g a :: l) v x) _).trans (add_le_add ?_ h₂)
    rw [mix_cons,mix_cons,sub_sub_sub_cancel_right]
    exact h₁
lemma Fine.affine {I:Type*} {f g:I→ X} {u:X} (d:List I)
    (hv:Fine v S n j r γ C A) (hr:0< r) (hB:1≤ B) (hC:0≤ C)
    (hθ:0<θ) (hθ':θ≤1) (hj:j+1≤ d.length)
    (hf:∀ i,‖f i‖≤ B*r) (hg:∀ i,‖g i‖≤ B*r)
    (he:∀ i,‖f i- g i‖≤ B*(θ*r)) (hu:‖u‖≤ B*(θ*r))
    (hs:∀ y,‖y-x‖≤(d.length+1:ℝ)*(B*r)→ y∈ S) :
    ‖mix (d.map f) v (x+u)- mix (d.map g) v x‖ ≤
      (d.length+1:ℝ)*((2*B)^(d.length+1)*(C*θ^γ)):=by
  have hB₀:=zero_lt_one.trans_le hB
  have he':B*(θ*r)≤ B*r :=
    Z0 (Z19 hr.le hθ') hB₀.le
  let K:=(2*B)^(d.length+1)*(C*θ^γ)
  have h₁:‖mix (d.map f) v (x+u)- mix (d.map f) v x‖≤ K:=by
    have h (a:X) (ha:a∈ u::d.map f):‖a‖≤ B*r:=by
      rcases List.mem_cons.mp ha with h|h
      · exact h.symm ▸ hu.trans he'
      obtain ⟨i,_,rfl⟩:=List.mem_map.mp h
      exact hf i
    have hh:=hv.tiny (x:=x) hr hB hC hθ hθ' h ⟨u,List.mem_cons_self,hu⟩
      (by simp; omega) (fun y hy↦hs y (by simpa using hy.trans (list_reach h)))
    simpa [K,mix_cons] using hh
  have h₂:‖mix (d.map f) v x- mix (d.map g) v x‖≤ d.length* K:=by
    rw [← List.append_nil (d.map f),← List.append_nil (d.map g)]
    refine mix_change hf hg (by simp) ?_
    intro i l hl ht
    have hl':((f i- g i) :: l).length= d.length:=by simpa using hl
    have h (a:X) (ha:a∈(f i- g i)::l):‖a‖≤ B*r:=by
      rcases List.mem_cons.mp ha with h|h
      · exact h.symm ▸ (he i).trans he'
      exact ht a h
    have hh:=hv.tiny (x:=x+g i) hr hB hC hθ hθ' h
      ⟨_,List.mem_cons_self,he i⟩ (by omega) (fun y hy↦hs y (by
        have hy':=hy.trans (list_reach h)
        rw [hl'] at hy'
        rw [← sub_add_sub_cancel y (x+g i) x,add_mul,one_mul]
        exact (norm_add_le _ _).trans (add_le_add hy' (by simpa using hg i))))
    rw [hl'] at hh
    exact hh.trans (Z1
      (pow_le_pow_right₀ (by linarith:1≤2*B) (Nat.le_succ _)) (by positivity))
  rw [add_mul,one_mul,add_comm _ ((2*B)^(d.length+1)* _)]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (mix (d.map f) v x) _).trans (add_le_add h₁ h₂)
variable {V:Type} [Z2 V] [Z38 ℝ V]
omit [Fintype N] [DecidableEq N] in
lemma adjust_singleton {d:N→ V} {P:Finset N→ V} (i:N) :
    adjust r d P {i}= d i+ r• P {i}:=by
  simp [adjust,linearSteps]
omit [Fintype N] [DecidableEq N] in
lemma adjust_bound {d:N→ V} {P:Finset N→ V} (hr:0< r)
    (hd:∀ i,‖d i‖≤(B-1)*r) (hP:∀ b,‖P b‖≤1) (hB:1≤ B)
    (b:Finset N):‖adjust r d P b‖≤ B*r^b.card:=by
  classical
  have hp:‖r^b.card• P b‖≤ r^b.card:=by
    rw [Z36,Real.norm_eq_abs,Z23 (pow_pos hr _)]
    exact Z9 (by positivity) (hP _)
  refine (norm_add_le _ _).trans ((Z42 hp _).trans ?_)
  by_cases hb:b.card=1
  · obtain ⟨i,rfl⟩:=Finset.card_eq_one.mp hb
    simp [linearSteps]
    linarith only [hd i]
  rw [linearSteps,if_neg hb,norm_zero,zero_add]
  exact Z22 (by positivity) hB
noncomputable def edgeCost (n:ℕ) (B:ℝ):=(n+1:ℝ)*(2*B)^(n+1)
noncomputable def faceCost (n:ℕ) (B:ℝ):=((2:ℕ)^(2^n):ℕ)*(2*B)^(2^n)
noncomputable def room (n:ℕ) (B r:ℝ):=((2:ℕ)^n+(n:ℝ)+1)*(B*r)
lemma Fine.deform [Z7 ℝ Y] {v:V→ Y} {S:Set V} {x:V}
    {d:N→ V} {P:Finset N→ V}
    (hv:Fine v S (Fintype.card N) j r γ C A) (hr:0< r) (hr':r≤1)
    (hB:1≤ B) (hC:0≤ C) (hA:0≤ A) (hθ:0<θ) (hθ':θ≤1)
    (hj:j+1≤ Fintype.card N) (hd:∀ i,‖d i‖≤(B-1)*r) (hP:∀ b,‖P b‖≤θ)
    (hs:∀ y,‖y-x‖≤ room (Fintype.card N) B r→ y∈ S) :
    ‖alt Finset.univ (v∘ cube (x+ r• P ∅) (adjust r d P)) -
      mix (Finset.univ.toList.map d) v x‖ ≤
      faceCost (Fintype.card N) B*(A+ C* r^γ) +
      edgeCost (Fintype.card N) B* C*θ^γ:=by
  let l:=(Finset.univ:Finset N).toList
  let f:=fun i↦adjust r d P {i}
  have hl:l.length= Fintype.card N:=by simp [l]
  have hB₀:=zero_lt_one.trans_le hB
  have ha:=adjust_bound hr hd (fun b↦(hP b).trans hθ') hB
  have hf (i):‖f i‖≤ B*r:=by simpa [f] using ha {i}
  have hg (i):‖d i‖≤ B*r:=(hd i).trans (by linarith)
  have hp (b):‖r• P b‖≤ B*(θ*r):=by
    rw [Z36,Real.norm_eq_abs,Z23 hr,mul_comm θ]
    exact (Z0 (hP b) hr.le).trans
      (Z22 (by positivity) hB)
  have he (i):‖f i- d i‖≤ B*(θ*r):=by
    simpa [f,adjust_singleton] using hp {i}
  have hs₁ (y) (hy:‖y-(x+r• P ∅)‖≤ Fintype.card (Finset N)*(B*r)):y∈ S:=by
    apply hs
    rw [← sub_add_sub_cancel y (x+r• P ∅) x]
    refine (norm_add_le _ _).trans ((add_le_add hy
      (show ‖x+r• P ∅-x‖≤ B*r by
        rw [add_sub_cancel_left]
        exact (hp ∅).trans (Z0 (Z19 hr.le hθ') hB₀.le))).trans ?_)
    rw [Fintype.card_finset,room,← add_one_mul]
    gcongr
    simp
  have hs₂ (y) (hy:‖y-x‖≤(l.length+1:ℝ)*(B*r)):y∈ S:=by
    apply hs y
    refine hy.trans ?_
    rw [hl,room]
    gcongr
    simp
  have h₁:=hv.extra hr hr' hB hC hA (fun b _↦ha b) hs₁
  have h₂:=hv.affine l hr hB hC hθ hθ' (by omega) hf hg he (hp ∅) hs₂
  rw [hl] at h₂
  rw [Fintype.card_finset,Fintype.card_finset,← Z14] at h₁
  refine (norm_sub_le_norm_sub_add_norm_sub _ (mix (l.map f) v (x+ r• P ∅)) _).trans
    (add_le_add h₁ (h₂.trans ?_))
  unfold edgeCost
  exact le_of_eq (by ring)
omit [Z38 ℝ V] in
lemma choose_size {I:Type*} [Fintype I] (p:I→ V)
    (hp:∀ i,‖p i‖≤1) (hδ:0<δ) (hδ':δ≤1) :
    ∃ θ:ℝ,0<θ∧θ≤1∧(∀ i,‖p i‖≤θ) ∧
      (θ=δ∨θ=1∧δ^2≤∑ i,‖p i‖^2):=by
  by_cases h:∀ i,‖p i‖≤δ
  · exact ⟨δ,hδ,hδ',h,.inl rfl⟩
  push Not at h
  obtain ⟨i,hi⟩:=h
  have h₁:=Finset.single_le_sum (f:=fun i↦‖p i‖^2)
    (fun i _↦sq_nonneg _) (Finset.mem_univ i)
  exact ⟨1,one_pos,le_rfl,hp,.inr ⟨rfl,((sq_le_sq₀ hδ.le (Z8 _)).mpr hi.le |>.trans h₁)⟩⟩
/-- Separate the small translations from those that spend a fixed part of the penalty. -/
structure Affordable (n:ℕ) (B r δ γ C A W η:ℝ):Prop where
  near:faceCost n B*(A+ C* r^γ)+ edgeCost n B* C*δ^γ≤η/2
  far:edgeCost n B* C≤ W/4*δ^2
lemma Affordable.bound {W L:ℝ} (h:Affordable n B r δ γ C A W η)
    (hB:1≤ B) (hC:0≤ C) (hW:0≤ W) (hδ:0<δ) (hL:0≤ L)
    (ht:θ=δ∨δ^2≤ L) (ht':θ=δ∨θ=1) :
    faceCost n B*(A+ C* r^γ)+ edgeCost n B* C*θ^γ≤η/2+ W/4* L:=by
  have hB₀:=zero_lt_one.trans_le hB
  rcases ht' with he | he
  · rw [he]
    exact h.near.trans (Z32 (by positivity))
  rw [he,Real.one_rpow,mul_one]
  rcases ht with hd|hd
  · rw [he] at hd
    simpa [← hd] using h.near.trans (Z32 (show 0≤ W/4* L by positivity))
  exact add_le_add ((Z32
    (by unfold edgeCost; positivity:0≤ edgeCost n B* C*δ^γ)).trans h.near)
    (h.far.trans (Z0 hd (by positivity)))
noncomputable def signWeight (i:Pair N) :=
  if i.1 then (-1:ℝ)^(Fintype.card N-i.2.card) else -((-1:ℝ)^(Fintype.card N-i.2.card))
noncomputable def charge (u:ℝ × ℝ→ V→ℝ) (i:Pair N) (x:Stage (Pair N) V) :=
  signWeight i* u x.1 (x.2.1 i)
variable {u:ℝ × ℝ→ V→ℝ} {x₀:Stage (Pair N) V} {m:V}
  {d₀:N→ V} {a:Bool→ V} {W:ℝ}
omit [DecidableEq N] [Z2 V] [Z38 ℝ V] in
lemma charge_sum (u:ℝ × ℝ→ V→ℝ) (x:Stage (Pair N) V) :
    ∑ i,charge u i x =
      alt Finset.univ (fun t↦u x.1 (x.2.1 (true,t))) -
      alt Finset.univ (fun t↦u x.1 (x.2.1 (false,t))):=by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [alt,Finset.powerset_univ,Finset.card_univ,charge,signWeight,neg_mul,ite_true,
    Bool.false_eq_true,ite_false,smul_eq_mul,Finset.sum_neg_distrib,sub_eq_add_neg]
noncomputable def anchor (m:V) (r:ℝ) (a:Bool→ V) (x:Stage (Pair N) V) (b:Bool) :=
  m+ r•(x.2.2.1+ x.2.2.2• a b)
noncomputable def affineValue (u:ℝ × ℝ→ V→ℝ) (m:V) (r:ℝ) (d:N→ V)
    (a:Bool→ V) (x:Stage (Pair N) V) (b:Bool) :=
  mix (Finset.univ.toList.map d) (u x.1) (anchor m r a x b)
lemma Fine.budget {S:Set V}
    (hv:Fine (u x₀.1) S (Fintype.card N) j r γ C A)
    (ha:Affordable (Fintype.card N) B r δ γ C A W η)
    (hr:0< r) (hr':r≤1) (hB:1≤ B) (hC:0≤ C) (hA:0≤ A)
    (hδ:0<δ) (hδ':δ≤1) (hW:0≤ W) (hη:0≤η) (hη':η≤ M/2)
    (hj:j+1≤ Fintype.card N) (hd:∀ i,‖d₀ i‖≤(B-1)*r)
    (hp:∀ i,‖shape r i
      (defect r (plain (fun _↦m) (fun _↦d₀)) (direction a) x₀)‖≤1)
    (hs:∀ b y,‖y-anchor m r a x₀ b‖≤ room (Fintype.card N) B r→ y∈ S)
    (hm:∀ b,|affineValue u m r d₀ a x₀ b| ≤ M/4) :
    Budget (charge u) r (plain (fun _↦m) (fun _↦d₀)) (direction a) (shape r) W M η x₀:=by
  let p:=fun i↦shape r i (defect r (plain (fun _↦m) (fun _↦d₀)) (direction a) x₀)
  let L:=∑ i,‖p i‖^2
  have hL:0≤ L:=Finset.sum_nonneg (fun _ _↦sq_nonneg _)
  obtain ⟨θ,hθ,hθ',hP,ht⟩:=choose_size p hp hδ hδ'
  have hb:=ha.bound hB hC hW hδ hL (ht.imp_right And.right) (ht.imp_right And.left)
  have h (b:Bool) :
      |alt Finset.univ (fun t↦u x₀.1 (x₀.2.1 (b,t)))- affineValue u m r d₀ a x₀ b| ≤
        η/2+ W/4* L:=by
    have ht':=hv.deform hr hr' hB hC hA hθ hθ' hj hd
      (P:=fun t↦p (b,t)) (fun t↦hP _) (hs b)
    rw [← Real.norm_eq_abs]
    have hq:=pair_cube (x:=x₀) (m:=fun _↦m) (d:=fun _↦d₀)
      (a:=a) hr.ne' b
    change ‖alt Finset.univ (u x₀.1∘(fun t↦x₀.2.1 (b,t)))- _‖≤ _
    rw [hq]
    exact ht'.trans hb
  have he:affineValue u m r d₀ a x₀ true- affineValue u m r d₀ a x₀ false+η ≤
      if x₀.2.2.2=0 then min M η else M:=by
    split
    next hs =>
      simp [affineValue,anchor,hs]
      linarith
    next =>
      linarith [(abs_le.mp (hm true)).2,(abs_le.mp (hm false)).1]
  unfold Budget
  rw [charge_sum]
  change _≤ _+ W/2* L
  linarith only [(abs_le.mp (h true)).2,(abs_le.mp (h false)).1,he]
end RoughCube
section Weights
variable {X:Type} [Z2 X] [Z7 ℝ X]
  {Y:Type} [Z2 Y]
  {q:ℕ→ℝ} {j n:ℕ} {γ r τ w₀ α K₀:ℝ}
/-- Oscillations of all orders up to j+1 in coordinates scaled by r. -/
def Osc (v:X→ Y) (S:Set X) (j:ℕ) (r R τ K₀:ℝ) (q:ℕ→ℝ):Prop :=
  ∀ y∈ S,∀ l:List X,0< l.length→ l.length≤ j+1 →
    ∀ ε:ℝ,0<ε→ε≤ r→(∀ a∈ l,‖a‖≤ε) →
      ‖mix l v y‖≤ K₀*(ε/r)^(q l.length)* R^(τ- q l.length)
lemma osc_ratio (hr:0< r) (hR:0≤ R) (hR':R*r≤1)
    {a:ℝ} (ha:a≤τ):R^(τ-a)≤ r^(a-τ):=by
  have h:=Real.rpow_le_rpow hR ((le_div_iff₀ hr).2 hR') (sub_nonneg.mpr ha)
  rw [one_div,Real.inv_rpow hr.le,← Real.rpow_neg hr.le,neg_sub] at h
  exact h
lemma osc_small {k:ℕ} (hk:0< k) (hr:0< r) (hr':r≤1)
    (ht:q k≤τ) (hα:α≤ n-τ- n*(k- q k)) (hK:0≤ K₀)
    (hR:0≤ R) (hR':R*r≤1) :
    K₀*(r^n/r)^(q k)* R^(τ-q k)≤ K₀* r^α*(r^n)^(k-1):=by
  have he:=osc_ratio hr hR hR' ht
  refine (Z0 he (by positivity:0≤ K₀*(r^n/r)^(q k))).trans ?_
  rw [Z14,Z14,Real.div_rpow (by positivity) hr.le,← Real.rpow_natCast_mul hr.le,
    ← Real.rpow_sub hr,← Real.rpow_add hr,← Real.rpow_natCast (r^n) (k-1),
    ← Real.rpow_natCast_mul hr.le,← Real.rpow_add hr,Nat.cast_sub hk,Nat.cast_one]
  exact Z0 (Real.rpow_le_rpow_of_exponent_ge hr hr' (by linarith)) hK
omit [Z7 ℝ X] in
lemma Osc.fine {v:X→ Y} {S:Set X} (h:Osc v S j r R τ K₀ q)
    (hr:0< r) (hr':r≤1) (hR:0≤ R) (hR':R*r≤1) (hK:0≤ K₀)
    (hn:0< n) (hγ:q (j+1)= j+γ) (htop:q (j+1)≤τ)
    (hl:∀ k:ℕ,0< k→ k≤ j→ q k≤τ∧α≤ n-τ- n*(k- q k)) :
    Fine v S n j r γ (K₀*r^(q (j+1)-τ)) (K₀*r^α):=by
  constructor
  · intro y hy l he θ hθ hθ' hd
    have hb:=h y hy l (by omega) he.le _ (mul_pos hθ hr)
      (Z19 hr.le hθ') hd
    rw [he,mul_div_cancel_right₀ _ hr.ne'] at hb
    refine hb.trans ((Z0 (osc_ratio hr hR hR' htop)
      (by positivity:0≤ K₀*θ^(q (j+1)))).trans ?_)
    rw [hγ,Real.rpow_add hθ,Real.rpow_natCast]
    exact le_of_eq (by ring)
  intro y hy l hk hj hd
  have hrn:r^n≤ r:=by
    simpa using pow_le_pow_of_le_one hr.le hr' (show 1≤ n from hn)
  exact (h y hy l hk (hj.trans (Nat.le_succ _)) _ (pow_pos hr _) hrn hd).trans
    (osc_small hk hr hr' (hl _ hk hj).1 (hl _ hk hj).2 hK hR hR')
lemma affordable_small (n:ℕ) (B:ℝ) (hη:0<η) (hγ:0<γ)
    (hα:0<α) (hw:w₀<(0.18:ℝ)*γ) (hw':w₀<0.14) (K₀:ℝ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),Affordable n B r (r^(0.18:ℝ)) γ
      (K₀* r^(-w₀)) (K₀*r^α) (r^(-0.5:ℝ)) η:=by
  have t {d:ℝ} (hd:0< d) :
      Z11 (fun r:ℝ↦r^d) (𝓝[>] 0) (𝓝 0):=by
    have ht:Z11 (fun r:ℝ↦r) (𝓝[>] 0) (𝓝 0):=nhdsWithin_le_nhds
    simpa [Real.zero_rpow hd.ne'] using ht.rpow_const (p:=d) (Or.inr hd.le)
  have h₁:=((t hα).const_mul K₀).add
    ((t (show 0 < -w₀+γ by linarith)).const_mul K₀)
  have h₂:=((t (show 0 < -w₀+0.18*γ by linarith)).const_mul K₀).const_mul (edgeCost n B)
  have h₃:=((t (show 0 < -w₀+0.14 by linarith)).const_mul K₀).const_mul (edgeCost n B)
  have near:=(h₁.const_mul (faceCost n B)).add h₂
  simp only [mul_zero,add_zero] at near h₃
  filter_upwards [self_mem_nhdsWithin,near.eventually_lt_const (half_pos hη),
    h₃.eventually_lt_const (by norm_num:(0:ℝ)<1/4)] with r hr h h'
  change 0< r at hr
  constructor
  · simp only [Real.rpow_add hr] at h
    rw [← Real.rpow_mul hr.le]
    refine le_trans ?_ h.le
    exact le_of_eq (by ring)
  · rw [Real.rpow_add hr] at h'
    rw [← mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hr (0.14:ℝ))]
    calc
      _= edgeCost n B*(K₀*(r^(-w₀)* r^(0.14:ℝ))):=by ring
      _≤1/4:=h'.le
      _= _:=by
        rw [← Real.rpow_mul_natCast hr.le]
        rw [show r^(-0.5:ℝ)/4* r^((0.18:ℝ)*(↑(2:ℕ)))* r^(0.14:ℝ) =
          (r^(-0.5:ℝ)* r^((0.18:ℝ)*(↑(2:ℕ)))* r^(0.14:ℝ))/4 by ring]
        rw [← Real.rpow_add hr,← Real.rpow_add hr]
        norm_num
end Weights
section Cap
variable {V:Type} [Z2 V] [Z38 ℝ V]
  {Y:Type} [Z2 Y] [Z7 ℝ Y]
  {N:Type*} [DecidableEq N] [Fintype N] {n:ℕ} {r Λ U Z:ℝ}
  {m x:V} {P:Finset N→ V} {d₀:N→ V} {f:V→ Y}
/-- The transverse chart includes a margin for smooth extensions of all steps. -/
noncomputable def margin (n:ℕ) (B Z:ℝ):=Z+(2:ℕ)^n* B
def Cap (f:V→ Y) (m:V) (n:ℕ) (r B Z C Λ:ℝ):Prop :=
  ∀ y,‖y-m‖≤ margin n B Z* r→∀ k:ℕ,k≤2^n →
    Z6 ℝ (↑k) f y∧‖Z10 ℝ k f y‖≤ C*Λ^k
noncomputable def liftCost (n:ℕ) (B:ℝ):=((2:ℕ)^(2^n):ℕ)* B^(2^n)
lemma Cap.cube_bound (hf:Cap f m (Fintype.card N) r B Z C Λ)
    (hr:0< r) (hB:1≤ B) (hC:0≤ C) (hΛ:1≤Λ) (hl:Λ*r≤1)
    (hx:‖x-m‖≤ Z*r) (hd:∀ i,‖d₀ i‖≤(B-1)*r)
    (hP:∀ b,‖P b‖≤1) (s:Finset N) :
    ‖alt s (f∘ cube x (adjust r d₀ P))‖ ≤
      liftCost (Fintype.card N) B* C*(Λ*r)^s.card:=by
  have hs (y:V) (hy:‖y-x‖≤ Fintype.card (Finset N)*(B*r)) :
      ‖y-m‖≤ margin (Fintype.card N) B Z* r:=by
    rw [← sub_add_sub_cancel y x m]
    refine (norm_add_le _ _).trans ((add_le_add hy hx).trans ?_)
    rw [margin,Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat]
    exact le_of_eq (by ring)
  have hc:=cube_smooth (v:=f) (x:=x) s hr.le hB hC hΛ hl
    (fun b _↦adjust_bound hr hd hP hB b) (fun y hy↦by
      rw [Fintype.card_finset]
      exact hf y (hs y hy))
  rw [Fintype.card_finset,Fintype.card_finset] at hc
  exact hc.trans (le_of_eq (by unfold liftCost; ring))
omit [Fintype N] [DecidableEq N] [Z7 ℝ Y] in
lemma alt_sub_const [Module ℝ Y] {s:Finset N} (hs:s ≠ ∅) (p:Finset N→ Y) (a:Y) :
    alt s (fun i↦p i- a)= alt s p:=by
  classical
  obtain ⟨i,hi⟩:=Finset.nonempty_iff_ne_empty.mpr hs
  rw [← Finset.insert_erase hi,alt_insert (Finset.notMem_erase _ _),
    alt_insert (Finset.notMem_erase _ _)]
  simp [alt,smul_sub,Finset.sum_sub_distrib]
lemma Cap.shift (hf:Cap f m n r B Z C 1)
    (hr:0< r) (hB:1≤ B) (hC:0≤ C) (hx:‖x-m‖≤ Z*r) :
    ‖f x- f m‖≤ C*(Z*r):=by
  have hg:Z*r≤ margin n B Z* r:=by
    have hb:=zero_lt_one.trans_le hB
    exact Z1 (Z32 (by positivity)) hr.le
  have hm:=mix_smooth (v:=f) (d:=[x-m]) (x:=m) (C:=C) (by
    intro y hy
    have he:‖y-m‖≤‖x-m‖:=by simpa [reach] using hy
    simpa using hf y (he.trans (hx.trans hg)) 1 (Nat.one_le_two_pow))
  rw [mix_cons] at hm
  simpa [mix] using hm.trans
    (Z0 (by simpa using hx :
      (List.map (‖·‖) [x-m]).prod≤ Z*r) hC)
noncomputable def ampl (n:ℕ) (B Z:ℝ):=Z+ liftCost n B
lemma ampl_ge (n:ℕ) (hB:1≤ B) (hZ:1≤ Z) :
    1≤ ampl n B Z∧ liftCost n B≤ ampl n B Z:=by
  have hb:=zero_lt_one.trans_le hB
  have hz:=zero_lt_one.trans_le hZ
  exact ⟨hZ.trans (Z32 (by unfold liftCost; positivity)),
    Z41 hz.le⟩
lemma Cap.velocity (hf:Cap f m (Fintype.card N) r B Z C 1)
    (hr:0< r) (hr':r≤1) (hB:1≤ B) (hZ:1≤ Z) (hC:0≤ C)
    (hx:‖x-m‖≤ Z*r) (hd:∀ i,‖d₀ i‖≤(B-1)*r)
    (hP:∀ b,‖P b‖≤1) (s:Finset N) :
    ‖(r^(max 1 s.card))⁻¹• alt s (fun i ↦
      f (cube x (adjust r d₀ P) i)- f m)‖≤ ampl (Fintype.card N) B Z* C:=by
  rw [Z36,Real.norm_eq_abs,Z23 (by positivity),inv_mul_le_iff₀ (by positivity)]
  have hB₀:=zero_lt_one.trans_le hB
  by_cases hs:s = ∅
  · subst s
    simp [alt_empty,cube]
    exact (hf.shift hr hB hC hx).trans (by
      have hg:0≤ liftCost (Fintype.card N) B:=by unfold liftCost; positivity
      unfold ampl
      linarith only [Z31 (Z31 hr.le hg) hC])
  rw [max_eq_right (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)),
    alt_sub_const hs]
  have hc:=hf.cube_bound hr hB hC le_rfl (by simpa) hx hd hP s
  rw [one_mul,mul_comm (liftCost _ _* _)] at hc
  exact hc.trans (Z0
    (Z1 (ampl_ge _ hB hZ).2 hC) (by positivity))
lemma Cap.accel (hf:Cap f m (Fintype.card N) r B Z C 1)
    (hr:0< r) (hr':r≤1) (hB:1≤ B) (hZ:1≤ Z) (hC:0≤ C)
    (hx:‖x-m‖≤ Z*r) (hd:∀ i,‖d₀ i‖≤(B-1)*r)
    (hP:∀ b,‖P b‖≤1) (s:Finset N) :
    ‖(r^(max 1 s.card))⁻¹• alt s (f∘ cube x (adjust r d₀ P))‖ ≤
      ampl (Fintype.card N) B Z* C/ r:=by
  rw [Z36,Real.norm_eq_abs,Z23 (by positivity),inv_mul_le_iff₀ (by positivity),
    ← mul_div_assoc,le_div_iff₀ hr]
  have hc:=hf.cube_bound hr hB hC le_rfl (by simpa) hx hd hP s
  rw [one_mul,mul_comm (liftCost _ _* _)] at hc
  refine (Z1 hc hr.le).trans ?_
  rw [mul_right_comm,← pow_succ]
  have hB₀:=zero_lt_one.trans_le hB
  exact mul_le_mul (pow_le_pow_of_le_one hr.le hr' (by omega))
    (Z1 (ampl_ge _ hB hZ).2 hC)
    (by unfold liftCost; positivity) (by positivity)
variable {z:ℝ × ℝ} {a:Bool→ V} {x₀:Stage (Pair N) V}
def bundle (m:V) (r:ℝ) (d:N→ V) (a:Bool→ V) (z:ℝ × ℝ) (U Z L:ℝ) :=
  region r (plain (fun _↦m) (fun _↦d)) (direction a) (shape r) z U Z L
omit [DecidableEq N] [Fintype N] in
lemma bundle_anchor (hx:x₀∈ bundle m r d₀ a z U Z L)
    (hr:0< r) (ha:∀ b,‖a b‖≤1) (b:Bool) :
    ‖anchor m r a x₀ b- m‖≤(Z+L)*r:=by
  obtain ⟨-,hs,⟨h₁,h₂⟩,-⟩:=hx
  rw [anchor,add_sub_cancel_left,Z36,Real.norm_eq_abs,Z23 hr,mul_comm]
  apply Z1 _ hr.le
  refine (norm_add_le _ _).trans (add_le_add hs ?_)
  rw [Z36,Real.norm_eq_abs,Z20 h₁]
  exact (Z9 h₁ (ha _)).trans h₂
omit [Fintype N] in
lemma bundle_repr (hx:x₀∈ bundle m r d₀ a z U Z L)
    (hr:0< r) (ha:∀ b,‖a b‖≤1) (b:Bool) :
    ∃ x:V,‖x-m‖≤(Z+L+1)*r∧∃ P:Finset N→ V,(∀ t,‖P t‖≤1) ∧
      (fun t↦x₀.2.1 (b,t))= cube x (adjust r d₀ P):=by
  let p:=fun t↦shape r (b,t)
    (defect r (plain (fun _↦m) (fun _↦d₀)) (direction a) x₀)
  have hp (t):‖p t‖≤1:=hx.2.2.2 (b,t)
  refine ⟨anchor m r a x₀ b+ r• p ∅,?_,p,hp,pair_cube (x:=x₀) (a:=a) (m:=fun _↦m)
    (d:=fun _↦d₀) hr.ne' b⟩
  rw [add_sub_right_comm,add_one_mul]
  refine (norm_add_le _ _).trans (add_le_add (bundle_anchor hx hr ha b) ?_)
  rw [Z36,Real.norm_eq_abs,Z23 hr]
  exact Z9 hr.le (hp _)
/-- A factorization of the operator at one horizontal point. The two labels
permit a reflection of one of the vertical vector fields. -/
structure Frame (V F:Type) where
  h:F→ℝ × ℝ
  speed:F→ Bool→ V→ V
  drift:F→ Bool→ V→ V
  source:V→ℝ
  shift:F→ V
  split:F→ℝ
variable {F:Type} [Fintype F] {p:Frame V F} {u:ℝ × ℝ→ V→ℝ}
  {l:ℝ × ℝ} {T H β W:ℝ}
noncomputable def Frame.variance (p:Frame V F):=∑ k,(p.split k)^2
omit [Z2 V] [Z38 ℝ V] in
lemma Frame.nonneg (p:Frame V F):0≤ p.variance:=Finset.sum_nonneg (fun _ _↦sq_nonneg _)
noncomputable def Frame.line (p:Frame V F) (u:ℝ × ℝ→ V→ℝ)
    (z:ℝ × ℝ) (b:Bool) (v:V) (k:F) (t:ℝ) :=
  u (z+ t• p.h k) (arc v (p.speed k b v) (p.drift k b v) t)
def Acts (p:Frame V F) (u:ℝ × ℝ→ V→ℝ) (z:ℝ × ℝ) (b:Bool) (v:V):Prop :=
  (∀ k,Z6 ℝ 2 (p.line u z b v k) 0) ∧
    ∑ k,Z34 2 (p.line u z b v k) 0= p.source v
structure Controls (p:Frame V F) (m:V) (a:Bool→ V) (l:ℝ × ℝ)
    (n:ℕ) (r B Z T H C:ℝ):Prop where
  trace:(∑ k,((p.h k).1^2+(p.h k).2^2))≤2
  normal:1/4≤∑ k,(l.1*(p.h k).1+ l.2*(p.h k).2)^2
  common:∑ k,‖p.shift k‖^2≤ T* p.variance
  center:∀ k b,p.speed k b m= r•(p.shift k+ p.split k• a b)
  velocity:∀ k b,∃ A:ℝ,0≤ A∧ Cap (p.speed k b) m n r B Z A 1 ∧
    A^2≤ H* r^(1.75:ℝ)*(1+p.variance)
  acceleration:∀ k b,Cap (p.drift k b) m n r B Z
    (H* r^(1.75:ℝ)*(1+p.variance)) 1
  forcing:∃ A Λ:ℝ,0≤ A∧1≤Λ∧Λ*r≤1∧ Cap p.source m n r B Z A Λ ∧
    A*(Λ*r)^n≤ C
lemma Controls.source_bound
    (h:Controls p m a l (Fintype.card N) r B (Z+L+1) T H C)
    (hx:x₀∈ bundle m r d₀ a z U Z L)
    (hr:0< r) (ha:∀ b,‖a b‖≤1) (hB:1≤ B)
    (hd:∀ i,‖d₀ i‖≤(B-1)*r) :
    -(2* liftCost (Fintype.card N) B* C) ≤
      ∑ i,signWeight i* p.source (x₀.2.1 i):=by
  have hB₀:=zero_lt_one.trans_le hB
  have hb (b:Bool) : |alt Finset.univ (fun t↦p.source (x₀.2.1 (b,t)))| ≤
      liftCost (Fintype.card N) B* C:=by
    obtain ⟨y,hy,P,hP,he⟩:=bundle_repr hx hr ha b
    obtain ⟨A,Λ,hA,hΛ,hΛ',hp,hc⟩:=h.forcing
    have hq:=hp.cube_bound hr hB hA hΛ hΛ' hy hd hP Finset.univ
    rw [Finset.card_univ,Z14] at hq
    change |alt Finset.univ (p.source∘ fun t↦x₀.2.1 (b,t))| ≤ _
    rw [he,← Real.norm_eq_abs]
    exact hq.trans (Z0 hc (by unfold liftCost; positivity))
  change _≤∑ i,charge (fun _↦p.source) i x₀
  rw [charge_sum]
  linarith only [(abs_le.mp (hb true)).1,(abs_le.mp (hb false)).2]
noncomputable def ampCost (n:ℕ) (B Z H:ℝ):=(ampl n B Z)^2* H
lemma ampCost_bound (n:ℕ) (hB:1≤ B) (hZ:1≤ Z) (hH:0≤ H) :
    ampl n B Z* H≤ ampCost n B Z H :=
  Z1 (le_self_pow₀ (ampl_ge n hB hZ).1 (by decide)) hH
noncomputable def Frame.cost (p:Frame V F) (n:ℕ) (B Z H r:ℝ) :=
  ampCost n B Z H* r^(0.75:ℝ)*(1+p.variance)
lemma Controls.speed_bound
    (h:Controls p m a l (Fintype.card N) r B (Z+L+1) T H C)
    (hx:x₀∈ bundle m r d₀ a z U Z L)
    (hr:0< r) (hr':r≤1) (ha:∀ b,‖a b‖≤1) (hB:1≤ B)
    (hZ:1≤ Z+L+1) (hH:0≤ H) (hd:∀ i,‖d₀ i‖≤(B-1)*r) (i:Pair N) (k:F) :
    ‖shape r i (fun j↦p.speed k j.1 (x₀.2.1 j) -
      r•(p.shift k+ p.split k• direction a j))‖^2 ≤
      p.cost (Fintype.card N) B (Z+L+1) H r:=by
  obtain ⟨b,s⟩:=i
  obtain ⟨y,hy,P,hP,he⟩:=bundle_repr hx hr ha b
  obtain ⟨A,hA,hf,hA'⟩:=h.velocity k b
  have h₁:=hf.velocity hr hr' hB hZ hA hy hd hP s
  rw [← he,h.center k b] at h₁
  have hp:=p.nonneg
  have h₂:=Z39 (Z8 _) h₁ 2
  rw [mul_pow] at h₂
  refine h₂.trans ((Z0 hA' (sq_nonneg _)).trans ?_)
  unfold Frame.cost ampCost
  rw [← Z14,← Z14]
  exact Z1 (Z0
    (Real.rpow_le_rpow_of_exponent_ge hr hr' (by norm_num))
    (by positivity)) (by positivity)
lemma Controls.drift_bound
    (h:Controls p m a l (Fintype.card N) r B (Z+L+1) T H C)
    (hx:x₀∈ bundle m r d₀ a z U Z L)
    (hr:0< r) (hr':r≤1) (ha:∀ b,‖a b‖≤1) (hB:1≤ B)
    (hZ:1≤ Z+L+1) (hH:0≤ H) (hd:∀ i,‖d₀ i‖≤(B-1)*r) (i:Pair N) (k:F) :
    ‖shape r i (fun j↦p.drift k j.1 (x₀.2.1 j))‖ ≤
      p.cost (Fintype.card N) B (Z+L+1) H r:=by
  obtain ⟨b,s⟩:=i
  obtain ⟨y,hy,P,hP,he⟩:=bundle_repr hx hr ha b
  have hp:=p.nonneg
  have h₁:=(h.acceleration k b).accel hr hr' hB hZ (by positivity) hy hd hP s
  rw [← he] at h₁
  refine h₁.trans ?_
  rw [show (1.75:ℝ)=0.75+1 by norm_num,Real.rpow_add_one hr.ne']
  unfold Frame.cost
  calc
    _= ampl (Fintype.card N) B (Z+L+1)* H* r^(0.75:ℝ)*(1+p.variance):=by field_simp
    _≤ _:=Z1
      (Z1 (ampCost_bound _ hB hZ hH) (by positivity)) (by positivity)
omit [DecidableEq N] [Z2 V] [Z38 ℝ V] in
lemma scaled_expense (p:Frame V F)
    (hr:0< r)
    (he:6*(Fintype.card (Pair N):ℝ)* Fintype.card F *
      ampCost (Fintype.card N) B Z H* r^(0.25:ℝ)≤ min 1 (κ/2)) :
    Fintype.card (Pair N)*(r^(-0.5:ℝ)*(Fintype.card F *
      (6* p.cost (Fintype.card N) B Z H r)))≤1+κ/2*p.variance:=by
  have hp:=p.nonneg
  let a:=(Fintype.card (Pair N):ℝ)
  let f:=(Fintype.card F:ℝ)
  let D:=ampCost (Fintype.card N) B Z H
  calc
    _=(6*a*f*D*r^(0.25:ℝ))*(1+p.variance):=by
      rw [show (0.25:ℝ) = -0.5+0.75 by norm_num,Real.rpow_add hr]
      unfold Frame.cost a f D
      ring
    _≤ min 1 (κ/2)*(1+p.variance) :=
      Z1 he (by positivity)
    _≤ _:=by
      rw [mul_add,mul_one]
      exact add_le_add (min_le_left _ _) (Z1 (min_le_right _ _) hp)
noncomputable def score (u:ℝ × ℝ→ V→ℝ) (m:V) (r:ℝ) (d:N→ V)
    (a:Bool→ V) (β:ℝ) :=
  reward (charge u)
    (probe r (plain (fun _↦m) (fun _↦d)) (direction a) (shape r))
    (prices β (r^(-0.5:ℝ)))
lemma Controls.jets {y:ℝ × ℝ}
    (h:Controls p m a l (Fintype.card N) r B (Z+L+1) T H C)
    (hx:x₀∈ bundle m r d₀ a z U Z L)
    (hr:0< r) (hr':r≤1) (ha:∀ b,‖a b‖≤1) (hB:1≤ B)
    (hZ:1≤ Z+L+1) (hH:0≤ H) (hd:∀ i,‖d₀ i‖≤(B-1)*r)
    (hh:∀ j,Acts p u x₀.1 j.1 (x₀.2.1 j))
    (hβ:0≤β) (hκ:4*β*T≤κ)
    (he:6*(Fintype.card (Pair N):ℝ)* Fintype.card F *
      ampCost (Fintype.card N) B (Z+L+1) H* r^(0.25:ℝ)≤ min 1 (κ/2))
    (hg:g≤1/4) (hs:d≤ p.variance) :
    Jets (score u m r d₀ a β) (radius y) (Wall.normal l z)
      (fun x↦x.2.2.2) x₀ (2* liftCost (Fintype.card N) B* C+1) κ d g:=by
  refine coupled_jets (v:=y) (y:=z) (x:=x₀) (h:=p.h)
    (o:=plain (fun _↦m) (fun _↦d₀)) (e:=direction a) (B':=shape r)
    (u:=fun k j↦p.speed k j.1 (x₀.2.1 j)) (a:=fun k j↦p.drift k j.1 (x₀.2.1 j))
    (z:=p.shift) (b:=p.split) (f:=fun j t v↦signWeight j* u t v)
    (β:=β) (W:=r^(-0.5:ℝ)) h.trace (hg.trans h.normal) hs ?_ ?_
    (h.source_bound hx hr ha hB hd) hβ (by positivity) hκ h.common hx.2.2.2
    (h.speed_bound hx hr hr' ha hB hZ hH hd)
    (h.drift_bound hx hr hr' ha hB hZ hH hd) (scaled_expense p hr he)
  · intro j k
    exact contDiffAt_const.mul ((hh j).1 k)
  intro j
  change (∑ k,Z34 2
    (fun t↦signWeight j* p.line u x₀.1 j.1 (x₀.2.1 j) k t) 0)= _
  rw [← (hh j).2,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _↦Z37 _ ((hh j).1 k))
noncomputable def patch (m:V) (n:ℕ) (r B Z L:ℝ) :=
  Z13 m ((Z+L+1)*r+ room n B r)
omit [DecidableEq N] [Fintype N] in
lemma patch_anchor (hx:x₀∈ bundle m r d₀ a z U Z L)
    (hr:0< r) (ha:∀ b,‖a b‖≤1)
    (b:Bool) (y:V) (hy:‖y-anchor m r a x₀ b‖≤ room n B r) :
    y∈ patch m n r B Z L:=by
  rw [patch,Z17,Z5,← sub_add_sub_cancel y (anchor m r a x₀ b) m]
  refine (norm_add_le _ _).trans ?_
  rw [add_comm ((Z+L+1)*r)]
  exact add_le_add hy ((bundle_anchor hx hr ha b).trans (by linarith))
omit [Z38 ℝ V] in
lemma cube_mem {e:Finset N→ V} (hr:0< r) (hr':r≤1) (hB:1≤ B)
    (he:∀ b,b ≠ ∅ → ‖e b‖≤ B*r^b.card) (hx:‖x-m‖≤(Z+L+1)*r)
    (s:Finset N):cube x e s∈ patch m (Fintype.card N) r B Z L:=by
  have hb:=zero_lt_one.trans_le hB
  rw [cube,patch,Z17,Z5,add_sub_right_comm]
  refine (norm_add_le _ _).trans (add_le_add hx ((norm_sum_le _ _).trans ?_))
  let t:=s.powerset.erase ∅
  have h (b) (h:b∈ t):‖e b‖≤ B*r:=by
    have hn:=(Finset.mem_erase.mp h).1
    have hk:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hn)
    exact (he _ hn).trans (Z0
      (by simpa using pow_le_pow_of_le_one hr.le hr' (show 1≤ b.card from hk)) hb.le)
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,room]
  apply Z1 _ (by positivity)
  have hcard:=Nat.cast_le (α:=ℝ) |>.mpr (Finset.card_le_univ t)
  rw [Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat] at hcard
  exact hcard.trans (by norm_num; linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card N)])
lemma bundle_point (hx:x₀∈ bundle m r d₀ a z U Z L)
    (hr:0< r) (hr':r≤1) (hB:1≤ B) (ha:∀ b,‖a b‖≤1)
    (hd:∀ i,‖d₀ i‖≤(B-1)*r) (i:Pair N) :
    x₀.2.1 i∈ patch m (Fintype.card N) r B Z L:=by
  obtain ⟨b,s⟩:=i
  obtain ⟨y,hy,P,hP,he⟩:=bundle_repr hx hr ha b
  rw [show x₀.2.1 (b,s)= _ from congrFun he s]
  exact cube_mem hr hr' hB (fun t _↦adjust_bound hr hd hP hB t) hy s
structure Grades (n j:ℕ) (q:ℕ→ℝ) (τ γ α:ℝ):Prop where
  size:j+1≤ n
  pos:0<γ
  gap:0<α
  last:q (j+1)= j+γ
  lower:q (j+1)≤τ
  loss:τ- q (j+1)<0.18*γ
  loss':τ- q (j+1)<0.14
  before:∀ k:ℕ,0< k→ k≤ j→ q k≤τ∧α≤ n-τ- n*(k- q k)
noncomputable def rad (z y:ℝ × ℝ):=(y.1-z.1)^2+(y.2-z.2)^2
noncomputable def lin (l z y:ℝ × ℝ):=l.1*(y.1-z.1)+ l.2*(y.2-z.2)
/-- Data on an ordinary product neighborhood. The constants for oscillation and
coefficient derivatives may depend on the chosen translation radius. -/
structure Plate (F:Type) [Fintype F] (u:ℝ × ℝ→ V→ℝ)
    (m:V) (r:ℝ) (d₀:N→ V) (a:Bool→ V) (z l:ℝ × ℝ)
    (U Z L B M C T H K₀ c δ d R τ:ℝ) (j:ℕ) (q:ℕ→ℝ):Prop where
  ratio:0≤ R∧ R*r≤1
  steps:∀ i,‖d₀ i‖≤(B-1)*r
  unit:∀ b,‖a b‖≤1
  cont:Z29 (fun p:(ℝ × ℝ) × V↦u p.1 p.2)
    (Z13 z U ×ˢ patch m (Fintype.card N) r B Z L)
  osc:∀ y,‖y-z‖≤ U→ Osc (u y) (patch m (Fintype.card N) r B Z L) j r R τ K₀ q
  mass:∀ y,‖y-z‖≤ U→∀ v,‖v-m‖≤(Z+L)*r →
    |mix (Finset.univ.toList.map d₀) (u y) v| ≤ M/4
  eqn:∀ y,‖y-z‖≤ U→∃ p:Frame V F,
    Controls p m a l (Fintype.card N) r B (Z+L+1) T H C ∧
    (∀ b,∀ v∈ patch m (Fintype.card N) r B Z L,Acts p u y b v) ∧
    (c* rad z y+δ/2≤ lin l z y→ d≤ p.variance)
variable {q:ℕ→ℝ} {j:ℕ} {α γ τ K₀ R₀:ℝ}
omit [DecidableEq N] in
lemma Plate.charge_cont
    (h:Plate F u m r d₀ a z l U Z L B M C T H K₀ c δ d R₀ τ j q)
    (hr:0< r) (hr':r≤1) (hB:1≤ B) (i:Pair N) :
    Z29 (charge u i) (bundle m r d₀ a z U Z L):=by
  classical
  apply continuousOn_const.mul
  apply h.cont.comp (f:=fun x:Stage (Pair N) V↦(x.1,x.2.1 i)) (by fun_prop)
  intro x hx
  exact ⟨mem_closedBall.mpr (by rw [Z5]; exact hx.1),
    bundle_point hx hr hr' hB h.unit h.steps i⟩
lemma Plate.budget
    (h:Plate F u m r d₀ a z l U Z L B M C T H K₀ c δ d R₀ τ j q)
    (hg:Grades (Fintype.card N) j q τ γ α)
    (hr:0< r) (hr':r≤1) (hB:1≤ B) (hK:0≤ K₀) (hM:0< M) (hη:0<η)
    (ha:Affordable (Fintype.card N) B r (r^(0.18:ℝ)) γ
      (K₀* r^(-(τ-q (j+1)))) (K₀*r^α) (r^(-0.5:ℝ)) (min η (M/2)))
    (hx:x₀∈ bundle m r d₀ a z U Z L) :
    Budget (charge u) r (plain (fun _↦m) (fun _↦d₀)) (direction a)
      (shape r) (r^(-0.5:ℝ)) M η x₀:=by
  rw [neg_sub] at ha
  have hh:=(h.osc x₀.1 hx.1).fine hr hr' h.ratio.1 h.ratio.2 hK
    (Nat.zero_lt_succ j |>.trans_le hg.size) hg.last hg.lower hg.before
  have hb:=hh.budget (u:=u) (x₀:=x₀) (m:=m) (a:=a) ha hr hr' hB
    (by positivity) (by positivity) (by positivity)
    (Real.rpow_le_one hr.le hr' (by norm_num)) (by positivity)
    (by positivity) (min_le_right _ _) hg.size h.steps hx.2.2.2
    (patch_anchor hx hr h.unit)
    (fun b↦h.mass x₀.1 hx.1 _ (bundle_anchor hx hr h.unit b))
  exact hb.trans (Z43 (by split <;> simp) _)
lemma Plate.jets
    (h:Plate F u m r d₀ a z l U Z L B M C T H K₀ c δ d R₀ τ j q)
    (hr:0< r) (hr':r≤1) (hB:1≤ B) (hZ:1≤ Z+L+1)
    (hH:0≤ H) (hβ:0≤β) (hκ:4*β*T≤κ)
    (he:6*(Fintype.card (Pair N):ℝ)* Fintype.card F *
      ampCost (Fintype.card N) B (Z+L+1) H* r^(0.25:ℝ)≤ min 1 (κ/2))
    (hx:x₀∈ bundle m r d₀ a z U Z L) (y:ℝ × ℝ) (d' g':ℝ) (hg:g'≤1/4)
    (hs:d'≤0∨ d'≤ d∧ c* radius z x₀+δ/2≤ normal l z x₀) :
    Jets (score u m r d₀ a β) (radius y) (normal l z)
      (fun x↦x.2.2.2) x₀ (2* liftCost (Fintype.card N) B* C+1) κ d' g':=by
  obtain ⟨p,hp,ha,hv⟩:=h.eqn x₀.1 hx.1
  apply hp.jets hx hr hr' h.unit hB hZ hH h.steps
    (fun i↦ha _ _ (bundle_point hx hr hr' hB h.unit h.steps i)) hβ hκ he hg
  exact hs.elim (fun h↦h.trans p.nonneg) (fun h↦h.1.trans (hv h.2))
lemma plate_small (hκ:0<κ) (M A:ℝ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),0< r∧ r≤1∧ M≤ r^(-0.5:ℝ)/2 ∧
      A* r^(0.25:ℝ)≤ min 1 (κ/2):=by
  have t {e:ℝ} (he:0< e) :
      Z11 (fun r:ℝ↦r^e) (𝓝[>] 0) (𝓝 0):=by
    have ht:Z11 (fun r:ℝ↦r) (𝓝[>] 0) (𝓝 0):=nhdsWithin_le_nhds
    simpa [Real.zero_rpow he.ne'] using ht.rpow_const (p:=e) (Or.inr he.le)
  have h₁:=(t (by norm_num:(0:ℝ)<0.5)).const_mul (M*2)
  have h₂:=(t (by norm_num:(0:ℝ)<0.25)).const_mul A
  simp only [mul_zero] at h₁ h₂
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (eventually_lt_nhds
    (Z25:(0:ℝ)<1)),h₁.eventually_le_const Z25,
    h₂.eventually_le_const (show 0< min 1 (κ/2) by positivity)] with r hr hr' h h'
  change 0< r at hr
  refine ⟨hr,hr'.le,?_,h'⟩
  rw [Real.rpow_neg hr.le,le_div_iff₀ (by norm_num),← one_div,le_div_iff₀ (by positivity)]
  exact h
variable [Z30 ℝ V]
lemma plate_fits (N F:Type) [DecidableEq N] [Fintype N] [Fintype F] (V:Type)
    [Z2 V] [Z38 ℝ V] [Z30 ℝ V]
    (hg:Grades (Fintype.card N) j q τ γ α) (hM:0< M) (hB:1≤ B)
    (hδ:0<δ) (hR:R< U^2) (hκ:0<κ) (hη:0<η) (hL:M≤κ* L^2)
    (hβ:0≤β) (hβ':4*β*T≤κ) (hZ:1≤ Z+L+1) (hZ':M≤β* Z^2)
    (hl:∀ y,‖y-z‖≤ U → |lin l z y| ≤ Γ) (C c:ℝ) :
    ∃ d>(0:ℝ),∀ H K₀:ℝ,0≤ H→0≤ K₀ →
      ∀ᶠ r in 𝓝[>] (0:ℝ),∀ (u:ℝ × ℝ→ V→ℝ) (m:V) (d₀:N→ V)
        (a:Bool→ V) (R₀:ℝ),
      Plate F u m r d₀ a z l U Z L B M C T H K₀ c δ d R₀ τ j q →
      Fits (bundle m r d₀ a z U Z L) (score u m r d₀ a β) (radius z) (normal l z)
        (fun x↦x.2.2.2) M (2* liftCost (Fintype.card N) B* C+1) κ L η c R Γ δ:=by
  obtain ⟨d,hd,h⟩:=region_fits (I:=Pair N) (J:=Pair N) (V:=V)
    (l:=l) (v:=z) (C:=2* liftCost (Fintype.card N) B* C+1) (c:=c)
    (η:=η) (Γ:=Γ) hM hδ hR hκ
  refine ⟨d,hd,?_⟩
  intro H K₀ hH hK
  filter_upwards [affordable_small (Fintype.card N) B (show 0< min η (M/2) by positivity)
    hg.pos hg.gap hg.loss hg.loss' K₀,plate_small hκ M
      (6*(Fintype.card (Pair N):ℝ)* Fintype.card F *
        ampCost (Fintype.card N) B (Z+L+1) H)] with r ha hr
  obtain ⟨hr,hr',hw,he⟩:=hr
  intro u m d₀ a R₀ hp
  exact h r _ _ _ _ _ _ _ _ hβ (by positivity) hZ' hw hη.le hL (pair_compact hr.ne')
    (hp.charge_cont hr hr' hB) (fun _↦hp.budget hg hr hr' hB hK hM hη ha)
    (fun _ hx↦hl _ hx.1) (fun _ hx↦hp.jets hr hr' hB hZ hH hβ hβ' he hx)
end Cap
section Launch
variable {V:Type} [Z2 V] [Z38 ℝ V]
  {N:Type} [DecidableEq N] [Fintype N]
  {m:V} {d₀:N→ V} {a:Bool→ V} {r s Z U β:ℝ} {z y l:ℝ × ℝ}
omit [Z38 ℝ V] in
lemma mix_zero {d:List V} {W:Type*} [AddCommGroup W] (v:V→ W) (x:V)
    (h:0∈ d):mix d v x=0:=by
  classical
  rw [mix_perm (List.perm_cons_erase h),mix_cons,add_zero,sub_self]
omit [Z38 ℝ V] in
lemma alt_linear {W:Type*} [AddCommGroup W] [Module ℝ W]
    (d:N→ V) (s:Finset N) (v:V→ W) (x:V) :
    alt s (fun t↦v (x+∑ i∈ t,d i))= mix (s.toList.map d) v x:=by
  have he:=alt_extra s (linearSteps d) v x
  have hc:cube x (linearSteps d)= fun t↦x+∑ i∈ t,d i:=by
    funext t
    rw [cube,Finset.sum_erase_eq_sub (Finset.mem_powerset.mpr (Finset.empty_subset _)),
      linearSteps_sum]
    simp [linearSteps]
  have hd:(fun i↦linearSteps d {i})= d:=by funext i; simp [linearSteps]
  rw [hc,hd] at he
  refine sub_eq_zero.mp (he.trans (Finset.sum_eq_zero ?_))
  intro t ht
  obtain ⟨b,hb,h⟩:=extra_cover ht
  apply mix_zero
  exact List.mem_map.mpr ⟨b,Finset.mem_toList.mpr hb,by simp [linearSteps,show b.card≠1 by omega]⟩
noncomputable def launch (m:V) (d:N→ V) (r:ℝ) (a:Bool→ V)
    (s:ℝ) (y:ℝ × ℝ):Stage (Pair N) V :=
  (y,fun i↦plain (fun _↦m) (fun _↦d) i+ r•(s• a i.1),0,s)
omit [DecidableEq N] [Fintype N] in
lemma launch_defect :
    defect r (plain (fun _↦m) (fun _↦d₀)) (direction a) (launch m d₀ r a s y)=0:=by
  funext i
  simp [launch,defect,direction]
omit [DecidableEq N] [Fintype N] in
lemma launch_mem (hy:‖y-z‖≤ U) (hs:s∈ Icc 0 L) (hZ:0≤ Z) :
    launch m d₀ r a s y∈ bundle m r d₀ a z U Z L:=by
  refine ⟨hy,by simpa [launch] using hZ,hs,fun i ↦ ?_⟩
  rw [launch_defect,map_zero,norm_zero]
  exact Z21
lemma launch_score (u:ℝ × ℝ→ V→ℝ) :
    score u m r d₀ a β (launch m d₀ r a s y) =
      mix (Finset.univ.toList.map d₀) (u y) (m+ r•(s• a true)) -
      mix (Finset.univ.toList.map d₀) (u y) (m+ r•(s• a false)):=by
  have h (b:Bool):(fun t↦u (launch m d₀ r a s y).1 ((launch m d₀ r a s y).2.1 (b,t))) =
      fun t↦u y (m+ r•(s• a b)+∑ i∈ t,d₀ i):=by
    funext t
    simp [launch,plain,add_right_comm]
  have he:∀ i,probe r (plain (fun _↦m) (fun _↦d₀)) (direction a) (shape r)
      i (launch m d₀ r a s y)=0:=by
    intro i
    cases i with
    | none => rfl
    | some i => simp only [probe,launch_defect,map_zero]
  rw [score,reward,charge_sum,h,h,alt_linear,alt_linear]
  simp [he]
lemma small_chart {Γ U:ℝ} (hΓ:0<Γ) (hU:0< U) (l z:ℝ × ℝ) :
    ∃ u:ℝ,0< u∧ u≤ U∧∀ y,‖y-z‖≤ u → |lin l z y| ≤ Γ:=by
  have h:ContinuousAt (fun y ↦ |lin l z y|) z:=by unfold lin; fun_prop
  obtain ⟨t,ht,h⟩:=Metric.eventually_nhds_iff.mp (h.eventually_lt_const
    (show |lin l z z| < Γ by simpa [lin]))
  refine ⟨min U (t/2),by positivity,min_le_left _ _,?_⟩
  intro y hy
  apply le_of_lt
  apply h
  rw [Z5]
  exact lt_of_le_of_lt (hy.trans (min_le_right _ _)) (half_lt_self ht)
lemma shift_price {T:ℝ} (hM:0< M) (hκ:0<κ) (hT:0< T) :
    ∃ β Z:ℝ,0≤β∧4*β*T≤κ∧0≤ Z∧ M≤β* Z^2:=by
  let b:=κ/(4*T)
  have hb:0< b:=by unfold b; positivity
  refine ⟨b,Real.sqrt (M/b),hb.le,le_of_eq ?_,Real.sqrt_nonneg _,?_⟩
  · unfold b
    field_simp
  rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hb.ne']
variable {ι:Type*} {G:Filter ι} {F:Type} [Fintype F] {q:ℕ→ℝ} {j:ℕ}
  {τ γ α σ T:ℝ} {w:ι→ℝ}
/-- Certificate using only the local equation,coefficient estimates and ordinary
mixed differences. All estimates are taken for fixed domains before passing to G. -/
def Screens (N V F:Type) [Fintype N] [Z2 V] [Z38 ℝ V]
    [Fintype F] (G:Filter ι) (w:ι→ℝ) (z l:ℝ × ℝ)
    (U B M C T c σ τ:ℝ) (j:ℕ) (q:ℕ→ℝ):Prop :=
  ∀ u:ℝ,0< u→ u≤ U→∀ L:ℝ,σ< L→∀ Z:ℝ,0≤ Z →
    ∀ δ:ℝ,0<δ→∀ d:ℝ,0< d →
    ∃ H K₀:ℝ,0≤ H∧0≤ K₀ ∧
    ∀ ε:ℝ,0<ε→∀ᶠ i in G,
      ∃ (r R₀ s:ℝ) (y:ℝ × ℝ) (f:ℝ × ℝ→ V→ℝ) (m:V) (d₀:N→ V) (a:Bool→ V),
        0< r∧ r<ε∧‖y-z‖≤ u∧ rad z y≤ε ∧ |lin l z y| ≤ ε∧ s∈ Icc 0 σ ∧
        Plate F f m r d₀ a z l u Z L B M C T H K₀ c δ d R₀ τ j q ∧
        w i≤ mix (Finset.univ.toList.map d₀) (f y) (m+ r•(s• a true)) -
          mix (Finset.univ.toList.map d₀) (f y) (m+ r•(s• a false))
lemma Screens.reflects [Z30 ℝ V]
    (h:Screens N V F G w z l U B M C T c σ τ j q)
    (hg:Grades (Fintype.card N) j q τ γ α)
    (hU:0< U) (hB:1≤ B) (hM:0< M) (hC:0≤ C)
    (hT:0< T) (hc:0≤ c) (hσ:0≤σ) :
    Reflects (Stage (Pair N) V) G w:=by
  have hB₀:=zero_lt_one.trans_le hB
  refine ⟨M,2* liftCost (Fintype.card N) B* C+1,c,σ,hM,
    by unfold liftCost; positivity,hc,hσ,?_⟩
  intro Γ hΓ
  obtain ⟨u,hu,hu',hl⟩:=small_chart hΓ hU l z
  refine ⟨u^2/2,by positivity,?_⟩
  intro L hL η hη δ hδ ε hε
  have hL₀:=hσ.trans_lt hL
  have hκ:0< M/L^2:=by positivity
  obtain ⟨β,Z,hβ,hβ',hZ,hZ'⟩:=shift_price hM hκ hT
  obtain ⟨d,hd,hf⟩:=plate_fits N F V hg hM hB hδ (half_lt_self (sq_pos_of_pos hu))
    hκ hη (by rw [div_mul_cancel₀ _ (by positivity)]) hβ hβ'
    (by linarith:1≤ Z+L+1) hZ' hl C c
  obtain ⟨H,K₀,hH,hK,ht⟩:=h u hu hu' L hL Z hZ δ hδ d hd
  obtain ⟨t,ht₀,ht'⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp (hf H K₀ hH hK)
  filter_upwards [ht (min t ε) (lt_min ht₀ hε)] with i hi
  obtain ⟨r,R₀,s,y,f,m,d₀,a,hr,hr',hy,hρ,hl',hs,hp,hw⟩:=hi
  have hfit:=ht' (show r∈ Ioo 0 t from ⟨hr,lt_min_iff.mp hr' |>.1⟩) f m d₀ a R₀ hp
  refine ⟨_,_,_,_,_,launch m d₀ r a s y,hfit,
    launch_mem hy ⟨hs.1,hs.2.trans hL.le⟩ hZ,hρ.trans (min_le_right _ _),
    hl'.trans (min_le_right _ _),hs.2,?_⟩
  rw [launch_score]
  exact hw
omit [Z38 ℝ V] in
lemma mix_scale [Z7 ℝ V] (d:List V) (m:V) (r:ℝ) (f:V→ℝ) (x:V) :
    mix d (fun y↦f (m+ r• y)) x= mix (d.map (r • ·)) f (m+ r• x):=by
  induction d generalizing x with
  | nil => rfl
  | cons a d ih =>
    rw [mix_cons,List.map_cons,mix_cons,ih,ih,smul_add,add_assoc]
def Opposite (a:Bool→ V):Prop:=‖a true‖=1∧ a false = -a true
lemma diameter [Nontrivial V] (m v:V) (r:ℝ) (f:V→ℝ) :
    ∃ (b:V) (s:ℝ) (a:Bool→ V),‖b‖≤‖v‖∧ s∈ Icc 0 ‖v‖∧ Opposite a ∧
      |f m- f (m+ r• v)| =
        f (m+ r• b+ r•(s• a true))- f (m+ r• b+ r•(s• a false)):=by
  obtain ⟨e,he,he'⟩:∃ e:V,‖e‖=1∧‖v‖• e= v:=by
    by_cases hv:v=0
    · obtain ⟨w,hw⟩:=exists_ne (0:V)
      exact ⟨NormedSpace.normalize w,NormedSpace.norm_normalize hw,by simp [hv]⟩
    exact ⟨NormedSpace.normalize v,NormedSpace.norm_normalize hv,
      NormedSpace.norm_smul_normalize v⟩
  let s:=‖v‖/2
  let b:=s• e
  have h₀:=Z8 v
  have hs:s∈ Icc 0 ‖v‖:=⟨by unfold s; positivity,half_le_self h₀⟩
  have hb:‖b‖≤‖v‖:=by simp [b,Z36,he,Z20 hs.1,hs.2]
  have h₁:m+ r• b+ r•(s• e)= m+ r• v:=by
    rw [add_assoc,← smul_add]
    unfold b s
    rw [← add_smul,add_halves,he']
  have h₂:m+ r• b+ r•(s • -e)= m:=by simp [b]
  rcases le_total (f m) (f (m+ r• v)) with h|h
  · refine ⟨b,s,(fun i↦if i then e else -e),hb,hs,⟨he,rfl⟩,?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    simpa using congrArg₂ (fun x y↦f x- f y) h₁.symm h₂.symm
  refine ⟨b,s,(fun i↦if i then -e else e),hb,hs,⟨by simpa using he,by simp⟩,?_⟩
  rw [Z20 (sub_nonneg.mpr h)]
  simpa using congrArg₂ (fun x y↦f x- f y) h₂.symm h₁.symm
variable {f:ι→ℝ × ℝ→ V→ℝ} {m₀:ι→ V} {r₀:ι→ℝ} {y₀:ι→ℝ × ℝ}
  {d₁:ι→ N→ V}
structure NearWall (F:Type) [Fintype F] (G:Filter ι)
    (f:ι→ℝ × ℝ→ V→ℝ) (r₀:ι→ℝ) (y₀:ι→ℝ × ℝ) (m₀:ι→ V)
    (d₁:ι→ N→ V) (z l:ℝ × ℝ) (U B M C T c τ:ℝ) (j:ℕ) (q:ℕ→ℝ):Prop where
  scale:Z11 r₀ G (𝓝[>] 0)
  horizontal:Z11 y₀ G (𝓝 z)
  charts:∀ u:ℝ,0< u→ u≤ U→∀ L:ℝ,0< L→∀ Z:ℝ,0≤ Z →
    ∀ δ:ℝ,0<δ→∀ d:ℝ,0< d →
    ∃ H K₀:ℝ,0≤ H∧0≤ K₀∧∀ᶠ i in G,
    ∀ b:V,‖b‖≤ L→∀ a:Bool→ V,Opposite a→∃ R₀:ℝ,
      Plate F (f i) (m₀ i+ r₀ i• b) (r₀ i) (fun k↦r₀ i• d₁ i k) a z l
        u Z L B M C T H K₀ c δ d R₀ τ j q
omit [DecidableEq N] in
lemma NearWall.screens [Nontrivial V]
    (h:NearWall F G f r₀ y₀ m₀ d₁ z l U B M C T c τ j q)
    (hσ:0<σ) (v:ι→ V) (hv:∀ i,‖v i‖≤σ) :
    let e:=fun i↦(Finset.univ.toList.map (d₁ i))
    let g:=fun i x↦f i (y₀ i) (m₀ i+ r₀ i• x)
    Screens N V F G (fun i ↦ |mix (e i) (g i) 0- mix (e i) (g i) (v i)|)
      z l U B M C T c σ τ j q:=by
  intro e g u hu hu' L hL Z hZ δ hδ d hd
  obtain ⟨H,K₀,hH,hK,hc⟩:=h.charts u hu hu' L (hσ.trans hL) Z hZ δ hδ d hd
  refine ⟨H,K₀,hH,hK,?_⟩
  intro ε hε
  have h₁:ContinuousAt (rad z) z:=by unfold rad; fun_prop
  have h₂:ContinuousAt (fun y ↦ |lin l z y|) z:=by unfold lin; fun_prop
  have hr:∀ᶠ i in G,r₀ i∈ Ioo 0 ε :=
    h.scale.eventually (Ioo_mem_nhdsGT hε)
  filter_upwards [hc,hr,Metric.tendsto_nhds.mp h.horizontal u hu,
    (h₁.tendsto.comp h.horizontal).eventually_le_const (by simpa [rad] using hε:rad z z<ε),
    (h₂.tendsto.comp h.horizontal).eventually_le_const (by simpa [lin] using hε :
      |lin l z z| < ε)] with i hi hi' hy hρ hl
  let D:=fun k↦r₀ i• d₁ i k
  obtain ⟨b,s,a,hb,hs,ha,he⟩:=diameter (m₀ i) (v i) (r₀ i)
    (mix (Finset.univ.toList.map D) (f i (y₀ i)))
  obtain ⟨R₀,hp⟩:=hi b (hb.trans ((hv i).trans hL.le)) a ha
  refine ⟨r₀ i,R₀,s,y₀ i,f i,m₀ i+ r₀ i• b,D,a,hi'.1,hi'.2,
    by simpa [Z5] using hy.le,hρ,hl,⟨hs.1,hs.2.trans (hv i)⟩,hp,?_⟩
  unfold e g
  rw [mix_scale,mix_scale,smul_zero,add_zero,List.map_map]
  exact he.le
/-- Uniform vanishing at the flat wall,with no restriction on the ratio of
the vertical ellipticity to the square of the difference scale. -/
lemma NearWall.zero [Nontrivial V] [Z30 ℝ V] {p D₀:ℝ}
    (h:NearWall F G f r₀ y₀ m₀ d₁ z l U B M C T c τ j q)
    (hg:Grades (Fintype.card N) j q τ γ α)
    (hU:0< U) (hB:1≤ B) (hM:0< M) (hC:0≤ C)
    (hT:0< T) (hc:0≤ c) (hp:p< Fintype.card N)
    (hd:∀ i k,‖d₁ i k‖≤1)
    (hbig:∀ n:ℕ,0< n→∀ᶠ i in G,
      |mix (Finset.univ.toList.map (fun k↦n•(r₀ i• d₁ i k)))
        (f i (y₀ i)) (m₀ i)| ≤ D₀*(n:ℝ)^p) :
    Z11 (fun i↦mix (Finset.univ.toList.map (fun k↦r₀ i• d₁ i k))
      (f i (y₀ i)) (m₀ i)) G (𝓝 0):=by
  let e:=fun i↦Finset.univ.toList.map (d₁ i)
  let g:=fun i x↦f i (y₀ i) (m₀ i+ r₀ i• x)
  have hs (i:ι):(e i).length= Fintype.card N∧∀ a∈ e i,‖a‖≤1:=by
    simp [e,hd]
  have hr (R:ℝ) (hR:0< R) (v:ι→ V) (hv:∀ i,‖v i‖≤ R) :=
    Screens.reflects (h.screens hR v hv) hg hU hB hM hC hT hc hR.le
  have hb (n:ℕ) (hn:0< n):∀ᶠ i in G,
      |mix ((e i).map (n • ·)) (g i) 0| ≤ D₀*(n:ℝ)^p:=by
    filter_upwards [hbig n hn] with i hi
    simpa only [g,e,mix_scale,List.map_map,Function.comp_def,smul_zero,add_zero,
      smul_comm (r₀ i) n] using hi
  simpa only [e,g,mix_scale,smul_zero,add_zero,List.map_map,Function.comp_def] using
    trace_zero hp hs hr hb
end Launch
end Wall
namespace Saddle
lemma fixed {ι V:Type*} [MetricSpace V] [CompleteSpace V]
    (P:(ι→ V)→ Prop) (F:(ι→ V)→ι→ V) (v:ι→ V) {c M:ℝ}
    (hc:0≤ c) (hc':c<1) (hv:P v) (hM:∀ i,dist (v i) (F v i)≤ M)
    (hlim:∀ f:ℕ→ι→ V,∀ g:ι→ V,
      (∀ n,P (f n))→(∀ i,Z11 (fun n↦f n i) atTop (𝓝 (g i)))→ P g)
    (hmap:∀ f,P f→ P (F f))
    (hcontract:∀ f g,P f→ P g→∀ R:ℝ,
      (∀ i,dist (f i) (g i)≤ R)→∀ i,dist (F f i) (F g i)≤ c* R) :
    ∃ g,P g∧∀ i,F g i= g i:=by
  let f:=fun n:ℕ↦F^[n] v
  have hf:∀ n,P (f n):=by
    intro n
    induction n with
    | zero => exact hv
    | succ n ih =>
      rw [show f (n+1)= F (f n) from Function.iterate_succ_apply' F n v]
      exact hmap _ ih
  have hd:∀ n i,dist (f n i) (f (n+1) i)≤ M* c^n:=by
    intro n
    induction n with
    | zero => simpa [f] using hM
    | succ n ih =>
      intro i
      simpa only [f,Function.iterate_succ_apply',pow_succ,mul_left_comm,Z14,
        mul_comm] using hcontract _ _ (hf n) (hf (n+1)) _ ih i
  choose g hg using fun i↦cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (f:=fun n↦f n i) c M hc' (fun n↦hd n i))
  have hp:=hlim f g hf hg
  refine ⟨g,hp,fun i ↦ ?_⟩
  have hd' (n:ℕ) (j:ι):dist (f n j) (g j)≤ M* c^n/(1-c) :=
    dist_le_of_le_geometric_of_tendsto (f:=fun n↦f n j) c M hc'
      (fun m↦hd m j) (hg j) n
  have ha:=(hg i).comp (tendsto_add_atTop_nat 1)
  have hb:=tendsto_pow_atTop_nhds_zero_of_lt_one hc hc'
  have h:=le_of_tendsto_of_tendsto' (ha.dist (tendsto_const_nhds (x:=F g i)))
    (tendsto_const_nhds.mul ((tendsto_const_nhds.mul hb).div_const (1- c)))
    (fun n↦show dist (f (n+1) i) (F g i)≤ c*(M* c^n/(1-c)) by
      rw [show f (n+1)= F (f n) from Function.iterate_succ_apply' F n v]
      exact hcontract _ _ (hf n) hp _ (hd' n) i)
  exact (dist_le_zero.mp (by simpa using h:dist (g i) (F g i)≤0)).symm
abbrev Plane:=ℝ × ℝ
noncomputable def err (F:Plane→ Plane) (h:ℝ) (p:Plane):Plane :=
  ( (F p).1-(1-h)* p.1,(F p).2-(1+h)* p.2 )
structure Model (F:Plane→ Plane) (R h:ℝ):Prop where
  radius:0< R
  step:0< h
  small:h≤1/10
  origin:F 0=0
  perturb:∀ p q,‖p‖≤ R→‖q‖≤ R →
    dist (err F h p) (err F h q)≤ h/10* dist p q
def Stays (F:Plane→ Plane) (R:ℝ) (p:Plane) :=
  ∀ n:ℕ,‖F^[n] p‖≤ R
variable {F:Plane→ Plane} {R h:ℝ} {p q:Plane}
lemma bounds (x:Plane) (A:ℝ):‖x‖≤ A ↔ |x.1| ≤ A ∧ |x.2| ≤ A:=by
  simp [Prod.norm_def]
lemma Stays.mem (a:Stays F R p):‖p‖≤ R:=a 0
lemma Stays.next (a:Stays F R p):Stays F R (F p):=fun n↦a (n+1)
lemma Stays.iterate (a:Stays F R p) (n:ℕ):Stays F R (F^[n] p):=by
  intro k
  rw [← Function.iterate_add_apply]
  exact a _
lemma Model.zero (a:Model F R h):Stays F R 0:=by
  intro n
  rw [Function.iterate_fixed a.origin n,norm_zero]
  exact a.radius.le
lemma Model.first (a:Model F R h) (hp:‖p‖≤ R) (hq:‖q‖≤ R) :
    dist (F p).1 (F q).1≤(1-h)*dist p.1 q.1+ h/10*dist p q:=by
  have he:=(max_le_iff.mp (a.perturb p q hp hq)).1
  rw [Real.dist_eq] at he
  rw [Real.dist_eq,Real.dist_eq]
  have hh:0≤1-h:=by linarith [a.small]
  calc
    _ = |(1-h)*(p.1-q.1)+((err F h p).1-(err F h q).1)| := by
      unfold err; dsimp; ring_nf
    _≤ _:=(abs_add_le _ _).trans (by
      rw [abs_mul,Z20 hh]; gcongr)
lemma Model.second (a:Model F R h) (hp:‖p‖≤ R) (hq:‖q‖≤ R) :
    (1+h)*dist p.2 q.2≤ dist (F p).2 (F q).2+ h/10*dist p q:=by
  have he:=(max_le_iff.mp (a.perturb p q hp hq)).2
  rw [Real.dist_eq] at he
  rw [Real.dist_eq,Real.dist_eq]
  have hh:0≤1+h:=by linarith [a.step]
  rw [← Z20 hh,← abs_mul]
  calc
    _ = |((F p).2-(F q).2)-((err F h p).2-(err F h q).2)| := by
      unfold err; dsimp; ring_nf
    _≤ _:=(abs_sub _ _).trans (add_le_add le_rfl he)
lemma Model.cone (a:Model F R h) (hp:‖p‖≤ R) (hq:‖q‖≤ R)
    (he:dist p.1 q.1≤4* dist p.2 q.2) :
    dist (F p).1 (F q).1≤4* dist (F p).2 (F q).2 ∧
    (1+h/2)* dist p.2 q.2≤ dist (F p).2 (F q).2:=by
  have hh:=a.step
  have hd:=dist_nonneg (x:=p.2) (y:=q.2)
  have hh':0≤1-h:=by linarith [a.small]
  have hd':dist p q≤4* dist p.2 q.2 :=
    max_le he (by linarith)
  have e:=Z0 hd' (by positivity:0≤ h/10)
  constructor
  · nlinarith [a.first hp hq,a.second hp hq,Z0 he hh']
  nlinarith [a.second hp hq]
lemma Model.graph (a:Model F R h) (hp:Stays F R p) (hq:Stays F R q) :
    4* dist p.2 q.2≤ dist p.1 q.1:=by
  by_contra! he
  have hd:0< dist p.2 q.2:=by linarith [dist_nonneg (x:=p.1) (y:=q.1)]
  have hb:1<1+h/2:=by linarith [a.step]
  have hm (n:ℕ) :
      dist (F^[n] p).1 (F^[n] q).1≤4* dist (F^[n] p).2 (F^[n] q).2 ∧
      (1+h/2)^n* dist p.2 q.2≤ dist (F^[n] p).2 (F^[n] q).2:=by
    induction n with
    | zero => exact ⟨he.le,by simp⟩
    | succ n ih =>
      obtain ⟨h₁,h₂⟩:=a.cone (hp n) (hq n) ih.1
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ',Z14]
      exact ⟨h₁,(Z0 ih.2 (by linarith)).trans h₂⟩
  obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt (2*R/ dist p.2 q.2) hb
  have h₁:=((bounds _ _).mp (hp n)).2
  have h₂:=((bounds _ _).mp (hq n)).2
  have ht:=(div_lt_iff₀ hd).mp hn |>.trans_le (hm n).2
  rw [Real.dist_eq] at ht
  linarith [abs_sub (F^[n] p).2 (F^[n] q).2]
lemma Model.gap (a:Model F R h) (hp:Stays F R p) (hq:Stays F R q) :
    dist p q= dist p.1 q.1:=by
  rw [Prod.dist_eq,max_eq_left]
  linarith [a.graph hp hq,dist_nonneg (x:=p.2) (y:=q.2)]
lemma Model.shrink (a:Model F R h) (hp:Stays F R p) (hq:Stays F R q) :
    dist (F p) (F q)≤(1-h/2)*dist p q:=by
  rw [a.gap hp.next hq.next]
  have ht:=a.first hp.mem hq.mem
  rw [← a.gap hp hq] at ht
  nlinarith [a.step,dist_nonneg (x:=p) (y:=q)]
lemma Model.geometric (a:Model F R h) (hp:Stays F R p) (n:ℕ) :
    ‖F^[n] p‖≤(1-h/2)^n*‖p‖:=by
  induction n with
  | zero => simp
  | succ n ih =>
    have he:=a.shrink (hp.iterate n) a.zero
    rw [a.origin,dist_zero_right,dist_zero_right] at he
    rw [Function.iterate_succ_apply',pow_succ',Z14]
    exact he.trans (Z0 ih (by linarith [a.small]))
noncomputable def update (F:Plane→ Plane) (h x:ℝ) (f:ℕ→ Plane) (n:ℕ):Plane :=
  (if n=0 then x else (F (f (n-1))).1,((f (n+1)).2-(err F h (f n)).2)/(1+h))
lemma Model.update_lip (a:Model F R h) (x:ℝ) {f g:ℕ→ Plane}
    (hf:∀ n,‖f n‖≤ R) (hg:∀ n,‖g n‖≤ R)
    {d:ℝ} (hd:∀ n,dist (f n) (g n)≤ d) (n:ℕ) :
    dist (update F h x f n) (update F h x g n)≤(1-h/2)*d:=by
  have hh:=a.step
  have hh':=a.small
  have h₀:=dist_nonneg.trans (hd n)
  have h₁:0≤1-h/2:=by linarith
  have h₂:0<1+h:=by linarith
  rw [Prod.dist_eq]
  unfold update
  dsimp only
  apply max_le
  · split
    · rw [dist_self]; positivity
    have he:=a.first (hf (n-1)) (hg (n-1))
    have hm:dist (f (n-1)).1 (g (n-1)).1≤ d:=(Z24 _ _).trans (hd _)
    nlinarith [Z0 hm (by linarith:0≤1-h),
      Z0 (hd (n-1)) hh.le]
  have he:=(max_le_iff.mp (a.perturb _ _ (hf n) (hg n))).2
  have hm:dist (f (n+1)).2 (g (n+1)).2≤ d:=(Z26 _ _).trans (hd _)
  rw [Real.dist_eq] at hm he
  rw [Real.dist_eq,← sub_div,abs_div,Z23 h₂,Z44 h₂,sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add hm he).trans ?_)
  have hk:(1+h/10)≤(1-h/2)*(1+h):=by nlinarith
  nlinarith [Z1 hk h₀,Z0 (hd n) hh.le]
lemma Model.update_maps (a:Model F R h) {x:ℝ} (hx : |x| ≤ R) (f:ℕ→ Plane)
    (hf:∀ n,‖f n‖≤ R) (n:ℕ):‖update F h x f n‖≤ R:=by
  have h₀:∀ _:ℕ,‖(0:Plane)‖≤ R:=fun _↦by simpa using a.radius.le
  have he:=a.update_lip x hf h₀ (by simpa using hf:∀ n,dist (f n) 0≤ R) n
  have hd:(1-h/2)*R≤ R:=by nlinarith [a.step,a.radius]
  rw [Prod.dist_eq] at he
  obtain ⟨h₁,h₂⟩:=max_le_iff.mp (he.trans hd)
  rw [bounds]
  unfold update err at *
  simp only [a.origin,Prod.fst_zero,Prod.snd_zero,mul_zero,sub_zero,zero_div,
    Real.dist_eq] at h₁ h₂
  refine ⟨?_,h₂⟩
  by_cases hn:n=0
  · simpa [hn] using hx
  simpa [hn] using h₁
lemma Model.fiber (a:Model F R h) {x:ℝ} (hx : |x| ≤ R) :
    ∃ y:ℝ,Stays F R (x,y):=by
  have h₀:∀ _:ℕ,‖(0:Plane)‖≤ R:=fun _↦by simpa using a.radius.le
  obtain ⟨f,hf,he⟩:=fixed (fun f:ℕ→ Plane↦∀ n,‖f n‖≤ R) (update F h x)
    (fun _↦0) (c:=1-h/2) (M:=R) (by linarith [a.small]) (by linarith [a.step])
    h₀ (fun n↦by rw [dist_zero_left]; exact a.update_maps hx _ h₀ n)
    (fun f g hf hg n↦le_of_tendsto' (hg n).norm (fun k↦hf k n))
    (a.update_maps hx) (fun f g hf hg d hd↦a.update_lip x hf hg hd)
  have hfg (n:ℕ):F (f n)= f (n+1):=by
    refine Prod.ext (by simpa [update] using congrArg Prod.fst (he (n+1))) ?_
    have hk:=congrArg Prod.snd (he n)
    simp only [update,err] at hk
    rw [div_eq_iff (by linarith [a.step]:1+h≠0)] at hk
    linarith
  have hd (n:ℕ):F^[n] (x,(f 0).2)= f n:=by
    induction n with
    | zero => exact Prod.ext (by simpa [update] using congrArg Prod.fst (he 0)) rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,hfg]
  exact ⟨(f 0).2,fun n↦(hd n).symm ▸ hf n⟩
open Classical in
noncomputable def ordinate (F:Plane→ Plane) (R x:ℝ):ℝ :=
  if he:∃ y,Stays F R (x,y) then he.choose else 0
lemma Model.axis (a:Model F R h) {x:ℝ} (hx : |x| ≤ R) :
    Stays F R (x,ordinate F R x):=by
  unfold ordinate
  rw [dif_pos (a.fiber hx)]
  exact (a.fiber hx).choose_spec
lemma Model.unique (a:Model F R h) (hp:Stays F R p):ordinate F R p.1= p.2:=by
  have hk:=a.graph (a.axis ((bounds _ _).mp hp.mem).1) hp
  simp only [dist_self] at hk
  exact dist_le_zero.mp (by linarith)
lemma Model.cross (a:Model F R h) (hp:Stays F R p) (v:Plane)
    (hv : |p.1| + 2*‖v‖≤ R) {b:ℝ} (hb : |b| ≤ 1/4) :
    ∃ q:Plane,∃ t:ℝ,Stays F R q ∧ |t| ≤ 2*‖v‖ ∧
      dist q p≤2*‖v‖∧ p+ v= q+ t•(b,(1:ℝ)):=by
  let X:=fun t:ℝ↦p.1+ v.1- t*b
  have hd:=Z8 v
  obtain ⟨hv₁,hv₂⟩:=(bounds _ _).mp (le_refl ‖v‖)
  have hx {t:ℝ} (ht : |t| ≤ 2*‖v‖):dist (X t) p.1≤2*‖v‖:=by
    simp only [Real.dist_eq,X,show ∀ u w:ℝ,p.1+u-w-p.1= u-w by intros; ring]
    have hm:=mul_le_mul ht hb (abs_nonneg _) (by positivity)
    rw [← abs_mul] at hm
    linarith [abs_sub v.1 (t*b)]
  have hs {t:ℝ} (ht : |t| ≤ 2*‖v‖):Stays F R (X t,ordinate F R (X t)):=by
    apply a.axis
    have hk:=hx ht
    rw [Real.dist_eq] at hk
    linarith [abs_sub_abs_le_abs_sub (X t) p.1]
  let T:=fun t:ℝ↦p.2+ v.2- ordinate F R (X t)
  have hT {t:ℝ} (ht : |t| ≤ 2*‖v‖) : |T t| ≤ 2*‖v‖:=by
    have he:=(a.graph (hs ht) hp).trans (hx ht)
    rw [dist_comm,Real.dist_eq] at he
    unfold T
    rw [add_sub_right_comm]
    linarith [abs_add_le (p.2- ordinate F R (X t)) v.2]
  obtain ⟨g,hg,he⟩:=fixed (fun f:Unit→ℝ ↦ |f ()| ≤ 2*‖v‖)
    (fun f _↦T (f ())) (fun _↦0) (c:=1/2) (M:=2*‖v‖) (by norm_num)
    (by norm_num) (by simp)
    (fun _↦by simpa [Real.dist_eq] using hT (t:=0) (by simp))
    (fun f g hf hg↦le_of_tendsto' (hg ()).abs hf) (fun _ hm↦hT hm) (by
      intro f g hf hg d hfg i
      change dist (T (f ())) (T (g ()))≤ _
      have hk:=a.graph (hs hf) (hs hg)
      have hh:=hfg ()
      rw [Real.dist_eq,Real.dist_eq] at hk
      rw [Real.dist_eq] at hh
      unfold T X at *
      rw [Real.dist_eq,sub_sub_sub_cancel_left,abs_sub_comm]
      rw [sub_sub_sub_cancel_left,← sub_mul,abs_mul] at hk
      simp only [abs_sub_comm (g ()) (f ())] at hk
      nlinarith [abs_nonneg (f ()- g ())])
  refine ⟨_,g (),hs hg,hg,(a.gap (hs hg) hp).le.trans (hx hg),?_⟩
  have ht:=he ()
  change T (g ())= g () at ht
  unfold T at ht
  ext <;> simp [X] at *
  linarith
noncomputable def crop (R x:ℝ):=max (-R) (min R x)
noncomputable def clip (R:ℝ) (p:Plane):Plane:=(crop R p.1,crop R p.2)
lemma crop_bound (hR:0≤ R) (x:ℝ) : |crop R x| ≤ R :=
  abs_le.mpr ⟨Z24 _ _,max_le (by linarith) (min_le_left _ _)⟩
lemma crop_lip (R x y:ℝ):dist (crop R x) (crop R y)≤ dist x y:=by
  simp only [Real.dist_eq,crop]
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  simp only [sub_self,abs_zero,max_le_iff]
  refine ⟨abs_nonneg _,(abs_min_sub_min_le_max _ _ _ _).trans ?_⟩
  simp
lemma clip_bound (hR:0≤ R) (p:Plane):‖clip R p‖≤ R :=
  (bounds _ _).mpr ⟨crop_bound hR _,crop_bound hR _⟩
lemma clip_id (hp:‖p‖≤ R):clip R p= p:=by
  obtain ⟨hx,hy⟩:=(bounds _ _).mp hp
  simp [clip,crop,min_eq_right (abs_le.mp hx).2,min_eq_right (abs_le.mp hy).2,
    max_eq_right (abs_le.mp hx).1,max_eq_right (abs_le.mp hy).1]
lemma clip_lip (R:ℝ) (p q:Plane):dist (clip R p) (clip R q)≤ dist p q :=
  max_le_max (crop_lip R p.1 q.1) (crop_lip R p.2 q.2)
lemma Model.lip (a:Model F R h) (hp:‖p‖≤ R) (hq:‖q‖≤ R) :
    dist (F p) (F q)≤(1+1.1*h)*dist p q:=by
  have hh:=a.step
  have hx:dist p.1 q.1≤ dist p q:=Z24 _ _
  have hy:dist p.2 q.2≤ dist p q:=Z26 _ _
  have hd:=dist_nonneg (x:=p) (y:=q)
  apply max_le
  · nlinarith [a.first hp hq,Z0 hx (by linarith [a.small]:0≤1-h)]
  have he:=(max_le_iff.mp (a.perturb p q hp hq)).2
  rw [Real.dist_eq] at he hy ⊢
  calc
    _ = |(1+h)*(p.2-q.2)+((err F h p).2-(err F h q).2)| := by
      unfold err; dsimp; ring_nf
    _≤ _:=(abs_add_le _ _).trans (by
      rw [abs_mul,Z20 (by linarith:0≤1+h)]; nlinarith)
abbrev Bundle:=Plane→ Plane →L[ℝ] Plane
structure LinearData (D:Bundle) (R h K:ℝ):Prop where
  step:0< h
  small:h≤1/10
  bound:0≤ K
  first:∀ p,‖p‖≤ R→∀ u,|(D p u).1-(1+h)*u.1| ≤ h/10*‖u‖
  second:∀ p,‖p‖≤ R→∀ u,|(D p u).2-(1-h)*u.2| ≤ h/10*‖u‖
  lip:∀ p q,‖p‖≤ R→‖q‖≤ R→∀ u,‖u‖≤1 →
    dist (D p u) (D q u)≤ h*K*dist p q
noncomputable def ratio (v:Plane):=v.2/v.1
noncomputable def slope (D:Bundle) (p:Plane) (t:ℝ):=ratio (D p (1,t))
noncomputable def factor (D:Bundle) (p:Plane) (t:ℝ):=(D p (1,t)).1
variable {D:Bundle} {K t s:ℝ}
lemma vec_unit (ht : |t| ≤ 1/4):‖((1:ℝ),t)‖=1:=by
  simp [Prod.norm_def,max_eq_left (show |t| ≤ 1 by linarith)]
lemma LinearData.scale (a:LinearData D R h K) (hp:‖p‖≤ R) (ht : |t| ≤ 1/4) :
    1+0.9*h≤ factor D p t∧ factor D p t≤1+1.1*h:=by
  have ha:=a.first p hp (1,t)
  rw [vec_unit ht,mul_one] at ha
  simp only [mul_one] at ha
  unfold factor
  constructor <;> linarith [abs_le.mp ha]
lemma LinearData.pos (a:LinearData D R h K) (hp:‖p‖≤ R) (ht : |t| ≤ 1/4) :
    0<(D p (1,t)).1 :=
  lt_of_lt_of_le (by linarith [a.step]:0<1+0.9*h) (a.scale hp ht).1
lemma LinearData.narrow (a:LinearData D R h K) (hp:‖p‖≤ R) (ht : |t| ≤ 1/4) :
    |slope D p t| ≤ 1/4:=by
  have ha:=a.second p hp (1,t)
  rw [vec_unit ht,mul_one] at ha
  have hb:=(a.scale hp ht).1
  unfold factor at hb
  rw [slope,ratio,abs_div,Z23 (a.pos hp ht),Z44 (a.pos hp ht)]
  have he:=Z0 ht (by linarith [a.small]:0≤1-h)
  rw [← Z20 (by linarith [a.small]:0≤1-h),← abs_mul,Z20 (by linarith [a.small]:0≤1-h)] at he
  linarith [a.step,abs_sub_abs_le_abs_sub (D p (1,t)).2 ((1-h)*t)]
lemma LinearData.image (a:LinearData D R h K) (hp:‖p‖≤ R) (ht : |t| ≤ 1/4) :
    D p (1,t)= factor D p t•((1:ℝ),slope D p t):=by
  ext <;> simp [factor,slope,ratio,mul_div_cancel₀ _ (a.pos hp ht).ne']
lemma ratio_gap {u v:Plane} (hu:0< u.1) (hv:0< v.1)
    (hr : |ratio v| ≤ 1/4) :
    u.1* dist (ratio u) (ratio v)≤ dist u.2 v.2+ dist u.1 v.1/4:=by
  simp only [Real.dist_eq]
  nth_rw 1 [← Z23 hu]
  rw [← abs_mul]
  have he:u.1*(ratio u- ratio v)=(u.2-v.2)-(u.1-v.1)* ratio v:=by
    rw [mul_sub,sub_mul]
    unfold ratio
    rw [mul_div_cancel₀ _ hu.ne',mul_div_cancel₀ _ hv.ne']
    ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  nlinarith [abs_nonneg (u.1-v.1)]
lemma LinearData.contract (a:LinearData D R h K) (hp:‖p‖≤ R)
    (ht : |t| ≤ 1/4) (hs : |s| ≤ 1/4) :
    dist (slope D p t) (slope D p s)≤(1-1.5*h)*dist t s:=by
  have he:=ratio_gap (a.pos hp ht) (a.pos hp hs) (a.narrow hp hs)
  have v:((1:ℝ),t)-((1:ℝ),s)=(0,t-s):=by simp
  have hv:‖((1:ℝ),t)-((1:ℝ),s)‖ = |t-s| := by simp [v,Prod.norm_def]
  have h₁:=a.first _ hp (((1:ℝ),t)-((1:ℝ),s))
  have h₂:=a.second _ hp (((1:ℝ),t)-((1:ℝ),s))
  rw [hv,map_sub] at h₁ h₂
  simp only [Prod.fst_sub,Prod.snd_sub,sub_self,mul_zero,sub_zero] at h₁ h₂
  have h₃ : |(D p (1,t)).2-(D p (1,s)).2| ≤ h/10*|t-s| + (1-h)*|t-s| := by
    have he':=abs_sub_abs_le_abs_sub
      ((D p (1,t)).2-(D p (1,s)).2) ((1-h)*(t-s))
    rw [abs_mul,Z20 (by linarith [a.small]:0≤1-h)] at he'
    linarith
  have hh:0<1+0.9*h:=by linarith [a.step]
  apply le_of_mul_le_mul_left _ hh
  refine (Z1 (a.scale hp ht).1 dist_nonneg).trans (he.trans ?_)
  simp only [Real.dist_eq]
  have hn:1-0.875*h≤(1+0.9*h)*(1-1.5*h):=by nlinarith [a.step,a.small]
  linarith [Z1 hn (abs_nonneg (t-s))]
lemma LinearData.move (a:LinearData D R h K) (hp:‖p‖≤ R) (hq:‖q‖≤ R)
    (ht : |t| ≤ 1/4) :
    dist (slope D p t) (slope D q t)≤1.25*h*K*dist p q:=by
  have he:=ratio_gap (a.pos hp ht) (a.pos hq ht) (a.narrow hq ht)
  have hm:=a.lip p q hp hq (1,t) (vec_unit ht).le
  obtain ⟨h₁,h₂⟩:=max_le_iff.mp hm
  have hh:1≤ factor D p t:=by linarith [a.step,(a.scale hp ht).1]
  refine (Z22 dist_nonneg hh).trans (he.trans ?_)
  linarith
structure Field (F:Plane→ Plane) (D:Bundle) (R K:ℝ) (u:Plane→ℝ):Prop where
  narrow:∀ p,|u p| ≤ 1/4
  lip:∀ p q,‖p‖≤ R→‖q‖≤ R→ dist (u p) (u q)≤5*K*dist p q
  moves:∀ p,‖p‖≤ R→‖F p‖≤ R →
    D (F p) (1,u (F p))= factor D (F p) (u (F p))•((1:ℝ),u p)
lemma invariant (a:Model F R h) (d:LinearData D R h K) :
    ∃ u:Plane→ℝ,Field F D R K u:=by
  let P:=fun u:Plane→ℝ↦(∀ p,|u p| ≤ 1/4) ∧
    ∀ p q,‖p‖≤ R→‖q‖≤ R→ dist (u p) (u q)≤5*K*dist p q
  let z:=fun p↦clip R (F p)
  let T:=fun (u:Plane→ℝ) p↦slope D (z p) (u (z p))
  have hz (p):‖z p‖≤ R:=clip_bound a.radius.le _
  have hK:=d.bound
  have hh:=a.step
  have hh':=a.small
  have hc:0≤1-1.5*h:=by linarith
  have hm (u:Plane→ℝ) (hu:P u):P (T u):=by
    refine ⟨fun p↦d.narrow (hz p) (hu.1 _),?_⟩
    intro p q hp hq
    have h₁:=d.contract (hz p) (hu.1 (z p)) (hu.1 (z q))
    have h₂:=d.move (hz p) (hz q) (hu.1 (z q))
    have h₃:=(clip_lip R _ _).trans (a.lip hp hq)
    have h₄:((1-1.5*h)*5+1.25*h)*(1+1.1*h)≤5:=by nlinarith
    have h₅:0≤((1-1.5*h)*5+1.25*h)*K:=by positivity
    refine (dist_triangle _ (slope D (z p) (u (z q))) _).trans
      ((add_le_add (h₁.trans (Z0
        (hu.2 _ _ (hz p) (hz q)) hc)) h₂).trans ?_)
    change dist (z p) (z q)≤ _ at h₃
    linarith only [Z0 h₃ h₅,
      Z1 h₄ (show 0≤ K*dist p q by positivity)]
  have hv:P (fun _↦0) :=
    ⟨by norm_num,fun p q _ _↦by rw [dist_self]; positivity⟩
  obtain ⟨u,hu,he⟩:=fixed P T _ hc (by linarith) hv
    (M:=1/4) (fun p↦by simpa [Real.dist_eq] using (hm _ hv).1 p)
    (fun f g hf hg↦⟨fun p↦le_of_tendsto' (hg p).abs (fun k↦(hf k).1 p),
      fun p q hp hq↦le_of_tendsto' ((hg p).dist (hg q)) (fun k↦(hf k).2 p q hp hq)⟩)
    hm (fun u v hu hv r hr p ↦
      (d.contract (hz p) (hu.1 _) (hv.1 _)).trans (Z0 (hr _) hc))
  refine ⟨u,hu.1,hu.2,?_⟩
  intro p _ hp
  have hx:slope D (F p) (u (F p))= u p:=by simpa [T,z,clip_id hp] using he p
  rw [d.image hp (hu.1 _),hx]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/proofs/mo-78082.lean#L83-L97 (via LTS Wiki)
open MeasureTheory Filter Topology
private lemma abs_log_one_add_sub_le {a b:ℝ} (ha:0≤ a) (hb:0≤ b) :
    |Real.log (1+ a)- Real.log (1+ b)| ≤ |a- b| := by
  wlog hle:a≤ b generalizing a b
  · rw [abs_sub_comm,abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hle)
  have h1a:0<1+ a:=by linarith
  have h1b:0<1+ b:=by linarith
  have hlog_le:Real.log (1+ a)≤ Real.log (1+ b):=Real.log_le_log h1a (by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr hlog_le),abs_of_nonpos (sub_nonpos.mpr hle),neg_sub,neg_sub]
  rw [← Real.log_div h1b.ne' h1a.ne']
  have hsub:(1+ b)/(1+ a)-1≤ b- a:=by
    have:(1+ b)/(1+ a)-1=(b- a)/(1+ a):=by field_simp [h1a.ne']; ring
    rw [this]
    exact div_le_self (by linarith) (by linarith)
  exact (Real.log_le_sub_one_of_pos (div_pos h1b h1a)).trans hsub
variable {u:Plane→ℝ}
noncomputable def rate (D:Bundle) (u:Plane→ℝ) (p:Plane) :=
  Real.log (factor D p (u p))
lemma LinearData.rate_pos (a:LinearData D R h K) (e:Field F D R K u) (hp:‖p‖≤ R) :
    0< rate D u p:=Real.log_pos (by linarith [(a.scale hp (e.narrow p)).1,a.step])
lemma LinearData.variation (a:LinearData D R h K) (e:Field F D R K u)
    (hp:‖p‖≤ R) (hq:‖q‖≤ R) :
    |rate D u p- rate D u q| ≤ 1.5*h*K*dist p q:=by
  have h₁:0≤ factor D p (u p)-1:=by linarith [(a.scale hp (e.narrow p)).1,a.step]
  have h₂:0≤ factor D q (u q)-1:=by linarith [(a.scale hq (e.narrow q)).1,a.step]
  have ht:=abs_log_one_add_sub_le h₁ h₂
  rw [add_sub_cancel,add_sub_cancel,sub_sub_sub_cancel_right] at ht
  have hv:=a.first _ hp (((1:ℝ),u p)-((1:ℝ),u q))
  rw [map_sub] at hv
  simp only [Prod.fst_sub,sub_self,mul_zero,sub_zero,Prod.norm_def,Real.norm_eq_abs,
    Prod.snd_sub,abs_zero,max_eq_right (abs_nonneg (u p- u q))] at hv
  have hk:=(max_le_iff.mp (a.lip _ _ hp hq (1,u q) (vec_unit (e.narrow q)).le)).1
  have he:=e.lip _ _ hp hq
  rw [Real.dist_eq] at he hk
  refine ht.trans ?_
  unfold factor
  linarith only [hv,hk,Z0 he a.step.le,
    abs_sub_le (D p (1,u p)).1 (D p (1,u q)).1 (D q (1,u q)).1]
structure Transport (F:Plane→ Plane) (E:Bundle) (R h K:ℝ)
    (w:Plane→ Plane) (ρ:Plane→ℝ):Prop where
  step:∀ p,‖p‖≤ R→‖F p‖≤ R →
    E p (w p)= Real.exp (ρ p)• w (F p)
  dev:∀ p,Stays F R p → |ρ p-ρ 0| ≤ 1.5*h*K*‖p‖
noncomputable def total (F:Plane→ Plane) (ρ:Plane→ℝ) (p:Plane) (n:ℕ) :=
  ∑ i∈ Finset.range n,ρ (F^[i] p)
noncomputable def along (F:Plane→ Plane) (E:Bundle) (p:Plane) :
    ℕ→ Plane →L[ℝ] Plane
  | 0 => ContinuousLinearMap.id ℝ Plane
  | n+1 => (E (F^[n] p)).comp (along F E p n)
variable {G:Plane→ Plane} {E:Bundle} {w:Plane→ Plane} {ρ:Plane→ℝ}
lemma Transport.iterate (e:Transport F E R h K w ρ) {n:ℕ}
    (hp:∀ i≤ n,‖F^[i] p‖≤ R) :
    along F E p n (w p)= Real.exp (total F ρ p n)• w (F^[n] p):=by
  induction n with
  | zero => simp [along,total]
  | succ n ih =>
    have hn:=hp (n+1) le_rfl
    rw [Function.iterate_succ_apply'] at hn
    rw [along,ContinuousLinearMap.comp_apply,ih (fun i h'↦hp i (by omega)),map_smul,
      e.step _ (hp n (by omega)) hn,smul_smul,← Real.exp_add,Function.iterate_succ_apply']
    simp [total,Finset.sum_range_succ]
lemma Transport.distortion (e:Transport F E R h K w ρ) (a:Model F R h)
    (hK:0≤ K) (hp:Stays F R p) (n:ℕ) :
    |total F ρ p n- n*ρ 0| ≤ 3*K*(‖p‖-‖F^[n] p‖):=by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have hn:=(hp.iterate n)
    have he:=e.dev _ hn
    have hs:=a.shrink hn a.zero
    rw [a.origin,dist_zero_right,dist_zero_right] at hs
    rw [Function.iterate_succ_apply',show total F ρ p (n+1)= total F ρ p n+ρ (F^[n] p)
      from Finset.sum_range_succ _ _,Nat.cast_succ,add_mul,one_mul,add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add ih he).trans ?_)
    linarith only [Z0 hs hK]
lemma Transport.bound (e:Transport F E R h K w ρ) (a:Model F R h)
    (hK:0≤ K) (hp:Stays F R p) (n:ℕ) :
    Real.exp (total F ρ p n)≤ Real.exp (3*K*‖p‖)* Real.exp (n*ρ 0):=by
  rw [← Real.exp_add,Real.exp_le_exp]
  nlinarith [(abs_le.mp (e.distortion a hK hp n)).2,Z8 (F^[n] p)]
noncomputable def ray (u:Plane→ℝ) (p:Plane):Plane:=(1,u p)
noncomputable def ret (F:Plane→ Plane) (D:Bundle) (u:Plane→ℝ) (p:Plane) :=
  -rate D u (F p)
lemma Field.slow (e:Field F D R K u) (a:Model F R h) (d:LinearData D R h K)
    (he:∀ p,‖p‖≤ R→‖F p‖≤ R→∀ x,E p (D (F p) x)= x) :
    Transport F E R h K (ray u) (ret F D u):=by
  constructor
  · intro p hp hq
    have ht:=he p hp hq (1,u (F p))
    rw [e.moves p hp hq,map_smul] at ht
    unfold ray ret rate
    have hv:0< factor D (F p) (u (F p)):=d.pos hq (e.narrow _)
    rw [Real.exp_neg,Real.exp_log hv,← ht,inv_smul_smul₀]
    exact (d.pos hq (e.narrow _)).ne'
  intro p hp
  have hn:=a.shrink hp a.zero
  rw [a.origin,dist_zero_right,dist_zero_right] at hn
  have hm:‖F p‖≤‖p‖:=hn.trans (by nlinarith [a.step,Z8 p])
  simp only [ret,a.origin,neg_sub_neg,abs_sub_comm (rate D u 0)]
  have ht:=d.variation e hp.next.mem a.zero.mem
  rw [dist_zero_right] at ht
  exact ht.trans (Z0 hm (by have:=d.bound; have:=d.step; positivity))
lemma Field.fast (e:Field F D R K u) (d:LinearData D R h K)
    (he:∀ p,‖p‖≤ R→‖G p‖≤ R→ F (G p)= p) :
    Transport G D R h K (ray u) (rate D u):=by
  constructor
  · intro p hp hq
    have ht:=e.moves (G p) hq (by rwa [he p hp hq])
    rw [he p hp hq] at ht
    have hv:0< factor D p (u p):=d.pos hp (e.narrow _)
    unfold ray rate
    rwa [Real.exp_log hv]
  intro p hp
  simpa using d.variation e hp.mem (show ‖(0:Plane)‖≤ R by
    simpa using (Z8 p).trans hp.mem)
def flipBase (F:Plane→ Plane) (p:Plane):=(F p.swap).swap
noncomputable def flipLin (D:Bundle) (p:Plane):Plane →L[ℝ] Plane :=
  let A:=(ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap
  A.comp ((D p.swap).comp A)
lemma flip_apply (D:Bundle) (p x:Plane) :
    flipLin D p x=(D p.swap x.swap).swap:=rfl
lemma flip_norm (p:Plane):‖p.swap‖=‖p‖:=by simp [Prod.norm_def,max_comm]
lemma flip_iter (F:Plane→ Plane) (p:Plane) (n:ℕ) :
    (flipBase F)^[n] p.swap=(F^[n] p).swap:=by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]; rfl
lemma Stays.flip (hp:Stays F R p):Stays (flipBase F) R p.swap:=by
  intro n
  rw [flip_iter,flip_norm]
  exact hp n
lemma Transport.flip (e:Transport (flipBase F) (flipLin E) R h K w ρ) :
    Transport F E R h K (flipBase w) (fun p↦ρ p.swap):=by
  constructor
  · intro p hp hq
    have ht:=e.step p.swap (by rwa [flip_norm]) (by
      change ‖(F p).swap‖≤ R; rwa [flip_norm])
    exact congrArg Prod.swap ht
  intro p hp
  have hd:=e.dev _ hp.flip
  rw [flip_norm] at hd
  exact hd
noncomputable def other (v:Plane→ℝ) (p:Plane):Plane:=(v p,1)
def area (x y:Plane):=x.1*y.2- x.2*y.1
lemma det_lower (ht : |t| ≤ 1/4) (hs : |s| ≤ 1/4) :
    0.9≤1- t*s:=by
  have ha:=mul_le_mul ht hs (abs_nonneg s) (by norm_num)
  rw [← abs_mul] at ha
  linarith [le_abs_self (t*s)]
lemma area_scale (x y:Plane) (r s:ℝ) :
    area (r• x) (s• y)= r*s*area x y:=by simp [area]; ring
lemma resolve (ht : |t| ≤ 1/4) (hs : |s| ≤ 1/4) (x:Plane) :
    ∃ a b:ℝ,|a| ≤ 2*‖x‖ ∧ |b| ≤ 2*‖x‖ ∧
      x= a•((1:ℝ),t)+ b•(s,(1:ℝ)):=by
  have ha:=det_lower ht hs
  have hh:0<1-t*s:=by linarith
  obtain ⟨hx,hy⟩:=(bounds x _).mp (le_refl _)
  have hn:=Z8 x
  refine ⟨(x.1-s*x.2)/(1-t*s),(x.2-t*x.1)/(1-t*s),?_,?_,?_⟩
  · rw [abs_div,Z23 hh,Z44 hh]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    nlinarith [mul_le_mul hs hy (abs_nonneg _) (by norm_num)]
  · rw [abs_div,Z23 hh,Z44 hh]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    nlinarith [mul_le_mul ht hx (abs_nonneg _) (by norm_num)]
  ext <;> simp <;> apply mul_left_cancel₀ hh.ne' <;>
    simp only [mul_add,← Z14,mul_div_cancel₀ _ hh.ne'] <;> ring
variable {v σ τ:Plane→ℝ} {c:ℝ}
lemma exponents (a:Model F R h) (e:Transport F E R h K (ray u) σ)
    (f:Transport F E R h K (other v) τ) (hu : |u 0| ≤ 1/4) (hv : |v 0| ≤ 1/4)
    (ha:∀ x y,area (E 0 x) (E 0 y)= area x y):τ 0 = -σ 0:=by
  have he:=e.step _ a.zero.mem a.zero.next.mem
  have hf:=f.step _ a.zero.mem a.zero.next.mem
  have ht:=ha (ray u 0) (other v 0)
  rw [he,hf,a.origin,area_scale,← Real.exp_add] at ht
  have hn:0< area (ray u 0) (other v 0):=by
    simp only [ray,other,area,one_mul]
    linarith [det_lower hu hv]
  have hq:Real.exp (σ 0+τ 0)=1 :=
    mul_right_cancel₀ hn.ne' (ht.trans (one_mul _).symm)
  linarith [Real.exp_injective (hq.trans Real.exp_zero.symm)]
structure Paired (F:Plane→ Plane) (E:Bundle) (R h K c:ℝ)
    (u v σ τ:Plane→ℝ):Prop where
  model:Model F R h
  nonneg:0≤ K
  pos:0< c
  first:∀ p,|u p| ≤ 1/4
  second:∀ p,|v p| ≤ 1/4
  slow:Transport F E R h K (ray u) σ
  fast:Transport F E R h K (other v) τ
  atSlow:σ 0 = -c
  atFast:τ 0= c
structure Return (F G:Plane→ Plane) (E D:Bundle) (R h K:ℝ):Prop where
  left:Model F R h
  right:Model (flipBase G) R h
  pull:LinearData D R h K
  push:LinearData (flipLin E) R h K
  inverse:∀ p,‖p‖≤ R→‖F p‖≤ R→ G (F p)= p
  inverse':∀ p,‖p‖≤ R→‖G p‖≤ R→ F (G p)= p
  df:∀ p,‖p‖≤ R→‖F p‖≤ R→∀ x,E p (D (F p) x)= x
  dg:∀ p,‖p‖≤ R→‖G p‖≤ R→∀ x,D p (E (G p) x)= x
  volume:∀ x y,area (E 0 x) (E 0 y)= area x y
lemma Return.rigid (a:Return F G E D R h K) (hp:Stays F R p)
    (hq:Stays G R p):p=0:=by
  have h₁:=a.left.graph hp a.left.zero
  have h₂:=a.right.graph hq.flip a.right.zero
  simp only [Prod.snd_zero,Prod.fst_zero,Prod.fst_swap,Prod.snd_swap] at h₁ h₂
  have hx:=dist_nonneg (x:=p.1) (y:=(0:ℝ))
  have hy:=dist_nonneg (x:=p.2) (y:=(0:ℝ))
  exact Prod.ext (dist_le_zero.mp (by change dist p.1 0≤0; linarith))
    (dist_le_zero.mp (by change dist p.2 0≤0; linarith))
lemma Return.fields (a:Return F G E D R h K) (eu:Field F D R K u)
    (ev:Field (flipBase G) (flipLin E) R K v) :
    let c:=rate D u 0
    Paired F E R h K c u (v∘ Prod.swap) (ret F D u) (rate (flipLin E) v∘ Prod.swap) ∧
    Paired (flipBase G) (flipLin D) R h K c v (u∘ Prod.swap)
      (ret (flipBase G) (flipLin E) v) (rate D u∘ Prod.swap):=by
  intro c
  have hs:=eu.slow a.left a.pull a.df
  have ht:=eu.fast a.pull a.inverse'
  have hs':Transport (flipBase G) (flipLin D) R h K (ray v)
      (ret (flipBase G) (flipLin E) v):=by
    apply ev.slow a.right a.push
    intro p hp hq x
    have hm:‖G p.swap‖≤ R:=by simpa [flipBase,flip_norm] using hq
    exact congrArg Prod.swap (a.dg _ (by rwa [flip_norm]) hm x.swap)
  have ht':Transport (flipBase F) (flipLin E) R h K (ray v) (rate (flipLin E) v):=by
    apply ev.fast a.push
    intro p hp hq
    have hm:‖F p.swap‖≤ R:=by simpa [flipBase,flip_norm] using hq
    exact congrArg Prod.swap (a.inverse _ (by rwa [flip_norm]) hm)
  have hv:Transport F E R h K (other (v∘ Prod.swap)) (rate (flipLin E) v∘ Prod.swap) :=
    ht'.flip
  have hu:Transport (flipBase G) (flipLin D) R h K (other (u∘ Prod.swap))
      (rate D u∘ Prod.swap) :=
    Transport.flip (F:=flipBase G) (E:=flipLin D) ht
  have he:=exponents a.left hs hv (eu.narrow 0) (ev.narrow _) a.volume
  change rate (flipLin E) v 0 = - -rate D u (F 0) at he
  rw [a.left.origin,neg_neg] at he
  have hc:0< c:=a.pull.rate_pos eu a.left.zero.mem
  exact ⟨⟨a.left,a.pull.bound,hc,eu.narrow,fun _↦ev.narrow _,hs,hv,
    by simp [ret,a.left.origin,c],he⟩,
    ⟨a.right,a.push.bound,hc,ev.narrow,fun _↦eu.narrow _,hs',hu,
      by simp only [ret,a.right.origin,he,c],rfl⟩⟩
lemma Paired.tangent (a:Paired F E R h K c u v σ τ)
    (hp:Stays F R p) (n:ℕ) (x:Plane) :
    ‖along F E p n x‖≤4* Real.exp (3*K*‖p‖)* Real.exp (n*c)*‖x‖:=by
  have hs:=a.slow.bound a.model a.nonneg hp n
  have ht:=a.fast.bound a.model a.nonneg hp n
  rw [a.atFast] at ht
  rw [a.atSlow] at hs
  have hs':Real.exp (total F σ p n)≤ Real.exp (3*K*‖p‖)* Real.exp (n*c) :=
    hs.trans (by gcongr; linarith [a.pos])
  obtain ⟨b,d,hb,hd,hx⟩:=resolve (a.first p) (a.second p) x
  change x= b• ray u p+ d• other v p at hx
  have hr:‖ray u (F^[n] p)‖=1:=vec_unit (a.first _)
  have ho:‖other v (F^[n] p)‖=1 :=
    (flip_norm ((1:ℝ),v (F^[n] p))).trans (vec_unit (a.second _))
  have hh:∀ i≤ n,‖F^[i] p‖≤ R:=fun i _↦hp i
  nth_rw 1 [hx]
  rw [map_add,map_smul,map_smul,a.slow.iterate hh,a.fast.iterate hh]
  apply (norm_add_le _ _).trans
  simp only [Z36,hr,ho,Real.norm_eq_abs,Real.abs_exp,mul_one]
  calc
    _≤(2*‖x‖)*(Real.exp (3*K*‖p‖)*Real.exp (n*c)) +
        (2*‖x‖)*(Real.exp (3*K*‖p‖)*Real.exp (n*c)):=by gcongr
    _= _:=by ring
lemma Paired.product (a:Paired F E R h K c u v σ τ)
    (hp:Stays F R p) (n:ℕ) :
    Real.exp (total F σ p n)* Real.exp (total F τ p n)≤ Real.exp (6*K*‖p‖):=by
  have hs:=a.slow.bound a.model a.nonneg hp n
  have ht:=a.fast.bound a.model a.nonneg hp n
  refine (mul_le_mul hs ht (Real.exp_pos _).le (by positivity)).trans_eq ?_
  rw [a.atSlow,a.atFast,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  congr 1
  ring
lemma Paired.exact (a:Paired F E R h K c u v σ τ) (n:ℕ) :
    total F σ 0 n = -(n*c)∧ total F τ 0 n= n*c:=by
  simp [total,Function.iterate_fixed a.model.origin,a.atSlow,a.atFast]
structure Site (F:Plane→ Plane) (R h r:ℝ) (p:Plane):Prop where
  bounded:Stays F R p
  lower:r≤‖p‖
  upper:‖p‖≤(1+h/8)*r
variable {r:ℝ}
lemma Site.before (b:Site F R h r p) (a:Model F R h) (hr:0< r)
    (hq:Site F R h r q) {n:ℕ} (hn:0< n) :
    h*r/4≤ dist (F^[n] p) q:=by
  have hh:=a.step
  have hh':=a.small
  have hu:0≤1-h/2:=by linarith
  have he:(1-h/2)^n≤1-h/2:=pow_le_of_le_one hu (by linarith) hn.ne'
  have ht:=(a.geometric b.bounded n).trans (mul_le_mul he b.upper (Z8 _) hu)
  have hd:=norm_sub_norm_le q (F^[n] p)
  rw [← Z5,dist_comm] at hd
  linarith [hq.lower,Z31 (sq_nonneg h) hr.le,mul_pos hh hr]
lemma Return.inside (a:Return F G E D R h K) {n:ℕ}
    (hb:∀ k≤ n,‖G^[k] p‖≤ R) (k:ℕ) (hk:k≤ n) :
    F^[k] (G^[n] p)= G^[n-k] p:=by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih (by omega),show n-k= n-(k+1)+1 by omega,
      Function.iterate_succ_apply']
    apply a.inverse' _ (hb _ (by omega))
    rw [← Function.iterate_succ_apply' G (n-(k+1)) p]
    exact hb _ (by omega)
lemma Site.after (b:Site F R h r p) (a:Return F G E D R h K) (hr:0< r)
    (hq:Site F R h r q) {n:ℕ} (hn:0< n)
    (hb:∀ k≤ n,‖G^[k] p‖≤ R) :
    h*r/4≤ dist (G^[n] p) q:=by
  have ha:=a.left
  have hh:=ha.step
  have hh':=ha.small
  have hu:0≤1-h/2:=by linarith
  have he:(1-h/2)^n≤1-h/2:=pow_le_of_le_one hu (by linarith) hn.ne'
  have ho:F^[n] (G^[n] p)= p:=by simpa using a.inside hb n le_rfl
  have hs:Stays F R (G^[n] p):=by
    intro k
    rcases le_total k n with hk|hk
    · rw [a.inside hb k hk]
      exact hb _ (by omega)
    rw [show k= k-n+n by omega,Function.iterate_add_apply,ho]
    exact b.bounded _
  have ht:=(ha.geometric hs n).trans (Z1 he (Z8 _))
  rw [ho] at ht
  have hd:=norm_sub_norm_le (G^[n] p) q
  rw [← Z5] at hd
  by_contra! hw
  have hm:‖G^[n] p‖<(1+h/8)*r+ h*r/4:=by linarith [hq.upper]
  linarith [b.lower,Z0 hm.le hu,Z31 (sq_nonneg h) hr.le,mul_pos hh hr]
lemma Model.sites (a:Model F R h) (hr:0< r) (hb:(1+h/8)*r≤ R)
    (N:ℕ) (hN:0< N) :
    ∃ p:Fin N→ Plane,(∀ i,Site F R h r (p i)) ∧
      ∀ i j,i≠ j→ h*r/(8*N)≤ dist (p i) (p j):=by
  let d:=h*r/(8*(N:ℝ))
  let x:=fun i:Fin N↦r+(i.val:ℝ)*d
  have hh:=a.step
  have hd:0< d:=by unfold d; positivity
  have hd':(N:ℝ)*d= h*r/8:=by
    unfold d
    field_simp
  have hx (i):r≤ x i∧ x i≤(1+h/8)*r:=by
    have hk:(i.val:ℝ)≤ N:=by exact_mod_cast (i.isLt.le)
    unfold x
    constructor
    · exact Z32 (by positivity)
    linarith [Z1 hk hd.le]
  let P:=fun i↦(x i,ordinate F R (x i))
  have hp (i):Stays F R (P i):=a.axis (by
    rw [Z23 (hr.trans_le (hx i).1)]
    exact (hx i).2.trans hb)
  refine ⟨P,fun i ↦ ?_,?_⟩
  · have hn:‖P i‖= x i:=by
      have hm:=a.gap (hp i) a.zero
      simpa [P,Real.dist_eq,Z23 (hr.trans_le (hx i).1)] using hm
    exact ⟨hp i,hn.ge.trans' (hx i).1,hn.le.trans (hx i).2⟩
  intro i j hij
  wlog hlt:i< j generalizing i j
  · rw [dist_comm]
    exact this _ _ hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  have hi:(i.val:ℝ)+1≤ j.val:=by exact_mod_cast (show i.val+1≤ j.val from hlt)
  rw [a.gap (hp i) (hp j),Real.dist_eq,abs_sub_comm]
  change d ≤ |x j- x i|
  apply le_trans _ (le_abs_self _)
  unfold x
  linarith [Z1 hi hd.le]
end Saddle
namespace Weights
open Wall Saddle
/-- Relative lengths of the two distinguished steps are measured in logarithms.
The factor accounts for their product,not their minimum. -/
noncomputable def weight (t R x y:ℝ) :=
  Real.exp (t* Real.log R-0.01*(Real.log x+ Real.log y))
variable {R x y t q γ:ℝ}
lemma weight_pos:0< weight t R x y:=Real.exp_pos _
lemma weight_base (hR:0< R) (hx:x∈ Ioc 0 1) (hy:y∈ Ioc 0 1) :
    R^t≤ weight t R x y:=by
  rw [Real.rpow_def_of_pos hR,weight,Real.exp_le_exp]
  linarith [Real.log_nonpos hx.1.le hx.2,Real.log_nonpos hy.1.le hy.2]
lemma weight_transport {a b u v:ℝ} (hR:0< R) (hx:0< x) (hy:0< y)
    (hab:a+ b≤ v) :
    weight t R x y≤ Real.exp ((t-0.02)* u+0.01*v) *
      weight t (R/Real.exp u) (x*Real.exp a/Real.exp u) (y*Real.exp b/Real.exp u):=by
  unfold weight
  rw [← Real.exp_add,Real.exp_le_exp,Real.log_div hR.ne' (Real.exp_pos _).ne',
    Real.log_div (by positivity) (Real.exp_pos _).ne',
    Real.log_div (by positivity) (Real.exp_pos _).ne',
    Real.log_mul hx.ne' (Real.exp_pos _).ne',Real.log_mul hy.ne' (Real.exp_pos _).ne']
  simp only [Real.log_exp]
  linarith
lemma weight_cut {C:ℝ} (hC:1≤ C) (hR:1≤ R)
    (hx:0< x) (hy:0< y) (hγ:0.04≤γ)
    (ht:t- q≤0.003*(50*γ-1))
    (h:R^q≤ C* weight t R x y*(min x y)^γ) :
    weight t R x y≤ C* R^(t+0.003):=by
  have hR':0< R:=zero_lt_one.trans_le hR
  have hC':0< C:=zero_lt_one.trans_le hC
  have hz:=lt_min hx hy
  have h':=Real.log_le_log (by positivity) h
  rw [Real.log_rpow hR',Real.log_mul (mul_pos hC' weight_pos).ne' (by positivity),
    Real.log_mul hC'.ne' weight_pos.ne',Real.log_rpow hz,weight,Real.log_exp] at h'
  have h₁:=Real.log_le_log hz (min_le_left x y)
  have h₂:=Real.log_le_log hz (min_le_right x y)
  apply (Real.log_le_log_iff weight_pos (by positivity)).mp
  rw [Real.log_mul hC'.ne' (by positivity),Real.log_rpow hR',weight,Real.log_exp]
  have hg:0<50*γ-1:=by linarith
  have hg':0≤50*γ-2:=by linarith
  apply le_of_mul_le_mul_left _ hg
  linarith [Z1 ht (Real.log_nonneg hR),
    Z31 hg' (Real.log_nonneg hC),
    Z0 (add_le_add h₁ h₂) (show 0≤γ by linarith)]
lemma weight_dilate {s:ℝ} (hR:0< R) (hs:0< s) :
    weight t R x y= s^t* weight t (R/s) x y:=by
  rw [weight,weight,Real.rpow_def_of_pos hs,← Real.exp_add,Real.log_div hR.ne' hs.ne']
  congr 1
  ring
/-- The ordinary estimates end just below the spectral exponent. The
two distinguished estimates use two additional or three additional steps. -/
structure Bands (s:ℝ) (n j:ℕ) (γ:ℝ):Prop where
  size:j+3≤ n
  far:s+2< n
  high:10≤ s
  lo:0.099≤γ
  hi:γ<1
  sub:j+γ< s
  cut:s+0.002-(j+γ)≤0.003*(50*γ-1)
  loss:s+0.005-(j+γ)<0.18*γ
  loss':s+0.005-(j+γ)<0.14
variable {s:ℝ} {n j k l:ℕ}
lemma bands (hs:10≤ s):∃ n j γ,Bands s n j γ:=by
  let m := ⌊s⌋₊
  have hm:(m:ℝ)≤ s:=Nat.floor_le (by linarith)
  have hm':s< m+1:=Nat.lt_floor_add_one _
  by_cases h:s< m+0.1
  · have hp:1≤ m:=Nat.le_floor (by norm_num; linarith)
    refine ⟨m+3,m-1,0.999,?_⟩
    constructor
    · omega
    all_goals push_cast [Nat.cast_sub hp]; linarith
  · refine ⟨m+3,m,s-m-0.001,?_⟩
    constructor
    · exact le_rfl
    all_goals push_cast; linarith
noncomputable def gap (n j:ℕ) (γ:ℝ) (k:ℕ):ℝ :=
  (1-γ)/(2*(n:ℝ))^(j+1-k)
noncomputable def grades (n j:ℕ) (γ:ℝ) (k:ℕ):ℝ:=k- gap n j γ k
lemma Bands.gap_pos (b:Bands s n j γ) (k:ℕ):0< gap n j γ k:=by
  have hn:0< n:=by have:=b.size; omega
  exact div_pos (sub_pos.mpr b.hi) (by positivity)
lemma Bands.gap_top (b:Bands s n j γ) (k:ℕ):gap n j γ k<1:=by
  have hn:1≤ n:=by have:=b.size; omega
  have hn':1≤2*(n:ℝ):=by exact_mod_cast (show 1≤2*n by omega)
  unfold gap
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith [b.lo,one_le_pow₀ hn' (n:=j+1-k)]
lemma Bands.spacing (b:Bands s n j γ) (hkl:k< l) (hl:l≤ j+1) :
    2*n*gap n j γ k≤ gap n j γ l:=by
  have hn:1≤ n:=by have:=b.size; omega
  have hn':1≤2*(n:ℝ):=by exact_mod_cast (show 1≤2*n by omega)
  have hp:=pow_le_pow_right₀ hn' (show j+1-l+1≤ j+1-k by omega)
  rw [pow_succ] at hp
  rw [gap,gap,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  convert Z0 hp (sub_nonneg.mpr b.hi.le) using 1
  ring
lemma Bands.ordinary (b:Bands s n j γ) (hl:l≤ j) :
    Grades (l+1) l (grades n j γ) (grades n j γ (l+1))
      (1-gap n j γ (l+1)) (gap n j γ (l+1)/2):=by
  have hp:=b.gap_pos (l+1)
  have hg:=b.gap_top (l+1)
  refine ⟨le_rfl,by linarith,by linarith,?_,le_rfl,by linarith,by linarith,?_⟩
  · simp [grades]; ring
  intro k _ hk
  have h:=b.spacing (Nat.lt_succ_of_le hk) (Nat.succ_le_succ hl)
  have h':(l:ℝ)+1≤ n:=by exact_mod_cast (show l+1≤ n by have:=b.size; omega)
  have hk':(k:ℝ)≤ l:=by exact_mod_cast hk
  simp only [grades,Nat.cast_add,Nat.cast_one]
  constructor <;> linarith [b.gap_pos k,Z1 h' (b.gap_pos k).le]
lemma top:grades n j γ (j+1)= j+γ:=by simp [grades,gap]; ring
lemma Bands.higher (b:Bands s n j γ) (ht:s≤ t) (ht':t≤ s+0.005) :
    Grades n j (grades n j γ) t γ 1:=by
  refine ⟨by have:=b.size; omega,by linarith [b.lo],one_pos,top,?_,?_,?_,?_⟩
  · rw [top]; linarith [b.sub]
  · rw [top]; linarith [b.loss]
  · rw [top]; linarith [b.loss']
  intro k _ hk
  have h:=b.spacing (Nat.lt_succ_of_le hk) le_rfl
  have hk':(k:ℝ)≤ j:=by exact_mod_cast hk
  unfold grades
  constructor <;> linarith [b.lo,b.sub,b.gap_top (j+1),b.gap_pos k,b.far]
section Transfer
variable {X Y:Type} [Z2 X] [Z7 ℝ X]
  [Z2 Y] [Z7 ℝ Y]
  {N:Type} [DecidableEq N] [Fintype N]
  {r B C A:ℝ} {m:X} {f:X→ Y} {d:N→ X}
structure Chart (f:X→ Y) (m:X) (n:ℕ) (r B:ℝ):Prop where
  bound:∀ y,‖y- m‖≤(n+1:ℝ)*r→∀ k:ℕ,0< k→ k≤ n+2 →
    Z6 ℝ k f y∧‖Z10 ℝ k f y‖≤ B
lemma Chart.linear (a:Chart f m n r B) (hr:0< r) (hB:0≤ B)
    {w:X} (hw:‖w‖≤ r) :
    ‖Z3 ℝ f m w‖≤ B*r∧‖f (m+w)-f m-Z3 ℝ f m w‖≤ B*(r*r):=by
  let S:=Z13 m r
  have hh (z:X) (hz:z∈ S):‖z-m‖≤(n+1:ℝ)*r :=
    (show ‖z-m‖≤ r by simpa [S,Z17,Z5] using hz).trans
      (Z22 hr.le (by simp))
  have hm:m∈ S:=mem_closedBall_self hr.le
  have h₁ (z:X) (hz:z∈ S):=a.bound z (hh z hz) 1 one_pos (by omega)
  have h₂ (z:X) (hz:z∈ S):=a.bound z (hh z hz) 2 (by decide) (by omega)
  constructor
  · have hl:=(h₁ m hm).2
    rw [norm_iteratedFDeriv_one] at hl
    exact ((Z3 ℝ f m).le_of_opNorm_le hl w).trans (by gcongr)
  have hd (z:X) (hz:z∈ S) :
      DifferentiableAt ℝ (Z3 ℝ f) z∧‖Z3 ℝ (Z3 ℝ f) z‖≤ B:=by
    refine ⟨((h₂ z hz).1.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp),?_⟩
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact (h₂ z hz).2
  have he (z:X) (hz:z∈ S):‖Z3 ℝ f z- Z3 ℝ f m‖≤ B*r:=by
    refine ((convex_closedBall m r).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz↦(hd z hz).1) (fun z hz↦(hd z hz).2) hm hz).trans ?_
    exact Z0 (by simpa [S,Z17,Z5] using hz) hB
  let g:=fun z↦f z- Z3 ℝ f m z
  have hg (z:X) (hz:z∈ S):HasFDerivAt g (Z3 ℝ f z- Z3 ℝ f m) z :=
    ((h₁ z hz).1.differentiableAt (by simp)).hasFDerivAt.sub (Z3 ℝ f m).hasFDerivAt
  have h':=(convex_closedBall m r).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz↦(hg z hz).differentiableAt)
    (fun z hz↦(hg z hz).fderiv.symm ▸ he z hz) hm
    (show m+w∈ S by simpa [S,Z17,Z5])
  rw [show g (m+w)- g m= f (m+w)-f m-Z3 ℝ f m w by simp [g]; abel,
    add_sub_cancel_left] at h'
  exact h'.trans (by rw [← Z14]; gcongr)
noncomputable def imageStep (f:X→ Y) (m:X) (d:N→ X) (s:Finset N) :=
  mix (s.toList.map d) f m
omit [Z7 ℝ X] in
lemma image_cube (f:X→ Y) (m:X) (d:N→ X) :
    cube (f m) (imageStep f m d)= fun s↦f (m+∑ i∈ s,d i):=by
  funext s
  have h (t:Finset N) :
      imageStep f m d t= alt t (fun u↦f (m+∑ i∈ u,d i)) :=
    (alt_linear d t f m).symm
  rw [cube,Finset.sum_erase_eq_sub (Finset.mem_powerset.mpr (Finset.empty_subset _))]
  simp_rw [h]
  rw [sum_alt,alt_empty]
  simp
omit [Z7 ℝ X] [Z7 ℝ Y] [DecidableEq N] [Fintype N] in
lemma image_one (i:N):imageStep f m d {i}= f (m+ d i)- f m:=by
  simp [imageStep,mix_cons,mix]
omit [DecidableEq N] in
lemma Chart.image (a:Chart f m (Fintype.card N) r B) (hr:0< r) (hB:0≤ B)
    (hd:∀ i,‖d i‖≤ r) (s:Finset N) (hs:s ≠ ∅) :
    ‖imageStep f m d s‖≤ B* r^s.card:=by
  have hn:=Finset.card_le_univ s
  have hp:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
  let l:=s.toList.map d
  have hl:l.length= s.card:=by simp [l]
  have hh:∀ y∈ l,‖y‖≤ r:=by
    intro y hy
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hy
    exact hd i
  have h (y:X) (hy:‖y-m‖≤ reach l):‖y-m‖≤(Fintype.card N+1:ℝ)*r:=by
    refine hy.trans ((list_reach hh).trans ?_)
    rw [hl]
    gcongr
    exact le_add_of_le_of_nonneg (by exact_mod_cast hn) Z21
  apply (mix_smooth (fun y hy↦a.bound y (h y hy) l.length (by omega) (by omega))).trans
  refine Z0 ?_ hB
  rw [← hl]
  clear hl h
  revert hh
  induction l with
  | nil => simp
  | cons x l ih =>
    intro hh
    rw [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    exact mul_le_mul (hh _ List.mem_cons_self) (ih (fun y hy↦hh _ (by simp [hy])))
      (List.prod_nonneg (by simp)) hr.le
lemma transfer {S:Set Y} {v:Y→ℝ}
    (a:Chart f m (Fintype.card N) r B)
    (hv:Fine v S (Fintype.card N) j r γ C A)
    (hr:0< r) (hr':r≤1) (hB:1≤ B) (hC:0≤ C) (hA:0≤ A)
    (hj:j+1≤ Fintype.card N) (hd:∀ i,‖d i‖≤ r)
    (hs:∀ y,‖y-f m‖≤ room (Fintype.card N) B r→ y∈ S) :
    ‖mix (Finset.univ.toList.map d) (v∘ f) m -
      mix (Finset.univ.toList.map (fun i↦Z3 ℝ f m (d i))) v (f m)‖ ≤
      faceCost (Fintype.card N) B*(A+ C* r^γ) +
      edgeCost (Fintype.card N) B* C* r^γ:=by
  let l:=(Finset.univ:Finset N).toList
  let g:=fun i↦imageStep f m d {i}
  have hl:l.length= Fintype.card N:=by simp [l]
  have hB₀:=zero_lt_one.trans_le hB
  have ha:=a.image hr hB₀.le hd
  have hb (i):‖g i‖≤ B*r:=by simpa [g] using ha {i} (by simp)
  have hc (i):=a.linear hr hB₀.le (hd i)
  have hh (y) (hy:‖y-f m‖≤ Fintype.card (Finset N)*(B*r)):y∈ S:=by
    refine hs y (hy.trans ?_)
    rw [Fintype.card_finset,room]
    gcongr
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card N)]
  have hh' (y) (hy:‖y-f m‖≤(l.length+1:ℝ)*(B*r)):y∈ S:=by
    refine hs y (hy.trans ?_)
    rw [hl,room]
    gcongr
    simp
  have h₁:=hv.extra hr hr' hB hC hA ha hh
  have h₂:=hv.affine (f:=g) (g:=fun i↦Z3 ℝ f m (d i)) (u:=0) l
    hr hB hC hr hr' (by omega) hb (fun i↦(hc i).1)
    (fun i↦by rw [show g i= _ from image_one i]; exact (hc i).2)
    (by rw [norm_zero]; positivity) hh'
  rw [hl,add_zero] at h₂
  rw [Fintype.card_finset,Fintype.card_finset,← Z14,image_cube] at h₁
  rw [← alt_linear]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (mix (l.map g) v (f m)) _).trans
    (add_le_add h₁ (h₂.trans ?_))
  unfold edgeCost
  exact le_of_eq (by ring)
lemma transfer_small {α η:ℝ} {w:ℕ→ℝ}
    (g:Grades (Fintype.card N) j w t γ α)
    (hB:1≤ B) (hC:0≤ C) (hη:0<η) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),∀ {f:X→ Y} {m:X} {d:N→ X} {v:Y→ℝ} {S:Set Y}
      {R:ℝ},Chart f m (Fintype.card N) r B→0≤ R→ R*r≤1 →
      Osc v S j r R t C w→(∀ i,‖d i‖≤ r) →
      (∀ y,‖y-f m‖≤ room (Fintype.card N) B r→ y∈ S) →
      ‖mix (Finset.univ.toList.map d) (v∘ f) m -
        mix (Finset.univ.toList.map (fun i↦Z3 ℝ f m (d i))) v (f m)‖<η:=by
  let b:=w (j+1)- t+γ
  have hb:0< b:=by unfold b; linarith [g.pos,g.loss]
  have tp {a:ℝ} (ha:0< a) :
      Z11 (fun r:ℝ↦r^a) (𝓝[>] 0) (𝓝 0):=by
    have ht:Z11 (fun r:ℝ↦r) (𝓝[>] 0) (𝓝 0):=nhdsWithin_le_nhds
    simpa [Real.zero_rpow ha.ne'] using ht.rpow_const (p:=a) (Or.inr ha.le)
  let D:=faceCost (Fintype.card N) B
  let E:=edgeCost (Fintype.card N) B
  have ht:Z11 (fun r:ℝ↦D*(C*r^α+C*r^b)+ E*C*r^b)
      (𝓝[>] 0) (𝓝 0):=by
    simpa using ((((tp g.gap).const_mul C).add ((tp hb).const_mul C)).const_mul D).add
      ((tp hb).const_mul (E*C))
  filter_upwards [ht.eventually (gt_mem_nhds hη),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (Z25:(0:ℝ)<1))] with r he hr hr'
  change 0< r at hr
  change r<1 at hr'
  intro f m d v S R h hR hR' hv hd hs
  have hf:=hv.fine hr hr'.le hR hR' hC (Nat.zero_lt_of_lt g.size) g.last g.lower g.before
  refine (transfer h hf hr hr'.le hB (by positivity) (by positivity) g.size hd hs).trans_lt ?_
  change D*(C* r^α+ C* r^(w (j+1)-t)* r^γ) +
    E*(C* r^(w (j+1)-t))* r^γ<η
  change D*(C*r^α+C*r^b)+ E*C*r^b<η at he
  unfold b at he
  rw [Real.rpow_add hr] at he
  simpa only [Z14] using he
end Transfer
section Projection
variable {X:Type} [Z2 X] [Z7 ℝ X]
  {v:X→ℝ} {z e f:X} {r L M B:ℝ}
omit [Z7 ℝ X] in
lemma merge (v:X→ℝ) (z a b:X) (d:List X) :
    mix (a :: b :: d) v z =
      mix ((a+b)::d) v z- mix (a::d) v z- mix (b::d) v z:=by
  simp only [mix_cons,add_assoc]
  abel
def CrossBound (v:X→ℝ) (z e f:X) (n:ℕ) (L M:ℝ):Prop :=
  ∀ (a b:ℝ) (d:List X),d.length+2= n → |a| ≤ L → |b| ≤ L →
    (∀ y∈ d,‖y‖≤ L) → |mix ((b• f)::(a• e)::d) v z| ≤ M
lemma CrossBound.more (h:CrossBound v z e f n L M)
    (he:‖e‖=1) {u:ℝ} (hu : |u| ≤ L)
    (d:List ℝ) (hd:d.length= n) (hn:3≤ n)
    (hs:∀ a∈ d,2*|a| ≤ L) :
    |mix (d.map (· • e)) v (z+ u• f)- mix (d.map (· • e)) v z| ≤ 3*M:=by
  match d with
  | [] | [_] | [_,_] => simp at hd; omega
  | a::b::c::l =>
    have ha:=hs a (by simp)
    have hb:=hs b (by simp)
    have hc:=hs c (by simp)
    have hl (w:X) (hw:w∈ l.map (· • e)):‖w‖≤ L:=by
      obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hw
      rw [Z36,he,Real.norm_eq_abs,mul_one]
      linarith [hs y (by simp [hy]),abs_nonneg y]
    let d':=(c• e)::l.map (· • e)
    have H (w:X) (hw:‖w‖≤ L) : |mix (w::(u• f)::d') v z| ≤ M:=by
      rw [mix_perm (List.Perm.swap _ _ _),
        mix_perm ((List.Perm.swap _ _ _).cons (u• f))]
      refine h c u (w::l.map (· • e)) (by simp at hd ⊢; omega) (by linarith [abs_nonneg c]) hu ?_
      simpa using And.intro hw hl
    have ha':2*‖a• e‖≤ L:=by simpa [Z36,he] using ha
    have hb':2*‖b• e‖≤ L:=by simpa [Z36,he] using hb
    rw [← mix_cons,List.map_cons,List.map_cons,List.map_cons,
      mix_perm (List.Perm.swap _ _ _),mix_perm ((List.Perm.swap _ _ _).cons (a• e)),merge]
    have h₁:=abs_le.mp (H (a• e+b• e) (by linarith [norm_add_le (a• e) (b• e)]))
    have h₂:=abs_le.mp (H (a• e) (by linarith [Z8 (a• e)]))
    have h₃:=abs_le.mp (H (b• e) (by linarith [Z8 (b• e)]))
    apply abs_le.mpr
    unfold d' at h₁ h₂ h₃
    constructor <;> linarith
lemma project {S:Set X} {C A:ℝ} (hv:Fine v S n j r γ C A)
    (hr:0< r) (hr':r≤1) (hB:1≤ B) (hC:0≤ C) (hj:j+1≤ n)
    {e' w:X} {u:ℝ} (h:CrossBound v z e f n L M)
    (he:‖e‖=1) (he':‖e'‖=1) (hu : |u| ≤ L)
    (hw:‖w-(z+ u• f)‖≤ B*(r*r))
    (ht:‖e'-e‖≤ B*r)
    (d:List ℝ) (hd:d.length= n) (hn:3≤ n)
    (hs:∀ a∈ d,|a| ≤ r) (hL:2*r≤ L)
    (hS:∀ y,‖y-(z+u• f)‖≤(n+1:ℝ)*(B*r)→ y∈ S) :
    |mix (d.map (· • e')) v w- mix (d.map (· • e)) v z| ≤
      edgeCost n B* C* r^γ+3*M:=by
  let I:={a:ℝ // |a| ≤ r}
  let l:List I:=d.attach.map fun p↦⟨p.val,hs _ p.property⟩
  have hl:l.length= n:=by simp [l,hd]
  have hm (a:X):l.map (fun i↦i.val• a)= d.map (· • a):=by
    simp [l,Function.comp_def]
  have hh (a:X) (ha:‖a‖=1) (i:I):‖i.val• a‖≤ B*r:=by
    rw [Z36,ha,mul_one,Real.norm_eq_abs]
    exact i.property.trans (Z22 hr.le hB)
  have h₁ (i:I):‖i.val• e'-i.val• e‖≤ B*(r*r):=by
    rw [← smul_sub,Z36,Real.norm_eq_abs]
    exact (mul_le_mul i.property ht (Z8 _) hr.le).trans_eq (by ring)
  have h₂:=hv.affine l hr hB hC hr hr' (hj.trans_eq hl.symm) (hh e' he') (hh e he)
    h₁ hw (by simpa only [hl] using hS)
  rw [hm,hm,add_sub_cancel,hl,Real.norm_eq_abs] at h₂
  refine (abs_sub_le _ (mix (d.map (· • e)) v (z+ u• f)) _).trans
    (add_le_add (h₂.trans ?_) (h.more he hu d hd hn (fun a ha↦by linarith [hs a ha])))
  unfold edgeCost
  exact le_of_eq (by ring)
structure Axes (u v:Plane→ℝ) (R K:ℝ):Prop where
  pos:0≤ K
  slow:∀ p,|u p| ≤ 1/4
  fast:∀ p,|v p| ≤ 1/4
  vary:∀ p q,‖p‖≤ R→‖q‖≤ R →
    ‖ray u p- ray u q‖≤ K* dist p q∧‖other v p- other v q‖≤ K* dist p q
variable {F G:Plane→ Plane} {D E:Bundle} {K h:ℝ} {u w:Plane→ℝ} {p:Plane}
lemma axes (a:Field F D R K u) (b:Field G E R K w) (hk:0≤ K) :
    Axes u (w∘ Prod.swap) R (5*K):=by
  refine ⟨by positivity,a.narrow,fun p↦b.narrow _,?_⟩
  intro p q hp hq
  have h₁:=a.lip p q hp hq
  have h₂:=b.lip p.swap q.swap (by rwa [flip_norm]) (by rwa [flip_norm])
  rw [Z5,Z5,← Prod.swap_sub,flip_norm] at h₂
  rw [Z5,Z5] at h₁
  simpa [ray,other,Prod.norm_def,Z5] using And.intro h₁ h₂
lemma axis_shift {V:Plane→ℝ} {S:Set Plane} {C A:ℝ}
    (a:Model F R h) (b:Axes u w R K) (hp:Stays F R p)
    (hv:Fine V S n j r γ C A)
    (hr:0< r) (hr':r≤1) (hL:2≤ L) (hB:1≤ B) (hk:K*L^2≤ B)
    (hC:0≤ C) (hj:j+1≤ n) {y:Plane} (hy:2*‖y‖≤ L*r)
    (hR : |p.1| + L*r≤ R)
    (d:List ℝ) (hd:d.length= n) (hn:3≤ n)
    (hs:∀ a∈ d,|a| ≤ r)
    (hS:∀ z,‖z-p‖≤((n+1:ℝ)*B+2*L)*r→ z∈ S)
    (hc:∀ q,Stays F R q→ dist q p≤ L*r →
      CrossBound V q (ray u q) (other w q) n (L*r) M) :
    ∃ q,Stays F R q∧ dist q p≤ L*r ∧
      |mix (d.map (· • ray u p)) V (p+y)- mix (d.map (· • ray u q)) V q| ≤
        edgeCost n B* C* r^γ+3*M:=by
  obtain ⟨q,t,hq,ht,hqp,he⟩:=a.cross hp y (by linarith) (b.fast p)
  have ht' : |t| ≤ L*r:=ht.trans hy
  have hqp':=hqp.trans hy
  have hL':1≤ L:=by linarith
  have hk':=b.pos
  have hlt:K*L≤ B:=(Z0
    (show L≤ L^2 by nlinarith) hk').trans hk
  have hh:=b.vary p q hp.mem hq.mem
  rw [dist_comm] at hh
  refine ⟨q,hq,hqp',project hv hr hr' hB hC hj (hc q hq hqp') (vec_unit (b.slow q))
    (vec_unit (b.slow p)) ht' ?_ ?_ d hd hn hs (by gcongr) ?_⟩
  · change p+y= q+ t• other w p at he
    rw [he,add_sub_add_left_eq_sub,← smul_sub,Z36,Real.norm_eq_abs]
    calc
      _≤(L*r)*(K*(L*r)):=by gcongr; exact hh.2.trans (by gcongr)
      _= K*L^2*(r*r):=by ring
      _≤ _:=by gcongr
  · exact hh.1.trans ((Z0 hqp' hk').trans
      (by rw [← Z14]; gcongr))
  intro z hz
  have htq:‖t• other w q‖≤ L*r:=by
    have h:‖other w q‖=1:=(flip_norm ((1:ℝ),w q)).trans (vec_unit (b.fast q))
    rwa [Z36,h,Real.norm_eq_abs,mul_one]
  have h₁:=norm_sub_le_norm_sub_add_norm_sub z (q+t• other w q) p
  have h₂:=norm_sub_le_norm_sub_add_norm_sub (q+t• other w q) q p
  rw [add_sub_cancel_left] at h₂
  rw [Z5] at hqp'
  apply hS
  linarith
end Projection
end Weights
namespace Wedge
open Real
abbrev Func:=ℝ→ℝ→ℝ→ℝ
noncomputable def lap (f:Func) (x t y:ℝ) :=
  Z34 2 (fun z↦f z t y) x+ Z34 2 (fun z↦f x z y) t +
    Z34 2 (f x t) y
structure Smooth (f:Func) (x t y:ℝ):Prop where
  fst:Z6 ℝ 2 (fun z↦f z t y) x
  snd:Z6 ℝ 2 (fun z↦f x z y) t
  thd:Z6 ℝ 2 (f x t) y
structure Eigen (f:Func) (x t y μ:ℝ):Prop extends Smooth f x t y where
  eqn:lap f x t y=μ* f x t y
variable {f g:Func} {x t y μ a b c k:ℝ}
lemma Smooth.scale (h:Smooth f x t y) (c:ℝ) :
    Smooth (fun u v w↦c*f u v w) x t y ∧
    lap (fun u v w↦c*f u v w) x t y= c* lap f x t y:=by
  refine ⟨⟨contDiffAt_const.mul h.fst,contDiffAt_const.mul h.snd,contDiffAt_const.mul h.thd⟩,?_⟩
  unfold lap
  rw [Z37 _ h.fst,Z37 _ h.snd,
    Z37 _ h.thd]
  ring
lemma second_add {f g:ℝ→ℝ} (hf:Z6 ℝ 2 f x) (hg:Z6 ℝ 2 g x) :
    Z34 2 (fun u↦f u+ g u) x= Z34 2 f x+ Z34 2 g x :=
  iteratedDeriv_add (by simpa using hf) (by simpa using hg)
lemma second_sub {f g:ℝ→ℝ} (hf:Z6 ℝ 2 f x) (hg:Z6 ℝ 2 g x) :
    Z34 2 (fun u↦f u- g u) x= Z34 2 f x- Z34 2 g x :=
  iteratedDeriv_sub (by simpa using hf) (by simpa using hg)
lemma Eigen.add (h:Eigen f x t y μ) (h':Eigen g x t y μ) :
    Eigen (fun u v w↦f u v w+ g u v w) x t y μ:=by
  refine ⟨⟨h.fst.add h'.fst,h.snd.add h'.snd,h.thd.add h'.thd⟩,?_⟩
  unfold lap
  rw [second_add h.fst h'.fst,
    second_add h.snd h'.snd,
    second_add h.thd h'.thd]
  have h₁:=h.eqn
  have h₂:=h'.eqn
  unfold lap at h₁ h₂
  linarith
lemma cos_second (a b x:ℝ) :
    Z34 2 (fun z↦cos (b+a*z)) x = -(a^2)* cos (b+a*x):=by
  let f:=fun u↦cos (b+u)
  have h:Z34 2 cos = -cos:=by
    rw [MO187548Proof.iteratedDeriv_two_eq_deriv_deriv,
      show deriv cos = -sin from funext fun _↦Real.deriv_cos]
    funext t
    simp [Real.deriv_sin]
  change Z34 2 (fun z↦f (a*z)) x= _
  rw [iteratedDeriv_comp_const_mul (by unfold f; fun_prop)]
  unfold f
  rw [iteratedDeriv_comp_const_add,h]
  simp only [Pi.neg_apply]
  ring
lemma exp_second (k y:ℝ) :
    Z34 2 (fun z↦exp (k*z)) y= k^2* exp (k*y):=by
  rw [iteratedDeriv_comp_const_mul (by fun_prop),
    MO187548Proof.iteratedDeriv_two_eq_deriv_deriv,Real.deriv_exp,Real.deriv_exp]
noncomputable def beam (a b c k:ℝ):Func :=
  fun x t y↦cos (c+a*x+b*t)* exp (k*y)
lemma beam_lap (a b c k x t y:ℝ) :
    Eigen (beam a b c k) x t y (k^2-a^2-b^2):=by
  refine ⟨⟨by unfold beam; fun_prop,by unfold beam; fun_prop,by unfold beam; fun_prop⟩,?_⟩
  have h₁:(fun z↦beam a b c k z t y) =
      fun z↦exp (k*y)* cos ((c+b*t)+a*z):=by
    funext z
    simp only [beam,add_right_comm c (a*z),mul_comm]
  have h₂:(fun z↦beam a b c k x z y) =
      fun z↦exp (k*y)* cos ((c+a*x)+b*z):=by
    funext z
    simp [beam,mul_comm]
  rw [lap,h₁,h₂]
  unfold beam
  rw [Z37 _ (by fun_prop),Z37 _ (by fun_prop),
    Z37 _ (by fun_prop),cos_second,cos_second,exp_second,
    add_right_comm c (b*t)]
  ring
noncomputable def ridge (a b k:ℝ):Func :=
  fun x t y↦beam (b-a) (a+b) (-a) k x t y+ beam (-a-b) (a-b) (-a) k x t y
lemma ridge_eq (a b k x t y:ℝ) :
    ridge a b k x t y =
      2*cos (a*(t-x-1))*cos (b*(t+x))*exp (k*y):=by
  unfold ridge beam
  rw [show -a+(b-a)*x+(a+b)*t= a*(t-x-1)+b*(t+x) by ring,
    show -a+(-a-b)*x+(a-b)*t= a*(t-x-1)-b*(t+x) by ring,Real.cos_add,Real.cos_sub]
  ring
lemma ridge_lap (a b k x t y:ℝ) :
    Eigen (ridge a b k) x t y (k^2-2*(a^2+b^2)):=by
  have h₁:=beam_lap (b-a) (a+b) (-a) k x t y
  have h₂:=beam_lap (-a-b) (a-b) (-a) k x t y
  rw [show k^2-(b-a)^2-(a+b)^2= k^2-2*(a^2+b^2) by ring] at h₁
  rw [show k^2-(-a-b)^2-(a-b)^2= k^2-2*(a^2+b^2) by ring] at h₂
  exact h₁.add h₂
noncomputable def roof (a b k:ℝ):Func :=
  fun x t y↦ridge a b k x t y+ ridge a b (-k) x t y
lemma roof_lap (a b k x t y:ℝ) :
    Eigen (roof a b k) x t y (k^2-2*(a^2+b^2)):=by
  have h:=ridge_lap a b (-k) x t y
  rw [neg_sq] at h
  exact (ridge_lap a b k x t y).add h
lemma roof_low (ha:0< a) (ha':a<π/2) (hb:0< b) (hb':2*b<π/2)
    (hx : -1≤ x) (hxt:x≤ t) (ht:t≤1) (y:ℝ) :
    2*cos a*cos (2*b)*exp (k*|y|)≤ roof a b k x t y:=by
  have h₁:=Real.cos_pos_of_mem_Ioo (x:=a) ⟨by linarith,ha'⟩
  have h₂:=Real.cos_pos_of_mem_Ioo (x:=2*b) ⟨by linarith,hb'⟩
  have h₃:cos a≤ cos (a*(t-x-1)):=by
    rw [← Real.cos_abs (a*_)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
    rw [abs_mul,Z23 ha]
    exact Z9 ha.le (abs_le.mpr ⟨by linarith,by linarith⟩)
  have h₄:cos (2*b)≤ cos (b*(t+x)):=by
    rw [← Real.cos_abs (b*_)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
    rw [abs_mul,Z23 hb,mul_comm 2]
    exact Z0 (abs_le.mpr ⟨by linarith,by linarith⟩) hb.le
  unfold roof
  rw [ridge_eq,ridge_eq,← mul_add]
  have h₅:exp (k*|y|)≤ exp (k*y)+ exp (-k*y):=by
    rcases le_total 0 y with hy|hy
    · rw [Z20 hy]; exact Z32 (exp_pos _).le
    · rw [abs_of_nonpos hy,mul_neg,← neg_mul]; exact Z41 (exp_pos _).le
  have:=h₁.trans_le h₃
  have:=h₂.trans_le h₄
  gcongr
abbrev Point:=ℝ × ℝ × ℝ
def chamber (H:ℝ):Set Point :=
  {z | -1≤ z.1∧ z.1≤ z.2.1∧ z.2.1≤1 ∧ |z.2.2| ≤ H}
def val (f:Func) (z:Point):=f z.1 z.2.1 z.2.2
variable {H δ ε:ℝ}
lemma compact (H:ℝ):IsCompact (chamber H):=by
  have h:IsClosed (chamber H):=by
    unfold chamber
    exact (isClosed_le (continuous_const (y:=(-1:ℝ))) (continuous_fst (Y:=ℝ × ℝ))).inter
      ((isClosed_le (continuous_fst (X:=ℝ) (Y:=ℝ × ℝ))
        (continuous_snd.fst)).inter
        ((isClosed_le (show Continuous (fun z:Point↦z.2.1) by fun_prop)
          (continuous_const (y:=(1:ℝ)))).inter
          (isClosed_le (show Continuous (fun z:Point ↦ |z.2.2|) by fun_prop)
            (continuous_const (y:=H)))))
  have h':chamber H⊆ Icc (-1) 1 ×ˢ Icc (-1) 1 ×ˢ Icc (-H) H:=by
    rintro ⟨x,t,y⟩ ⟨hx,hxt,ht,hy⟩
    exact ⟨⟨hx,hxt.trans ht⟩,⟨hx.trans hxt,ht⟩,abs_le.mp hy⟩
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset h h'
lemma inside (hx : -1< x) (hxt:x< t) (ht:t<1) (hy : |y| < H) :
    chamber H∈𝓝 (x,t,y):=by
  have h:IsOpen {z:Point | -1< z.1∧ z.1< z.2.1∧ z.2.1<1 ∧ |z.2.2| < H} :=
    (isOpen_lt (continuous_const (y:=(-1:ℝ))) (continuous_fst (Y:=ℝ × ℝ))).inter
      ((isOpen_lt (continuous_fst (X:=ℝ) (Y:=ℝ × ℝ))
        (continuous_snd.fst)).inter
        ((isOpen_lt (show Continuous (fun z:Point↦z.2.1) by fun_prop)
          (continuous_const (y:=(1:ℝ)))).inter
          (isOpen_lt (show Continuous (fun z:Point ↦ |z.2.2|) by fun_prop)
            (continuous_const (y:=H)))))
  exact mem_of_superset (h.mem_nhds ⟨hx,hxt,ht,hy⟩)
    fun _ hz↦⟨hz.1.le,hz.2.1.le,hz.2.2.1.le,hz.2.2.2.le⟩
lemma lap_peak (hf:Smooth f x t y) (hg:Smooth g x t y)
    (hmax:IsLocalMax (fun z↦val f z- val g z) (x,t,y)) :
    lap f x t y≤ lap g x t y:=by
  have h₁:Z11 (fun z↦(z,t,y)) (𝓝 x) (𝓝 (x,t,y)) :=
    (show ContinuousAt (fun z↦(z,t,y)) x by fun_prop).tendsto
  have h₂:Z11 (fun z↦(x,z,y)) (𝓝 t) (𝓝 (x,t,y)) :=
    (show ContinuousAt (fun z↦(x,z,y)) t by fun_prop).tendsto
  have h₃:Z11 (fun z↦(x,t,z)) (𝓝 y) (𝓝 (x,t,y)) :=
    (show ContinuousAt (fun z↦(x,t,z)) y by fun_prop).tendsto
  exact add_le_add (add_le_add (scalar_peak hf.fst hg.fst (h₁.eventually hmax))
    (scalar_peak hf.snd hg.snd (h₂.eventually hmax))) (scalar_peak hf.thd hg.thd (h₃.eventually hmax))
lemma compare (hf:Z29 (val f) (chamber H))
    (hg:Z29 (val g) (chamber H))
    (hp:∀ z∈ chamber H,0< val g z)
    (h:∀ x t y,(x,t,y)∈ chamber H→ε* g x t y< f x t y →
      chamber H∈𝓝 (x,t,y)∧ Smooth f x t y∧ Eigen g x t y μ∧μ* f x t y< lap f x t y) :
    ∀ z∈ chamber H,val f z≤ε* val g z:=by
  intro z hz
  have hc:=hf.div hg (fun z hz↦(hp z hz).ne')
  obtain ⟨⟨x,t,y⟩,hm,hmax⟩:=(compact H).exists_isMaxOn ⟨_,hz⟩ hc
  by_contra! ht
  let c:=f x t y/ g x t y
  have h₁:ε< c:=((lt_div_iff₀ (hp z hz)).mpr ht).trans_le (hmax hz)
  have h₂:=(lt_div_iff₀ (hp _ hm)).mp h₁
  obtain ⟨hi,hs,he,hd⟩:=h x t y hm h₂
  have h₃:c* g x t y= f x t y:=div_mul_cancel₀ _ (hp _ hm).ne'
  obtain ⟨hg',hl⟩:=he.toSmooth.scale c
  have hl':IsLocalMax (fun q↦val f q- val (fun u v w↦c*g u v w) q) (x,t,y):=by
    filter_upwards [hi] with q hq
    have h₄:val f q≤ c* val g q:=(Z44 (hp _ hq)).mp (hmax hq)
    change val f q- c* val g q≤ f x t y- c* g x t y
    linarith
  have hl'':=lap_peak hs hg' hl'
  rw [hl,he.eqn,← Z14,mul_comm c,Z14,h₃] at hl''
  exact hd.not_ge hl''
abbrev Sheet:=ℝ→ℝ→ℝ
noncomputable def det (a:ℝ) (u:Sheet):Func :=
  fun x t y↦cos (a*t)*u x y- cos (a*x)*u t y
noncomputable def residual (u:Sheet) (x y:ℝ) :=
  Z34 2 (fun z↦u z y) x+ Z34 2 (u x) y
structure Regular (u:Sheet) (x y δ:ℝ):Prop where
  fst:Z6 ℝ 2 (fun z↦u z y) x
  snd:Z6 ℝ 2 (u x) y
  small : |residual u x y| ≤ δ
variable {u:Sheet}
lemma cos_zero (a x:ℝ) :
    Z34 2 (fun z↦cos (a*z)) x = -(a^2)*cos (a*x):=by
  simpa using cos_second a 0 x
lemma det_lap (hx:Regular u x y δ) (ht:Regular u t y δ) (a:ℝ) :
    Smooth (det a u) x t y ∧
    lap (det a u) x t y+ a^2*det a u x t y =
      cos (a*t)*residual u x y- cos (a*x)*residual u t y:=by
  have hc (v:ℝ):Z6 ℝ 2 (fun z↦cos (a*z)) v:=by fun_prop
  have h₁:(fun z↦det a u z t y)= fun z↦cos (a*t)*u z y- u t y*cos (a*z) :=
    funext fun _↦by simp [det,mul_comm]
  have h₂:(fun z↦det a u x z y)= fun z↦u x y*cos (a*z)- cos (a*x)*u z y :=
    funext fun _↦by simp [det,mul_comm]
  have hx':Z6 ℝ 2 (fun z↦cos (a*t)*u z y) x:=contDiffAt_const.mul hx.fst
  have ht':Z6 ℝ 2 (fun z↦cos (a*x)*u z y) t:=contDiffAt_const.mul ht.fst
  have hy:Z6 ℝ 2 (fun z↦cos (a*t)*u x z) y:=contDiffAt_const.mul hx.snd
  have hy':Z6 ℝ 2 (fun z↦cos (a*x)*u t z) y:=contDiffAt_const.mul ht.snd
  have hcx:Z6 ℝ 2 (fun z↦u t y*cos (a*z)) x:=contDiffAt_const.mul (hc x)
  have hct:Z6 ℝ 2 (fun z↦u x y*cos (a*z)) t:=contDiffAt_const.mul (hc t)
  refine ⟨⟨h₁.symm ▸ hx'.sub hcx,h₂.symm ▸ hct.sub ht',hy.sub hy'⟩,?_⟩
  rw [lap,h₁,h₂,second_sub hx' hcx,second_sub hct ht']
  unfold det residual
  rw [second_sub hy hy',Z37 _ hx.fst,Z37 _ (hc x),
    Z37 _ (hc t),Z37 _ ht.fst,
    Z37 _ hx.snd,Z37 _ ht.snd,cos_zero,cos_zero]
  ring
def surface (u:Sheet) (p:ℝ × ℝ):=u p.1 p.2
structure Box (u:Sheet) (a H C r δ:ℝ):Prop where
  cont:Z29 (surface u) (Icc (-1) 1 ×ˢ Icc (-H) H)
  growth:∀ x∈ Icc (-1) 1,∀ y,|y| ≤ H → |u x y| ≤ C* exp (r*y)
  approx:∀ x∈ Icc (-1) 1,∀ y,|y| < H →
    (x∈ Ioo (-1) 1∧ Regular u x y δ)∨(|u x y| ≤ δ ∧ |cos (a*x)| ≤ δ)
variable {C r d:ℝ}
lemma Box.cont_det (h:Box u a H C r δ):Z29 (val (det a u)) (chamber H):=by
  have h₁:Z29 (fun z:Point↦u z.1 z.2.2) (chamber H) :=
    h.cont.comp (f:=fun z:Point↦(z.1,z.2.2)) (by fun_prop)
      (fun _ hz↦⟨⟨hz.1,hz.2.1.trans hz.2.2.1⟩,abs_le.mp hz.2.2.2⟩)
  have h₂:Z29 (fun z:Point↦u z.2.1 z.2.2) (chamber H) :=
    h.cont.comp (f:=fun z:Point↦(z.2.1,z.2.2)) (by fun_prop)
      (fun _ hz↦⟨⟨hz.1.trans hz.2.1,hz.2.2.1⟩,abs_le.mp hz.2.2.2⟩)
  unfold val det
  exact ContinuousOn.sub (ContinuousOn.mul (by fun_prop) h₁) (ContinuousOn.mul (by fun_prop) h₂)
lemma prod_cos (a x b:ℝ) : |cos (a*x)*b| ≤ |b| := by
  rw [abs_mul]
  exact Z19 (abs_nonneg _) (Real.abs_cos_le_one _)
lemma bound_det (a x t y:ℝ) (u:Sheet) :
    |det a u x t y| ≤ |u x y| + |u t y| :=
  (abs_sub _ _).trans (add_le_add (prod_cos _ _ _) (prod_cos _ _ _))
lemma Box.both (h:Box u a H C r δ) (hC:0≤ C) (hr:0≤ r)
    (hx:x∈ Icc (-1) 1) (ht:t∈ Icc (-1) 1) (hy : |y| < H)
    (hp:δ*(1+C*exp (r*H)) < |det a u x t y|) :
    x∈ Ioo (-1) 1∧ Regular u x y δ:=by
  rcases h.approx x hx y hy with h'|⟨hu,hcos⟩
  · exact h'
  have h' : |u t y| ≤ C*exp (r*H) :=
    (h.growth t ht y hy.le).trans (by gcongr; exact (le_abs_self _).trans hy.le)
  refine False.elim (hp.not_ge ((abs_sub _ _).trans ?_))
  rw [mul_add,mul_one]
  exact add_le_add ((prod_cos _ _ _).trans hu)
    (by rw [abs_mul]; exact mul_le_mul hcos h' (abs_nonneg _) (le_trans (abs_nonneg _) hu))
lemma regular_det (hx:Regular u x y δ) (ht:Regular u t y δ) (a:ℝ) :
    Smooth (det a u) x t y ∧ -2*δ≤ lap (det a u) x t y+ a^2*det a u x t y:=by
  obtain ⟨hs,he⟩:=det_lap hx ht a
  refine ⟨hs,?_⟩
  rw [he]
  linarith [abs_le.mp ((prod_cos a t _).trans hx.small),
    abs_le.mp ((prod_cos a x _).trans ht.small)]
lemma Box.bound (h:Box u a H C r δ) (hC:0≤ C) (hr:0≤ r)
    (hx:x∈ Icc (-1) 1) (ht:t∈ Icc (-1) 1) (hy : |y| ≤ H) :
    |det a u x t y| ≤ 2*C*exp (r*H):=by
  refine (bound_det _ _ _ _ _).trans ((add_le_add (h.growth _ hx _ hy)
    (h.growth _ ht _ hy)).trans ?_)
  rw [← two_mul,← Z14]
  gcongr
  exact (le_abs_self _).trans hy
lemma Box.roof_bound (h:Box u a H C r δ) (hC:0≤ C) (hr:0≤ r)
    {b₁ b₂:ℝ} (h₁:0< b₁) (h₁':b₁<π/2) (h₂:0< b₂) (h₂':2*b₂<π/2)
    (hd:d=2*cos b₁*cos (2*b₂)) (hd':0< d) (hk:0< k)
    (hμ:a^2+ k^2<2*(b₁^2+ b₂^2)) (hε:0<ε)
    (hend:2*C*exp (r*H)≤ε*(d*exp (k*H))) (hδ:δ*(1+C*exp (r*H))≤ε*d)
    (hδ':2*δ≤(2*(b₁^2+b₂^2)-k^2-a^2)*(ε*d)) :
    ∀ z∈ chamber H,val (det a u) z≤ε* val (roof b₁ b₂ k) z:=by
  have low (x t y:ℝ) (hx : -1≤ x) (hxt:x≤ t) (ht:t≤1) :
      d*exp (k*|y|)≤ roof b₁ b₂ k x t y:=by
    rw [hd]; exact roof_low h₁ h₁' h₂ h₂' hx hxt ht y
  apply compare (μ:=k^2-2*(b₁^2+b₂^2)) h.cont_det (by unfold val roof ridge beam; fun_prop)
  · rintro ⟨x,t,y⟩ ⟨hx,hxt,ht,_⟩
    exact lt_of_lt_of_le (by positivity) (low x t y hx hxt ht)
  rintro x t y ⟨hx,hxt,ht,hy⟩ hp
  change -1≤ x at hx
  change x≤ t at hxt
  change t≤1 at ht
  change |y| ≤ H at hy
  have hl:=low x t y hx hxt ht
  have he:ε*d< det a u x t y:=(Z0
    ((le_mul_of_one_le_right hd'.le (Real.one_le_exp (by positivity))).trans hl) hε.le).trans_lt hp
  have hx':x∈ Icc (-1) 1:=⟨hx,hxt.trans ht⟩
  have ht':t∈ Icc (-1) 1:=⟨hx.trans hxt,ht⟩
  have hy' : |y| < H:=by
    refine hy.lt_of_ne fun e ↦ ?_
    rw [e] at hl
    exact hp.not_ge ((le_abs_self _).trans ((h.bound hC hr hx' ht' hy).trans
      (hend.trans (Z0 hl hε.le))))
  have hg:=(hδ.trans_lt he).trans_le (le_abs_self _)
  obtain ⟨hx'',hu⟩:=h.both hC hr hx' ht' hy' hg
  obtain ⟨ht'',hv⟩:=h.both hC hr ht' hx' hy' (by
    simpa only [det,abs_sub_comm (cos (a*x)*u t y)] using hg)
  have hxt':=hxt.lt_of_ne fun e↦by
    have hp':=(mul_pos hε hd').trans he
    rw [e] at hp'
    simp [det] at hp'
  obtain ⟨hs,hb⟩:=regular_det hu hv a
  refine ⟨inside hx''.1 hxt' ht''.2 hy',hs,roof_lap _ _ _ _ _ _,?_⟩
  have h₃:=mul_lt_mul_of_pos_left he (show 0<2*(b₁^2+b₂^2)-k^2-a^2 by linarith)
  linarith only [h₃,hb,hδ']
lemma Regular.neg (h:Regular u x y δ):Regular (fun x y ↦ -u x y) x y δ:=by
  refine ⟨h.fst.neg,h.snd.neg,?_⟩
  have h₁:(fun z ↦ -u z y) = -(fun z↦u z y):=rfl
  have h₂:(fun z ↦ -u x z) = -(u x):=rfl
  change |Z34 2 (fun z ↦ -u z y) x+ Z34 2 (fun z ↦ -u x z) y| ≤ δ
  rw [h₁,h₂,iteratedDeriv_neg,iteratedDeriv_neg,← neg_add,abs_neg]
  exact h.small
lemma Box.neg (h:Box u a H C r δ):Box (fun x y ↦ -u x y) a H C r δ:=by
  refine ⟨h.cont.neg,fun x hx y hy ↦ ?_,fun x hx y hy ↦ ?_⟩
  · simpa using h.growth x hx y hy
  rcases h.approx x hx y hy with ⟨hi,hr⟩|⟨hu,hc⟩
  · exact Or.inl ⟨hi,hr.neg⟩
  exact Or.inr ⟨by simpa using hu,hc⟩
lemma roof_zero (a b k x t:ℝ):roof a b k x t 0≤4:=by
  unfold roof ridge beam
  simp only [mul_zero,Real.exp_zero,mul_one]
  linarith [cos_le_one (-a+(b-a)*x+(a+b)*t),cos_le_one (-a+(-a-b)*x+(a-b)*t)]
lemma mode_of_det (hH:0≤ H) (hε:0≤ε) {b₁ b₂:ℝ}
    (h:∀ z∈ chamber H,|val (det a u) z| ≤ ε* val (roof b₁ b₂ k) z) :
    ∀ x∈ Icc (-1) 1,|u x 0- cos (a*x)*u 0 0| ≤ 4*ε:=by
  intro x hx
  rcases le_total x 0 with hx'|hx'
  · have hh:=h (x,0,0) ⟨hx.1,hx',Z21,by simpa⟩
    simpa [val,det,mul_comm ε] using
      hh.trans (Z0 (roof_zero _ _ _ _ _) hε)
  have hh:=h (0,x,0) ⟨by norm_num,hx',hx.2,by simpa⟩
  rw [abs_sub_comm]
  simpa [val,det,mul_comm ε] using
    hh.trans (Z0 (roof_zero _ _ _ _ _) hε)
lemma small_mul {c:ℝ} (hε:0<ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),δ*c≤ε:=by
  have h:Z11 (fun δ:ℝ↦δ*c) (𝓝[>] 0) (𝓝 0):=by
    simpa using (show Z11 (fun δ:ℝ↦δ) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const c
  exact h.eventually_le_const hε
lemma mode (ha:a=π/2) (hC:0≤ C) (hr:0≤ r) (hr':r<1.05*a)
    (hε:0<ε) :
    ∀ᶠ H in atTop,∀ᶠ δ in 𝓝[>] (0:ℝ),∀ u:Sheet,Box u a H C r δ →
      ∀ x∈ Icc (-1) 1,|u x 0- cos (a*x)*u 0 0| ≤ ε:=by
  let b₁:=0.98*a
  let b₂:=0.4*a
  let k:=1.05*a
  have ha':0< a:=ha.symm ▸ half_pos Real.pi_pos
  have h₁:0< b₁:=by unfold b₁; positivity
  have h₁':b₁<π/2:=by unfold b₁; linarith
  have h₂:0< b₂:=by unfold b₂; positivity
  have h₂':2*b₂<π/2:=by unfold b₂; linarith
  have hk:0< k:=hr.trans_lt hr'
  have hμ:a^2+k^2<2*(b₁^2+b₂^2):=by
    unfold k b₁ b₂
    nlinarith [sq_pos_of_pos ha']
  let d:=2*cos b₁*cos (2*b₂)
  have hd:0< d:=mul_pos (mul_pos (by norm_num)
    (Real.cos_pos_of_mem_Ioo ⟨by linarith,h₁'⟩)) (Real.cos_pos_of_mem_Ioo ⟨by linarith,h₂'⟩)
  have he:0<ε/4:=by positivity
  have hh:=(exponentialDecay (2*C) (k-r) (sub_pos.mpr hr')).eventually_le_const
    (mul_pos he hd)
  filter_upwards [hh,Z27 (0:ℝ)] with H hH hH'
  have ht:2*C*exp (r*H)≤ε/4*(d*exp (k*H)):=by
    have ht:=Z1 hH (exp_pos (k*H)).le
    rw [Z14,← Real.exp_add,show -(k-r)*H+ k*H= r*H by ring,Z14] at ht
    simpa only [Z14] using ht
  have hh':0<(2*(b₁^2+b₂^2)-k^2-a^2)*(ε/4*d) :=
    mul_pos (by linarith) (mul_pos he hd)
  filter_upwards [small_mul (c:=1+C*exp (r*H)) (mul_pos he hd),
    small_mul (c:=2) hh'] with δ hδ hδ'
  rw [mul_comm δ] at hδ'
  intro u hu
  have h (v:Sheet) (hv:Box v a H C r δ) :=
    hv.roof_bound hC hr h₁ h₁' h₂ h₂' rfl hd hk hμ he ht hδ hδ'
  rw [← show 4*(ε/4)=ε by ring]
  refine mode_of_det (u:=u) (b₁:=b₁) (b₂:=b₂) (k:=k) hH' he.le ?_
  intro z hz
  refine abs_le.mpr ⟨?_,h _ hu _ hz⟩
  have hn:=h _ hu.neg _ hz
  rw [show val (det a fun x y ↦ -u x y) z = -val (det a u) z by
    unfold val det; ring] at hn
  linarith
lemma rectangle {p q:ℝ} (hδ:0<δ)
    (hc:Z29 (surface u) (Icc (-1) 1 ×ˢ Icc p q))
    (h:∀ x∈ Icc (-1) 1,∀ y∈ Icc p q,ε< u x y →
      x∈ Ioo (-1) 1∧ y∈ Ioo p q∧ Z6 ℝ 2 (fun t↦u t y) x ∧
      Z6 ℝ 2 (u x) y ∧ -δ≤ residual u x y) :
    ∀ x∈ Icc (-1) 1,∀ y∈ Icc p q,u x y≤ε+δ:=by
  let K:=Icc (-1:ℝ) 1 ×ˢ Icc p q
  let v:=fun z:ℝ × ℝ↦u z.1 z.2+δ*z.1^2
  have hv:Z29 v K:=hc.add (by fun_prop)
  intro x hx y hy
  obtain ⟨⟨s,t⟩,⟨hs,ht⟩,hmax⟩ :=
    (show IsCompact K from isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
      ⟨(x,y),hx,hy⟩ hv
  have he:u x y+δ*x^2≤ u s t+δ*s^2:=hmax (show (x,y)∈ K from ⟨hx,hy⟩)
  by_contra! hg
  have h':ε< u s t:=by
    have hs':s∈ Icc (-1) 1:=hs
    have hsq:s^2≤1:=by nlinarith [hs'.1,hs'.2]
    linarith [Z9 hδ.le hsq,Z31 hδ.le (sq_nonneg x)]
  obtain ⟨hi,hj,h₁,h₂,hr⟩:=h s hs t ht h'
  have hl:=hmax.isLocalMax (prod_mem_nhds (Icc_mem_nhds hi.1 hi.2) (Icc_mem_nhds hj.1 hj.2))
  have hm:IsLocalMax (fun w↦u w t+δ*w^2-0) s:=by
    simp only [sub_zero]
    exact hl.comp_continuous (g:=fun z↦(z,t)) (by fun_prop)
  have hn:IsLocalMax (fun w↦u s w-0) t:=by
    have hloc:IsLocalMax (fun w↦u s w+δ*s^2) t :=
      hl.comp_continuous (g:=fun z↦(s,z)) (by fun_prop)
    filter_upwards [hloc] with w hw
    simpa using hw
  have hsq:Z6 ℝ 2 (fun w↦δ*w^2) s:=by fun_prop
  have h₃:=scalar_peak (h₁.add hsq) contDiffAt_const hm
  have h₄:=scalar_peak h₂ contDiffAt_const hn
  rw [second_add h₁ hsq,Z37 _ (by fun_prop),iteratedDeriv_pow] at h₃
  norm_num [iteratedDeriv_const] at h₃ h₄
  unfold residual at hr
  linarith
lemma wave_minus (h:Regular u x y δ) (a c:ℝ) :
    Z6 ℝ 2 (fun z↦stripWave a a c z y- u z y) x ∧
    Z6 ℝ 2 (fun z↦stripWave a a c x z- u x z) y ∧
    -δ≤ residual (fun x y↦stripWave a a c x y- u x y) x y:=by
  have hx:Z6 ℝ 2 (fun z↦stripWave a a c z y) x:=by unfold stripWave; fun_prop
  have hy:Z6 ℝ 2 (stripWave a a c x) y:=by unfold stripWave; fun_prop
  refine ⟨hx.sub h.fst,hy.sub h.snd,?_⟩
  have he:=(abs_le.mp h.small).2
  unfold residual at he ⊢
  rw [second_sub hx h.fst,second_sub hy h.snd]
  have hl:=strip_lap a a c x y
  rw [sub_self,zero_mul] at hl
  linarith
lemma Box.past (h:Box u a H C r δ) (hδ:0<δ) (ha:0< a) (hc:0≤ c)
    (hH:0< H) (hbot:c*exp (-a*H)+ C*exp (-r*H)≤ε)
    (hbad:c*δ+δ≤ε)
    (htop:∀ x∈ Icc (-1) 1,c*cos (a*x)- u x 0≤ε) :
    ∀ t∈ Icc 0 H,c* exp (-a*t)≤ u 0 (-t)+ε+δ:=by
  let v:=fun x y↦stripWave a a c x y- u x y
  have hv:Z29 (surface v) (Icc (-1) 1 ×ˢ Icc (-H) 0) :=
    ContinuousOn.sub (by unfold stripWave; fun_prop)
      (h.cont.mono (Set.prod_mono Subset.rfl (Icc_subset_Icc le_rfl hH.le)))
  intro t ht
  have hz:stripWave a a c 0 (-t)- u 0 (-t)≤ε+δ:=by
    refine rectangle (u:=v) hδ hv ?_ 0 ⟨by norm_num,Z21⟩ (-t)
      ⟨by linarith [ht.2],by linarith [ht.1]⟩
    intro x hx y hy hpos
    change ε< stripWave a a c x y- u x y at hpos
    have hy':y∈ Ioo (-H) 0:=by
      refine ⟨hy.1.lt_of_ne ?_,hy.2.lt_of_ne ?_⟩
      · intro e
        rw [← e] at hpos
        have hh:=(abs_le.mp (h.growth x hx (-H) (by simp [Z23 hH]))).1
        rw [mul_neg,← neg_mul r] at hh
        unfold stripWave at hpos
        rw [mul_neg,← neg_mul] at hpos
        have hle:=Z1
          (Z9 hc (cos_le_one (a*x))) (exp_pos (-a*H)).le
        linarith
      intro e
      rw [e] at hpos
      exact hpos.not_ge (by simpa [stripWave] using htop x hx)
    rcases h.approx x hx y (abs_lt.mpr ⟨hy'.1,hy'.2.trans hH⟩) with ⟨hi,hr⟩|⟨hu,hcos⟩
    · exact ⟨hi,hy',wave_minus hr a c⟩
    have he:=Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha.le hy.2)
    have hh:=Z1
      (Z0 (abs_le.mp hcos).2 hc) (exp_pos (a*y)).le
    unfold stripWave at hpos
    exfalso
    linarith [abs_le.mp hu,Z9 (Z31 hc hδ.le) he]
  simp only [stripWave,mul_zero,Real.cos_zero,mul_one,mul_neg] at hz
  rw [neg_mul]
  linarith
lemma no_slow (hr:a< r) (hc:0< c) (C:ℝ) :
    ∃ t:ℝ,0< t∧ C*exp (-r*t)< c*exp (-a*t):=by
  obtain ⟨t,ht,he⟩:=((eventually_gt_atTop (0:ℝ)).and
    ((exponentialDecay C (r-a) (sub_pos.mpr hr)).eventually (gt_mem_nhds hc))).exists
  have h:=mul_lt_mul_of_pos_right he (exp_pos (-a*t))
  rw [Z14,← Real.exp_add,show -(r-a)*t + -a*t = -r*t by ring] at h
  exact ⟨t,ht,h⟩
lemma upper (ha:a=π/2) (hC:0≤ C) (hr:a< r) (hr':r<1.05*a)
    (hc:0< c) :
    ∀ᶠ H in atTop,∀ᶠ δ in 𝓝[>] (0:ℝ),∀ u:Sheet,Box u a H C r δ→ u 0 0< c:=by
  have ha':0< a:=ha.symm ▸ half_pos Real.pi_pos
  have hr₀:=ha'.trans hr
  obtain ⟨t,ht,hg⟩:=no_slow hr hc C
  let η:=(c*exp (-a*t)-C*exp (-r*t))/3
  have hη:0<η:=by unfold η; linarith
  have hlim:=(exponentialDecay c a ha').add (exponentialDecay C r hr₀)
  rw [add_zero] at hlim
  filter_upwards [mode ha hC hr₀.le hr' hη,Z27 t,
    hlim.eventually_le_const hη] with H hm hH hb
  filter_upwards [hm,small_mul (c:=c+1) hη,Ioo_mem_nhdsGT hη] with δ hd he hδ
  intro u hu
  by_contra! hc'
  have htop (x:ℝ) (hx:x∈ Icc (-1) 1):c*cos (a*x)-u x 0≤η:=by
    have hg:=abs_le.mp (hd u hu x hx)
    have hcos:0≤ cos (a*x):=Real.cos_nonneg_of_mem_Icc <| by
      rw [← ha]
      constructor <;> nlinarith [hx.1,hx.2]
    linarith [Z0 hc' hcos]
  have hlow:=hu.past hδ.1 ha' hc.le (ht.trans_le hH) hb
    (by linarith) htop t ⟨ht.le,hH⟩
  have hhi:=(abs_le.mp (hu.growth 0 ⟨by norm_num,Z21⟩ (-t)
    (by simpa [Z23 ht] using hH))).2
  rw [mul_neg,← neg_mul] at hhi
  change δ∈ Ioo 0 η at hδ
  have hδ':=hδ.2
  unfold η at *
  linarith
/-- No nonzero approximate extremum in the first spectral gap.
The height is chosen first,then the tolerance for the Laplacian and the wall. -/
lemma rigid (ha:a=π/2) (hC:0≤ C) (hr:a< r) (hr':r<1.05*a)
    (hε:0<ε) :
    ∀ᶠ H in atTop,∀ᶠ δ in 𝓝[>] (0:ℝ),∀ u:Sheet,Box u a H C r δ →
      ∀ x∈ Icc (-1) 1,|u x 0| < ε:=by
  have ha':0< a:=ha.symm ▸ half_pos Real.pi_pos
  have he:0<ε/2:=half_pos hε
  filter_upwards [upper ha hC hr hr' he,mode ha hC (ha'.trans hr).le hr' he] with H hh hm
  filter_upwards [hh,hm] with δ h h'
  intro u hu x hx
  have hc : |u 0 0| < ε/2:=abs_lt.mpr ⟨by linarith [show -u 0 0<ε/2 from h _ hu.neg],h u hu⟩
  have ht:=(prod_cos a x _).trans_lt hc
  linarith [abs_sub_abs_le_abs_sub (u x 0) (cos (a*x)*u 0 0),h' u hu x hx]
lemma Regular.add {v:Sheet} (h:Regular u x y δ) (g:Regular v x y ε) :
    Regular (fun s t↦u s t+ v s t) x y (δ+ε):=by
  refine ⟨h.fst.add g.fst,h.snd.add g.snd,?_⟩
  have he:residual (fun s t↦u s t+ v s t) x y= residual u x y+ residual v x y:=by
    unfold residual
    rw [second_add h.fst g.fst,second_add h.snd g.snd]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add h.small g.small)
lemma Regular.shift (h:Regular u x y δ) (c:ℝ) :
    Regular (fun s t↦u s t+ c) x y δ:=by
  have hz:Regular (fun _ _↦c) x y 0:=by
    refine ⟨contDiffAt_const,contDiffAt_const,?_⟩
    simp [residual,iteratedDeriv_const]
  simpa only [add_zero] using h.add hz
lemma free_wave (a k c x y:ℝ) (h:k^2= a^2):Regular (stripWave a k c) x y 0:=by
  refine ⟨by unfold stripWave; fun_prop,by unfold stripWave; fun_prop,?_⟩
  simp [residual,strip_lap,h]
lemma regular_max {p q:ℝ} (hδ:0<δ)
    (hc:Z29 (surface u) (Icc (-1) 1 ×ˢ Icc p q))
    (h:∀ x∈ Icc (-1) 1,∀ y∈ Icc p q,ε< u x y →
      x∈ Ioo (-1) 1∧ y∈ Ioo p q∧ Regular u x y δ) :
    ∀ x∈ Icc (-1) 1,∀ y∈ Icc p q,u x y≤ε+δ:=by
  apply rectangle hδ hc
  intro z hz t ht he
  obtain ⟨hs,hy,hr⟩:=h z hz t ht he
  exact ⟨hs,hy,hr.fst,hr.snd,(abs_le.mp hr.small).1⟩
structure Piece (u:Sheet) (p q δ:ℝ):Prop where
  cont:Z29 (surface u) (Icc (-1) 1 ×ˢ Icc p q)
  approx:∀ x∈ Icc (-1) 1,∀ y∈ Ioo p q,δ < |u x y| →
    x∈ Ioo (-1) 1∧ Regular u x y δ
variable {p q:ℝ}
lemma Piece.neg (h:Piece u p q δ):Piece (fun x y ↦ -u x y) p q δ:=by
  refine ⟨h.cont.neg,?_⟩
  intro x hx y hy hδ
  rw [abs_neg] at hδ
  obtain ⟨he,hr⟩:=h.approx x hx y hy hδ
  exact ⟨he,hr.neg⟩
lemma Piece.bound (h:Piece u p q δ) (hδ:0<δ) {v:Sheet}
    (hc:Continuous (surface v)) (hl:∀ x y,Regular v x y 0)
    (hn:∀ x∈ Icc (-1) 1,∀ y,0≤ v x y)
    (hb:∀ x∈ Icc (-1) 1,∀ y,y= p∨ y= q → |u x y| ≤ v x y+δ)
    (x:ℝ) (hx:x∈ Icc (-1) 1) (y:ℝ) (hy:y∈ Icc p q) :
    |u x y| ≤ v x y+2*δ:=by
  have aux:∀ f,Piece f p q δ→(∀ x y,|f x y| = |u x y|)→ f x y + -v x y≤δ+δ:=by
    intro f hf he
    refine regular_max (u:=fun s t↦f s t + -v s t) hδ
      (hf.cont.add hc.neg.continuousOn) ?_ x hx y hy
    intro s hs t ht hpos
    have ht':t∈ Ioo p q:=by
      have ha : ¬(t= p∨ t= q):=by
        intro h'
        linarith [hb s hs t h',he s t,le_abs_self (f s t)]
      exact ⟨ht.1.lt_of_ne (fun e↦ha (.inl e.symm)),ht.2.lt_of_ne (fun e↦ha (.inr e))⟩
    obtain ⟨hi,hr⟩:=hf.approx s hs t ht' (by linarith [le_abs_self (f s t),hn s hs t])
    exact ⟨hi,ht',by simpa only [add_zero] using hr.add (hl s t).neg⟩
  have ha:=aux u h (fun _ _↦rfl)
  have hb':=aux _ h.neg (fun _ _↦abs_neg _)
  exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma Piece.ends (h:Piece u p q δ) (hδ:0<δ)
    (hb:∀ x∈ Icc (-1) 1,∀ y,y= p∨ y= q → |u x y| ≤ δ)
    (x:ℝ) (hx:x∈ Icc (-1) 1) (y:ℝ) (hy:y∈ Icc p q) :
    |u x y| ≤ 2*δ:=by
  have hv:∀ s t,Regular (fun _ _↦0) s t 0:=by
    intro s t
    refine ⟨contDiffAt_const,contDiffAt_const,?_⟩
    simp [residual]
  simpa using h.bound hδ continuous_const hv (by intros; rfl)
    (by simpa using hb) x hx y hy
noncomputable def canopy (k c:ℝ):Sheet :=
  fun x y↦stripWave k k c x y+ stripWave k (-k) c x y
lemma canopy_low (hk:0< k) (hk':k<π/2) (hc:0≤ c)
    (hx:x∈ Icc (-1) 1) (y:ℝ) :
    c*cos k* exp (k*|y|)≤ canopy k c x y:=by
  have hcos:cos k≤ cos (k*x):=by
    rw [← Real.cos_abs (k*_)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
    rw [abs_mul,Z23 hk]
    exact Z9 hk.le (abs_le.mpr hx)
  have hp:=Real.cos_pos_of_mem_Ioo (x:=k) ⟨by linarith,hk'⟩
  have he:exp (k*|y|)≤ exp (k*y)+ exp (-k*y):=by
    rcases le_total 0 y with hy|hy
    · rw [Z20 hy]; exact Z32 (exp_pos _).le
    · rw [abs_of_nonpos hy,mul_neg,← neg_mul]; exact Z41 (exp_pos _).le
  unfold canopy stripWave
  rw [← mul_add]
  have:=hp.trans_le hcos
  gcongr
lemma subcritical (hr:0≤ r) (hr':r<π/2) (hε:0<ε) (C:ℝ) :
    ∀ᶠ H in atTop,∀ᶠ δ in 𝓝[>] (0:ℝ),∀ u:Sheet,Piece u (-H) H δ →
      (∀ x∈ Icc (-1) 1,∀ y,|y| = H → |u x y| ≤ C*exp (r*H)) →
      ∀ x∈ Icc (-1) 1,|u x 0| < ε:=by
  obtain ⟨k,hk,hk'⟩:=exists_between hr'
  have hk₀:=hr.trans_lt hk
  have hcos:=Real.cos_pos_of_mem_Ioo (x:=k) ⟨by linarith,hk'⟩
  let c:=ε/4
  have hc:0< c:=by unfold c; positivity
  have hl:=(exponentialDecay C (k-r) (sub_pos.mpr hk)).eventually_le_const (mul_pos hc hcos)
  filter_upwards [hl,eventually_gt_atTop (0:ℝ)] with H he hH
  have he':=Z1 he (exp_pos (k*H)).le
  rw [Z14,← Real.exp_add,show -(k-r)*H+k*H= r*H by ring] at he'
  filter_upwards [Ioo_mem_nhdsGT hc] with δ hd
  intro u hu hb x hx
  have hv:Continuous (surface (canopy k c)):=by unfold surface canopy stripWave; fun_prop
  have hv':∀ s t,Regular (canopy k c) s t 0:=by
    intro s t
    unfold canopy
    simpa only [add_zero] using
      (free_wave k k c s t rfl).add (free_wave k (-k) c s t (neg_sq k))
  have hbound:=hu.bound hd.1 hv hv' (fun s hs t ↦
    le_trans (by positivity) (canopy_low hk₀ hk' hc.le hs t)) (by
      intro s hs t ht
      have ht' : |t| = H:=by rcases ht with rfl|rfl <;> simp [Z23 hH]
      have h:=canopy_low hk₀ hk' hc.le hs t
      rw [ht'] at h
      exact ((hb s hs t ht').trans (he'.trans h)).trans (Z32 hd.1.le))
    x hx 0 ⟨neg_nonpos.mpr hH.le,hH.le⟩
  simp only [canopy,stripWave,mul_zero,Real.exp_zero,mul_one] at hbound
  have ht:=hd.2
  have hh:=Z9 hc.le (cos_le_one (k*x))
  unfold c at *
  linarith
lemma Regular.swap (h:Regular u x y δ):Regular (fun z t↦u t z) y x δ:=by
  refine ⟨h.snd,h.fst,?_⟩
  simpa only [residual,add_comm] using h.small
noncomputable def gate (k b:ℝ):Sheet :=
  fun x y↦stripWave k k b y x + -(b* exp (-k))
lemma gate_free (k b x y:ℝ):Regular (gate k b) x y 0 :=
  ((free_wave k k b y x rfl).swap.shift _)
lemma gate_low (hk:0< k) (hb:0< b) (ha:a=π/2) (hx : -1≤ x) :
    b* exp (-k)* k/ a* cos (a*x)≤ gate k b x 0:=by
  have ha':0< a:=ha.symm ▸ half_pos Real.pi_pos
  have hcos:cos (a*x)≤ a*(x+1):=by
    have ht:0≤ a*(x+1):=Z31 ha'.le (by linarith)
    have he:a*(x+1)= a*x+π/2:=by rw [← ha]; ring
    have hs:=Real.sin_le ht
    rwa [he,Real.sin_add_pi_div_two,← he] at hs
  have hm:exp (-k)*(k*(x+1)+1)≤ exp (k*x):=by
    apply (Z0 (Real.add_one_le_exp _) (exp_pos (-k)).le).trans_eq
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _≤ b* exp (-k)* k/ a*(a*(x+1)):=by gcongr
    _= b*(exp (-k)*(k*(x+1)+1))- b* exp (-k):=by field_simp; ring
    _≤ b* exp (k*x)- b* exp (-k):=by gcongr
    _= gate k b x 0:=by simp [gate,stripWave,sub_eq_add_neg]
lemma gate_high (hk:0< k) (hb:0< b) (hx:x≤1) :
    gate k b x y≤ b* exp k:=by
  have h:=Z1 (Z9 hb.le (cos_le_one (k*y)))
    (exp_pos (k*x)).le
  have he:exp (k*x)≤ exp k:=Real.exp_le_exp.mpr (Z9 hk.le hx)
  unfold gate stripWave
  linarith [mul_pos hb (exp_pos (-k)),Z0 he hb.le]
lemma gate_sides (hb:0< b) (hd:k*d=π/2)
    (h:x = -1∨ y = -d∨ y= d):gate k b x y≤0:=by
  unfold gate stripWave
  rcases h with rfl|rfl|rfl
  · rw [mul_neg_one]
    linarith [Z1 (Z9 hb.le (cos_le_one (k*y)))
      (exp_pos (-k)).le]
  · simp only [mul_neg,hd,Real.cos_neg,Real.cos_pi_div_two,mul_zero,zero_mul,zero_add]
    exact neg_nonpos.mpr (by positivity)
  · simp only [hd,Real.cos_pi_div_two,mul_zero,zero_mul,zero_add]
    exact neg_nonpos.mpr (by positivity)
lemma gate_left (hk:0< k) (hb:0< b) (hx:x∈ Icc (-1) 1)
    (hx':x ≤ -1+δ):gate k b x y≤ b* exp k* k*δ:=by
  have h:=Z1 (Z9 hb.le (cos_le_one (k*y)))
    (exp_pos (k*x)).le
  have hm:exp (k*x)*(1-k*(x+1))≤ exp (-k):=by
    rw [sub_eq_neg_add]
    apply (Z0 (Real.add_one_le_exp _) (exp_pos (k*x)).le).trans_eq
    rw [← Real.exp_add]
    congr 1
    ring
  have he:exp (k*x)≤ exp k:=Real.exp_le_exp.mpr (Z9 hk.le hx.2)
  have hx₀:0≤ x+1:=by linarith [hx.1]
  calc
    gate k b x y≤ b* exp (k*x)* k*(x+1):=by
      unfold gate stripWave
      linarith [Z0 hm hb.le]
    _≤ b* exp k* k*δ:=by gcongr; linarith
variable {M:ℝ}
structure Lit (u:Sheet) (a H q C r δ d M:ℝ):Prop where
  cont:Z29 (surface u) (Icc (-1) 1 ×ˢ Icc (-H) q)
  top:∀ x∈ Icc (-1) 1,-δ≤ u x q
  growth:∀ x∈ Icc (-1) 1,∀ y∈ Icc (-H) 0,|u x y| ≤ C*exp (r*y)
  approx:∀ x∈ Icc (-1) 1,∀ y∈ Ioo (-H) q,
    (x∈ Ioo (-1) 1∧ Regular u x y δ) ∨
    (-δ≤ u x y∧(y≤0 → |cos (a*x)| ≤ δ)∧(|y| ≤ d→ x ≤ -1+δ∨ M≤ u x y))
lemma Lit.floor (h:Lit u a H q C r δ d M) (hδ:0<δ) (hH:0< H)
    (he:δ≤ε) (hb:C*exp (-r*H)≤ε) :
    ∀ x∈ Icc (-1) 1,∀ y∈ Icc (-H) q,-u x y≤ε+δ:=by
  refine regular_max (u:=fun s t ↦ -u s t) hδ h.cont.neg ?_
  intro x hx y hy hpos
  have hy':y∈ Ioo (-H) q:=by
    refine ⟨hy.1.lt_of_ne ?_,hy.2.lt_of_ne ?_⟩
    · intro e
      rw [← e] at hpos
      have hh:=(abs_le.mp (h.growth x hx (-H) ⟨le_rfl,neg_nonpos.mpr hH.le⟩)).1
      rw [mul_neg,← neg_mul r] at hh
      linarith
    intro e
    rw [e] at hpos
    linarith [h.top x hx]
  rcases h.approx x hx y hy' with ⟨hi,hr⟩|⟨hu,-⟩
  · exact ⟨hi,hy',hr.neg⟩
  exfalso
  linarith
lemma Lit.bright (h:Lit u a H q C r δ d M) (hδ:0<δ) (hH:d< H) (hd:0< d)
    (hq:d< q) (hk:0< k) (hb:0< b) (hm:b* exp k≤ M) (hkd:k*d=π/2)
    (he:δ≤ε) (hb':C*exp (-r*H)≤ε) (hw:b* exp k* k*δ≤ε) :
    ∀ x∈ Icc (-1) 1,gate k b x 0- u x 0≤ε+δ+δ:=by
  have hsub:=Icc_subset_Icc (neg_le_neg hH.le) hq.le
  have hv:Z29 (surface (fun x y↦gate k b x y + -u x y))
      (Icc (-1) 1 ×ˢ Icc (-d) d) :=
    ContinuousOn.add (by unfold gate stripWave; fun_prop)
      (h.cont.mono (Set.prod_mono Subset.rfl hsub)).neg
  intro t ht
  rw [sub_eq_add_neg]
  refine regular_max (u:=fun x y↦gate k b x y + -u x y) hδ hv ?_ t ht 0
    ⟨neg_nonpos.mpr hd.le,hd.le⟩
  intro x hx y hy hpos
  have hu:=h.floor hδ (hd.trans hH) he hb' x hx y (hsub hy)
  have hn:y ≠ -d∧ y≠ d:=by
    constructor <;> intro e <;>
      linarith [gate_sides (x:=x) (y:=y) hb hkd (Or.inr (by tauto))]
  have hi:y∈ Ioo (-H) q :=
    ⟨lt_of_lt_of_le (neg_lt_neg hH) hy.1,hy.2.trans_lt hq⟩
  rcases h.approx x hx y hi with ⟨ht',hr⟩|⟨hl,-,hs⟩
  · exact ⟨ht',⟨hy.1.lt_of_ne hn.1.symm,hy.2.lt_of_ne hn.2⟩,by
      simpa only [zero_add] using (gate_free k b x y).add hr.neg⟩
  exfalso
  rcases hs (abs_le.mpr hy) with ht'|ht'
  · linarith [gate_left (y:=y) hk hb hx ht']
  linarith [gate_high (y:=y) hk hb hx.2]
lemma Lit.back (h:Lit u a H q C r δ d M) (hδ:0<δ) (ha:0< a) (hc:0≤ c)
    (hH:0< H) (hq:0< q) (hbot:c*exp (-a*H)+ C*exp (-r*H)≤ε)
    (hbad:c*δ+δ≤ε)
    (htop:∀ x∈ Icc (-1) 1,c*cos (a*x)- u x 0≤ε) :
    ∀ t∈ Icc 0 H,c* exp (-a*t)≤ u 0 (-t)+ε+δ:=by
  let v:=fun x y↦stripWave a a c x y- u x y
  have hv:Z29 (surface v) (Icc (-1) 1 ×ˢ Icc (-H) 0) :=
    ContinuousOn.sub (by unfold stripWave; fun_prop)
      (h.cont.mono (Set.prod_mono Subset.rfl (Icc_subset_Icc le_rfl hq.le)))
  intro t ht
  have hz:stripWave a a c 0 (-t)- u 0 (-t)≤ε+δ:=by
    refine rectangle (u:=v) hδ hv ?_ 0 ⟨by norm_num,Z21⟩ (-t)
      ⟨by linarith [ht.2],by linarith [ht.1]⟩
    intro x hx y hy hpos
    change ε< stripWave a a c x y- u x y at hpos
    have hy':y∈ Ioo (-H) 0:=by
      refine ⟨hy.1.lt_of_ne ?_,hy.2.lt_of_ne ?_⟩
      · intro e
        rw [← e] at hpos
        have hh:=(abs_le.mp (h.growth x hx (-H) ⟨le_rfl,neg_nonpos.mpr hH.le⟩)).1
        rw [mul_neg,← neg_mul r] at hh
        unfold stripWave at hpos
        rw [mul_neg,← neg_mul] at hpos
        have hle:=Z1
          (Z9 hc (cos_le_one (a*x))) (exp_pos (-a*H)).le
        linarith
      intro e
      rw [e] at hpos
      exact hpos.not_ge (by simpa [stripWave] using htop x hx)
    rcases h.approx x hx y ⟨hy'.1,hy'.2.trans hq⟩ with ⟨hi,hr⟩|⟨hu,hcos,-⟩
    · exact ⟨hi,hy',wave_minus hr a c⟩
    have he:=Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha.le hy.2)
    have hh:=Z1
      (Z0 (abs_le.mp (hcos hy.2)).2 hc) (exp_pos (a*y)).le
    unfold stripWave at hpos
    exfalso
    linarith [Z9 (Z31 hc hδ.le) he]
  simp only [stripWave,mul_zero,Real.cos_zero,mul_one,mul_neg] at hz
  rw [neg_mul]
  linarith
lemma dark (ha:a=π/2) (hr:a< r) (hd:0< d) (hm:0< M) (C:ℝ) :
    ∀ᶠ H in atTop,∀ᶠ δ in 𝓝[>] (0:ℝ),∀ q,d< q→∀ u:Sheet,
      ¬Lit u a H q C r δ d M:=by
  have ha':0< a:=ha.symm ▸ half_pos Real.pi_pos
  let k:=a/ d
  have hk:0< k:=div_pos ha' hd
  have hkd:k*d=π/2:=(div_mul_cancel₀ a hd.ne').trans ha
  let b:=M/ exp k
  have hb:0< b:=div_pos hm (exp_pos _)
  have hbm:b* exp k= M:=div_mul_cancel₀ _ (exp_pos _).ne'
  let c:=b* exp (-k)* k/ a
  have hc:0< c:=by unfold c; positivity
  obtain ⟨t,ht,hg⟩:=no_slow hr hc C
  let ε:=(c* exp (-a*t)- C* exp (-r*t))/5
  have he:0<ε:=by unfold ε; linarith
  have hlim:=(exponentialDecay c a ha').add (exponentialDecay C r (ha'.trans hr))
  rw [add_zero] at hlim
  filter_upwards [Z27 t,eventually_gt_atTop d,
    hlim.eventually_le_const he] with H hH hH' hsmall
  filter_upwards [small_mul (c:=c+1) he,small_mul (c:=b* exp k* k) he,
    Ioo_mem_nhdsGT he] with δ hδ' hw hδ
  intro q hq u hu
  have hdε:=hδ.2.le
  have hbot:C*exp (-r*H)≤ε:=by linarith [mul_pos hc (exp_pos (-a*H))]
  have hl:=hu.bright hδ.1 hH' hd hq hk hb hbm.le hkd hdε hbot (by linarith)
  have htop (x:ℝ) (hx:x∈ Icc (-1) 1):c*cos (a*x)- u x 0≤ε+δ+δ :=
    by
      have h:c*cos (a*x)≤ gate k b x 0:=gate_low hk hb ha hx.1
      linarith [hl x hx]
  have hlow:=hu.back hδ.1 ha' hc.le (hd.trans hH') (hd.trans hq)
    (by linarith [hδ.1]) (by linarith [hδ.1]) htop t ⟨ht.le,hH⟩
  have hhi:=(abs_le.mp (hu.growth 0 ⟨by norm_num,Z21⟩ (-t)
    ⟨neg_le_neg hH,neg_nonpos.mpr ht.le⟩)).2
  rw [mul_neg,← neg_mul] at hhi
  unfold ε at *
  linarith
end Wedge
namespace Wall
section Jets
variable {X:Type} [Z2 X] [Z7 ℝ X]
noncomputable def diag2 (f:X→ℝ) (p u:X) :=
  Z3 ℝ (Z3 ℝ f) p u u
lemma acc_formula {f:X→ℝ} {p:X} (h:Z6 ℝ 2 f p) (u a:X) :
    Z6 ℝ 2 (fun t:ℝ↦f (p+ t• u+ t^2• a)) 0 ∧
    Z34 2 (fun t:ℝ↦f (p+ t• u+ t^2• a)) 0 =
      diag2 f p u+2* Z3 ℝ f p a:=by
  let c:=fun t:ℝ↦p+ t• u+ t^2• a
  have hc (t:ℝ):Z35 c (u+(2*t)• a) t:=by
    unfold c
    simpa using (((hasDerivAt_id' t).smul_const u).const_add p).fun_add
      ((hasDerivAt_pow 2 t).smul_const a)
  have hz:c 0= p:=by simp [c]
  have h':Z6 ℝ 2 f (c 0):=by rwa [hz]
  refine ⟨h'.comp 0 (show Z6 ℝ 2 c 0 by unfold c; fun_prop),?_⟩
  have hd:deriv (f∘ c) =ᶠ[𝓝 (0:ℝ)] fun t↦Z3 ℝ f (c t) (u+(2*t)• a):=by
    filter_upwards [(hc 0).continuousAt.eventually (h'.eventually (by simp))] with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hc t)).deriv
  have h₁:Z35 (fun t:ℝ↦u+(2*t)• a) ((2:ℝ)• a) 0:=by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul 2).smul_const a).const_add u
  have h₂:Z6 ℝ 1 (Z3 ℝ f) (c 0):=h'.fderiv_right (by norm_num)
  have h₃:=(h₂.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 (hc 0)
  change Z34 2 (f∘ c) 0= _
  rw [MO187548Proof.iteratedDeriv_two_eq_deriv_deriv,hd.deriv_eq]
  simpa [diag2,hz,Function.comp_def,add_comm] using (h₃.clm_apply h₁).deriv
end Jets
variable {V:Type} [Z2 V] [Z38 ℝ V]
noncomputable def normalForm (E g S T:V→ V) (u:ℝ × ℝ→ V→ℝ)
    (z:ℝ × ℝ) (v:V) :=
  let f:=Function.uncurry u
  diag2 f (z,v) ((1,0),0)+ diag2 f (z,v) ((0,1),E v) +
    (diag2 f (z,v) (0,S v)+ diag2 f (z,v) (0,T v)) +
    2* Z3 ℝ f (z,v) (0,g v)
noncomputable def beam (S T:V→ V) (s t:ℝ) (v:V):=s• S v+ t• T v
noncomputable def flip (b:Bool) (x:V):=if b then x else -x
noncomputable def make (E g S T:V→ V) (f:V→ℝ) (m:V) (r w s t:ℝ) :
    Frame V (Bool × Bool) where
  h k:=if k.1 then 0 else if k.2 then (0,1) else (1,0)
  speed k b v:=if k.1 then
    if k.2 then beam S T (-t) s v else flip b (beam S T s t v)
    else if k.2 then E v else 0
  drift k _ v:=if k.1 then 0 else if k.2 then 0 else g v
  source:=f
  shift k:=if k.1 then
    if k.2 then r⁻¹• beam S T (-t) s m else 0
    else if k.2 then r⁻¹• E m else 0
  split k:=if k.1 then if k.2 then 0 else w/r else 0
variable {E g S T:V→ V} {m v:V} {r w s t:ℝ} {u:ℝ × ℝ→ V→ℝ}
  {z l:ℝ × ℝ} {f:V→ℝ} {a:Bool→ V}
lemma diag2_turn {X:Type} [Z2 X] [Z7 ℝ X] (f:X→ℝ)
    (p x y:X) (h:s^2+ t^2=1) :
    diag2 f p ((-t)• x+ s• y)+ diag2 f p (s• x+ t• y) =
      diag2 f p x+ diag2 f p y:=by
  simp only [diag2,map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
  linear_combination
    (Z3 ℝ (Z3 ℝ f) p x x+ Z3 ℝ (Z3 ℝ f) p y y)* h
lemma make_acts (h:s^2+ t^2=1) (hu:Z6 ℝ 2 (Function.uncurry u) (z,v))
    (he:normalForm E g S T u z v= f v) (m:V) (r w:ℝ) (b:Bool) :
    Acts (make E g S T f m r w s t) u z b v:=by
  let p:=make E g S T f m r w s t
  have hline (k:Bool × Bool) :
      Z6 ℝ 2 (p.line u z b v k) 0 ∧
      Z34 2 (p.line u z b v k) 0 =
        diag2 (Function.uncurry u) (z,v) (p.h k,p.speed k b v) +
        2* Z3 ℝ (Function.uncurry u) (z,v) (0,p.drift k b v):=by
    unfold Frame.line arc
    simpa [Function.uncurry,Prod.smul_mk,Prod.mk_add_mk] using
      acc_formula hu (p.h k,p.speed k b v) (0,p.drift k b v)
  refine ⟨fun k↦(hline k).1,?_⟩
  change ∑ k,Z34 2 (p.line u z b v k) 0= f v
  simp_rw [fun k↦(hline k).2]
  have hturn :
      diag2 (Function.uncurry u) (z,v) (0,beam S T (-t) s v) +
      diag2 (Function.uncurry u) (z,v) (0,flip b (beam S T s t v)) =
      diag2 (Function.uncurry u) (z,v) (0,S v) +
      diag2 (Function.uncurry u) (z,v) (0,T v):=by
    have ht:=diag2_turn (Function.uncurry u) (z,v) (0,S v) (0,T v) h
    have hneg (d:V) :
        diag2 (Function.uncurry u) (z,v) (0,-d)= diag2 (Function.uncurry u) (z,v) (0,d):=by
      rw [show ((0,-d):(ℝ × ℝ) × V) = -(0,d) by simp]
      simp only [diag2,map_neg,neg_apply,neg_neg]
    cases b <;> simp only [flip,Bool.false_eq_true,↓reduceIte,hneg] <;>
      simpa [Prod.smul_mk,Prod.mk_add_mk,beam] using ht
  rw [← he]
  unfold normalForm
  have hz:Z3 ℝ (Function.uncurry u) (z,v) (0,0)=0:=map_zero _
  simp [Fintype.sum_prod_type,p,make,hz]
  linarith only [hturn]
variable {n:ℕ} {A B C Z H K Λ:ℝ}
lemma Cap.weaken (h:Cap S m n r B Z A Λ) (hAC:A≤ C) (hΛ:0≤Λ) :
    Cap S m n r B Z C Λ:=by
  intro y hy k hk
  obtain ⟨hd,hn⟩:=h y hy k hk
  exact ⟨hd,hn.trans (Z1 hAC (pow_nonneg hΛ _))⟩
lemma Cap.zeroes (hA:0≤ A):Cap (fun _:V↦(0:V)) m n r B Z A 1:=by
  intro y hy k hk
  refine ⟨contDiffAt_const,?_⟩
  simp [hA]
lemma Cap.turn (hs:Cap S m n r B Z A 1) (ht:Cap T m n r B Z A 1)
    (hst:s^2+ t^2=1):Cap (beam S T s t) m n r B Z (2*A) 1:=by
  intro y hy k hk
  obtain ⟨hd,hn⟩:=hs y hy k hk
  obtain ⟨he,hm⟩:=ht y hy k hk
  have hu : |s| ≤ 1:=abs_le.mpr (by constructor <;> nlinarith [sq_nonneg t])
  have hv : |t| ≤ 1:=abs_le.mpr (by constructor <;> nlinarith [sq_nonneg s])
  have h₁:Z6 ℝ (↑k) (fun u↦s• S u) y:=contDiffAt_const.smul hd
  have h₂:Z6 ℝ (↑k) (fun u↦t• T u) y:=contDiffAt_const.smul he
  refine ⟨h₁.add h₂,?_⟩
  unfold beam
  rw [fun_iteratedFDeriv_add_apply h₁ h₂]
  change ‖Z10 ℝ k (s• S) y+ Z10 ℝ k (t• T) y‖≤ _
  rw [iteratedFDeriv_const_smul_apply hd,iteratedFDeriv_const_smul_apply he]
  refine (norm_add_le _ _).trans ?_
  rw [Z36,Z36,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith [Z19 (Z8 (Z10 ℝ k S y)) hu,
    Z19 (Z8 (Z10 ℝ k T y)) hv]
lemma Cap.flipped (hs:Cap S m n r B Z A 1) (b:Bool) :
    Cap (fun v↦flip b (S v)) m n r B Z A 1:=by
  cases b with
  | true => exact hs
  | false =>
    intro y hy k hk
    obtain ⟨hd,hn⟩:=hs y hy k hk
    refine ⟨hd.neg,?_⟩
    change ‖Z10 ℝ k (-S) y‖≤ _
    simpa [iteratedFDeriv_neg] using hn
variable {ρ:ℝ}
structure Round (E S T:V→ V) (m:V) (ρ K:ℝ):Prop where
  nonneg:0≤ρ
  large:1≤ K
  err:‖E m‖≤ K*ρ
  left:‖S m‖≤ K*ρ
  right:‖T m‖≤ K*ρ
  reach:∀ v:V,‖v‖=1→∃ x y:ℝ,x^2+ y^2≤ K^2∧ beam S T x y m=ρ• v
lemma Round.aim (h:Round E S T m ρ K) (ha:Opposite a) :
    ∃ w s t:ℝ,s^2+t^2=1∧ beam S T s t m= w• a true∧0≤ w∧ρ≤ K*w:=by
  have hK:0< K:=zero_lt_one.trans_le h.large
  rcases h.nonneg.eq_or_lt with hρ|hρ
  · have hz:S m=0:=norm_le_zero_iff.mp (by simpa [← hρ] using h.left)
    exact ⟨0,1,0,by norm_num,by simp [beam,hz],le_rfl,by simp [← hρ]⟩
  obtain ⟨x,y,hxy,he⟩:=h.reach (a true) ha.1
  let c:=Real.sqrt (x^2+y^2)
  have hp:0< x^2+y^2:=by
    by_contra! hz
    have hx:x=0:=by nlinarith [sq_nonneg y]
    have hy:y=0:=by nlinarith [sq_nonneg x]
    have ht:=congrArg norm he
    simp [beam,hx,hy,Z36,ha.1,Z23 hρ] at ht
    exact hρ.ne ht
  have hc:0< c:=Real.sqrt_pos.mpr hp
  have hc':c^2= x^2+y^2:=Real.sq_sqrt hp.le
  have hck:c≤ K:=by nlinarith
  refine ⟨ρ/c,x/c,y/c,?_,?_,by positivity,?_⟩
  · field_simp
    linarith
  · unfold beam at *
    rw [div_eq_inv_mul,div_eq_inv_mul,div_eq_inv_mul,mul_smul,mul_smul,mul_smul,← smul_add,he]
  · rw [← mul_div_assoc,le_div_iff₀ hc]
    nlinarith
lemma Round.cost (h:Round E S T m ρ K) (hst:s^2+t^2=1)
    (hrw:ρ≤ K*w) :
    ‖E m‖^2+‖beam S T (-t) s m‖^2≤5* K^4* w^2:=by
  have hK:0< K:=zero_lt_one.trans_le h.large
  have hs : |s| ≤ 1:=abs_le.mpr (by constructor <;> nlinarith [sq_nonneg t])
  have ht : |t| ≤ 1:=abs_le.mpr (by constructor <;> nlinarith [sq_nonneg s])
  have hu:‖beam S T (-t) s m‖≤2*(K*ρ):=by
    unfold beam
    apply (norm_add_le _ _).trans
    rw [Z36,Z36,Real.norm_eq_abs,Real.norm_eq_abs,abs_neg]
    linarith [Z19 (Z8 (S m)) ht,
      Z19 (Z8 (T m)) hs,h.left,h.right]
  have hu':K*ρ≤ K^2*w:=by nlinarith [Z0 hrw hK.le]
  calc
    _≤(K^2*w)^2+(2*(K^2*w))^2:=by
      gcongr
      · exact h.err.trans hu'
      · linarith
    _= _:=by ring
lemma make_variance :
    (make E g S T f m r w s t).variance=(w/r)^2:=by
  simp [Frame.variance,make,Fintype.sum_prod_type]
lemma make_center (ha:Opposite a) (hr:0< r) (he:beam S T s t m= w• a true)
    (k:Bool × Bool) (b:Bool) :
    let p:=make E g S T f m r w s t
    p.speed k b m= r•(p.shift k+ p.split k• a b):=by
  have hr':=hr.ne'
  rcases k with ⟨_|_,_|_⟩ <;> cases b <;>
    simp [make,smul_smul,hr',flip,ha.2,he,div_eq_mul_inv,← Z14,mul_right_comm r w]
lemma make_common (h:Round E S T m ρ K) (hst:s^2+t^2=1) (hrw:ρ≤ K*w)
    (hr:0< r) :
    ∑ k,‖(make E g S T f m r w s t).shift k‖^2≤(5* K^4) *
      (make E g S T f m r w s t).variance:=by
  rw [make_variance]
  simp [Fintype.sum_prod_type,make,Z36,Z23 hr]
  field_simp
  linarith only [h.cost hst hrw]
structure Coefficients (E g S T:V→ V) (f:V→ℝ) (m:V)
    (n:ℕ) (r B Z ρ H C:ℝ):Prop where
  velocity:∃ A:ℝ,0≤ A∧ Cap E m n r B Z A 1∧ Cap S m n r B Z A 1 ∧
    Cap T m n r B Z A 1∧ A^2≤ H* r^(1.75:ℝ)*(1+(ρ/r)^2)
  acceleration:Cap g m n r B Z (H* r^(1.75:ℝ)*(1+(ρ/r)^2)) 1
  forcing:∃ A Λ:ℝ,0≤ A∧1≤Λ∧Λ*r≤1∧ Cap f m n r B Z A Λ ∧
    A*(Λ*r)^n≤ C
lemma coeff_scale (h:Round E S T m ρ K) (hrw:ρ≤ K*w) (hr:0< r) (hH:0≤ H) :
    4*(H* r^(1.75:ℝ)*(1+(ρ/r)^2)) ≤
      (4*K^2*H)* r^(1.75:ℝ)*(1+(w/r)^2):=by
  have h₁:=Z39 (div_nonneg h.nonneg hr.le)
    (div_le_div_of_nonneg_right hrw hr.le) 2
  have h₂:1+(ρ/r)^2≤ K^2*(1+(w/r)^2):=by
    rw [mul_div_assoc,mul_pow] at h₁
    nlinarith [h.large]
  linarith only [Z0 h₂
    (show 0≤ H* r^(1.75:ℝ) by positivity)]
lemma make_controls (h:Round E S T m ρ K) (hp:Coefficients E g S T f m n r B Z ρ H C)
    (ha:Opposite a) (hr:0< r) (hH:0≤ H) (hl:1/4≤ l.1^2+l.2^2)
    (hst:s^2+t^2=1) (he:beam S T s t m= w• a true) (hrw:ρ≤ K*w) :
    Controls (make E g S T f m r w s t) m a l n r B Z (5*K^4) (4*K^2*H) C:=by
  have hc:=coeff_scale h hrw hr hH
  obtain ⟨A,hA,hE,hS,hT,hcost⟩:=hp.velocity
  refine ⟨?_,?_,make_common h hst hrw hr,make_center ha hr he,?_,?_,hp.forcing⟩
  · norm_num [make,Fintype.sum_prod_type]
  · simpa [make,Fintype.sum_prod_type,add_comm] using hl
  · intro k b
    refine ⟨2*A,by positivity,?_,?_⟩
    · rcases k with ⟨_|_,_|_⟩
      · exact Cap.zeroes (by positivity)
      · exact hE.weaken (by linarith) Z21
      · exact (hS.turn hT hst).flipped b
      · exact hS.turn hT (s := -t) (t:=s) (by linarith)
    · rw [make_variance]
      linarith
  · intro k b
    rw [make_variance]
    rcases k with ⟨_|_,_|_⟩
    · exact hp.acceleration.weaken (by linarith [sq_nonneg A]) Z21
    all_goals exact Cap.zeroes (by positivity)
lemma make_frame (h:Round E S T m ρ K) (hp:Coefficients E g S T f m n r B Z ρ H C)
    (ha:Opposite a) (hr:0< r) (hH:0≤ H) (hl:1/4≤ l.1^2+l.2^2) :
    ∃ p:Frame V (Bool × Bool),Controls p m a l n r B Z (5*K^4) (4*K^2*H) C ∧
      (∀ b z v,Z6 ℝ 2 (Function.uncurry u) (z,v) →
        normalForm E g S T u z v= f v→ Acts p u z b v) ∧
      (ρ/r)^2≤ K^2* p.variance:=by
  obtain ⟨w,s,t,hst,he,-,hw⟩:=h.aim ha
  refine ⟨_,make_controls h hp ha hr hH hl hst he hw,
    fun b z v hu heq↦make_acts hst hu heq m r w b,?_⟩
  rw [make_variance,← mul_pow,← mul_div_assoc]
  exact Z39 (div_nonneg h.nonneg hr.le)
    (div_le_div_of_nonneg_right hw hr.le) _
variable {J L:ℝ}
lemma root_estimate (hr:0< r) (hJ:0≤ J) (hρ:0≤ρ)
    (hw:0≤ w) (h:w≤ρ+ J*r) :
    w^(1.75:ℝ)≤(2*(1+J)^2)* r^(1.75:ℝ)*(1+(ρ/r)^2):=by
  let x:=ρ/r
  have hx:0≤ x:=div_nonneg hρ hr.le
  have hl:w≤ r*(1+J+x):=by
    have:r*x=ρ:=mul_div_cancel₀ _ hr.ne'
    linarith
  have hu:1≤1+J+x:=by linarith
  have hu':(1+J+x)^2≤2*(1+J)^2*(1+x^2):=by
    have:0≤((1+J)^2-1)*x^2:=Z31 (by nlinarith) (sq_nonneg x)
    nlinarith [sq_nonneg (1+J-x)]
  calc
    _≤(r*(1+J+x))^(1.75:ℝ):=Real.rpow_le_rpow hw hl (by norm_num)
    _= r^(1.75:ℝ)*(1+J+x)^(1.75:ℝ):=Real.mul_rpow hr.le (by linarith)
    _≤ r^(1.75:ℝ)*(1+J+x)^(2:ℝ):=by
      gcongr
      norm_num
    _≤ _:=by
      rw [Real.rpow_two]
      change _≤2*(1+J)^2*r^(1.75:ℝ)*(1+x^2)
      linarith only [Z0 hu' (show 0≤ r^(1.75:ℝ) by positivity)]
variable {R τ:ℝ} {root:V→ℝ}
structure FlatJets (E g S T:V→ V) (root:V→ℝ) (m:V)
    (n:ℕ) (r B Z L J:ℝ):Prop where
  pos:0≤ root m
  slow:∀ y,‖y-m‖≤ margin n B Z* r→0≤ root y∧ root y≤ root m+ J*r
  terms:∀ y,‖y-m‖≤ margin n B Z* r→∀ k:ℕ,k≤2^n →
    (∀ D,D= E∨ D= S∨ D= T →
      Z6 ℝ (↑k) D y∧‖Z10 ℝ k D y‖^2≤ L*(root y)^(1.75:ℝ)) ∧
    Z6 ℝ (↑k) g y∧‖Z10 ℝ k g y‖≤ L*(root y)^(1.75:ℝ)
lemma source_scale (hR:1≤ R) (h:R*(Λ*r)≤1) (hC:0≤ C)
    (hr:0< r) (hΛ:1≤Λ) (ht:τ≤ n) :
    C* R^τ*(Λ*r)^n≤ C:=by
  have hΛ':0<Λ:=zero_lt_one.trans_le hΛ
  have hR':0< R:=zero_lt_one.trans_le hR
  have hr':R^τ≤ R^n:=by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hR ht
  calc
    _≤ C* R^n*(Λ*r)^n:=by gcongr
    _= C*(R*(Λ*r))^n:=by rw [Z14,← mul_pow]
    _≤ C:=Z9 hC (pow_le_one₀ (by positivity) h)
lemma FlatJets.bounds (h:FlatJets E g S T root m n r B Z L J)
    (hL:0≤ L) (hJ:0≤ J) (hr:0< r)
    (hf:Cap f m n r B Z (C* R^τ) Λ)
    (hR:1≤ R) (hR':R*(Λ*r)≤1) (hC:0≤ C)
    (hΛ:1≤Λ) (ht:τ≤ n) :
    Coefficients E g S T f m n r B Z (root m) (L*(2*(1+J)^2)) C:=by
  let D:=L*(2*(1+J)^2)* r^(1.75:ℝ)*(1+(root m/r)^2)
  have hD:0≤ D:=by unfold D; positivity
  have he (y:V) (hy:‖y-m‖≤ margin n B Z* r) :
      L*(root y)^(1.75:ℝ)≤ D:=by
    obtain ⟨h₁,h₂⟩:=h.slow y hy
    unfold D
    linarith only [Z0 (root_estimate hr hJ h.pos h₁ h₂) hL]
  have hc (X) (hx:X= E∨ X= S∨ X= T) :
      Cap X m n r B Z (Real.sqrt D) 1:=by
    intro y hy k hk
    obtain ⟨hy',hX⟩:=(h.terms y hy k hk).1 X hx
    refine ⟨hy',?_⟩
    rw [one_pow,mul_one]
    exact Real.le_sqrt_of_sq_le (hX.trans (he y hy))
  refine ⟨⟨_,Real.sqrt_nonneg D,hc _ (.inl rfl),hc _ (.inr (.inl rfl)),
    hc _ (.inr (.inr rfl)),(Real.sq_sqrt hD).le⟩,?_,?_⟩
  · intro y hy k hk
    obtain ⟨hd,hg⟩:=(h.terms y hy k hk).2
    exact ⟨hd,by simpa using hg.trans (he y hy)⟩
  · have hΛ':0<Λ:=zero_lt_one.trans_le hΛ
    have hR₀:0< R:=zero_lt_one.trans_le hR
    have hΛr:Λ*r≤1:=(Z22 (by positivity) hR).trans hR'
    exact ⟨C*R^τ,Λ,by positivity,hΛ,hΛr,hf,source_scale hR hR' hC hr hΛ ht⟩
variable {N:Type} [Fintype N] {j:ℕ} {q:ℕ→ℝ}
  {y:ℝ × ℝ} {P U M c δ d K₀:ℝ} {b:V} {d₀:N→ V}
noncomputable def pad (n:ℕ) (B Z L:ℝ):=Z+L+1+room n B 1+L
lemma pad_pos (hZ:0≤ Z) (hL:0< L):0< pad n 2 Z L:=by
  unfold pad room
  positivity
omit [Z38 ℝ V] in
lemma pad_center (hr:0< r) (hZ:0≤ Z) (hL:0< L) :
    m∈ patch m n r 2 Z L:=by
  apply Metric.mem_closedBall_self
  unfold room
  positivity
omit [Z38 ℝ V] in
lemma pad_cap (hr:0< r) (hv:‖v-m‖≤ margin n 2 (Z+L+1)*r) :
    v∈ patch m n r 2 Z L:=by
  rw [patch,Z17,Z5]
  unfold margin at hv
  unfold room
  linarith [Z31 (Nat.cast_nonneg (α:=ℝ) n) hr.le]
lemma pad_shift (hr:0< r) (hb:‖b‖≤ L) :
    patch (m+ r• b) n r 2 Z L⊆ Z13 m (pad n 2 Z L* r):=by
  intro v hv
  rw [patch,Z17,Z5] at hv
  rw [Z17,Z5]
  rw [← sub_add_sub_cancel v (m+ r• b) m]
  refine (norm_add_le _ _).trans (add_le_add hv (le_refl _)) |>.trans ?_
  rw [add_sub_cancel_left,Z36,Real.norm_eq_abs,Z23 hr]
  unfold pad room
  linarith [Z0 hb hr.le]
structure LocalEq (u:ℝ × ℝ→ V→ℝ) (y:ℝ × ℝ) (D:Set V)
    (n:ℕ) (K A J C R τ Λ lo:ℝ):Prop where
  smooth:∀ v∈ D,Z6 ℝ 2 (Function.uncurry u) (y,v)
  data:∃ (E g S T:V→ V) (root f:V→ℝ),
    (∀ v∈ D,Round E S T v (root v) K∧ lo≤ root v ∧
      normalForm E g S T u y v= f v) ∧
    (∀ v∈ D,∀ w∈ D,root v≤ root w+ J) ∧
    (∀ v∈ D,∀ k:ℕ,k≤2^n →
      (∀ X,X= E∨ X= S∨ X= T →
        Z6 ℝ (↑k) X v∧‖Z10 ℝ k X v‖^2≤ A*(root v)^(1.75:ℝ)) ∧
      (Z6 ℝ (↑k) g v∧‖Z10 ℝ k g v‖≤ A*(root v)^(1.75:ℝ)) ∧
      (Z6 ℝ (↑k) f v∧‖Z10 ℝ k f v‖≤ C*R^τ*Λ^k))
variable {D:Set V} {lo:ℝ}
lemma LocalEq.frame (h:LocalEq u y D n K A (J*r) C R τ Λ lo)
    (hD:patch m n r 2 Z L⊆ D) (hr:0< r) (hZ:0≤ Z) (hL:0< L)
    (hA:0≤ A) (hJ:0≤ J) (hC:0≤ C) (hR:1≤ R)
    (hΛ:1≤Λ) (hR':R*(Λ*r)≤1) (ht:τ≤ n)
    (ha:Opposite a) (hl:1/4≤ l.1^2+l.2^2) :
    ∃ p:Frame V (Bool × Bool),
      Controls p m a l n r 2 (Z+L+1) (5*K^4) (4*K^2*(A*(2*(1+J)^2))) C ∧
      (∀ b,∀ v∈ patch m n r 2 Z L,Acts p u y b v) ∧
      (0≤ lo→(lo/r)^2≤ K^2* p.variance):=by
  obtain ⟨E,g,S,T,ρ,f,he,hslow,hcomp⟩:=h.data
  have hm:=hD (pad_center hr hZ hL)
  have hsub (v:V) (hv:‖v-m‖≤ margin n 2 (Z+L+1)*r):=hD (pad_cap hr hv)
  have hj:FlatJets E g S T ρ m n r 2 (Z+L+1) A J:=by
    refine ⟨(he m hm).1.nonneg,?_,?_⟩
    · intro v hv
      exact ⟨(he v (hsub v hv)).1.nonneg,hslow v (hsub v hv) m hm⟩
    · intro v hv k hk
      obtain ⟨hx,hg,-⟩:=hcomp v (hsub v hv) k hk
      exact ⟨hx,hg⟩
  have hf:Cap f m n r 2 (Z+L+1) (C* R^τ) Λ :=
    fun v hv k hk↦(hcomp v (hsub v hv) k hk).2.2
  have hc:=hj.bounds hA hJ hr hf hR hR' hC hΛ ht
  obtain ⟨p,hp,hact,hvar⟩:=make_frame (u:=u) (he m hm).1 hc ha hr (by positivity) hl
  refine ⟨p,hp,fun b v hv↦hact b y v (h.smooth v (hD hv)) (he v (hD hv)).2.2,?_⟩
  intro hlo
  exact (Z39 (div_nonneg hlo hr.le)
    (div_le_div_of_nonneg_right (he m hm).2.1 hr.le) _).trans hvar
noncomputable def requireRoot (l z y:ℝ × ℝ) (c δ lo:ℝ) :=
  if c* rad z y+δ/2≤ lin l z y then lo else 0
structure Cylinder (u:ℝ × ℝ→ V→ℝ) (m:V) (d₀:N→ V) (z l:ℝ × ℝ)
    (U P r R Λ K A J M C K₀ c δ lo τ:ℝ) (j:ℕ) (q:ℕ→ℝ):Prop where
  scale:1≤ R∧1≤Λ∧ R*(Λ*r)≤1
  eqn:∀ y,‖y-z‖≤ U →
    LocalEq u y (Z13 m (P*r)) (Fintype.card N) K A (J*r) C R τ Λ (requireRoot l z y c δ lo)
  osc:∀ y,‖y-z‖≤ U→ Osc (u y) (Z13 m (P*r)) j r R τ K₀ q
  mass:∀ y,‖y-z‖≤ U→∀ v∈ Z13 m (P*r),
    |mix (Finset.univ.toList.map (fun k↦r• d₀ k)) (u y) v| ≤ M/4
lemma Cylinder.plate
    (h:Cylinder u m d₀ z l U (pad (Fintype.card N) 2 Z L) r R Λ K A J M C K₀ c δ lo τ j q)
    (hr:0< r) (hZ:0≤ Z) (hL:0< L) (hA:0≤ A) (hJ:0≤ J) (hK:1≤ K)
    (hC:0≤ C) (ht:τ≤ Fintype.card N) (hd:∀ i,‖d₀ i‖≤1)
    (ha:Opposite a) (hb:‖b‖≤ L) (hl:1/4≤ l.1^2+l.2^2)
    (hlo:0≤ lo) (hv:K^2*d≤(lo/r)^2) :
    Plate (Bool × Bool) u (m+ r• b) r (fun k↦r• d₀ k) a z l
      U Z L 2 M C (5*K^4) (4*K^2*(A*(2*(1+J)^2))) K₀ c δ d R τ j q:=by
  have hsub:=pad_shift (m:=m) (n:=Fintype.card N) (Z:=Z) hr hb
  obtain ⟨hR,hΛ,hR'⟩:=h.scale
  refine ⟨⟨zero_le_one.trans hR,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · exact (Z0 (Z22 hr.le hΛ)
      (zero_le_one.trans hR)).trans hR'
  · intro i
    rw [Z36,Real.norm_eq_abs,Z23 hr]
    linarith [Z9 hr.le (hd i)]
  · rintro (_|_) <;> simp [ha.2,ha.1]
  · rintro ⟨y,v⟩ ⟨hy,hv'⟩
    have hy':‖y-z‖≤ U:=by simpa [Z17,Z5] using hy
    exact ((h.eqn y hy').smooth v (hsub hv')).continuousAt.continuousWithinAt
  · exact fun y hy v hv'↦h.osc y hy v (hsub hv')
  · intro y hy v hv'
    apply h.mass y hy v
    apply hsub
    rw [patch,Z17,Z5]
    have hroom:0≤ room (Fintype.card N) 2 r:=by unfold room; positivity
    linarith
  · intro y hy
    obtain ⟨p,hp,hv',hvar⟩ :=
      (h.eqn y hy).frame hsub hr hZ hL hA hJ hC hR hΛ hR' ht ha hl
    refine ⟨p,hp,hv',?_⟩
    intro hg
    rw [requireRoot,if_pos hg] at hvar
    have hK':0< K:=zero_lt_one.trans_le hK
    exact le_of_mul_le_mul_left (hv.trans (hvar hlo)) (by positivity)
variable {ι:Type*} {G:Filter ι} {f₀:ι→ℝ × ℝ→ V→ℝ}
  {r₀:ι→ℝ} {y₀:ι→ℝ × ℝ} {m₀:ι→ V} {d₁:ι→ N→ V}
structure Tube (G:Filter ι) (f₀:ι→ℝ × ℝ→ V→ℝ) (r₀:ι→ℝ)
    (y₀:ι→ℝ × ℝ) (m₀:ι→ V) (d₁:ι→ N→ V) (z l:ℝ × ℝ)
    (U M C K c τ:ℝ) (j:ℕ) (q:ℕ→ℝ):Prop where
  scale:Z11 r₀ G (𝓝[>] 0)
  horizontal:Z11 y₀ G (𝓝 z)
  large:1≤ K
  source:0≤ C
  normal:1/4≤ l.1^2+l.2^2
  degree:τ≤ Fintype.card N
  steps:∀ i k,‖d₁ i k‖≤1
  charts:∀ P:ℝ,0< P→∀ δ:ℝ,0<δ →
    ∃ (A J K₀:ℝ) (lo:ι→ℝ),0≤ A∧0≤ J∧0≤ K₀ ∧
      Z11 (fun i↦lo i/ r₀ i) G atTop∧∀ᶠ i in G,∃ R Λ:ℝ,
        Cylinder (f₀ i) (m₀ i) (d₁ i) z l U P (r₀ i) R Λ K A J M C K₀ c δ (lo i) τ j q
lemma Tube.near (h:Tube G f₀ r₀ y₀ m₀ d₁ z l U M C K c τ j q) :
    NearWall (Bool × Bool) G f₀ r₀ y₀ m₀ d₁ z l U 2 M C (5*K^4) c τ j q:=by
  refine ⟨h.scale,h.horizontal,?_⟩
  intro u hu hu' L hL Z hZ δ hδ d hd
  obtain ⟨A,J,K₀,lo,hA,hJ,hK₀,hl,hc⟩ :=
    h.charts _ (pad_pos (n:=Fintype.card N) hZ hL) δ hδ
  refine ⟨4*K^2*(A*(2*(1+J)^2)),K₀,by positivity,hK₀,?_⟩
  filter_upwards [hc,h.scale.eventually self_mem_nhdsWithin,
    hl.eventually (Z27 (Real.sqrt (K^2*d)))] with i hi hr hv
  change 0< r₀ i at hr
  change Real.sqrt (K^2*d)≤ lo i/ r₀ i at hv
  have hlo:0≤ lo i:=by
    have:=(le_div_iff₀ hr).mp ((Real.sqrt_nonneg _).trans hv)
    simpa using this
  have hv':K^2*d≤(lo i/r₀ i)^2:=by
    exact (Real.sq_sqrt (by positivity:0≤ K^2*d)).symm.le.trans
      (Z39 (Real.sqrt_nonneg _) hv _)
  obtain ⟨R,Λ,hcyl⟩:=hi
  have h':Cylinder (f₀ i) (m₀ i) (d₁ i) z l u (pad (Fintype.card N) 2 Z L)
      (r₀ i) R Λ K A J M C K₀ c δ (lo i) τ j q :=
    ⟨hcyl.scale,fun y hy↦hcyl.eqn y (hy.trans hu'),fun y hy↦hcyl.osc y (hy.trans hu'),
      fun y hy↦hcyl.mass y (hy.trans hu')⟩
  intro b hb a ha
  exact ⟨R,h'.plate hr hZ hL hA hJ h.large h.source h.degree (h.steps i)
    ha hb h.normal hlo hv'⟩
end Wall
namespace Weights
open Wall Saddle
variable {s r R H A C γ α τ t x y:ℝ} {j k n:ℕ} {q:ℕ→ℝ}
section Scales
variable {X:Type} [Z2 X] [Z7 ℝ X] {v:X→ℝ}
  {S:Set X} {z:X} {d:List X}
omit [Z7 ℝ X] in
lemma mix_mul (A:ℝ) (d:List X) (v:X→ℝ) (z:X) :
    mix d (fun p↦A* v p) z= A* mix d v z:=by
  induction d generalizing z with
  | nil => rfl
  | cons a d ih => rw [mix_cons,mix_cons,ih,ih,mul_sub]
def Ordinary (v:X→ℝ) (S:Set X) (j:ℕ) (H C:ℝ) (q:ℕ→ℝ):Prop :=
  ∀ z∈ S,∀ d:List X,0< d.length→ d.length≤ j+1 →
    ∀ ε:ℝ,0<ε→ε≤ H→(∀ a∈ d,‖a‖≤ε) →
      (H/ε)^(q d.length) * |mix d v z| ≤ C
lemma ordinary_scale {ε w:ℝ} (hr:0< r) (hR:0< R) (hε:0<ε) :
    (R*r/ε)^w*((ε/r)^w* R^(τ-w))= R^τ:=by
  rw [← Z14,← Real.mul_rpow (by positivity) (by positivity),
    show R*r/ε*(ε/r)= R by field_simp,← Real.rpow_add hR,add_sub_cancel]
omit [Z7 ℝ X] in
lemma Ordinary.osc {D:ℝ} (h:Ordinary v S j (R*r) C q)
    (hr:0< r) (hR:1≤ R) (hA:0≤ A) (hD:A*C≤ D*R^τ) :
    Osc (fun p↦A* v p) S j r R τ D q:=by
  have hR':=zero_lt_one.trans_le hR
  intro z hz d hd hj ε hε hε' ha
  rw [mix_mul,Real.norm_eq_abs,abs_mul,Z20 hA]
  refine le_of_mul_le_mul_left ?_
    (Real.rpow_pos_of_pos (show 0< R*r/ε by positivity) (q d.length))
  calc
    _= A*((R*r/ε)^(q d.length) * |mix d v z|):=by ring
    _≤ A*C:=Z0
      (h z hz d hd hj ε hε (hε'.trans (Z22 hr.le hR)) ha) hA
    _≤ D*R^τ:=hD
    _= _:=by
      conv_lhs => rw [← ordinary_scale (w:=q d.length) hr hR' hε]
      ring
lemma Ordinary.tiny {θ:ℝ} (h:Ordinary v S j (R*r) C q)
    (hg:Grades k j q (q (j+1)) γ α) (hr:0< r) (hR:1≤ R) (hR':R*r≤1)
    (hC:0≤ C) (hθ:0<θ) (hθ':θ≤1) (hj:j+1≤ d.length)
    (hd:∀ a∈ d,‖a‖≤ r) (ha:∃ a∈ d,‖a‖≤θ*r)
    (hS:∀ y,‖y-z‖≤ d.length*r→ y∈ S) :
    R^(q (j+1)) * |mix d v z| ≤ 2^d.length*(C*θ^γ):=by
  have hR₀:=zero_lt_one.trans_le hR
  have hr':=(Z22 hr.le hR).trans hR'
  have hp:=Real.rpow_pos_of_pos hR₀ (q (j+1))
  have ho:=h.osc (D:=C) (τ:=q (j+1)) hr hR hp.le (by rw [mul_comm])
  have hf:=ho.fine hr hr' hR₀.le hR' hC (Nat.zero_lt_of_lt hg.size)
    hg.last hg.lower hg.before
  have ht:=hf.tiny (x:=z) (d:=d) hr (le_refl (1:ℝ)) (by positivity) hθ hθ'
    (by simpa using hd) (by simpa using ha) hj (fun y hy↦hS y (hy.trans (list_reach hd)))
  simpa [mix_mul,Z23 hp] using ht
lemma Bands.cutoff (b:Bands s n j γ)
    (h:Ordinary v S j (R*r) C (grades n j γ)) (hr:0< r) (hR:1≤ R)
    (hR':R*r≤1) (hC:1≤ C) (hx:x∈ Ioc 0 1) (hy:y∈ Ioc 0 1)
    (hlen:d.length= n) (hd:∀ a∈ d,‖a‖≤ r)
    (ha:∃ a∈ d,‖a‖≤(min x y)*r)
    (hS:∀ y,‖y-z‖≤ n*r→ y∈ S)
    (hw:1≤ weight (s+0.002) R x y * |mix d v z|) :
    weight (s+0.002) R x y≤(2^n*C)* R^(s+0.002+0.003):=by
  have hR₀:=zero_lt_one.trans_le hR
  have hC₀:=zero_lt_one.trans_le hC
  have hg:=b.ordinary (le_refl j)
  rw [show 1- gap n j γ (j+1)=γ by simp [gap]] at hg
  have he:=h.tiny hg hr hR hR' hC₀.le (lt_min hx.1 hy.1)
    ((min_le_left x y).trans hx.2) (by have:=b.size; omega) hd ha (by rwa [hlen])
  rw [hlen,top] at he
  have hp:1≤(2:ℝ)^n*C:=Z16
    (one_le_pow₀ (by norm_num)) hC
  refine weight_cut hp hR hx.1 hy.1 (by linarith [b.lo]) b.cut ?_
  calc
    R^(j+γ)≤ R^(j+γ)*(weight (s+0.002) R x y * |mix d v z|) :=
      le_mul_of_one_le_right (by positivity) hw
    _= weight (s+0.002) R x y*(R^(j+γ)*|mix d v z|):=by ring
    _≤ _:=(Z0 he weight_pos.le).trans_eq (by ring)
end Scales
section Directions
variable {X:Type} [Z2 X] [Z7 ℝ X] {v:X→ℝ}
  {S:Set X} {z e f:X} {d:List X} {a b D L B:ℝ}
def Mixed (v:X→ℝ) (z e f:X) (n:ℕ) (H t C:ℝ):Prop :=
  ∀ r:ℝ,0< r→ r≤ H→∀ a b:ℝ,0 < |a| → 0 < |b| → |a| ≤ r → |b| ≤ r →
    ∀ d:List X,d.length+2= n→(∀ y∈ d,‖y‖≤ r) →
      weight t (H/r) (|a|/r) (|b|/r) * |mix ((b• f)::(a• e)::d) v z| ≤ C
def Pure (v:X→ℝ) (z e:X) (n:ℕ) (H t C:ℝ):Prop :=
  ∀ r:ℝ,0< r→ r≤ H→∀ d:List ℝ,d.length= n→(∀ y∈ d,|y| ≤ r) →
    (H/r)^t * |mix (d.map (· • e)) v z| ≤ C
lemma power_change (hr:0< r) (hR:0< R) (hL:0< L) :
    R^t= L^t*(R*r/(L*r))^t:=by
  rw [← Real.mul_rpow hL.le (by positivity),show L*(R*r/(L*r))= R by field_simp]
omit [Z7 ℝ X] in
lemma Ordinary.mass (h:Ordinary v S j (R*r) C q) (hr:0< r) (hL:0< L)
    (hL':L≤ R) (hA:0≤ A) (hz:z∈ S) (hd:0< d.length)
    (hj:d.length≤ j+1) (hs:∀ y∈ d,‖y‖≤ L*r)
    (hw:A*C≤ D* R^(q d.length)) :
    |mix d (fun p↦A*v p) z| ≤ D* L^(q d.length):=by
  have hp:=hL.trans_le hL'
  have hm:=h z hz d hd hj _ (mul_pos hL hr) (by gcongr) hs
  rw [mix_mul,abs_mul,Z20 hA]
  refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos (show 0< R*r/(L*r) by positivity)
    (q d.length))
  rw [power_change hr hp hL] at hw
  linarith only [Z0 hm hA,hw]
lemma Pure.mass {d:List ℝ} (h:Pure v z e n (R*r) t C) (hr:0< r)
    (hL:0< L) (hL':L≤ R) (hA:0≤ A) (hd:d.length= n)
    (hs:∀ y∈ d,|y| ≤ L*r) (hw:A*C≤ D* R^t) :
    |mix (d.map (· • e)) (fun p↦A*v p) z| ≤ D* L^t:=by
  have hm:=h _ (mul_pos hL hr) (by gcongr) d hd hs
  rw [mix_mul,abs_mul,Z20 hA]
  have hp:=hL.trans_le hL'
  refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos (show 0< R*r/(L*r) by positivity) t)
  rw [power_change hr hp hL] at hw
  linarith only [Z0 hm hA,hw]
lemma Mixed.mass (h:Mixed v z e f n (R*r) t C) (hr:0< r) (hL:0< L)
    (hL':L≤ R) (hA:0≤ A) (hd:d.length+2= n)
    (hs:∀ y∈ d,‖y‖≤ L*r) (hx:0 < |a|) (hy:0 < |b|)
    (hx' : |a| ≤ L*r) (hy' : |b| ≤ L*r)
    (hw:A*C≤ D* weight t R (|a|/(L*r)) (|b|/(L*r))) :
    |mix ((b• f)::(a• e)::d) (fun p↦A*v p) z| ≤ D* L^t:=by
  have hm:=h _ (mul_pos hL hr) (by gcongr) a b hx hy hx' hy' d hd hs
  rw [mix_mul,abs_mul,Z20 hA]
  refine le_of_mul_le_mul_left ?_
    (weight_pos (t:=t) (R:=R*r/(L*r)) (x := |a|/(L*r)) (y := |b|/(L*r)))
  rw [weight_dilate (hL.trans_le hL') hL,show R/L= R*r/(L*r) by field_simp] at hw
  linarith only [Z0 hm hA,hw]
lemma Mixed.crossBound (h:Mixed v z e f n (R*r) t C) (hr:0< r)
    (hL:0< L) (hL':L≤ R) (hA:0≤ A) (hD:0≤ D)
    (hw:A*C≤ D* R^t) :
    CrossBound (fun p↦A*v p) z e f n (L*r) (D*L^t):=by
  intro a b d hd ha hb hs
  by_cases hx:a=0
  · rw [hx,zero_smul,mix_zero _ _ (by simp),abs_zero]; positivity
  by_cases hy:b=0
  · rw [hy,zero_smul,mix_zero _ _ (by simp),abs_zero]; positivity
  have hx':=abs_pos.mpr hx
  have hy':=abs_pos.mpr hy
  have hl:=mul_pos hL hr
  refine h.mass hr hL hL' hA hd hs hx' hy' ha hb (hw.trans ?_)
  exact Z0 (weight_base (hL.trans_le hL')
    ⟨div_pos hx' hl,(div_le_one hl).mpr ha⟩ ⟨div_pos hy' hl,(div_le_one hl).mpr hb⟩) hD
lemma rotate_one {u w:X} {G:ℝ}
    (hv:Fine v S n j r γ C G) (hr:0< r) (hr':r≤1)
    (hB:1≤ B) (hC:0≤ C) (hj:j+1≤ n)
    (hd:d.length+1= n) (hs:∀ y∈ d,‖y‖≤ B*r)
    (hw:‖w‖≤ B*r) (hu:‖u-w‖≤ B*(r*r))
    (hS:∀ p,‖p-z‖≤(n+1:ℝ)*(B*r)→ p∈ S) :
    |mix (u::d) v z- mix (w::d) v z| ≤ (2*B)^n*(C*r^γ):=by
  have hB':=zero_lt_one.trans_le hB
  have hlen:((u-w)::d).length= n:=hd
  have hb:∀ y∈(u-w)::d,‖y‖≤ B*r:=by
    have hl:‖u-w‖≤ B*r:=hu.trans
      (Z0 (Z9 hr.le hr') hB'.le)
    simpa using And.intro hl hs
  have h:=hv.tiny (x:=z+w) hr hB hC hr hr' hb ⟨_,List.mem_cons_self,hu⟩ (by omega)
    (fun y hy↦hS y (by
      have h₁:=hy.trans (list_reach hb)
      rw [hlen] at h₁
      rw [add_mul,one_mul]
      exact (norm_sub_le_norm_sub_add_norm_sub y (z+w) z).trans
        (add_le_add h₁ (by simpa using hw))))
  rw [hlen,mix_cons,show z+w+(u-w)= z+u by abel,Real.norm_eq_abs] at h
  rwa [mix_cons,mix_cons,sub_sub_sub_cancel_right]
lemma rotate_two {e' f':X} {G:ℝ}
    (hv:Fine v S n j r γ C G) (hr:0< r) (hr':r≤1)
    (hB:1≤ B) (hC:0≤ C) (hj:j+1≤ n)
    (hd:d.length+2= n) (hs:∀ y∈ d,‖y‖≤ r)
    (ha : |a| ≤ r) (hb : |b| ≤ r)
    (he:‖e‖=1) (he':‖e'‖=1) (hf':‖f'‖=1)
    (hu:‖e-e'‖≤ B*r) (hw:‖f-f'‖≤ B*r)
    (hS:∀ p,‖p-z‖≤(n+1:ℝ)*(B*r)→ p∈ S) :
    |mix ((b• f)::(a• e)::d) v z- mix ((b• f')::(a• e')::d) v z| ≤
      2*(2*B)^n*(C*r^γ):=by
  have hB':=zero_lt_one.trans_le hB
  have hm (p:X) (hp:‖p‖=1) (u:ℝ) (hu : |u| ≤ r):‖u• p‖≤ B*r:=by
    rw [Z36,hp,mul_one,Real.norm_eq_abs]
    exact hu.trans (Z22 hr.le hB)
  have hl (p q:X) (hp:‖p-q‖≤ B*r) (u:ℝ) (hu : |u| ≤ r) :
      ‖u• p-u• q‖≤ B*(r*r):=by
    rw [← smul_sub,Z36,Real.norm_eq_abs]
    exact (mul_le_mul hu hp (Z8 _) hr.le).trans_eq (by ring)
  have hd' (y:X) (hy:y∈ d):=(hs y hy).trans (Z22 hr.le hB)
  have h₁:=rotate_one (d:=(a• e)::d) hv hr hr' hB hC hj hd
    (by simpa using And.intro (hm e he a ha) hd') (hm f' hf' b hb) (hl _ _ hw b hb) hS
  have h₂:=rotate_one (d:=(b• f')::d) hv hr hr' hB hC hj hd
    (by simpa using And.intro (hm f' hf' b hb) hd') (hm e' he' a ha) (hl _ _ hu a ha) hS
  rw [mix_perm (List.Perm.swap _ _ _),mix_perm (List.Perm.swap (b• f') (a• e') d)] at h₂
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
end Directions
section Shifts
variable {p z:Plane} {V u w:Plane→ℝ} {F:Plane→ Plane} {S:Set Plane}
  {Z K B L h a b D E P:ℝ}
lemma Axes.other_unit (hc:Axes u w Z K) (p:Plane):‖other w p‖=1 :=
  (flip_norm ((1:ℝ),w p)).trans (vec_unit (hc.fast p))
lemma mixed_shift {d:List Plane}
    (hg:Grades n j q τ γ α) (hc:Axes u w Z K)
    (hr:0< r) (hR:1≤ R) (hR':R*r≤1) (hA:0≤ A) (hC:0≤ C)
    (hB:1≤ B) (hP:K*P≤ B)
    (hp:‖p‖≤ Z) (hz:‖z‖≤ Z) (hdist:dist p z≤ P*r)
    (hd:d.length+2= n) (hs:∀ y∈ d,‖y‖≤ r)
    (ha:0 < |a|) (hb:0 < |b|) (ha' : |a| ≤ r) (hb' : |b| ≤ r)
    (hm:Mixed V z (ray u z) (other w z) n (R*r) t E)
    (hw:A*E≤ D* weight t R (|a|/r) (|b|/r))
    (hv:Osc (fun y↦A*V y) S j r R τ C q)
    (hS:∀ y,‖y-z‖≤(n+1:ℝ)*(B*r)→ y∈ S) :
    |mix ((b• other w p)::(a• ray u p)::d) (fun y↦A*V y) z| ≤
      D+2*(2*B)^n*C*r^(q (j+1)-τ+γ):=by
  have hr':=(Z22 hr.le hR).trans hR'
  have h₁:=hv.fine hr hr' (zero_le_one.trans hR) hR' hC
    (Nat.zero_lt_of_lt hg.size) hg.last hg.lower hg.before
  have hk:K* dist p z≤ B*r :=
    (Z0 hdist hc.pos).trans (by rw [← Z14]; gcongr)
  have ht:=hc.vary p z hp hz
  have h₂:=rotate_two (e:=ray u p) (e':=ray u z) h₁ hr hr' hB (by positivity) hg.size hd hs ha' hb'
    (vec_unit (hc.slow p)) (vec_unit (hc.slow z)) (hc.other_unit z)
    (ht.1.trans hk) (ht.2.trans hk) hS
  have h₃:=hm.mass (D:=D) hr one_pos hR hA hd (by simpa using hs) ha hb
    (by simpa using ha') (by simpa using hb') (by simpa using hw)
  rw [Real.one_rpow,mul_one] at h₃
  rw [Real.rpow_add hr]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp h₃,abs_le.mp h₂]
lemma pure_shift {d:List ℝ} {M J:ℝ}
    (hg:Grades n j q τ γ α) (hc:Axes u w Z K) (hf:Model F Z h)
    (hr:0< r) (hR':R*r≤1) (hA:0≤ A) (hC:0≤ C) (hJ:0≤ J)
    (hB:1≤ B) (hL:2≤ L) (hL':L≤ R) (hk:K*L^2≤ B)
    (hp:Stays F Z p) (hp' : |p.1| + L*r≤ Z) (hz:2*‖z-p‖≤ L*r)
    (hd:d.length= n) (hn:3≤ n) (hs:∀ a∈ d,|a| ≤ r)
    (hm:∀ x,Stays F Z x→ dist x p≤ L*r →
      Pure V x (ray u x) n (R*r) s M∧ Mixed V x (ray u x) (other w x) n (R*r) t E)
    (hw:A*M≤ D* R^s) (hw':A*E≤ J* R^s)
    (hv:Osc (fun y↦A*V y) S j r R τ C q)
    (hS:∀ y,‖y-p‖≤((n+1:ℝ)*B+2*L)*r→ y∈ S) :
    |mix (d.map (· • ray u p)) (fun y↦A*V y) z| ≤
      D+ edgeCost n B*C*r^(q (j+1)-τ+γ)+3*J*L^t*R^(s-t):=by
  have hL₀:0< L:=by linarith
  have hR:1≤ R:=by linarith
  have hR₀:=zero_lt_one.trans_le hR
  have hr':=(Z22 hr.le hR).trans hR'
  have h₁:=hv.fine hr hr' hR₀.le hR' hC
    (Nat.zero_lt_of_lt hg.size) hg.last hg.lower hg.before
  have hh:A*E≤ J*R^(s-t)*R^t:=by
    rwa [Z14,← Real.rpow_add hR₀,sub_add_cancel]
  obtain ⟨x,hx,hx',h₂⟩:=axis_shift hf hc hp h₁ hr hr' hL hB hk
    (by positivity) hg.size hz hp' d hd hn hs hS (fun x hx hx' ↦
      (hm x hx hx').2.crossBound hr hL₀ hL' hA (by positivity) hh)
  rw [add_sub_cancel] at h₂
  have h₃:=(hm x hx hx').1.mass hr one_pos hR hA hd (by simpa using hs) hw
  rw [Real.one_rpow,mul_one] at h₃
  rw [Real.rpow_add hr]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp h₃,abs_le.mp h₂]
end Shifts
section Limits
variable {ι:Type*} {G:Filter ι} {w U R₀ r₀:ι→ℝ}
  {X:Type} [Z2 X] {v:X→ℝ} {z:X}
lemma mix_bound (d:List X) (h:∀ y,‖y-z‖≤ reach d → |v y| ≤ C) :
    |mix d v z| ≤ 2^d.length* C:=by
  induction d generalizing z with
  | nil => simpa [mix] using h z (by simp [reach])
  | cons a d ih =>
    have hh (x) (hx:‖x-z‖≤‖a‖) :=
      ih (z:=x) (fun y hy↦h y (reach_shift hx hy))
    rw [mix_cons,List.length_cons,pow_succ]
    exact (abs_sub _ _).trans ((add_le_add (hh (z+a) (by simp))
      (hh z (by simp))).trans_eq (by ring))
lemma scale_escape (hR:∀ᶠ i in G,1≤ R₀ i) (hC:0≤ C) (ht:0≤ t)
    (hU:Z11 U G atTop) (h:∀ᶠ i in G,U i≤ C*(R₀ i)^t) :
    Z11 R₀ G atTop:=by
  refine tendsto_atTop.2 ?_
  intro b
  filter_upwards [hR,h,hU.eventually (eventually_gt_atTop (C*(max 1 b)^t))] with i hi he hu
  by_contra! hb
  exact not_lt.mpr (he.trans (Z0
    (Real.rpow_le_rpow (zero_le_one.trans hi) (hb.le.trans (Z26 _ _)) ht) hC)) hu
lemma peaks_escape {V:ι→ X→ℝ} {z:ι→ X} {d:ι→ List X}
    (hR:∀ᶠ i in G,1≤ R₀ i) (hA:0≤ A) (hC:0≤ C) (ht:0≤ t)
    (hU:Z11 U G atTop)
    (h:∀ᶠ i in G,U i≤ w i * |mix (d i) (V i) (z i)| ∧
      w i≤ A*(R₀ i)^t∧(d i).length= n ∧
      ∀ y,‖y-z i‖≤ reach (d i) → |V i y| ≤ C) :
    Z11 R₀ G atTop:=by
  refine scale_escape hR (C:=A*(2^n*C)) (by positivity) ht hU ?_
  filter_upwards [hR,h] with i hi he
  obtain ⟨hu,hw,hd,hv⟩:=he
  have hh:=mix_bound _ hv
  rw [hd] at hh
  have hp:=zero_lt_one.trans_le hi
  exact hu.trans ((mul_le_mul hw hh (abs_nonneg _) (by positivity)).trans_eq (by ring))
lemma decay (hg:Grades n j q τ γ α) (hr:Z11 r₀ G (𝓝[>] 0))
    (hR:Z11 R₀ G atTop) (hst:s< t) {B:ℝ} :
    Z11 (fun i↦A*(r₀ i)^(q (j+1)-τ+γ)+ B*(R₀ i)^(s-t)) G (𝓝 0):=by
  have he:0< q (j+1)-τ+γ:=by linarith [hg.loss,hg.pos]
  have hr':Z11 r₀ G (𝓝 0):=hr.mono_right nhdsWithin_le_nhds
  have h₁:=hr'.rpow_const (p:=q (j+1)-τ+γ) (Or.inr he.le)
  have h₂:=(tendsto_rpow_neg_atTop (sub_pos.mpr hst)).comp hR
  simpa [Function.comp_def,Real.zero_rpow he.ne'] using
    (h₁.const_mul A).add (h₂.const_mul B)
end Limits
section Finite
variable {X:Type} [Z2 X] [Z7 ℝ X]
  {v:X→ℝ} {z e f:X} {d:List X} {S:Set X}
def Smooth (v:X→ℝ) (z:X) (n:ℕ) (C:ℝ):Prop :=
  ∀ p,‖p-z‖≤ n→∀ k:ℕ,0< k→ k≤ n →
    Z6 ℝ k v p∧‖Z10 ℝ k v p‖≤ C
omit [Z7 ℝ X] in
lemma step_product (hr:0≤ r) (hd:∀ y∈ d,‖y‖≤ r) :
    (d.map (‖·‖)).prod≤ r^d.length:=by
  induction d with
  | nil => simp
  | cons a d ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    exact mul_le_mul (hd _ List.mem_cons_self) (ih (fun b hb↦hd b (by simp [hb])))
      (List.prod_nonneg (by simp)) hr
lemma smooth_weight (hr:0< r) (hh:r≤ H) (hh':H≤1) (ht:t≤ n) :
    (H/r)^t* r^n≤1:=by
  have h:=Real.rpow_le_rpow_of_exponent_le ((one_le_div hr).mpr hh) ht
  rw [Real.rpow_natCast] at h
  refine (Z1 h (pow_nonneg hr.le n)).trans ?_
  rw [← mul_pow,div_mul_cancel₀ _ hr.ne']
  exact pow_le_one₀ (hr.le.trans hh) hh'
lemma weight_upper (hR:0< R) (hx:x∈ Ioc 0 1) (hy:y∈ Ioc 0 1) :
    weight t R x y*(x*y)≤ R^t:=by
  apply (Real.log_le_log_iff (mul_pos weight_pos (mul_pos hx.1 hy.1))
    (Real.rpow_pos_of_pos hR _)).mp
  rw [Real.log_mul weight_pos.ne' (mul_pos hx.1 hy.1).ne',
    Real.log_mul hx.1.ne' hy.1.ne',weight,Real.log_exp,Real.log_rpow hR]
  linarith [Real.log_nonpos hx.1.le hx.2,Real.log_nonpos hy.1.le hy.2]
lemma Smooth.prod (h:Smooth v z n C) (hr:r≤1)
    (hd:∀ y∈ d,‖y‖≤ r) (hk:0< d.length) (hn:d.length≤ n) :
    |mix d v z| ≤ C*(d.map (‖·‖)).prod:=by
  rw [← Real.norm_eq_abs]
  apply mix_smooth
  intro p hp
  refine h p (hp.trans ((list_reach hd).trans ?_)) _ hk hn
  exact (Z9 (Nat.cast_nonneg _) hr).trans (by exact_mod_cast hn)
lemma Smooth.basic (h:Smooth v z n C) (hr:0< r) (hh:r≤ H) (hh':H≤1)
    (hC:0≤ C) (ht:t≤ d.length) (hd:∀ y∈ d,‖y‖≤ r)
    (hk:0< d.length) (hn:d.length≤ n) :
    (H/r)^t * |mix d v z| ≤ C:=by
  have h₁:=(h.prod (hh.trans hh') hd hk hn).trans
    (Z0 (step_product hr.le hd) hC)
  have hp:=hr.trans_le hh
  calc
    _≤(H/r)^t*(C* r^d.length):=by gcongr
    _= C*((H/r)^t* r^d.length):=by ring
    _≤ C:=Z9 hC (smooth_weight hr hh hh' ht)
lemma smooth_ordinary (h:∀ z∈ S,Smooth v z n C) (hj:j+1≤ n)
    (hh:H≤1) (hC:0≤ C) (hq:∀ k:ℕ,0< k→ k≤ j+1→ q k≤ k) :
    Ordinary v S j H C q:=by
  intro z hz d hk hn r hr hr' hd
  exact (h z hz).basic hr hr' hh hC (hq _ hk hn) hd hk (hn.trans hj)
lemma Smooth.pure (h:Smooth v z n C) (hn:0< n) (hh:H≤1)
    (hC:0≤ C) (ht:t≤ n) (he:‖e‖=1) :
    Pure v z e n H t C:=by
  intro r hr hr' d hd hs
  apply h.basic hr hr' hh hC (by simpa [hd] using ht) _ (by simpa [hd]) (by simp [hd])
  intro y hy
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hy
  simpa [Z36,he] using hs a ha
lemma Smooth.mixed (h:Smooth v z n C) (hh:H≤1)
    (hC:0≤ C) (ht:t≤ n) (he:‖e‖=1) (hf:‖f‖=1) :
    Mixed v z e f n H t C:=by
  intro r hr hr' a b ha hb ha' hb' d hd hs
  let l:=(b• f)::(a• e)::d
  have hlen:l.length= n:=hd
  have hl:∀ y∈ l,‖y‖≤ r:=by simpa [l,Z36,he,hf] using And.intro hb' ⟨ha',hs⟩
  have h₁:=h.prod (hr'.trans hh) hl (by simp [l]) hlen.le
  have h₂:(l.map (‖·‖)).prod≤(|a|/r*(|b|/r))*r^n:=by
    simp only [l,List.map_cons,List.prod_cons,Z36,he,hf,Real.norm_eq_abs,mul_one]
    refine (Z0
      (Z0 (step_product hr.le hs) ha.le) hb.le).trans_eq ?_
    rw [← hd,pow_add]
    field_simp
  have hp:=hr.trans_le hr'
  have h₃:=weight_upper (t:=t) (div_pos hp hr)
    ⟨div_pos ha hr,(div_le_one hr).mpr ha'⟩ ⟨div_pos hb hr,(div_le_one hr).mpr hb'⟩
  calc
    _≤ weight t (H/r) (|a|/r) (|b|/r)*(C*((|a|/r*(|b|/r))*r^n)) :=
      Z0 (h₁.trans (Z0 h₂ hC)) weight_pos.le
    _= C*(weight t (H/r) (|a|/r) (|b|/r)*(|a|/r*(|b|/r))* r^n):=by ring
    _≤ C:=Z9 hC ((Z1 h₃
      (pow_nonneg hr.le n)).trans (smooth_weight hr hr' hh ht))
end Finite
end Weights
namespace Wedge
open Wall
variable {V:Type} [Z2 V] [Z38 ℝ V]
  {X:Type} [Z2 X] [Z7 ℝ X]
  {x y b c C r δ:ℝ} {u v:Sheet}
structure Slice (u:Sheet) (x y b:ℝ):Prop where
  fst:Z6 ℝ 2 (fun t↦u t y) x
  snd:Z6 ℝ 2 (u x) y
  lap:residual u x y= b
lemma Slice.sub (hu:Slice u x y b) (hv:Slice v x y c) :
    Slice (fun s t↦u s t- v s t) x y (b-c):=by
  refine ⟨hu.fst.sub hv.fst,hu.snd.sub hv.snd,?_⟩
  rw [← hu.lap,← hv.lap]
  unfold residual
  rw [second_sub hu.fst hv.fst,second_sub hu.snd hv.snd]
  ring
lemma Slice.regular (hu:Slice u x y b) (hb : |b| ≤ δ)
    (he:surface u =ᶠ[𝓝 (x,y)] surface v):Regular v x y δ:=by
  have h₁:(fun t↦u t y) =ᶠ[𝓝 x] (fun t↦v t y) :=
    he.comp_tendsto (show Z11 (fun t↦(t,y)) (𝓝 x) (𝓝 (x,y)) from
      tendsto_id.prodMk_nhds tendsto_const_nhds)
  have h₂:u x =ᶠ[𝓝 y] v x :=
    he.comp_tendsto (show Z11 (fun t↦(x,t)) (𝓝 y) (𝓝 (x,y)) from
      tendsto_const_nhds.prodMk_nhds tendsto_id)
  refine ⟨hu.fst.congr_of_eventuallyEq h₁.symm,hu.snd.congr_of_eventuallyEq h₂.symm,?_⟩
  unfold residual
  rw [← h₁.iteratedDeriv_eq,← h₂.iteratedDeriv_eq]
  rwa [← hu.lap] at hb
lemma flat_slice {f:ℝ × ℝ→ V→ℝ} {E g S T:V→ V} {m:V}
    (hs:Z6 ℝ 2 (Function.uncurry f) ((x,y),m))
    (he:E m=0) (hg:g m=0) (hS:S m=0) (hT:T m=0)
    (hf:normalForm E g S T f (x,y) m= b) :
    Slice (fun s t↦f (s,t) m) x y b:=by
  have hx:=(acc_formula hs ((1,0),0) 0).2
  have hy:=(acc_formula hs ((0,1),0) 0).2
  simp [Prod.mk_add_mk,Prod.smul_mk,smul_eq_mul,Function.uncurry] at hx hy
  simp only [iteratedDeriv_comp_const_add (f:=fun z↦f (z,y) m),add_zero] at hx
  simp only [iteratedDeriv_comp_const_add (f:=fun z↦f (x,z) m),add_zero] at hy
  refine ⟨hs.comp x (f:=fun s↦((s,y),m)) (by fun_prop),
    hs.comp y (f:=fun t↦((x,t),m)) (by fun_prop),?_⟩
  unfold residual
  rw [← hf]
  simp [normalForm,he,hg,hS,hT,diag2,show ((0:ℝ × ℝ),(0:V))=0 from rfl] at hx hy ⊢
  exact congrArg₂ (· + ·) hx hy
omit [Z7 ℝ X] in
lemma mix_slice {f:ℝ × ℝ→ X→ℝ} {a:X→ℝ} {m:X} {d:List X}
    (h:∀ z,‖z-m‖≤ reach d→ Slice (fun s t↦f (s,t) z) x y (a z)) :
    Slice (fun s t↦mix d (f (s,t)) m) x y (mix d a m):=by
  induction d generalizing m with
  | nil => exact h m (by simp [reach])
  | cons v d ih =>
    rw [mix_cons]
    exact (ih (m:=m+v) (fun z hz↦h _ (reach_shift (by simp) hz))).sub
      (ih (m:=m) (fun z hz↦h _ (reach_shift (by simp) hz)))
lemma Slice.move (h:Slice u x (b+y) c) :
    Slice (fun s t↦u s (b+t)) x y c:=by
  refine ⟨h.fst,h.snd.comp y (f:=fun t↦b+t) (by fun_prop),?_⟩
  simpa only [residual,iteratedDeriv_comp_const_add (f:=u x)] using h.lap
structure Panel {V:Type} [Z2 V] [Z38 ℝ V] (u:Sheet) (x y:ℝ) (a:X→ℝ) (m:X) (d:List X):Prop where
  chart:∃ (φ:X→ V) (f:ℝ × ℝ→ V→ℝ) (l:ℝ) (E g S T:V→ V),
    (∀ z,‖z-m‖≤ reach d →
      Z6 ℝ 2 (Function.uncurry f) ((x,l+y),φ z) ∧
      E (φ z)=0∧ g (φ z)=0∧ S (φ z)=0∧ T (φ z)=0 ∧
      normalForm E g S T f (x,l+y) (φ z)= a z) ∧
    (fun p:ℝ × ℝ↦mix d (f (p.1,l+p.2)∘φ) m) =ᶠ[𝓝 (x,y)] surface u
variable {m:X} {d:List X} {a:X→ℝ}
omit [Z7 ℝ X] in
lemma Panel.regular (h:Panel (V:=V) u x y a m d) (hb : |mix d a m| ≤ δ) :
    Regular u x y δ:=by
  obtain ⟨φ,f,l,E,g,S,T,hf,he⟩:=h.chart
  apply Slice.regular (u:=fun s t↦mix d (f (s,l+t)∘φ) m) _ hb he
  apply mix_slice (f:=fun p↦f (p.1,l+p.2)∘φ)
  intro z hz
  obtain ⟨hs,hE,hg,hS,hT,hb⟩:=hf z hz
  exact (flat_slice hs hE hg hS hT hb).move
omit [Z7 ℝ X] in
lemma Panel.tiny (h:Panel (V:=V) u x y a m d)
    (hb:∀ z,‖z-m‖≤ reach d → |a z| ≤ C) (hc:2^d.length* C≤δ) :
    Regular u x y δ :=
  h.regular ((Weights.mix_bound d hb).trans hc)
lemma Panel.smooth {R Λ τ:ℝ} (h:Panel (V:=V) u x y a m d)
    (hR:0< R) (hΛ:0≤Λ) (hr:0≤ r) (hC:0≤ C)
    (hr':R*(Λ*r)≤1) (hd:∀ z∈ d,‖z‖≤ r)
    (hb:∀ z,‖z-m‖≤ reach d→ Z6 ℝ d.length a z ∧
      ‖Z10 ℝ d.length a z‖≤ C* R^τ*Λ^d.length)
    (hδ:C* R^(τ-d.length)≤δ):Regular u x y δ:=by
  apply h.regular
  rw [← Real.norm_eq_abs]
  refine (mix_smooth hb).trans ?_
  calc
    _≤ C* R^τ*Λ^d.length* r^d.length :=
      Z0 (Weights.step_product hr hd) (by positivity)
    _= C* R^(τ-d.length)*(R*(Λ*r))^d.length:=by
      rw [Real.rpow_sub hR,Real.rpow_natCast,mul_pow,mul_pow]
      field_simp
    _≤ C* R^(τ-d.length) :=
      Z9 (by positivity) (pow_le_one₀ (by positivity) hr')
    _≤δ:=hδ
end Wedge
namespace Wedge
open Real
variable {ι:Type*} {G:Filter ι} {u:ι→ Sheet} {p q H C r δ d M ε:ℝ}
lemma compact_all {X:Type*} [TopologicalSpace X] {K:Set X} (hK:IsCompact K)
    {P:ι→ X→ Prop} (h:∀ z∈ K,∀ᶠ w in G ×ˢ 𝓝 z,P w.1 w.2) :
    ∀ᶠ i in G,∀ z∈ K,P i z:=by
  refine hK.induction_on (p:=fun S↦∀ᶠ i in G,∀ z∈ S,P i z) (by simp) ?_ ?_ ?_
  · intro s t hst ht
    exact ht.mono fun i hi z hz↦hi z (hst hz)
  · intro s t hs ht
    filter_upwards [hs,ht] with i h₁ h₂ z hz
    exact hz.elim (h₁ z) (h₂ z)
  · intro z hz
    obtain ⟨A,hA,B,hB,he⟩:=eventually_prod_iff.mp (h z hz)
    exact ⟨{x | B x},mem_nhdsWithin_of_mem_nhds hB,hA.mono fun i hi _ hx↦he hi hx⟩
abbrev rect (p q:ℝ):=Icc (-1:ℝ) 1 ×ˢ Icc p q
def Core (G:Filter ι) (u:ι→ Sheet) (z:ℝ × ℝ):Prop :=
  z.1∈ Ioo (-1) 1∧∀ δ:ℝ,0<δ →
    ∀ᶠ w in G ×ˢ 𝓝 z,Regular (u w.1) w.2.1 w.2.2 δ
def Edge (G:Filter ι) (u:ι→ Sheet) (z:ℝ × ℝ) (b:ℝ):Prop :=
  Z11 (fun w:ι × (ℝ × ℝ)↦surface (u w.1) w.2) (G ×ˢ 𝓝 z) (𝓝 b)
structure Film (G:Filter ι) (u:ι→ Sheet) (p q:ℝ)
    (P:ℝ × ℝ→ℝ→ Prop):Prop where
  cont:∀ᶠ i in G,Z29 (surface (u i)) (rect p q)
  point:∀ z∈ rect p q,Core G u z∨∃ b,Edge G u z b∧ P z b
variable {P:ℝ × ℝ→ℝ→ Prop} {z:ℝ × ℝ}
lemma Film.test (h:Film G u p q P) (hδ:0<δ)
    {Q:ι→ℝ × ℝ→ Prop}
    (hq:∀ z∈ rect p q,∀ b,Edge G u z b→ P z b →
      ∀ᶠ w in G ×ˢ 𝓝 z,Q w.1 w.2) :
    ∀ᶠ i in G,∀ z∈ rect p q,
      (z.1∈ Ioo (-1) 1∧ Regular (u i) z.1 z.2 δ)∨ Q i z:=by
  apply compact_all (isCompact_Icc.prod isCompact_Icc)
  intro z hz
  rcases h.point z hz with h | ⟨b,hb,hP⟩
  · have hx:Z11 (fun w:ι × (ℝ × ℝ)↦w.2.1) (G ×ˢ 𝓝 z) (𝓝 z.1) :=
      (tendsto_snd:Z11 Prod.snd (G ×ˢ 𝓝 z) (𝓝 z)).fst_nhds
    filter_upwards [hx.eventually (isOpen_Ioo.mem_nhds h.1),h.2 δ hδ] with w hw hw'
    exact Or.inl ⟨hw,hw'⟩
  · exact (hq _ hz b hb hP).mono fun w hw↦Or.inr hw
lemma Edge.small (h:Edge G u z 0) (hδ:0<δ) :
    ∀ᶠ w in G ×ˢ 𝓝 z,|surface (u w.1) w.2| ≤ δ:=by
  unfold Edge at h
  exact h.abs.eventually_le_const (by simpa using hδ)
lemma Film.zero (h:Film G u p q (fun _ b↦b=0)) (hδ:0<δ) :
    ∀ᶠ i in G,Piece (u i) p q δ:=by
  have ha:=h.test hδ (Q:=fun i z ↦ |surface (u i) z| ≤ δ)
    (fun _ _ _ hb he↦(he ▸ hb:Edge _ _ _ 0).small hδ)
  filter_upwards [h.cont,ha] with i hc hi
  refine ⟨hc,?_⟩
  intro x hx y hy hl
  exact (hi (x,y) ⟨hx,Ioo_subset_Icc_self hy⟩).resolve_right (not_le.mpr hl)
def CapAt (G:Filter ι) (u:ι→ Sheet) (z:ℝ × ℝ) (B:ℝ):Prop :=
  ∀ ε:ℝ,0<ε→∀ᶠ w in G ×ˢ 𝓝 z,|surface (u w.1) w.2| ≤ B+ε
lemma CapAt.uniform {K:Set (ℝ × ℝ)} (hK:IsCompact K) {B L:ℝ × ℝ→ℝ}
    (h:∀ z∈ K,CapAt G u z (B z)) (hl:Continuous L) (hb:∀ z∈ K,B z< L z) :
    ∀ᶠ i in G,∀ z∈ K,|surface (u i) z| ≤ L z:=by
  apply compact_all hK
  intro z hz
  have hg:Z11 (fun w:ι × (ℝ × ℝ)↦L w.2) (G ×ˢ 𝓝 z) (𝓝 (L z)) :=
    (hl.tendsto _).comp tendsto_snd
  have hd:=sub_pos.mpr (hb z hz)
  filter_upwards [h z hz _ (half_pos hd),
    hg.eventually_const_le (show B z+(L z-B z)/2< L z by linarith)] with w hw he
  exact hw.trans he
lemma Edge.cap {B:ℝ} (h:Edge G u z 0) (hB:0≤ B):CapAt G u z B :=
  fun _ he↦h.small (add_pos_of_nonneg_of_pos hB he)
lemma cap_exp (h:∀ z∈ rect p q,CapAt G u z (C*exp (r*z.2))) :
    ∀ᶠ i in G,∀ x∈ Icc (-1) 1,∀ y∈ Icc p q,|u i x y| ≤ (C+1)*exp (r*y):=by
  have ha:=CapAt.uniform (isCompact_Icc.prod isCompact_Icc) h
    (L:=fun z↦(C+1)*exp (r*z.2)) (by fun_prop)
    (fun z _↦mul_lt_mul_of_pos_right (lt_add_one _) (exp_pos _))
  exact ha.mono fun i hi x hx y hy↦hi (x,y) ⟨hx,hy⟩
lemma cap_line (h:∀ x∈ Icc (-1) 1,CapAt G u (x,p) C) (hδ:0<δ) :
    ∀ᶠ i in G,∀ x∈ Icc (-1) 1,|u i x p| ≤ C+δ:=by
  have hh:∀ z∈ rect p p,CapAt G u z C:=by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have he:y= p:=le_antisymm hy.2 hy.1
    subst y
    exact h x hx
  have ha:=CapAt.uniform (isCompact_Icc.prod isCompact_Icc) hh
    (L:=fun _↦C+δ) continuous_const (fun _ _↦lt_add_of_pos_right _ hδ)
  exact ha.mono fun i hi x hx↦hi (x,p) ⟨hx,le_rfl,le_rfl⟩
lemma near_cos (hz : |z.1| = 1) (hδ:0<δ) :
    ∀ᶠ w in G ×ˢ 𝓝 z,|cos (π/2*w.2.1)| ≤ δ:=by
  have hx:Z11 (fun w:ι × (ℝ × ℝ)↦w.2.1) (G ×ˢ 𝓝 z) (𝓝 z.1) :=
    (tendsto_snd:Z11 Prod.snd (G ×ˢ 𝓝 z) (𝓝 z)).fst_nhds
  refine ((Real.continuous_cos.tendsto _).comp (hx.const_mul (π/2))).abs.eventually_le_const ?_
  rcases eq_or_eq_neg_of_abs_eq (by simpa using hz : |z.1| = |(1:ℝ)|) with h|h <;>
    simpa [h] using hδ
def Sides (z:ℝ × ℝ) (b:ℝ):Prop:=b=0 ∧ |z.1| = 1
lemma Film.full (h:Film G u (-H) H Sides) (hδ:0<δ)
    (hg:∀ z∈ rect (-H) H,CapAt G u z (C*exp (r*z.2))) :
    ∀ᶠ i in G,Box (u i) (π/2) H (C+1) r δ:=by
  have ha:=h.test hδ (Q:=fun i z ↦ |surface (u i) z| ≤ δ ∧ |cos (π/2*z.1)| ≤ δ)
    (by
      rintro z _ b hb ⟨rfl,hz⟩
      exact (hb.small hδ).and (near_cos hz hδ))
  filter_upwards [h.cont,ha,cap_exp hg] with i hc hi he
  refine ⟨hc,fun x hx y hy↦he x hx y (abs_le.mp hy),?_⟩
  exact fun x hx y hy↦hi (x,y) ⟨hx,abs_le.mp hy.le⟩
def Flare (d M:ℝ) (z:ℝ × ℝ) (b:ℝ):Prop :=
  0≤ b∧(z.2≤0 → |z.1| = 1)∧(|z.2| ≤ d→ z.1 = -1∨ M< b)
lemma Flare.light {b:ℝ} (h:Flare d M z b) (hu:Edge G u z b) (hδ:0<δ) :
    ∀ᶠ w in G ×ˢ 𝓝 z,-δ≤ surface (u w.1) w.2 ∧
      (w.2.2≤0 → |cos (π/2*w.2.1)| ≤ δ) ∧
      (|w.2.2| ≤ d→ w.2.1 ≤ -1+δ∨ M≤ surface (u w.1) w.2):=by
  have ht:Z11 Prod.snd (G ×ˢ 𝓝 z) (𝓝 z):=tendsto_snd
  unfold Edge at hu
  refine (hu.eventually_const_le ((neg_neg_of_pos hδ).trans_le h.1)).and
    (Filter.Eventually.and ?_ ?_)
  · by_cases hy:z.2≤0
    · exact (near_cos (G:=G) (h.2.1 hy) hδ).mono fun _ hw _↦hw
    · exact (ht.snd_nhds.eventually (lt_mem_nhds (not_le.mp hy))).mono
        fun _ hw he↦(not_lt.mpr he hw).elim
  · by_cases hy : |z.2| ≤ d
    · rcases h.2.2 hy with hx | hb
      · exact (ht.fst_nhds.eventually_le_const (show z.1 < -1+δ by linarith)).mono
          fun _ hw _↦Or.inl hw
      · exact (hu.eventually_const_le hb).mono fun _ hw _↦Or.inr hw
    · exact (ht.snd_nhds.abs.eventually (lt_mem_nhds (not_le.mp hy))).mono
        fun _ hw he↦(not_lt.mpr he hw).elim
lemma Film.lit (h:Film G u (-H) q (Flare d M)) (hδ:0<δ)
    (hg:∀ z∈ rect (-H) 0,CapAt G u z (C*exp (r*z.2)))
    (ht:∀ x∈ Icc (-1) 1,Edge G u (x,q) 0) :
    ∀ᶠ i in G,Lit (u i) (π/2) H q (C+1) r δ d M:=by
  have ha:=h.test hδ (Q:=fun i z ↦ -δ≤ surface (u i) z ∧
      (z.2≤0 → |cos (π/2*z.1)| ≤ δ) ∧
      (|z.2| ≤ d→ z.1 ≤ -1+δ∨ M≤ surface (u i) z))
    (fun _ _ _ hb hf↦hf.light hb hδ)
  have hs:=cap_line (fun x hx↦(ht x hx).cap (le_refl 0)) hδ
  filter_upwards [h.cont,ha,cap_exp hg,hs] with i hc hi he hb
  refine ⟨hc,?_,he,fun x hx y hy↦hi (x,y) ⟨hx,Ioo_subset_Icc_self hy⟩⟩
  intro x hx
  simpa using (abs_le.mp (hb x hx)).1
def Peak (G:Filter ι) (u:ι→ Sheet) (ε:ℝ):Prop :=
  ∃ᶠ i in G,∃ x∈ Icc (-1) 1,ε ≤ |u i x 0|
lemma quiet (hε:0<ε) (hr:0≤ r) (hr':r<π/2) (C:ℝ) :
    ∀ᶠ H in atTop,∀ u:ι→ Sheet,
      Film G u (-H) H (fun _ b↦b=0) →
      (∀ x∈ Icc (-1) 1,∀ y,|y| = H→ CapAt G u (x,y) (C*exp (r*H))) →
      ¬ Peak G u ε:=by
  filter_upwards [subcritical hr hr' hε (C+1),eventually_gt_atTop (0:ℝ)] with H hh hH
  intro u hu hb hp
  obtain ⟨δ,h,hd⟩:=(hh.and self_mem_nhdsWithin).exists
  have hl:=cap_line (fun x hx↦hb x hx (-H) (by simp [Z23 hH])) (exp_pos (r*H))
  have ht:=cap_line (fun x hx↦hb x hx H (Z23 hH)) (exp_pos (r*H))
  obtain ⟨i,⟨x,hx,he⟩,hi,hl',ht'⟩:=(hp.and_eventually
    ((hu.zero hd).and (hl.and ht))).exists
  apply he.not_gt
  refine h _ hi ?_ x hx
  intro z hz y hy
  rw [add_mul,one_mul]
  rcases le_total 0 y with hy'|hy'
  · rw [Z20 hy'] at hy
    rw [hy]
    exact ht' z hz
  · rw [abs_of_nonpos hy'] at hy
    rw [show y = -H by linarith]
    exact hl' z hz
lemma escape (hε:0<ε) (hr:0< r) (C q:ℝ) (hq:0≤ q) :
    ∀ᶠ H in atTop,∀ u:ι→ Sheet,
      Film G u (-H) q (fun _ b↦b=0) →
      (∀ x∈ Icc (-1) 1,CapAt G u (x,-H) (C*exp (r*(-H)))) →
      (∀ x∈ Icc (-1) 1,Edge G u (x,q) 0) → ¬ Peak G u ε:=by
  have he:0<ε/6:=by positivity
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (exponentialDecay C r hr).eventually_le_const he] with H hH hh
  intro u hu hb ht hp
  have hl:=cap_line hb he
  have ht':=cap_line (fun x hx↦(ht x hx).cap (le_refl 0)) he
  obtain ⟨i,⟨x,hx,hi⟩,hf,hl',ht''⟩:=(hp.and_eventually
    ((hu.zero (show 0<ε/3 by positivity)).and (hl.and ht'))).exists
  have hbound:∀ z∈ Icc (-1) 1,∀ y,y = -H∨ y= q → |u i z y| ≤ ε/3:=by
    intro z hz y hy
    rcases hy with rfl|rfl
    · have hd:=hl' z hz
      rw [mul_neg,← neg_mul] at hd
      linarith
    · linarith [ht'' z hz]
  linarith [hf.ends (by positivity) hbound x hx 0 ⟨by linarith,hq⟩]
lemma complete_strip (hε:0<ε) (hC:0≤ C) (hr:π/2< r) (hr':r<1.05*(π/2)) :
    ∀ᶠ H in atTop,∀ u:ι→ Sheet,Film G u (-H) H Sides →
      (∀ z∈ rect (-H) H,CapAt G u z (C*exp (r*z.2))) → ¬ Peak G u ε:=by
  filter_upwards [rigid rfl (show 0≤ C+1 by positivity) hr hr' hε] with H hh
  intro u hu hb hp
  obtain ⟨δ,h,hd⟩:=(hh.and self_mem_nhdsWithin).exists
  obtain ⟨i,⟨x,hx,he⟩,hi⟩:=(hp.and_eventually (hu.full hd hb)).exists
  exact he.not_gt (h _ hi _ hx)
lemma no_flare [G.NeBot] (hr:π/2< r) (hd:0< d) (hm:0< M) (C:ℝ) :
    ∀ᶠ H in atTop,∀ q,d< q→∀ u:ι→ Sheet,
      Film G u (-H) q (Flare d M) →
      (∀ z∈ rect (-H) 0,CapAt G u z (C*exp (r*z.2))) →
      (∀ x∈ Icc (-1) 1,Edge G u (x,q) 0)→ False:=by
  filter_upwards [dark rfl hr hd hm (C+1)] with H hh
  intro q hq u hu hb ht
  obtain ⟨δ,h,he⟩:=(hh.and self_mem_nhdsWithin).exists
  obtain ⟨i,hi⟩:=(hu.lit he hb ht).exists
  exact h _ hq _ hi
end Wedge
namespace Wedge
open Wall Weights
variable {X Y:Type} [Z2 X] [Z7 ℝ X]
  [Z2 Y] [Z7 ℝ Y]
  {N:Type} [DecidableEq N] [Fintype N] {I:Type*} {G:Filter I}
  {r:I→ℝ} {m:I→ X} {d:I→ N→ X} {φ:I→ X→ Y} {v:I→ Y→ℝ}
  {B C τ γ α:ℝ} {j:ℕ} {q:ℕ→ℝ}
noncomputable def across (φ:X→ Y) (v:Y→ℝ) (m:X) (d:N→ X) :=
  mix (Finset.univ.toList.map d) (v∘φ) m
noncomputable def linear (φ:X→ Y) (v:Y→ℝ) (m:X) (d:N→ X) :=
  mix (Finset.univ.toList.map (fun k↦Z3 ℝ φ m (d k))) v (φ m)
lemma across_error (hg:Grades (Fintype.card N) j q τ γ α)
    (hr:Z11 r G (𝓝[>] 0)) (hB:1≤ B) (hC:0≤ C)
    (hφ:∀ᶠ i in G,Chart (φ i) (m i) (Fintype.card N) (r i) B ∧
      (∀ k,‖d i k‖≤ r i))
    (hv:∀ᶠ i in G,∃ R,0≤ R∧ R*r i≤1 ∧
      Osc (v i) (Z13 (φ i (m i)) (room (Fintype.card N) B (r i))) j (r i) R τ C q) :
    Z11 (fun i↦across (φ i) (v i) (m i) (d i)- linear (φ i) (v i) (m i) (d i))
      G (𝓝 0):=by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [hφ,hv,hr.eventually (transfer_small (X:=X) (Y:=Y) hg hB hC hε)]
    with i hi hi' he
  obtain ⟨R,hR,hR',ho⟩:=hi'
  rw [dist_zero_right]
  exact he hi.1 hR hR' ho hi.2 (fun _ hy↦mem_closedBall.mpr (by rwa [Z5]))
variable {V:Type} [Z2 V] [Z38 ℝ V]
  {m₀:I→ V} {d₁:I→ N→ V} {f:I→ℝ × ℝ→ V→ℝ} {y:I→ℝ × ℝ}
  {z l:ℝ × ℝ} {U M K c p D:ℝ}
omit [DecidableEq N] in
lemma tube_osc (h:Tube G f r y m₀ d₁ z l U M C K c τ j q) (hU:0< U) (hB:1≤ B) :
    ∃ A,0≤ A∧∀ᶠ i in G,∃ R,0≤ R∧ R*r i≤1 ∧
      Osc (f i (y i)) (Z13 (m₀ i) (room (Fintype.card N) B (r i))) j (r i) R τ A q:=by
  have hB':0< B:=zero_lt_one.trans_le hB
  obtain ⟨A,J,K₀,lo,_,_,hK₀,_,hc⟩:=h.charts (room (Fintype.card N) B 1)
    (by unfold room; positivity) 1 one_pos
  refine ⟨K₀,hK₀,?_⟩
  filter_upwards [hc,h.scale.eventually self_mem_nhdsWithin,
    h.horizontal.eventually (Metric.ball_mem_nhds z hU)] with i hi hr hy
  obtain ⟨R,Λ,hcyl⟩:=hi
  have hR:=zero_le_one.trans hcyl.scale.1
  refine ⟨R,hR,le_trans (Z0
    (Z22 (le_of_lt hr) hcyl.scale.2.1) hR) hcyl.scale.2.2,?_⟩
  have hy':‖y i-z‖≤ U:=by rw [← Z5]; exact (mem_ball.mp hy).le
  simpa only [room,mul_one,Z14] using hcyl.osc _ hy'
lemma tube_zero [Nontrivial V] [Z30 ℝ V] {ψ:I→ X→ V}
    (h:Tube G f r y m₀ d₁ z l U M C K c τ j q)
    (hg:Grades (Fintype.card N) j q τ γ α)
    (hU:0< U) (hB:1≤ B) (hM:0< M) (hc:0≤ c)
    (hp:p< Fintype.card N)
    (hbig:∀ n:ℕ,0< n→∀ᶠ i in G,
      |mix (Finset.univ.toList.map (fun k↦n•(r i• d₁ i k))) (f i (y i)) (m₀ i)|
        ≤ D*(n:ℝ)^p)
    (hψ:∀ᶠ i in G,Chart (ψ i) (m i) (Fintype.card N) (r i) B∧(∀ k,‖d i k‖≤ r i))
    (ht:∀ᶠ i in G,ψ i (m i)= m₀ i ∧
      ∀ k,Z3 ℝ (ψ i) (m i) (d i k)= r i• d₁ i k) :
    Z11 (fun i↦across (ψ i) (f i (y i)) (m i) (d i)) G (𝓝 0):=by
  have hK:=zero_lt_one.trans_le h.large
  have hs:=h.near.zero hg hU (by norm_num) hM h.source (by positivity) hc hp h.steps hbig
  obtain ⟨A,hA,ho⟩:=tube_osc h hU hB
  have he:=across_error (v:=fun i↦f i (y i)) hg h.scale hB hA hψ (by
    filter_upwards [ho,ht] with i hi ht'
    rw [ht'.1]
    exact hi)
  rw [← zero_add (0:ℝ)]
  apply (he.add hs).congr'
  filter_upwards [ht] with i hi
  simp [linear,hi.1,hi.2]
variable {ι:Type*} {F:Filter ι} {u:ι→ Sheet} {b:ℝ}
lemma Edge.add_zero {a v:ι × (ℝ × ℝ)→ℝ}
    (ha:Z11 a (F ×ˢ 𝓝 z) (𝓝 b)) (hv:Z11 v (F ×ˢ 𝓝 z) (𝓝 0))
    (he:∀ᶠ w in F ×ˢ 𝓝 z,a w+ v w= surface (u w.1) w.2):Edge F u z b:=by
  unfold Edge
  simpa using ((ha.add hv).congr' he)
lemma CapAt.of_error {a v:ι × (ℝ × ℝ)→ℝ}
    (he:Z11 (fun w↦surface (u w.1) w.2-(a w+ v w)) (F ×ˢ 𝓝 z) (𝓝 0))
    (ha:∀ δ:ℝ,0<δ→∀ᶠ w in F ×ˢ 𝓝 z,|a w| ≤ b+δ)
    (hv:∀ δ:ℝ,0<δ→∀ᶠ w in F ×ˢ 𝓝 z,|v w| ≤ C+δ) :
    CapAt F u z (b+C):=by
  intro ε hε
  have h:0<ε/3:=by positivity
  filter_upwards [he.abs.eventually_le_const (by simpa using h : |(0:ℝ)| < ε/3),
    ha _ h,hv _ h] with w hw hw' hw''
  linarith [abs_add_le (a w) (v w),abs_sub_abs_le_abs_sub (surface (u w.1) w.2) (a w+ v w)]
omit [DecidableEq N] in
lemma CapAt.linear {m:ι × (ℝ × ℝ)→ X} {d:ι × (ℝ × ℝ)→ N→ X}
    {v:ι × (ℝ × ℝ)→ Y→ℝ} {φ:ι × (ℝ × ℝ)→ X→ Y}
    {a:ι × (ℝ × ℝ)→ℝ}
    (he:Z11 (fun i↦across (φ i) (v i) (m i) (d i) -
      Wedge.linear (φ i) (v i) (m i) (d i)) (F ×ˢ 𝓝 z) (𝓝 0))
    (hu:∀ᶠ w in F ×ˢ 𝓝 z,a w+ across (φ w) (v w) (m w) (d w)= surface (u w.1) w.2)
    (ha:∀ δ:ℝ,0<δ→∀ᶠ w in F ×ˢ 𝓝 z,|a w| ≤ b+δ)
    (hv:∀ δ:ℝ,0<δ→∀ᶠ w in F ×ˢ 𝓝 z,
      |Wedge.linear (φ w) (v w) (m w) (d w)| ≤ C+δ):CapAt F u z (b+C):=by
  refine CapAt.of_error (he.congr' ?_) ha hv
  filter_upwards [hu] with w hw
  rw [← hw]
  ring
end Wedge
namespace Saddle
variable {F G:Plane→ Plane} {R h K c:ℝ} {p q:Plane} {E D:Bundle}
    {u v σ τ:Plane→ℝ} {n:ℕ}
noncomputable def energy (p:Plane) := |p.2| - |p.1|
lemma energy_bound (p:Plane) : |energy p| ≤ ‖p‖:=by
  obtain ⟨hp,hq⟩:=(bounds p ‖p‖).mp le_rfl
  unfold energy
  exact abs_le.mpr ⟨by linarith [abs_nonneg p.2],by linarith [abs_nonneg p.1]⟩
lemma Model.advance (a:Model F R h) (hp:‖p‖≤ R) :
    0.8*h*‖p‖≤ energy (F p)- energy p:=by
  have hs:=a.first hp a.zero.mem
  have ht:=a.second hp a.zero.mem
  rw [a.origin,Prod.fst_zero,dist_zero_right,dist_zero_right,dist_zero_right,
    Real.norm_eq_abs,Real.norm_eq_abs] at hs
  rw [a.origin,Prod.snd_zero,dist_zero_right,dist_zero_right,dist_zero_right,
    Real.norm_eq_abs,Real.norm_eq_abs] at ht
  have hu:‖p‖ ≤ |p.1| + |p.2| := (bounds p _).mpr
    ⟨Z32 (abs_nonneg _),Z41 (abs_nonneg _)⟩
  unfold energy
  linarith only [hs,ht,Z0 hu a.step.le]
def Segment (F:Plane→ Plane) (R:ℝ) (p:Plane) (n:ℕ) :=
  ∀ i≤ n,‖F^[i] p‖≤ R
lemma Segment.short (a:Segment F R p (n+1)):Segment F R p n :=
  fun i hi↦a i (by omega)
lemma Segment.last (a:Segment F R p (n+1)):‖F (F^[n] p)‖≤ R:=by
  rw [← Function.iterate_succ_apply' F]
  exact a _ le_rfl
lemma Model.total_bound (a:Model F R h) (hk:0≤ K) (hb:Segment F R p n)
    (hs:∀ x,‖x‖≤ R→‖F x‖≤ R → |σ x-σ 0| ≤ 2*h*K*‖x‖) :
    |total F σ p n- n*σ 0| ≤ 5*K*R:=by
  have aux : |total F σ p n- n*σ 0| ≤ 2.5*K*(energy (F^[n] p)- energy p):=by
    induction n with
    | zero => simp [total]
    | succ n ih =>
      have hp:=hb.short n le_rfl
      have he:=hs _ hp hb.last
      rw [Function.iterate_succ_apply',show total F σ p (n+1)= total F σ p n+σ (F^[n] p)
        from Finset.sum_range_succ _ _,Nat.cast_succ,add_mul,one_mul,add_sub_add_comm]
      refine (abs_add_le _ _).trans ((add_le_add (ih hb.short) he).trans ?_)
      linarith only [Z0 (a.advance hp) hk]
  apply aux.trans
  have ht:=(abs_le.mp ((energy_bound _).trans (hb n le_rfl))).2
  have hu:=(abs_le.mp ((energy_bound p).trans (hb 0 (Nat.zero_le _)))).1
  linarith only [Z0 ht hk,Z0 hu hk]
lemma Field.shift_rate (a:Model F R h) (d:LinearData D R h K) (e:Field F D R K u)
    (hp:‖p‖≤ R) (hq:‖F p‖≤ R) :
    |ret F D u p- ret F D u 0| ≤ 2*h*K*‖p‖:=by
  have hn:=a.lip hp a.zero.mem
  rw [a.origin,dist_zero_right,dist_zero_right] at hn
  have hm:‖F p‖≤4/3*‖p‖:=hn.trans
    (Z1 (by linarith [a.small]) (Z8 _))
  have ht:=d.variation e hq a.zero.mem
  rw [dist_zero_right] at ht
  simp only [ret,a.origin,neg_sub_neg,abs_sub_comm (rate D u 0)]
  have hh:=a.step
  have hk:=d.bound
  exact ht.trans (by linarith only [Z0 hm (by positivity:0≤1.5*h*K)])
lemma Field.other_rate (d:LinearData (flipLin E) R h K)
    (e:Field (flipBase G) (flipLin E) R K v) (hp:‖p‖≤ R) :
    |(rate (flipLin E) v∘ Prod.swap) p-(rate (flipLin E) v∘ Prod.swap) 0| ≤
      2*h*K*‖p‖:=by
  have hz:‖(0:Plane)‖≤ R:=(Z8 _).trans hp |>.trans' (norm_zero.le)
  have ht:=d.variation e (p:=p.swap) (by rwa [flip_norm]) hz
  rw [dist_zero_right,flip_norm] at ht
  have hh:=d.step
  have hk:=d.bound
  exact ht.trans (by gcongr; norm_num)
structure Tracks (F:Plane→ Plane) (E:Bundle) (R h K c:ℝ)
    (u v:Plane→ℝ):Prop where
  model:Model F R h
  nonneg:0≤ K
  pos:0< c
  first:∀ p,|u p| ≤ 1/4
  second:∀ p,|v p| ≤ 1/4
  walk:∀ p n,Segment F R p n→∃ s t:ℝ,
    along F E p n (ray u p)= Real.exp s• ray u (F^[n] p) ∧
    along F E p n (other v p)= Real.exp t• other v (F^[n] p) ∧
    |s+ n*c| ≤ 5*K*R ∧ |t- n*c| ≤ 5*K*R
lemma Paired.tracks (a:Paired F E R h K c u v σ τ)
    (hs:∀ x,‖x‖≤ R→‖F x‖≤ R → |σ x-σ 0| ≤ 2*h*K*‖x‖)
    (ht:∀ x,‖x‖≤ R → |τ x-τ 0| ≤ 2*h*K*‖x‖) :
    Tracks F E R h K c u v:=by
  refine ⟨a.model,a.nonneg,a.pos,a.first,a.second,?_⟩
  intro p n hn
  refine ⟨_,_,a.slow.iterate hn,a.fast.iterate hn,?_,?_⟩
  · simpa only [a.atSlow,mul_neg,sub_neg_eq_add] using
      a.model.total_bound a.nonneg hn hs
  · simpa only [a.atFast] using a.model.total_bound a.nonneg hn (fun x hx _↦ht x hx)
lemma Return.tracks (a:Return F G E D R h K) (eu:Field F D R K u)
    (ev:Field (flipBase G) (flipLin E) R K v) :
    let c:=rate D u 0
    Tracks F E R h K c u (v∘ Prod.swap) ∧
    Tracks (flipBase G) (flipLin D) R h K c v (u∘ Prod.swap):=by
  obtain ⟨f,g⟩:=a.fields eu ev
  exact ⟨f.tracks (fun _↦eu.shift_rate a.left a.pull) (fun _↦ev.other_rate a.push),
    g.tracks (fun _↦ev.shift_rate a.right a.push)
      (fun _↦Field.other_rate (G:=flipBase F) (E:=flipLin D) a.pull eu)⟩
structure Stretch (A:Plane →L[ℝ] Plane) (u v:Plane→ℝ)
    (p q:Plane) (B z:ℝ):Prop where
  pos:0≤ B
  first:∀ x,|u x| ≤ 1/4
  second:∀ x,|v x| ≤ 1/4
  eqs:∃ s t:ℝ,A (ray u p)= Real.exp s• ray u q ∧
    A (other v p)= Real.exp t• other v q ∧ |s-z| ≤ B ∧ |t+z| ≤ B
lemma Tracks.stretch (a:Tracks F E R h K c u v) (hb:Segment F R p n) :
    Stretch (along F E p n) u v p (F^[n] p) (5*K*R) (-(n*c)):=by
  have hr:=a.model.radius
  have hk:=a.nonneg
  refine ⟨by positivity,a.first,a.second,?_⟩
  simpa only [sub_neg_eq_add,← sub_eq_add_neg] using a.walk _ _ hb
lemma flip_along (F:Plane→ Plane) (E:Bundle) (p x:Plane) (n:ℕ) :
    along (flipBase F) (flipLin E) p.swap n x.swap=(along F E p n x).swap:=by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [along,ContinuousLinearMap.comp_apply,ih,flip_apply,flip_iter]
    rfl
lemma Tracks.reverse (a:Tracks (flipBase G) (flipLin D) R h K c v (u∘ Prod.swap))
    (hb:Segment G R p n) :
    Stretch (along G D p n) u (v∘ Prod.swap) p (G^[n] p) (5*K*R) (n*c):=by
  have hr:=a.model.radius
  have hk:=a.nonneg
  refine ⟨by positivity,fun x↦a.second x.swap,fun x↦a.first x.swap,?_⟩
  obtain ⟨s,t,hs,ht,hs',ht'⟩:=a.walk p.swap n (fun i hi↦by
    rw [flip_iter,flip_norm]; exact hb i hi)
  rw [flip_iter] at hs ht
  change along (flipBase G) (flipLin D) _ _ (other (v∘ Prod.swap) p).swap= _ at hs
  change along (flipBase G) (flipLin D) _ _ (ray u p).swap= _ at ht
  rw [flip_along] at hs ht
  exact ⟨t,s,congrArg Prod.swap ht,congrArg Prod.swap hs,ht',hs'⟩
variable {A:Plane →L[ℝ] Plane} {B z:ℝ}
lemma Stretch.norm (a:Stretch A u v p q B z) (x:Plane) :
    ‖A x‖≤ Real.exp (3+B+|z|)*‖x‖:=by
  obtain ⟨s,t,hs,ht,hu,hv⟩:=a.eqs
  have hs':=Real.exp_le_exp.mpr
    (show s≤ B+|z| by linarith [(abs_le.mp hu).2,le_abs_self z])
  have ht':=Real.exp_le_exp.mpr
    (show t≤ B+|z| by linarith [(abs_le.mp hv).2,neg_le_abs z])
  obtain ⟨b,d,hb,hd,hx⟩:=resolve (a.first p) (a.second p) x
  change x= b• ray u p+ d• other v p at hx
  have hr:‖ray u q‖=1:=vec_unit (a.first _)
  have ho:‖other v q‖=1 :=
    (flip_norm ((1:ℝ),v q)).trans (vec_unit (a.second _))
  nth_rw 1 [hx]
  rw [map_add,map_smul,map_smul,hs,ht]
  refine (norm_add_le _ _).trans ?_
  simp only [Z36,hr,ho,Real.norm_eq_abs,Real.abs_exp,mul_one]
  have he:4≤ Real.exp 3:=by linarith [Real.add_one_le_exp 3]
  calc
    _≤(2*‖x‖)*Real.exp (B+|z|)+(2*‖x‖)*Real.exp (B+|z|):=by gcongr
    _=4* Real.exp (B+|z|)*‖x‖:=by ring
    _≤ Real.exp 3* Real.exp (B+|z|)*‖x‖:=by gcongr
    _= _:=by rw [← Real.exp_add,add_assoc]
end Saddle
namespace Weights
open Saddle Real
variable {u v:Plane→ℝ} {p q:Plane} {A:Plane →L[ℝ] Plane}
    {B z R r t a b:ℝ}
lemma carry_scale (hr:0< r) (hR:0< R) (s:ℝ) :
    R^t= exp (t*s)*(R*r/(exp s*r))^t:=by
  rw [mul_div_mul_right _ _ hr.ne',Real.div_rpow hR.le (exp_pos _).le,
    ← Real.exp_mul,mul_comm s t,mul_div_cancel₀ _ (exp_pos _).ne']
lemma carry_ordinary (h:Stretch A u v p q B z)
    {d:List Plane} (hd:∀ y∈ d,‖y‖≤ r) :
    ∀ y∈ d.map A,‖y‖≤ exp (3+B+|z|)*r:=by
  intro y hy
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hy
  exact (h.norm x).trans (Z0 (hd x hx) (exp_pos _).le)
lemma carry_one (h:Stretch A u v p q B z)
    {d:List ℝ} (hd:∀ y∈ d,|y| ≤ r) :
    ∃ l:List ℝ,(d.map (· • ray u p)).map A= l.map (· • ray u q) ∧
      l.length= d.length∧∀ y∈ l,|y| ≤ exp (B+z)*r:=by
  obtain ⟨s,t,hs,_,hs',_⟩:=h.eqs
  refine ⟨d.map (fun x↦x* exp s),?_,List.length_map _,?_⟩
  · simp only [List.map_map]
    apply List.map_congr_left
    intro x _
    simp [hs,smul_smul]
  intro y hy
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hy
  rw [abs_mul,Real.abs_exp,mul_comm]
  have hx':=hd x hx
  have hm:s≤ B+z:=by linarith [(abs_le.mp hs').2]
  gcongr
lemma carry_two (h:Stretch A u v p q B z) (hr:0< r) (hR:0< R)
    {d:List Plane} (hd:∀ y∈ d,‖y‖≤ r)
    (ha:0 < |a|) (hb:0 < |b|) (ha' : |a| ≤ r) (hb' : |b| ≤ r) (t:ℝ) :
    let U:=3+B+|z|
    let δ:=exp U*r
    ∃ a' b':ℝ,((b• other v p)::(a• ray u p)::d).map A =
        (b'• other v q)::(a'• ray u q)::(d.map A) ∧
      (∀ y∈ d.map A,‖y‖≤δ)∧0 < |a'| ∧ 0 < |b'| ∧ |a'| ≤ δ ∧ |b'| ≤ δ ∧
      weight t R (|a|/r) (|b|/r)≤ exp ((t-0.02)*U+0.02*B) *
        weight t (R*r/δ) (|a'|/δ) (|b'|/δ):=by
  intro U δ
  obtain ⟨s,w,hs,hw,hs',hw'⟩:=h.eqs
  have hx:s≤ U:=by unfold U; linarith [(abs_le.mp hs').2,le_abs_self z]
  have hy:w≤ U:=by unfold U; linarith [(abs_le.mp hw').2,neg_le_abs z]
  refine ⟨a*exp s,b*exp w,by simp only [List.map_cons,map_smul,hs,hw,smul_smul],
    carry_ordinary h hd,?_,?_,?_,?_,?_⟩
  · rw [abs_mul,Real.abs_exp]; positivity
  · rw [abs_mul,Real.abs_exp]; positivity
  · unfold δ
    rw [abs_mul,Real.abs_exp,mul_comm]
    gcongr
  · unfold δ
    rw [abs_mul,Real.abs_exp,mul_comm]
    gcongr
  have hsw:s+w≤2*B:=by linarith [(abs_le.mp hs').2,(abs_le.mp hw').2]
  have hw'':=weight_transport (t:=t) (u:=U) hR (div_pos ha hr) (div_pos hb hr) hsw
  rw [show 0.01*(2*B)=0.02*B by ring] at hw''
  refine hw''.trans_eq ?_
  unfold δ
  rw [abs_mul,abs_mul,Real.abs_exp,Real.abs_exp,mul_div_mul_right _ _ hr.ne']
  congr 2 <;> ring
end Weights
namespace Saddle
variable {F G:Plane→ Plane} {R h K c:ℝ} {p:Plane} {E D:Bundle}
    {u v:Plane→ℝ} {n:ℕ}
lemma Return.pullback (a:Return F G E D R h K) (hp:Stays F R p)
    (hb:Segment G R p n):Stays F R (G^[n] p):=by
  have ho:F^[n] (G^[n] p)= p:=by simpa using a.inside hb n le_rfl
  intro k
  rcases le_total k n with hk|hk
  · rw [a.inside hb k hk]
    exact hb _ (by omega)
  rw [show k= k-n+n by omega,Function.iterate_add_apply,ho]
  exact hp _
lemma Return.centre (a:Return F G E D R h K) (hp:Stays F R p)
    (hb:Segment G R p n) {k:ℕ} (hk:k≤ n) :
    ‖G^[k] p‖≤(1-h/2)^(n-k)* R:=by
  have ht:=a.left.geometric (a.pullback hp hb) (n-k)
  rw [a.inside hb _ (by omega),Nat.sub_sub_self hk] at ht
  have hu:0≤1-h/2:=by linarith [a.left.small]
  exact ht.trans (Z0 (hb n le_rfl) (by positivity))
lemma Model.stable (a:Model F R h) (hp:Stays F R p) (k:ℕ):‖F^[k] p‖≤‖p‖:=by
  refine (a.geometric hp k).trans (Z19 (Z8 _) ?_)
  exact pow_le_one₀ (by linarith [a.small]) (by linarith [a.step])
lemma length_limit (R:ℝ) {d:ℝ} (hd:0< d) (hh:0< h) (hh':h≤1/10) :
    ∃ m:ℕ,∀ n:ℕ,m≤ n→(1-h/2)^n* R< d:=by
  have ht:=tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0≤1-h/2 by linarith) (by linarith)
  have hv:Z11 (fun n:ℕ↦(1-h/2)^n*R) atTop (𝓝 0):=by
    simpa only [zero_mul] using ht.mul_const R
  exact eventually_atTop.1 (hv.eventually (gt_mem_nhds hd))
lemma Return.central (a:Return F G E D R h K) (hp:Stays F R p) {d:ℝ} {m L:ℕ}
    (hm:∀ j:ℕ,m≤ j→(1-h/2)^j*R< d) (hb:Segment G R p (m+L)) :
    (∀ k,‖F^[k] p‖< d)∧(∀ k≤ L,‖G^[k] p‖< d):=by
  have aux:∀ k≤ L,‖G^[k] p‖< d :=
    fun k hk↦(a.centre hp hb (k:=k) (by omega)).trans_lt (hm _ (by omega))
  exact ⟨fun k↦(a.left.stable hp k).trans_lt (aux 0 (Nat.zero_le _)),aux⟩
lemma Site.exit {d:ℝ} (b:Site F R h d p) (a:Return F G E D R h K)
    (hn:(1-h/2)^n*R< d) : ¬ Segment G R p n:=by
  intro hb
  have hp:=a.centre b.bounded hb (Nat.zero_le _)
  rw [Nat.sub_zero,Function.iterate_zero_apply] at hp
  exact hn.not_ge (b.lower.trans hp)
end Saddle
namespace Saddle
open Wall
variable {X:Type*} [Z2 X]
lemma isolate (p x:X) (f:X→ℝ) (n:ℕ)
    (h:∀ k:ℕ,0< k→ k≤ n→ f (p+k•x)=0) :
    mix (List.replicate n x) f p=(-1:ℝ)^n* f p:=by
  induction n generalizing p with
  | zero => simp [mix]
  | succ n ih =>
    have ha:∀ k:ℕ,k≤ n→ f (p+x+k•x)=0:=by
      intro k hk
      simpa only [succ_nsmul,add_assoc,add_comm x] using h (k+1) (by omega) (by omega)
    have hb:f (p+x)=0:=by simpa using h 1 (by omega) (by omega)
    rw [List.replicate_succ,mix_cons,ih _ (fun k _ hk↦ha k hk),hb,
      ih _ (fun k hk hk'↦h _ hk (by omega)),pow_succ]
    ring
variable {I:Type*} [Fintype I] {b:I→ℝ} {m:I→ X} {ψ:X→ℝ} {r:ℝ}
noncomputable def signal (m:I→ X) (b:I→ℝ) (ψ:X→ℝ) (p:X) :=
  ∑ i,b i*ψ (p- m i)
lemma signal_off (b:I→ℝ) (hψ:∀ x,r≤‖x‖→ψ x=0)
    {p:X} (hp:∀ i,r≤ dist p (m i)):signal m b ψ p=0:=by
  apply Finset.sum_eq_zero
  intro i _
  rw [hψ _ (by rw [← Z5]; exact hp i),mul_zero]
lemma signal_on (b:I→ℝ) (hψ:∀ x,r≤‖x‖→ψ x=0) (i:I)
    (hi:∀ j,i≠ j→ r≤ dist (m i) (m j)) :
    signal m b ψ (m i)= b i*ψ 0:=by
  unfold signal
  rw [Finset.sum_eq_single i,sub_self]
  · intro j _ hj
    rw [hψ _ (by rw [← Z5]; exact hi j hj.symm),mul_zero]
  · simp
lemma signal_hit [Z7 ℝ X] (b:I→ℝ) (hψ:∀ x,r≤‖x‖→ψ x=0) (i:I)
    (hr:0< r) {e:X} (he:‖e‖=1) (n:ℕ)
    (hi:∀ j,i≠ j→(n+1:ℝ)*r≤ dist (m i) (m j)) :
    mix (List.replicate n (r• e)) (signal m b ψ) (m i)=(-1:ℝ)^n*(b i*ψ 0):=by
  have hh:∀ j,i≠ j→ r≤ dist (m i) (m j):=fun j hj ↦
    (show r≤(n+1:ℝ)*r by nlinarith [(Nat.cast_nonneg (α:=ℝ) n)]).trans (hi j hj)
  rw [isolate,signal_on b hψ i hh]
  intro k hk hk'
  apply signal_off b hψ
  intro j
  have hdist:dist (m i+ k• r• e) (m i)=(k:ℝ)*r:=by
    rw [Z5,add_sub_cancel_left,← Nat.cast_smul_eq_nsmul ℝ,Z36,Z36,
      he,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,Z23 hr,Z20 (by positivity)]
  by_cases h:i= j
  · subst j
    rw [hdist]
    exact Z22 hr.le (by exact_mod_cast hk)
  have hk'':(k:ℝ)*r≤ n*r:=by gcongr
  rw [dist_comm] at hdist
  linarith [hi j h,dist_triangle (m i) (m i+k• r• e) (m j)]
lemma signal_miss [Z7 ℝ X] (b:I→ℝ) (hψ:∀ x,r≤‖x‖→ψ x=0)
    {φ:X→ X} {p e:X} {L D:ℝ} (hr:0< r) (he:‖e‖=1) (n:ℕ)
    (hd:L+r≤ D) (hi:∀ j,D≤ dist (φ p) (m j))
    (hl:∀ y,dist y p≤ n*r→ dist (φ y) (φ p)≤ L) :
    mix (List.replicate n (r• e)) (signal m b ψ∘φ) p=0:=by
  have hz (y:X) (hy:dist y p≤ n*r):signal m b ψ (φ y)=0:=by
    apply signal_off b hψ
    intro j
    have ha:=hl _ hy
    rw [dist_comm] at ha
    linarith [hi j,dist_triangle (φ p) (φ y) (m j)]
  rw [isolate]
  · rw [Function.comp_apply,hz _ (by rw [dist_self]; positivity),mul_zero]
  intro k _ hk
  apply hz
  rw [Z5,add_sub_cancel_left,← Nat.cast_smul_eq_nsmul ℝ,Z36,Z36,
    he,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,Z23 hr,Z20 (by positivity)]
  gcongr
variable {F G:Plane→ Plane} {R h K d:ℝ} {E D:Bundle} {N:ℕ}
structure Rack (F:Plane→ Plane) (R h d r:ℝ) (n:ℕ) (m:Fin N→ Plane):Prop where
  sites:∀ i,Site F R h d (m i)
  apart:∀ i j,i≠ j→(n+1:ℝ)*r≤ dist (m i) (m j)
lemma Model.rack (a:Model F R h) (hd:0< d) (hb:(1+h/8)*d≤ R)
    (n:ℕ) (hN:0< N) (hsize:8*N*((n+1:ℝ)*r)≤ h*d) :
    ∃ m:Fin N→ Plane,Rack F R h d r n m:=by
  obtain ⟨m,hp,hs⟩:=a.sites hd hb N hN
  refine ⟨m,hp,fun i j hij↦le_trans ?_ (hs i j hij)⟩
  rw [le_div_iff₀ (by positivity:(0:ℝ)<8*N),mul_comm]
  exact hsize
variable {n:ℕ} {M:Fin N→ Plane} {Ψ:Plane→ℝ} {u:Plane→ℝ}
lemma Rack.hit (a:Rack F R h d r n M) (b:Fin N→ℝ)
    (hψ:∀ x,r≤‖x‖→Ψ x=0) (hr:0< r)
    (hu:∀ p,|u p| ≤ 1/4) (i:Fin N) :
    mix (List.replicate n (r• ray u (M i))) (signal M b Ψ) (M i) =
      (-1:ℝ)^n*(b i*Ψ 0) :=
  signal_hit b hψ i hr (vec_unit (hu _)) n (a.apart _)
lemma Rack.miss (a:Rack F R h d r n M) (b:Fin N→ℝ)
    (hψ:∀ x,r≤‖x‖→Ψ x=0) (hr:0< r)
    (hu:∀ p,|u p| ≤ 1/4) (i:Fin N) (ha:Return F G E D R h K)
    (hd:0< d) {φ:Plane→ Plane} {L:ℝ} (hc:L+r≤ h*d/4)
    (hl:∀ y,dist y (M i)≤ n*r→ dist (φ y) (φ (M i))≤ L)
    {k:ℕ} (hk:0< k)
    (hφ:φ (M i)= F^[k] (M i)∨φ (M i)= G^[k] (M i)∧ Segment G R (M i) k) :
    mix (List.replicate n (r• ray u (M i))) (signal M b Ψ∘φ) (M i)=0:=by
  refine signal_miss b hψ hr (vec_unit (hu _)) n hc ?_ hl
  intro j
  rcases hφ with hs|⟨hs,hb⟩ <;> rw [hs]
  · exact (a.sites i).before ha.left hd (a.sites j) hk
  · exact (a.sites i).after ha hd (a.sites j) hk hb
end Saddle
namespace Lift
open Complex
open scoped ComplexConjugate
noncomputable section
abbrev Mat:=Matrix (Fin 2) (Fin 2) ℂ
variable {u v:Cn 2→ℝ} {p X Y Z:Cn 2} {A:Mat} {D b:ℝ} {a k:ℂ}
def pair (A:Mat) (X Y:Cn 2):ℂ :=
  ∑ i,∑ j,X i* A i j* conj (Y j)
def H (u:Cn 2→ℝ) (p:Cn 2):=Z3 ℝ (Z3 ℝ u) p
def omegaForm (u:Cn 2→ℝ) (p X Y:Cn 2):ℝ :=
  (H u p (I• X) Y- H u p X (I• Y))/4
lemma omega_pair (u:Cn 2→ℝ) (p X Y:Cn 2) :
    omegaForm u p X Y = -(pair (levi u p) X Y).im:=by
  rw [pair,← sesq_eq_sum]
  simp [omegaForm,H,div_eq_mul_inv]
  ring
lemma lap_pair (u:Cn 2→ℝ) (p X:Cn 2) :
    H u p X X+ H u p (I• X) (I• X)=4*(pair (levi u p) X X).re:=by
  rw [pair,← sesq_eq_sum]
  simp [H,div_eq_mul_inv]
  ring
def horiz (a k:ℂ):Cn 2 := ![a,-a*k]
def vert (w:ℂ):Cn 2 := ![0,w]
structure Split (A:Mat) (D b:ℝ) (k:ℂ):Prop where
  pos:0< D
  diag:A 1 1= D
  off:A 0 1= D* k
  opp:A 1 0= D* conj k
  det:A.det= b
lemma split (hA:A.IsHermitian) (hd:A 1 1= D) (hp:0< D) (hb:A.det= b) :
    Split A D b (A 0 1/ D):=by
  have hd':(D:ℂ)≠0:=by exact_mod_cast hp.ne'
  refine ⟨hp,hd,?_,?_,hb⟩
  · field_simp
  · rw [← hA.apply 1 0,Complex.star_def,map_div₀,Complex.conj_ofReal]
    field_simp
lemma Split.val (h:Split A D b k) :
    A 0 0*(D:ℂ)= b+(D:ℂ)^2*k*conj k:=by
  have e:=h.det
  rw [Matrix.det_fin_two,h.diag,h.off,h.opp] at e
  linear_combination e
lemma Split.eval (h:Split A D b k) (a:ℂ) (Y:Cn 2) :
    pair A (horiz a k) Y= a*(b:ℂ)/ D* conj (Y 0):=by
  have hd:(D:ℂ)≠0:=by exact_mod_cast h.pos.ne'
  simp [pair,horiz,Fin.sum_univ_two,h.off,h.diag,h.opp]
  field_simp
  linear_combination a* conj (Y 0)* h.val
lemma Split.orthogonal (h:Split (levi u p) D b k) (a:ℂ) (Y:Cn 2) (hy:Y 0=0) :
    omegaForm u p (horiz a k) Y=0:=by
  simp [omega_pair,h.eval a Y,hy]
lemma Split.curve (h:Split (levi u p) D b k) (a:ℂ) :
    omegaForm u p (horiz a k) (I• horiz a k)=‖a‖^2* b/ D:=by
  rw [omega_pair,h.eval]
  simp [horiz,div_eq_mul_inv,Complex.sq_norm,Complex.normSq_apply]
  have hd:=h.pos.ne'
  field_simp
lemma Split.fibre (h:Split (levi u p) D b k) (hx:X 0=0) (hy:Y 0=0) :
    omegaForm u p X Y= D*((X 1).re*(Y 1).im-(X 1).im*(Y 1).re):=by
  simp [omega_pair,pair,Fin.sum_univ_two,hx,hy,h.diag]
  ring
lemma rotate_horiz (a k:ℂ):I• horiz a k= horiz (I*a) k:=by
  funext i
  fin_cases i <;> simp [horiz]
  ring
lemma Split.schur (h:Split A D b k) (a:ℂ) (B:Mat) :
    (D:ℂ)^2* pair B (horiz a k) (horiz a k)+(‖a‖^2* b:ℝ)*(B 1 1:ℂ) =
      (D*‖a‖^2:ℝ)*(A.adjugate* B).trace:=by
  have e:((‖a‖^2:ℝ):ℂ)= a* conj a:=by
    rw [Complex.sq_norm,Complex.mul_conj]
  simp only [Complex.ofReal_mul,e]
  simp [pair,horiz,Matrix.adjugate_fin_two,Matrix.trace_fin_two,Matrix.vecMul,
    dotProduct,Fin.sum_univ_two,h.diag,h.off,h.opp]
  linear_combination -a* conj a* B 1 1* h.val
lemma Split.symbol (h:Split A D b k) (a:ℂ) (v:Cn 2→ℝ) (p:Cn 2)
    {ρ:ℝ} (hr:ρ^2* D^2=‖a‖^2* b) :
    4*‖a‖^2* mixed A (levi v p)/ D =
      H v p (horiz a k) (horiz a k)+ H v p (I• horiz a k) (I• horiz a k) +
      (H v p (vert ρ) (vert ρ)+ H v p (I• vert ρ) (I• vert ρ)):=by
  have e:=congrArg Complex.re (h.schur a (levi v p))
  rw [← Complex.ofReal_pow,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul] at e
  have he:(pair (levi v p) (vert ρ) (vert ρ)).re=ρ^2*(levi v p 1 1).re:=by
    simp [pair,vert,Fin.sum_univ_two]
    ring
  rw [lap_pair,lap_pair,he,mixed,div_eq_iff h.pos.ne']
  apply mul_left_cancel₀ h.pos.ne'
  rw [← hr] at e
  linear_combination -4* e
abbrev Field:=Cn 2→ Cn 2
variable {P Q R:Field}
def rate (u:Cn 2→ℝ) (p X Y Z:Cn 2):ℝ :=
  (Z3 ℝ (H u) p Z Y (I• X)- Z3 ℝ (H u) p Z X (I• Y))/4
lemma omega_alt (hu:Z6 ℝ 2 u p) (X Y:Cn 2) :
    omegaForm u p X Y=(H u p Y (I• X)- H u p X (I• Y))/4:=by
  unfold omegaForm H
  rw [hess_symm hu (I• X)]
lemma omega_skew (hu:Z6 ℝ 2 u p) (X Y:Cn 2) :
    omegaForm u p X Y = -omegaForm u p Y X:=by
  rw [omega_alt hu,omega_alt hu]
  ring
lemma omega_closed (hu:Z6 ℝ 3 u p) (X Y Z:Cn 2) :
    rate u p Y Z X+ rate u p Z X Y+ rate u p X Y Z=0:=by
  have s (A B:Cn 2):Z3 ℝ (H u) p A B= Z3 ℝ (H u) p B A :=
    ((hu.fderiv_right (m:=2) (by norm_num)).isSymmSndFDerivAt (by simp)).eq A B
  unfold rate
  rw [s X Y,s Y Z,s Z X]
  ring
lemma H_diff (hu:Z6 ℝ 3 u p):DifferentiableAt ℝ (H u) p :=
  ((hu.fderiv_right (m:=2) (by norm_num)).fderiv_right (m:=1)
    (by norm_num)).differentiableAt (by simp)
lemma omega_grad (hu:Z6 ℝ 3 u p) (hP:DifferentiableAt ℝ P p)
    (hQ:DifferentiableAt ℝ Q p) (Z:Cn 2) :
    Z3 ℝ (fun q↦omegaForm u q (P q) (Q q)) p Z= rate u p (P p) (Q p) Z +
      omegaForm u p (Z3 ℝ P p Z) (Q p)+ omegaForm u p (P p) (Z3 ℝ Q p Z):=by
  have hu₂:=hu.of_le (show (2:WithTop ℕ∞)≤3 by norm_num)
  have he:(fun q↦omegaForm u q (P q) (Q q)) =ᶠ[𝓝 p]
      fun q↦(H u q (Q q) (I• P q)- H u q (P q) (I• Q q))/4:=by
    filter_upwards [hu₂.eventually (by simp)] with x hx using omega_alt hx _ _
  have h:=(H_diff hu).hasFDerivAt
  have h₁:=(h.clm_apply hQ.hasFDerivAt).clm_apply (hP.hasFDerivAt.const_smul I)
  have h₂:=(h.clm_apply hP.hasFDerivAt).clm_apply (hQ.hasFDerivAt.const_smul I)
  rw [he.fderiv_eq,omega_alt hu₂,omega_alt hu₂]
  simp only [div_eq_mul_inv]
  erw [((h₁.sub h₂).mul_const 4⁻¹).fderiv]
  simp [rate]
  ring
lemma rate_swap (u:Cn 2→ℝ) (p X Y Z:Cn 2) :
    rate u p X Y Z = -rate u p Y X Z:=by
  unfold rate
  ring
structure Horizontal (u:Cn 2→ℝ) (P:Field) (p:Cn 2):Prop where
  diff:DifferentiableAt ℝ P p
  orth:∀ᶠ q in 𝓝 p,∀ Z:Cn 2,Z 0=0→ omegaForm u q (P q) Z=0
  proj:∀ Z:Cn 2,Z 0=0→ Z3 ℝ P p Z 0=0
lemma Horizontal.rate_eq (h:Horizontal u P p) (hu:Z6 ℝ 3 u p)
    (hZ:Z 0=0) (V:Cn 2) :
    rate u p (P p) Z V = -omegaForm u p (Z3 ℝ P p V) Z:=by
  have he:(fun q↦omegaForm u q (P q) Z) =ᶠ[𝓝 p] fun _↦0:=by
    filter_upwards [h.orth] with q hq using hq Z hZ
  have e:=omega_grad hu h.diff (differentiableAt_const Z) V
  rw [he.fderiv_eq] at e
  simp [show omegaForm u p (P p) 0=0 by simp [omegaForm]] at e
  linarith
def curvature (P Q:Field) (p:Cn 2):Cn 2 :=
  Z3 ℝ Q p (P p)- Z3 ℝ P p (Q p)
lemma bend (h:Horizontal u P p) (g:Horizontal u Q p) (hu:Z6 ℝ 3 u p)
    (hZ:Z 0=0) :
    omegaForm u p (curvature P Q p) Z =
      Z3 ℝ (fun q↦omegaForm u q (P q) (Q q)) p Z:=by
  have hs:=hu.of_le (show (2:WithTop ℕ∞)≤3 by norm_num)
  have c:=omega_closed hu (P p) (Q p) Z
  rw [rate_swap u p Z,h.rate_eq hu hZ,g.rate_eq hu hZ] at c
  rw [omega_grad hu h.diff g.diff,h.orth.self_of_nhds _ (g.proj Z hZ),
    omega_skew hs _ (Q p),g.orth.self_of_nhds _ (h.proj Z hZ)]
  have sub (X Y:Cn 2) :
      omegaForm u p (X-Y) Z= omegaForm u p X Z- omegaForm u p Y Z:=by
    simp [omegaForm,smul_sub]
    ring
  rw [curvature,sub]
  linarith
lemma preserve (h:Horizontal u P p) (hu:Z6 ℝ 3 u p)
    (hX:X 0=0) (hY:Y 0=0) :
    rate u p X Y (P p)+ omegaForm u p (Z3 ℝ P p X) Y +
      omegaForm u p X (Z3 ℝ P p Y)=0:=by
  have c:=omega_closed hu (P p) X Y
  rw [rate_swap u p Y,h.rate_eq hu hX,h.rate_eq hu hY] at c
  rw [omega_skew (hu.of_le (by norm_num)) X]
  linarith
def turn (P:Field):Field:=fun q↦I• P q
lemma turn_diff (hp:DifferentiableAt ℝ P p):DifferentiableAt ℝ (turn P) p :=
  hp.const_smul I
lemma turn_deriv (hp:DifferentiableAt ℝ P p) (Z:Cn 2) :
    Z3 ℝ (turn P) p Z= I• Z3 ℝ P p Z:=by
  exact DFunLike.congr_fun (hp.hasFDerivAt.const_smul I).fderiv Z
lemma acc (hp:DifferentiableAt ℝ P p) :
    Z3 ℝ P p (P p)+ Z3 ℝ (turn P) p (turn P p) =
      -(I• curvature P (turn P) p):=by
  rw [curvature,turn_deriv hp,turn_deriv hp,smul_sub,smul_smul,Complex.I_mul_I,
    neg_one_smul,neg_sub,sub_neg_eq_add,add_comm]
def base (c a:ℂ) (p:Cn 2):ℂ:=c* p 0+ a
def field (c a:ℂ) (k:Cn 2→ℂ) (p:Cn 2):=horiz (base c a p) (k p)
variable {c:ℂ} {K:Cn 2→ℂ} {d σ:Cn 2→ℝ}
lemma field_turn (c a:ℂ) (K:Cn 2→ℂ) :
    turn (field c a K)= field (I*c) (I*a) K:=by
  funext z
  simp only [turn,field,rotate_horiz,base,mul_add,Z14]
lemma field_diff (hK:DifferentiableAt ℝ K p) (c a:ℂ) :
    DifferentiableAt ℝ (field c a K) p:=by
  have h:DifferentiableAt ℝ (base c a) p:=by unfold base; fun_prop
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i
  · exact h
  · exact h.neg.mul hK
lemma field_proj (hp:DifferentiableAt ℝ (field c a K) p) (Z:Cn 2) :
    Z3 ℝ (field c a K) p Z 0= c* Z 0:=by
  let T:Cn 2 →L[ℝ] ℂ:=ContinuousLinearMap.proj 0
  have h:=T.hasFDerivAt.comp p hp.hasFDerivAt
  have g:=((T.hasFDerivAt (x:=p)).const_mul c).add_const a
  exact DFunLike.congr_fun (h.unique g) Z
lemma field_vert (hK:DifferentiableAt ℝ K p) (c a:ℂ) :
    curvature (field c a K) (turn (field c a K)) p 0=0:=by
  rw [curvature,Pi.sub_apply,turn_deriv (field_diff hK _ _),Pi.smul_apply,
    field_proj (field_diff hK _ _),field_proj (field_diff hK _ _)]
  simp [turn]
  ring
structure Connection (u:Cn 2→ℝ) (p:Cn 2) (K:Cn 2→ℂ)
    (d σ:Cn 2→ℝ):Prop where
  reg:Z6 ℝ 3 u p
  slope:DifferentiableAt ℝ K p
  split:∀ᶠ q in 𝓝 p,Split (levi u q) (d q) (σ q) (K q)
lemma Connection.horizontals (h:Connection u p K d σ) (c a:ℂ) :
    Horizontal u (field c a K) p:=by
  refine ⟨field_diff h.slope c a,?_,?_⟩
  · filter_upwards [h.split] with q hq
    exact fun Z hz↦hq.orthogonal _ Z hz
  · intro Z hz
    rw [field_proj (field_diff h.slope c a),hz,mul_zero]
def potential (c a:ℂ) (d σ:Cn 2→ℝ) (q:Cn 2) :=
  ‖base c a q‖^2*σ q/ d q
lemma Connection.force (h:Connection u p K d σ) (c a:ℂ) (hZ:Z 0=0) :
    omegaForm u p (curvature (field c a K) (turn (field c a K)) p) Z =
      Z3 ℝ (potential c a d σ) p Z:=by
  have ht:Horizontal u (turn (field c a K)) p:=by
    rw [field_turn]
    exact h.horizontals _ _
  rw [bend (h.horizontals c a) ht h.reg hZ]
  have e:(fun q↦omegaForm u q (field c a K q) (turn (field c a K) q)) =ᶠ[𝓝 p]
      potential c a d σ:=by
    filter_upwards [h.split] with q hq using hq.curve _
  rw [e.fderiv_eq]
def ham (g:Cn 2→ℝ) (p:Cn 2) (D:ℝ):Cn 2 :=
  vert (↑(Z3 ℝ g p (vert I)/ D)- I*↑(Z3 ℝ g p (vert 1)/ D))
lemma Connection.bend (h:Connection u p K d σ) (c a:ℂ) :
    curvature (field c a K) (turn (field c a K)) p= ham (potential c a d σ) p (d p):=by
  have hv:=field_vert h.slope c a
  have s:=h.split.self_of_nhds
  have e (z:ℂ):=h.force c a (show vert z 0=0 by rfl)
  have hx:=e 1
  have hy:=e I
  rw [s.fibre hv rfl] at hx hy
  simp [vert] at hx hy
  funext i
  fin_cases i
  · exact hv
  · change curvature _ _ _ 1= _
    apply Complex.ext
    · simp [ham,vert]
      rw [eq_div_iff s.pos.ne']
      linarith
    · simp [ham,vert]
      rw [← neg_div,eq_div_iff s.pos.ne']
      linarith
def density (u:Cn 2→ℝ) (p:Cn 2):ℝ:=(levi u p 1 1).re
def slope (u:Cn 2→ℝ) (p:Cn 2):ℂ:=levi u p 0 1/ density u p
variable {m:WithTop ℕ∞}
lemma levi_reg (hu:Z6 ℝ (m+1+1) u p) (i j:Fin 2) :
    Z6 ℝ m (fun q↦levi u q i j) p:=by
  have h:Z6 ℝ m (H u) p :=
    (hu.fderiv_right (m:=m+1) le_rfl).fderiv_right le_rfl
  have h' (X Y:Cn 2):Z6 ℝ m (fun q↦H u q X Y) p :=
    (h.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  simp only [levi,Matrix.of_apply]
  exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp p ((h' _ _).add (h' _ _))).add
    (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p
      ((h' _ _).sub (h' _ _))))).div_const _
lemma density_reg (hu:Z6 ℝ (m+1+1) u p) :
    Z6 ℝ m (density u) p :=
  Complex.reCLM.contDiff.contDiffAt.comp p (levi_reg hu 1 1)
lemma slope_reg (hu:Z6 ℝ (m+1+1) u p) (hd:0< density u p) :
    Z6 ℝ m (slope u) p:=by
  unfold slope
  simp only [div_eq_mul_inv,← Complex.ofReal_inv]
  exact (levi_reg hu 0 1).mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p
    ((density_reg hu).inv hd.ne'))
lemma connect (hu:Z6 ℝ 3 u p) (hd:0< density u p)
    (he:∀ᶠ q in 𝓝 p,(levi u q).det=σ q) :
    Connection u p (slope u) (density u) σ:=by
  have h₃:Z6 ℝ (1+1+1) u p:=hu
  refine ⟨hu,(slope_reg h₃ hd).differentiableAt (by simp),?_⟩
  filter_upwards [he,(density_reg h₃).continuousAt.eventually (lt_mem_nhds hd),
    (hu.of_le (show (2:WithTop ℕ∞)≤3 by norm_num)).eventually (by simp)] with q hq hpos hs
  have herm:=levi_isHermitian hs
  apply split herm _ hpos hq
  have e:=congrArg Complex.im (herm.apply 1 1)
  simp at e
  refine Complex.ext rfl ?_
  simp
  linarith
variable {q x y:ℝ→ Cn 2} {t:ℝ}
lemma omega_path (hu:Z6 ℝ 3 u (q t))
    (hq:Z35 q Z t) (hx:Z35 x X t) (hy:Z35 y Y t) :
    Z35 (fun s↦omegaForm u (q s) (x s) (y s))
      (rate u (q t) (x t) (y t) Z+ omegaForm u (q t) X (y t) +
      omegaForm u (q t) (x t) Y) t:=by
  have hu₂:=hu.of_le (show (2:WithTop ℕ∞)≤3 by norm_num)
  have h:=(H_diff hu).hasFDerivAt.comp_hasDerivAt (l:=H u) (f:=q) t hq
  have h₁:=(h.clm_apply hy).clm_apply (hx.const_smul I)
  have h₂:=(h.clm_apply hx).clm_apply (hy.const_smul I)
  have hd:=((h₁.sub h₂).div_const 4).congr_of_eventuallyEq (f₁ :=
    fun s↦omegaForm u (q s) (x s) (y s)) (by
      filter_upwards [hq.continuousAt.eventually (hu₂.eventually (by simp))] with s hs
      exact omega_alt hs _ _)
  rw [omega_alt hu₂,omega_alt hu₂]
  convert hd using 1 <;> try rfl
  simp [rate]
  ring
structure Variation (P:Field) (q x:ℝ→ Cn 2) (t:ℝ):Prop where
  vert:x t 0=0
  ode:Z35 x (Z3 ℝ P (q t) (x t)) t
lemma preserve_step (hu:Z6 ℝ 3 u (q t)) (hP:Horizontal u P (q t))
    (hq:Z35 q (P (q t)) t) (hx:Variation P q x t) (hy:Variation P q y t) :
    Z35 (fun s↦omegaForm u (q s) (x s) (y s)) 0 t:=by
  rw [← preserve hP hu hx.vert hy.vert]
  exact omega_path hu hq hx.ode hy.ode
lemma conserve {l r:ℝ} (hl:l≤ r) (hg:∀ t∈ Icc l r,
    Z6 ℝ 3 u (q t)∧ Horizontal u P (q t)∧ Z35 q (P (q t)) t ∧
    Variation P q x t∧ Variation P q y t) :
    omegaForm u (q l) (x l) (y l)= omegaForm u (q r) (x r) (y r):=by
  rcases hl.eq_or_lt with e|e
  · rw [e]
  let f:=fun s↦omegaForm u (q s) (x s) (y s)
  have hd (s) (hs:s∈ Icc l r):Z35 f 0 s:=by
    obtain ⟨hu,hP,hq,hx,hy⟩:=hg s hs
    exact preserve_step hu hP hq hx hy
  obtain ⟨s,hs,he⟩:=exists_hasDerivAt_eq_slope (f:=f) (f':=fun _↦(0:ℝ))
    e (fun s hs↦(hd s hs).continuousAt.continuousWithinAt)
    (fun s hs↦hd s (Ioo_subset_Icc_self hs))
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right
    (sub_pos.mpr e).ne')).symm
end
end Lift
namespace Lift
open Wall Complex
noncomputable section
variable {V:Type} [Z2 V] [Z38 ℝ V]
  {u v:Cn 2→ℝ} {p X Y:Cn 2} {P Q:Field} {K:Cn 2→ℂ} {d σ:Cn 2→ℝ}
abbrev Space (V:Type):=(ℝ × ℝ) × V
variable {F:Cn 2→ Space V} {f:Space V→ℝ} {E U W:Cn 2→ V}
lemma chain2 (hF:Z6 ℝ 2 F p) (hf:Z6 ℝ 2 f (F p))
    (he:v =ᶠ[𝓝 p] f∘ F) (X:Cn 2) :
    H v p X X= diag2 f (F p) (Z3 ℝ F p X) +
      Z3 ℝ f (F p) (Z3 ℝ (Z3 ℝ F) p X X):=by
  have e:Z3 ℝ v =ᶠ[𝓝 p] fun q↦(Z3 ℝ f (F q)).comp (Z3 ℝ F q):=by
    filter_upwards [he.eventuallyEq_nhds,hF.eventually (by simp),
      hF.continuousAt.eventually (hf.eventually (by simp))] with q hq hs ht
    rw [hq.fderiv_eq,fderiv_comp q (ht.differentiableAt (by simp))
      (hs.differentiableAt (by simp))]
  have h₁:=((hf.fderiv_right (m:=1) (by norm_num)).differentiableAt
    (by simp)).hasFDerivAt.comp p (hF.differentiableAt (by simp)).hasFDerivAt
  have h₂:=((hF.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  rw [H,e.fderiv_eq]
  erw [(h₁.clm_comp h₂).fderiv]
  simp [diag2,add_comm]
lemma move_field (hF:Z6 ℝ 2 F p) (hP:DifferentiableAt ℝ P p)
    (hE:DifferentiableAt ℝ E p) {z:ℝ × ℝ}
    (e:∀ᶠ q in 𝓝 p,Z3 ℝ F q (P q)=(z,E q)) (Y:Cn 2) :
    Z3 ℝ (Z3 ℝ F) p Y (P p)+ Z3 ℝ F p (Z3 ℝ P p Y) =
      (0,Z3 ℝ E p Y):=by
  have he:(fun q↦Z3 ℝ F q (P q)) =ᶠ[𝓝 p] fun q↦(z,E q):=e
  have h₁:=((hF.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h₂:=(hasFDerivAt_const z p (𝕜:=ℝ)).prodMk hE.hasFDerivAt
  have r:=DFunLike.congr_fun (he.fderiv_eq (𝕜:=ℝ)) Y
  rw [(h₁.clm_apply hP.hasFDerivAt).fderiv,h₂.fderiv] at r
  simpa [add_comm] using r
structure Gauge (F:Cn 2→ Space V) (P:Field) (E U W:Cn 2→ V) (p:Cn 2):Prop where
  reg:Z6 ℝ 2 F p
  dp:DifferentiableAt ℝ P p
  de:DifferentiableAt ℝ E p
  du:DifferentiableAt ℝ U p
  dw:DifferentiableAt ℝ W p
  ex:∀ᶠ q in 𝓝 p,Z3 ℝ F q (P q)=((1,0),0)
  ey:∀ᶠ q in 𝓝 p,Z3 ℝ F q (turn P q)=((0,1),E q)
  eu:∀ᶠ q in 𝓝 p,Z3 ℝ F q (vert 1)=(0,U q)
  ew:∀ᶠ q in 𝓝 p,Z3 ℝ F q (vert I)=(0,W q)
lemma Gauge.deriv (g:Gauge F P E U W p) :
    (0,Z3 ℝ E p (P p))= Z3 ℝ F p (curvature P (turn P) p):=by
  have h:=move_field g.reg g.dp (differentiableAt_const (0:V)) g.ex (turn P p)
  have k:=move_field g.reg (turn_diff g.dp) g.de g.ey (P p)
  rw [← k,curvature,map_sub,(g.reg.isSymmSndFDerivAt (by simp)).eq]
  simp at h
  rw [add_comm,sub_eq_add_neg,← eq_neg_of_add_eq_zero_left h]
lemma Gauge.trace (g:Gauge F P E U W p) :
    Z3 ℝ (Z3 ℝ F) p (P p) (P p) +
      Z3 ℝ (Z3 ℝ F) p (turn P p) (turn P p) =
      (0,Z3 ℝ E p (turn P p))+ Z3 ℝ F p (I• curvature P (turn P) p):=by
  have h:=move_field g.reg g.dp (differentiableAt_const (0:V)) g.ex (P p)
  have k:=move_field g.reg (turn_diff g.dp) g.de g.ey (turn P p)
  have e:=congrArg (Z3 ℝ F p) (acc g.dp)
  rw [map_add,map_neg] at e
  simp at h
  rw [← k,eq_neg_of_add_eq_zero_left h,← neg_eq_iff_eq_neg.mpr e]
  abel
lemma vert_real (r:ℝ):vert r= r• vert 1:=by
  funext i
  fin_cases i <;> simp [vert,Complex.real_smul]
lemma vert_imag (r:ℝ):I• vert r= r• vert I:=by
  funext i
  fin_cases i <;> simp [vert,Complex.real_smul,mul_comm]
lemma vert_parts (z:ℂ):vert z= z.re• vert 1+ z.im• vert I:=by
  funext i
  fin_cases i <;> simp [vert,Complex.real_smul]
lemma Gauge.vertical (g:Gauge F P E U W p) (ρ:ℝ) :
    Z3 ℝ F p (vert ρ)=(0,ρ• U p) ∧
    Z3 ℝ F p (I• vert ρ)=(0,ρ• W p) ∧
    Z3 ℝ (Z3 ℝ F) p (vert ρ) (vert ρ) +
      Z3 ℝ (Z3 ℝ F) p (I• vert ρ) (I• vert ρ) =
      (0,ρ^2•(Z3 ℝ U p (vert 1)+ Z3 ℝ W p (vert I))):=by
  have h:=move_field g.reg (differentiableAt_const (vert 1)) g.du g.eu (vert 1)
  have k:=move_field g.reg (differentiableAt_const (vert I)) g.dw g.ew (vert I)
  simp at h k
  rw [vert_imag,vert_real]
  simp [map_smul,h,k,g.eu.self_of_nhds,g.ew.self_of_nhds,smul_smul,pow_two,smul_add]
def project (U W:Cn 2→ V) (p:Cn 2) (a:ℂ):=a.re• U p+ a.im• W p
lemma Gauge.project (g:Gauge F P E U W p) {X:Cn 2} (hx:X 0=0) :
    Z3 ℝ F p X=(0,Lift.project U W p (X 1)):=by
  have e:X= vert (X 1):=by
    funext i
    fin_cases i
    · exact hx
    · rfl
  conv_lhs => rw [e,vert_parts]
  simp [Lift.project,g.eu.self_of_nhds,g.ew.self_of_nhds]
def drift (P:Field) (E U W:Cn 2→ V) (p:Cn 2) (ρ:ℝ):V :=
  (2:ℝ)⁻¹•(Z3 ℝ E p (turn P p) +
    project U W p ((I• curvature P (turn P) p) 1) +
    ρ^2•(Z3 ℝ U p (vert 1)+ Z3 ℝ W p (vert I)))
lemma Gauge.drift_eq (g:Gauge F P E U W p) (hc:curvature P (turn P) p 0=0) (ρ:ℝ) :
    (Z3 ℝ (Z3 ℝ F) p (P p) (P p) +
      Z3 ℝ (Z3 ℝ F) p (turn P p) (turn P p)) +
    (Z3 ℝ (Z3 ℝ F) p (vert ρ) (vert ρ) +
      Z3 ℝ (Z3 ℝ F) p (I• vert ρ) (I• vert ρ)) =
      (2:ℝ)•(0,drift P E U W p ρ):=by
  rw [g.trace,g.project (X:=I• curvature P (turn P) p) (by simp [hc]),
    (g.vertical ρ).2.2]
  simp [drift,smul_smul]
variable {w:ℝ × ℝ→ V→ℝ} {z:ℝ × ℝ} {m:V} {e t S T:V→ V}
  {c a:ℂ} {ρ:ℝ}
lemma Gauge.pull (g:Gauge F P E U W p) (hc:curvature P (turn P) p 0=0)
    (hf:Z6 ℝ 2 (Function.uncurry w) (F p))
    (he:v =ᶠ[𝓝 p] Function.uncurry w∘ F) (hz:F p=(z,m))
    (he₀:e m= E p) (ht:t m= drift P E U W p ρ)
    (hs:S m=ρ• U p) (hT:T m=ρ• W p) :
    H v p (P p) (P p)+ H v p (turn P p) (turn P p) +
      (H v p (vert ρ) (vert ρ)+ H v p (I• vert ρ) (I• vert ρ)) =
      normalForm e t S T w z m:=by
  have h:=congrArg (Z3 ℝ (Function.uncurry w) (F p)) (g.drift_eq hc ρ)
  obtain ⟨hu,hw,_⟩:=g.vertical ρ
  simp only [map_add,map_smul,smul_eq_mul,hz] at h
  simp only [chain2 g.reg hf he,g.ex.self_of_nhds,g.ey.self_of_nhds,hu,hw,
    normalForm,he₀,ht,hs,hT,hz]
  linarith only [h]
lemma Gauge.operator (h:Connection u p K d σ) (g:Gauge F (field c a K) E U W p)
    (hf:Z6 ℝ 2 (Function.uncurry w) (F p))
    (he:v =ᶠ[𝓝 p] Function.uncurry w∘ F) (hz:F p=(z,m))
    (hr:ρ^2* d p^2=‖base c a p‖^2*σ p)
    (he₀:e m= E p) (ht:t m= drift (field c a K) E U W p ρ)
    (hs:S m=ρ• U p) (hT:T m=ρ• W p) :
    normalForm e t S T w z m =
      4*‖base c a p‖^2* mixed (levi u p) (levi v p)/ d p:=by
  rw [← g.pull (field_vert h.slope c a) hf he hz he₀ ht hs hT]
  exact (h.split.self_of_nhds.symbol (base c a p) v p hr).symm
def flux (U W:Cn 2→ V) (p:Cn 2) (φ:Cn 2→ℝ) (D:ℝ):V :=
  project U W p (ham φ p D 1)
lemma Gauge.flux_eq (g:Gauge F (field c a K) E U W p) (h:Connection u p K d σ) :
    Z3 ℝ E p (field c a K p)= flux U W p (potential c a d σ) (d p):=by
  have e:=g.deriv
  rw [g.project (field_vert h.slope c a),h.bend] at e
  exact congrArg Prod.snd e
lemma Gauge.rest (_g:Gauge F (field c a K) E U W p) (h:Connection u p K d σ)
    (hσ:σ =ᶠ[𝓝 p] fun _↦0) (he:E =ᶠ[𝓝 p] fun _↦0) :
    drift (field c a K) E U W p 0=0:=by
  have hv:potential c a d σ =ᶠ[𝓝 p] fun _↦0:=by
    filter_upwards [hσ] with y hy
    simp [potential,hy]
  simp [drift,he.fderiv_eq,h.bend,ham,hv.fderiv_eq,Lift.project,vert]
lemma flow_bound {x:ℝ→ Cn 2} {l r B:ℝ} (hl:l≤ r)
    (hg:∀ t∈ Icc l r,Connection u (x t) K d σ ∧
      Gauge F (field c a K) E U W (x t)∧ Z35 x (field c a K (x t)) t ∧
      ‖flux U W (x t) (potential c a d σ) (d (x t))‖≤ B) :
    ‖E (x r)- E (x l)‖≤ B*(r-l):=by
  have hd (t) (ht:t∈ Icc l r) :
      Z35 (E∘ x) (flux U W (x t) (potential c a d σ) (d (x t))) t:=by
    obtain ⟨h,g,hx,_⟩:=hg t ht
    rw [← g.flux_eq h]
    exact g.de.hasFDerivAt.comp_hasDerivAt (l:=E) (f:=x) t hx
  exact norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht↦(hd t ht).hasDerivWithinAt)
    (fun t ht↦(hg t (Ico_subset_Icc_self ht)).2.2.2) r ⟨hl,le_rfl⟩
lemma Gauge.round (g:Gauge F P E U W p) {B:ℝ}
    (hρ:0≤ρ) (hb:1≤ B) (hF:‖Z3 ℝ F p‖≤ B)
    (hψ:∀ v:V,‖v‖=1→∃ X:Cn 2,X 0=0∧‖X‖≤ B∧ Z3 ℝ F p X=(0,v))
    (he:‖e m‖≤ B*ρ) (hs:S m=ρ• U p) (ht:T m=ρ• W p) :
    Round e S T m ρ B:=by
  have bound (Z:Cn 2) (v:V) (hz:Z3 ℝ F p Z=(0,v)) (hn:‖Z‖≤1) :
      ‖ρ• v‖≤ B*ρ:=by
    have j:=(Z3 ℝ F p).le_of_opNorm_le hF Z
    rw [hz,Prod.norm_def,norm_zero,max_eq_right (Z8 _)] at j
    rw [Z36,Real.norm_eq_abs,Z20 hρ,mul_comm B]
    exact Z0 (j.trans (Z9 (by linarith) hn)) hρ
  have nv (z:ℂ) (hz:‖z‖≤1):‖vert z‖≤1:=by
    refine (pi_norm_le_iff_of_nonneg Z21).mpr fun i ↦ ?_
    fin_cases i <;> simp [vert,hz]
  refine ⟨hρ,hb,he,?_,?_,?_⟩
  · rw [hs]
    exact bound _ _ g.eu.self_of_nhds (nv 1 (by simp))
  · rw [ht]
    exact bound _ _ g.ew.self_of_nhds (nv I (by simp))
  intro v hv
  obtain ⟨Z,hz,hn,hd⟩:=hψ v hv
  have hv':v= Lift.project U W p (Z 1):=congrArg Prod.snd (hd.symm.trans (g.project hz))
  refine ⟨(Z 1).re,(Z 1).im,?_,?_⟩
  · have h:=(norm_le_pi_norm Z 1).trans hn
    have b:=Z39 (Z8 _) h 2
    rwa [Complex.sq_norm,Complex.normSq_apply,← pow_two,← pow_two] at b
  · rw [beam,hs,ht,hv',Lift.project,smul_add,smul_comm (Z 1).re,smul_comm (Z 1).im]
end
end Lift
namespace Interp
variable {X Y:Type} [Z2 X] [Z7 ℝ X]
    [Z2 Y] [Z7 ℝ Y]
    {f:X→ Y} {p:X} {R A B:ℝ} {k n:ℕ}
lemma slope_bound (hR:0< R) (hA:0< A) (hB:0≤ B)
    (hf:∀ y∈ Z13 p R,DifferentiableAt ℝ (Z10 ℝ k f) y)
    (hd:∀ y∈ Z13 p R,DifferentiableAt ℝ (Z10 ℝ (k+1) f) y)
    (h₀:∀ y∈ Z13 p R,A*‖Z10 ℝ k f y‖≤ R* B)
    (h₂:∀ y∈ Z13 p R,A* R*‖Z10 ℝ (k+2) f y‖≤ B) :
    A*‖Z10 ℝ (k+1) f p‖≤3* B:=by
  let g:=Z10 ℝ k f
  rw [← norm_fderiv_iteratedFDeriv]
  have hc:=convex_closedBall p R
  have hp:=mem_closedBall_self (x:=p) hR.le
  have he (y) (hy:y∈ Z13 p R):‖Z3 ℝ g y- Z3 ℝ g p‖≤ B/A:=by
    have heq:‖Z10 ℝ (k+1) f y- Z10 ℝ (k+1) f p‖ =
        ‖Z3 ℝ g y- Z3 ℝ g p‖:=by
      rw [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply,Function.comp_apply,
        ← Z5,LinearIsometryEquiv.dist_map,Z5]
    rw [← heq]
    have e (z) (hz:z∈ Z13 p R) :
        ‖Z3 ℝ (Z10 ℝ (k+1) f) z‖≤ B/(A* R):=by
      rw [norm_fderiv_iteratedFDeriv]
      exact (le_div_iff₀' (by positivity)).mpr (h₂ z hz)
    have dy:‖y-p‖≤ R:=(Z5 y p) ▸ mem_closedBall.mp hy
    refine (hc.norm_image_sub_le_of_norm_fderiv_le hd e hp hy).trans ?_
    refine (Z0 dy (by positivity:0≤ B/(A*R))).trans ?_
    exact le_of_eq (by field_simp)
  rw [← le_div_iff₀' hA]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv ↦ ?_
  have hr:‖p+ R• v- p‖= R:=by simp [Z36,Z23 hR,hv]
  have hy:p+ R• v∈ Z13 p R:=by rw [Z17,Z5,hr]
  have err:=hc.norm_image_sub_le_of_norm_fderiv_le' hf he hp hy
  rw [hr,add_sub_cancel_left,map_smul] at err
  have ht:=(Z18 (R• Z3 ℝ g p v) (g (p+ R• v)- g p))
  rw [Z36,Real.norm_eq_abs,Z23 hR,norm_sub_rev] at ht
  have e:=ht.trans (add_le_add err (Z40 _ _))
  rw [le_div_iff₀' hA]
  apply le_of_mul_le_mul_left _ hR
  have j:A*(B/A*R)= B*R:=by field_simp
  dsimp [g] at e
  linarith only [h₀ p hp,h₀ _ hy,Z0 e hA.le,j]
def L (n:ℕ):ℝ:=8*2^n
def w (n k:ℕ) (d:ℝ):ℝ:=L n^((n-k)^2)* d^k
noncomputable def step (n k:ℕ) (d:ℝ):ℝ:=d/ L n^(2*(n-(k+1)))
lemma large (n:ℕ):2≤ L n:=by
  unfold L
  linarith [one_le_pow₀ (by norm_num:(1:ℝ)≤2) (n:=n)]
lemma small {d:ℝ} (hd:0< d) (hk:k+2≤ n) :
    0< step n k d∧2* step n k d≤ d:=by
  have hl:=large n
  have he:1≤2*(n-(k+1)):=by omega
  unfold step
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc,Z44 (by positivity),mul_comm 2]
  apply Z0 _ hd.le
  exact hl.trans (by simpa using pow_le_pow_right₀ (by linarith:1≤ L n) he)
lemma lower (d:ℝ) (hk:k+2≤ n) :
    L n* w n (k+1) d= step n k d* w n k d:=by
  have hl:=large n
  have e:(n-k)^2=(n-(k+1))^2+2*(n-(k+1))+1:=by
    conv_lhs => rw [show n-k= n-(k+1)+1 by omega]
    ring
  unfold w step
  rw [e,pow_succ,pow_add]
  field_simp
  ring
lemma higher (d:ℝ) (hk:k+2≤ n) :
    L n* step n k d* w n (k+1) d= w n (k+2) d:=by
  have hl:=large n
  have e:(n-(k+1))^2+1=(n-(k+2))^2+2*(n-(k+1)):=by
    rw [show n-(k+1)= n-(k+2)+1 by omega]
    ring
  unfold w step
  have he:L n^((n-(k+1))^2)* L n =
      L n^((n-(k+2))^2)* L n^(2*(n-(k+1))):=by
    rw [← pow_succ,← pow_add,e]
  rw [pow_succ d (k+1)]
  field_simp
  linear_combination d^(k+1)* d* he
lemma enlarge {d e:ℝ} (hd:0≤ d) (hde:d≤2* e) (hk:k≤ n) :
    w n k d≤2^n* w n k e:=by
  have hl:=large n
  have he:0≤ e:=by linarith
  unfold w
  rw [mul_left_comm (2^n)]
  apply Z0 _ (by positivity)
  refine (Z39 hd hde k).trans ?_
  rw [mul_pow]
  exact Z1 (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
omit [Z7 ℝ X] in
lemma subball {x y:X} {d:ℝ} (hd:d= R-dist x p) (hp:0< d) (hk:k+2≤ n)
    (hy:y∈ Z13 x (step n k d)) :
    y∈ Z13 p R∧ d≤2*(R- dist y p):=by
  have t:=(small hp hk).2
  have h:=mem_closedBall.mp hy
  rw [Z17]
  constructor <;> linarith [dist_triangle y x p]
lemma local_bound {d:ℝ} {x:X} (hd:d= R-dist x p) (hp:0< d) (hk:k+2≤ n)
    (hf:∀ y∈ Z13 p R,Z6 ℝ n f y)
    (hB:0≤ B)
    (hb:∀ i≤ n,∀ y∈ Z13 p R,w n i (R-dist y p)*‖Z10 ℝ i f y‖≤ B) :
    w n (k+1) d*‖Z10 ℝ (k+1) f x‖≤3*(B/8):=by
  have hl:=large n
  have hs:=small hp hk
  have h (y) (hy:y∈ Z13 x (step n k d)):=subball hd hp hk hy
  have e (i) (hi:i≤ n) (y) (hy:y∈ Z13 x (step n k d)) :
      w n i d*‖Z10 ℝ i f y‖≤ L n*(B/8):=by
    have ht:=enlarge hp.le (h y hy).2 hi
    refine (Z1 ht (Z8 _)).trans ?_
    rw [Z14]
    exact (Z0 (hb i hi y (h y hy).1) (by positivity :
      (0:ℝ)≤2^n)).trans (le_of_eq (by unfold L; ring))
  refine slope_bound hs.1 (by unfold w; positivity) (by positivity) ?_ ?_ ?_ ?_
  · intro y hy
    exact (hf y (h y hy).1).differentiableAt_iteratedFDeriv (by exact_mod_cast
      (show k< n by omega))
  · intro y hy
    exact (hf y (h y hy).1).differentiableAt_iteratedFDeriv (by exact_mod_cast
      (show k+1< n by omega))
  · intro y hy
    apply le_of_mul_le_mul_left _ (by linarith:0< L n)
    rw [← Z14,lower d hk,Z14,mul_left_comm (L n)]
    exact Z0 (e k (by omega) y hy) hs.1.le
  · intro y hy
    apply le_of_mul_le_mul_left _ (by linarith:0< L n)
    rw [← Z14,mul_comm (w n (k+1) d),← Z14,higher d hk]
    exact e (k+2) hk y hy
variable [Z30 ℝ X]
lemma best (hR:0≤ R) (hf:∀ y∈ Z13 p R,Z6 ℝ n f y) :
    ∃ k≤ n,∃ x∈ Z13 p R,∀ i≤ n,∀ y∈ Z13 p R,
      w n i (R-dist y p)*‖Z10 ℝ i f y‖ ≤
      w n k (R-dist x p)*‖Z10 ℝ k f x‖:=by
  let F:=fun (i:ℕ) (x:X)↦w n i (R-dist x p)*‖Z10 ℝ i f x‖
  have h (i:ℕ) (hi:i≤ n):∃ x∈ Z13 p R,IsMaxOn (F i) (Z13 p R) x:=by
    have hc:Z29 (F i) (Z13 p R):=by
      refine ContinuousOn.mul ?_ ?_
      · unfold w
        fun_prop
      · exact fun y hy↦((hf y hy).continuousAt_iteratedFDeriv (by exact_mod_cast hi)).norm.continuousWithinAt
    exact (Z28 p R).exists_isMaxOn ⟨p,mem_closedBall_self hR⟩ hc
  choose! x hx hm using h
  obtain ⟨k,hk,hb⟩:=Finset.exists_max_image (Finset.range (n+1)) (fun i↦F i (x i))
    (by simp)
  have hkn:k≤ n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact ⟨k,hkn,x k,hx k hkn,fun i hi y hy ↦
    (hm i hi hy).trans (hb i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))⟩
def price (n:ℕ):ℝ:=L n^(n^2)
lemma price_ge (n:ℕ):1≤ price n:=one_le_pow₀ (by linarith [large n]:1≤ L n)
lemma estimate (hR:0≤ R) (hA:0≤ A) (hk:k≤ n)
    (hf:∀ y∈ Z13 p R,Z6 ℝ n f y)
    (h₀:∀ y∈ Z13 p R,‖f y‖≤ A)
    (hn:∀ y∈ Z13 p R,R^n*‖Z10 ℝ n f y‖≤ A) :
    R^k*‖Z10 ℝ k f p‖≤ price n* A:=by
  obtain ⟨i,hi,x,hx,hb⟩:=best hR hf
  have hr:=sub_nonneg.mpr (mem_closedBall.mp hx)
  have hl:=large n
  have ha:=price_ge n
  have e:=hb k hk p (mem_closedBall_self hR)
  rw [dist_self,sub_zero,w,Z14] at e
  refine (Z22 (by positivity)
    (one_le_pow₀ (by linarith:1≤ L n))).trans (e.trans ?_)
  by_cases hz:i=0
  · subst i
    simpa [w,price] using Z0 (h₀ x hx) (show 0≤ price n by linarith)
  by_cases he:i= n
  · subst i
    simp only [w,Nat.sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      pow_zero,one_mul]
    exact (Z1 (Z39 hr
      (sub_le_self R dist_nonneg) n) (Z8 _)).trans
        ((hn x hx).trans (Z22 hA ha))
  rcases hr.eq_or_lt with hd|hd
  · rw [w,← hd,zero_pow hz,mul_zero,zero_mul]
    positivity
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hz
  have t:=local_bound rfl hd (show j+2≤ n by omega) hf (by unfold w; positivity) hb
  linarith only [t,show 0≤ price n* A by positivity]
noncomputable def loss (n:ℕ) (c J C:ℝ):ℝ :=
  price n*(C*(1+J)^n)/ c^n
variable {s c J C t:ℝ}
lemma at_scale (hk:k≤ n) (hs:0≤ s) (ht:0< t) (ht':t≤1) (hst:s≤ t)
    (hc:0< c) (hc':c≤1) (hJ:0≤ J) (hC:0≤ C)
    (hf:∀ y∈ Z13 p c,Z6 ℝ n f y)
    (hg:∀ y∈ Z13 p c,‖f y‖≤ C*(s+ J* dist y p)^n)
    (hd:∀ y∈ Z13 p c,‖Z10 ℝ n f y‖≤ C) :
    ‖Z10 ℝ k f p‖≤ loss n c J C* t^(n-k):=by
  have hr:0< c*t:=by positivity
  have hb:=closedBall_subset_closedBall (x:=p) (Z9 hc.le ht')
  have g (y) (hy:y∈ Z13 p (c*t)) :
      ‖f y‖≤ C*(1+J)^n* t^n:=by
    have hdist:=(mem_closedBall.mp hy).trans (Z19 ht.le hc')
    refine (hg y (hb hy)).trans ?_
    rw [Z14,← mul_pow]
    apply Z0 _ hC
    exact Z39 (by positivity) (by
      linarith [Z0 hdist hJ]) n
  have d (y) (hy:y∈ Z13 p (c*t)) :
      (c*t)^n*‖Z10 ℝ n f y‖≤ C*(1+J)^n* t^n:=by
    rw [mul_comm,mul_pow,← Z14]
    apply Z1 _ (by positivity)
    exact mul_le_mul (hd y (hb hy)) (Z39 hc.le (by linarith) _)
      (by positivity) hC
  have e:=estimate hr.le (by positivity:0≤ C*(1+J)^n* t^n)
    hk (fun y hy↦hf y (hb hy)) g d
  apply le_of_mul_le_mul_left _ (show 0< c^n* t^k by positivity)
  refine le_trans (b:=price n*(C*(1+J)^n* t^n)) ?_ ?_
  · exact (Z1 (by
      rw [mul_pow]
      exact Z1 (pow_le_pow_of_le_one hc.le hc' hk) (by positivity))
        (Z8 _)).trans e
  · unfold loss
    have he:t^k* t^(n-k)= t^n:=by rw [← pow_add,Nat.add_sub_of_le hk]
    rw [show c^n* t^k*(price n*(C*(1+ J)^n)/ c^n* t^(n-k)) =
      price n*(C*(1+ J)^n*(t^k*t^(n-k))) by field_simp,he]
lemma flat (hk:k≤ n) (hs:0≤ s) (hs':s≤1)
    (hc:0< c) (hc':c≤1) (hJ:0≤ J) (hC:0≤ C)
    (hf:∀ y∈ Z13 p c,Z6 ℝ n f y)
    (hg:∀ y∈ Z13 p c,‖f y‖≤ C*(s+ J* dist y p)^n)
    (hd:∀ y∈ Z13 p c,‖Z10 ℝ n f y‖≤ C) :
    ‖Z10 ℝ k f p‖≤ loss n c J C* s^(n-k):=by
  rcases hs.eq_or_lt with h|h
  · subst s
    have e:Z11 (fun t:ℝ↦loss n c J C* t^(n-k)) (𝓝[>] 0)
        (𝓝 (loss n c J C*(0:ℝ)^(n-k))) :=
      (continuous_const.mul (continuous_id.pow _)).continuousWithinAt
    apply ge_of_tendsto e
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
    exact at_scale hk le_rfl ht.1 ht.2 ht.1.le hc hc' hJ hC hf hg hd
  · exact at_scale hk hs h hs' le_rfl hc hc' hJ hC hf hg hd
structure Vanish (f:X→ Y) (p:X) (n:ℕ) (s c J C:ℝ):Prop where
  sc:0≤ s
  sm:s≤1
  rad:0< c
  size:c≤1
  slope:0≤ J
  cap:0≤ C
  reg:∀ y∈ Z13 p c,Z6 ℝ n f y
  val:∀ y∈ Z13 p c,‖f y‖≤ C*(s+ J* dist y p)^n
  top:∀ y∈ Z13 p c,‖Z10 ℝ n f y‖≤ C
lemma loss_nonneg (n:ℕ) (hc:0≤ c) (hJ:0≤ J) (hC:0≤ C) :
    0≤ loss n c J C:=by
  have:=price_ge n
  unfold loss
  positivity
lemma Vanish.at_order (h:Vanish f p n s c J C) {l:ℕ} (hl:k+l≤ n) :
    Z6 ℝ k f p∧‖Z10 ℝ k f p‖≤ loss n c J C* s^l:=by
  have hk:k≤ n:=by omega
  refine ⟨(h.reg p (mem_closedBall_self h.rad.le)).of_le (by exact_mod_cast hk),?_⟩
  exact (flat hk h.sc h.sm h.rad h.size h.slope h.cap h.reg h.val h.top).trans
    (Z0 (pow_le_pow_of_le_one h.sc h.sm (by omega))
      (loss_nonneg _ h.rad.le h.slope h.cap))
omit [Z30 ℝ X] in
lemma Vanish.smooth_le (h:Vanish f p n s c J C) (hk:k≤ n) :
    Z6 ℝ k f p :=
  (h.reg p (mem_closedBall_self h.rad.le)).of_le (by exact_mod_cast hk)
omit [Z30 ℝ X] in
lemma Vanish.weaken (h:Vanish f p n s c J C) {D:ℝ} (hd:C≤ D) :
    Vanish f p n s c J D :=
  { h with cap:=h.cap.trans hd
           val:=fun y hy↦(h.val y hy).trans (Z1 hd
             (pow_nonneg (add_nonneg h.sc (Z31 h.slope dist_nonneg)) _))
           top:=fun y hy↦(h.top y hy).trans hd }
variable {m:ℕ} {a ρ:ℝ}
lemma powers (hs:0≤ s) (hρ:s^(8*m)≤ρ) (ha:0≤ a) (ha':a≤1) :
    a^2* s^(14*m)≤(a*ρ)^(1.75:ℝ):=by
  have hr:=(pow_nonneg hs (8*m)).trans hρ
  rw [Real.mul_rpow ha hr]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · rcases ha.eq_or_lt with he|he
    · rw [← he,Real.zero_rpow (by norm_num)]
      norm_num
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge he ha' (by norm_num)
  · refine le_trans ?_ (Real.rpow_le_rpow (pow_nonneg hs _) hρ (by norm_num))
    rw [← Real.rpow_natCast,← Real.rpow_natCast_mul hs]
    apply le_of_eq
    congr 1
    push_cast
    ring
lemma Vanish.speed (h:Vanish f p (8*m) s c J C) (hk:k≤ m)
    (hρ:s^(8*m)≤ρ) (ha:0≤ a) (ha':a≤1) :
    Z6 ℝ k (a• f) p ∧
      ‖Z10 ℝ k (a• f) p‖^2≤ loss (8*m) c J C ^ 2*(a*ρ)^(1.75:ℝ):=by
  obtain ⟨hd,hb⟩:=h.at_order (k:=k) (l:=7*m) (by omega)
  refine ⟨contDiffAt_const.smul hd,?_⟩
  rw [iteratedFDeriv_const_smul_apply hd,Z36,Real.norm_eq_abs,Z20 ha]
  calc
    _≤(a*(loss (8*m) c J C* s^(7*m)))^2 :=
      Z39 (by positivity) (Z0 hb ha) 2
    _= loss (8*m) c J C ^ 2*(a^2* s^(14*m)):=by
      rw [show 14*m=7*m*2 by omega,pow_mul]
      ring
    _≤ _:=Z0 (powers h.sc hρ ha ha') (sq_nonneg _)
lemma Vanish.drift (h:Vanish f p (15*m) s c J C) (hk:k≤ m)
    (hρ:s^(8*m)≤ρ) (ha:0≤ a) (ha':a≤1) :
    Z6 ℝ k (a^2• f) p ∧
      ‖Z10 ℝ k (a^2• f) p‖≤ loss (15*m) c J C*(a*ρ)^(1.75:ℝ):=by
  obtain ⟨hd,hb⟩:=h.at_order (k:=k) (l:=14*m) (by omega)
  refine ⟨contDiffAt_const.smul hd,?_⟩
  rw [iteratedFDeriv_const_smul_apply hd,Z36,Real.norm_eq_abs,Z20 (sq_nonneg a)]
  refine (Z0 hb (sq_nonneg a)).trans ?_
  rw [mul_left_comm]
  exact Z0 (powers h.sc hρ ha ha')
    (loss_nonneg _ h.rad.le h.slope h.cap)
end Interp
namespace Lift
open Complex Interp
noncomputable section
variable {V:Type} [Z2 V] [Z38 ℝ V]
  {u:Cn 2→ℝ} {p:Cn 2} {K:Cn 2→ℂ} {d σ:Cn 2→ℝ}
  {F:Cn 2→ Space V} {E U W:Cn 2→ V}
  {c a:ℂ} {ρ s R J C B D:ℝ} {m n:ℕ}
lemma vert_le {z:ℂ} (hz:‖z‖≤1):‖vert z‖≤1:=by
  refine (pi_norm_le_iff_of_nonneg Z21).mpr fun i ↦ ?_
  fin_cases i <;> simp [vert,hz]
lemma project_le (hu:‖U p‖≤ B) (hw:‖W p‖≤ B) (z:ℂ) :
    ‖project U W p z‖≤2*B*‖z‖:=by
  refine (norm_add_le _ _).trans ?_
  rw [Z36,Z36,Real.norm_eq_abs,Real.norm_eq_abs,
    show 2*B*‖z‖=‖z‖*B+‖z‖*B by ring]
  exact add_le_add
    (mul_le_mul (abs_re_le_norm z) hu (Z8 _) (Z8 _))
    (mul_le_mul (abs_im_le_norm z) hw (Z8 _) (Z8 _))
lemma ham_le {φ:Cn 2→ℝ} (hd:‖D⁻¹‖≤ B) :
    ‖ham φ p D 1‖≤2*B*‖Z3 ℝ φ p‖:=by
  have aux (z:ℂ) (hz:‖z‖≤1) :
      ‖(↑(Z3 ℝ φ p (vert z)/ D):ℂ)‖≤ B*‖Z3 ℝ φ p‖:=by
    rw [norm_real,div_eq_mul_inv,norm_mul,mul_comm]
    exact mul_le_mul hd (((Z3 ℝ φ p).le_opNorm _).trans
      (Z9 (Z8 _) (vert_le hz))) (Z8 _) ((Z8 _).trans hd)
  simp only [ham,vert,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  refine (Z40 _ _).trans ?_
  rw [norm_mul,norm_I,one_mul,two_mul,add_mul]
  exact add_le_add (aux I (by simp)) (aux 1 (by simp))
structure Controlled (U W:Cn 2→ V) (p:Cn 2) (D B:ℝ):Prop where
  inv:‖D⁻¹‖≤ B
  left:‖U p‖≤ B
  right:‖W p‖≤ B
lemma Controlled.norm {φ:Cn 2→ℝ} (g:Controlled U W p D B)
    (hφ:Vanish φ p n s R J C) (k:ℕ) (hk:1+ k≤ n) (z:ℂ)
    (hz:‖z‖≤‖ham φ p D 1‖) :
    ‖project U W p z‖≤((2*B)^2* loss n R J C)* s^k:=by
  have hb:=(Z8 _).trans g.inv
  have h:=(hφ.at_order hk).2
  rw [norm_iteratedFDeriv_one] at h
  refine (project_le g.left g.right z).trans ?_
  rw [pow_two,Z14 _ (loss _ _ _ _) _,Z14 (2*B) (2*B) _]
  exact Z0 ((hz.trans (ham_le g.inv)).trans
    (Z0 h (by positivity))) (by positivity)
def fee (n:ℕ) (B R J C:ℝ):=(2*B)^2* loss n R J C
lemma horizontal {x:ℝ→ Cn 2} {l r:ℝ} (hl:l≤ r) (hr:r-l≤ B)
    (he:x r= p∧ E (x l)=0∨ x l= p∧ E (x r)=0)
    (hg:∀ t∈ Icc l r,Connection u (x t) K d σ ∧
      Gauge F (field c a K) E U W (x t)∧ Z35 x (field c a K (x t)) t ∧
      Controlled U W (x t) (d (x t)) B ∧
      ∃ e,e≤ B*s∧ Vanish (potential c a d σ) (x t) n e R J C)
    (k:ℕ) (hk:1+ k≤ n) :
    ‖E p‖≤(fee n B R J C* B^k* B)* s^k:=by
  have hb:0≤ B:=le_trans (sub_nonneg.mpr hl) hr
  obtain ⟨e,het,hv⟩:=(hg l ⟨le_rfl,hl⟩).2.2.2.2
  have hf:0≤ fee n B R J C :=
    Z31 (sq_nonneg _) (loss_nonneg _ hv.rad.le hv.slope hv.cap)
  have hj:‖E (x r)- E (x l)‖≤ fee n B R J C*(B*s)^k*(r-l):=by
    refine flow_bound (u:=u) (K:=K) (d:=d) (σ:=σ)
      (c:=c) (a:=a) (F:=F) (U:=U) (W:=W) hl ?_
    intro t ht
    obtain ⟨h,g,hx,hm,w,h₁,h₂⟩:=hg t ht
    exact ⟨h,g,hx,(hm.norm h₂ k hk _ le_rfl).trans
      (Z0 (Z39 h₂.sc h₁ _) hf)⟩
  have eq:‖E (x r)- E (x l)‖=‖E p‖:=by
    rcases he with ⟨h,h'⟩ | ⟨h,h'⟩ <;> simp [h,h']
  rw [eq] at hj
  refine hj.trans ((Z0 hr
    (Z31 hf (pow_nonneg (hv.sc.trans het) k))).trans_eq ?_)
  rw [mul_pow]
  ring
lemma low {Y:Type} [Z2 Y] [Z7 ℝ Y]
    {g:Cn 2→ Y} (h:Vanish g p n s R J C) (hk:1+ m≤ n) :
    ‖Z3 ℝ g p‖≤ loss n R J C* s^m:=by
  rw [← norm_iteratedFDeriv_one]
  exact (h.at_order hk).2
def tariff (m:ℕ) (B R J C:ℝ) :=
  loss (15*m+1) R J C* B+ fee (16*m) B R J C+ B*(B+B)
lemma drift_le (hm:2≤ m) (h:Connection u p K d σ)
    (hg:Controlled U W p (d p) B)
    (hP:‖turn (field c a K) p‖≤ B)
    (hu:‖Z3 ℝ U p‖≤ B) (hw:‖Z3 ℝ W p‖≤ B)
    (hp:Vanish (potential c a d σ) p (16*m) s R J C)
    (he:Vanish E p (15*m+1) s R J C) (hr:ρ^2≤ B*s^(15*m)) :
    ‖drift (field c a K) E U W p ρ‖≤ tariff m B R J C* s^(15*m):=by
  have hb:=(Z8 _).trans hu
  have hv {G:Cn 2→ V} (hG:‖Z3 ℝ G p‖≤ B)
      {z:ℂ} (hz:‖z‖≤1):‖Z3 ℝ G p (vert z)‖≤ B :=
    ((Z3 ℝ G p).le_of_opNorm_le hG _).trans (Z9 hb (vert_le hz))
  have h₁:‖Z3 ℝ E p (turn (field c a K) p)‖ ≤
      loss (15*m+1) R J C* B* s^(15*m):=by
    rw [mul_right_comm]
    exact ((Z3 ℝ E p).le_opNorm _).trans
      (mul_le_mul (low he (by omega)) hP (Z8 _)
        (Z31 (loss_nonneg _ he.rad.le he.slope he.cap) (pow_nonneg he.sc _)))
  have h₂:‖project U W p ((I• curvature (field c a K) (turn (field c a K)) p) 1)‖ ≤
      fee (16*m) B R J C* s^(15*m):=by
    apply hg.norm hp _ (by omega)
    simp [h.bend,Pi.smul_apply]
  have h₃:‖ρ^2•(Z3 ℝ U p (vert 1)+ Z3 ℝ W p (vert I))‖ ≤
      B*(B+B)*s^(15*m):=by
    rw [Z36,Real.norm_eq_abs,Z20 (sq_nonneg ρ),mul_right_comm B]
    exact mul_le_mul hr ((norm_add_le _ _).trans
      (add_le_add (hv hu (by simp)) (hv hw (by simp)))) (Z8 _) ((sq_nonneg _).trans hr)
  unfold drift tariff
  rw [Z36,Real.norm_eq_abs,Z23 (by norm_num:0<(2:ℝ)⁻¹),add_mul,add_mul]
  exact (Z19 (Z8 _) (by norm_num:(2:ℝ)⁻¹≤1)).trans
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃))
end
end Lift
namespace Wall
open Interp
noncomputable section
variable {X:Type} [Z2 X] [Z7 ℝ X]
  {V:Type} [Z2 V] [Z38 ℝ V]
lemma diag2_affine {f:X→ℝ} {v p:X} {L:X →L[ℝ] X}
    (hf:Z6 ℝ 2 f (v+ L p)) (u:X) :
    diag2 (fun y↦f (v+ L y)) p u= diag2 f (v+ L p) (L u):=by
  have hd (q:X):HasFDerivAt (fun y↦v+ L y) L q:=L.hasFDerivAt.const_add _
  have e:Z3 ℝ (fun y↦f (v+ L y)) =ᶠ[𝓝 p]
      fun q↦(Z3 ℝ f (v+ L q)).comp L:=by
    filter_upwards [(hd p).continuousAt.eventually (hf.eventually (by simp))] with q hq
    exact ((hq.differentiableAt (by simp)).hasFDerivAt.comp q (hd q)).fderiv
  have h₁:=((hf.fderiv_right (m:=1) (by norm_num)).differentiableAt
    (by simp)).hasFDerivAt.comp p (hd p)
  rw [diag2,e.fderiv_eq]
  erw [(h₁.clm_comp (hasFDerivAt_const L p)).fderiv]
  simp [diag2]
def zoom (a:ℝ) (z:ℝ × ℝ) (u:ℝ × ℝ→ V→ℝ) (y:ℝ × ℝ):=u (z+ a• y)
variable {a ρ K:ℝ} {z y:ℝ × ℝ} {v:V} {u:ℝ × ℝ→ V→ℝ} {E g S T:V→ V}
lemma zoom_acts (h:Z6 ℝ 2 (Function.uncurry u) (z+ a• y,v)) :
    Z6 ℝ 2 (Function.uncurry (zoom a z u)) (y,v) ∧
    normalForm (a• E) (a^2• g) (a• S) (a• T) (zoom a z u) y v =
      a^2* normalForm E g S T u (z+ a• y) v:=by
  let X:=(ℝ × ℝ) × V
  let L:X →L[ℝ] X:=(a• ContinuousLinearMap.fst ℝ (ℝ × ℝ) V).prod
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) V)
  let p:X:=(y,v)
  let b:X:=(z,0)
  let f:=Function.uncurry u
  have hp:b+ L p=(z+ a• y,v):=by
    change (z+a• y,0+v)= _
    rw [zero_add]
  have hf:Z6 ℝ 2 f (b+ L p):=by rwa [hp]
  have he:Function.uncurry (zoom a z u)= fun q:X↦f (b+ L q):=by
    ext q
    change u (z+a• q.1) q.2= u (z+a• q.1) (0+q.2)
    rw [zero_add]
  refine ⟨?_,?_⟩
  · rw [he]
    exact ContDiffAt.comp (g:=f) (f:=fun q↦b+L q) p hf (by fun_prop)
  have hd:HasFDerivAt (fun q↦b+ L q) L p:=L.hasFDerivAt.const_add _
  have h₁:Z3 ℝ (Function.uncurry (zoom a z u)) p =
      (Z3 ℝ f (z+a• y,v)).comp L:=by
    rw [he,← hp]
    exact ((hf.differentiableAt (by simp)).hasFDerivAt.comp p hd).fderiv
  have h₂ (d:ℝ × ℝ) (e:V):diag2 (Function.uncurry (zoom a z u)) (y,v)
      (d,a• e)= a^2* diag2 f (z+a• y,v) (d,e):=by
    change diag2 _ p _= _
    rw [he,diag2_affine hf,hp,show L (d,a• e)= a•(d,e) from rfl]
    simp only [diag2,map_smul,smul_apply,smul_eq_mul]
    ring
  have h₀:=h₂ (1,0) 0
  rw [smul_zero] at h₀
  simp only [normalForm,Pi.smul_apply,h₀,h₂]
  change _+2* Z3 ℝ (Function.uncurry (zoom a z u)) p _= _
  rw [h₁,ContinuousLinearMap.comp_apply,
    show L (0,a^2• g v)= a^2•((0,g v):X) by
      change (a•(0:ℝ × ℝ),a^2• g v)= _
      simp,map_smul,smul_eq_mul]
  unfold f
  ring
lemma Round.zoom (h:Round E S T v ρ K) (ha:0≤ a) :
    Round (a• E) (a• S) (a• T) v (a*ρ) K:=by
  have aux (X:V→ V) (hX:‖X v‖≤ K*ρ):‖(a• X) v‖≤ K*(a*ρ):=by
    rw [Pi.smul_apply,Z36,Real.norm_eq_abs,Z20 ha,mul_left_comm]
    exact Z0 hX ha
  refine ⟨Z31 ha h.nonneg,h.large,aux _ h.err,aux _ h.left,aux _ h.right,?_⟩
  intro w hw
  obtain ⟨s,t,hb,he⟩:=h.reach w hw
  refine ⟨s,t,hb,?_⟩
  rw [mul_smul,← he,beam,beam,smul_add,Pi.smul_apply,Pi.smul_apply,
    smul_comm a s,smul_comm a t]
variable [Z30 ℝ V]
  {n m:ℕ} {D:Set V} {s root f:V→ℝ} {R J C B L Λ H τ lo:ℝ}
def tax (m:ℕ) (R J C:ℝ) :=
  max (loss (8*m) R J C ^ 2) (loss (15*m) R J C)
lemma zoom_local (ha:0≤ a) (ha':a≤1) (hm:2^n≤ m)
    (hu:∀ v∈ D,Z6 ℝ 2 (Function.uncurry u) (z+a• y,v))
    (hop:∀ v∈ D,Round E S T v (root v) K∧ lo≤ a* root v ∧
      normalForm E g S T u (z+a• y) v= f v)
    (hs:∀ v∈ D,(s v)^(8*m)≤ root v)
    (hr:∀ v∈ D,∀ w∈ D,a*root v≤ a*root w+ L)
    (he:∀ v∈ D,∀ X,X= E∨ X= S∨ X= T→ Vanish X v (8*m) (s v) R J C)
    (hg:∀ v∈ D,Vanish g v (15*m) (s v) R J C)
    (hf:∀ v∈ D,∀ k:ℕ,k≤2^n→ Z6 ℝ k f v ∧
      ‖Z10 ℝ k f v‖≤ B*H^τ*Λ^k) :
    LocalEq (zoom a z u) y D n K (tax m R J C) L B H τ Λ lo:=by
  refine ⟨fun v hv↦(zoom_acts (E:=E) (g:=g) (S:=S) (T:=T) (hu v hv)).1,
    a• E,a^2• g,a• S,a• T,fun v↦a* root v,a^2• f,?_,hr,?_⟩
  · intro v hv
    obtain ⟨hrd,hl,huv⟩:=hop v hv
    exact ⟨hrd.zoom ha,hl,(zoom_acts (hu v hv)).2.trans (congrArg (a^2 * ·) huv)⟩
  intro v hv k hk
  have hz:=hs v hv
  have mul {d:ℝ} (hd:d≤ tax m R J C) :
      d*(a* root v)^(1.75:ℝ)≤ tax m R J C*(a* root v)^(1.75:ℝ) :=
    Z1 hd
      (Real.rpow_nonneg (Z31 ha (hop v hv).1.nonneg) _)
  refine ⟨?_,?_,?_⟩
  · have hx (X:V→ V) (hX:X= E∨ X= S∨ X= T) :
        Z6 ℝ (↑k) (a• X) v ∧
        ‖Z10 ℝ k (a• X) v‖^2≤ tax m R J C*(a*root v)^(1.75:ℝ):=by
      obtain ⟨hd,hb⟩:=(he v hv X hX).speed (hk.trans hm) hz ha ha'
      exact ⟨hd,hb.trans (mul (Z24 _ _))⟩
    rintro X (rfl|rfl|rfl)
    · exact hx E (.inl rfl)
    · exact hx S (.inr (.inl rfl))
    · exact hx T (.inr (.inr rfl))
  · obtain ⟨hd,hb⟩:=(hg v hv).drift (hk.trans hm) hz ha ha'
    exact ⟨hd,hb.trans (mul (Z26 _ _))⟩
  obtain ⟨hd,hb⟩:=hf v hv k hk
  refine ⟨contDiffAt_const.smul hd,?_⟩
  rw [iteratedFDeriv_const_smul_apply hd,Z36,Real.norm_eq_abs,Z20 (sq_nonneg _)]
  exact (Z19 (Z8 _) (pow_le_one₀ ha ha')).trans hb
end
end Wall

namespace Evolution
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/mo-176743.lean#L320-L426 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/statements/mo-176743.lean
open scoped BigOperators ContDiff Manifold Topology NNReal
open Set Filter Function Metric
section
universe u
variable {K:Type*} {E F:Type u} [TopologicalSpace K] [CompactSpace K]
  [Z2 E] [Z7 ℝ E] [Z30 ℝ E]
  [Z2 F] [Z7 ℝ F]
private def postcompose (f:E→ F) (hf:Continuous f) (u:C(K,E)):C(K,F) :=
  (⟨f,hf⟩:C(E,F)).comp u
private noncomputable def pointwiseApply :
    C(K,E →L[ℝ] F) →L[ℝ] C(K,E) →L[ℝ] C(K,F):=by
  let L:C(K,E →L[ℝ] F) →ₗ[ℝ] C(K,E) →ₗ[ℝ] C(K,F) :=
    LinearMap.mk₂ ℝ (fun A u↦⟨fun k↦A k (u k),A.continuous.clm_apply u.continuous⟩)
      (fun A B u↦by ext k; rfl)
      (fun a A u↦by ext k; rfl)
      (fun A u v↦by ext k; exact (A k).map_add (u k) (v k))
      (fun a A u↦by ext k; exact (A k).map_smul a (u k))
  refine LinearMap.mkContinuous₂ (σ₁₃:=RingHom.id ℝ) (σ₂₃:=RingHom.id ℝ)
    (E:=C(K,E →L[ℝ] F)) (F:=C(K,E)) (G:=C(K,F)) L 1 ?_
  intro A u
  rw [one_mul]
  refine (ContinuousMap.norm_le (L A u) (Z31 (Z8 A) (Z8 u))).2 fun k ↦ ?_
  change ‖A k (u k)‖≤ _
  exact ((A k).le_opNorm (u k)).trans
    (mul_le_mul (A.norm_coe_le_norm k) (u.norm_coe_le_norm k) (Z8 _) (Z8 _))
omit [Z30 ℝ E] in
private lemma pointwiseApply_apply (A:C(K,E →L[ℝ] F)) (u:C(K,E)) (k:K) :
    (pointwiseApply A u) k= A k (u k):=rfl
private lemma postcompose_hasFDerivAt {f:E→ F} (hf:Z4 ℝ 1 f) (u:C(K,E)) :
    HasFDerivAt (postcompose f hf.continuous)
      (pointwiseApply (postcompose (Z3 ℝ f) (hf.continuous_fderiv (by simp)) u)) u:=by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  let S:=Z13 (0:E) (‖u‖+1)
  have huc:=(Z28 (0:E) (‖u‖+1)).uniformContinuousOn_of_continuous
    (hf.continuous_fderiv (by simp)).continuousOn
  obtain ⟨δ,hδ,hclose⟩:=Metric.uniformContinuousOn_iff.mp huc ε hε
  filter_upwards [Metric.ball_mem_nhds (0:C(K,E)) (lt_min hδ Z25)] with h hh
  have hh':‖h‖< min δ 1:=by simpa [mem_ball,Z5] using hh
  refine (ContinuousMap.norm_le _ (Z31 hε.le (Z8 _))).2 fun k ↦ ?_
  let v:=u k
  have hv:v∈ S:=by
    rw [Z15]
    linarith [u.norm_coe_le_norm k]
  have hlocal:ball v (min δ 1)⊆ S:=by
    intro z hz
    rw [mem_ball,Z5,lt_min_iff] at hz
    rw [Z15]
    linarith [Z18 z v,u.norm_coe_le_norm k]
  let g:E→ F:=fun z↦f z- Z3 ℝ f v z
  have hg (z:E):HasFDerivAt g (Z3 ℝ f z- Z3 ℝ f v) z :=
    ((hf.differentiable (by simp) z).hasFDerivAt).sub (ContinuousLinearMap.hasFDerivAt _)
  have hb (z:E) (hz:z∈ ball v (min δ 1)) :
      ‖Z3 ℝ f z- Z3 ℝ f v‖≤ε:=by
    rw [mem_ball,lt_min_iff] at hz
    have hc:=hclose z (hlocal (mem_ball.mpr (lt_min hz.1 hz.2))) v hv hz.1
    exact (by simpa only [Z5] using hc:‖Z3 ℝ f z- Z3 ℝ f v‖<ε).le
  have he:v+ h k∈ ball v (min δ 1):=by
    simpa only [mem_ball,Z5,add_sub_cancel_left] using
      (h.norm_coe_le_norm k).trans_lt hh'
  have hm:=(convex_ball v (min δ 1)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _↦(hg z).hasFDerivWithinAt) hb
    (mem_ball_self (lt_min hδ Z25)) he
  simp only [ContinuousMap.sub_apply,pointwiseApply_apply,postcompose,ContinuousMap.comp_apply,
    ContinuousMap.add_apply,ContinuousMap.coe_mk]
  change ‖f (v+ h k)- f v- Z3 ℝ f v (h k)‖≤ε*‖h‖
  have hrew:g (v+ h k)- g v= f (v+ h k)- f v- Z3 ℝ f v (h k):=by
    dsimp [g]
    rw [map_add]
    abel
  rw [hrew,add_sub_cancel_left] at hm
  exact hm.trans (Z0 (h.norm_coe_le_norm k) hε.le)
private lemma postcompose_contDiff_nat {m:ℕ} {f:E→ F} (hf:Z4 ℝ m f) :
    Z4 ℝ m (postcompose (K:=K) f hf.continuous):=by
  induction m generalizing F with
  | zero =>
    apply contDiff_zero.mpr
    exact (⟨f,hf.continuous⟩:C(E,F)).continuous_postcomp
  | succ m ih =>
    have heq:((m+1:ℕ):ℕ∞ω)=(m:ℕ∞ω)+1:=by simp
    simp only [heq,contDiff_succ_iff_fderiv]
    have hf₁:Z4 ℝ 1 f:=hf.of_le (by simp)
    refine ⟨fun u↦(postcompose_hasFDerivAt hf₁ u).differentiableAt,?_,?_⟩
    · simp
    · have hfd:Z4 ℝ m (Z3 ℝ f):=hf.fderiv_right (by simpa only [← heq] using (le_rfl:((m+1:ℕ):ℕ∞ω)≤(m+1:ℕ)))
      convert pointwiseApply.contDiff.comp (ih hfd) using 1
      funext u
      exact (postcompose_hasFDerivAt hf₁ u).fderiv
private lemma postcompose_contDiff {f:E→ F} (hf:Z4 ℝ ∞ f) :
    Z4 ℝ ∞ (postcompose (K:=K) f hf.continuous):=by
  apply contDiff_infty.mpr
  intro m
  exact postcompose_contDiff_nat (contDiff_infty.mp hf m)
end
section
variable {A B:Type*} [Z2 A] [Z7 ℝ A] [CompleteSpace A]
  [Z2 B] [Z7 ℝ B] [CompleteSpace B]
private lemma smooth_contractingFixedPoint {U:Set A} (hU:IsOpen U) {P:A × B→ B}
    (hP:Z4 ℝ ∞ P)
    (hC:∀ a∈ U,∃ k:ℝ≥0,ContractingWith k (fun b↦P (a,b))) :
    ∃ Y:A→ B,ContDiffOn ℝ ∞ Y U∧∀ a∈ U,IsFixedPt (fun b↦P (a,b)) (Y a):=by
  classical
  have hex (a:A) (ha:a∈ U):∃ b,IsFixedPt (fun b↦P (a,b)) b:=by
    obtain ⟨k,hk⟩:=hC a ha
    exact ⟨hk.fixedPoint _,hk.fixedPoint_isFixedPt⟩
  let Y (a:A):B:=if ha:a∈ U then (hex a ha).choose else 0
  have hy (a:A) (ha:a∈ U):IsFixedPt (fun b↦P (a,b)) (Y a):=by
    simpa only [Y,dif_pos ha] using (hex a ha).choose_spec
  refine ⟨Y,hU.contDiffOn_iff.mpr ?_,hy⟩
  intro a ha
  let b:=Y a
  let S:A × B→ B:=fun ab↦ab.2- P ab
  have hS:Z6 ℝ ∞ S (a,b):=(contDiff_snd.sub hP).contDiffAt
  have hD:(Z3 ℝ S (a,b) ∘L ContinuousLinearMap.inr ℝ A B).IsInvertible:=by
    have he:Z3 ℝ S (a,b) ∘L ContinuousLinearMap.inr ℝ A B =
        1- Z3 ℝ (fun y↦P (a,y)) b:=by
      have hslice:=(hS.differentiableAt (by simp)).hasFDerivAt.comp b (hasFDerivAt_prodMk_right a b)
      have hd:=((hP.differentiable (by simp) (a,b)).hasFDerivAt.comp b
        (hasFDerivAt_prodMk_right a b))
      have hid:HasFDerivAt (fun y:B↦y) (1:B →L[ℝ] B) b:=hasFDerivAt_id b
      change HasFDerivAt (fun y:B↦y- P (a,y)) _ b at hslice
      rw [← hslice.fderiv]
      exact (hid.sub hd.differentiableAt.hasFDerivAt).fderiv
    rw [he]
    obtain ⟨k,hk⟩:=hC a ha
    have hnorm:=norm_fderiv_le_of_lipschitz ℝ (x₀:=b) hk.2
    have hlt:(k:ℝ)<1:=by exact_mod_cast hk.1
    obtain ⟨u,hu⟩:=isUnit_one_sub_of_norm_lt_one (hnorm.trans_lt hlt)
    exact ⟨ContinuousLinearEquiv.ofUnit u,hu⟩
  have hn:(∞ : ℕ∞ω)≠0:=by simp
  apply (hS.contDiffAt_implicitFunction hn hD).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds ha,hS.eventually_apply_implicitFunction hn hD] with a' ha' h'
  obtain ⟨k,hk⟩:=hC a' ha'
  apply hk.fixedPoint_unique' (hy a' ha')
  change P (a',hS.implicitFunction hn hD a')= hS.implicitFunction hn hD a'
  have hz:S (a,b)=0:=sub_eq_zero.mpr (hy a ha).symm
  exact (sub_eq_zero.mp (h'.trans hz)).symm
end
section
variable {E:Type*} [Z2 E] [Z7 ℝ E]
private noncomputable def extendCurve (u:C(unitInterval,E)):ℝ→ E :=
  u∘ projIcc 0 1 Z21
omit [Z7 ℝ E] in
private lemma extendCurve_continuous (u:C(unitInterval,E)) :
    Continuous (extendCurve u) :=
  u.continuous.comp continuous_projIcc
private noncomputable def curvePrimitive:C(unitInterval,E) →L[ℝ] C(unitInterval,E):=by
  let L:C(unitInterval,E) →ₗ[ℝ] C(unitInterval,E) :=
    { toFun:=fun u ↦
        ⟨fun s ↦ ∫ r in 0..(s:ℝ),extendCurve u r,
          (intervalIntegral.continuous_primitive
            (fun a b↦(extendCurve_continuous u).intervalIntegrable a b) 0).comp
              continuous_subtype_val⟩
      map_add':=fun u v↦by
        ext s
        exact intervalIntegral.integral_add
          ((extendCurve_continuous u).intervalIntegrable _ _)
          ((extendCurve_continuous v).intervalIntegrable _ _)
      map_smul':=fun c u↦by
        ext s
        exact intervalIntegral.integral_smul c (extendCurve u) }
  exact L.mkContinuous 1 fun u↦by
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (Z8 _)).2 fun s ↦ ?_
    change ‖∫ r in 0..(s:ℝ),extendCurve u r‖≤‖u‖
    have hb (r:ℝ) (_:r∈ uIoc 0 (s:ℝ)):‖extendCurve u r‖≤‖u‖ :=
      u.norm_coe_le_norm _
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans (by
      rw [sub_zero,Z20 s.2.1]
      exact Z9 (Z8 _) s.2.2)
end
section
variable {E:Type*} [Z2 E] [Z7 ℝ E] [Z30 ℝ E]
private noncomputable def normalizedPicard {V:E→ E} (hV:Continuous V)
    (p:ℝ × E) (u:C(unitInterval,E)):C(unitInterval,E) :=
  ContinuousLinearMap.const ℝ unitInterval p.2 +
    p.1• curvePrimitive (postcompose V hV u)
omit [Z30 ℝ E] in
private lemma normalizedPicard_apply {V:E→ E} (hV:Continuous V)
    (p:ℝ × E) (u:C(unitInterval,E)) (s:unitInterval) :
    normalizedPicard hV p u s= p.2+ p.1 • ∫ r in 0..(s:ℝ),V (extendCurve u r):=rfl
private lemma normalizedPicard_contDiff {V:E→ E} (hV:Z4 ℝ ∞ V) :
    Z4 ℝ ∞ (fun z:(ℝ × E) × C(unitInterval,E)↦normalizedPicard hV.continuous z.1 z.2) :=
  by
    unfold normalizedPicard
    refine ContDiff.add ?_ ?_
    · let L:E →L[ℝ] C(unitInterval,E):=ContinuousLinearMap.const ℝ unitInterval
      exact L.contDiff.comp contDiff_fst.snd
    · exact contDiff_fst.fst.smul (curvePrimitive.contDiff.comp
        ((postcompose_contDiff hV).comp contDiff_snd))
omit [Z30 ℝ E] in
private lemma normalizedPicard_iterate_bound {V:E→ E} {K:ℝ≥0} (hV:LipschitzWith K V)
    (p:ℝ × E) (u v:C(unitInterval,E)) (m:ℕ) (s:unitInterval) :
    dist (((normalizedPicard hV.continuous p)^[m] u) s)
        (((normalizedPicard hV.continuous p)^[m] v) s) ≤
      (‖p.1‖*(K:ℝ))^ m*(s:ℝ)^ m/ m.factorial* dist u v:=by
  induction m generalizing s with
  | zero =>
    simpa using ContinuousMap.dist_apply_le_dist (f:=u) (g:=v) s
  | succ m ih =>
    let f:=V∘ extendCurve ((normalizedPicard hV.continuous p)^[m] u)
    let g:=V∘ extendCurve ((normalizedPicard hV.continuous p)^[m] v)
    have hf:Continuous f:=hV.continuous.comp (extendCurve_continuous _)
    have hg:Continuous g:=hV.continuous.comp (extendCurve_continuous _)
    let A:ℝ:=(K:ℝ)*((‖p.1‖*(K:ℝ))^ m/ m.factorial)* dist u v
    rw [iterate_succ_apply',iterate_succ_apply',normalizedPicard_apply,normalizedPicard_apply,
      Z5,add_sub_add_left_eq_sub,← smul_sub,Z36]
    change ‖p.1‖*‖(∫ r in 0..(s:ℝ),f r) - ∫ r in 0..(s:ℝ),g r‖≤ _
    rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    have hb:‖∫ r in 0..(s:ℝ),f r- g r‖ ≤ ∫ r in 0..(s:ℝ),A* r^ m:=by
      apply intervalIntegral.norm_integral_le_of_norm_le s.2.1 _ (Continuous.intervalIntegrable (by fun_prop) _ _)
      exact Filter.Eventually.of_forall fun r hr↦by
        have hs:r∈ Icc (0:ℝ) 1:=⟨hr.1.le,hr.2.trans s.2.2⟩
        rw [← Z5]
        refine (hV.dist_le_mul _ _).trans ?_
        simp only [extendCurve,Function.comp_apply,projIcc_of_mem _ hs]
        dsimp [A]
        have B:=Z0 (ih ⟨r,hs⟩) K.coe_nonneg
        change _≤(K:ℝ)*((‖p.1‖*(K:ℝ))^ m* r^ m/ m.factorial* dist u v) at B
        exact B.trans_eq (by simp only [Real.norm_eq_abs]; ring)
    refine (Z0 hb (Z8 _)).trans_eq ?_
    rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (Nat.succ_ne_zero m),
      sub_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ (‖p.1‖*(K:ℝ))]
    dsimp [A]
    field_simp
omit [Z30 ℝ E] in
private lemma normalizedPicard_iterate_contracts {V:E→ E} {K:ℝ≥0}
    (hV:LipschitzWith K V) {T:ℝ} (hT:0≤ T) :
    ∃ m:ℕ,∃ k:ℝ≥0,∀ p:ℝ × E,‖p.1‖≤ T →
      ContractingWith k (normalizedPicard hV.continuous p)^[m]:=by
  obtain ⟨m,hm⟩:=(FloorSemiring.tendsto_pow_div_factorial_atTop (T*(K:ℝ))).eventually
    (gt_mem_nhds Z25) |>.exists
  let k:ℝ≥0:=⟨(T*(K:ℝ))^ m/ m.factorial,by positivity⟩
  refine ⟨m,k,fun p hp↦⟨hm,LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩⟩
  rw [ContinuousMap.dist_le]
  · intro s
    refine (normalizedPicard_iterate_bound hV p u v m s).trans ?_
    change _≤(T*(K:ℝ))^ m/ m.factorial* dist u v
    have hs:(s:ℝ)^ m≤1:=by
      simpa using (Z39 s.2.1 s.2.2 m)
    calc
      _≤(T*(K:ℝ))^ m*1/ m.factorial* dist u v:=by gcongr; exact pow_nonneg s.2.1 _
      _= _:=by rw [mul_one]
  · positivity
private lemma normalizedPicard_iterate_contDiff {V:E→ E} (hV:Z4 ℝ ∞ V) (m:ℕ) :
    Z4 ℝ ∞ (fun z:(ℝ × E) × C(unitInterval,E) ↦
      ((normalizedPicard hV.continuous z.1)^[m]) z.2):=by
  induction m with
  | zero => exact contDiff_snd
  | succ m ih =>
    simpa only [iterate_succ_apply',Function.comp_def] using
      (normalizedPicard_contDiff hV).comp (contDiff_fst.prodMk ih)
private lemma smooth_normalized_solution {V:E→ E} (hV:Z4 ℝ ∞ V)
    {K:ℝ≥0} (hK:LipschitzWith K V) :
    ∃ Y:ℝ × E→ C(unitInterval,E),Z4 ℝ ∞ Y ∧
      ∀ p,IsFixedPt (normalizedPicard hV.continuous p) (Y p):=by
  classical
  have hex (p:ℝ × E):∃! u,IsFixedPt (normalizedPicard hV.continuous p) u:=by
    obtain ⟨m,k,hc⟩:=normalizedPicard_iterate_contracts hK (Z8 p.1)
    have h:=hc p le_rfl
    refine ⟨h.fixedPoint _,h.isFixedPt_fixedPoint_iterate,fun v hv ↦ ?_⟩
    exact h.fixedPoint_unique (hv.iterate m)
  choose Y hY huniq using hex
  refine ⟨Y,contDiff_iff_contDiffAt.mpr fun p ↦ ?_,hY⟩
  let T:=‖p.1‖+1
  let U:Set (ℝ × E):={q | ‖q.1‖< T}
  have hU:IsOpen U:=isOpen_lt continuous_fst.norm continuous_const
  have hpU:p∈ U:=by exact lt_add_one ‖p.1‖
  obtain ⟨m,k,hc⟩:=normalizedPicard_iterate_contracts hK (show 0≤ T from add_nonneg (Z8 _) Z21)
  obtain ⟨Z,hZ,hfix⟩:=smooth_contractingFixedPoint hU (normalizedPicard_iterate_contDiff hV m)
    (fun q hq↦⟨k,hc q (le_of_lt hq)⟩)
  apply ((hU.contDiffOn_iff.mp hZ) hpU).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hpU] with q hq
  exact (hc q (le_of_lt hq)).fixedPoint_unique' ((hY q).iterate m) (hfix q hq)
end
section
variable {E:Type*} [Z2 E] [Z7 ℝ E] [Z30 ℝ E]
private lemma smooth_euclidean_flow {V:E→ E} (hV:Z4 ℝ ∞ V)
    {K:ℝ≥0} (hK:LipschitzWith K V) :
    ∃ F:ℝ × E→ E,Z4 ℝ ∞ F∧(∀ x,F (0,x)= x) ∧
      (∀ t x,Z35 (fun s↦F (s,x)) (V (F (t,x))) t) ∧
      ∀ s t x,F (s+ t,x)= F (s,F (t,x)):=by
  obtain ⟨Y,hY,hfix⟩:=smooth_normalized_solution hV hK
  let F (tx:ℝ × E):=Y tx 1
  have hF:Z4 ℝ ∞ F:=by
    let L:C(unitInterval,E) →L[ℝ] E:=ContinuousMap.evalCLM ℝ (1:unitInterval)
    exact L.contDiff.comp hY
  have heq (a:ℝ) (x:E) (s:unitInterval) :
      Y (a,x) s= x+ a • ∫ r in 0..(s:ℝ),V (extendCurve (Y (a,x)) r) :=
    congrArg (fun u:C(unitInterval,E)↦u s) (hfix (a,x)).eq.symm
  have hzero (x:E):F (0,x)= x:=by
    simpa [F] using heq 0 x 1
  have hscale (a:ℝ) (x:E) (s:unitInterval):F (a* s,x)= Y (a,x) s:=by
    let g (t:unitInterval):unitInterval :=
      ⟨(s:ℝ)* t,Z31 s.2.1 t.2.1,
        (Z0 t.2.2 s.2.1).trans (by simpa using s.2.2)⟩
    have hg:Continuous g:=(continuous_const.mul continuous_subtype_val).subtype_mk _
    let w:C(unitInterval,E):=(Y (a,x)).comp ⟨g,hg⟩
    have hw:IsFixedPt (normalizedPicard hV.continuous (a*(s:ℝ),x)) w:=by
      ext t
      rw [normalizedPicard_apply]
      change x+(a*(s:ℝ))•(∫ r in 0..(t:ℝ),V (extendCurve w r)) =
        Y (a,x) (g t)
      rw [heq a x (g t),mul_smul]
      congr 2
      change (s:ℝ)•(∫ r in 0..(t:ℝ),V (extendCurve w r)) =
        ∫ r in 0..(s:ℝ)* t,V (extendCurve (Y (a,x)) r)
      have hi:=intervalIntegral.smul_integral_comp_mul_left
        (f:=fun r↦V (extendCurve (Y (a,x)) r)) (a:=0) (b:=(t:ℝ)) (s:ℝ)
      rw [mul_zero] at hi
      rw [← hi]
      congr 1
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le t.2.1] at hr
      have hr':r∈ Icc (0:ℝ) 1:=⟨hr.1,hr.2.trans t.2.2⟩
      have hsr:(s:ℝ)* r∈ Icc (0:ℝ) 1:=(g ⟨r,hr'⟩).2
      simp only [Function.comp_apply,extendCurve,projIcc_of_mem _ hr',projIcc_of_mem _ hsr,
        w,ContinuousMap.comp_apply,ContinuousMap.coe_mk]
      rfl
    obtain ⟨m,k,hc⟩:=normalizedPicard_iterate_contracts hK (Z8 (a*(s:ℝ)))
    have h:=(hc (a*(s:ℝ),x) le_rfl).fixedPoint_unique'
      ((hfix (a*(s:ℝ),x)).iterate m) (hw.iterate m)
    change Y (a*(s:ℝ),x) 1= _
    rw [h]
    have hg1:g 1= s:=Subtype.ext (mul_one _)
    exact congrArg (Y (a,x)) hg1
  have hscaled (a:ℝ) (x:E) (s:unitInterval) :
      HasDerivWithinAt (fun r:ℝ↦F (a* r,x)) (a• V (F (a* s,x))) (Icc 0 1) s:=by
    let v:=V∘ extendCurve (Y (a,x))
    have hv:Continuous v:=hV.continuous.comp (extendCurve_continuous _)
    have hd:=intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 s)
      (hv.stronglyMeasurableAtFilter _ _) hv.continuousAt
    have hh:=(hd.const_smul a).const_add x
    have hs:v s= V (F (a* s,x)):=by
      rw [hscale]
      simp only [v,extendCurve,Function.comp_apply,projIcc_val]
    rw [hs] at hh
    apply hh.hasDerivWithinAt.congr
    · intro r hr
      exact (hscale a x ⟨r,hr⟩).trans (heq a x ⟨r,hr⟩)
    · exact (hscale a x s).trans (heq a x s)
  have hder (t:ℝ) (x:E):Z35 (fun s↦F (s,x)) (V (F (t,x))) t:=by
    by_cases ht:t=0
    · subst t
      have h:=hscaled 1 x (0:unitInterval)
      change HasDerivWithinAt (fun r:ℝ↦F (1* r,x)) (1• V (F (1*0,x)))
        (Icc 0 1) 0 at h
      simp only [one_smul,one_mul] at h
      have hslice:Z4 ℝ ∞ (fun r:ℝ↦F (r,x)) :=
        hF.comp (contDiff_id.prodMk (Z12 (c:=x)))
      have hd:DifferentiableAt ℝ (fun s↦F (s,x)) 0 :=
        hslice.differentiable (by simp) 0
      have hu:UniqueDiffWithinAt ℝ (Icc (0:ℝ) 1) 0 :=
        (uniqueDiffOn_Icc Z25) _ ⟨le_rfl,Z21⟩
      rw [← h.derivWithin hu,hd.derivWithin hu]
      exact hd.hasDerivAt
    · let a:=2* t
      let s:unitInterval:=⟨1/2,by norm_num⟩
      have ha:a≠0:=mul_ne_zero (by norm_num) ht
      have hs:t/ a=(s:ℝ):=by dsimp [a,s]; field_simp
      have ht':a*(s:ℝ)= t:=by rw [← hs]; field_simp
      have hd:=(hscaled a x s).hasDerivAt
        (Icc_mem_nhds (show 0<(s:ℝ) by norm_num [s]) (show (s:ℝ)<1 by norm_num [s]))
      rw [ht'] at hd
      have hh:=(hs.symm ▸ hd).scomp t ((hasDerivAt_id t).div_const a)
      have he:(1/ a:ℝ)• a• V (F (t,x))= V (F (t,x)):=by
        rw [smul_smul,one_div,inv_mul_cancel₀ ha,one_smul]
      rw [he] at hh
      convert hh using 1
      funext r
      change F (r,x)= F (a*(r/ a),x)
      congr 1
      field_simp
  refine ⟨F,hF,hzero,hder,fun s t x ↦ ?_⟩
  have he:(fun r:ℝ↦F (r+ t,x))= fun r↦F (r,F (t,x)):=by
    apply ODE_solution_unique_univ (v:=fun _ z↦V z) (s:=fun _↦univ)
      (t₀:=0) (fun _↦hK.lipschitzOnWith)
    · intro r
      refine ⟨?_,mem_univ _⟩
      simpa only [one_smul,Function.comp_def,id_eq] using (hder (r+ t) x).scomp r ((hasDerivAt_id r).add_const t)
    · exact fun r↦⟨hder r _,mem_univ _⟩
    · simp [hzero]
  exact congrFun he s
end
open scoped NNReal
variable {X:Type} [Z2 X] [Z7 ℝ X] [Z30 ℝ X]
    {P:X→ X} {F:ℝ × X→ X}
structure Flow (P:X→ X) (F:ℝ × X→ X):Prop where
  reg:Z4 ℝ ∞ F
  zero:∀ x,F (0,x)= x
  vel:∀ t x,Z35 (fun s↦F (s,x)) (P (F (t,x))) t
  group:∀ s t x,F (s+t,x)= F (s,F (t,x))
lemma exist_flow {K:ℝ≥0} (hp:Z4 ℝ ∞ P) (hk:LipschitzWith K P) :
    ∃ F:ℝ × X→ X,Flow P F:=by
  obtain ⟨F,h,j,k,l⟩:=smooth_euclidean_flow hp hk
  exact ⟨F,h,j,k,l⟩
end Evolution
namespace Evolution
noncomputable section
variable {X Y Z:Type} [Z2 X] [Z7 ℝ X]
  [Z2 Y] [Z7 ℝ Y] [Z2 Z] [Z7 ℝ Z]
  {f:X→ Y} {g:X→ Z} {x:X} {A B T:ℝ} {n:ℕ}
lemma smooth_order (i:ℕ):(i:ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top:(i:ℕ∞) ≤ ⊤)
structure Jet (f:X→ Y) (x:X) (n:ℕ) (A:ℝ):Prop where
  reg:Z4 ℝ ∞ f
  bound:∀ i:ℕ,i≤ n→‖Z10 ℝ i f x‖≤ A
lemma Jet.val (h:Jet f x n A):‖f x‖≤ A:=by simpa using h.bound 0 (Nat.zero_le _)
lemma Jet.nonneg (h:Jet f x n A):0≤ A:=le_trans (Z8 _) h.val
lemma Jet.enlarge (h:Jet f x n A) (he:A≤ B):Jet f x n B :=
  ⟨h.reg,fun i hi↦(h.bound i hi).trans he⟩
lemma Jet.lower (h:Jet f x (n+1) A):Jet f x n A :=
  ⟨h.reg,fun i hi↦h.bound i (by omega)⟩
lemma Jet.der (h:Jet f x (n+1) A):Jet (Z3 ℝ f) x n A:=by
  refine ⟨h.reg.fderiv_right (by simp),fun i hi ↦ ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact h.bound _ (by omega)
lemma Jet.pair (h:Jet f x n A) (k:Jet g x n A) :
    Jet (fun y↦(f y,g y)) x n A:=by
  refine ⟨h.reg.prodMk k.reg,fun i hi ↦ ?_⟩
  rw [iteratedFDeriv_prodMk h.reg.contDiffAt k.reg.contDiffAt (i:=i) (smooth_order i),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le (h.bound _ hi) (k.bound _ hi)
lemma Jet.post (L:Y →L[ℝ] Z) (hL:‖L‖≤1) (h:Jet f x n A) :
    Jet (L∘ f) x n A:=by
  refine ⟨L.contDiff.comp h.reg,fun i hi ↦ ?_⟩
  exact (L.norm_iteratedFDeriv_comp_left h.reg.contDiffAt (n:=i) (smooth_order i)).trans
    ((Z19 (Z8 _) hL).trans (h.bound i hi))
lemma Jet.pre (L:Z →L[ℝ] X) (hL:‖L‖≤1) {z:Z} (h:Jet f (L z) n A) :
    Jet (f∘ L) z n A:=by
  refine ⟨h.reg.comp L.contDiff,fun i hi ↦ ?_⟩
  rw [L.iteratedFDeriv_comp_right h.reg _ (i:=i) (smooth_order i)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact (Z9 (Z8 _) (pow_le_one₀ (Z8 _) hL)).trans
    (h.bound i hi)
lemma linear (L:X →L[ℝ] Y) (hL:‖L‖≤ A) (hx:‖L x‖≤ A):Jet L x n A:=by
  refine ⟨L.contDiff,fun i hi ↦ ?_⟩
  rcases i with _|i
  · simpa using hx
  rw [← norm_iteratedFDeriv_fderiv,show Z3 ℝ (⇑L)= fun _↦L from
    funext fun _↦L.hasFDerivAt.fderiv]
  rcases i with _|i
  · simpa using hL
  simp [iteratedFDeriv_succ_const,(Z8 _).trans hL]
lemma Jet.bilinear {W:Type} [Z2 W] [Z7 ℝ W]
    (L:Y →L[ℝ] Z →L[ℝ] W) (hL:‖L‖≤1) (h:Jet f x n A) (k:Jet g x n B) :
    Jet (fun z↦L (f z) (g z)) x n (2^n*A*B):=by
  refine ⟨(L.contDiff.comp h.reg).clm_apply k.reg,fun i hi ↦ ?_⟩
  refine (L.norm_iteratedFDeriv_le_of_bilinear_of_le_one h.reg k.reg x
    (smooth_order i) hL).trans ?_
  calc
    _≤∑ j∈ Finset.range (i+1),(i.choose j:ℝ)*A*B:=by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj':=Finset.mem_range.mp hj
      exact mul_le_mul (Z0 (h.bound j (by omega)) (by positivity))
        (k.bound _ (by omega)) (Z8 _) (Z31 (by positivity) h.nonneg)
    _=2^i*A*B:=by rw [← Finset.sum_mul,← Finset.sum_mul]; norm_cast; rw [Nat.sum_range_choose]
    _≤ _:=Z1 (Z1
      (pow_le_pow_right₀ (by norm_num) hi) h.nonneg) k.nonneg
def up (X:Type) [Z2 X] [Z7 ℝ X] (P:Y→ Y)
    (z:Y × (X →L[ℝ] Y)):=(P z.1,(Z3 ℝ P z.1).comp z.2)
lemma Jet.upward {P:Y→ Y} {p:Y} {L:X →L[ℝ] Y} (h:Jet P p (n+1) A)
    (hL:‖L‖≤ B) (hb:1≤ B) :
    Jet (up X P) (p,L) n (max A (2^n*A*B)):=by
  let f:=ContinuousLinearMap.fst ℝ Y (X →L[ℝ] Y)
  let g:=ContinuousLinearMap.snd ℝ Y (X →L[ℝ] Y)
  have hf:‖f‖≤1:=ContinuousLinearMap.norm_fst_le _ _ _
  have hg:‖g‖≤1:=ContinuousLinearMap.norm_snd_le _ _ _
  have m:Jet g (p,L) n B:=linear g (hg.trans hb) hL
  have k:=Jet.bilinear (ContinuousLinearMap.compL ℝ X Y Y)
    (ContinuousLinearMap.norm_compL_le _ _ _ _) (Jet.pre f hf (z:=(p,L)) h.der) m
  exact ((Jet.pre f hf (z:=(p,L)) h.lower).enlarge (Z24 _ _)).pair
    (k.enlarge (Z26 _ _))
structure Solves (P:Y→ Y) (F:ℝ × X→ Y):Prop where
  field:Z4 ℝ ∞ P
  reg:Z4 ℝ ∞ F
  vel:∀ t x,Z35 (fun s↦F (s,x)) (P (F (t,x))) t
def jac (F:ℝ × X→ Y) (t:ℝ):=Z3 ℝ (fun z↦F (t,z))
variable {P:Y→ Y} {F:ℝ × X→ Y}
lemma Solves.form (h:Solves P F) (t:ℝ) (x:X) :
    jac F t x=(Z3 ℝ F (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ X) :=
  (((h.reg.differentiable (by simp)) (t,x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right t x)).fderiv
lemma Solves.eq (h:Solves P F) (t:ℝ) (x:X) :
    Z3 ℝ F (t,x) (1,0)= P (F (t,x)):=by
  have ht:Z35 (fun s↦(s,x)) ((1:ℝ),(0:X)) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  exact (((h.reg.differentiable (by simp)) (t,x)).hasFDerivAt.comp_hasDerivAt
    (l:=F) t ht).unique (h.vel t x)
lemma Solves.variation (h:Solves P F) (t:ℝ) (x:X) :
    Z35 (fun s↦jac F s x) ((Z3 ℝ P (F (t,x))).comp (jac F t x)) t:=by
  let d:=Z3 ℝ F
  let Q:=Z3 ℝ d (t,x)
  let L:=ContinuousLinearMap.inr ℝ ℝ X
  let V:ℝ × X:=(1,0)
  have hh:HasFDerivAt d Q (t,x) :=
    ((h.reg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (t,x)).hasFDerivAt
  have ht:Z35 (fun s↦(s,x)) V t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  have hd:Z35 (fun s↦d (s,x)) (Q V) t :=
    hh.comp_hasDerivAt (l:=d) t ht
  have hz:Z35 (fun s↦jac F s x) ((Q V).comp L) t:=by
    simp only [h.form]
    simpa using (hd.clm_comp (hasDerivAt_const t L))
  have h₁:HasFDerivAt (fun y↦F (t,y)) (jac F t x) x :=
    (h.reg.differentiable (by simp) (t,x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right t x) |>.differentiableAt.hasFDerivAt
  have h₂:HasFDerivAt (fun y↦d (t,y) V) ((Q.comp L).flip V) x:=by
    have hq:HasFDerivAt (fun y↦d (t,y)) (Q.comp L) x :=
      hh.comp x (hasFDerivAt_prodMk_right t x)
    simpa using hq.clm_apply (hasFDerivAt_const V x)
  have he:(Q V).comp L=(Q.comp L).flip V:=by
    ext a
    exact (h.reg.contDiffAt.isSymmSndFDerivAt
      (by simp; exact WithTop.coe_le_coe.mpr (le_top:(2:ℕ∞) ≤ ⊤))).eq V (L a)
  have h₃:(fun y↦d (t,y) V)= P∘(fun y↦F (t,y)):=funext (h.eq t)
  rw [h₃] at h₂
  rw [he,h₂.unique ((h.field.differentiable (by simp) _).hasFDerivAt.comp x h₁)] at hz
  exact hz
def augment (F:ℝ × X→ Y) (q:ℝ × X):=(F q,jac F q.1 q.2)
lemma Solves.augment (h:Solves P F):Solves (up X P) (augment F):=by
  have hp:Z4 ℝ ∞ (Z3 ℝ P):=h.field.fderiv_right (by simp)
  have hf:Z4 ℝ ∞ (Z3 ℝ F):=h.reg.fderiv_right (by simp)
  refine ⟨(h.field.comp contDiff_fst).prodMk
      ((hp.comp contDiff_fst).clm_comp contDiff_snd),?_,
      fun t y↦(h.vel t y).prodMk (h.variation t y)⟩
  unfold Evolution.augment
  simp only [h.form]
  exact h.reg.prodMk (hf.clm_comp Z12)
lemma Solves.jac_bound (h:Solves P F)
    (h₀:Jet (fun y↦F (0,y)) x (n+1) A)
    (hp:∀ t∈ Icc 0 T,Jet P (F (t,x)) (n+1) A) :
    ∀ t∈ Icc 0 T,‖jac F t x‖≤ A* Real.exp (A*T):=by
  have hh:0≤ A:=h₀.nonneg
  have hcont:Continuous (fun t↦jac F t x) :=
    continuous_iff_continuousAt.mpr fun t↦(h.variation t x).continuousAt
  have hJ:=norm_le_gronwallBound_of_norm_deriv_right_le (K:=A) (ε:=0)
    (b:=T) hcont.continuousOn (fun t _↦(h.variation t x).hasDerivWithinAt)
    (show ‖jac F 0 x‖≤ A from h₀.der.val) (fun t ht↦by
      rw [add_zero]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (Z1 (hp t (Ico_subset_Icc_self ht)).der.val (Z8 _)))
  intro t ht
  specialize hJ t ht
  rw [gronwallBound_ε0,sub_zero] at hJ
  exact hJ.trans (Z0 (Real.exp_le_exp.mpr
    (Z0 ht.2 hh)) hh)
lemma recover {k:ℕ} (h:Z4 ℝ ∞ f)
    (hp:Jet (fun y↦(f y,Z3 ℝ f y)) x k B) :
    Jet f x (k+1) B:=by
  have hj:Jet (Z3 ℝ f) x k B :=
    hp.post (ContinuousLinearMap.snd ℝ Y (X →L[ℝ] Y))
      (ContinuousLinearMap.norm_snd_le _ _ _)
  refine ⟨h,fun i hi ↦ ?_⟩
  rcases i with _|i
  · have hf:Jet f x k B :=
      hp.post (ContinuousLinearMap.fst ℝ Y (X →L[ℝ] Y))
        (ContinuousLinearMap.norm_fst_le _ _ _)
    exact hf.bound _ (Nat.zero_le _)
  rw [← norm_iteratedFDeriv_fderiv]
  exact hj.bound _ (by omega)
lemma uniform (n:ℕ) (A T:ℝ) (hA:1≤ A) :
    ∃ B:ℝ,1≤ B ∧
    ∀ {X Y:Type} [Z2 X] [Z7 ℝ X]
      [Z2 Y] [Z7 ℝ Y]
      {P:Y→ Y} {F:ℝ × X→ Y} {x:X},
      Solves P F →
      Jet (fun y↦F (0,y)) x n A →
      (∀ t∈ Icc 0 T,Jet P (F (t,x)) n A) →
      (∀ t∈ Icc 0 T,‖F (t,x)‖≤ A) →
      ∀ t∈ Icc 0 T,Jet (fun y↦F (t,y)) x n B:=by
  induction n generalizing A with
  | zero =>
    refine ⟨A,hA,?_⟩
    intro X Y _ _ _ _ P F x h _ _ hv t ht
    refine ⟨h.reg.comp (contDiff_const.prodMk contDiff_id),?_⟩
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi]
    simpa using hv t ht
  | succ n ih =>
    let M:=max A (A* Real.exp (A*T))
    let D:=max M (max A (2^n*A*M))
    have hM:A≤ M:=Z24 _ _
    have hD:M≤ D:=Z24 _ _
    obtain ⟨B,hB,hk⟩:=ih D (hA.trans (hM.trans hD))
    refine ⟨B,hB,?_⟩
    intro X Y _ _ _ _ P F x h h₀ hp hv t ht
    have he (s) (hs:s∈ Icc 0 T):‖jac F s x‖≤ M :=
      (h.jac_bound h₀ hp s hs).trans (Z26 _ _)
    have hinit:Jet (fun y↦augment F (0,y)) x n D :=
      (h₀.lower.pair h₀.der).enlarge (hM.trans hD)
    refine recover (h.reg.comp (contDiff_const.prodMk contDiff_id))
      (hk h.augment hinit ?_ ?_ t ht)
    · intro s hs
      exact ((hp s hs).upward (he s hs) (hA.trans hM)).enlarge (Z26 _ _)
    · intro s hs
      rw [augment,Prod.norm_def]
      exact (max_le ((hv s hs).trans hM) (he s hs)).trans hD
lemma Jet.const {y:Y} (hy:‖y‖≤ A):Jet (fun _:X↦y) x n A:=by
  refine ⟨Z12,fun i _ ↦ ?_⟩
  rcases i with _|i
  · simpa using hy
  simp [iteratedFDeriv_succ_const,(Z8 _).trans hy]
def timeField (P:Y→ Y) (q:ℝ × Y):=((0:ℝ),q.1• P q.2)
lemma Jet.time {p:Y} {t:ℝ} (hp:Jet P p n A) (hA:1≤ A)
    (ht : |t| ≤ A):Jet (timeField P) (t,p) n (2^n*A*A):=by
  let L:ℝ →L[ℝ] Y →L[ℝ] Y:=ContinuousLinearMap.lsmul ℝ ℝ
  have hL:‖L‖≤1:=ContinuousLinearMap.opNorm_lsmul_le
  have h₁:Jet (fun z:ℝ × Y↦z.1) (t,p) n A :=
    linear (ContinuousLinearMap.fst ℝ ℝ Y)
      ((ContinuousLinearMap.norm_fst_le _ _ _).trans hA) (by simpa using ht)
  have h₂:Jet (fun z:ℝ × Y↦P z.2) (t,p) n A :=
    Jet.pre (ContinuousLinearMap.snd ℝ ℝ Y) (ContinuousLinearMap.norm_snd_le _ _ _) hp
  have ha:=hp.nonneg
  exact (Jet.const (y:=(0:ℝ)) (by rw [norm_zero]; positivity)).pair
    (h₁.bilinear L hL h₂)
def timeFlow (G:ℝ × Y→ Y) (q:ℝ × (ℝ × Y)):=(q.2.1,G (q.1*q.2.1,q.2.2))
variable {G:ℝ × Y→ Y}
lemma Solves.timed (h:Solves P G):Solves (timeField P) (timeFlow G):=by
  refine ⟨?_,?_,fun s x ↦ ?_⟩
  · unfold timeField
    exact contDiff_const.prodMk (contDiff_fst.smul (h.field.comp contDiff_snd))
  · unfold timeFlow
    have hg:=h.reg
    fun_prop
  have hd:Z35 (fun r↦r* x.1) x.1 s:=by
    simpa using (hasDerivAt_id' s).mul_const x.1
  exact (hasDerivAt_const s x.1).prodMk ((h.vel _ x.2).scomp s hd)
lemma uniform_flow (n:ℕ) (A:ℝ) (hA:1≤ A) :
    ∃ B:ℝ,1≤ B ∧
    ∀ {Y:Type} [Z2 Y] [Z7 ℝ Y] {P:Y→ Y} {G:ℝ × Y→ Y}
      {p:Y} {t:ℝ},Flow P G→ Z4 ℝ ∞ P → |t| ≤ A →
      (∀ s∈ Icc (0:ℝ) 1,Jet P (G (s*t,p)) n A∧‖G (s*t,p)‖≤ A) →
      Jet G (t,p) n B:=by
  let M:=max A (2^n*A*A)
  have ha:A≤ M:=Z24 _ _
  obtain ⟨B,hB,h⟩:=uniform n M 1 (hA.trans ha)
  refine ⟨B,hB,?_⟩
  intro Y _ _ P G p t hf hp ht hq
  have hg:Solves P G:=⟨hp,hf.reg,hf.vel⟩
  have hv (s) (hs:s∈ Icc 0 1):‖timeFlow G (s,t,p)‖≤ M:=by
    rw [timeFlow,Prod.norm_def,Real.norm_eq_abs]
    exact (max_le ht (hq s hs).2).trans ha
  have e:(fun y↦timeFlow G (0,y))= ContinuousLinearMap.id ℝ (ℝ × Y):=by
    ext y <;> simp [timeFlow,hf.zero]
  have h₀:Jet (fun y↦timeFlow G (0,y)) (t,p) n M:=by
    rw [e]
    apply linear _ (ContinuousLinearMap.norm_id_le.trans (hA.trans ha))
    have h₁:=hv 0 ⟨le_rfl,Z21⟩
    rwa [show timeFlow G (0,t,p)=(t,p) from congrFun e (t,p)] at h₁
  have hs (s) (hz:s∈ Icc 0 1):Jet (timeField P) (timeFlow G (s,t,p)) n M :=
    ((hq s hz).1.time hA ht).enlarge (Z26 _ _)
  have h₁:=h hg.timed h₀ hs hv 1 ⟨Z21,le_rfl⟩
  have h₂:=h₁.post (ContinuousLinearMap.snd ℝ ℝ Y) (ContinuousLinearMap.norm_snd_le _ _ _)
  simpa [Function.comp_def,timeFlow] using h₂
end
end Evolution
namespace Evolution
variable {X:Type} [Z2 X] [Z7 ℝ X] {P:X→ X} {G:ℝ × X→ X}
lemma Flow.back (h:Flow P G) (t:ℝ) (x:X) :
    Z3 ℝ G (t,x) (-1,P x)=0:=by
  let J (s:ℝ):=(t-s,G (s,x))
  have hd:Z35 J (-1,P x) 0:=by
    have hv:=h.vel 0 x
    rw [h.zero] at hv
    exact ((hasDerivAt_id' (0:ℝ)).const_sub t).prodMk hv
  have he:G∘ J= fun _↦G (t,x):=by
    ext s
    simp only [J,Function.comp_apply,← h.group,sub_add_cancel]
  have hd':=(h.reg.differentiable (by simp) (J 0)).hasFDerivAt.comp_hasDerivAt
    (l:=G) 0 hd
  have hv:=hd'.deriv
  rw [he,deriv_const'] at hv
  simpa [J,h.zero] using hv.symm
lemma Flow.start (h:Flow P G) (x v:X):Z3 ℝ G (0,x) (0,v)= v:=by
  have hd:=(h.reg.differentiable (by simp) (0,x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right 0 x)
  have he:G∘(fun y↦(0,y))= id:=funext h.zero
  rw [he] at hd
  exact DFunLike.congr_fun (hd.unique (hasFDerivAt_id x)) v
end Evolution
namespace Lift
open Evolution Complex
noncomputable section
variable {V:Type} [Z2 V] [Z38 ℝ V]
  {p:Cn 2} {P A B:Field} {G H:ℝ × Cn 2→ Cn 2}
  {z:Cn 2→ℝ × ℝ} {π:Cn 2→ V}
def mark (z:Cn 2→ℝ × ℝ) (G H:ℝ × Cn 2→ Cn 2) (π:Cn 2→ V) (q:Cn 2) :=
  π (H (-(z q).2,G (-(z q).1,q)))
structure Label (z:Cn 2→ℝ × ℝ) (G H:ℝ × Cn 2→ Cn 2) (π:Cn 2→ V)
    (P A B:Field) (p:Cn 2):Prop where
  x:Flow A G
  y:Flow B H
  loc:A p= P p
  rot:B p= turn P p
  read:Z4 ℝ ∞ π
  base:Z4 ℝ ∞ z
  dx:Z3 ℝ z p (P p)=(1,0)
  dy:Z3 ℝ z p (turn P p)=(0,1)
  dv:∀ a:ℂ,Z3 ℝ z p (vert a)=0
lemma Label.reg (h:Label z G H π P A B p):Z4 ℝ ∞ (mark z G H π):=by
  have hz:=h.base
  have hg:=h.x.reg
  have hh:=h.y.reg
  have hr:=h.read
  unfold mark
  fun_prop
lemma Label.diff (h:Label z G H π P A B p) (v:Cn 2) :
    Z3 ℝ (mark z G H π) p v =
      Z3 ℝ π (H (-(z p).2,G (-(z p).1,p)))
        (Z3 ℝ H (-(z p).2,G (-(z p).1,p)) (-(Z3 ℝ z p v).2,
          Z3 ℝ G (-(z p).1,p) (-(Z3 ℝ z p v).1,v))):=by
  have hz:=(h.base.differentiable (by simp) p).hasFDerivAt
  have hg:=(h.x.reg.differentiable (by simp) _).hasFDerivAt.comp p
    (hz.fst.neg.prodMk (hasFDerivAt_id p))
  have hh:=(h.y.reg.differentiable (by simp) _).hasFDerivAt.comp p
    (hz.snd.neg.prodMk hg)
  have hr:=(h.read.differentiable (by simp) _).hasFDerivAt.comp p hh
  exact DFunLike.congr_fun hr.fderiv v
lemma Label.fixed (h:Label z G H π P A B p) :
    Z3 ℝ (mark z G H π) p (P p)=0:=by
  rw [h.diff,h.dx,← h.loc,h.x.back]
  rw [neg_zero,show ((0:ℝ),(0:Cn 2))=0 from rfl,map_zero,map_zero]
lemma Label.flat (h:Label z G H π P A B p) (hz:(z p).1=0) :
    Z3 ℝ (mark z G H π) p (turn P p)=0:=by
  rw [h.diff,h.dy,hz,neg_zero,h.x.zero]
  simp only [h.x.start,← h.rot,h.y.back,map_zero]
def frameMap (z:Cn 2→ℝ × ℝ) (m:Cn 2→ V) (q:Cn 2):Space V:=(z q,m q)
def component (m:Cn 2→ V) (P:Field) (q:Cn 2):=Z3 ℝ m q (P q)
lemma Label.frame (h:Label z G H π P A B p) (v:Cn 2) :
    Z3 ℝ (frameMap z (mark z G H π)) p v =
      (Z3 ℝ z p v,Z3 ℝ (mark z G H π) p v):=by
  have hd:=(h.base.differentiable (by simp) p).hasFDerivAt.prodMk
    (h.reg.differentiable (by simp) p).hasFDerivAt
  exact DFunLike.congr_fun hd.fderiv v
lemma label_gauge (h:∀ᶠ q in 𝓝 p,Label z G H π P A B q)
    (hp:DifferentiableAt ℝ P p) :
    Gauge (frameMap z (mark z G H π)) P (component (mark z G H π) (turn P))
      (component (mark z G H π) (fun _↦vert 1))
      (component (mark z G H π) (fun _↦vert I)) p:=by
  have hh:=h.self_of_nhds
  have hd:DifferentiableAt ℝ (Z3 ℝ (mark z G H π)) p :=
    (hh.reg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p
  have ht:DifferentiableAt ℝ (turn P) p:=hp.const_smul I
  refine ⟨((hh.base.prodMk hh.reg).of_le
    (WithTop.coe_le_coe.mpr (le_top:(2:ℕ∞) ≤ ⊤))).contDiffAt,
    hp,hd.clm_apply ht,hd.clm_apply (differentiableAt_const _),
    hd.clm_apply (differentiableAt_const _),?_,?_,?_,?_⟩
  · filter_upwards [h] with q hq
    rw [hq.frame,hq.dx,hq.fixed]
  · filter_upwards [h] with q hq
    rw [hq.frame,hq.dy]
    rfl
  · filter_upwards [h] with q hq
    rw [hq.frame,hq.dv]
    rfl
  · filter_upwards [h] with q hq
    rw [hq.frame,hq.dv]
    rfl
end
end Lift
namespace Lift
open Evolution Complex
noncomputable section
variable {u d σ:Cn 2→ℝ} {K:Cn 2→ℂ} {p:Cn 2} {P:Field}
  {G:ℝ × Cn 2→ Cn 2} {c a:ℂ} {T:ℝ}
def column (G:ℝ × Cn 2→ Cn 2) (p:Cn 2) (z:ℂ) (s:ℝ) :=
  jac G s p (vert z)
lemma column_zero (hG:Flow P G) (p:Cn 2) (z:ℂ):column G p z 0= vert z:=by
  have e:(fun x↦G (0,x))= id:=funext hG.zero
  rw [column,jac,e,fderiv_id]
  rfl
lemma column_der (h:Solves P G) (p:Cn 2) (z:ℂ) (s:ℝ) :
    Z35 (column G p z) (Z3 ℝ P (G (s,p)) (column G p z s)) s:=by
  simpa [column] using! (h.variation s p).clm_apply (hasDerivAt_const s (vert z))
structure Path (G:ℝ × Cn 2→ Cn 2) (P:Field) (p:Cn 2) (T:ℝ)
    (u d σ:Cn 2→ℝ) (K:Cn 2→ℂ) (c a:ℂ):Prop where
  time:0≤ T
  reg:Z4 ℝ ∞ P
  flow:Flow P G
  conn:∀ t∈ Icc 0 T,Connection u (G (t,p)) K d σ
  loc:∀ t∈ Icc 0 T,P =ᶠ[𝓝 (G (t,p))] field c a K
lemma Path.var (h:Path G P p T u d σ K c a) (z:ℂ) :
    ∀ t∈ Icc 0 T,Variation P (fun s↦G (s,p)) (column G p z) t:=by
  have hv:=column_der (P:=P) (G:=G) ⟨h.reg,h.flow.reg,h.flow.vel⟩ p z
  let L:Cn 2 →L[ℝ] ℂ:=ContinuousLinearMap.proj 0
  let f:=fun t↦column G p z t 0
  have hd (s) (hs:s∈ Icc 0 T):Z35 f (c* f s) s:=by
    have he:Z35 f (Z3 ℝ P (G (s,p)) (column G p z s) 0) s :=
      L.hasFDerivAt.comp_hasDerivAt (l:=L) s (hv s)
    rwa [(h.loc s hs).fderiv_eq,field_proj (field_diff (h.conn s hs).slope c a)] at he
  have hf:Z29 f (Icc 0 T):=fun s hs↦(hd s hs).continuousAt.continuousWithinAt
  have hz:‖f 0‖≤0:=by simp [f,column_zero h.flow,vert]
  intro t ht
  have he:=norm_le_gronwallBound_of_norm_deriv_right_le (K:=‖c‖) (ε:=0) hf
    (fun s hs↦(hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) hz
    (fun s _↦by rw [norm_mul,add_zero]) t ht
  rw [gronwallBound_ε0_δ0] at he
  exact ⟨norm_le_zero_iff.mp he,hv t⟩
lemma Path.horizontal (h:Path G P p T u d σ K c a) (t) (ht:t∈ Icc 0 T) :
    Horizontal u P (G (t,p)):=by
  have hg:=(h.conn t ht).horizontals c a
  have he:=h.loc t ht
  refine ⟨h.reg.differentiable (by simp) _,?_,?_⟩
  · filter_upwards [hg.orth,he] with q hq eq
    rw [eq]
    exact hq
  · rw [he.fderiv_eq]
    exact hg.proj
lemma Path.area (h:Path G P p T u d σ K c a) :
    d p= d (G (T,p)) *
      ((column G p 1 T 1).re*(column G p I T 1).im -
       (column G p 1 T 1).im*(column G p I T 1).re):=by
  have hs (t) (ht:t∈ Icc 0 T) :=
    (h.conn t ht).split.self_of_nhds.fibre (h.var 1 t ht).vert (h.var I t ht).vert
  have hz:(0:ℝ)∈ Icc 0 T:=⟨le_rfl,h.time⟩
  have ht:T∈ Icc 0 T:=⟨h.time,le_rfl⟩
  have he:=conserve (u:=u) (q:=fun t↦G (t,p)) (P:=P)
    (x:=column G p 1) (y:=column G p I) h.time (fun s hS ↦
      ⟨(h.conn s hS).reg,h.horizontal s hS,h.flow.vel s p,h.var 1 s hS,h.var I s hS⟩)
  have hj:=(hs 0 hz).symm.trans (he.trans (hs T ht))
  simpa [h.flow.zero,column_zero h.flow,vert] using hj
lemma Path.loop (h:Path G P p T u d σ K c a) (he:G (T,p)= p) :
    (column G p 1 T 1).re*(column G p I T 1).im -
    (column G p 1 T 1).im*(column G p I T 1).re=1:=by
  have hd:=(h.conn T ⟨h.time,le_rfl⟩).split.self_of_nhds.pos
  have hj:=h.area
  rw [he] at hd hj
  exact mul_left_cancel₀ hd.ne' (hj.symm.trans (mul_one _).symm)
end
end Lift
namespace Skin
noncomputable section
def level (x g:ℝ):=expNegInvGlue (x-1+g)+ expNegInvGlue (-x-1+g)
def scale (n:ℕ) (x g:ℝ) :=
  (expNegInvGlue (n*(x-1+g))+ expNegInvGlue (n*(-x-1+g)))/2
lemma glue_pow {n:ℕ} (hn:0< n) (t:ℝ) :
    expNegInvGlue ((n:ℝ)*t)^n= expNegInvGlue t:=by
  have hn':(0:ℝ)< n:=by exact_mod_cast hn
  rcases le_or_gt t 0 with h|h
  · rw [expNegInvGlue.zero_of_nonpos h,expNegInvGlue.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hn'.le h),zero_pow hn.ne']
  simp only [expNegInvGlue,if_neg (not_le.mpr (mul_pos hn' h)),if_neg (not_le.mpr h),
    ← Real.exp_nat_mul]
  congr 1
  field_simp
lemma level_zero {x g:ℝ}:level x g=0 ↔ |x|+g≤1:=by
  rw [level,add_eq_zero_iff_of_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _),
    expNegInvGlue.zero_iff_nonpos,expNegInvGlue.zero_iff_nonpos,← le_sub_iff_add_le (a := |x|),abs_le]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith
lemma along {x y g h:ℝ} (hxy : |y|+h ≤ |x|+g) :
    level y h≤2* level x g:=by
  have ha:expNegInvGlue (|x|-1+g)≤ level x g:=by
    unfold level
    rcases le_total 0 x with hx|hx
    · rw [Z20 hx]
      exact Z32 (expNegInvGlue.nonneg _)
    rw [abs_of_nonpos hx]
    exact Z41 (expNegInvGlue.nonneg _)
  conv_lhs => unfold level
  rw [two_mul]
  exact add_le_add
    ((expNegInvGlue.monotone (by linarith [le_abs_self y]:y-1+h ≤ |x|-1+g)).trans ha)
    ((expNegInvGlue.monotone (by linarith [neg_le_abs y] : -y-1+h ≤ |x|-1+g)).trans ha)
lemma scale_bounds {n:ℕ} (hn:0< n) (x g:ℝ) :
    0≤ scale n x g∧ scale n x g≤1 ∧
    (scale n x g)^n≤ level x g∧ level x g≤2*(2*scale n x g)^n:=by
  let a:=expNegInvGlue (n*(x-1+g))
  let b:=expNegInvGlue (n*(-x-1+g))
  have ha:0≤ a:=expNegInvGlue.nonneg _
  have hb:0≤ b:=expNegInvGlue.nonneg _
  have hu (t:ℝ):expNegInvGlue t≤1:=by
    unfold expNegInvGlue
    split
    · norm_num
    · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (by linarith)))
  have hs:scale n x g=(a+b)/2:=rfl
  have hl:level x g= a^n+b^n:=by unfold a b level; rw [glue_pow hn,glue_pow hn]
  rw [hs,hl]
  refine ⟨by positivity,?_,?_,?_⟩
  · linarith [show a≤1 from hu _,show b≤1 from hu _]
  · rcases le_total a b with h|h
    · exact (Z39 (by positivity) (by linarith:(a+b)/2≤ b) _).trans
        (Z41 (by positivity))
    exact (Z39 (by positivity) (by linarith:(a+b)/2≤ a) _).trans
      (Z32 (by positivity))
  · rw [two_mul (_^n)]
    exact add_le_add (Z39 ha (by linarith) _) (Z39 hb (by linarith) _)
lemma scale_along {x y g h:ℝ} (n:ℕ) (hxy : |y|+h ≤ |x|+g) :
    scale n y h≤2* scale n x g:=by
  have e (u v:ℝ):scale n u v= level (n*u) (1-n+n*v)/2:=by
    unfold scale level
    rw [show (n:ℝ)*u-1+(1-n+n*v)=n*(u-1+v) by ring,
      show -((n:ℝ)*u)-1+(1-n+n*v)=n*(-u-1+v) by ring]
  rw [e,e,mul_div_assoc']
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply along
  rw [abs_mul,abs_mul,Z20 (Nat.cast_nonneg _)]
  linarith [Z0 hxy (Nat.cast_nonneg (α:=ℝ) n)]
variable {X:Type} [Z2 X] [Z7 ℝ X]
  {x g:X→ℝ} {k:ℕ∞} {p:X}
lemma smooth_level (hx:Z6 ℝ k x p) (hg:Z6 ℝ k g p) :
    Z6 ℝ k (fun q↦level (x q) (g q)) p:=by
  have e:Z4 ℝ k expNegInvGlue:=expNegInvGlue.contDiff
  unfold level
  fun_prop
lemma smooth_scale (n:ℕ) (hx:Z6 ℝ k x p) (hg:Z6 ℝ k g p) :
    Z6 ℝ k (fun q↦scale n (x q) (g q)) p:=by
  have e:Z4 ℝ k expNegInvGlue:=expNegInvGlue.contDiff
  unfold scale
  fun_prop
end
end Skin
namespace Evolution
noncomputable section
variable {X Y Z:Type} [Z2 X] [Z7 ℝ X]
  [Z2 Y] [Z7 ℝ Y] [Z2 Z] [Z7 ℝ Z]
  {f:X→ Y} {g:X→ Z} {x:X} {A B T:ℝ} {n:ℕ}
lemma Jet.comp {u:Y→ Z} (k:Jet u (f x) n B) (h:Jet f x n A) (ha:1≤ A) :
    Jet (u∘ f) x n (n.factorial* B* A^n):=by
  refine ⟨k.reg.comp h.reg,fun i hi ↦ ?_⟩
  have hf (j:ℕ) (j₁:1≤ j) (hj:j≤ i):‖Z10 ℝ j f x‖≤ A^j :=
    (h.bound j (hj.trans hi)).trans (by simpa using pow_le_pow_right₀ ha j₁)
  refine (norm_iteratedFDeriv_comp_le k.reg h.reg (smooth_order i) x
    (fun l hl↦k.bound l (hl.trans hi)) hf).trans ?_
  exact mul_le_mul (Z1 (by exact_mod_cast Nat.factorial_le hi) k.nonneg)
    (pow_le_pow_right₀ ha hi) (pow_nonneg h.nonneg _) (Z31 (by positivity) k.nonneg)
lemma Jet.congr {u:X→ Y} (h:Jet f x n A) (e:f =ᶠ[𝓝 x] u) (hu:Z4 ℝ ∞ u) :
    Jet u x n A:=by
  refine ⟨hu,fun i hi ↦ ?_⟩
  rw [← (e.iteratedFDeriv ℝ i).eq_of_nhds]
  exact h.bound i hi
lemma Jet.add {u:X→ Y} (h:Jet f x n A) (k:Jet u x n B) :
    Jet (f+ u) x n (A+B):=by
  refine ⟨h.reg.add k.reg,fun i hi ↦ ?_⟩
  rw [iteratedFDeriv_add_apply (h.reg.of_le (smooth_order i)).contDiffAt
    (k.reg.of_le (smooth_order i)).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (h.bound _ hi) (k.bound _ hi))
variable {F:ℝ × X→ Y}
def speed (F:ℝ × X→ Y) (s:ℝ) (y:X):=Z3 ℝ F (s,y) (1,0)
def variation (F:ℝ × X→ Y) (q:ℝ × X):=jac F q.1 q.2
lemma speed_der (hf:Z4 ℝ ∞ F) (t:ℝ) (z:X) :
    Z35 (fun s↦F (s,z)) (speed F t z) t:=by
  have ht:Z35 (fun s↦(s,z)) ((1:ℝ),(0:X)) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t z)
  exact ((hf.differentiable (by simp)) (t,z)).hasFDerivAt.comp_hasDerivAt (l:=F) t ht
lemma var_eq (hf:Z4 ℝ ∞ F) :
    variation F= fun p↦(Z3 ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ X):=by
  funext p
  exact (((hf.differentiable (by simp)) p).hasFDerivAt.comp p.2
    (hasFDerivAt_prodMk_right p.1 p.2)).fderiv
lemma var_reg (hf:Z4 ℝ ∞ F):Z4 ℝ ∞ (variation F):=by
  rw [var_eq hf]
  exact (hf.fderiv_right (by simp)).clm_comp Z12
lemma speed_var (hf:Z4 ℝ ∞ F) (t:ℝ) :
    speed (variation F) t= Z3 ℝ (speed F t):=by
  funext y
  let d:=Z3 ℝ F
  let Q:=Z3 ℝ d (t,y)
  let L:=ContinuousLinearMap.inr ℝ ℝ X
  let V:ℝ × X:=(1,0)
  have hh:HasFDerivAt d Q (t,y) :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (t,y)).hasFDerivAt
  have h₁:HasFDerivAt (variation F) ((ContinuousLinearMap.compL ℝ X (ℝ × X) Y).flip L |>.comp Q)
      (t,y):=by
    rw [var_eq hf]
    exact ((ContinuousLinearMap.compL ℝ X (ℝ × X) Y).flip L).hasFDerivAt.comp _ hh
  have h₂:HasFDerivAt (speed F t) ((Q.comp L).flip V) y:=by
    have hq:HasFDerivAt (fun z↦d (t,z)) (Q.comp L) y :=
      hh.comp y (hasFDerivAt_prodMk_right t y)
    unfold speed
    simpa [d,V] using hq.clm_apply (hasFDerivAt_const V y)
  rw [speed,h₁.fderiv,h₂.fderiv]
  ext a
  exact (hf.contDiffAt.isSymmSndFDerivAt
    (by simp; exact WithTop.coe_le_coe.mpr (le_top:(2:ℕ∞) ≤ ⊤))).eq V (L a)
lemma shift (hf:Z4 ℝ ∞ F) (hs:∀ t∈ Icc (0:ℝ) 1,Jet (speed F t) x n A) :
    Jet ((fun y↦F (1,y))- fun y↦F (0,y)) x n A:=by
  have ht (t:ℝ):Z4 ℝ ∞ (fun y↦F (t,y)) :=
    hf.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨(ht 1).sub (ht 0),fun i hi ↦ ?_⟩
  induction i generalizing n Y with
  | zero =>
    simp only [norm_iteratedFDeriv_zero,Pi.sub_apply]
    exact norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f:=fun t↦F (t,x)) (f':=fun t↦speed F t x)
      (fun t _↦(speed_der hf t x).hasDerivWithinAt)
      (fun t h↦(hs t ⟨h.1,h.2.le⟩).val)
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hv (t) (ht':t∈ Icc (0:ℝ) 1):Jet (speed (variation F) t) x n A:=by
        rw [speed_var hf]
        exact (hs t ht').der
      rw [← norm_iteratedFDeriv_fderiv]
      have e:Z3 ℝ ((fun y↦F (1,y))- fun y↦F (0,y)) =
          (fun y↦variation F (1,y))- fun y↦variation F (0,y):=by
        funext y
        exact fderiv_sub ((ht 1).differentiable (by simp) _) ((ht 0).differentiable (by simp) _)
      rw [e]
      exact ih (var_reg hf) hv (fun t↦(var_reg hf).comp (contDiff_const.prodMk contDiff_id))
        (by omega)
lemma shift_of_deriv (hf:Z4 ℝ ∞ F)
    (hs:∀ t∈ Icc (0:ℝ) 1,∃ R:X→ Y,Jet R x n A ∧
      ∀ᶠ z in 𝓝 x,Z35 (fun s↦F (s,z)) (R z) t) :
    Jet ((fun y↦F (1,y))- fun y↦F (0,y)) x n A:=by
  apply shift hf
  intro t ht
  obtain ⟨R,k,h⟩:=hs t ht
  apply k.congr
  · filter_upwards [h] with y hy using hy.unique (speed_der hf t y)
  unfold speed
  exact ((hf.fderiv_right (m := ∞) (by simp)).comp
    (contDiff_const.prodMk contDiff_id)).clm_apply Z12
def clock (s:ℝ):(ℝ × X) →L[ℝ] ℝ × X :=
  (s• ContinuousLinearMap.fst ℝ ℝ X).prod (ContinuousLinearMap.snd ℝ ℝ X)
lemma clock_le {s:ℝ} (hs:s∈ Icc (0:ℝ) 1):‖clock (X:=X) s‖≤1:=by
  refine ContinuousLinearMap.opNorm_le_bound _ Z21 fun y ↦ ?_
  change ‖(s• y.1,y.2)‖≤ _
  rw [one_mul,Prod.norm_def,Prod.norm_def,Z36,Real.norm_eq_abs,Z20 hs.1]
  exact max_le_max (Z19 (Z8 _) hs.2) le_rfl
set_option maxHeartbeats 600000 in
lemma flow_shift (n:ℕ) (A:ℝ) (ha:1≤ A) :
    ∃ C:ℝ,0≤ C ∧
    ∀ {P:X→ X} {G:ℝ × X→ X} {p:X} {t ε:ℝ} {L:X →L[ℝ] Y},
      Flow P G→ Z4 ℝ ∞ P → |t| ≤ A →
      (∀ s∈ Icc (0:ℝ) 1,Jet P (G (s*t,p)) n A∧‖G (s*t,p)‖≤ A ∧
        Jet (L∘ P) (G (s*t,p)) n ε) →
      Jet (L∘ G- L∘ Prod.snd) (t,p) n (C*ε):=by
  obtain ⟨D,hD,hb⟩:=uniform_flow n A ha
  have hd:0≤ D:=zero_le_one.trans hD
  have ha₀:0≤ A:=zero_le_one.trans ha
  refine ⟨2^n*A*(n.factorial* D^n),by positivity,?_⟩
  intro P G p t ε L hg hp ht h
  let U:ℝ × ℝ × X→ Y:=fun y↦L (G (y.1*y.2.1,y.2.2))
  have hu:Z4 ℝ ∞ U:=by
    have hr:=hg.reg
    unfold U
    fun_prop
  have he:(L∘ G- L∘ Prod.snd)=((fun y↦U (1,y))- fun y↦U (0,y)):=by
    ext y
    simp [U,hg.zero]
  rw [he]
  apply shift_of_deriv hu
  intro s hs
  have ht' : |s*t| ≤ A:=by
    rw [abs_mul,Z20 hs.1]
    exact (Z19 (abs_nonneg t) hs.2).trans ht
  have hg':Jet G (s*t,p) n D:=by
    apply hb hg hp ht'
    intro u hU
    rw [← Z14]
    have hu':=h (u*s) ⟨Z31 hU.1 hs.1,
      (Z19 hs.1 hU.2).trans hs.2⟩
    exact ⟨hu'.1,hu'.2.1⟩
  have hk:Jet (G∘ clock s) (t,p) n D:=by
    refine Jet.pre (f:=G) (z:=(t,p)) (clock s) (clock_le (X:=X) hs) ?_
    rw [show clock s (t,p)=(s*t,p) by rfl]
    exact hg'
  have hw:Jet (L∘ P) ((G∘ clock s) (t,p)) n ε:=by
    rw [Function.comp_apply,show clock s (t,p)=(s*t,p) by rfl]
    exact (h s hs).2.2
  have hk':=Jet.comp (f:=G∘ clock s) (x:=(t,p)) hw hk hD
  have hc:Jet (fun z:ℝ × X↦z.1) (t,p) n A :=
    linear (ContinuousLinearMap.fst ℝ ℝ X)
      ((ContinuousLinearMap.norm_fst_le _ _ _).trans ha) (by simpa using ht)
  refine ⟨_,(hc.bilinear (ContinuousLinearMap.lsmul ℝ ℝ)
    ContinuousLinearMap.opNorm_lsmul_le hk').enlarge (by apply le_of_eq; ring),?_⟩
  filter_upwards with y
  have hy:Z35 (fun r↦r*y.1) y.1 s:=by
    simpa using (hasDerivAt_id' s).mul_const y.1
  have e:=L.hasFDerivAt.comp_hasDerivAt s ((hg.vel _ y.2).scomp s hy)
  rw [map_smul] at e
  exact e
end
end Evolution
namespace Saddle
open Evolution
open scoped NNReal
noncomputable section
def mirror:Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))
lemma mirror_apply (p:Plane):mirror p=(p.1,-p.2):=rfl
lemma mirror_norm (p:Plane):‖mirror p‖=‖p‖:=by
  simp [mirror_apply,Prod.norm_def]
def offset (F:Plane→ Plane) (s:ℝ) (p:Plane):Plane:=F p- p- s• mirror p
def recenter (F:Plane→ Plane) (o p:Plane):Plane:=F (p+o)- o
def centeredD (F:Plane→ Plane) (o:Plane):Bundle:=fun p↦Z3 ℝ F (p+o)
variable {F G:Plane→ Plane} {R h s B δ:ℝ} {p q o:Plane}
lemma fromJet {Y:Type} [Z2 Y] [Z7 ℝ Y] {f:Plane→ Y}
    (a:∀ x,‖x‖≤ R→ Jet f x 1 B) (hp:‖p‖≤ R) (hq:‖q‖≤ R) :
    dist (f p) (f q)≤ B* dist p q:=by
  have hmem (x:Plane):x∈ Z13 (0:Plane) R↔‖x‖≤ R:=by simp
  rw [Z5,Z5]
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f':=Z3 ℝ f) (fun x hx ↦
      (((a x ((hmem x).mp hx)).reg.differentiable (by simp)) x).hasFDerivAt.hasFDerivWithinAt)
    (fun x hx↦(a x ((hmem x).mp hx)).der.val) (convex_closedBall (0:Plane) R)
    ((hmem q).mpr hq) ((hmem p).mpr hp)
lemma offset_fixed (hh:0< h) (hδ:0<δ) (hδ':δ≤1)
    (a:∀ x,‖x‖≤δ→ Jet (offset G h) x 1 (h*δ/2)) :
    ∃ o,‖o‖≤δ∧ G o= o:=by
  let f:=fun x ↦ -h⁻¹• mirror (offset G h x)
  let S:=Z13 (0:Plane) δ
  have hm (x):x∈ S↔‖x‖≤δ:=by simp [S]
  have ha:MapsTo f S S:=by
    intro x hx
    rw [hm]
    dsimp only [f]
    rw [Z36,Real.norm_eq_abs,abs_neg,abs_inv,Z23 hh,mirror_norm]
    rw [inv_mul_le_iff₀ hh]
    linarith [(a x ((hm x).mp hx)).val,mul_pos hh hδ]
  have hb:ContractingWith (1/2:ℝ≥0) (MapsTo.restrict f S S ha):=by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    change dist (f x.val) (f y.val)≤ _* dist x.val y.val
    rw [Z5,show f x.val- f y.val =
      -h⁻¹• mirror (offset G h x.val- offset G h y.val) by rw [map_sub,smul_sub],
      Z36,Real.norm_eq_abs,abs_neg,abs_inv,Z23 hh,mirror_norm,
      ← Z5,inv_mul_le_iff₀ hh]
    push_cast
    exact (fromJet a ((hm _).mp x.property) ((hm _).mp y.property)).trans
      (by nlinarith [Z1 (Z0 hδ' hh.le) (dist_nonneg (x:=x.val) (y:=y.val))])
  obtain ⟨o,ho,he,_⟩:=ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete ha hb
    ((hm 0).mpr (by simpa using hδ.le)) (edist_ne_top _ _)
  refine ⟨o,(hm o).mp ho,?_⟩
  have ht : -h⁻¹• mirror (offset G h o)= o:=he
  have hu:=congrArg (fun x:Plane↦h• mirror x) ht
  rw [map_smul,show mirror (mirror (offset G h o))= offset G h o by simp [mirror_apply],
    smul_smul,mul_neg,mul_inv_cancel₀ hh.ne',neg_one_smul] at hu
  unfold offset at hu
  apply sub_eq_zero.mp
  calc
    _= h• mirror o - -(G o- o- h• mirror o):=by abel
    _=0:=sub_eq_zero.mpr hu.symm
lemma offset_linear (a:Jet (offset F s) p 1 B) (hf:DifferentiableAt ℝ F p)
    (u:Plane) :
    |(Z3 ℝ F p u).1-(1+s)*u.1| ≤ B*‖u‖ ∧
    |(Z3 ℝ F p u).2-(1-s)*u.2| ≤ B*‖u‖:=by
  have hd:HasFDerivAt (offset F s) _ p :=
    (hf.hasFDerivAt.sub (hasFDerivAt_id p)).sub
      (mirror.hasFDerivAt.const_smul s)
  have hm:=(Z3 ℝ (offset F s) p).le_of_opNorm_le a.der.val u
  rw [hd.fderiv,bounds] at hm
  simpa [mirror_apply,add_mul,sub_mul,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using hm
lemma centeredD_lip (ho:‖o‖≤δ) (a:∀ x,‖x‖≤ R+δ→ Jet F x 2 B)
    (hp:‖p‖≤ R) (hq:‖q‖≤ R) {u:Plane} (hu:‖u‖≤1) :
    dist (centeredD F o p u) (centeredD F o q u)≤ B* dist p q:=by
  have ht:=fromJet (fun x hx↦(a x hx).der) (norm_add_le _ _ |>.trans (add_le_add hp ho))
    (norm_add_le _ _ |>.trans (add_le_add hq ho))
  rw [dist_add_right,Z5] at ht
  rw [Z5]
  exact ((Z3 ℝ F (p+o)- Z3 ℝ F (q+o)).le_opNorm u).trans
    ((Z9 (Z8 _) hu).trans ht)
lemma centeredD_inverse (hf:Differentiable ℝ F) (hg:Differentiable ℝ G)
    (hi:Function.LeftInverse G F) (o p x:Plane) :
    centeredD F o p (centeredD G o (recenter F o p) x)= x:=by
  have he:(Z3 ℝ G (F (p+o))).toLinearMap.comp (Z3 ℝ F (p+o)).toLinearMap =
      LinearMap.id:=by
    have hh:=(hg (F (p+o))).hasFDerivAt.comp (p+o) (hf (p+o)).hasFDerivAt
    rw [hi.id] at hh
    exact congrArg ContinuousLinearMap.toLinearMap (hh.unique (hasFDerivAt_id _))
  simp only [recenter,centeredD,sub_add_cancel]
  exact DFunLike.congr_fun ((LinearMap.comp_eq_id_comm ℝ Plane).mp he) x
lemma recenter_err (F:Plane→ Plane) (h:ℝ) (o p q:Plane) :
    dist (err (recenter F o) h p) (err (recenter F o) h q) =
    dist (offset F (-h) (p+o)) (offset F (-h) (q+o)):=by
  rw [Z5,Z5]
  congr 1
  ext <;> simp [err,recenter,offset,mirror_apply] <;> ring
lemma swap_dist (p q:Plane):dist p.swap q.swap= dist p q:=by
  simp [Prod.dist_eq,max_comm]
lemma flip_err (G:Plane→ Plane) (h:ℝ) (o p q:Plane) :
    dist (err (flipBase (recenter G o)) h p) (err (flipBase (recenter G o)) h q) =
    dist (offset G h (p.swap+o)) (offset G h (q.swap+o)):=by
  rw [← swap_dist (err _ _ p),Z5,Z5]
  congr 1
  ext <;> simp [err,recenter,flipBase,offset,mirror_apply] <;> ring
lemma area_basis (L:Plane →L[ℝ] Plane) (h:area (L (1,0)) (L (0,1))=1)
    (x y:Plane):area (L x) (L y)= area x y:=by
  have he (p:Plane):L p= p.1• L (1,0)+ p.2• L (0,1):=by
    rw [← map_smul,← map_smul,← map_add]
    simp
  rw [he x,he y]
  simp only [area,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
  linear_combination (x.1*y.2-x.2*y.1)* h
lemma recenter_return (hr:0< R) (hh:0< h) (hh':h≤1/10) (ho:‖o‖≤δ)
    (hB:0≤ B) (hf:∀ x,‖x‖≤ R+δ→ Jet F x 2 B)
    (hg:∀ x,‖x‖≤ R+δ→ Jet G x 2 B)
    (af:∀ x,‖x‖≤ R+δ→ Jet (offset F (-h)) x 1 (h/10))
    (ag:∀ x,‖x‖≤ R+δ→ Jet (offset G h) x 1 (h/10))
    (hi:Function.LeftInverse G F) (hj:Function.LeftInverse F G)
    (hz:G o= o) (hv:area (Z3 ℝ F o (1,0)) (Z3 ℝ F o (0,1))=1) :
    Return (recenter F o) (recenter G o) (centeredD F o) (centeredD G o) R h (B/h):=by
  have hf':=(hf o (by linarith)).reg.differentiable (by simp)
  have hg':=(hg o (by linarith)).reg.differentiable (by simp)
  have hq {x:Plane} (hx:‖x‖≤ R):‖x+o‖≤ R+δ :=
    (norm_add_le _ _).trans (add_le_add hx ho)
  have hs {x:Plane} (hx:‖x‖≤ R):‖x.swap‖≤ R:=(flip_norm x).le.trans hx
  have hF:F o= o:=by simpa [hz] using hj o
  refine ⟨⟨hr,hh,hh',?_,?_⟩,⟨hr,hh,hh',?_,?_⟩,
    ⟨hh,hh',div_nonneg hB hh.le,?_,?_,?_⟩,⟨hh,hh',div_nonneg hB hh.le,?_,?_,?_⟩,
    ?_,?_,fun p _ _↦centeredD_inverse hf' hg' hi o p,
    fun p _ _↦centeredD_inverse hg' hf' hj o p,?_⟩
  · simp [recenter,hF]
  · intro p q hp hq'
    rw [recenter_err]
    simpa only [dist_add_right] using fromJet af (hq hp) (hq hq')
  · simp [flipBase,recenter,hz]
  · intro p q hp hq'
    rw [flip_err]
    simpa only [dist_add_right,swap_dist] using fromJet ag (hq (hs hp)) (hq (hs hq'))
  · exact fun p hp u↦(offset_linear (ag _ (hq hp)) (hg' _) u).1
  · exact fun p hp u↦(offset_linear (ag _ (hq hp)) (hg' _) u).2
  · intro p q hp hq' u hu
    rw [mul_div_cancel₀ _ hh.ne']
    exact centeredD_lip ho hg hp hq' hu
  · intro p hp u
    rw [flip_apply]
    simpa only [centeredD,sub_neg_eq_add,flip_norm,Prod.fst_swap,Prod.snd_swap] using
      (offset_linear (af _ (hq (hs hp))) (hf' _) u.swap).2
  · intro p hp u
    rw [flip_apply]
    simpa only [centeredD,← sub_eq_add_neg,flip_norm,Prod.fst_swap,Prod.snd_swap] using
      (offset_linear (af _ (hq (hs hp))) (hf' _) u.swap).1
  · intro p q hp hq' u hu
    rw [flip_apply,flip_apply,swap_dist,mul_div_cancel₀ _ hh.ne']
    simpa only [swap_dist] using centeredD_lip ho hf (hs hp) (hs hq')
      ((flip_norm u).le.trans hu)
  · intro p _ _
    simp [recenter,hi _]
  · intro p _ _
    simp [recenter,hj _]
  · simpa only [centeredD,zero_add] using area_basis _ hv
lemma return_of_offset (hr:0< R) (hh:0< h) (hh':h≤1/10)
    (hd:0<δ) (hd':δ≤1/5) (hB:0≤ B)
    (hf:∀ x,‖x‖≤ R+δ→ Jet F x 2 B)
    (hg:∀ x,‖x‖≤ R+δ→ Jet G x 2 B)
    (af:∀ x,‖x‖≤ R+δ→ Jet (offset F (-h)) x 1 (h*δ/2))
    (ag:∀ x,‖x‖≤ R+δ→ Jet (offset G h) x 1 (h*δ/2))
    (hi:Function.LeftInverse G F) (hj:Function.LeftInverse F G)
    (hv:∀ x,‖x‖≤δ→ G x= x →
      area (Z3 ℝ G x (1,0)) (Z3 ℝ G x (0,1))=1) :
    ∃ o,‖o‖≤δ∧ G o= o ∧
      Return (recenter F o) (recenter G o) (centeredD F o) (centeredD G o) R h (B/h):=by
  have he:h*δ/2≤ h/10:=by nlinarith
  obtain ⟨o,ho,hz⟩:=offset_fixed hh hd (by linarith:δ≤1)
    (fun x hx↦ag x (by linarith))
  refine ⟨o,ho,hz,recenter_return hr hh hh' ho hB hf hg
    (fun x hx↦(af x hx).enlarge he) (fun x hx↦(ag x hx).enlarge he) hi hj hz ?_⟩
  have hf':=(hf o (by linarith)).reg.differentiable (by simp)
  have hg':=(hg o (by linarith)).reg.differentiable (by simp)
  have ht:=centeredD_inverse hg' hf' hj o 0
  simp only [centeredD,recenter,zero_add,hz,sub_self] at ht
  rw [← area_basis _ (hv _ ho hz),ht,ht]
  simp [area]
end
end Saddle
namespace Circuit
open Real
noncomputable section
def rise (x:ℝ):ℝ:=smoothTransition (80*x-1)
def bell (x:ℝ):ℝ:=deriv rise x
lemma rise_smooth:Z4 ℝ ∞ rise:=by
  apply smoothTransition.contDiff.comp
  fun_prop
lemma rise_der (x:ℝ):Z35 rise (bell x) x :=
  (rise_smooth.differentiable (by simp) x).hasDerivAt
lemma bell_smooth:Z4 ℝ ∞ bell:=by
  exact contDiff_infty_iff_deriv.mp rise_smooth |>.2
lemma bell_pos (x:ℝ):0≤ bell x:=by
  exact Monotone.deriv_nonneg (g:=rise)
    (fun _ _ h↦smoothTransition.monotone (by linarith))
lemma rise_left {x:ℝ} (h:x≤1/80):rise x=0 :=
  smoothTransition.zero_of_nonpos (by linarith)
lemma rise_right {x:ℝ} (h:1/40≤ x):rise x=1 :=
  smoothTransition.one_of_one_le (by linarith)
lemma rise_zero:rise 0=0:=rise_left (by norm_num)
lemma bell_range {x:ℝ} (h:bell x≠0):1/80≤ x∧ x≤1/40:=by
  constructor
  · by_contra! he
    have he':rise =ᶠ[𝓝 x] fun _↦0:=by
      filter_upwards [gt_mem_nhds he] with y hy using rise_left hy.le
    exact h ((rise_der x).unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq he'))
  · by_contra! he
    have he':rise =ᶠ[𝓝 x] fun _↦1:=by
      filter_upwards [lt_mem_nhds he] with y hy using rise_right hy.le
    exact h ((rise_der x).unique ((hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq he'))
def arc (t:ℝ):=if t≤π/2 then rise (sin t) else 1
lemma arc_early {t:ℝ} (ht:t<π/2) :
    arc =ᶠ[𝓝 t] fun s↦rise (sin s):=by
  filter_upwards [gt_mem_nhds ht] with s hs using if_pos hs.le
lemma arc_late {t:ℝ} (ht:π/2≤ t):arc =ᶠ[𝓝 t] fun _↦1:=by
  rcases ht.eq_or_lt with h|h
  · subst t
    have h₁:1/40< sin (π/2):=by rw [sin_pi_div_two]; norm_num
    filter_upwards [continuous_sin.continuousAt.eventually (lt_mem_nhds h₁)] with s hs
    simp [arc,rise_right hs.le]
  filter_upwards [lt_mem_nhds h] with s hs using if_neg hs.not_ge
lemma arc_smooth:Z4 ℝ ∞ arc:=by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_or_ge t (π/2) with h|h
  · exact (rise_smooth.comp contDiff_sin).contDiffAt.congr_of_eventuallyEq (arc_early h)
  exact contDiffAt_const.congr_of_eventuallyEq (arc_late h)
lemma arc_zero:arc 0=0:=by
  simp [arc,show 0≤π/2 by positivity,rise_zero]
lemma arc_end:arc (2*π)=1:=(arc_late (by linarith [pi_pos]:π/2≤2*π)).eq_of_nhds
lemma arc_der {t:ℝ} (ht:t∈ Icc (0:ℝ) (2*π)) :
    Z35 arc (cos t*(rise (cos t)* bell (sin t))) t:=by
  rcases lt_or_ge t (π/2) with h|h
  · have he:cos t*(rise (cos t)* bell (sin t))= bell (sin t)*cos t:=by
      by_cases hs:bell (sin t)=0
      · simp [hs]
      have hx:1/40≤ cos t:=by
        have hp:=cos_nonneg_of_mem_Icc ⟨by linarith [ht.1,pi_pos],h.le⟩
        obtain ⟨hk,hl⟩:=bell_range hs
        nlinarith [sin_sq_add_cos_sq t]
      rw [rise_right hx,one_mul,mul_comm]
    rw [he]
    exact ((rise_der _).comp t (hasDerivAt_sin t)).congr_of_eventuallyEq (arc_early h)
  have he:rise (cos t)* bell (sin t)=0:=by
    rcases le_total t π with hl|hl
    · have hx:=cos_nonpos_of_pi_div_two_le_of_le h (by linarith [pi_pos])
      rw [rise_left (by linarith:cos t≤1/80),zero_mul]
    have hs:sin t≤0:=by
      rw [← sub_add_cancel t π,sin_add_pi]
      exact neg_nonpos.mpr (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hl)
        (by linarith [ht.2]))
    rw [show bell (sin t)=0 by by_contra hh; linarith [(bell_range hh).1],mul_zero]
  rw [he,mul_zero]
  exact (hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq (arc_late h)
end
end Circuit
namespace Evolution
noncomputable section
variable {X Y Z:Type} [Z2 X] [Z7 ℝ X]
  [Z2 Y] [Z7 ℝ Y] [Z2 Z] [Z7 ℝ Z]
  {f:X→ Y} {g:X→ Z} {x:X} {A B T:ℝ} {n:ℕ}
lemma Jet.const_smul (h:Jet f x n A) (s:ℝ):Jet (s• f) x n (|s| * A):=by
  refine ⟨h.reg.const_smul s,fun i hi ↦ ?_⟩
  rw [iteratedFDeriv_const_smul_apply (h.reg.of_le (smooth_order i)).contDiffAt,
    Z36,Real.norm_eq_abs]
  exact Z0 (h.bound i hi) (abs_nonneg _)
lemma Jet.neg (h:Jet f x n A):Jet (-f) x n A:=by
  simpa using h.const_smul (-1)
lemma Jet.sub {u:X→ Y} (h:Jet f x n A) (k:Jet u x n B) :
    Jet (f- u) x n (A+B):=by simpa [sub_eq_add_neg] using h.add k.neg
lemma shift_main {F:ℝ × X→ Y} {V:X→ Y} {φ:ℝ→ℝ}
    (hf:Z4 ℝ ∞ F) (hv:Z4 ℝ ∞ V) (hp:Z4 ℝ ∞ φ)
    (h:∀ t∈ Icc (0:ℝ) 1,∃ (L:X→ Y) (k c:ℝ),
      (∀ᶠ y in 𝓝 x,Z35 (fun s↦F (s,y)) (k• L y) t) ∧
      Z35 φ (k*c) t∧ Jet (L- c• V) x n B ∧ |k| * B≤ A) :
    Jet (((fun y↦F (1,y))- fun y↦F (0,y))-(φ 1-φ 0)• V) x n A:=by
  let M:=fun p:ℝ × X↦F p-φ p.1• V p.2
  have hm:Z4 ℝ ∞ M:=hf.sub ((hp.comp contDiff_fst).smul (hv.comp contDiff_snd))
  have he:((fun y↦F (1,y))- fun y↦F (0,y))-(φ 1-φ 0)• V =
      (fun y↦M (1,y))- fun y↦M (0,y):=by
    ext y
    simp only [M,Pi.sub_apply,Pi.smul_apply,sub_smul]
    abel
  rw [he]
  apply shift_of_deriv hm
  intro t ht
  obtain ⟨L,k,c,hl,hc,hj,hk⟩:=h t ht
  refine ⟨_,(hj.const_smul k).enlarge hk,?_⟩
  filter_upwards [hl] with y hy
  simp only [M,Pi.smul_apply,Pi.sub_apply,smul_sub,smul_smul]
  exact hy.sub (hc.smul_const (V y))
end
end Evolution
namespace Circuit
open Real
noncomputable section
open Saddle Evolution
variable {X:Type} [Z2 X] [Z7 ℝ X]
  {q:ℝ × Plane→ X} {r:ℝ→ℝ × Plane→ X} {M E J:X→ Plane}
  {a v h A t:ℝ} {p:Plane} {n:ℕ}
def peak (t s:ℝ):=bell (s* cos t)* bell (sin t)
def impulse (h:ℝ) (x:Plane):=h• mirror x
lemma impulse_reg (h:ℝ):Z4 ℝ ∞ (impulse h):=mirror.contDiff.const_smul _
lemma stroke {r:ℝ × Plane→ X} (hr:Z4 ℝ ∞ r) (he:Z4 ℝ ∞ E)
    (h₀:∀ᶠ w in 𝓝 p,E (r (0,w))=0)
    (hd:∀ s∈ Icc (0:ℝ) 1,∀ᶠ w in 𝓝 p,
      Z35 (fun u↦E (r (u,w))) (cos t• J (r (s,w))) s)
    (hj:∀ s∈ Icc (0:ℝ) 1,
      Jet ((fun w↦J (r (s,w)))- peak t s• impulse h) p n A) :
    Jet ((fun w↦E (r (1,w)))-(rise (cos t)*bell (sin t))• impulse h) p n A:=by
  let φ:ℝ→ℝ:=fun s↦rise (s*cos t)*bell (sin t)
  have hp:Z4 ℝ ∞ φ :=
    (rise_smooth.comp (contDiff_id.mul Z12)).mul Z12
  have hz:φ 1-φ 0= rise (cos t)*bell (sin t):=by simp [φ,rise_zero]
  have hd' (s):Z35 φ (cos t* peak t s) s:=by
    have e:=((rise_der _).comp s ((hasDerivAt_id' s).mul_const (cos t))).mul_const
      (bell (sin t))
    rw [show cos t* peak t s= bell (s*cos t)*(1*cos t)*bell (sin t)
      by unfold peak; ring]
    exact e
  have hm:=shift_main (x:=p) (n:=n) (A:=A) (B:=A) (he.comp hr)
    (impulse_reg h) hp (fun s hs↦⟨_,cos t,peak t s,hd s hs,hd' s,
      hj s hs,Z19 (hj s hs).nonneg (abs_cos_le_one _)⟩)
  rw [hz] at hm
  apply hm.congr
  · filter_upwards [h₀] with w hw
    simp [hw]
  exact (he.comp (hr.comp (contDiff_const.prodMk contDiff_id))).sub
    ((impulse_reg h).const_smul (rise (cos t)*bell (sin t)))
def angle (a v t:ℝ):=a+ v*t
structure Lap (a v:ℝ):Prop where
  endpoints:a=0∧ v=2*π∨ a=2*π∧ v = -(2*π)
lemma Lap.bound (l:Lap a v) : |v| ≤ 8:=by
  rcases l.endpoints with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
    rw [abs_le] <;> constructor <;> linarith [pi_pos,pi_lt_four]
lemma Lap.mem (l:Lap a v) (ht:t∈ Icc (0:ℝ) 1):angle a v t∈ Icc (0:ℝ) (2*π):=by
  unfold angle
  rcases l.endpoints with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    constructor <;> nlinarith [ht.1,ht.2,pi_pos]
lemma Lap.sine (l:Lap a v) (t:ℝ):sin (angle a v t)= sin (v*t):=by
  rcases l.endpoints with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [angle,add_comm]
lemma Lap.cosine (l:Lap a v) (t:ℝ):cos (angle a v t)= cos (v*t):=by
  rcases l.endpoints with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [angle,add_comm]
lemma Lap.scalar (l:Lap a v) (ht:t∈ Icc (0:ℝ) 1) :
    Z35 (arc∘ angle a v)
      (v* cos (angle a v t)*(rise (cos (angle a v t))* bell (sin (angle a v t)))) t:=by
  have ha:Z35 (angle a v) v t:=by
    have hh:=((hasDerivAt_id' t).const_mul v).const_add a
    rw [mul_one] at hh
    exact hh
  rw [Z14 v,mul_comm v]
  exact (arc_der (l.mem ht)).comp t ha
lemma Lap.change (l:Lap a v) :
    (arc∘ angle a v) 1-(arc∘ angle a v) 0= v/(2*π):=by
  have hn:2*π≠0:=by positivity
  rcases l.endpoints with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [angle,arc_zero,arc_end,hn]
lemma Lap.complete (l:Lap a v) (hq:Z4 ℝ ∞ q) (hm:Z4 ℝ ∞ M)
    (he:Z4 ℝ ∞ E) (hr:∀ t∈ Icc (0:ℝ) 1,Z4 ℝ ∞ (r t))
    (h₀:∀ᶠ w in 𝓝 p,M (q (0,w))= w)
    (hc:∀ t∈ Icc (0:ℝ) 1,∀ᶠ w in 𝓝 p,
      Z35 (fun u↦M (q (u,w))) ((v*cos (angle a v t))• E (q (t,w))) t)
    (hs:∀ t∈ Icc (0:ℝ) 1,∀ᶠ w in 𝓝 p,E (r t (0,w))=0)
    (hf:∀ t∈ Icc (0:ℝ) 1,∀ᶠ w in 𝓝 p,r t (1,w)= q (t,w))
    (hd:∀ t∈ Icc (0:ℝ) 1,∀ s∈ Icc (0:ℝ) 1,∀ᶠ w in 𝓝 p,
      Z35 (fun u↦E (r t (u,w))) (cos (angle a v t)• J (r t (s,w))) s)
    (hj:∀ t∈ Icc (0:ℝ) 1,∀ s∈ Icc (0:ℝ) 1,
      Jet ((fun w↦J (r t (s,w)))- peak (angle a v t) s• impulse h) p n A) :
    Jet (offset (fun w↦M (q (1,w))) (v/(2*π)* h)) p n (8*A):=by
  have ha:Z4 ℝ ∞ (arc∘ angle a v) :=
    arc_smooth.comp (by unfold angle; fun_prop)
  have hi:Jet (((fun y↦(M∘ q) (1,y))- fun y↦(M∘ q) (0,y)) -
      ((arc∘ angle a v) 1-(arc∘ angle a v) 0)• impulse h) p n (8*A):=by
    apply shift_main (B:=A) (hm.comp hq) (impulse_reg h) ha
    intro t ht
    have hk:=stroke (hr t ht) he (hs t ht) (hd t ht) (hj t ht)
    refine ⟨fun w↦E (r t (1,w)),_,_,?_,l.scalar ht,hk,?_⟩
    · filter_upwards [hc t ht,hf t ht] with w hw hx
      rw [hx]
      exact hw
    rw [abs_mul]
    exact Z1 ((Z9 (abs_nonneg _)
      (abs_cos_le_one _)).trans l.bound) hk.nonneg
  rw [l.change] at hi
  apply hi.congr
  · filter_upwards [h₀] with w hw
    simp only [offset,Function.comp_apply,Pi.sub_apply,Pi.smul_apply,hw,impulse,smul_smul]
  exact ((hm.comp (hq.comp (contDiff_const.prodMk contDiff_id))).sub contDiff_id).sub
    (mirror.contDiff.const_smul (v/(2*π)* h))
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
def splitC:ℂ →L[ℝ] Plane:=reCLM.prod imCLM
def unite:Plane →L[ℝ] ℂ :=
  (ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
    I•(ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
def zPart:Cn 2 →L[ℝ] Plane:=splitC.comp (ContinuousLinearMap.proj 0)
def wPart:Cn 2 →L[ℝ] Plane:=splitC.comp (ContinuousLinearMap.proj 1)
def start (z:ℂ) (w:Plane):Cn 2 := ![z,unite w]
lemma reim (z:ℂ):splitC z=(z.re,z.im):=rfl
lemma unite_formula (w:Plane):unite w= w.1+ I* w.2:=rfl
lemma split_unite (w:Plane):splitC (unite w)= w:=by
  simp [reim,unite_formula]
lemma unite_split (z:ℂ):unite (splitC z)= z:=by
  apply Complex.ext <;> simp [reim,unite_formula]
lemma zPart_eq (p:Cn 2):zPart p=((p 0).re,(p 0).im):=rfl
lemma wPart_eq (p:Cn 2):wPart p=((p 1).re,(p 1).im):=rfl
lemma wPart_start (z:ℂ) (w:Plane):wPart (start z w)= w:=split_unite _
lemma start_wPart {p:Cn 2} {z:ℂ} (hz:p 0= z):start z (wPart p)= p:=by
  ext i
  fin_cases i
  · exact hz.symm
  exact unite_split _
lemma splitC_le:‖splitC‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ Z21
  intro z
  rw [one_mul,reim,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (abs_re_le_norm _) (abs_im_le_norm _)
lemma unite_le:‖unite‖≤2:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  rw [unite_formula,two_mul,Prod.norm_def]
  exact (norm_add_le _ _).trans (by
    rw [norm_mul,norm_I,one_mul,norm_real,norm_real]
    exact add_le_add (Z24 _ _) (Z26 _ _))
lemma start_reg (z:ℂ):Z4 ℝ ∞ (start z):=by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact Z12
  exact unite.contDiff
variable {K:Cn 2→ℂ} {G:ℝ × Cn 2→ Cn 2} {z c:ℂ}
lemma move_straight (hg:Flow (field 0 z K) G) (t:ℝ) (p:Cn 2) :
    G (t,p) 0= p 0+ t*z:=by
  let L:Cn 2 →L[ℝ] ℂ:=ContinuousLinearMap.proj 0
  let f:=fun s:ℝ↦G (s,p) 0- s*z
  have h (s:ℝ):Z35 f 0 s:=by
    have hd:Z35 (fun r↦G (r,p) 0) (base 0 z (G (s,p))) s :=
      L.hasFDerivAt.comp_hasDerivAt (l:=L) s (hg.vel s p)
    have hh:=hd.sub ((hasDerivAt_id' s).ofReal_comp.mul_const z)
    simp only [base,zero_mul,zero_add,ofReal_one,one_mul,sub_self] at hh
    exact hh
  have he:=is_const_of_deriv_eq_zero (fun s↦(h s).differentiableAt)
    (fun s↦(h s).deriv) t 0
  rw [← sub_eq_iff_eq_add]
  simpa [f,hg.zero] using he
lemma move_exp (hg:Flow (field c 0 K) G) (t:ℝ) (p:Cn 2) :
    G (t,p) 0= exp (t*c)* p 0:=by
  let L:Cn 2 →L[ℝ] ℂ:=ContinuousLinearMap.proj 0
  let f:=fun s:ℝ↦exp (-(s*c))* G (s,p) 0
  have h (s:ℝ):Z35 f 0 s:=by
    have hd:Z35 (fun r↦G (r,p) 0) (base c 0 (G (s,p))) s :=
      L.hasFDerivAt.comp_hasDerivAt (l:=L) s (hg.vel s p)
    have hh:=((hasDerivAt_id' s).ofReal_comp.mul_const c).neg.cexp.mul hd
    simp only [Pi.neg_apply] at hh
    rw [show exp (-((s:ℂ)*c)) * -(↑(1:ℝ)*c)* G (s,p) 0 +
      exp (-((s:ℂ)*c))* base c 0 (G (s,p))=0 by simp [base]; ring] at hh
    exact hh
  have he:=is_const_of_deriv_eq_zero (fun s↦(h s).differentiableAt)
    (fun s↦(h s).deriv) t 0
  have he':(exp ((t:ℂ)*c))⁻¹* G (t,p) 0= p 0:=by simpa [f,hg.zero,exp_neg] using he
  rw [← he',mul_inv_cancel_left₀ (exp_ne_zero _)]
def circle (G:ℝ × Cn 2→ Cn 2) (v:ℝ) (p:ℝ × Plane):Cn 2 :=
  G (v*p.1,start 1 p.2)
def sweep (G H:ℝ × Cn 2→ Cn 2) (v t:ℝ) (p:ℝ × Plane):Cn 2 :=
  H ((p.1-1)*Real.cos (v*t),circle G v (t,p.2))
def step (G:ℝ × Cn 2→ Cn 2) (v:ℝ) (w:Plane):Plane :=
  wPart (G (v,start 1 w))
variable {H:ℝ × Cn 2→ Cn 2} {v t s:ℝ} {w:Plane}
lemma circle_reg (hg:Flow (field I 0 K) G) (v:ℝ):Z4 ℝ ∞ (circle G v) :=
  hg.reg.comp ((contDiff_const.mul contDiff_fst).prodMk ((start_reg 1).comp contDiff_snd))
lemma sweep_reg (hg:Flow (field I 0 K) G) (hh:Flow (field 0 1 K) H) (v t:ℝ) :
    Z4 ℝ ∞ (sweep G H v t) :=
  hh.reg.comp (((contDiff_fst.sub Z12).mul Z12).prodMk
    ((circle_reg hg v).comp (contDiff_const.prodMk contDiff_snd)))
lemma step_reg (hg:Flow (field I 0 K) G) (v:ℝ):Z4 ℝ ∞ (step G v) :=
  wPart.contDiff.comp (hg.reg.comp (contDiff_const.prodMk (start_reg 1)))
lemma circle_base (hg:Flow (field I 0 K) G) :
    zPart (circle G v (t,w))=(Real.cos (v*t),Real.sin (v*t)):=by
  rw [zPart_eq]
  simp only [circle,move_exp hg,show start 1 w 0=1 from rfl,mul_one,
    exp_ofReal_mul_I_re,exp_ofReal_mul_I_im]
lemma sweep_base (hg:Flow (field I 0 K) G) (hh:Flow (field 0 1 K) H) :
    zPart (sweep G H v t (s,w))=(s*Real.cos (v*t),Real.sin (v*t)):=by
  have h:=circle_base (v:=v) (w:=w) (t:=t) hg
  rw [zPart_eq] at h ⊢
  obtain ⟨hr,hi⟩:=Prod.mk.inj h
  simp only [sweep,move_straight hh,mul_one,add_re,add_im,ofReal_re,ofReal_im,hr,hi]
  congr 1 <;> ring
lemma sweep_end (hh:Flow (field 0 1 K) H) :
    sweep G H v t (1,w)= circle G v (t,w):=by simp [sweep,hh.zero]
lemma circle_start (hg:Flow (field I 0 K) G):circle G v (0,w)= start 1 w:=by
  simp [circle,hg.zero]
lemma step_origin (hg:Flow (field I 0 K) G) (hv:exp (↑v*I)=1) (w:Plane) :
    start 1 (step G v w)= G (v,start 1 w):=by
  apply start_wPart
  rw [move_exp hg,hv,one_mul]
  rfl
lemma step_inverse (hg:Flow (field I 0 K) G) (hv:exp (↑v*I)=1) :
    Function.LeftInverse (step G (-v)) (step G v):=by
  intro w
  change wPart (G (-v,start 1 (step G v w)))= w
  rw [step_origin hg hv,← hg.group,neg_add_cancel,hg.zero,wPart_start]
lemma step_pair (hg:Flow (field I 0 K) G) :
    Function.LeftInverse (step G (2*Real.pi)) (step G (-(2*Real.pi))) ∧
    Function.LeftInverse (step G (-(2*Real.pi))) (step G (2*Real.pi)):=by
  have he:exp (↑(2*Real.pi)*I)=1:=by push_cast; exact exp_two_pi_mul_I
  have he':exp (↑(-(2*Real.pi))*I)=1:=by rw [ofReal_neg,neg_mul,exp_neg,he,inv_one]
  exact ⟨by simpa only [neg_neg] using step_inverse hg he',step_inverse hg he⟩
lemma field_circle (hg:Flow (field I 0 K) G) :
    field I 0 K (circle G v (t,w)) =
    (-Real.sin (v*t))• field 0 1 K (circle G v (t,w)) +
      Real.cos (v*t)• turn (field 0 1 K) (circle G v (t,w)):=by
  have h:=circle_base (v:=v) (w:=w) (t:=t) hg
  rw [zPart_eq] at h
  obtain ⟨hr,hi⟩:=Prod.mk.inj h
  have he:I* circle G v (t,w) 0=↑(-Real.sin (v*t))+↑(Real.cos (v*t))*I:=by
    apply Complex.ext <;> simp only [mul_re,mul_im,add_re,add_im,ofReal_re,ofReal_im,I_re,I_im,hr,hi] <;> ring
  funext i
  fin_cases i <;> simp [field,base,turn,horiz,he,real_smul]
  ring
lemma circle_der (hg:Flow (field I 0 K) G) :
    Z35 (fun r↦circle G v (r,w))
      (v• field I 0 K (circle G v (t,w))) t:=by
  have he:=(hg.vel (v*t) (start 1 w)).scomp t ((hasDerivAt_id' t).const_mul v)
  rw [mul_one] at he
  exact he
lemma sweep_der (hh:Flow (field 0 1 K) H) :
    Z35 (fun r↦sweep G H v t (r,w))
      (Real.cos (v*t)• field 0 1 K (sweep G H v t (s,w))) s:=by
  have he:=(hh.vel ((s-1)*Real.cos (v*t)) (circle G v (t,w))).scomp s
    (((hasDerivAt_id' s).sub_const 1).mul_const (Real.cos (v*t)))
  rw [one_mul] at he
  exact he
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
abbrev Motion:=ℝ × Cn 2→ Cn 2
def stamp (H V:Motion) (p:Cn 2) :=
  wPart (H (1,V (-(zPart p).2,H (-(zPart p).1,p))))
def compD (m:Cn 2→ Plane) (P:Field) (p:Cn 2):=Z3 ℝ m p (P p)
def upD (H V:Motion) (K:Cn 2→ℂ) :=
  compD (stamp H V) (turn (field 0 1 K))
def changeD (H V:Motion) (K:Cn 2→ℂ) :=
  compD (upD H V K) (field 0 1 K)
variable {G H V:Motion} {K:Cn 2→ℂ} {p:Cn 2} {P Q:Field}
lemma turn_up (K:Cn 2→ℂ):turn (field 0 1 K)= field 0 I K:=by
  rw [field_turn,mul_zero,mul_one]
lemma field_reg (hk:Z4 ℝ ∞ K) (c a:ℂ):Z4 ℝ ∞ (field c a K):=by
  have hb:Z4 ℝ ∞ (base c a):=by unfold base; fun_prop
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact hb
  exact hb.neg.mul hk
lemma stamp_reg (hh:Flow (field 0 1 K) H) (hv:Flow (field 0 I K) V) :
    Z4 ℝ ∞ (stamp H V):=by
  exact wPart.contDiff.comp (hh.reg.comp (contDiff_const.prodMk
    (hv.reg.comp (zPart.contDiff.snd.neg.prodMk
      (hh.reg.comp (zPart.contDiff.fst.neg.prodMk contDiff_id))))))
lemma stamp_base (hh:Flow (field 0 1 K) H) (hv:Flow (field 0 I K) V)
    (hp:p 0=1):stamp H V p= wPart p:=by
  simp only [stamp,zPart_eq,hp,one_re,one_im,neg_zero,hv.zero,← hh.group,
    add_neg_cancel,hh.zero]
lemma stamp_x (hh:Flow (field 0 1 K) H) (p:Cn 2) (t:ℝ) :
    stamp H V (H (t,p))= stamp H V p:=by
  simp only [stamp,zPart_eq,move_straight hh,mul_one,add_im,ofReal_im,add_zero,add_re,
    ofReal_re,← hh.group,neg_add_rev]
  ring_nf
lemma stamp_y (hh:Flow (field 0 1 K) H) (hv:Flow (field 0 I K) V)
    (hx:(zPart p).1=0) (t:ℝ):stamp H V (V (t,p))= stamp H V p:=by
  rw [zPart_eq] at hx
  change (p 0).re=0 at hx
  simp only [stamp,zPart_eq,move_straight hv,add_re,add_im,mul_re,mul_im,I_re,I_im,
    ofReal_re,ofReal_im,hx,mul_zero,mul_one,sub_zero,neg_zero,add_zero,
    hh.zero,← hv.group]
  ring_nf
lemma compD_null {m:Cn 2→ Plane} (hm:Z4 ℝ ∞ m) (hg:Flow P G)
    (he:∀ t,m (G (t,p))= m p):compD m P p=0:=by
  have h:=(hm.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (l:=m)
    0 (hg.vel 0 p)
  rw [hg.zero] at h
  exact h.unique ((hasDerivAt_const (0:ℝ) (m p)).congr_of_eventuallyEq
    (Eventually.of_forall he))
lemma stamp_fixed (hh:Flow (field 0 1 K) H) (hv:Flow (field 0 I K) V) (p:Cn 2) :
    compD (stamp H V) (field 0 1 K) p=0 :=
  compD_null (stamp_reg hh hv) hh (stamp_x hh p)
lemma stamp_flat (hh:Flow (field 0 1 K) H) (hv:Flow (field 0 I K) V)
    (hx:(zPart p).1=0):upD H V K p=0:=by
  rw [upD,turn_up]
  exact compD_null (stamp_reg hh hv) hv (stamp_y hh hv hx)
lemma compD_reg {m:Cn 2→ Plane} (hm:Z4 ℝ ∞ m) (hp:Z4 ℝ ∞ P) :
    Z4 ℝ ∞ (compD m P) :=
  (hm.fderiv_right (m := ∞) (by simp)).clm_apply hp
lemma upD_reg (hk:Z4 ℝ ∞ K) (hh:Flow (field 0 1 K) H)
    (hv:Flow (field 0 I K) V):Z4 ℝ ∞ (upD H V K):=by
  rw [upD,turn_up]
  exact compD_reg (stamp_reg hh hv) (field_reg hk 0 I)
lemma changeD_reg (hk:Z4 ℝ ∞ K) (hh:Flow (field 0 1 K) H)
    (hv:Flow (field 0 I K) V):Z4 ℝ ∞ (changeD H V K) :=
  compD_reg (upD_reg hk hh hv) (field_reg hk 0 1)
lemma compD_chain {m:Cn 2→ Plane} (hm:Z4 ℝ ∞ m)
    (hp:Z4 ℝ ∞ P) (p u:Cn 2) :
    Z3 ℝ (compD m P) p u= Z3 ℝ (Z3 ℝ m) p u (P p) +
      Z3 ℝ m p (Z3 ℝ P p u):=by
  have h:=(((hm.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p).hasFDerivAt
    ).clm_apply (hp.differentiable (by simp) p).hasFDerivAt
  unfold compD
  rw [h.fderiv]
  simp [add_comm]
lemma compD_commute {m:Cn 2→ Plane} (hm:Z4 ℝ ∞ m) (hp:Z4 ℝ ∞ P)
    (hq:Z4 ℝ ∞ Q) (hz:∀ y,compD m P y=0) (p:Cn 2) :
    compD (compD m Q) P p= Z3 ℝ m p (curvature P Q p):=by
  have h:=compD_chain hm hp p (Q p)
  rw [show compD m P= Function.const (Cn 2) 0 from funext hz,fderiv_const] at h
  have he:Z3 ℝ (Z3 ℝ m) p (P p) (Q p) =
      Z3 ℝ (Z3 ℝ m) p (Q p) (P p) :=
    (hm.contDiffAt.isSymmSndFDerivAt
      (by simp; exact WithTop.coe_le_coe.mpr (le_top:(2:ℕ∞) ≤ ⊤))).eq _ _
  rw [compD,compD_chain hm hq,he,curvature,map_sub]
  change (0:Plane)= _ at h
  rw [eq_neg_of_add_eq_zero_left h.symm]
  abel
lemma changeD_eq (hk:Z4 ℝ ∞ K) (hh:Flow (field 0 1 K) H)
    (hv:Flow (field 0 I K) V) (p:Cn 2) :
    changeD H V K p= Z3 ℝ (stamp H V) p
      (curvature (field 0 1 K) (turn (field 0 1 K)) p) :=
  compD_commute (stamp_reg hh hv) (field_reg hk _ _) (by rw [turn_up]; exact field_reg hk _ _)
    (stamp_fixed hh hv) p
lemma circle_stamp (hg:Flow (field I 0 K) G) (hh:Flow (field 0 1 K) H)
    (hv:Flow (field 0 I K) V) (v t:ℝ) (w:Plane) :
    Z35 (fun u↦stamp H V (circle G v (u,w)))
      ((v*Real.cos (v*t))• upD H V K (circle G v (t,w))) t:=by
  have hm:=((stamp_reg hh hv).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    (l:=stamp H V) t (circle_der (v:=v) (w:=w) hg)
  have he:=stamp_fixed hh hv (circle G v (t,w))
  unfold compD at he
  rw [field_circle hg,map_smul,map_add,map_smul,map_smul,he,smul_zero,zero_add,
    smul_smul] at hm
  exact hm
lemma sweep_stamp (hk:Z4 ℝ ∞ K) (hh:Flow (field 0 1 K) H)
    (hv:Flow (field 0 I K) V) (G:Motion) (v t s:ℝ) (w:Plane) :
    Z35 (fun u↦upD H V K (sweep G H v t (u,w)))
      (Real.cos (v*t)• changeD H V K (sweep G H v t (s,w))) s:=by
  have hm:=((upD_reg hk hh hv).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    (l:=upD H V K) s (sweep_der (G:=G) (v:=v) (t:=t) (w:=w) hh)
  rw [map_smul] at hm
  exact hm
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
variable {G H V:Motion} {K:Cn 2→ℂ} {a v h A:ℝ} {p:Plane} {n:ℕ}
lemma Lap.period (l:Lap a v):exp (↑v*I)=1:=by
  have e:exp (↑(2*Real.pi)*I)=1:=by push_cast; exact exp_two_pi_mul_I
  rcases l.endpoints with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact e
  rw [ofReal_neg,neg_mul,exp_neg,e,inv_one]
lemma Lap.offset_bound (l:Lap a v) (hk:Z4 ℝ ∞ K) (hg:Flow (field I 0 K) G)
    (hh:Flow (field 0 1 K) H) (hv:Flow (field 0 I K) V)
    (hj:∀ t∈ Icc (0:ℝ) 1,∀ s∈ Icc (0:ℝ) 1,
      Jet ((fun w↦changeD H V K (sweep G H v t (s,w))) -
        peak (v*t) s• impulse h) p n A) :
    Jet (offset (step G v) (v/(2*Real.pi)* h)) p n (8*A):=by
  have he:(fun w↦stamp H V (circle G v (1,w)))= step G v:=by
    funext w
    simp only [circle,mul_one,step]
    apply stamp_base hh hv
    rw [move_exp hg,l.period,one_mul]
    rfl
  rw [← he]
  apply l.complete (J:=changeD H V K) (circle_reg hg v) (stamp_reg hh hv)
    (upD_reg hk hh hv) (fun t _↦sweep_reg hg hh v t)
  · filter_upwards with w
    rw [circle_start hg,stamp_base hh hv (by rfl),wPart_start]
  · intro t _
    rw [l.cosine]
    exact Eventually.of_forall (circle_stamp hg hh hv v t)
  · intro t _
    filter_upwards with w
    apply stamp_flat hh hv
    rw [sweep_base hg hh,zero_mul]
  · exact fun _ _↦Eventually.of_forall fun _↦sweep_end hh
  · intro t _ s _
    rw [l.cosine]
    exact Eventually.of_forall (sweep_stamp hk hh hv G v t s)
  intro t ht s hs
  unfold peak
  rw [l.sine,l.cosine]
  exact hj t ht s hs
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
def vertical:Plane →L[ℝ] Cn 2 :=
  ContinuousLinearMap.pi ![0,unite]
lemma vertical_eq (w:Plane):vertical w= vert (unite w):=by
  funext i
  fin_cases i <;> rfl
lemma start_eq (z:ℂ) (w:Plane):start z w = ![z,(0:ℂ)]+ vertical w:=by
  rw [vertical_eq]
  funext i
  fin_cases i <;> simp [start,vert]
lemma start_diff (z:ℂ) (w:Plane):HasFDerivAt (start z) vertical w:=by
  rw [show start z= fun x ↦ ![z,(0:ℂ)]+ vertical x from funext (start_eq z)]
  exact vertical.hasFDerivAt.const_add _
variable {G H V:Motion} {K:Cn 2→ℂ} {u d σ:Cn 2→ℝ} {p:Cn 2} {w:Plane}
lemma step_diff (hg:Flow (field I 0 K) G) (t:ℝ) (w y:Plane) :
    Z3 ℝ (step G t) w y= wPart (column G (start 1 w) (unite y) t):=by
  have he:Z4 ℝ ∞ (fun q↦G (t,q)):=hg.reg.comp (contDiff_const.prodMk contDiff_id)
  have hd:HasFDerivAt (step G t)
      (wPart.comp ((jac G t (start 1 w)).comp vertical)) w :=
    wPart.hasFDerivAt.comp w (((he.differentiable (by simp)) _).hasFDerivAt.comp w
      (start_diff 1 w))
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply,vertical_eq,column]
lemma step_area (hk:Z4 ℝ ∞ K) (hg:Flow (field I 0 K) G)
    (hc:∀ t∈ Icc (0:ℝ) (2*Real.pi),Connection u (G (t,start 1 w)) K d σ)
    (he:step G (2*Real.pi) w= w) :
    area (Z3 ℝ (step G (2*Real.pi)) w (1,0)) (Z3 ℝ (step G (2*Real.pi)) w (0,1)) =
      1:=by
  have hh:Lift.Path G (field I 0 K) (start 1 w) (2*Real.pi) u d σ K I 0 :=
    ⟨by positivity,field_reg hk _ _,hg,hc,fun _ _↦Filter.EventuallyEq.rfl⟩
  have hz:exp (↑(2*Real.pi)*I)=1:=by push_cast; exact exp_two_pi_mul_I
  have ho:=step_origin hg hz w
  rw [he] at ho
  rw [step_diff hg,step_diff hg,show unite (1,0)=1 by simp [unite_formula],
    show unite (0,1)= I by simp [unite_formula]]
  exact hh.loop ho.symm
lemma changeD_ham (hk:Z4 ℝ ∞ K) (hh:Flow (field 0 1 K) H)
    (hv:Flow (field 0 I K) V) (hc:Connection u p K d σ) :
    changeD H V K p =
      Z3 ℝ (stamp H V) p (ham (fun x↦σ x/d x) p (d p)):=by
  rw [changeD_eq hk hh hv,hc.bend]
  unfold potential
  simp only [base,zero_mul,zero_add,norm_one,one_pow,one_mul]
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
variable {G H V:Motion} {K:Cn 2→ℂ} {u d σ:Cn 2→ℝ} {R h B δ:ℝ}
lemma circuit_return (hr:0< R) (hh:0< h) (hh':h≤1/10)
    (hd:0<δ) (hd':δ≤1/5) (hb:0≤ B)
    (hk:Z4 ℝ ∞ K) (hg:Flow (field I 0 K) G) (hx:Flow (field 0 1 K) H)
    (hy:Flow (field 0 I K) V)
    (hc:∀ w:Plane,‖w‖≤δ→∀ t∈ Icc (0:ℝ) (2*Real.pi),
      Connection u (G (t,start 1 w)) K d σ)
    (hg':∀ v,|v| ≤ 8→∀ w:Plane,‖w‖≤ R+δ→ Jet (step G v) w 2 B)
    (hj:∀ v,|v| ≤ 8→∀ p:Plane,‖p‖≤ R+δ →
      ∀ t∈ Icc (0:ℝ) 1,∀ s∈ Icc (0:ℝ) 1,
        Jet ((fun w↦changeD H V K (sweep G H v t (s,w))) -
          peak (v*t) s• impulse h) p 1 (h*δ/16)) :
    ∃ o,‖o‖≤δ∧ step G (2*Real.pi) o= o ∧
      Return (recenter (step G (-(2*Real.pi))) o) (recenter (step G (2*Real.pi)) o)
        (centeredD (step G (-(2*Real.pi))) o) (centeredD (step G (2*Real.pi)) o) R h (B/h):=by
  have lp:Lap 0 (2*Real.pi):=⟨Or.inl ⟨rfl,rfl⟩⟩
  have lm:Lap (2*Real.pi) (-(2*Real.pi)):=⟨Or.inr ⟨rfl,rfl⟩⟩
  have hp:2*Real.pi≠0:=by positivity
  apply return_of_offset hr hh hh' hd hd' hb (hg' _ lm.bound) (hg' _ lp.bound)
    _ _ (step_pair hg).1 (step_pair hg).2
  · exact fun x hδ he↦step_area hk hg (hc _ hδ) he
  · intro x he
    have hq:=lm.offset_bound hk hg hx hy (hj _ lm.bound x he)
    rw [neg_div,div_self hp,neg_one_mul] at hq
    exact hq.enlarge (by linarith)
  intro x he
  have hq:=lp.offset_bound hk hg hx hy (hj _ lp.bound x he)
  rw [div_self hp,one_mul] at hq
  exact hq.enlarge (by linarith)
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
def pack:(ℂ × ℂ) →L[ℝ] Cn 2 :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℂ ℂ,ContinuousLinearMap.snd ℝ ℂ ℂ]
lemma pair_norm {p:Cn 2} {a:ℝ} (hz:‖p 0‖≤ a) (hw:‖p 1‖≤ a) :
    ‖p‖≤ a:=by
  refine (pi_norm_le_iff_of_nonneg ((Z8 _).trans hz)).mpr fun i ↦ ?_
  fin_cases i
  · exact hz
  exact hw
lemma pack_le:‖pack‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ Z21
  intro q
  rw [one_mul,Prod.norm_def]
  exact pair_norm (Z24 _ _) (Z26 _ _)
def pick (i:Fin 2):Cn 2 →L[ℝ] ℂ:=ContinuousLinearMap.proj i
lemma pick_le (i:Fin 2):‖pick i‖≤1 :=
  ContinuousLinearMap.opNorm_le_bound _ Z21 fun p↦by
    rw [one_mul]
    exact norm_le_pi_norm p i
lemma zPart_le:‖zPart‖≤1 :=
  (splitC.opNorm_comp_le (pick 0)).trans (mul_le_one₀ splitC_le (Z8 _) (pick_le 0))
lemma wPart_le:‖wPart‖≤1 :=
  (splitC.opNorm_comp_le (pick 1)).trans (mul_le_one₀ splitC_le (Z8 _) (pick_le 1))
variable {c a:ℂ} {K:Cn 2→ℂ} {G:Motion} {ε t:ℝ} {p:Cn 2}
lemma field_jet (hc:‖c‖≤1) (ha:‖a‖≤1) (hk:Jet K p 2 ε)
    (he:ε≤1) (hz:‖p 0‖≤20) :
    Jet (field c a K) p 2 324∧ Jet (pick 1∘ field c a K) p 2 (324*ε):=by
  have h₀:Jet (pick 0) p 2 20:=linear _ ((pick_le 0).trans (by norm_num)) hz
  have h₁:Jet (base c a) p 2 81:=by
    have h₂:=((Jet.const (x:=p) hc).bilinear (ContinuousLinearMap.mul ℝ ℂ)
      (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) h₀).add (Jet.const ha)
    exact h₂.enlarge (by norm_num)
  have h₂:Jet (pick 1∘ field c a K) p 2 (324*ε):=by
    have h₃:=h₁.neg.bilinear (ContinuousLinearMap.mul ℝ ℂ)
      (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) hk
    exact h₃.enlarge (by norm_num)
  refine ⟨?_,h₂⟩
  have heq:field c a K= pack∘(fun y↦(base c a y,(pick 1∘ field c a K) y)):=by
    funext y i
    fin_cases i <;> rfl
  rw [heq]
  exact ((h₁.enlarge (show (81:ℝ)≤324 by norm_num)).pair
    (h₂.enlarge (by linarith))).post pack pack_le
lemma travel (hg:Flow (field c a K) G) (hc:‖c‖≤1) (ha:‖a‖≤1)
    (hk:∀ p,‖K p‖≤ε) (ht : |t| ≤ 10)
    (hz:∀ s∈ Icc (0:ℝ) 1,‖G (s*t,p) 0‖≤20) :
    ‖G (t,p) 1- p 1‖≤210*ε:=by
  have he:=(Z8 _).trans (hk p)
  let f:=fun s:ℝ↦G (s*t,p) 1
  let g:=fun s:ℝ↦t•(field c a K (G (s*t,p)) 1)
  have hv (s:ℝ):Z35 f (g s) s:=by
    have hv':Z35 (fun r↦G (r,p) 1) (field c a K (G (s*t,p)) 1) (s*t) :=
      (pick 1).hasFDerivAt.comp_hasDerivAt (s*t) (hg.vel _ _)
    exact hv'.scomp s (by simpa using (hasDerivAt_id' s).mul_const t :
      Z35 (fun r↦r*t) t s)
  have hb (s) (hs:s∈ Ico (0:ℝ) 1):‖g s‖≤210*ε:=by
    let q:=G (s*t,p)
    have hb':‖base c a q‖≤21:=by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have hq:‖q 0‖≤20:=hz s ⟨hs.1,hs.2.le⟩
      linarith [mul_le_mul hc hq (Z8 _) Z21]
    change ‖t•(-base c a q* K q)‖≤ _
    rw [Z36,Real.norm_eq_abs,norm_mul,norm_neg]
    exact (mul_le_mul ht (mul_le_mul hb' (hk q) (Z8 _) (by norm_num))
      (by positivity) (by norm_num)).trans (by linarith)
  simpa [f,hg.zero] using norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _↦(hv s).hasDerivWithinAt) hb
structure Drift (G:Motion) (B ε:ℝ):Prop where
  jet:∀ {t:ℝ} {p:Cn 2},|t| ≤ 10→‖p‖≤10→ Jet G (t,p) 2 B
  shift:∀ {t:ℝ} {p:Cn 2},|t| ≤ 10→‖p‖≤10 →
    Jet (wPart∘ G- wPart∘ Prod.snd) (t,p) 2 (B*ε)
  move:∀ {t:ℝ} {p:Cn 2},|t| ≤ 10→‖p‖≤10 →
    ‖G (t,p) 1‖≤‖p 1‖+210*ε
lemma drift_uniform :
    ∃ B:ℝ,1≤ B∧∀ {ε:ℝ} {K:Cn 2→ℂ},ε≤1/10000→(∀ p,Jet K p 2 ε) →
      ∀ {c a:ℂ} {G:Motion},Flow (field c a K) G →
        ((c= I∧ a=0)∨(c=0∧‖a‖≤1))→ Drift G B ε:=by
  obtain ⟨D,hD,hd⟩:=uniform_flow 2 324 (by norm_num)
  obtain ⟨C,hC,hc⟩:=flow_shift (X:=Cn 2) (Y:=Plane) 2 324 (by norm_num)
  refine ⟨max D (C*324),hD.trans (Z24 _ _),?_⟩
  intro ε K he hk c a G hg ha
  have he₀:=(hk 0).nonneg
  have h₀:‖c‖≤1∧‖a‖≤1:=by
    rcases ha with ⟨rfl,rfl⟩|⟨rfl,hh⟩ <;> simp [*]
  have hreg:=field_reg (hk 0).reg c a
  have hz {t:ℝ} {p:Cn 2} (ht : |t| ≤ 10) (hp:‖p‖≤10) :
      ‖G (t,p) 0‖≤20:=by
    have hp':=(norm_le_pi_norm p 0).trans hp
    rcases ha with ⟨rfl,rfl⟩|⟨rfl,hh⟩
    · rw [move_exp hg,norm_mul,norm_exp_ofReal_mul_I,one_mul]
      linarith
    rw [move_straight hg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_real,Real.norm_eq_abs]
    linarith [Z9 (abs_nonneg t) hh]
  have ht' {t:ℝ} (ht : |t| ≤ 10) {s} (hs:s∈ Icc (0:ℝ) 1) : |s*t| ≤ 10:=by
    rw [abs_mul,Z20 hs.1]
    exact (Z19 (abs_nonneg _) hs.2).trans ht
  have hm {t:ℝ} {p:Cn 2} (ht : |t| ≤ 10) (hp:‖p‖≤10) :
      ‖G (t,p) 1‖≤‖p 1‖+210*ε:=by
    have hl:=travel hg h₀.1 h₀.2 (fun p↦(hk p).val) ht
      (fun _ hs↦hz (ht' ht hs) hp)
    exact (Z18 _ _).trans (by linarith)
  have hj {t:ℝ} {p:Cn 2} (ht : |t| ≤ 10) (hp:‖p‖≤10) :
      Jet (field c a K) (G (t,p)) 2 324∧‖G (t,p)‖≤324 ∧
      Jet (wPart∘ field c a K) (G (t,p)) 2 (324*ε):=by
    obtain ⟨h₁,h₂⟩:=field_jet h₀.1 h₀.2 (hk _) (by linarith) (hz ht hp)
    exact ⟨h₁,pair_norm ((hz ht hp).trans (by norm_num)) ((hm ht hp).trans
      (by linarith [(norm_le_pi_norm p 1).trans hp])),h₂.post splitC splitC_le⟩
  refine ⟨?_,?_,hm⟩
  · intro t p ht hp
    refine (hd hg hreg (ht.trans (by norm_num)) ?_).enlarge (Z24 _ _)
    intro s hs
    have h:=hj (ht' ht hs) hp
    exact ⟨h.1,h.2.1⟩
  intro t p ht hp
  refine (hc (L:=wPart) hg hreg (ht.trans (by norm_num))
    (fun _ hs↦hj (ht' ht hs) hp)).enlarge ?_
  rw [← Z14]
  exact Z1 (Z26 _ _) he₀
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
def grow (B S:ℝ):=2*B*S^2+S
structure Trail {X:Type} [Z2 X] [Z7 ℝ X]
    (f:X→ Cn 2) (m:X→ Plane) (x:X) (S ε:ℝ):Prop where
  jet:Jet f x 2 S
  shift:Jet (wPart∘ f- m) x 2 (S*ε)
variable {B S ε:ℝ} {G H V:Motion} {K:Cn 2→ℂ} {p:Cn 2} {w:Plane} {s v t:ℝ}
lemma grow_le (hb:1≤ B) (S:ℝ):S≤ grow B S:=by
  unfold grow
  exact Z41 (Z31 (by linarith) (sq_nonneg _))
lemma Drift.extend {X:Type} [Z2 X] [Z7 ℝ X]
    {f:X→ Cn 2} {m:X→ Plane} {x:X} {T:X→ℝ}
    (hg:Drift G B ε) (_hb:1≤ B) (hs:1≤ S) (h:Trail f m x S ε)
    (ht:Jet T x 2 S) (ht' : |T x| ≤ 10) (hp:‖f x‖≤10) :
    Trail (fun y↦G (T y,f y)) m x (grow B S) ε:=by
  let a:=fun y↦(T y,f y)
  have ha:Jet a x 2 S:=ht.pair h.jet
  constructor
  · have h₁:=Jet.comp (f:=a) (x:=x) (hg.jet ht' hp) ha hs
    refine h₁.enlarge ?_
    norm_num [Nat.factorial,grow]
    linarith
  have h₂:=Jet.comp (f:=a) (x:=x) (hg.shift ht' hp) ha hs
  have h₃:=h₂.add h.shift
  rw [show (wPart∘ G- wPart∘ Prod.snd)∘ a+(wPart∘ f- m) =
    wPart∘(fun y↦G (T y,f y))- m from by
      funext y
      simp only [Pi.add_apply,Pi.sub_apply,Function.comp_apply,a,sub_add_sub_cancel]] at h₃
  refine h₃.enlarge ?_
  norm_num [Nat.factorial,grow]
  exact le_of_eq (by ring)
lemma unchanged {X:Type} [Z2 X] [Z7 ℝ X]
    {f:X→ Cn 2} {m:X→ Plane} {x:X}
    (h:Jet f x 2 S) (he:0≤ε) (e:∀ y,wPart (f y)= m y):Trail f m x S ε:=by
  refine ⟨h,?_⟩
  rw [show wPart∘ f= m from funext e,sub_self]
  exact Jet.const (by simpa using Z31 h.nonneg he:‖(0:Plane)‖≤ S*ε)
lemma unite_small (hw:‖w‖≤23/10):‖unite w‖≤7/2:=by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hw
  have he:‖unite w‖^2= w.1*w.1+w.2*w.2:=by
    rw [← normSq_eq_norm_sq,normSq_apply]
    simp [unite_formula]
  nlinarith [(sq_le_sq.mpr (hw.1.trans (le_abs_self _))),
    (sq_le_sq.mpr (hw.2.trans (le_abs_self _)))]
lemma start_small (hw:‖w‖≤23/10):‖start 1 w‖≤7/2 :=
  pair_norm (by change ‖(1:ℂ)‖≤ _; norm_num) (unite_small hw)
lemma trail_start (hw:‖w‖≤23/10) (he:0≤ε) :
    Trail (start 1) id w 10 ε:=by
  refine unchanged ?_ he (wPart_start 1)
  have h₁:Jet unite w 2 10 :=
    linear _ (unite_le.trans (by norm_num)) ((unite_small hw).trans (by norm_num))
  have h₂:Jet (fun _:Plane↦(1:ℂ)) w 2 10:=Jet.const (by norm_num)
  rw [show start 1= pack∘(fun y↦((1:ℂ),unite y)) by
    funext y i
    fin_cases i <;> rfl]
  exact (h₂.pair h₁).post pack pack_le
lemma trail_leg (hb:1≤ B) (he:0≤ε) (gd:Drift G B ε)
    (hv : |v| ≤ 8) (hw:‖w‖≤23/10) :
    Trail (fun y↦G (v,start 1 y)) id w (grow B 10) ε :=
  gd.extend hb (by norm_num) (trail_start hw he) (T:=fun _↦v)
    (Jet.const (by simpa using hv.trans (show (8:ℝ)≤10 by norm_num)))
    (hv.trans (by norm_num)) ((start_small hw).trans (by norm_num))
lemma step_jet (hb:1≤ B) (he:0≤ε) (gd:Drift G B ε)
    (hv : |v| ≤ 8) (hw:‖w‖≤23/10):Jet (step G v) w 2 (grow B 10) :=
  (trail_leg hb he gd hv hw).jet.post wPart wPart_le
lemma leg_small (hg:Flow (field I 0 K) G) (gd:Drift G B ε)
    (he:ε≤1/10000) (hv : |v| ≤ 8) (hw:‖w‖≤23/10) :
    ‖G (v,start 1 w)‖≤18/5:=by
  apply pair_norm
  · rw [move_exp hg,norm_mul,norm_exp_ofReal_mul_I]
    change 1*‖(1:ℂ)‖≤ _
    norm_num
  have hl:=gd.move (hv.trans (by norm_num)) ((start_small hw).trans (by norm_num))
  exact hl.trans (by change ‖unite w‖+ _≤ _; linarith [unite_small hw])
lemma arc_time (hv : |v| ≤ 8) (ht:t∈ Icc (0:ℝ) 1) : |v*t| ≤ 8:=by
  rw [abs_mul,Z20 ht.1]
  exact (Z9 (abs_nonneg _) ht.2).trans hv
lemma sweep_time (hs:s∈ Icc (0:ℝ) 1) (u:ℝ) : |(s-1)*Real.cos u| ≤ 1:=by
  rw [abs_mul]
  exact mul_le_one₀ (by rw [abs_le]; constructor <;> linarith [hs.1,hs.2])
    (abs_nonneg _) (Real.abs_cos_le_one _)
lemma trail_sweep (hb:1≤ B) (he:0≤ε) (he':ε≤1/10000)
    (hg:Flow (field I 0 K) G) (gd:Drift G B ε) (hd:Drift H B ε)
    (hv : |v| ≤ 8) (hw:‖w‖≤23/10) (ht:t∈ Icc (0:ℝ) 1) (hs:s∈ Icc (0:ℝ) 1) :
    Trail (fun y↦sweep G H v t (s,y)) id w (grow B (grow B 10)) ε:=by
  have h₁:=(sweep_time hs (v*t)).trans (show (1:ℝ)≤10 by norm_num)
  have h₂:=(leg_small hg gd he' (arc_time hv ht) hw).trans (show (18:ℝ)/5≤10 by norm_num)
  exact hd.extend hb (by linarith [grow_le hb 10]) (trail_leg hb he gd (arc_time hv ht) hw)
    (T:=fun _↦(s-1)*Real.cos (v*t)) (Jet.const (by
      rw [Real.norm_eq_abs]; exact h₁.trans (grow_le hb 10))) h₁ h₂
lemma sweep_small (hg:Flow (field I 0 K) G) (hh:Flow (field 0 1 K) H)
    (gd:Drift G B ε) (hd:Drift H B ε) (he:ε≤1/10000)
    (hv : |v| ≤ 8) (hw:‖w‖≤23/10) (ht:t∈ Icc (0:ℝ) 1) (hs:s∈ Icc (0:ℝ) 1) :
    ‖sweep G H v t (s,w)‖≤19/5:=by
  have h₂:=leg_small hg gd he (arc_time hv ht) hw
  have h₁:=(sweep_time hs (v*t)).trans (show (1:ℝ)≤10 by norm_num)
  apply pair_norm
  · rw [sweep,move_straight hh,circle,move_exp hg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_exp_ofReal_mul_I,mul_one,norm_real,Real.norm_eq_abs]
    change 1*‖(1:ℂ)‖+ _≤ _
    rw [norm_one]
    linarith [sweep_time hs (v*t)]
  exact (hd.move h₁ (h₂.trans (by norm_num))).trans
    (by linarith [(norm_le_pi_norm _ 1).trans h₂])
lemma stamp_jet (hb:1≤ B) (he:0≤ε) (he':ε≤1/10000)
    (hh:Flow (field 0 1 K) H) (hv:Flow (field 0 I K) V)
    (hd:Drift H B ε) (vd:Drift V B ε) (hp:‖p‖≤4) :
    Jet (stamp H V - ⇑wPart) p 2 (grow B (grow B (grow B 10))*ε):=by
  let T:=fun q ↦ -(zPart q).1
  let U:=fun q ↦ -(zPart q).2
  have h₀:Jet (fun x↦x) p 2 10 :=
    linear (ContinuousLinearMap.id ℝ _) (ContinuousLinearMap.norm_id_le.trans (by norm_num))
      (hp.trans (by norm_num))
  have hi:Trail (fun x↦x) wPart p 10 ε:=unchanged h₀ he (fun _↦rfl)
  have hz:=h₀.post zPart zPart_le
  have ht:Jet T p 2 10 :=
    (hz.post (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.norm_fst_le _ _ _)).neg
  have hu:Jet U p 2 10 :=
    (hz.post (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.norm_snd_le _ _ _)).neg
  have ht' : |T p| ≤ 10:=by simpa using ht.val
  have hu' : |U p| ≤ 10:=by simpa using hu.val
  have hp':=hp.trans (show (4:ℝ)≤10 by norm_num)
  have h₁:=hd.extend hb (by norm_num) hi ht ht' hp'
  have ha:H (T p,p) 0= I*(p 0).im:=by
    rw [move_straight hh]
    simp [T,zPart_eq,Complex.ext_iff]
  have hq:‖H (T p,p)‖≤5:=by
    apply pair_norm
    · rw [ha,norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs]
      exact ((abs_im_le_norm _).trans ((norm_le_pi_norm p 0).trans hp)).trans (by norm_num)
    exact (hd.move ht' hp').trans (by linarith [(norm_le_pi_norm p 1).trans hp])
  have hg:=grow_le hb 10
  have hq':=hq.trans (show (5:ℝ)≤10 by norm_num)
  have h₂:=vd.extend hb (by linarith) h₁ (hu.enlarge hg) hu' hq'
  have hr:‖V (U p,H (T p,p))‖≤10:=by
    apply pair_norm
    · rw [move_straight hv,ha]
      simp [U,zPart_eq,mul_comm I]
    exact (vd.move hu' hq').trans (by linarith [(norm_le_pi_norm _ 1).trans hq])
  have hge:1≤ grow B (grow B 10):=by linarith [grow_le hb (grow B 10)]
  exact (hd.extend hb hge h₂ (T:=fun _↦1) (Jet.const (by simpa using hge))
    (by norm_num) hr).shift
end
end Circuit
namespace Evolution
noncomputable section
variable {X Y Z:Type} [Z2 X] [Z7 ℝ X]
  [Z2 Y] [Z7 ℝ Y] [Z2 Z] [Z7 ℝ Z]
  {f:X→ Y} {g:X→ Z} {x:X} {A B T:ℝ} {n:ℕ}
lemma compact_jet (hf:Z4 ℝ ∞ f) {s:Set X} (hs:IsCompact s) (n:ℕ) :
    ∃ A:ℝ,1≤ A∧∀ x∈ s,Jet f x n A:=by
  induction n with
  | zero =>
    obtain ⟨B,hB⟩:=hs.exists_bound_of_continuousOn hf.continuous.continuousOn
    refine ⟨max 1 B,Z24 _ _,fun x hx↦⟨hf,?_⟩⟩
    intro i hi
    obtain rfl:i=0:=by omega
    simpa using (hB x hx).trans (Z26 1 B)
  | succ n ih =>
    obtain ⟨A,ha,hh⟩:=ih
    obtain ⟨B,hB⟩:=hs.exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (smooth_order (n+1))).continuousOn
    refine ⟨max A B,ha.trans (Z24 _ _),fun x hx↦⟨hf,?_⟩⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl|hl
    · exact (hB x hx).trans (Z26 _ _)
    exact ((hh x hx).bound _ (by omega)).trans (Z24 _ _)
structure Perturb (f g:X→ Y) (x:X) (n:ℕ) (A ε:ℝ):Prop where
  main:Jet f x n A
  ref:Jet g x n A
  err:Jet (f-g) x n (A*ε)
variable {f' u u':X→ Y} {g':X→ Z} {ε:ℝ}
lemma perturb (h:Jet f' x n A) (he:Jet (f-f') x n (B*ε))
    (hB:0≤ B) (hε:0≤ε) (hε':ε≤1):Perturb f f' x n (A+B) ε:=by
  have hm:=he.add h
  rw [sub_add_cancel] at hm
  exact ⟨hm.enlarge (by linarith [Z9 hB hε']),
    h.enlarge (by linarith),he.enlarge (Z1
      (Z41 h.nonneg) hε)⟩
lemma Perturb.lower (h:Perturb f f' x (n+1) A ε):Perturb f f' x n A ε :=
  ⟨h.main.lower,h.ref.lower,h.err.lower⟩
lemma Perturb.der (h:Perturb f f' x (n+1) A ε) :
    Perturb (Z3 ℝ f) (Z3 ℝ f') x n A ε:=by
  refine ⟨h.main.der,h.ref.der,?_⟩
  have he:Z3 ℝ (f-f')= Z3 ℝ f- Z3 ℝ f' :=
    funext fun y↦fderiv_sub (h.main.reg.differentiable (by simp) y)
      (h.ref.reg.differentiable (by simp) y)
  rw [← he]
  exact h.err.der
lemma Perturb.post (L:Y →L[ℝ] Z) (hL:‖L‖≤1) (h:Perturb f f' x n A ε) :
    Perturb (L∘ f) (L∘ f') x n A ε:=by
  refine ⟨h.main.post L hL,h.ref.post L hL,?_⟩
  rw [show L∘ f- L∘ f'= L∘(f-f') by ext y; simp]
  exact h.err.post L hL
def direct (f:X→ Y) (v:X) (y:X):=Z3 ℝ f y v
lemma Perturb.direct {v:X} (hv:‖v‖≤1) (h:Perturb f f' x (n+1) A ε) :
    Perturb (Evolution.direct f v) (Evolution.direct f' v) x n A ε:=by
  apply h.der.post (ContinuousLinearMap.apply ℝ Y v)
  apply ContinuousLinearMap.opNorm_le_bound _ Z21
  intro L
  rw [one_mul]
  exact (L.le_opNorm v).trans (Z9 (Z8 _) hv)
lemma Perturb.sub (h:Perturb f f' x n A ε) (k:Perturb u u' x n B ε) :
    Perturb (f-u) (f'-u') x n (A+B) ε:=by
  refine ⟨h.main.sub k.main,h.ref.sub k.ref,?_⟩
  rw [show f-u-(f'-u')= f-f'-(u-u') by abel,add_mul]
  exact h.err.sub k.err
lemma Perturb.bilinear {W:Type} [Z2 W] [Z7 ℝ W]
    (L:Y →L[ℝ] Z →L[ℝ] W) (hL:‖L‖≤1)
    (h:Perturb f f' x n A ε) (k:Perturb g g' x n B ε) :
    Perturb (fun y↦L (f y) (g y)) (fun y↦L (f' y) (g' y)) x n (2*2^n*A*B) ε:=by
  have hz:2^n*A*B≤2*2^n*A*B:=by
    have:=h.main.nonneg
    have:=k.main.nonneg
    nlinarith [show 0≤2^n*A*B by positivity]
  refine ⟨(h.main.bilinear L hL k.main).enlarge hz,
    (h.ref.bilinear L hL k.ref).enlarge hz,?_⟩
  have e:(fun y↦L (f y) (g y))-(fun y↦L (f' y) (g' y)) =
      (fun y↦L ((f-f') y) (g y))+(fun y↦L (f' y) ((g-g') y)):=by
    ext y
    simp only [Pi.sub_apply,Pi.add_apply,map_sub,sub_apply]
    abel
  rw [e]
  exact ((h.err.bilinear L hL k.main).add (h.ref.bilinear L hL k.err)).enlarge
    (le_of_eq (by ring))
end
end Evolution
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
def centre (p:Cn 2):=bell (zPart p).1* bell (zPart p).2
def bump (p:Cn 2):=centre p*(50+(wPart p).1*(wPart p).2)
def seed (D:ℝ) (p:Cn 2):=D^2*bump p
def lead (p:Cn 2):Plane:=centre p• mirror (wPart p)
def shear (M:Cn 2→ Plane) (φ ι:Cn 2→ℝ) (p:Cn 2):Plane :=
  ι p•(direct φ (vert I) p• direct M (vert 1) p -
    direct φ (vert 1) p• direct M (vert I) p)
lemma centre_reg:Z4 ℝ ∞ centre :=
  (bell_smooth.comp zPart.contDiff.fst).mul (bell_smooth.comp zPart.contDiff.snd)
lemma bump_reg:Z4 ℝ ∞ bump :=
  centre_reg.mul (contDiff_const.add (wPart.contDiff.fst.mul wPart.contDiff.snd))
lemma seed_reg (D:ℝ):Z4 ℝ ∞ (seed D) :=
  contDiff_const.mul bump_reg
lemma direct_bump (p:Cn 2) (z:ℂ) :
    direct bump (vert z) p =
      centre p*(z.re*(wPart p).2+(wPart p).1* z.im):=by
  let q:=fun t:ℝ↦p+ t• vert z
  have hq:Z35 q (vert z) 0:=by
    simpa [q] using (((hasDerivAt_id' (0:ℝ)).smul_const (vert z)).const_add p)
  have he:bump∘ q= fun t↦centre p *
      (50+((wPart p).1+t*z.re)*((wPart p).2+t*z.im)):=by
    funext t
    simp [bump,centre,zPart_eq,wPart_eq,q,vert]
    rfl
  have hx:=((bump_reg.differentiable (by simp) (q 0)).hasFDerivAt.comp_hasDerivAt
    (l:=bump) 0 hq)
  rw [he,show q 0= p by simp [q]] at hx
  have hy:=(((((hasDerivAt_id' (0:ℝ)).mul_const z.re).const_add (wPart p).1).mul
    (((hasDerivAt_id' (0:ℝ)).mul_const z.im).const_add (wPart p).2)).const_add 50).const_mul
      (centre p)
  exact hx.unique (by simpa using hy)
lemma shear_main {D:ℝ} (hD:D≠0) :
    shear wPart (seed D* fun _↦D⁻¹) (fun _↦D⁻¹)= lead:=by
  have e:(seed D* fun _↦D⁻¹)= D• bump:=by
    ext p
    simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,seed]
    field_simp
  rw [e]
  have hd (z:ℂ) (p:Cn 2):direct (D• bump) (vert z) p =
      D*(centre p*(z.re*(wPart p).2+(wPart p).1* z.im)):=by
    rw [← direct_bump]
    simp [direct,fderiv_const_smul (bump_reg.differentiable (by simp) p)]
  have hm (z:ℂ) (p:Cn 2):direct wPart (vert z) p=(z.re,z.im):=by
    rw [direct,wPart.hasFDerivAt.fderiv]
    rfl
  funext p
  simp only [shear,hd,hm,lead,mirror_apply]
  ext <;> simp <;> field_simp
variable {M:Cn 2→ Plane} {φ ι τ:Cn 2→ℝ} {A B C ε D:ℝ} {p:Cn 2}
def shearCost (A B C:ℝ):=4*C*(4*B*A+4*B*A)
lemma shear_approx (hD:D≠0)
    (hm:Perturb M wPart p 2 A ε)
    (ht:Perturb τ (seed D) p 2 B ε)
    (hi:Perturb ι (fun _↦D⁻¹) p 2 C ε) :
    Jet (shear M (τ*ι) ι- lead) p 1 (shearCost A (8*B*C) C*ε):=by
  have h₁:‖vert 1‖≤1 :=
    (pi_norm_le_iff_of_nonneg Z21).mpr fun j↦by fin_cases j <;> simp [vert]
  have h₂:‖vert I‖≤1 :=
    (pi_norm_le_iff_of_nonneg Z21).mpr fun j↦by fin_cases j <;> simp [vert]
  have hp:Perturb (τ*ι) (seed D* fun _↦D⁻¹) p 2 (8*B*C) ε:=by
    simpa only [show 2*(2:ℝ)^2=8 by norm_num] using!
      ht.bilinear (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.opNorm_mul_le ℝ ℝ) hi
  let L:ℝ →L[ℝ] Plane →L[ℝ] Plane:=ContinuousLinearMap.lsmul ℝ ℝ
  have hL:‖L‖≤1:=ContinuousLinearMap.opNorm_lsmul_le
  have hu:=(hp.direct h₂).bilinear L hL (hm.direct h₁)
  have hv:=(hp.direct h₁).bilinear L hL (hm.direct h₂)
  have hw:=(hi.lower.bilinear L hL (hu.sub hv)).err
  rw [← shear_main hD]
  norm_num only [pow_one,show (2:ℝ)*2=4 by norm_num] at hw
  exact hw
lemma shear_small (hD:D≠0) (he:0≤ε) (he':ε≤1)
    (hm:Jet (M - ⇑wPart) p 2 (A*ε)) (ha:0≤ A) (hp:‖p‖≤4)
    (hs:Jet (seed D) p 2 B) (ht:Jet (τ- seed D) p 2 ε)
    (hi:Jet (ι- fun _↦D⁻¹) p 2 ε) :
    Jet (shear M (τ*ι) ι- lead) p 1
      (shearCost (4+A) (8*(B+1)*(‖D⁻¹‖+1)) (‖D⁻¹‖+1)*ε):=by
  have h₀:Jet wPart p 2 4:=linear _ (wPart_le.trans (by norm_num))
    ((wPart.le_opNorm _).trans ((Z19 (Z8 _) wPart_le).trans hp))
  apply shear_approx hD (perturb h₀ hm ha he he')
  · exact perturb hs (ht.enlarge (by rw [one_mul])) Z21 he he'
  exact perturb (Jet.const le_rfl) (hi.enlarge (by rw [one_mul])) Z21 he he'
lemma ham_eq {d σ:Cn 2→ℝ} {h:ℝ}
    (hφ:Z4 ℝ ∞ φ) (e:(fun y↦σ y/ d y) =ᶠ[𝓝 p] h•φ)
    (hi:ι p=(d p)⁻¹) :
    Z3 ℝ M p (ham (fun y↦σ y/d y) p (d p))= h• shear M φ ι p:=by
  have hk:ham (fun y↦σ y/d y) p (d p) =
      h•(ι p•(direct φ (vert I) p• vert 1- direct φ (vert 1) p• vert I)):=by
    rw [ham,e.fderiv_eq,fderiv_const_smul (hφ.differentiable (by simp) p)]
    funext i
    fin_cases i
    · simp [vert]
    apply Complex.ext <;> simp [vert,direct,hi,div_eq_mul_inv] <;> ring
  rw [hk,map_smul,map_smul,map_sub,map_smul,map_smul]
  rfl
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
structure Nearby (u d σ τ ι:Cn 2→ℝ) (K:Cn 2→ℂ) (D h ε:ℝ):Prop where
  slope:∀ p,Jet K p 2 ε
  conn:∀ p,‖p‖<4→ Connection u p K d σ
  value:∀ p,‖p‖<4→σ p= h*τ p
  reciprocal:∀ p,‖p‖<4→ι p=(d p)⁻¹
  seed_err:∀ p,‖p‖<4→ Jet (τ- seed D) p 2 ε
  inv_err:∀ p,‖p‖<4→ Jet (ι- fun _↦D⁻¹) p 2 ε
variable {G H V:Motion} {u d σ τ ι:Cn 2→ℝ} {K:Cn 2→ℂ}
    {p:Cn 2} {A B C D h ε s t v:ℝ} {w:Plane}
lemma Nearby.change (hf:Nearby u d σ τ ι K D h ε)
    (hh:Flow (field 0 1 K) H) (hv:Flow (field 0 I K) V) (hp:‖p‖<4) :
    changeD H V K p= h• shear (stamp H V) (τ*ι) ι p:=by
  rw [changeD_ham (hf.slope 0).reg hh hv (hf.conn p hp)]
  have ht:Z4 ℝ ∞ (τ- seed D+ seed D):=(hf.seed_err p hp).reg.add (seed_reg D)
  have hi:Z4 ℝ ∞ ((ι- fun _↦D⁻¹)+ fun _↦D⁻¹):=(hf.inv_err p hp).reg.add Z12
  rw [sub_add_cancel] at ht hi
  apply ham_eq (ht.mul hi) _ (hf.reciprocal p hp)
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hp)] with y hy
  simp only [Pi.smul_apply,hf.value y hy,hf.reciprocal y hy,smul_eq_mul,
    div_eq_mul_inv,Z14]
lemma lead_reg:Z4 ℝ ∞ lead :=
  centre_reg.smul (mirror.contDiff.comp wPart.contDiff)
def stampCost (B:ℝ):=grow B (grow B (grow B 10))
def changeCost (B C D:ℝ) :=
  shearCost (4+stampCost B) (8*(C+1)*(‖D⁻¹‖+1)) (‖D⁻¹‖+1)
lemma Nearby.rate (hf:Nearby u d σ τ ι K D h ε)
    (hD:D≠0) (hb:1≤ B) (he:ε≤1/10000) (h₀:0< h)
    (hh:Flow (field 0 1 K) H) (hv:Flow (field 0 I K) V)
    (hd:Drift H B ε) (vd:Drift V B ε)
    (hp:‖p‖<4) (hs:Jet (seed D) p 2 C) :
    Jet (changeD H V K- h• lead) p 1 (h*(changeCost B C D*ε)):=by
  have ha:0≤ stampCost B:=by
    unfold stampCost
    linarith [grow_le hb 10,grow_le hb (grow B 10),grow_le hb (grow B (grow B 10))]
  have he₀:=(hf.slope 0).nonneg
  have hj:=(shear_small hD he₀ (by linarith:ε≤1)
    (stamp_jet hb he₀ he hh hv hd vd hp.le) ha hp.le hs
    (hf.seed_err p hp) (hf.inv_err p hp)).const_smul h
  rw [Z23 h₀] at hj
  apply hj.congr _ ((changeD_reg (hf.slope 0).reg hh hv).sub (lead_reg.const_smul h))
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hp)] with y hy
  simp only [Pi.smul_apply,Pi.sub_apply,hf.change hh hv hy,smul_sub]
lemma mirror_le:‖mirror‖≤1 :=
  ContinuousLinearMap.opNorm_le_bound _ Z21 (by simp [mirror_norm])
lemma trail_lead {r:Plane→ Cn 2} {c:ℝ} (ht:Trail r id w A ε)
    (hz:∀ y,centre (r y)= c) (hc : |c| ≤ C) (h₀:0< h) :
    Jet ((h• lead)∘ r- c• impulse h) w 1 (h*(C*(A*ε))):=by
  have he:(h• lead)∘ r- c• impulse h =
      h•(c•(mirror∘(wPart∘ r- id))):=by
    funext y
    simp only [Function.comp_apply,Pi.smul_apply,Pi.sub_apply,lead,hz,impulse,id_eq,
      map_sub,smul_sub]
    rw [smul_comm c h]
  rw [he]
  have hj:=(((ht.shift.lower).post mirror mirror_le).const_smul c).const_smul h
  rw [Z23 h₀] at hj
  exact hj.enlarge (Z0 (Z1 hc ht.shift.nonneg) h₀.le)
lemma trail_rate {r:Plane→ Cn 2} {c:ℝ} {f:Cn 2→ Plane} {L:ℝ}
    (ht:Trail r id w A ε) (ha:1≤ A)
    (hz:∀ y,centre (r y)= c) (hc : |c| ≤ C) (h₀:0< h)
    (hr:Jet (f- h• lead) (r w) 1 (h*(L*ε))) :
    Jet (f∘ r- c• impulse h) w 1 (h*((L*A+C*A)*ε)):=by
  have hl:=trail_lead ht hz hc h₀
  have hj:=(Jet.comp (f:=r) (x:=w) hr ht.jet.lower ha).add hl
  rw [show (f- h• lead)∘ r= f∘ r-(h• lead)∘ r from rfl,
    sub_add_sub_cancel] at hj
  exact hj.enlarge (le_of_eq (by norm_num [Nat.factorial]; ring))
def sweepCost (B:ℝ):=grow B (grow B 10)
def lapCost (B C A D:ℝ):=changeCost B C D* sweepCost B+ A* sweepCost B
lemma Nearby.cost (hf:Nearby u d σ τ ι K D h ε)
    (hD:D≠0) (hb:1≤ B) (he:ε≤1/10000) (h₀:0< h)
    (hg:Flow (field I 0 K) G) (hh:Flow (field 0 1 K) H) (hv:Flow (field 0 I K) V)
    (gd:Drift G B ε) (hd:Drift H B ε) (vd:Drift V B ε)
    (h₁ : |v| ≤ 8) (hw:‖w‖≤23/10) (ht:t∈ Icc (0:ℝ) 1) (hs:s∈ Icc (0:ℝ) 1)
    (hc:∀ p,‖p‖≤4→ Jet (seed D) p 2 C) (ha:∀ p,‖p‖≤4→ Jet centre p 0 A) :
    Jet ((fun y↦changeD H V K (sweep G H v t (s,y)))- peak (v*t) s• impulse h) w 1
      (h*(lapCost B C A D*ε)):=by
  let r:=fun y↦sweep G H v t (s,y)
  have hr:Trail r id w (sweepCost B) ε :=
    trail_sweep hb (hf.slope 0).nonneg he hg gd hd h₁ hw ht hs
  have hl:1≤ sweepCost B:=by
    unfold sweepCost
    linarith [grow_le hb 10,grow_le hb (grow B 10)]
  have hp:‖r w‖<4 :=
    (sweep_small hg hh gd hd he h₁ hw ht hs).trans_lt (by norm_num)
  have hz (y):centre (r y)= peak (v*t) s:=by
    rw [centre,show r y= _ from rfl,sweep_base hg hh]
    rfl
  have hz' : |peak (v*t) s| ≤ A:=by
    rw [← hz w,← Real.norm_eq_abs]
    exact (ha _ hp.le).val
  exact trail_rate hr hl hz hz' h₀ (hf.rate hD hb he h₀ hh hv hd vd hp (hc _ hp.le))
lemma holonomy {δ:ℝ} (hD:D≠0) (hd:0<δ) (hd':δ≤1/5) :
    ∃ ε B:ℝ,0<ε∧ε≤1/10000∧1≤ B ∧
    ∀ {u d σ τ ι:Cn 2→ℝ} {K:Cn 2→ℂ} {h R:ℝ} {G H V:Motion},
      Nearby u d σ τ ι K D h ε→0< h→ h≤1/10→0< R→ R+δ≤23/10 →
      Flow (field I 0 K) G→ Flow (field 0 1 K) H→ Flow (field 0 I K) V →
      ∃ o,‖o‖≤δ∧ step G (2*Real.pi) o= o ∧
        Return (recenter (step G (-(2*Real.pi))) o) (recenter (step G (2*Real.pi)) o)
          (centeredD (step G (-(2*Real.pi))) o) (centeredD (step G (2*Real.pi)) o)
          R h (B/h):=by
  obtain ⟨B,hB,hb⟩:=drift_uniform
  obtain ⟨C,_,hc⟩:=compact_jet (seed_reg D) (Z28 0 4) 2
  obtain ⟨A,_,ha⟩:=compact_jet centre_reg (Z28 0 4) 0
  simp only [Z17,dist_zero_right] at hc ha
  let L:=lapCost B C A D
  let ε:=min (1/10000) (δ/16/(|L|+1))
  have he:0<ε:=by unfold ε; positivity
  have he':ε≤1/10000:=min_le_left _ _
  have hε:L*ε≤δ/16 :=
    (Z1 (show L ≤ |L|+1 by linarith [le_abs_self L]) he.le).trans
      ((le_div_iff₀' (by positivity:0 < |L|+1)).mp (min_le_right _ _))
  have hb':1≤ grow B 10:=by linarith [grow_le hB 10]
  refine ⟨ε,grow B 10,he,he',hb',?_⟩
  intro u d σ τ ι K h R G H V hf hh hh' hr hr' hg hx hy
  have gd:=hb he' hf.slope hg (Or.inl ⟨rfl,rfl⟩)
  have xd:=hb he' hf.slope hx (Or.inr ⟨rfl,by simp⟩)
  have yd:=hb he' hf.slope hy (Or.inr ⟨rfl,by simp⟩)
  apply circuit_return hr hh hh' hd hd' (zero_le_one.trans hb') (hf.slope 0).reg hg hx hy
  · intro w hw t ht
    have h₁ : |t| ≤ 8:=by
      rw [Z20 ht.1]
      linarith [ht.2,Real.pi_lt_four]
    exact hf.conn _ ((leg_small hg gd he' h₁ (hw.trans (by linarith))).trans_lt (by norm_num))
  · intro v hv w hw
    exact step_jet hB he.le gd hv (hw.trans hr')
  intro v hv w hw t ht s hs
  refine (hf.cost hD hB he' hh hg hx hy gd xd yd hv (hw.trans hr') ht hs hc ha).enlarge ?_
  rw [mul_div_assoc]
  exact Z0 hε hh.le
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
lemma flow_exists {K:Cn 2→ℂ} (hk:Z4 ℝ ∞ K) (hs:HasCompactSupport K)
    (c a:ℂ):∃ G:Motion,Flow (field c a K) G:=by
  let L:=(ContinuousLinearMap.mul ℝ ℂ c).comp (pick 0)
  have h₁:LipschitzWith (‖L‖₊ + 0) (base c a) :=
    L.lipschitz.add (LipschitzWith.const a)
  have h₂:HasCompactSupport ((-base c a)* K):=hs.mul_left
  have h₃:Z4 ℝ ∞ ((-base c a)* K) :=
    (pick 1).contDiff.comp (field_reg hk c a)
  obtain ⟨C,hC⟩:=h₃.lipschitzWith_of_hasCompactSupport h₂ (by simp)
  have he:field c a K= pack∘(fun p↦(base c a p,((-base c a)*K) p)):=by
    funext p i
    fin_cases i <;> rfl
  apply exist_flow (field_reg hk c a) (K:=‖pack‖₊ * max (‖L‖₊ + 0) C)
  rw [he]
  exact pack.lipschitz.comp (h₁.prodMk hC)
end
end Circuit
namespace Evolution
noncomputable section
variable {X Y Z:Type} [Z2 X] [Z7 ℝ X]
  [Z2 Y] [Z7 ℝ Y] [Z2 Z] [Z7 ℝ Z]
  {f:X→ Y} {g:X→ Z} {x:X} {A B T:ℝ} {n:ℕ}
lemma mask [Z30 ℝ X] {s t:Set X}
    (hs:IsClosed s) (ht:IsOpen t) (hst:s⊆ t) :
    ∃ χ:X→ℝ,Z4 ℝ ∞ χ∧(∀ᶠ x in 𝓝ˢ s,χ x=1) ∧
      (∀ x∉ t,χ x=0)∧∀ x,χ x∈ Icc 0 1:=by
  obtain ⟨χ,h₁,h₀,h⟩:=exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ,X)) (n := ⊤) hs (show s⊆ interior t by rwa [ht.interior_eq])
  exact ⟨χ,contMDiff_iff_contDiff.mp χ.contMDiff,h₁,h₀,h⟩
lemma extend_near [Z30 ℝ X] {s t:Set X}
    (hs:IsClosed s) (ht:IsOpen t) (hst:s⊆ t) (hf:ContDiffOn ℝ ∞ f t) :
    ∃ g:X→ Y,Z4 ℝ ∞ g∧ g =ᶠ[𝓝ˢ s] f∧∀ x∉ t,g x=0:=by
  obtain ⟨u,hu,hsu,hut⟩:=normal_exists_closure_subset hs ht hst
  obtain ⟨χ,hχ,h₁,h₀,-⟩:=mask hs hu hsu
  refine ⟨χ• f,contDiff_iff_contDiffAt.mpr fun x ↦ ?_,?_,fun x hx ↦ ?_⟩
  · by_cases hx:x∈ t
    · exact hχ.contDiffAt.smul (hf.contDiffAt (ht.mem_nhds hx))
    · apply (contDiffAt_const (c:=(0:Y))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (mt (@hut x) hx)] with y hy
      simp [h₀ y (mt (@subset_closure _ _ u y) hy)]
  · filter_upwards [h₁] with x hx
    simp [hx]
  · simp [h₀ x (fun h↦hx (hut (subset_closure h)))]
lemma Jet.smul {φ:X→ℝ} (h:Jet φ x n A) (k:Jet f x n B) :
    Jet (φ• f) x n (2^n*A*B) :=
  h.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) ContinuousLinearMap.opNorm_lsmul_le k
lemma Jet.cut [Z30 ℝ X] {φ:X→ℝ} {s:Set X}
    (hf:Z4 ℝ ∞ f) (hφ:Z4 ℝ ∞ φ)
    (hs:IsClosed s) (hz:∀ x∉ s,φ x=0)
    (h:∀ x∈ s,Jet φ x n A) (k:∀ x∈ s,Jet f x n B)
    (ha:0≤ A) (hb:0≤ B) (x:X) :
    Jet (φ• f) x n (2^n*A*B):=by
  by_cases hx:x∈ s
  · exact (h x hx).smul (k x hx)
  · refine (Jet.const (y:=(0:Y)) (by rw [norm_zero]; positivity)).congr ?_ (hφ.smul hf)
    filter_upwards [hs.isOpen_compl.mem_nhds hx] with y hy
    simp [hz y hy]
end
end Evolution
namespace Evolution
noncomputable section
variable {X Y Z:Type} [Z2 X] [Z7 ℝ X]
  [Z2 Y] [Z7 ℝ Y] [Z2 Z] [Z7 ℝ Z]
  {f:X→ Y} {g:X→ Z} {x:X} {A B T:ℝ} {n:ℕ}

lemma inverse_bound {D A:ℝ} (hD:0< D) (n:ℕ) (ha:1≤ A) :
    ∃ L:ℝ,1≤ L∧∀ {f:X→ℝ},(∀ z,|f z- D| ≤ D/2) →
      ∀ {x:X} {t:ℝ},Jet (f- fun _↦D) x n t→ t≤ A →
        Jet f⁻¹ x n L∧ Jet (f⁻¹- fun _↦D⁻¹) x n (L*t):=by
  have hpos (z:ℝ) (hz:z∈ Z13 (0:ℝ) (D/2)):0< D+z:=by
    simp only [Z15,Real.norm_eq_abs,abs_le] at hz
    linarith
  let g:ℝ→ℝ:=fun z↦D+ z
  have hg:ContDiffOn ℝ ∞ g⁻¹ (Ioi (-D)) :=
    (contDiffOn_const.add contDiffOn_id).inv fun z hz ↦
      (show 0< D+z by have:=mem_Ioi.mp hz; linarith).ne'
  obtain ⟨u,hu,he,-⟩:=extend_near isClosed_closedBall isOpen_Ioi
    (fun z hz↦mem_Ioi.mpr (by linarith [hpos z hz])) hg
  obtain ⟨B,hB,hb⟩:=compact_jet hu (Z28 (0:ℝ) (D/2)) n
  let C:=(n.factorial:ℝ)* B* A^n
  refine ⟨max 1 (max C (|(-D⁻¹)| * (2^n*C))),Z24 _ _,?_⟩
  intro f hf x t h ht
  have hf' (y:X):((f- fun _↦D):X→ℝ) y∈ Z13 (0:ℝ) (D/2) :=
    mem_closedBall_zero_iff.mpr (by rw [Real.norm_eq_abs]; exact hf y)
  have hne (y:X):f y≠0:=by
    have hh:=hpos _ (hf' y)
    simp only [Pi.sub_apply] at hh
    linarith
  have eq:u∘(f- fun _↦D)= f⁻¹:=by
    funext y
    rw [Function.comp_apply,(he.filter_mono (nhds_le_nhdsSet (hf' y))).eq_of_nhds]
    simp [g]
  have h':Jet f⁻¹ x n C:=eq ▸ (hb _ (hf' x)).comp (h.enlarge ht) ha
  refine ⟨h'.enlarge ((Z24 _ _).trans (Z26 _ _)),?_⟩
  have ef:(f⁻¹- fun _↦D⁻¹) = -D⁻¹•(f⁻¹•(f- fun _↦D)):=by
    funext y
    change (f y)⁻¹- D⁻¹ = -D⁻¹*((f y)⁻¹*(f y- D))
    have:=hne y
    field_simp
    ring
  rw [ef]
  refine ((h'.smul h).const_smul (-D⁻¹)).enlarge ?_
  rw [← Z14]
  exact Z1 ((Z26 _ _).trans (Z26 _ _)) h.nonneg
end
end Evolution
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
def cross (u:Cn 2→ℝ) (p:Cn 2):=levi u p 0 1
def mainD (D:ℝ) (χ u:Cn 2→ℝ) :=
  (fun _↦D)+χ•(density u- fun _↦D)
def direction (D:ℝ) (χ u:Cn 2→ℝ):=(mainD D χ u)⁻¹•(χ• cross u)
structure Screen (χ:Cn 2→ℝ):Prop where
  reg:Z4 ℝ ∞ χ
  one:∀ p,‖p‖<8→χ p=1
  zero:∀ p,9<‖p‖→χ p=0
  le:∀ p,|χ p| ≤ 1
lemma screen_exists:∃ χ,Screen χ:=by
  obtain ⟨χ,hc,h₁,h₀,h⟩:=mask
    (isClosed_closedBall (x:=(0:Cn 2)) (ε:=8)) (isOpen_ball (x:=(0:Cn 2)) (ε:=9))
    (closedBall_subset_ball (by norm_num))
  refine ⟨χ,hc,fun p hp ↦ ?_,fun p hp↦h₀ p ?_,fun p ↦ ?_⟩
  · exact (h₁.filter_mono (nhds_le_nhdsSet (mem_closedBall_zero_iff.mpr hp.le))).self_of_nhds
  · simpa only [mem_ball_zero_iff,not_lt] using hp.le
  · rw [Z20 (h p).1]
    exact (h p).2
variable {χ u σ τ:Cn 2→ℝ} {D A ε:ℝ} {n:ℕ}
structure Patch (u:Cn 2→ℝ) (D:ℝ) (n:ℕ) (ε:ℝ):Prop where
  reg:Z4 ℝ ∞ u
  close:∀ p,‖p‖≤9 → |density u p- D| ≤ D/2
  jets:∀ p,‖p‖≤9→ Jet (density u- fun _↦D) p n ε∧ Jet (cross u) p n ε
lemma Screen.close (hχ:Screen χ) (hu:Patch u D n ε) (p:Cn 2) :
    |mainD D χ u p- D| ≤ D/2:=by
  have hd:0≤ D/2:=(abs_nonneg _).trans (hu.close 0 (by simp))
  change |D+χ p*(density u p- D)- D| ≤ D/2
  rw [add_sub_cancel_left,abs_mul]
  by_cases hp:‖p‖≤9
  · exact (Z19 (abs_nonneg _) (hχ.le p)).trans (hu.close p hp)
  · simpa [hχ.zero p (lt_of_not_ge hp)] using hd
lemma Screen.local_eq (hχ:Screen χ) {p:Cn 2} (hp:‖p‖<8) (u:Cn 2→ℝ) (D:ℝ) :
    mainD D χ u p= density u p∧ direction D χ u p= slope u p:=by
  have he:mainD D χ u p= density u p:=by simp [mainD,hχ.one p hp]
  refine ⟨he,?_⟩
  change (mainD D χ u p)⁻¹•(χ p• cross u p)= _
  simp [he,hχ.one p hp,Complex.real_smul,cross,Lift.slope,div_eq_mul_inv,mul_comm]
lemma Screen.compact (hχ:Screen χ) (u:Cn 2→ℝ) (D:ℝ) :
    HasCompactSupport (direction D χ u):=by
  refine HasCompactSupport.of_support_subset_isCompact (Z28 0 9) ?_
  intro p hp
  rw [Z15]
  by_contra! hn
  exact hp (by simp [direction,hχ.zero p hn])
lemma Screen.bounds (hχ:Screen χ) (hD:0< D) (n:ℕ) (hA:1≤ A) :
    ∃ L:ℝ,1≤ L∧∀ {u ε},Patch u D n ε→ε≤ A→∀ x,
      Jet (mainD D χ u- fun _↦D) x n (L*ε) ∧
      Jet (mainD D χ u)⁻¹ x n L ∧
      Jet ((mainD D χ u)⁻¹- fun _↦D⁻¹) x n (L*ε) ∧
      Jet (direction D χ u) x n (L*ε):=by
  obtain ⟨B,hB,hb⟩:=compact_jet hχ.reg (Z28 0 9) n
  let C:=2^n*B
  have hc:1≤ C:=Z16 (one_le_pow₀ (by norm_num)) hB
  obtain ⟨J,hJ,hj⟩:=inverse_bound (X:=Cn 2) hD n (Z16 hc hA)
  let L:=2^n*J*C
  have h₂:(1:ℝ)≤2^n:=one_le_pow₀ (by norm_num)
  have h₃:J≤2^n*J:=Z22 (by linarith) h₂
  have hl:J*C≤ L:=Z1 h₃ (by linarith)
  have h₄:J≤ L:=(le_mul_of_one_le_right (by linarith) hc).trans hl
  have h₅:C≤ L:=(Z22 (by linarith) hJ).trans hl
  refine ⟨L,hJ.trans h₄,?_⟩
  intro u ε hu hε x
  have h₀:0≤ε:=(hu.jets 0 (by simp)).1.nonneg
  have hz:∀ p∉ Z13 (0:Cn 2) 9,χ p=0:=fun p hp ↦
    hχ.zero p (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hp))
  have he:Jet (mainD D χ u- fun _↦D) x n (C*ε):=by
    have hh:=Jet.cut (hu.jets 0 (by simp)).1.reg hχ.reg isClosed_closedBall hz hb
      (fun p hp↦(hu.jets p (mem_closedBall_zero_iff.mp hp)).1) (by linarith) h₀ x
    simpa only [mainD,add_sub_cancel_left] using hh
  have hk:=Jet.cut (hu.jets 0 (by simp)).2.reg hχ.reg isClosed_closedBall hz hb
    (fun p hp↦(hu.jets p (mem_closedBall_zero_iff.mp hp)).2) (by linarith) h₀ x
  obtain ⟨hi,hd⟩:=hj (hχ.close hu) he (Z0 hε (by linarith))
  rw [← Z14] at hd
  refine ⟨he.enlarge (Z1 h₅ h₀),hi.enlarge h₄,
    hd.enlarge (Z1 hl h₀),?_⟩
  simpa only [← Z14,L,C] using! hi.smul hk
lemma Screen.conn (hχ:Screen χ) (hu:Patch u D n ε) (hD:0< D)
    {p:Cn 2} (hp:‖p‖<8) (he:∀ᶠ q in 𝓝 p,(levi u q).det=σ q) :
    Connection u p (direction D χ u) (mainD D χ u) σ:=by
  have hd:=(abs_le.mp (hu.close p (by linarith))).1
  have hc:=connect (hu.reg.contDiffAt.of_le (smooth_order 3)) (show 0< density u p by linarith) he
  have hs:direction D χ u =ᶠ[𝓝 p] Lift.slope u:=by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hp)] with q hq
    exact (hχ.local_eq hq u D).2
  refine ⟨hc.reg,hc.slope.congr_of_eventuallyEq hs,?_⟩
  filter_upwards [hc.split,continuous_norm.continuousAt.eventually (gt_mem_nhds hp)] with q hq hn
  rw [(hχ.local_eq hn u D).1,(hχ.local_eq hn u D).2]
  exact hq
lemma Screen.near (hχ:Screen χ) (hD:0< D) (hε:0<ε) :
    ∃ t:ℝ,0< t∧∀ {u σ τ:Cn 2→ℝ} {h:ℝ},Patch u D 2 t →
      (∀ p,‖p‖<4→(levi u p).det=σ p) →
      (∀ p,‖p‖<4→σ p= h*τ p) →
      (∀ p,‖p‖<4→ Jet (τ- seed D) p 2 ε) →
      Nearby u (mainD D χ u) σ τ (mainD D χ u)⁻¹ (direction D χ u) D h ε:=by
  obtain ⟨L,hL,hl⟩:=hχ.bounds hD 2 (le_refl 1)
  have hl':0< L:=by linarith
  let t:=min 1 (ε/L)
  have ht:L*t≤ε:=(le_div_iff₀' hl').mp (min_le_right _ _)
  refine ⟨t,by unfold t; positivity,?_⟩
  intro u σ τ h hu he hv hs
  have hg:=hl hu (min_le_left _ _)
  refine ⟨fun p↦(hg p).2.2.2.enlarge ht,?_,hv,fun _ _↦rfl,hs,
    fun p _↦(hg p).2.2.1.enlarge ht⟩
  intro p hp
  apply hχ.conn hu hD (by linarith)
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hp)] with q hq
  exact he q hq
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
def polar (z:Plane):=exp (unite z)
lemma polar_eq (z:Plane):polar z= exp z.1* exp (↑z.2*I):=by
  rw [polar,unite_formula,exp_add,mul_comm I]
lemma polar_norm (z:Plane):‖polar z‖= Real.exp z.1:=by
  rw [polar,norm_exp]
  exact congrArg Real.exp (congrArg Prod.fst (split_unite z))
lemma polar_ne (z:Plane):polar z≠0:=exp_ne_zero _
lemma polar_reg:Z4 ℝ ∞ polar:=unite.contDiff.cexp
lemma logarithm:∃ L:ℂ→ℂ,Z4 ℝ ∞ L ∧
    ∀ z:Plane,‖z‖≤2→ L =ᶠ[𝓝 (polar z)] log:=by
  have h (z:Plane) (hz:‖z‖≤2):polar z∈ slitPlane:=by
    have hi:(unite z).im= z.2:=congrArg Prod.snd (split_unite z)
    have hb : |z.2| ≤ 2:=by
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hz
      exact (max_le_iff.mp hz).2
    obtain ⟨h₁,h₂⟩:=abs_le.mp hb
    have h₃:Real.pi>3:=Real.pi_gt_three
    have he:log (polar z)= unite z:=log_exp (by linarith) (by linarith)
    refine mem_slitPlane_iff_arg.mpr ⟨?_,polar_ne _⟩
    rw [← log_im,he]
    linarith
  have hc:=((Z28 (0:Plane) 2).image polar_reg.continuous).isClosed
  have ht:polar '' Z13 (0:Plane) 2⊆ slitPlane:=by
    rintro _ ⟨z,hz,rfl⟩
    exact h z (mem_closedBall_zero_iff.mp hz)
  obtain ⟨L,hl,he,-⟩:=extend_near hc isOpen_slitPlane ht
    (f:=log) (fun _ hx↦((contDiffAt_log hx).restrict_scalars ℝ).contDiffWithinAt)
  exact ⟨L,hl,fun z hz↦he.filter_mono
    (nhds_le_nhdsSet (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hz)))⟩
def localLog:ℂ→ℂ:=logarithm.choose
lemma localLog_reg:Z4 ℝ ∞ localLog:=logarithm.choose_spec.1
def branch (a:ℝ) (p:Cn 2) :=
  splitC (localLog (exp (-(a*I))* p 0))+((0,a):Plane)
def Covers (a:ℝ) (z:Plane):Prop:=‖z-((0,a):Plane)‖<2
variable {a:ℝ} {z:Plane} {p:Cn 2}
lemma branch_reg (a:ℝ):Z4 ℝ ∞ (branch a):=by
  have ht:=localLog_reg
  unfold branch
  fun_prop
lemma branch_eq (hp:p 0= polar z) (hz:Covers a z):branch a p= z:=by
  have he:exp (-(↑a*I))* p 0= polar (z-((0,a):Plane)):=by
    rw [hp,polar,polar,map_sub,← exp_add,show unite (0,a)=↑a*I by simp [unite_formula,mul_comm]]
    congr 1
    ring
  have hi:(unite (z-((0,a):Plane))).im=(z-((0,a):Plane)).2 :=
    congrArg Prod.snd (split_unite _)
  have h : |(z-((0,a):Plane)).2| < 2:=by
    unfold Covers at hz
    rw [Prod.norm_def] at hz
    exact (max_lt_iff.mp hz).2
  obtain ⟨h₁,h₂⟩:=abs_lt.mp h
  have h₃:=Real.pi_gt_three
  rw [branch,he,show localLog _= _ from (logarithm.choose_spec.2 _ (le_of_lt hz)).eq_of_nhds,
    polar,log_exp (by linarith) (by linarith),split_unite,sub_add_cancel]
def Window (a:ℝ) (p:Cn 2):=∀ᶠ q in 𝓝 p,polar (branch a q)= q 0
lemma window (hp:p 0= polar z) (hz:Covers a z):Window a p:=by
  have he:exp (-(↑a*I))* p 0= polar (z-((0,a):Plane)):=by
    rw [hp,polar,polar,map_sub,← exp_add,show unite (0,a)=↑a*I by simp [unite_formula,mul_comm]]
    congr 1
    ring
  have ht:Z11 (fun q:Cn 2↦exp (-(↑a*I))* q 0) (𝓝 p)
      (𝓝 (polar (z-((0,a):Plane)))):=by
    rw [← he]
    exact (continuous_const.mul (continuous_apply 0)).continuousAt
  have hh:∀ᶠ q in 𝓝 p,q 0≠0 :=
    (continuous_apply 0).continuousAt.eventually (eventually_ne_nhds (show p 0≠0 by rw [hp]; exact polar_ne z))
  filter_upwards [ht.eventually (logarithm.choose_spec.2 _ (le_of_lt hz)),hh] with q hq hn
  change localLog (exp (-(↑a*I))* q 0)= log (exp (-(↑a*I))* q 0) at hq
  rw [polar,branch,map_add,unite_split,hq,exp_add,exp_log (mul_ne_zero (exp_ne_zero _) hn),
    show unite (0,a)=↑a*I by simp [unite_formula,mul_comm],exp_neg]
  field_simp
lemma Window.deriv (hw:Window a p) (v:Cn 2) (b:Plane) (hb:v 0= p 0* unite b) :
    Z3 ℝ (branch a) p v= b:=by
  have he:polar∘ branch a =ᶠ[𝓝 p] (ContinuousLinearMap.proj 0:Cn 2 →L[ℝ] ℂ):=hw
  have hd:=(unite.hasFDerivAt.comp p ((branch_reg a).differentiable (by simp) p).hasFDerivAt).cexp
  have hq:HasFDerivAt (polar∘ branch a)
      ((ContinuousLinearMap.proj 0):Cn 2 →L[ℝ] ℂ) p :=
    (ContinuousLinearMap.proj 0:Cn 2 →L[ℝ] ℂ).hasFDerivAt.congr_of_eventuallyEq he
  have h:=DFunLike.congr_fun (hd.unique hq) v
  change polar (branch a p)* unite (Z3 ℝ (branch a) p v)= v 0 at h
  rw [hb,← show polar (branch a p)= p 0 from he.eq_of_nhds] at h
  simpa only [split_unite] using congrArg splitC (mul_left_cancel₀ (polar_ne _) h)
lemma Covers.near (hz:Covers a z):∀ᶠ w in 𝓝 z,Covers a w :=
  (continuous_id.sub continuous_const).norm.continuousAt.eventually (gt_mem_nhds hz)
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
def readAt (o:Plane) (p:Cn 2):=p 1- unite o
def plant (o:Plane) (m:ℂ):Cn 2 := ![1,m+ unite o]
def chart (X G:Motion) (o:Plane) (q:Space ℂ):Cn 2 :=
  X (q.1.1,G (q.1.2,plant o q.2))
def key (X G:Motion) (o:Plane) (a:ℝ):=mark (branch a) X G (readAt o)
def atlas (X G:Motion) (o:Plane) (a:ℝ) :=
  frameMap (branch a) (key X G o a)
structure System (K:Cn 2→ℂ) (X G:Motion):Prop where
  smooth:Z4 ℝ ∞ K
  radial:Flow (field 1 0 K) X
  angle:Flow (field I 0 K) G
variable {K:Cn 2→ℂ} {X G:Motion} {o z:Plane} {a:ℝ} {p:Cn 2} {m:ℂ}
lemma plant_reg (o:Plane):Z4 ℝ ∞ (plant o):=by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact Z12
  · exact contDiff_id.add Z12
lemma System.chart_reg (h:System K X G) (o:Plane):Z4 ℝ ∞ (chart X G o) :=
  h.radial.reg.comp ((contDiff_fst.comp contDiff_fst).prodMk
    (h.angle.reg.comp ((contDiff_snd.comp contDiff_fst).prodMk ((plant_reg o).comp contDiff_snd))))
lemma System.key_reg (h:System K X G) (o:Plane) (a:ℝ) :
    Z4 ℝ ∞ (key X G o a):=by
  have hz:=branch_reg a
  have hx:=h.radial.reg
  have hg:=h.angle.reg
  have hr:Z4 ℝ ∞ (readAt o):=(contDiff_apply ℝ ℂ 1).sub Z12
  exact hr.comp (hg.comp (hz.snd.neg.prodMk (hx.comp (hz.fst.neg.prodMk contDiff_id))))
lemma System.atlas_reg (h:System K X G) (o:Plane) (a:ℝ) :
    Z4 ℝ ∞ (atlas X G o a) :=
  (branch_reg a).prodMk (h.key_reg o a)
lemma System.base (h:System K X G) (o z:Plane) (m:ℂ) :
    chart X G o (z,m) 0= polar z:=by
  simp only [chart,move_exp h.radial,move_exp h.angle,show plant o m 0=1 from rfl,
    mul_one,polar_eq]
lemma System.recover (h:System K X G) (o:Plane) (hz:Covers a z) (m:ℂ) :
    atlas X G o a (chart X G o (z,m))=(z,m):=by
  change (branch a _,readAt o (G (_,X (_,chart X G o (z,m)))))= _
  rw [branch_eq (h.base o z m) hz]
  simp only [chart,← h.radial.group,neg_add_cancel,h.radial.zero,
    ← h.angle.group,h.angle.zero]
  simp [readAt,plant]
lemma System.restore (h:System K X G) (o:Plane) (hw:Window a p) :
    chart X G o (atlas X G o a p)= p:=by
  let q:=G (-(branch a p).2,X (-(branch a p).1,p))
  have hq:q 0=1:=by
    have hp:p 0= polar (branch a p):=hw.self_of_nhds.symm
    rw [polar_eq] at hp
    dsimp only [q]
    rw [move_exp h.angle,move_exp h.radial,hp,ofReal_neg,ofReal_neg,mul_one,neg_mul,
      exp_neg,exp_neg,inv_mul_cancel_left₀ (exp_ne_zero _),inv_mul_cancel₀ (exp_ne_zero _)]
  have h':plant o (readAt o q)= q:=by
    funext j
    fin_cases j <;> simp [plant,readAt,hq]
  change X ((branch a p).1,G ((branch a p).2,plant o (readAt o q)))= p
  rw [h']
  simp only [q,← h.angle.group,← h.radial.group,add_neg_cancel,h.angle.zero,h.radial.zero]
lemma System.label (h:System K X G) (o:Plane) (hw:Window a p) :
    Label (branch a) X G (readAt o) (field 1 0 K) (field 1 0 K) (field I 0 K) p:=by
  refine ⟨h.radial,h.angle,rfl,by simp [field_turn],?_,branch_reg a,
    hw.deriv _ _ ?_,hw.deriv _ _ ?_,fun b↦hw.deriv _ _ ?_⟩
  · unfold readAt
    fun_prop
  · simp [field,horiz,Lift.base,unite_formula]
  · simp [field_turn,field,horiz,Lift.base,unite_formula,mul_comm]
  · simp [vert]
lemma System.x_der (h:System K X G) (o:Plane) (x y:ℝ) (m:ℂ) :
    Z35 (fun t↦chart X G o ((t,y),m)) (field 1 0 K (chart X G o ((x,y),m))) x :=
  h.radial.vel x (G (y,plant o m))
lemma System.unread (h:System K X G) (o:Plane) (hz:Covers a z) (m:ℂ) :
    key X G o a (chart X G o (z,m))= m:=congrArg Prod.snd (h.recover o hz m)
lemma System.vert (h:System K X G) (o:Plane) (hz:Covers a z) (m v:ℂ) :
    let R:=Z3 ℝ (chart X G o) (z,m) (0,v)
    R 0=0∧ Z3 ℝ (atlas X G o a) (chart X G o (z,m)) R=(0,v):=by
  let i:ℂ→ Space ℂ:=fun w↦(z,w)
  have hc:=((h.chart_reg o).differentiable (by simp) (z,m)).hasFDerivAt.comp m
    (hasFDerivAt_prodMk_right z m)
  have hd:=((h.atlas_reg o a).differentiable (by simp) (chart X G o (z,m))).hasFDerivAt.comp m hc
  have he:atlas X G o a∘(chart X G o∘ i)= i:=funext (h.recover o hz)
  have hb:=(ContinuousLinearMap.proj 0:Cn 2 →L[ℝ] ℂ).hasFDerivAt.comp m hc
  have hf:(ContinuousLinearMap.proj 0:Cn 2 →L[ℝ] ℂ)∘(chart X G o∘ i) =
      fun _↦polar z:=funext (h.base o z)
  have hf':HasFDerivAt ((ContinuousLinearMap.proj 0:Cn 2 →L[ℝ] ℂ)∘(chart X G o∘ i))
      (0:ℂ →L[ℝ] ℂ) m:=by rw [hf]; exact hasFDerivAt_const _ _
  have he':HasFDerivAt (atlas X G o a∘(chart X G o∘ i))
      (ContinuousLinearMap.inr ℝ Plane ℂ) m:=by rw [he]; exact hasFDerivAt_prodMk_right z m
  exact ⟨DFunLike.congr_fun (hb.unique hf') v,DFunLike.congr_fun (hd.unique he') v⟩
lemma plant_start (o:Plane) (m:ℂ):plant o m= start 1 (splitC m+ o):=by
  simp [plant,start,unite_split]
lemma System.seam (h:System K X G) (o z:Plane) (m:ℂ) {v:ℝ}
    (hv:exp (↑v*I)=1) :
    chart X G o (z+(0,v),m) =
      chart X G o (z,unite (recenter (step G v) o (splitC m))):=by
  simp only [chart,Prod.fst_add,Prod.snd_add,add_zero,h.angle.group,plant_start,
    recenter,split_unite,sub_add_cancel,step_origin h.angle hv]
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Wall
def scan {Y:Type} (X G:Motion) (o:Plane) (f:Cn 2→ Y) (z:Plane) (m:ℂ) :=
  f (chart X G o (z,m))
def east (M:Cn 2→ℂ) (K:Cn 2→ℂ):=component M (turn (field 1 0 K))
def liftDir (M:Cn 2→ℂ) (w:ℂ):=component M (fun _↦Lift.vert w)
def wind (M K:Cn 2→ℂ) (r:Cn 2→ℝ) (p:Cn 2) :=
  drift (field 1 0 K) (east M K) (liftDir M 1) (liftDir M I) p (r p)
def speedDir (M:Cn 2→ℂ) (r:Cn 2→ℝ) (w:ℂ):=r• liftDir M w
def source (u v d:Cn 2→ℝ) (p:Cn 2) :=
  4*‖p 0‖^2* mixed (levi u p) (levi v p)/ d p
variable {K:Cn 2→ℂ} {X G:Motion} {o z:Plane} {a:ℝ} {p:Cn 2} {m:ℂ}
  {u v d σ r:Cn 2→ℝ}
lemma System.gauge (h:System K X G) (o:Plane) (hw:Window a p) :
    Gauge (atlas X G o a) (field 1 0 K) (east (key X G o a) K)
      (liftDir (key X G o a) 1) (liftDir (key X G o a) I) p:=by
  refine label_gauge (A:=field 1 0 K) (B:=field I 0 K) ?_ ((field_reg h.smooth 1 0).differentiable (by simp) p)
  filter_upwards [eventually_eventually_nhds.mpr hw] with q hq
  exact h.label o hq
lemma System.flat (h:System K X G) (o:Plane) (hw:Window a p) (hz:(branch a p).1=0) :
    east (key X G o a) K p=0 :=
  (h.label o hw).flat hz
lemma System.pull (h:System K X G) (o:Plane) (hz:Covers a z)
    (hc:Connection u (chart X G o (z,m)) K d σ)
    (hv:Z4 ℝ ∞ v)
    (hr:let q:=chart X G o (z,m); r q^2* d q^2=‖q 0‖^2*σ q) :
    let M:=key X G o a
    normalForm (scan X G o (east M K) z) (scan X G o (wind M K r) z)
      (scan X G o (speedDir M r 1) z) (scan X G o (speedDir M r I) z)
      (scan X G o v) z m= scan X G o (source u v d) z m:=by
  have hw:=window (h.base o z m) hz
  have hv':Z4 ℝ ∞ (Function.uncurry (scan X G o v)):=hv.comp (h.chart_reg o)
  have he:v =ᶠ[𝓝 (chart X G o (z,m))] Function.uncurry (scan X G o v)∘ atlas X G o a:=by
    filter_upwards [eventually_eventually_nhds.mpr hw] with q hq
    exact congrArg v (h.restore o hq).symm
  have hb:Lift.base 1 0= fun q↦q 0:=by ext; simp [Lift.base]
  have hr':let q:=chart X G o (z,m); r q^2* d q^2=‖Lift.base 1 0 q‖^2*σ q:=by
    rw [hb]
    exact hr
  dsimp only
  unfold scan source
  rw [← congrFun hb (chart X G o (z,m))]
  exact Gauge.operator hc (h.gauge o hw) (hv'.of_le (smooth_order 2)).contDiffAt he
    (h.recover o hz m) hr' rfl rfl rfl rfl
lemma System.round (h:System K X G) (hz:Covers a z) {B:ℝ}
    (hb:1≤ B) (hr:0≤ scan X G o r z m)
    (hf:‖Z3 ℝ (atlas X G o a) (chart X G o (z,m))‖≤ B)
    (hg:‖Z3 ℝ (chart X G o) (z,m)‖≤ B)
    (he:‖scan X G o (east (key X G o a) K) z m‖≤ B* scan X G o r z m) :
    Round (scan X G o (east (key X G o a) K) z)
      (scan X G o (speedDir (key X G o a) r 1) z)
      (scan X G o (speedDir (key X G o a) r I) z) m (scan X G o r z m) B:=by
  apply (h.gauge o (window (h.base o z m) hz)).round hr hb hf _ he rfl rfl
  intro w hw
  obtain ⟨h₁,h₂⟩:=h.vert o hz m w
  refine ⟨_,h₁,?_,h₂⟩
  simpa [Prod.norm_def,hw] using (Z3 ℝ (chart X G o) (z,m)).le_of_opNorm_le hg (0,w)
end
end Circuit
namespace Evolution
noncomputable section
variable {X Y Z:Type} [Z2 X] [Z7 ℝ X]
  [Z2 Y] [Z7 ℝ Y] [Z2 Z] [Z7 ℝ Z]
  {f:X→ Y} {g:X→ Z} {x:X} {A B T:ℝ} {n:ℕ}
def Budget {ι:Type} (n:ℕ) (f:ι→ X→ Y):Prop :=
  ∀ A:ℝ,1≤ A→∃ B:ℝ,1≤ B∧∀ i x,‖x‖≤ A→ Jet (f i) x n B
namespace Budget
variable {ι:Type} {F:ι→ X→ Y} {G:ι→ X→ Z} {U:ι→ Y→ Z}
lemma fixed [Z30 ℝ X] (hf:Z4 ℝ ∞ f) :
    Budget (ι:=ι) n (fun _↦f):=by
  intro A _
  obtain ⟨B,hB,h⟩:=compact_jet hf (Z28 0 A) n
  exact ⟨B,hB,fun _ x hx↦h x (mem_closedBall_zero_iff.mpr hx)⟩
lemma ident:Budget (ι:=ι) (X:=X) n (fun _ x↦x):=by
  intro A hA
  exact ⟨A,hA,fun _ x hx↦linear (ContinuousLinearMap.id ℝ X)
    (ContinuousLinearMap.norm_id_le.trans hA) hx⟩
lemma of_global (h:∀ i x,Jet (F i) x n A):Budget n F :=
  fun _ _↦⟨max 1 A,Z24 _ _,fun i x _↦(h i x).enlarge (Z26 _ _)⟩
lemma const {c:ι→ Y} (hc:∀ i,‖c i‖≤ A):Budget n (fun i (_:X)↦c i) :=
  of_global fun i _↦Jet.const (hc i)
lemma reg (h:Budget n F) (i:ι):Z4 ℝ ∞ (F i):=by
  obtain ⟨_,_,hf⟩:=h 1 le_rfl
  exact (hf i 0 (by simp)).reg
lemma reduce {m:ℕ} (h:Budget n F) (hm:m≤ n):Budget m F:=by
  intro A hA
  obtain ⟨B,hB,hf⟩:=h A hA
  exact ⟨B,hB,fun i x hx↦⟨h.reg i,fun k hk↦(hf i x hx).bound k (hk.trans hm)⟩⟩
lemma der (h:Budget (n+1) F):Budget n (fun i↦Z3 ℝ (F i)):=by
  intro A hA
  obtain ⟨B,hB,hf⟩:=h A hA
  exact ⟨B,hB,fun i x hx↦(hf i x hx).der⟩
lemma pair (h:Budget n F) (k:Budget n G):Budget n (fun i x↦(F i x,G i x)):=by
  intro A hA
  obtain ⟨B,hB,hf⟩:=h A hA
  obtain ⟨C,_,hg⟩:=k A hA
  exact ⟨max B C,hB.trans (Z24 _ _),fun i x hx ↦
    ((hf i x hx).enlarge (Z24 _ _)).pair ((hg i x hx).enlarge (Z26 _ _))⟩
lemma comp (k:Budget n U) (h:Budget n F):Budget n (fun i x↦U i (F i x)):=by
  intro A hA
  obtain ⟨B,hB,hf⟩:=h A hA
  obtain ⟨C,_,hg⟩:=k B hB
  refine ⟨max 1 (n.factorial* C* B^n),Z24 _ _,fun i x hx ↦ ?_⟩
  exact ((hg i _ (hf i x hx).val).comp (hf i x hx) hB).enlarge (Z26 _ _)
lemma post [Z30 ℝ Y] (h:Budget n F) {φ:Y→ Z} (hf:Z4 ℝ ∞ φ) :
    Budget n (fun i x↦φ (F i x)):=(fixed hf).comp h
lemma along {α:Type} (h:Budget n F) (p:α→ι) :
    Budget n (fun i↦F (p i)):=by
  intro A hA
  obtain ⟨B,hB,hf⟩:=h A hA
  exact ⟨B,hB,fun i↦hf (p i)⟩
lemma app [Z30 ℝ Y] [Z30 ℝ Z] {L:ι→ X→(Y →L[ℝ] Z)}
    (h:Budget n L) (k:Budget n F):Budget n (fun i x↦L i x (F i x)) :=
  (h.pair k).post (contDiff_fst.clm_apply contDiff_snd)
lemma freeze [Z30 ℝ X] [Z30 ℝ Y] {H:ι→ X × Y→ Z}
    (h:Budget n H) {c:ι→ X} (hc:∀ i,‖c i‖≤ A) :
    Budget n (fun i y↦H i (c i,y)) :=
  h.comp ((const hc).pair ident)
end Budget
end
end Evolution
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
variable {ι:Type} {n:ℕ} {c:ℂ}
lemma field_budget {K:ι→ Cn 2→ℂ} (hk:Budget n K) (c:ℂ) :
    Budget n (fun i↦field c 0 (K i)):=by
  let f:Cn 2 × ℂ→ Cn 2:=fun q↦horiz (base c 0 q.1) q.2
  have hf:Z4 ℝ ∞ f:=by
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · change Z4 ℝ ∞ (fun q:Cn 2 × ℂ↦base c 0 q.1)
      unfold base
      fun_prop
    · change Z4 ℝ ∞ (fun q:Cn 2 × ℂ ↦ -base c 0 q.1* q.2)
      unfold base
      fun_prop
  exact (Budget.ident.pair hk).post hf
lemma radial_bound {K:Cn 2→ℂ} {X:Motion} {p:Cn 2} {A t:ℝ}
    (hx:Flow (field c 0 K) X) (hc:‖c‖≤1) (hk:∀ p,‖K p‖≤1)
    (ht : |t| ≤ A) (hp:‖p‖≤ A) :
    ‖X (t,p)- p‖ ≤ |t| * (Real.exp A* A):=by
  have h₀:=(abs_nonneg _).trans ht
  let f:=fun s:ℝ↦X (s*t,p)
  let g:=fun s:ℝ↦t• field c 0 K (f s)
  have hd (s:ℝ):Z35 f (g s) s :=
    (hx.vel _ _).scomp s (by simpa using (hasDerivAt_id' s).mul_const t :
      Z35 (fun r↦r*t) t s)
  have hb (s:ℝ) (hs:s∈ Ico (0:ℝ) 1):‖g s‖ ≤ |t| * (Real.exp A* A):=by
    unfold g
    rw [Z36,Real.norm_eq_abs]
    apply Z0 _ (abs_nonneg _)
    have hr:(↑(s*t)*c).re≤ A:=by
      refine (re_le_norm _).trans ?_
      rw [norm_mul,norm_real,Real.norm_eq_abs,abs_mul,Z20 hs.1]
      exact (Z9 (Z31 hs.1 (abs_nonneg _)) hc).trans
        ((Z19 (abs_nonneg _) hs.2.le).trans ht)
    have hz:‖base c 0 (f s)‖≤ Real.exp A* A:=by
      unfold f
      rw [base,add_zero,norm_mul,move_exp hx,norm_mul,norm_exp]
      exact (Z19 (by positivity) hc).trans
        (mul_le_mul (Real.exp_le_exp.mpr hr) ((norm_le_pi_norm p 0).trans hp)
          (Z8 _) (Real.exp_pos _).le)
    refine pair_norm hz ?_
    change ‖-base c 0 (f s)* K (f s)‖≤ _
    rw [norm_mul,norm_neg]
    exact (Z9 (Z8 _) (hk _)).trans hz
  simpa [f,hx.zero] using norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _↦(hd s).hasDerivWithinAt) hb
lemma flow_budget {K:ι→ Cn 2→ℂ} {X:ι→ Motion} (hk:Budget n K)
    (h₀:∀ i p,‖K i p‖≤1) (hc:‖c‖≤1) (hx:∀ i,Flow (field c 0 (K i)) (X i)) :
    Budget n X:=by
  intro A hA
  have h₁:0≤ A:=by linarith
  let D:=A*(Real.exp A* A)+A
  have ha:A≤ D:=Z41 (by positivity)
  obtain ⟨B,hB,hb⟩:=field_budget hk c D (hA.trans ha)
  obtain ⟨C,hC,hh⟩:=uniform_flow n (max B D) (hB.trans (Z24 _ _))
  refine ⟨C,hC,?_⟩
  rintro i ⟨t,p⟩ ht
  rw [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at ht
  apply hh (hx i) (field_reg (hk.reg i) _ _) (ht.1.trans (ha.trans (Z26 _ _)))
  intro s hs
  have hs' : |s*t| ≤ A:=by
    rw [abs_mul,Z20 hs.1]
    exact (Z19 (abs_nonneg _) hs.2).trans ht.1
  have hp:‖X i (s*t,p)‖≤ D:=by
    refine (Z18 _ p).trans (add_le_add ?_ ht.2)
    exact (radial_bound (hx i) hc (h₀ i) hs' ht.2).trans
      (Z1 hs' (by positivity))
  exact ⟨(hb i _ hp).enlarge (Z24 _ _),hp.trans (Z26 _ _)⟩
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
variable {ι:Type} {n:ℕ} {A:ℝ} {X G:ι→ Motion} {K M:ι→ Cn 2→ℂ}
    {o:ι→ Plane} {a:ι→ℝ} {r:ι→ Cn 2→ℝ}
lemma chart_budget (hx:Budget n X) (hg:Budget n G) (ho:∀ i,‖o i‖≤ A) :
    Budget n (fun i↦chart (X i) (G i) (o i)):=by
  have hu:Z4 ℝ ∞ (fun q:Plane × Space ℂ↦plant q.1 q.2.2):=by
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · exact Z12
    · exact (contDiff_snd.comp contDiff_snd).add (unite.contDiff.comp contDiff_fst)
  have hp:=((Budget.const (n:=n) ho).pair (Budget.ident (X:=Space ℂ))).post hu
  exact hx.comp ((Budget.fixed (contDiff_fst.comp contDiff_fst)).pair (hg.comp
    ((Budget.fixed (contDiff_snd.comp contDiff_fst)).pair hp)))
lemma branch_budget (ha:∀ i,|a i| ≤ A):Budget n (fun i↦branch (a i)):=by
  have hl:=localLog_reg
  have hh:Z4 ℝ ∞ (fun q:ℝ × Cn 2↦branch q.1 q.2):=by
    have h₁:Z4 ℝ ∞ (fun q:ℝ × Cn 2↦exp (-(q.1* I))) :=
      ((ofRealCLM.contDiff.comp contDiff_fst).mul Z12).neg.cexp
    exact (splitC.contDiff.comp (hl.comp
      (h₁.mul ((contDiff_apply ℝ ℂ 0).comp contDiff_snd)))).add
      (contDiff_const.prodMk contDiff_fst)
  exact (Budget.fixed hh).freeze (fun i↦(Real.norm_eq_abs _).le.trans (ha i))
lemma key_budget (hx:Budget n X) (hg:Budget n G) (ho:∀ i,‖o i‖≤ A)
    (ha:∀ i,|a i| ≤ A):Budget n (fun i↦key (X i) (G i) (o i) (a i)):=by
  have hb:=branch_budget (n:=n) ha
  have h₁:=hx.comp ((hb.post contDiff_fst.neg).pair Budget.ident)
  have h₂:=hg.comp ((hb.post contDiff_snd.neg).pair h₁)
  have hr:Z4 ℝ ∞ (fun q:Plane × Cn 2↦readAt q.1 q.2):=by
    unfold readAt
    fun_prop
  exact ((Budget.const ho).pair h₂).post hr
lemma atlas_budget (hx:Budget n X) (hg:Budget n G) (ho:∀ i,‖o i‖≤ A)
    (ha:∀ i,|a i| ≤ A):Budget n (fun i↦atlas (X i) (G i) (o i) (a i)) :=
  (branch_budget ha).pair (key_budget hx hg ho ha)
lemma scan_budget {Y:Type} [Z2 Y] [Z7 ℝ Y] {f:ι→ Cn 2→ Y}
    {z:ι→ Plane} (hx:Budget n X) (hg:Budget n G) (ho:∀ i,‖o i‖≤ A)
    (hf:Budget n f) (hz:∀ i,‖z i‖≤ A) :
    Budget n (fun i↦scan (X i) (G i) (o i) (f i) (z i)) :=
  (hf.comp (chart_budget hx hg ho)).freeze hz
lemma east_budget (hm:Budget (n+1) M) (hk:Budget n K) :
    Budget n (fun i↦east (M i) (K i)) :=
  hm.der.app ((field_budget hk 1).post (contDiff_id.const_smul I))
lemma lift_budget (hm:Budget (n+1) M) (w:ℂ) :
    Budget n (fun i↦liftDir (M i) w) :=
  hm.der.app (Budget.fixed Z12)
lemma speed_budget (hm:Budget (n+1) M) (hr:Budget n r) (w:ℂ) :
    Budget n (fun i↦speedDir (M i) (r i) w) :=
  (hr.pair (lift_budget hm w)).post (contDiff_fst.smul contDiff_snd)
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
variable {ι:Type} {n:ℕ} {K M:ι→ Cn 2→ℂ} {r:ι→ Cn 2→ℝ}
lemma wind_budget (hm:Budget (n+2) M) (hk:Budget (n+1) K) (hr:Budget n r) :
    Budget n (fun i↦wind (M i) (K i) (r i)):=by
  have hp:=field_budget hk 1
  have ht:=hp.post (contDiff_id.const_smul I)
  have hp':=hp.reduce (Nat.le_succ n)
  have ht':=ht.reduce (Nat.le_succ n)
  have hc:=((ht.der.app hp').pair (hp.der.app ht')).post (contDiff_fst.sub contDiff_snd)
  have hw:Budget n (fun i q↦(I• curvature (field 1 0 (K i))
      (turn (field 1 0 (K i))) q) 1) :=
    hc.post ((contDiff_apply ℝ ℂ 1).comp (contDiff_id.const_smul I))
  have h₁:=(east_budget hm hk).der.app ht'
  have hu:=lift_budget hm 1
  have hv:=lift_budget hm I
  have h₂:=((hw.post reCLM.contDiff).pair (hu.reduce (Nat.le_succ n))).post
    (contDiff_fst.smul contDiff_snd)
  have h₃:=((hw.post imCLM.contDiff).pair (hv.reduce (Nat.le_succ n))).post
    (contDiff_fst.smul contDiff_snd)
  have h₄:=(h₂.pair h₃).post (contDiff_fst.add contDiff_snd)
  have h₅:=((hu.der.app (Budget.fixed (Z12 (c:=Lift.vert 1)))).pair
    (hv.der.app (Budget.fixed (Z12 (c:=Lift.vert I))))).post
    (contDiff_fst.add contDiff_snd)
  have h₆:=((hr.post (contDiff_id.pow 2)).pair h₅).post (contDiff_fst.smul contDiff_snd)
  have h₇:=(h₁.pair h₄).post (contDiff_fst.add contDiff_snd)
  exact ((h₇.pair h₆).post (contDiff_fst.add contDiff_snd)).post
    (contDiff_id.const_smul (2:ℝ)⁻¹)
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
def fence (w:ℂ):ℝ:=3* Real.smoothTransition ((‖w‖^2-1)/3)
lemma fence_reg:Z4 ℝ ∞ fence:=by
  apply contDiff_const.mul
  apply Real.smoothTransition.contDiff.comp
  exact (((contDiff_id (𝕜:=ℝ) (E:=ℂ)).norm_sq ℝ).sub Z12).div_const _
lemma fence_pos (w:ℂ):0≤ fence w:=Z31 (by norm_num) (Real.smoothTransition.nonneg _)
lemma fence_zero {w:ℂ} (hw:‖w‖≤1):fence w=0:=by
  rw [fence,Real.smoothTransition.zero_of_nonpos (by nlinarith [Z8 w]),mul_zero]
lemma fence_outer {w:ℂ} (hw:2≤‖w‖):fence w=3:=by
  rw [fence,Real.smoothTransition.one_of_one_le (by nlinarith),mul_one]
lemma fence_lip:∃ L:ℝ,1≤ L∧∀ w v,|fence w- fence v| ≤ L*‖w- v‖:=by
  have hc:HasCompactSupport (fun w↦fence w-3):=by
    refine HasCompactSupport.of_support_subset_isCompact (Z28 0 2) ?_
    intro w hw
    rw [Z15]
    exact le_of_not_ge (fun h↦hw (sub_eq_zero.mpr (fence_outer h)))
  obtain ⟨L,hL⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hc
    (fence_reg.sub Z12) (by simp)
  refine ⟨max 1 L,Z24 _ _,fun w v ↦ ?_⟩
  have h:=hL.dist_le_mul w v
  rw [Real.dist_eq,sub_sub_sub_cancel_right,Z5] at h
  exact h.trans (Z1 (Z26 _ _) (Z8 _))
lemma exp_edge {x:ℝ} (h:x≤3/2):Real.exp x<5:=by
  have h₂:Real.exp x^2≤ Real.exp 1^3:=by
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp]
    norm_num
    linarith
  have h₃:Real.exp 1^3<25 :=
    (Z39 (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3).trans_lt (by norm_num)
  nlinarith
variable {K:Cn 2→ℂ} {X G:Motion} {o z:Plane} {m:ℂ} {x y t L ε:ℝ}
lemma System.walk (h:System K X G) (hk:∀ p,‖K p‖≤ε) (hx : |x| ≤ 3/2)
    (hy : |y| ≤ 10) (o:Plane) (m:ℂ) :
    ‖chart X G o ((x,y),m) 1-(m+ unite o)‖≤420*ε:=by
  have hg:=travel (p:=plant o m) h.angle (by simp) (by simp) hk hy (by
    intro s _
    rw [move_exp h.angle,norm_mul,norm_exp_ofReal_mul_I,show plant o m 0=1 from rfl]
    norm_num)
  have hr:=travel (p:=G (y,plant o m)) h.radial (by simp) (by simp) hk (t:=x)
    (by linarith) (by
      intro s hs
      rw [move_exp h.radial,move_exp h.angle,mul_one,norm_mul,norm_mul,
        norm_exp_ofReal_mul_I,show plant o m 0=1 from rfl,norm_one,one_mul,mul_one,norm_exp,
        ofReal_re]
      have h':s*x≤3/2:=(le_abs_self _).trans (by
        rw [abs_mul,Z20 hs.1]
        exact (Z19 (abs_nonneg _) hs.2).trans hx)
      linarith [exp_edge h'])
  refine (norm_sub_le_norm_sub_add_norm_sub _ (G (y,plant o m) 1) _).trans ?_
  exact (add_le_add hr hg).trans (by linarith)
lemma System.inside (h:System K X G) (hk:∀ p,‖K p‖≤1/10000)
    (hx : |x| ≤ 3/2) (hy : |y| ≤ 10) (ho:‖o‖≤1/10) (hm:‖m‖≤7/2) :
    ‖chart X G o ((x,y),m)‖≤5∧‖chart X G o ((x,y),m) 1- m‖≤1/4:=by
  have hb:‖chart X G o ((x,y),m) 1- m‖≤1/4:=by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (m+ unite o) _).trans ?_
    rw [add_sub_cancel_left]
    linarith [h.walk hk hx hy o m,unite.le_of_opNorm_le unite_le o]
  refine ⟨pair_norm ?_ ((Z18 _ m).trans (by linarith)),hb⟩
  rw [h.base,polar_norm]
  exact (exp_edge (le_of_abs_le hx)).le
lemma System.advance (h:System K X G) (hk:∀ p,‖K p‖≤ε) (hx : |x| ≤ 3/2)
    (ht : |t| ≤ 3/2) (y:ℝ) (o:Plane) (m:ℂ) :
    ‖chart X G o ((x,y),m) 1- chart X G o ((t,y),m) 1‖≤(5*ε)*|x-t| := by
  let f:=fun s:ℝ↦chart X G o ((s,y),m)
  have he:=(Z8 _).trans (hk 0)
  have hd (s:ℝ):Z35 (fun r↦f r 1) (-f s 0* K (f s)) s:=by
    have ha:=(pick 1).hasFDerivAt.comp_hasDerivAt (l:=pick 1) s (h.x_der o s y m)
    have hq:pick 1 (field 1 0 K (f s)) = -f s 0* K (f s):=by
      simp [pick,field,Lift.base,horiz]
    rw [← hq]
    exact ha
  have hb (s:ℝ) (hs:s≤3/2):‖-f s 0* K (f s)‖≤5*ε:=by
    unfold f
    rw [norm_mul,norm_neg,h.base,polar_norm]
    exact mul_le_mul (exp_edge hs).le (hk _) (Z8 _) (by norm_num)
  have hh (u v:ℝ) (hu:u≤ v) (hv:v≤3/2) :
      ‖f v 1- f u 1‖≤5*ε*(v-u) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (fun s _↦(hd s).hasDerivWithinAt)
      (fun s hs↦hb s (hs.2.le.trans hv)) v ⟨hu,le_rfl⟩
  rcases le_total t x with htx|htx
  · rw [Z20 (sub_nonneg.mpr htx)]
    exact hh t x htx (le_of_abs_le hx)
  · rw [norm_sub_rev,abs_sub_comm,Z20 (sub_nonneg.mpr htx)]
    exact hh x t htx (le_of_abs_le ht)
def ridge (X G:Motion) (o:Plane) (y:ℝ) (m:ℂ) (x:ℝ) :=
  |x| + fence (chart X G o ((x,y),m) 1)
lemma System.rise_bound (h:System K X G) (hk:∀ p,‖K p‖≤ε)
    (hg:∀ w v,|fence w- fence v| ≤ L*‖w- v‖) (hL:1≤ L) (he:L*(5*ε)≤1/2)
    (hx : |x| ≤ 3/2) (ht:t∈ uIcc 0 x) (y:ℝ) (o:Plane) (m:ℂ) :
    ridge X G o y m t + |x-t|/2≤ ridge X G o y m x:=by
  have heq : |t|+|x-t| = |x| := by
    rcases le_total 0 x with h'|h'
    · rw [uIcc_of_le h'] at ht
      rw [Z20 ht.1,Z20 (sub_nonneg.mpr ht.2),Z20 h']
      ring
    · rw [uIcc_of_ge h'] at ht
      rw [abs_of_nonpos ht.2,abs_of_nonpos (sub_nonpos.mpr ht.1),abs_of_nonpos h']
      ring
  have hd:=h.advance hk (x:=x) hx (t:=t) (by linarith [abs_nonneg (x-t)]) y o m
  have hb:=(hg _ _).trans (Z0 hd (by linarith))
  rw [← Z14] at hb
  have ht':=hb.trans (Z1 he (abs_nonneg _))
  unfold ridge
  linarith [(abs_le.mp ht').1]
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
def hat (z:ℂ):ℝ:=‖z‖^2+ Real.exp (-4)* Real.smoothTransition (Real.exp (-4)-‖z‖^2)
def height (z:ℂ):ℝ:=Real.log (hat z)/2
lemma hat_pos (z:ℂ):0< hat z:=by
  by_cases h:z=0
  · subst z
    simp only [hat,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,
      zero_add]
    exact mul_pos (Real.exp_pos _) (Real.smoothTransition.pos_of_pos (Real.exp_pos _))
  exact add_pos_of_pos_of_nonneg (by positivity)
    (Z31 (Real.exp_pos _).le (Real.smoothTransition.nonneg _))
lemma height_reg:Z4 ℝ ∞ height:=by
  have h:Z4 ℝ ∞ fun z:ℂ↦‖z‖^2:=(contDiff_id (𝕜:=ℝ)).norm_sq ℝ
  have g:Z4 ℝ ∞ hat:=h.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub h)))
  exact (g.log (fun z↦(hat_pos z).ne')).div_const _
lemma height_eq {z:ℂ} (hz:Real.exp (-2)≤‖z‖):height z= Real.log ‖z‖:=by
  have h:Real.exp (-4)≤‖z‖^2:=by
    rw [show (-4:ℝ)=(2:ℕ)*(-2:ℝ) by norm_num,Real.exp_nat_mul]
    exact Z39 (Real.exp_pos _).le hz _
  rw [height,hat,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h),mul_zero,
    add_zero,Real.log_pow]
  norm_num
lemma height_left {z:ℂ} (hz:‖z‖≤ Real.exp (-2)):height z < -3/2:=by
  have h:‖z‖^2≤ Real.exp (-4):=by
    rw [show (-4:ℝ)=(2:ℕ)*(-2:ℝ) by norm_num,Real.exp_nat_mul]
    exact Z39 (Z8 _) hz _
  have h':hat z< Real.exp (-3):=by
    rw [hat,show (-3:ℝ) = -4+1 by norm_num,Real.exp_add]
    have hh:=Z0
      (Real.smoothTransition.le_one (Real.exp (-4)-‖z‖^2)) (Real.exp_pos (-4)).le
    linarith [mul_lt_mul_of_pos_left (show 2< Real.exp 1 by linarith [Real.exp_one_gt_d9])
      (Real.exp_pos (-4))]
  unfold height
  linarith [(Real.log_lt_iff_lt_exp (hat_pos z)).mpr h']
lemma height_norm {z:ℂ} (hz : -3/2≤ height z):Real.exp (height z)=‖z‖:=by
  have h:Real.exp (-2)≤‖z‖:=le_of_not_ge (fun h↦(height_left h).not_ge hz)
  rw [height_eq h,Real.exp_log ((Real.exp_pos _).trans_le h)]
lemma height_polar {z:Plane} (hz : -2≤ z.1):height (polar z)= z.1:=by
  rw [height_eq ((Real.exp_le_exp.mpr hz).trans_eq (polar_norm z).symm),polar_norm,Real.log_exp]
def skin (p:Cn 2):=Skin.level (height (p 0)) (fence (p 1))
def shape (n:ℕ) (p:Cn 2):=Skin.scale n (height (p 0)) (fence (p 1))
lemma skin_reg:Z4 ℝ ∞ skin :=
  contDiff_iff_contDiffAt.mpr fun _↦Skin.smooth_level
    (height_reg.comp (contDiff_apply ℝ ℂ 0)).contDiffAt
    (fence_reg.comp (contDiff_apply ℝ ℂ 1)).contDiffAt
lemma shape_reg (n:ℕ):Z4 ℝ ∞ (shape n) :=
  contDiff_iff_contDiffAt.mpr fun _↦Skin.smooth_scale n
    (height_reg.comp (contDiff_apply ℝ ℂ 0)).contDiffAt
    (fence_reg.comp (contDiff_apply ℝ ℂ 1)).contDiffAt
lemma shape_le {n:ℕ} (hn:0< n) (p:Cn 2) :
    0≤ shape n p∧ shape n p≤1∧(shape n p)^n≤ skin p ∧
      skin p≤2*(2*shape n p)^n:=Skin.scale_bounds hn _ _
lemma skin_pos (p:Cn 2):0≤ skin p :=
  add_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)
lemma skin_zero {p:Cn 2}:skin p=0 ↔ |height (p 0)| + fence (p 1)≤1 :=
  Skin.level_zero
lemma seed_off (D:ℝ) {p:Cn 2} (hp : -3/2≤ height (p 0)):seed D p=0:=by
  suffices h:centre p=0 by simp [seed,bump,h]
  by_contra h
  obtain ⟨hx,hy⟩:=mul_ne_zero_iff.mp h
  have h₁:1/80≤(p 0).re∧(p 0).re≤1/40:=bell_range hx
  have h₂:1/80≤(p 0).im∧(p 0).im≤1/40:=bell_range hy
  have h₃:=exp_edge (x := -(height (p 0))) (by linarith)
  rw [Real.exp_neg,height_norm hp,inv_lt_iff_one_lt_mul₀
    (show 0<‖p 0‖ by rw [← height_norm hp]; positivity)] at h₃
  have h₄:=Complex.norm_le_abs_re_add_abs_im (p 0)
  rw [Z23 (show 0<(p 0).re by linarith),Z23 (show 0<(p 0).im by linarith)] at h₄
  linarith
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
def wave (h:ℝ) (c:Cn 2→ℝ) (p:Cn 2):=h^2* skin p^2* c p
def paint (D h:ℝ) (c:Cn 2→ℝ) (p:Cn 2):=h* seed D p+ wave h c p
def radius (h:ℝ) (c ι:Cn 2→ℝ) (p:Cn 2) :=
  h* Real.exp (height (p 0))* Real.sqrt (c p)*ι p* skin p
variable {D h:ℝ} {c d:Cn 2→ℝ} {p:Cn 2}
lemma seed_pos (D:ℝ) (hp:‖p‖≤10):0≤ seed D p:=by
  have he:‖p 1‖^2≤10^2:=Z39 (Z8 _) ((norm_le_pi_norm p 1).trans hp) _
  rw [Complex.sq_norm,Complex.normSq_apply] at he
  refine Z31 (sq_nonneg _) (Z31 (Z31 (bell_pos _) (bell_pos _)) ?_)
  change 0≤50+(p 1).re*(p 1).im
  nlinarith [sq_nonneg ((p 1).re+(p 1).im)]
lemma paint_pos (D:ℝ) (hh:0< h) (hc:0< c p) (hp:‖p‖≤10) :
    0≤ paint D h c p∧(paint D h c p=0↔ skin p=0):=by
  have ha:=Z31 hh.le (seed_pos D hp)
  have hb:0≤ wave h c p:=by unfold wave; positivity
  refine ⟨add_nonneg ha hb,?_⟩
  rw [paint,add_eq_zero_iff_of_nonneg ha hb]
  have hw:wave h c p=0↔ skin p=0:=by simp [wave,hh.ne',hc.ne']
  rw [hw]
  refine ⟨And.right,fun hs↦⟨?_,hs⟩⟩
  rw [seed_off D (by linarith [skin_zero.mp hs,fence_pos (p 1),neg_le_abs (height (p 0))]),
    mul_zero]
lemma paint_reg (D h:ℝ) (hc:Z4 ℝ ∞ c):Z4 ℝ ∞ (paint D h c) :=
  (contDiff_const.mul (seed_reg _)).add ((contDiff_const.mul (skin_reg.pow 2)).mul hc)
lemma paint_off (D h:ℝ) (c:Cn 2→ℝ) (hp : -3/2< height (p 0)) :
    paint D h c =ᶠ[𝓝 p] wave h c:=by
  have ht:Continuous fun q:Cn 2↦height (q 0) :=
    height_reg.continuous.comp (continuous_apply _)
  filter_upwards [ht.continuousAt.eventually (lt_mem_nhds hp)] with q hq
  simp [paint,seed_off D (le_of_lt hq)]
lemma radius_sq (h:ℝ) (hd:d p≠0) (hc:0≤ c p) (hp : -3/2≤ height (p 0)) :
    radius h c d⁻¹ p^2* d p^2=‖p 0‖^2* wave h c p:=by
  rw [radius,height_norm hp,Pi.inv_apply,wave]
  simp only [mul_pow,Real.sq_sqrt hc,inv_pow]
  field_simp
lemma paint_jet (D:ℝ) {n:ℕ} {A B:ℝ}
    (hc:Jet c p n B) (he:Jet (fun q↦skin q^2) p n A) (h:ℝ) :
    Jet ((seed D+ h•((fun q↦skin q^2)* c))- seed D) p n
      (|h| * (2^n*A*B)):=by
  rw [add_sub_cancel_left]
  exact (he.smul hc).const_smul h
lemma paint_eq (D h:ℝ) (c:Cn 2→ℝ) (p:Cn 2) :
    paint D h c p= h*(seed D+ h•((fun q↦skin q^2)* c)) p:=by
  simp only [paint,wave,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
  ring
lemma radius_budget {α:Type} {n:ℕ} {a b:α→ Cn 2→ℝ} (h:ℝ)
    (ha:Budget n a) (hb:Budget n b) (hc:∀ i x,1/2≤ a i x) :
    Budget n (fun i↦radius h (a i) (b i)):=by
  obtain ⟨φ,hφ,he,-⟩:=extend_near (s:=Ici (1/2:ℝ)) (t:=Ioi 0)
    isClosed_Ici isOpen_Ioi (Ici_subset_Ioi.mpr (by norm_num))
    (contDiffOn_id.sqrt (fun x hx↦(show (0:ℝ)< x from hx).ne'))
  have he' (i:α) (p:Cn 2):φ (a i p)= Real.sqrt (a i p) :=
    (he.filter_mono (nhds_le_nhdsSet (show a i p∈ Ici (1/2:ℝ) from hc i p))).eq_of_nhds
  have hr:Z4 ℝ ∞ fun p:Cn 2↦h* Real.exp (height (p 0)) :=
    contDiff_const.mul (height_reg.comp (contDiff_apply ℝ ℂ 0)).exp
  have hf:Z4 ℝ ∞ (fun z:ℝ × (ℝ × (ℝ × ℝ)) ↦
      z.1* z.2.1* z.2.2.1* z.2.2.2):=by fun_prop
  simpa only [he'] using!
    ((Budget.fixed hr).pair ((ha.post hφ).pair (hb.pair (Budget.fixed skin_reg)))).post hf
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
def under (D h:ℝ):=min 1 (h* Real.exp (-3/2)*(1/2)*(2*D)⁻¹)
def unitStep (D h:ℝ) (n:ℕ) (p:Cn 2):=under D h* shape n p
def costStep (D h:ℝ) (n:ℕ):=2*(2/ under D h)^n
variable {D h:ℝ} {n:ℕ} {c d:Cn 2→ℝ} {p:Cn 2}
lemma under_pos (hD:0< D) (hh:0< h):0< under D h:=by
  unfold under
  positivity
lemma step_bounds (hD:0< D) (hh:0< h) (hn:0< n) (p:Cn 2) :
    0≤ unitStep D h n p∧ unitStep D h n p≤1 ∧
      skin p≤ costStep D h n* unitStep D h n p^ n:=by
  have hu:=under_pos hD hh
  obtain ⟨hp,hq,-,hr⟩:=shape_le hn p
  unfold unitStep costStep
  refine ⟨by positivity,(Z19 hp (min_le_left _ _)).trans hq,hr.trans_eq ?_⟩
  rw [Z14,← mul_pow,← Z14 (2/ _),div_mul_cancel₀ _ hu.ne']
lemma radius_band (hD:0< D) (hh:0< h) (hn:0< n)
    (hc:c p∈ Icc (1/2) 2) (hd : |d p- D| ≤ D/2) (hp : |height (p 0)| ≤ 3/2) :
    unitStep D h n p^ n≤ radius h c d⁻¹ p ∧
      radius h c d⁻¹ p≤ h*5*2*(D/2)⁻¹* costStep D h n* unitStep D h n p^ n:=by
  have hu:=under_pos hD hh
  have hd':0< d p:=by linarith [(abs_le.mp hd).1]
  have hc':0< c p:=by linarith [hc.1]
  have hl:=(Real.le_sqrt (by norm_num:(0:ℝ)≤1/2) hc'.le).mpr (by linarith [hc.1])
  have hr:Real.sqrt (c p)≤2:=Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [hc.2]⟩
  have he:Real.exp (-(3/2))≤ Real.exp (height (p 0)) :=
    Real.exp_le_exp.mpr (abs_le.mp hp).1
  have hg:=exp_edge (abs_le.mp hp).2
  have hi:=(inv_le_inv₀ (show 0<2*D by positivity) hd').mpr
    (show d p≤2*D by linarith [(abs_le.mp hd).2])
  have hj:=(inv_le_inv₀ hd' (half_pos hD)).mpr
    (show D/2≤ d p by linarith [(abs_le.mp hd).1])
  have hs:=skin_pos p
  rw [radius,Pi.inv_apply]
  constructor
  · rw [unitStep,mul_pow]
    apply mul_le_mul _ (shape_le hn p).2.2.1 (pow_nonneg (shape_le hn p).1 _) (by positivity)
    refine (pow_le_of_le_one hu.le (show under D h≤1 from min_le_left _ _) hn.ne').trans ?_
    unfold under
    refine (min_le_right _ _).trans ?_
    rw [neg_div]
    gcongr
  · rw [Z14 _ (costStep _ _ _)]
    have hs':=(step_bounds hD hh hn p).2.2
    exact mul_le_mul (by gcongr) hs' hs (by positivity)
lemma unitStep_reg (D h:ℝ) (n:ℕ):Z4 ℝ ∞ (unitStep D h n) :=
  contDiff_const.mul (shape_reg n)
end
end Circuit
namespace Evolution
noncomputable section
variable {X Y Z:Type} [Z2 X] [Z7 ℝ X]
  [Z2 Y] [Z7 ℝ Y] [Z2 Z] [Z7 ℝ Z]
  {f:X→ Y} {g:X→ Z} {x:X} {A B T:ℝ} {n:ℕ}
open Interp
variable {ι:Type} {F:ι→ X→ Y} {S:ι→ X→ℝ} {R c J C:ℝ}
lemma Budget.lip (h:Budget 1 F) (hR:1≤ R) :
    ∃ L:ℝ,1≤ L∧∀ i x,‖x‖≤ R→∀ y,‖y‖≤ R →
      dist (F i x) (F i y)≤ L* dist x y:=by
  obtain ⟨L,hL,hl⟩:=h R hR
  refine ⟨L,hL,fun i x hx y hy ↦ ?_⟩
  rw [Z5,Z5]
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f':=Z3 ℝ (F i)) (fun p _ ↦
      ((h.reg i).differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt)
    (fun p hp↦(hl i p (mem_closedBall_zero_iff.mp hp)).der.val) (convex_closedBall (0:X) R)
    (mem_closedBall_zero_iff.mpr hy) (mem_closedBall_zero_iff.mpr hx)
lemma Budget.vanish (h:Budget n F) (hR:0≤ R) :
    ∃ B:ℝ,1≤ B∧∀ {i:ι} {p:X} {S:X→ℝ} {c J C:ℝ},‖p‖≤ R →
      0< c→ c≤1→0≤ J→0≤ C →
      (∀ y∈ Z13 p c,S y∈ Icc 0 1) →
      (∀ y∈ Z13 p c,S y≤ S p+ J* dist y p) →
      (∀ y∈ Z13 p c,‖F i y‖≤ C* S y^ n) →
      Vanish (F i) p n (S p) c J (max B C):=by
  obtain ⟨B,hB,hb⟩:=h (R+1) (by linarith)
  refine ⟨B,hB,?_⟩
  intro i p S c J C hp hc hc' hJ hC hs hl hf
  have h₀:=hs p (mem_closedBall_self hc.le)
  refine ⟨h₀.1,h₀.2,hc,hc',hJ,le_max_of_le_right hC,
    fun _ _↦((h.reg i).of_le (smooth_order n)).contDiffAt,?_,?_⟩
  · intro y hy
    exact (hf y hy).trans (mul_le_mul (Z26 _ _)
      (Z39 (hs y hy).1 (hl y hy) _) (pow_nonneg (hs y hy).1 _)
      (le_max_of_le_right hC))
  · intro y hy
    have hh:=mem_closedBall.mp hy
    rw [Z5] at hh
    exact ((hb i y ((Z18 _ p).trans (by linarith))).bound n le_rfl).trans
      (Z24 _ _)
lemma Budget.peak (h:Budget n F) (hs:Budget 1 S) (hR:0≤ R) :
    ∃ B J:ℝ,1≤ B∧1≤ J∧∀ {i:ι} {p:X} {c C:ℝ},‖p‖≤ R →
      0< c→ c≤1→0≤ C →
      (∀ y∈ Z13 p c,S i y∈ Icc 0 1) →
      (∀ y∈ Z13 p c,‖F i y‖≤ C* S i y^ n) →
      Vanish (F i) p n (S i p) c J (max B C):=by
  obtain ⟨B,hB,hb⟩:=h.vanish hR
  obtain ⟨J,hJ,hj⟩:=hs.lip (show 1≤ R+1 by linarith)
  refine ⟨B,J,hB,hJ,?_⟩
  intro i p c C hp hc hc' hC ht hf
  refine hb hp hc hc' (by linarith) hC ht ?_ hf
  intro y hy
  have hh:=mem_closedBall.mp hy
  rw [Z5] at hh
  have hz:=hj i y ((Z18 _ p).trans (by linarith)) p (by linarith)
  rw [Real.dist_eq] at hz
  linarith [(abs_le.mp hz).2]
end
end Evolution
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
lemma polar_room :
    ∃ R:ℝ,0< R∧ R≤1∧∀ {a:ℝ} {z:Plane} {p q:Cn 2},
      p 0= polar z→‖z-((0,a):Plane)‖≤4/3→ q∈ Z13 p R →
      ∃ b:Plane,q 0= polar b∧‖b-((0,a):Plane)‖<3/2:=by
  let U:=polar '' ball (0:Plane) (3/2)
  have hs:polar '' Z13 (0:Plane) (4/3)⊆ interior U:=by
    rintro _ ⟨z,hz,rfl⟩
    rw [Z15] at hz
    let P:=fun u:ℂ↦(![u,0]:Cn 2)
    have hp:Continuous P:=by
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_id
      · exact continuous_const
    have hc:Covers 0 z:=by
      rw [Covers,show ((0,0):Plane)=0 from rfl,sub_zero]
      linarith
    have hd:P (polar z) 0= polar z:=rfl
    have hr:Z11 (fun u↦branch 0 (P u)) (𝓝 (polar z)) (𝓝 z):=by
      simpa only [ContinuousAt,Function.comp_apply,branch_eq hd hc] using!
        ((branch_reg 0).continuous.comp hp).continuousAt (x:=polar z)
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hp.continuousAt.eventually (window hd hc),
      hr.eventually (ball_mem_nhds z (by norm_num:(0:ℝ)<1/6))] with u hu hv
    exact ⟨branch 0 (P u),mem_ball_zero_iff.mpr
      ((Z18 _ z).trans_lt (by
        rw [Z5] at hv
        linarith)),hu⟩
  obtain ⟨R,hR,hr⟩:=((Z28 (0:Plane) (4/3)).image
    polar_reg.continuous).exists_cthickening_subset_open isOpen_interior hs
  refine ⟨min R 1,by positivity,min_le_right _ _,?_⟩
  intro a z p q hp hz hq
  let v:Plane:=(0,a)
  have he:polar (z-v)= exp (-(↑a*I))* p 0:=by
    rw [hp,polar,polar,map_sub,← exp_add,show unite v=↑a*I by simp [v,unite_formula,mul_comm]]
    congr 1
    ring
  have hd:exp (-(↑a*I))* q 0∈ Z13 (polar (z-v)) R:=by
    rw [Z17,he,Z5,← mul_sub,norm_mul,Complex.norm_exp]
    simp only [neg_re,mul_re,ofReal_re,I_re,ofReal_im,I_im,mul_zero,zero_mul,sub_self,neg_zero,
      Real.exp_zero,one_mul]
    rw [Z17,Z5] at hq
    exact (norm_le_pi_norm (q-p) 0).trans (hq.trans (min_le_left _ _))
  obtain ⟨b,hb,hb'⟩:=interior_subset (hr (closedBall_subset_cthickening
    (mem_image_of_mem polar (mem_closedBall_zero_iff.mpr hz)) R hd))
  refine ⟨b+v,?_,by rw [show ((0,a):Plane)= v from rfl,add_sub_cancel_right]; exact mem_ball_zero_iff.mp hb⟩
  rw [polar,map_add,exp_add,show unite v=↑a*I by simp [v,unite_formula,mul_comm],
    ← polar,hb',exp_neg]
  field_simp
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Interp
structure Strip (D h:ℝ) where
  K:Cn 2→ℂ
  X:Motion
  G:Motion
  o:Plane
  z:Plane
  u:Cn 2→ℝ
  c:Cn 2→ℝ
  d:Cn 2→ℝ
  dim:0< D
  amp:0< h
  sys:System K X G
  fixed:‖o‖≤1/10
  x : |z.1| ≤ 4/3
  y : |z.2| ≤ 10
  cover:∀ p,c p∈ Icc (1/2) 2
  close:∀ p,|d p- D| ≤ D/2
  calm:∃ ε L:ℝ,ε≤1/10000∧(∀ p,‖K p‖≤ε) ∧
    (∀ w v,|fence w- fence v| ≤ L*‖w- v‖)∧1≤ L∧ L*(5*ε)≤1/2
  conn:∀ p,‖p‖<8 → |height (p 0)| < 3/2→ Connection u p K d (wave h c)
namespace Strip
variable {D h:ℝ} (t:Strip D h) {p:Cn 2} {z:Plane} {m:ℂ} {n:ℕ}
def M:=key t.X t.G t.o t.z.2
def A:=atlas t.X t.G t.o t.z.2
def ψ:=chart t.X t.G t.o
def E:=east t.M t.K
def U:=liftDir t.M 1
def W:=liftDir t.M I
def r:=radius h t.c t.d⁻¹
def g:=wind t.M t.K t.r
def φ:=potential 1 0 t.d (wave h t.c)
def s (_t:Strip D h) (n:ℕ):=unitStep D h n
def read {Y:Type} (f:Cn 2→ Y):=scan t.X t.G t.o f t.z
lemma small (p:Cn 2):‖t.K p‖≤1/10000:=by
  obtain ⟨_,_,he,hk,_⟩:=t.calm
  exact (hk p).trans he
lemma positive (p:Cn 2):0< t.d p:=by linarith [t.dim,(abs_le.mp (t.close p)).1]
lemma inside (hm:‖m‖≤7/2):‖t.ψ (t.z,m)‖≤5∧‖t.ψ (t.z,m) 1- m‖≤1/4 :=
  t.sys.inside t.small (by linarith [t.x] : |t.z.1| ≤ 3/2) t.y t.fixed hm
lemma height_at (hz : |z.1| ≤ 3/2) (m:ℂ):height (t.ψ (z,m) 0)= z.1:=by
  rw [ψ,t.sys.base,height_polar (by linarith [(abs_le.mp hz).1])]
lemma height_here (m:ℂ) : |height (t.ψ (t.z,m) 0)| ≤ 4/3:=by
  rw [t.height_at (by linarith [t.x] : |t.z.1| ≤ 3/2)]
  exact t.x
lemma rad_cover:‖t.z-((0,t.z.2):Plane)‖≤4/3:=by
  simpa [Prod.norm_def] using t.x
lemma point (hm:‖m‖≤7/2):Connection t.u (t.ψ (t.z,m)) t.K t.d (wave h t.c) :=
  t.conn _ (by linarith [(t.inside hm).1]) (by linarith [t.height_here m])
lemma pot_eq (p:Cn 2) :
    t.φ p=‖p 0‖^2*(h^2* skin p^2* t.c p)*(t.d p)⁻¹:=by
  simp [φ,potential,Lift.base,wave,div_eq_mul_inv]
lemma pot_est (hn:0< n) (hp:‖p‖≤8) :
    ‖t.φ p‖≤(8^2*(h^2* costStep D h n^2*2)*(D/2)⁻¹)* t.s n p^(2*n):=by
  have hd:=t.dim
  have hc:=t.cover p
  have h₀:0< t.c p:=by linarith [hc.1]
  have hi:=(inv_le_inv₀ (t.positive p) (half_pos hd)).mpr
    (show D/2≤ t.d p by linarith [(abs_le.mp (t.close p)).1])
  have ht:=(step_bounds t.dim t.amp hn p).2.2
  have hz:=(norm_le_pi_norm p 0).trans hp
  have hs:=skin_pos p
  have hv:=t.positive p
  rw [t.pot_eq,Real.norm_eq_abs,Z20 (by positivity)]
  calc
    _≤8^2*(h^2*(costStep D h n* t.s n p^ n)^2*2)*(D/2)⁻¹:=by
      change skin p≤ costStep D h n* t.s n p^ n at ht
      gcongr
      exact hc.2
    _= _:=by rw [mul_comm 2 n,pow_mul]; ring
end Strip
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Interp
structure Family {D h:ℝ} {α:Type} (m:ℕ) (t:α→ Strip D h):Prop where
  degree:2≤ m
  field:Budget (16*m) (fun i↦(t i).K)
  weight:Budget (16*m) (fun i↦(t i).c)
  inv:Budget (16*m) (fun i↦(t i).d⁻¹)
namespace Family
variable {D h:ℝ} {α:Type} {m n:ℕ} {t:α→ Strip D h}
lemma flows (b:Family m t) :
    Budget (16*m) (fun i↦(t i).X)∧ Budget (16*m) (fun i↦(t i).G):=by
  have hk (i:α) (p:Cn 2):‖(t i).K p‖≤1:=((t i).small p).trans (by norm_num)
  exact ⟨flow_budget b.field hk (by norm_num) (fun i↦(t i).sys.radial),
    flow_budget b.field hk (by simp) (fun i↦(t i).sys.angle)⟩
lemma mark (b:Family m t):Budget (16*m) (fun i↦(t i).M) :=
  key_budget b.flows.1 b.flows.2
    (fun i↦(t i).fixed.trans (by norm_num:(1:ℝ)/10≤10)) (fun i↦(t i).y)
lemma direct (b:Family m t):Budget (16*m) (fun i↦(t i).ψ) :=
  chart_budget b.flows.1 b.flows.2 (fun i↦(t i).fixed)
lemma back (b:Family m t):Budget (16*m) (fun i↦(t i).A) :=
  (branch_budget (fun i↦(t i).y)).pair b.mark
lemma read (b:Family m t) {Y:Type} [Z2 Y] [Z7 ℝ Y]
    {f:α→ Cn 2→ Y} (hf:Budget n f) (hn:n≤16*m) :
    Budget n (fun i↦(t i).read (f i)):=by
  refine scan_budget (b.flows.1.reduce hn) (b.flows.2.reduce hn)
    (fun i↦(t i).fixed.trans (by norm_num:(1:ℝ)/10≤10)) hf ?_
  intro i
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  exact ⟨(t i).x.trans (by norm_num),(t i).y⟩
lemma rad (b:Family m t):Budget (16*m) (fun i↦(t i).r) :=
  radius_budget h b.weight b.inv (fun i p↦((t i).cover p).1)
lemma pot (b:Family m t):Budget (16*m) (fun i↦(t i).φ):=by
  have hs:Z4 ℝ ∞ fun p:Cn 2↦‖p 0‖^2*(h^2* skin p^2) :=
    ((contDiff_apply ℝ ℂ 0).norm_sq ℝ).mul (contDiff_const.mul (skin_reg.pow _))
  have he:(fun i↦(t i).φ) =
      fun i p↦‖p 0‖^2*(h^2* skin p^2)*(t i).c p*(t i).d⁻¹ p:=by
    funext i p
    rw [(t i).pot_eq,Pi.inv_apply]
    ring
  rw [he]
  exact ((((Budget.fixed hs).pair b.weight).post (contDiff_fst.mul contDiff_snd)).pair
    b.inv).post (contDiff_fst.mul contDiff_snd)
lemma first (b:Family m t):Budget (15*m+1) (fun i↦(t i).E):=by
  have:=b.degree
  exact east_budget (b.mark.reduce (by omega)) (b.field.reduce (by omega))
lemma second (b:Family m t):Budget (15*m) (fun i↦(t i).g):=by
  have:=b.degree
  exact wind_budget (b.mark.reduce (by omega)) (b.field.reduce (by omega))
    (b.rad.reduce (by omega))
lemma speed (b:Family m t) (w:ℂ) :
    Budget (8*m) (fun i↦speedDir (t i).M (t i).r w):=by
  have:=b.degree
  exact speed_budget (b.mark.reduce (by omega)) (b.rad.reduce (by omega)) w
lemma potential_flat (b:Family m t) :
    ∃ J C:ℝ,1≤ J∧1≤ C∧∀ i p,‖p‖≤7 →
      Vanish (t i).φ p (16*m) ((t i).s (8*m) p) 1 J C:=by
  have hn:=b.degree
  have hs:Budget 1 (fun i↦(t i).s (8*m)):=Budget.fixed (unitStep_reg D h _)
  obtain ⟨B,J,hB,hJ,hb⟩:=b.pot.peak hs (show (0:ℝ)≤7 by norm_num)
  let C:=8^2*(h^2* costStep D h (8*m)^2*2)*(D/2)⁻¹
  refine ⟨J,max B C,hJ,hB.trans (Z24 _ _),fun i p hp ↦ ?_⟩
  have hd:=(t i).dim
  have h':0<8*m:=by omega
  refine hb hp Z25 le_rfl (by unfold C; positivity) (fun q _ ↦ ?_) ?_
  · exact ⟨(step_bounds hd (t i).amp h' q).1,(step_bounds hd (t i).amp h' q).2.1⟩
  intro q hq
  rw [Z17,Z5] at hq
  have he:=(t i).pot_est h' ((Z18 q p).trans (by linarith))
  rwa [show 2*(8*m)=16*m by omega] at he
end Family
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Interp
structure Rails {D h:ℝ} (t:Strip D h) (B:ℝ):Prop where
  large:2≤ B
  control:∀ p,‖p‖≤7→ Controlled t.U t.W p (t.d p) B
  left:∀ p,‖p‖≤7→‖Z3 ℝ t.U p‖≤ B
  right:∀ p,‖p‖≤7→‖Z3 ℝ t.W p‖≤ B
  turn:∀ p,‖p‖≤7→‖Lift.turn (field 1 0 t.K) p‖≤ B
  front:∀ m,‖m‖≤7/2→‖Z3 ℝ t.ψ (t.z,m)‖≤ B
  back:∀ p,‖p‖≤7→‖Z3 ℝ t.A p‖≤ B
variable {D h:ℝ} {m:ℕ} {α:Type} {t:α→ Strip D h}
lemma eventual_jet {X Y:Type} [Z2 X] [Z7 ℝ X]
    [Z2 Y] [Z7 ℝ Y] {f:α→ X→ Y} {n:ℕ} (b:Budget n f) :
    ∀ᶠ B in atTop,∀ i p,‖p‖≤10→ Jet (f i) p n B:=by
  obtain ⟨B,-,hb⟩:=b 10 (by norm_num)
  filter_upwards [Z27 B] with C hC
  exact fun i p hp↦(hb i p hp).enlarge hC
lemma Family.rails (b:Family m t):∀ᶠ B in atTop,∀ i,Rails (t i) B:=by
  have:=b.degree
  have hu:=lift_budget (b.mark.reduce (show 1+1≤16*m by omega)) 1
  have hw:=lift_budget (b.mark.reduce (show 1+1≤16*m by omega)) I
  have ha:=(field_budget b.field 1).post (contDiff_id.const_smul I)
  filter_upwards [Z27 2,eventual_jet hu,eventual_jet hw,eventual_jet b.inv,
    eventual_jet ha,eventual_jet (b.direct.reduce (show 1≤16*m by omega)),
    eventual_jet (b.back.reduce (show 1≤16*m by omega))] with B hB h₁ h₂ h₃ h₄ h₅ h₆
  have hc:=show (7:ℝ)≤10 by norm_num
  intro i
  refine ⟨hB,fun p hp↦⟨(h₃ i p (hp.trans hc)).val,(h₁ i p (hp.trans hc)).val,
    (h₂ i p (hp.trans hc)).val⟩,fun p hp↦(h₁ i p (hp.trans hc)).der.val,
    fun p hp↦(h₂ i p (hp.trans hc)).der.val,fun p hp↦(h₄ i p (hp.trans hc)).val,
    fun v hv↦(h₅ i ((t i).z,v) ?_).der.val,fun p hp↦(h₆ i p (hp.trans hc)).der.val⟩
  rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,max_le_iff]
  exact ⟨⟨(t i).x.trans (by norm_num),(t i).y⟩,hv.trans (by norm_num)⟩
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Interp
namespace Strip
variable {D h B R J C:ℝ} {t:Strip D h} {n:ℕ} {p:Cn 2} {z:Plane}
lemma east_bound (b:Rails t B) (hn:2≤ n)
    (hp:∀ q,‖q‖≤7→ Vanish t.φ q (16*n) (t.s (8*n) q) R J C)
    (he:‖p‖≤6) (hz:p 0= polar z) (hr:‖z-((0,t.z.2):Plane)‖<3/2) :
    ‖t.E p‖≤(fee (16*n) B R J C* B^(15*n+1)* B)* t.s (8*n) p^(15*n+1):=by
  let v:=t.M p
  let q:=fun x:ℝ↦t.ψ ((x,z.2),v)
  have hc:Covers t.z.2 z:=hr.trans (by norm_num)
  have heq:q z.1= p:=by
    have hq:=t.sys.restore t.o (window hz hc)
    change t.ψ (branch t.z.2 p,t.M p)= p at hq
    rw [branch_eq hz hc] at hq
    exact hq
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,Real.norm_eq_abs,
    max_lt_iff] at hr
  have h₀ (x:ℝ) (hx : |x| < 3/2):Covers t.z.2 (x,z.2):=by
    simp only [Covers,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,Real.norm_eq_abs,
      max_lt_iff]
    exact ⟨by linarith,by linarith [hr.2]⟩
  have hw (x:ℝ) (hx : |x| < 3/2):Window t.z.2 (q x) :=
    window (t.sys.base t.o (x,z.2) v) (h₀ x hx)
  have hf:t.E (q 0)=0:=t.sys.flat t.o (hw 0 (by norm_num)) (by
    rw [branch_eq (p:=q 0) (t.sys.base t.o (0,z.2) v) (h₀ 0 (by norm_num))])
  apply Lift.horizontal (x:=q) (u:=t.u) (K:=t.K) (d:=t.d) (σ:=wave h t.c)
    (c:=1) (a:=0) (F:=t.A) (U:=t.U) (W:=t.W)
    (show min 0 z.1≤ max 0 z.1 from min_le_max) _ _ _ _ (by omega)
  · rcases le_total 0 z.1 with ha|ha
    · rw [min_eq_left ha,max_eq_right ha]
      linarith [b.large,le_abs_self z.1,hr.1]
    · rw [min_eq_right ha,max_eq_left ha]
      linarith [b.large,neg_le_abs z.1,hr.1]
  · rcases le_total 0 z.1 with ha|ha
    · rw [min_eq_left ha,max_eq_right ha]
      exact .inl ⟨heq,hf⟩
    · rw [min_eq_right ha,max_eq_left ha]
      exact .inr ⟨heq,hf⟩
  intro x hx
  have hi:x∈ uIcc 0 z.1:=hx
  have hd : |x|+|z.1-x| = |z.1| := by
    rcases le_total 0 z.1 with ha|ha
    · rw [uIcc_of_le ha] at hi
      rw [Z20 hi.1,Z20 (sub_nonneg.mpr hi.2),Z20 ha]
      ring
    · rw [uIcc_of_ge ha] at hi
      rw [abs_of_nonpos hi.2,abs_of_nonpos (sub_nonpos.mpr hi.1),abs_of_nonpos ha]
      ring
  have hx' : |x| < 3/2:=by linarith [hr.1,abs_nonneg (z.1-x)]
  have hb:‖q x‖≤7:=by
    refine pair_norm ?_ ?_
    · rw [show q x 0= polar (x,z.2) from t.sys.base _ _ _,polar_norm]
      exact (exp_edge (le_of_abs_le hx'.le)).le.trans (by norm_num)
    have hd':=t.sys.advance t.small (x:=z.1) hr.1.le (t:=x) hx'.le z.2 t.o v
    change ‖q z.1 1- q x 1‖≤ _ at hd'
    rw [heq,norm_sub_rev] at hd'
    exact (Z18 _ (p 1)).trans
      (by linarith [norm_le_pi_norm p 1,abs_nonneg x,hr.1])
  have hh:height (q x 0)= x:=t.height_at (z:=(x,z.2)) hx'.le _
  refine ⟨t.conn _ (by linarith) (by rwa [hh]),t.sys.gauge t.o (hw x hx'),
    t.sys.x_der t.o x z.2 v,b.control _ hb,t.s (8*n) (q x),?_,hp _ hb⟩
  obtain ⟨ε,L,-,hk,hg,hL,hε⟩:=t.calm
  have hg':=t.sys.rise_bound hk hg hL hε (x:=z.1) hr.1.le hi z.2 t.o v
  have hj:ridge t.X t.G t.o z.2 v x≤ ridge t.X t.G t.o z.2 v z.1 :=
    (Z32 (by positivity)).trans hg'
  have hm:=Skin.scale_along (8*n) (x:=z.1) (y:=x)
    (h:=fence (q x 1)) (g:=fence (q z.1 1)) hj
  rw [heq] at hm
  have ht:t.s (8*n) (q x)≤2* t.s (8*n) p:=by
    unfold s unitStep shape
    rw [hh,hz,height_polar (by linarith [neg_le_abs z.1,hr.1]),mul_left_comm]
    exact Z0 hm (under_pos t.dim t.amp).le
  exact ht.trans (Z1 b.large
    (step_bounds t.dim t.amp (show 0<8*n by omega) p).1)
end Strip
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Interp
lemma relax {X Y:Type} [Z2 X] [Z7 ℝ X]
    [Z2 Y] [Z7 ℝ Y] {p:X} {f:X→ Y}
    {n:ℕ} {s R J C r j c:ℝ} (h:Vanish f p n s R J C)
    (hr:0< r) (hr':r≤ R) (hj:J≤ j) (hc:C≤ c) :
    Vanish f p n s r j c:=by
  have hd:=closedBall_subset_closedBall (x:=p) hr'
  refine ⟨h.sc,h.sm,hr,hr'.trans h.size,h.slope.trans hj,h.cap.trans hc,
    fun y hy↦h.reg y (hd hy),?_,fun y hy↦(h.top y (hd hy)).trans hc⟩
  intro y hy
  have ha:=h.slope
  have hb:=h.sc
  have he:=h.cap.trans hc
  exact (h.val y (hd hy)).trans (by gcongr)
def ceiling (D h:ℝ) (m:ℕ):=h*5*2*(D/2)⁻¹* costStep D h (8*m)
variable {D h B J C:ℝ} {m:ℕ} {α:Type} {t:α→ Strip D h}
lemma Strip.bounds (t:Strip D h) (hm:2≤ m) (v:ℂ) :
    let p:=t.ψ (t.z,v)
    let s:=t.s (8*m) p
    s∈ Icc 0 1∧ s^(8*m)≤ t.r p∧ t.r p≤ ceiling D h m* s^(8*m):=by
  have hn:0<8*m:=by omega
  have hs:=step_bounds t.dim t.amp hn (t.ψ (t.z,v))
  exact ⟨⟨hs.1,hs.2.1⟩,radius_band t.dim t.amp hn (t.cover _) (t.close _)
    ((t.height_here v).trans (by norm_num))⟩
lemma Strip.radius_high (t:Strip D h) (hm:2≤ m) (v:ℂ)
    (hB:ceiling D h m^2≤ B) :
    t.read t.r v^2≤ B*(t.read (t.s (8*m)) v)^(15*m):=by
  obtain ⟨⟨h₀,h₁⟩,h₂,h₃⟩:=t.bounds hm v
  refine (Z39 ((pow_nonneg h₀ _).trans h₂) h₃ 2).trans ?_
  rw [mul_pow,← pow_mul]
  exact mul_le_mul hB (pow_le_pow_of_le_one h₀ h₁ (show 15*m≤8*m*2 by omega))
    (pow_nonneg h₀ _) ((sq_nonneg _).trans hB)
lemma Family.east_flat (b:Family m t) (hb:∀ i,Rails (t i) B)
    (hp:∀ i q,‖q‖≤7→ Vanish (t i).φ q (16*m) ((t i).s (8*m) q) 1 J C) :
    ∃ R L A:ℝ,0< R∧ R≤1∧1≤ L∧1≤ A∧∀ i v,‖v‖≤7/2 →
      Vanish (t i).E ((t i).ψ ((t i).z,v)) (15*m+1) ((t i).read ((t i).s (8*m)) v) R L A:=by
  have hm:=b.degree
  have hs:Budget 1 (fun i↦(t i).s (8*m)):=Budget.fixed (unitStep_reg D h _)
  obtain ⟨R,hR,hr,ho⟩:=polar_room
  obtain ⟨N,L,hN,hL,hb'⟩:=b.first.peak hs (show (0:ℝ)≤5 by norm_num)
  let A:=fee (16*m) B 1 J C* B^(15*m+1)* B
  refine ⟨R,L,max N (max 0 A),hR,hr,hL,hN.trans (Z24 _ _),fun i v hv ↦ ?_⟩
  have he:=((t i).inside hv).1
  refine hb' he hR hr (Z24 _ _) (fun q _ ↦ ?_) ?_
  · have hq:=step_bounds (t i).dim (t i).amp (show 0<8*m by omega) q
    exact ⟨hq.1,hq.2.1⟩
  intro q hq
  obtain ⟨z,hz,hz'⟩:=ho ((t i).sys.base (t i).o (t i).z v) (t i).rad_cover hq
  rw [Z17,Z5] at hq
  have hq':‖q‖≤6 :=
    (Z18 _ ((t i).ψ ((t i).z,v))).trans (by linarith)
  exact (Strip.east_bound (hb i) hm (hp i) hq' hz hz').trans (Z1
    (Z26 _ _) (pow_nonneg (step_bounds (t i).dim (t i).amp
      (show 0<8*m by omega) q).1 _))
lemma Family.drift (b:Family m t) :
    ∃ A:ℝ,∀ i v,‖v‖≤7/2 →
      ‖(t i).read (t i).g v‖≤ A*((t i).read ((t i).s (8*m)) v)^(15*m):=by
  obtain ⟨B,hb,hB⟩:=(b.rails.and (Z27 (ceiling D h m^2))).exists
  obtain ⟨J,C,-,-,hp⟩:=b.potential_flat
  obtain ⟨R,L,A,hR,hr,-,-,he⟩:=b.east_flat hb hp
  refine ⟨tariff m B R (max J L) (max C A),fun i v hv ↦ ?_⟩
  have hi:=((t i).inside hv).1.trans (by norm_num:(5:ℝ)≤7)
  exact drift_le b.degree ((t i).point hv) ((hb i).control _ hi) ((hb i).turn _ hi)
    ((hb i).left _ hi) ((hb i).right _ hi)
    (relax (hp i _ hi) hR hr (Z24 _ _) (Z24 _ _))
    (relax (he i v hv) hR le_rfl (Z26 _ _) (Z26 _ _))
    ((t i).radius_high b.degree v hB)
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Interp Wall
namespace Strip
variable {D h:ℝ} (t:Strip D h)
def S:=t.read (speedDir t.M t.r 1)
def T:=t.read (speedDir t.M t.r I)
def root:=t.read t.r
def tick (m:ℕ):=t.read (t.s (8*m))
lemma operator {f:Cn 2→ℝ} (hf:Z4 ℝ ∞ f) {v:ℂ} (hv:‖v‖≤7/2) :
    normalForm (t.read t.E) (t.read t.g) t.S t.T (scan t.X t.G t.o f) t.z v =
      t.read (source t.u f t.d) v:=by
  refine t.sys.pull t.o (t.rad_cover.trans_lt (by norm_num):Covers t.z.2 t.z)
    (t.point hv) hf (r:=t.r) ?_
  exact radius_sq h (t.positive _).ne' (by linarith [(t.cover (t.ψ (t.z,v))).1] :
    0≤ t.c (t.ψ (t.z,v))) (by
      change -3/2≤ height (t.ψ (t.z,v) 0)
      linarith [neg_le_abs (height (t.ψ (t.z,v) 0)),t.height_here v])
end Strip
variable {D h K:ℝ} {m n:ℕ} {α:Type} {t:α→ Strip D h}
lemma Family.round (b:Family m t) :
    ∀ᶠ K in atTop,∀ i v,‖v‖≤7/2 →
      Round ((t i).read (t i).E) (t i).S (t i).T v ((t i).root v) K:=by
  obtain ⟨J,C,-,-,hp⟩:=b.potential_flat
  obtain ⟨B,hb⟩:=b.rails.exists
  let A:=fee (16*m) B 1 J C* B^(15*m+1)* B
  filter_upwards [b.rails,Z27 1,Z27 A] with K hk hk' hk''
  intro i v hv
  have hi:=((t i).inside hv).1
  have hz:=(t i).rad_cover
  have hc:Covers (t i).z.2 (t i).z:=hz.trans_lt (by norm_num)
  obtain ⟨⟨h₀,h₁⟩,h₂,-⟩:=(t i).bounds b.degree v
  have hr:=(pow_nonneg h₀ _).trans h₂
  refine (t i).sys.round hc hk' hr ((hk i).back _ (hi.trans (by norm_num))) ((hk i).front v hv) ?_
  refine (Strip.east_bound (hb i) b.degree (hp i) (hi.trans (by norm_num))
    ((t i).sys.base _ _ _) (hz.trans_lt (by norm_num))).trans ?_
  exact mul_le_mul hk'' ((pow_le_pow_of_le_one h₀ h₁ (by omega:8*m≤15*m+1)).trans h₂)
    (pow_nonneg h₀ _) (zero_le_one.trans hk')
lemma Family.flat (b:Family m t) {F:α→ℂ→ℂ} {L:ℝ} (hf:Budget n F)
    (hb:∀ i v,‖v‖≤7/2→‖F i v‖≤ L*((t i).tick m v)^n) :
    ∀ᶠ C in atTop,∀ i v,‖v‖≤3→ Vanish (F i) v n ((t i).tick m v) (1/2) C C:=by
  have hm:=b.degree
  have ht:Budget 1 (fun i↦(t i).tick m) :=
    b.read (Budget.fixed (unitStep_reg D h _)) (by omega)
  obtain ⟨B,J,-,-,hv⟩:=hf.peak ht (show (0:ℝ)≤3 by norm_num)
  filter_upwards [Z27 J,Z27 (max B (max 0 L))] with C hC hc
  intro i v hv'
  have hs (w:ℂ):(t i).tick m w∈ Icc 0 1:=((t i).bounds hm w).1
  refine relax (hv hv' (by norm_num:(0:ℝ)<1/2) (by norm_num) (Z24 _ _)
    (fun w _↦hs w) ?_) (by norm_num) le_rfl hC hc
  intro w hw
  rw [Z17,Z5] at hw
  exact (hb i w ((Z18 _ v).trans (by linarith))).trans
    (Z1 (Z26 _ _) (pow_nonneg (hs w).1 _))
structure LocalBounds (t:Strip D h) (m:ℕ) (K C:ℝ):Prop where
  degree:2≤ m
  large:1≤ K
  round:∀ v,‖v‖≤3→ Round (t.read t.E) t.S t.T v (t.root v) K
  lip:∀ v,‖v‖≤3→∀ w,‖w‖≤3→ dist (t.root v) (t.root w)≤ K* dist v w
  speed:∀ v,‖v‖≤3→∀ X,X= t.read t.E∨ X= t.S∨ X= t.T →
    Vanish X v (8*m) (t.tick m v) (1/2) C C
  wind:∀ v,‖v‖≤3→ Vanish (t.read t.g) v (15*m) (t.tick m v) (1/2) C C
lemma Family.local_bounds (b:Family m t) :
    ∃ K C:ℝ,1≤ K∧1≤ C∧∀ i,LocalBounds (t i) m K C:=by
  have hm:=b.degree
  have hr:Budget 1 (fun i↦(t i).root):=(b.read b.rad le_rfl).reduce (by omega)
  obtain ⟨L,-,hl⟩:=hr.lip (show (1:ℝ)≤3 by norm_num)
  obtain ⟨K,hk,hK,hL⟩ :=
    (b.round.and ((Z27 1).and (Z27 L))).exists
  have hi {i:α} {v:ℂ} {r:ℝ} (hv:r≤ K*(t i).root v) :
      r≤ K* ceiling D h m*((t i).tick m v)^(8*m):=by
    rw [Z14]
    exact hv.trans (Z0 ((t i).bounds hm v).2.2 (by linarith))
  have ha:=b.flat (b.read (b.first.reduce (show 8*m≤15*m+1 by omega)) (by omega))
    (fun i v hv↦hi (hk i v hv).err)
  have hb:=b.flat (b.read (b.speed 1) (by omega)) (fun i v hv↦hi (hk i v hv).left)
  have hc:=b.flat (b.read (b.speed I) (by omega)) (fun i v hv↦hi (hk i v hv).right)
  obtain ⟨_,hd⟩:=b.drift
  have he:=b.flat (b.read b.second (by omega)) hd
  obtain ⟨C,hC,au,bu,cu,du⟩ :=
    ((Z27 1).and (ha.and (hb.and (hc.and he)))).exists
  refine ⟨K,C,hK,hC,fun i↦⟨hm,hK,fun v hv↦hk i v (by linarith),?_,?_,du i⟩⟩
  · exact fun v hv w hw↦(hl i v hv w hw).trans (Z1 hL dist_nonneg)
  intro v hv X hx
  rcases hx with rfl|rfl|rfl
  · exact au i v hv
  · exact bu i v hv
  · exact cu i v hv
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Interp Wall
def levy (m:ℕ) (C:ℝ):=tax m (1/2) C C
lemma levy_pos (m:ℕ) (C:ℝ):0≤ levy m C:=(sq_nonneg _).trans (Z24 _ _)
lemma LocalBounds.equation {D h a K C B H τ Λ lo P r:ℝ} {n m:ℕ} {t:Strip D h}
    {f:Cn 2→ℝ} {z y:Plane} {w:ℂ}
    (b:LocalBounds t m K C) (hn:2^n≤ m) (ha:0≤ a) (ha':a≤1)
    (hz:z+a• y= t.z) (hf:Z4 ℝ ∞ f) (hw:‖w‖+ P*r≤3)
    (hl:∀ v∈ Z13 w (P*r),lo≤ a* t.root v)
    (hg:∀ v∈ Z13 w (P*r),∀ k:ℕ,k≤2^n →
      Z6 ℝ k (t.read (source t.u f t.d)) v ∧
      ‖Z10 ℝ k (t.read (source t.u f t.d)) v‖≤ B*H^τ*Λ^k) :
    LocalEq (zoom a z (scan t.X t.G t.o f)) y (Z13 w (P*r))
      n K (levy m C) (K*(2*P)*r) B H τ Λ lo:=by
  have hq (v:ℂ) (hv:v∈ Z13 w (P*r)):‖v‖≤3:=by
    rw [Z17,Z5] at hv
    exact (Z18 _ w).trans (by linarith)
  apply zoom_local (E:=t.read t.E) (g:=t.read t.g) (S:=t.S) (T:=t.T)
    (s:=t.tick m) (root:=t.root) ha ha' hn _ _ _ _ _ _ hg
  · exact fun _ _↦((hf.comp (t.sys.chart_reg t.o)).of_le (smooth_order 2)).contDiffAt
  · intro v hv
    rw [hz]
    exact ⟨b.round v (hq v hv),hl v hv,t.operator hf ((hq v hv).trans (by norm_num))⟩
  · exact fun v _↦(t.bounds b.degree v).2.1
  · intro v hv u hu
    have hd:dist v u≤2* P* r:=by
      rw [Z14,two_mul]
      exact (dist_triangle_right v u w).trans (add_le_add (mem_closedBall.mp hv)
        (mem_closedBall.mp hu))
    have hi:=(b.lip v (hq v hv) u (hq u hu)).trans
      (Z0 hd (zero_le_one.trans b.large))
    rw [Real.dist_eq,← Z14] at hi
    have hh:=Z0 ((le_abs_self _).trans hi) ha
    rw [mul_sub] at hh
    linarith [Z19 ((abs_nonneg _).trans hi) ha']
  · exact fun v hv↦b.speed v (hq v hv)
  · exact fun v hv↦b.wind v (hq v hv)
end
end Circuit
namespace Evolution
noncomputable section
variable {X Y Z:Type} [Z2 X] [Z7 ℝ X]
  [Z2 Y] [Z7 ℝ Y] [Z2 Z] [Z7 ℝ Z]
  {f:X→ Y} {g:X→ Z} {x:X} {A B T:ℝ} {n:ℕ}
lemma Budget.quad {ι:Type} {F:ι→ X→ Y} (h:Budget 2 F) (hA:1≤ A) :
    ∃ C:ℝ,1≤ C∧∀ i x,‖x‖≤ A→∀ y,‖y- x‖≤1 →
      ‖F i y- F i x- Z3 ℝ (F i) x (y- x)‖≤ C*‖y- x‖^2:=by
  obtain ⟨C,hC,hb⟩:=h.der.lip (R:=A+1) (by linarith)
  refine ⟨C,hC,fun i x hx y hy ↦ ?_⟩
  rw [sq,← Z14]
  refine Convex.norm_image_sub_le_of_norm_fderiv_le'
    (fun p _↦(h.reg i).differentiable (by simp) p) ?_
    (convex_closedBall x ‖y- x‖) (mem_closedBall_self (Z8 _))
    (mem_closedBall.mpr (Z5 y x).le)
  intro p hp
  rw [Z17] at hp
  have hp':‖p‖≤ A+1:=by
    rw [Z5] at hp
    linarith [Z18 p x]
  rw [← Z5]
  exact (hb i p hp' x (by linarith)).trans (Z0 hp (by linarith))
end
end Evolution
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/mo-307026.lean#L344-L350 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/statements/mo-307026.lean
lemma compact_lim {ι B:Type*} [SeminormedAddCommGroup B] [ProperSpace B]
    (U:Ultrafilter ι) (f:ι→ B) {M:ℝ} (hM:∀ i,‖f i‖≤ M) :
    ∃ b,Z11 f (U:Filter ι) (𝓝 b):=by
  obtain ⟨b,_,hb⟩:=(Z28 (0:B) M).ultrafilter_le_nhds' (U.map f)
    (by change ∀ᶠ i in (U:Filter ι),f i∈ Metric.closedBall 0 M
        exact Eventually.of_forall (fun i => by simpa [Metric.mem_closedBall,dist_zero_right] using hM i))
  exact ⟨b,hb⟩
open Wall
variable {ι:Type} {U:Ultrafilter ι} {z y:Plane}
lemma square_rad (z y:Plane):‖y-z‖^2≤ rad z y:=by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,Prod.fst_sub,Prod.snd_sub,rad]
  rcases le_total |y.1-z.1| |y.2-z.2| with h|h
  · rw [max_eq_right h,sq_abs]
    exact Z41 (sq_nonneg _)
  rw [max_eq_left h,sq_abs]
  exact Z32 (sq_nonneg _)
lemma slope_of (L:Plane →L[ℝ] ℝ) (z:Plane) (hL : |L (1,0)| ≤ 1/2) :
    ∃ l:Plane,1/4≤ l.1^2+ l.2^2∧∀ y:Plane,
      lin l z y ≤ |y.1| - |z.1| + L (y-z):=by
  have he (y:Plane):L (y-z)= L (1,0)*(y.1-z.1)+ L (0,1)*(y.2-z.2):=by
    have hx:y-z=(y.1-z.1)•((1,0):Plane)+(y.2-z.2)•((0,1):Plane):=by
      ext <;> simp
    rw [hx,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  rcases le_total 0 z.1 with h|h
  · refine ⟨(L (1,0)+1,L (0,1)),?_,fun y ↦ ?_⟩
    · dsimp
      nlinarith [(abs_le.mp hL).1,sq_nonneg (L (0,1)),sq_nonneg (L (1,0)+1/2)]
    rw [lin,he,Z20 h]
    dsimp
    linarith [le_abs_self y.1]
  refine ⟨(L (1,0)-1,L (0,1)),?_,fun y ↦ ?_⟩
  · dsimp
    nlinarith [(abs_le.mp hL).2,sq_nonneg (L (0,1)),sq_nonneg (L (1,0)-1/2)]
  rw [lin,he,abs_of_nonpos h]
  dsimp
  linarith [neg_le_abs y.1]
lemma tilt {F:ι→ Plane→ℝ} (h:Budget 2 F) (U:Ultrafilter ι) (z:Plane)
    (hl:∀ᶠ i in (U:Filter ι),|Z3 ℝ (F i) z (1,0)| ≤ 1/2) :
    ∃ (l:Plane) (c:ℝ),1/4≤ l.1^2+ l.2^2∧0≤ c ∧
      ∀ ε:ℝ,0<ε→∀ᶠ i in (U:Filter ι),∀ y:Plane,‖y-z‖≤1 →
        lin l z y ≤ |y.1| + F i y-(|z.1| + F i z)+ c* rad z y+ε:=by
  obtain ⟨B,_,hb⟩:=h.der (max 1 ‖z‖) (Z24 _ _)
  obtain ⟨L,hL⟩:=compact_lim U (fun i↦Z3 ℝ (F i) z)
    (fun i↦(hb i z (Z26 _ _)).val)
  obtain ⟨l,hn,hlin⟩:=slope_of L z (le_of_tendsto (((show Continuous fun d:Plane →L[ℝ] ℝ↦d (1,0) by fun_prop).tendsto L).comp hL).abs hl)
  obtain ⟨C,hC,hq⟩:=h.quad (Z24 1 ‖z‖)
  refine ⟨l,C,hn,by linarith,fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hL ε hε] with i hi
  intro y hy
  rw [Z5] at hi
  have hm:=((Z3 ℝ (F i) z- L).le_opNorm (y-z)).trans
    ((Z9 (Z8 _) hy).trans hi.le)
  rw [sub_apply,Real.norm_eq_abs] at hm
  have hd:=(hq i z (Z26 _ _) y hy).trans
    (Z0 (square_rad z y) (by linarith))
  rw [Real.norm_eq_abs] at hd
  linarith [(abs_le.mp hd).1,(abs_le.mp hm).1,hlin y]
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Wall
variable {D h:ℝ} {ι:Type} {m:ℕ} {t:ι→ Strip D h}
  {U:Ultrafilter ι} {w:ι→ℂ} {z:Plane} {r:ι→ℝ}
def Strip.rim (t:Strip D h) (p:Plane × ℂ):=fence (t.ψ p 1)
def Strip.roof (t:Strip D h) (z:Plane) (v:ℂ) := |z.1| + t.rim (z,v)
lemma Family.rim (b:Family m t):Budget 2 (fun i↦(t i).rim) :=
  (b.direct.reduce (by have:=b.degree; omega:2≤16*m)).post
    (fence_reg.comp (contDiff_apply ℝ ℂ (1:Fin 2)))
lemma Strip.tangent (t:Strip D h) (hz : |z.1| ≤ 4/3) (w:ℂ) :
    |Z3 ℝ (fun y↦t.rim (y,w)) z (1,0)| ≤ 1/2:=by
  obtain ⟨ε,L,he,hk,hg,hL,hl⟩:=t.calm
  let f:=fun y↦t.rim (y,w)
  have hf:Differentiable ℝ f :=
    (fence_reg.comp (((contDiff_apply ℝ ℂ (1:Fin 2)).comp
      (t.sys.chart_reg t.o)).comp (contDiff_id.prodMk Z12))).differentiable (by simp)
  have hd:Z35 (fun s:ℝ↦(s,z.2)) (1,0) z.1 :=
    (hasDerivAt_id' z.1).prodMk (hasDerivAt_const _ _)
  rw [← Real.norm_eq_abs]
  apply ((hf z).hasFDerivAt.comp_hasDerivAt (f:=fun s:ℝ↦(s,z.2)) z.1 hd).le_of_lip'
    (by norm_num)
  filter_upwards [((continuous_abs.tendsto z.1).eventually_le_const
    (show |z.1| < 3/2 by linarith))] with s hs
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  refine (hg _ _).trans ?_
  have ha:=t.sys.advance hk (x:=s) (t:=z.1) hs (by linarith) z.2 t.o w
  exact (Z0 ha (by linarith:0≤ L)).trans
    (by rw [← Z14]; exact Z1 hl (abs_nonneg _))
def Outside (G:Filter ι) (t:ι→ Strip D h) (p:ι→ Plane→ Plane)
    (w:ι→ℂ) (r:ι→ℝ) (z l:Plane) (c:ℝ):Prop :=
  ∀ P:ℝ,0< P→∀ δ:ℝ,0<δ→∃ η:ℝ,0<η ∧
    ∀ᶠ i in G,∀ y:Plane,‖y-z‖≤1→ c* rad z y+δ/2≤ lin l z y →
      ∀ v∈ Z13 (w i) (P*r i),1+η≤(t i).roof (p i y) v
lemma Family.exterior (b:Family m t) (hz : |z.1| ≤ 4/3) (hw:∀ i,‖w i‖≤3)
    (hr:Z11 r (U:Filter ι) (𝓝 0))
    (he:∀ ε:ℝ,0<ε→∀ᶠ i in (U:Filter ι),1-ε≤(t i).roof z (w i)) :
    ∃ (l:Plane) (c:ℝ),1/4≤ l.1^2+l.2^2∧0≤ c ∧
      Outside (U:Filter ι) t (fun _ y↦y) w r z l c:=by
  obtain ⟨l,c,hl,hc,ht⟩:=tilt (b.rim.comp (Budget.ident.pair (Budget.const hw))) U z
    (Eventually.of_forall fun i↦(t i).tangent hz (w i))
  obtain ⟨L,hL,hb⟩:=(b.rim.reduce (by decide:1≤2)).lip
    (R:=‖z‖+5) (by linarith [Z8 z])
  refine ⟨l,c,hl,hc,fun P hP δ hδ↦⟨δ/8,by positivity,?_⟩⟩
  have h₀:Z11 (fun i↦P*r i) (U:Filter ι) (𝓝 0):=by
    simpa using hr.const_mul P
  have h₁:Z11 (fun i↦L*(P*r i)) (U:Filter ι) (𝓝 0):=by
    simpa using h₀.const_mul L
  filter_upwards [he (δ/8) (by positivity),ht (δ/8) (by positivity),
    h₀.eventually_le_const Z25,h₁.eventually_le_const (by positivity:0<δ/8)]
    with i hi hj hpr hp
  intro y hy he' v hv
  have hy':=(Z18 y z).trans (show ‖y-z‖+‖z‖≤‖z‖+5 by linarith)
  rw [Z17] at hv
  have hv':‖v‖≤‖z‖+5:=by
    rw [Z5] at hv
    linarith [Z18 v (w i),hw i,Z8 z]
  have hs:=hb i (y,v) (by rw [Prod.norm_def]; exact max_le hy' hv') (y,w i)
    (by rw [Prod.norm_def]; exact max_le hy' (by linarith [hw i,Z8 z]))
  rw [Real.dist_eq,Prod.dist_eq,dist_self,max_eq_right dist_nonneg] at hs
  have hk:=(abs_le.mp (hs.trans ((Z0 hv
    (show 0≤ L by linarith)).trans hp))).1
  unfold Strip.roof at hi ⊢
  linarith [hj y hy]
lemma Family.exterior_scaled {G:Filter ι} {a:ι→ℝ} {b₀:ι→ Plane} {η:ℝ}
    (b:Family m t) (hw:∀ i,‖w i‖≤3) (hr:Z11 r G (𝓝 0))
    (ha:Z11 a G (𝓝 0)) (hz:∀ i,‖b₀ i‖≤10) (hη:0<η)
    (he:∀ᶠ i in G,1+η≤(t i).roof (b₀ i) (w i)) :
    Outside G t (fun i y↦b₀ i+ a i• y) w r 0 (1,0) 1:=by
  obtain ⟨L,hL,hb⟩:=(b.rim.reduce (by decide:1≤2)).lip (R:=12) (by norm_num)
  intro P hP δ hδ
  have h₀:Z11 (fun i↦‖a i‖+ P*r i) G (𝓝 0):=by
    simpa using ha.norm.add (hr.const_mul P)
  have h₁:Z11 (fun i↦(L+1)*(‖a i‖+ P*r i)) G (𝓝 0):=by
    simpa using h₀.const_mul (L+1)
  refine ⟨η/2,half_pos hη,?_⟩
  filter_upwards [he,h₀.eventually_le_const Z25,
    h₁.eventually_le_const (half_pos hη)] with i hi hh hp
  intro y hy _ v hv
  rw [sub_zero] at hy
  rw [Z17] at hv
  have hs:=(Z36 (a i) y).le.trans (Z9 (Z8 _) hy)
  have hv':=dist_nonneg.trans hv
  have hd:dist (b₀ i+ a i• y,v) (b₀ i,w i)≤‖a i‖+ P*r i:=by
    rw [Prod.dist_eq,Z5,add_sub_cancel_left]
    exact max_le (by linarith) (by linarith [Z8 (a i)])
  have hm:‖(b₀ i,w i)‖≤10:=by
    rw [Prod.norm_def]; exact max_le (hz i) ((hw i).trans (by norm_num))
  have hm':‖(b₀ i+a i• y,v)‖≤12:=by
    rw [Z5] at hd
    linarith [Z18 (b₀ i+a i• y,v) (b₀ i,w i)]
  have hx:=(hb i _ hm' _ (hm.trans (by norm_num))).trans
    (Z0 hd (by linarith))
  rw [Real.dist_eq] at hx
  have hg:=(norm_fst_le (a i• y)).trans hs
  rw [Real.norm_eq_abs] at hg
  have hg':=abs_sub_abs_le_abs_sub (b₀ i).1 (b₀ i+ a i• y).1
  rw [Prod.fst_add,sub_add_cancel_left,abs_neg] at hg'
  unfold Strip.roof at hi ⊢
  rw [Prod.fst_add]
  linarith [(abs_le.mp hx).1]
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Wall
variable {D h:ℝ} {ι:Type} {m:ℕ} {t:ι→ Strip D h}
  {G:Filter ι} {w:ι→ℂ} {z l:Plane} {r a:ι→ℝ} {c η:ℝ}
def Zone (z:Plane) := |z.1| ≤ 4/3 ∧ |z.2| ≤ 10
def Strip.place (t:Strip D h) (z:Plane) (hz:Zone z):Strip D h :=
  {t with z:=z,x:=hz.1,y:=hz.2}
lemma Family.ranges (b:Family m t) :
    ∃ K C:ℝ,1≤ K∧1≤ C ∧
      ∀ i z (hz:Zone z),LocalBounds ((t i).place z hz) m K C:=by
  let f:ι × {z:Plane // Zone z}→ Strip D h:=fun p↦(t p.1).place p.2.1 p.2.2
  have hf:Family m f:=⟨b.degree,b.field.along Prod.fst,b.weight.along Prod.fst,
    b.inv.along Prod.fst⟩
  obtain ⟨K,C,hK,hC,hb⟩:=hf.local_bounds
  exact ⟨K,C,hK,hC,fun i z hz↦hb (i,⟨z,hz⟩)⟩
lemma Strip.root_floor (t:Strip D h) (v:ℂ) :
    under D h* skin (t.ψ (t.z,v))/2≤ t.root v:=by
  let p:=t.ψ (t.z,v)
  have hh:=(radius_band t.dim t.amp (by decide:0<1) (t.cover p) (t.close p)
    (by linarith [t.height_here v] : |height (t.ψ (t.z,v) 0)| ≤ 3/2)).1
  rw [pow_one,unitStep,shape,Skin.scale,Nat.cast_one,one_mul,one_mul,← mul_div_assoc] at hh
  exact hh
lemma Strip.root_out (t:Strip D h) (v:ℂ) (he:1+η≤ t.roof t.z v) :
    under D h* expNegInvGlue η/2≤ t.root v:=by
  refine le_trans ?_ (t.root_floor v)
  have hu:=under_pos t.dim t.amp
  apply div_le_div_of_nonneg_right _ (by norm_num:(0:ℝ)≤2)
  apply Z0 _ hu.le
  unfold skin Skin.level
  rw [t.height_at (by linarith [t.x] : |t.z.1| ≤ 3/2)]
  unfold roof rim at he
  rcases le_total 0 t.z.1 with hx|hx
  · rw [Z20 hx] at he
    exact le_add_of_le_of_nonneg (expNegInvGlue.monotone (by linarith)) (expNegInvGlue.nonneg _)
  rw [abs_of_nonpos hx] at he
  exact le_add_of_nonneg_of_le (expNegInvGlue.nonneg _) (expNegInvGlue.monotone (by linarith))
lemma Outside.lower [G.NeBot] {p:ι→ Plane→ Plane}
    (b:Outside G t p w r z l c) (ha:∀ᶠ i in G,0≤ a i)
    (hr:Z11 (fun i↦a i/ r i) G atTop) {P δ:ℝ} (hP:0< P) (hδ:0<δ) :
    ∃ lo:ι→ℝ,Z11 (fun i↦lo i/ r i) G atTop ∧
      ∀ᶠ i in G,∀ y:Plane,‖y-z‖≤1→∀ hy:Zone (p i y),
        ∀ v∈ Z13 (w i) (P*r i),
          requireRoot l z y c δ (lo i)≤ a i*((t i).place (p i y) hy).root v:=by
  obtain ⟨η,hη,he⟩:=b P hP δ hδ
  obtain ⟨i,_⟩:=ha.exists
  let B:=under D h* expNegInvGlue η/2
  have hb:0< B:=half_pos (mul_pos (under_pos (t i).dim (t i).amp)
    (expNegInvGlue.pos_of_pos hη))
  refine ⟨fun i↦a i* B,?_,?_⟩
  · simp_rw [mul_div_right_comm]
    exact hr.atTop_mul_const hb
  filter_upwards [he,ha] with i hi hi'
  intro y hy hy' v hv
  let q:=(t i).place (p i y) hy'
  rw [requireRoot]
  split
  · next h =>
      exact Z0 (q.root_out v (hi y hy h v hv)) hi'
  · exact Z31 hi' ((div_nonneg
      (Z31 (under_pos q.dim q.amp).le (skin_pos _)) (by norm_num:(0:ℝ)≤2)).trans
        (q.root_floor v))
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Wall
variable {D h:ℝ} {ι N:Type} [Fintype N] {m:ℕ} {t:ι→ Strip D h}
  {G:Filter ι} {w:ι→ℂ} {z l:Plane} {r a:ι→ℝ} {b y₀:ι→ Plane}
  {c U τ C M:ℝ} {j:ℕ} {q:ℕ→ℝ} {d₁:ι→ N→ℂ} {f:ι→ Cn 2→ℝ}
def Strip.pull (t:Strip D h) (f:Cn 2→ℝ) (a:ℝ) (b:Plane) :=
  zoom a b (scan t.X t.G t.o f)
def Strip.force (t:Strip D h) (f:Cn 2→ℝ) (y:Plane) :=
  scan t.X t.G t.o (source t.u f t.d) y
structure Input (G:Filter ι) (t:ι→ Strip D h) (f:ι→ Cn 2→ℝ)
    (a:ι→ℝ) (b:ι→ Plane) (r:ι→ℝ) (w:ι→ℂ) (d₁:ι→ N→ℂ)
    (z:Plane) (U M C τ:ℝ) (j:ℕ) (q:ℕ→ℝ):Prop where
  scale:Z11 r G (𝓝[>] 0)
  wide:Z11 (fun i↦a i/ r i) G atTop
  zooms:∀ᶠ i in G,a i∈ Icc 0 1
  reg:∀ᶠ i in G,Z4 ℝ ∞ (f i)
  steps:∀ i k,‖d₁ i k‖≤1
  charts:∀ P:ℝ,0< P→∃ K₀:ℝ,0≤ K₀∧∀ᶠ i in G,
    ‖w i‖+ P*r i≤3∧∃ R Λ:ℝ,(1≤ R∧1≤Λ∧ R*(Λ*r i)≤1) ∧
      ∀ y,‖y-z‖≤ U→ Zone (b i+ a i• y) ∧
        Osc ((t i).pull (f i) (a i) (b i) y) (Z13 (w i) (P*r i)) j (r i) R τ K₀ q ∧
        ∀ v∈ Z13 (w i) (P*r i),
          |mix (Finset.univ.toList.map (fun k↦r i• d₁ i k))
            ((t i).pull (f i) (a i) (b i) y) v| ≤ M/4 ∧
          ∀ k:ℕ,k≤2^Fintype.card N →
            Z6 ℝ k ((t i).force (f i) (b i+ a i• y)) v ∧
            ‖Z10 ℝ k ((t i).force (f i) (b i+ a i• y)) v‖≤ C*R^τ*Λ^k
lemma Input.tube [G.NeBot] (e:Input G t f a b r w d₁ z U M C τ j q)
    (hb:Family m t) (hn:2^Fintype.card N≤ m) (hτ:τ≤ Fintype.card N)
    (hC:0≤ C) (hU:U≤1) (hl:1/4≤ l.1^2+l.2^2) (hy:Z11 y₀ G (𝓝 z))
    (he:Outside G t (fun i y↦b i+ a i• y) w r z l c) :
    ∃ K:ℝ,Tube G (fun i↦(t i).pull (f i) (a i) (b i)) r y₀ w d₁ z l U M C K c τ j q:=by
  obtain ⟨K,B,hK,_,hk⟩:=hb.ranges
  refine ⟨K,e.scale,hy,hK,hC,hl,hτ,e.steps,?_⟩
  intro P hP δ hδ
  obtain ⟨lo,hL,hh⟩:=he.lower (e.zooms.mono fun _ hi↦hi.1) e.wide hP hδ
  obtain ⟨K₀,hK₀,hc⟩:=e.charts P hP
  refine ⟨levy m B,K*(2*P),K₀,lo,levy_pos _ _,Z31 (by linarith) (by positivity),hK₀,hL,?_⟩
  filter_upwards [hh,hc,e.zooms,e.reg] with i hi hi' ha hf
  obtain ⟨hw,R,Λ,hs,hg⟩:=hi'
  refine ⟨R,Λ,hs,?_,fun y hy↦(hg y hy).2.1,fun y hy v hv↦((hg y hy).2.2 v hv).1⟩
  intro y hy
  have hz:=(hg y hy).1
  exact (hk i _ hz).equation hn ha.1 ha.2 rfl hf hw (hi y (hy.trans hU) hz)
    (fun v hv↦((hg y hy).2.2 v hv).2)
end
end Circuit
namespace Wedge
open Real
variable {ι:Type*} {G:Filter ι} {u:ι→ Sheet} {p q H ε C r:ℝ} {z:ℝ × ℝ}
def clip (p q:ℝ) (y:ℝ):=max p (min y q)
def held (p q:ℝ) (u:ι→ Sheet) (i:ι) (x y:ℝ):=u i x (clip p q y)
lemma clip_eq (h:z.2∈ Icc p q):clip p q z.2= z.2 :=
  by rw [clip,min_eq_left h.2,max_eq_right h.1]
lemma clip_map (G:Filter ι) (p q:ℝ) (z:ℝ × ℝ) :
    Z11 (fun w:ι × (ℝ × ℝ)↦(w.1,w.2.1,clip p q w.2.2)) (G ×ˢ 𝓝 z)
      (G ×ˢ 𝓝 (z.1,clip p q z.2)):=by
  have hc:Continuous fun z:ℝ × ℝ↦(z.1,clip p q z.2):=by unfold clip; fun_prop
  exact tendsto_fst.prodMk ((hc.tendsto z).comp tendsto_snd)
lemma Core.held (h:Core G u z) (hz:z.2∈ Ioo p q):Core G (held p q u) z:=by
  refine ⟨h.1,fun δ hδ ↦ ?_⟩
  have hs:Z11 (fun w:ι × (ℝ × ℝ)↦w.2.2) (G ×ˢ 𝓝 z) (𝓝 z.2) :=
    (tendsto_snd:Z11 Prod.snd (G ×ˢ 𝓝 z) (𝓝 z)).snd_nhds
  filter_upwards [h.2 δ hδ,hs.eventually (isOpen_Ioo.mem_nhds hz)] with w hw hw'
  have ha:Slice (u w.1) w.2.1 w.2.2 (residual (u w.1) w.2.1 w.2.2) :=
    ⟨hw.fst,hw.snd,rfl⟩
  apply ha.regular hw.small
  have hh:=(continuous_snd.tendsto w.2).eventually (isOpen_Ioo.mem_nhds hw')
  filter_upwards [hh] with a h
  show u w.1 a.1 a.2= u w.1 a.1 (clip p q a.2)
  rw [clip_eq (z:=a) (Ioo_subset_Icc_self h)]
lemma Film.held (h:Film G u p q (fun _ b↦b=0)) (hp:p≤0) (hq:0≤ q)
    (hl : -H≤ p→∀ x∈ Icc (-1) 1,Edge G u (x,p) 0)
    (hr:q≤ H→∀ x∈ Icc (-1) 1,Edge G u (x,q) 0) :
    Film G (held p q u) (-H) H (fun _ b↦b=0):=by
  have hi (y:ℝ):clip p q y∈ Icc p q :=
    ⟨Z24 _ _,max_le (hp.trans hq) (min_le_right _ _)⟩
  constructor
  · filter_upwards [h.cont] with i hu
    have hc:Continuous fun z:ℝ × ℝ↦(z.1,clip p q z.2):=by unfold clip; fun_prop
    exact hu.comp hc.continuousOn (fun a ha↦⟨ha.1,hi _⟩)
  intro a ha
  have hb:Core G u a∧ a.2∈ Ioo p q∨ Edge G u (a.1,clip p q a.2) 0:=by
    rcases le_or_gt a.2 p with hh|hh
    · right
      rw [clip,max_eq_left ((min_le_left _ _).trans hh)]
      exact hl (ha.2.1.trans hh) _ ha.1
    rcases le_or_gt q a.2 with hj|hj
    · right
      rw [clip,min_eq_right hj,max_eq_right (hp.trans hq)]
      exact hr (hj.trans ha.2.2) _ ha.1
    rcases h.point a ⟨ha.1,hh.le,hj.le⟩ with hc|⟨_,he,rfl⟩
    · exact Or.inl ⟨hc,hh,hj⟩
    right
    rw [clip_eq (z:=a) ⟨hh.le,hj.le⟩]
    exact he
  rcases hb with ⟨hc,hj⟩|he
  · exact Or.inl (hc.held hj)
  exact Or.inr ⟨0,he.comp (clip_map G p q a),rfl⟩
lemma CapAt.held (hp:p≤0) (hq:0≤ q) (hC:0≤ C) (hr:0≤ r)
    (ha : |z.2| = H) (h:CapAt G u (z.1,clip p q z.2) (C*exp (r*|clip p q z.2|))) :
    CapAt G (held p q u) z (C*exp (r*H)):=by
  have hh : |clip p q z.2| ≤ H:=by
    rw [← ha,abs_le,clip]
    exact ⟨le_max_of_le_right (le_min (neg_abs_le _) (by linarith [abs_nonneg z.2])),
      max_le (hp.trans (abs_nonneg _)) ((min_le_left _ _).trans (le_abs_self _))⟩
  intro δ hδ
  filter_upwards [(clip_map G p q z).eventually (h δ hδ)] with w hw
  exact hw.trans (by gcongr)
lemma Peak.held (h:Peak G u ε) (hp:p≤0) (hq:0≤ q):Peak G (held p q u) ε:=by
  simpa only [Peak,Wedge.held,clip,min_eq_left hq,max_eq_right hp] using h
lemma held_test (h:Film G u p q (fun _ b↦b=0)) (hp:p≤0) (hq:0≤ q)
    (hl : -H≤ p→∀ x∈ Icc (-1) 1,Edge G u (x,p) 0)
    (ht:q≤ H→∀ x∈ Icc (-1) 1,Edge G u (x,q) 0)
    (hC:0≤ C) (hr:0≤ r) (hb:∀ z∈ rect p q,CapAt G u z (C*exp (r*|z.2|)))
    (hh:∀ v:ι→ Sheet,Film G v (-H) H (fun _ b↦b=0) →
      (∀ x∈ Icc (-1) 1,∀ y,|y| = H→ CapAt G v (x,y) (C*exp (r*H))) →
      ¬ Peak G v ε) : ¬ Peak G u ε:=by
  intro he
  apply hh _ (h.held hp hq hl ht) _ (he.held hp hq)
  intro x hx y hy
  exact CapAt.held hp hq hC hr hy (hb (x,clip p q y)
    ⟨hx,Z24 _ _,max_le (hp.trans hq) (min_le_right _ _)⟩)
end Wedge
namespace Wedge
open Real
noncomputable section
def spin (d:Bool) (n:ℕ):ℝ:=if d then n*(2*π) else -(n*(2*π))
def endAt (θ:ℝ) (d:Bool) (n:ℕ):=spin d n-θ
lemma golden (θ:ℝ) (hθ : |θ| ≤ 4) {k:ℕ} (hk:1≤ k) :
    endAt θ false k < -1∧1< endAt θ true k:=by
  have hp:6< k*(2*π):=by
    have hn:(1:ℝ)≤ k:=by exact_mod_cast hk
    exact lt_of_lt_of_le (by linarith [pi_gt_three]) (Z22
      (show 0≤2*π by positivity) hn)
  simp only [endAt,spin,Bool.false_eq_true,if_true,if_false]
  constructor <;> linarith [(abs_le.mp hθ).1,(abs_le.mp hθ).2]
lemma nearest {x:ℝ} {n:ℕ} (hx:0≤ x) (hx':x≤ n*(2*π)) :
    ∃ k≤ n,|x- k*(2*π)| ≤ π:=by
  let t:=x/(2*π)+1/2
  have ht:0≤ t:=by unfold t; positivity
  have hn : ⌊t⌋₊ < n+1:=(Nat.floor_lt ht).mpr (by
    rw [Nat.cast_add,Nat.cast_one]
    unfold t
    linarith [(Z44 (show 0<2*π by positivity)).mpr hx'])
  refine ⟨⌊t⌋₊,by omega,abs_le.mpr ⟨?_,?_⟩⟩
  · have ha:(⌊t⌋₊ : ℝ)-1/2≤ x/(2*π):=by
      have hb:=Nat.floor_le ht
      change ↑⌊t⌋₊ ≤ x/(2*π)+1/2 at hb
      linarith
    linarith [(le_div_iff₀ (show 0<2*π by positivity)).mp ha]
  have ha:x/(2*π)≤(⌊t⌋₊ : ℝ)+1/2:=by
    have hb:=Nat.lt_floor_add_one t
    change x/(2*π)+1/2<↑⌊t⌋₊ + 1 at hb
    linarith
  linarith [(Z44 (show 0<2*π by positivity)).mp ha]
lemma locate {θ y:ℝ} {n:Bool→ℕ}
    (hy:y∈ Icc (endAt θ false (n false)) (endAt θ true (n true))) :
    ∃ d k,k≤ n d ∧ |θ+y-spin d k| ≤ π:=by
  simp only [endAt,spin,Bool.false_eq_true,if_true,if_false,mem_Icc] at hy
  rcases le_total 0 (θ+y) with h|h
  · obtain ⟨k,hk,hh⟩:=nearest h (n:=n true) (by linarith)
    exact ⟨true,k,hk,hh⟩
  obtain ⟨k,hk,hh⟩:=nearest (neg_nonneg.mpr h) (n:=n false) (by linarith)
  refine ⟨false,k,hk,?_⟩
  rw [spin,if_neg (by decide),← abs_neg,neg_sub]
  rwa [show -(θ+y)- k*(2*π) = -(k*(2*π))-(θ+y) by ring] at hh
lemma find_end (P:ℕ→ Prop) (h₀:P 0) (h₁:P 1) {N:ℕ} (hN:1≤ N) :
    ∃ n,1≤ n∧ n≤ N∧(∀ k≤ n,P k)∧(n= N ∨ ¬ P (n+1)):=by
  induction N,hN using Nat.le_induction with
  | base =>
    exact ⟨1,le_rfl,le_rfl,fun k hk↦by interval_cases k <;> assumption,Or.inl rfl⟩
  | succ j hj ih =>
    obtain ⟨n,hn,hn',hk,he⟩:=ih
    rcases he with he|he
    · subst n
      by_cases h:P (j+1)
      · exact ⟨j+1,by omega,le_rfl,fun k ha↦by
          rcases Nat.eq_or_lt_of_le ha with rfl|hb
          · exact h
          · exact hk k (by omega),Or.inl rfl⟩
      exact ⟨j,hj,by omega,hk,Or.inr h⟩
    exact ⟨n,hn,by omega,hk,Or.inr he⟩
structure Span (P:Bool→ℕ→ Prop) (θ H:ℝ) (n:Bool→ℕ):Prop where
  past:endAt θ false (n false) < -1
  future:1< endAt θ true (n true)
  active:∀ d k,k≤ n d→ P d k
  low : -H≤ endAt θ false (n false) → ¬ P false (n false+1)
  high:endAt θ true (n true)≤ H → ¬ P true (n true+1)
lemma span {P:Bool→ℕ→ Prop} {θ:ℝ} (hθ : |θ| ≤ 4)
    (h₀:∀ d,P d 0) (h₁:∀ d,P d 1) (H:ℝ):∃ n,Span P θ H n:=by
  obtain ⟨k,hk⟩:=exists_nat_gt (|H|+4)
  have hk':1≤ k:=by
    by_contra! h
    rw [show k=0 by omega,Nat.cast_zero] at hk
    linarith [abs_nonneg H]
  choose n hn _h he ht using fun d↦find_end (P d) (h₀ d) (h₁ d) hk'
  refine ⟨n,(golden _ hθ (hn false)).1,(golden _ hθ (hn true)).2,he,?_,?_⟩ <;>
    intro hb <;> simp only [endAt,spin,Bool.false_eq_true,if_true,if_false] at hb
  · apply (ht false).resolve_left
    intro ha
    rw [ha] at hb
    linarith [(abs_le.mp hθ).1,le_abs_self H,Z0 pi_gt_three.le
      (Nat.cast_nonneg (α:=ℝ) k)]
  apply (ht true).resolve_left
  intro ha
  rw [ha] at hb
  linarith [(abs_le.mp hθ).2,le_abs_self H,Z0 pi_gt_three.le
    (Nat.cast_nonneg (α:=ℝ) k)]
end
end Wedge
namespace Wedge
open Real
noncomputable section
variable {ι:Type*} {G:Filter ι} {u:ι→ Sheet} {P:Bool→ℕ→ Prop}
  {θ ε C r:ℝ} {Q:ℝ × ℝ→ℝ→ Prop} {B:ℝ→ℝ} {n:Bool→ℕ}
def Stop (G:Filter ι) (u:ι→ Sheet) (P:Bool→ℕ→ Prop) (θ:ℝ) :=
  ∀ d k,P d k → ¬ P d (k+1)→∀ x∈ Icc (-1) 1,Edge G u (x,endAt θ d k) 0
def Shown (P:Bool→ℕ→ Prop) (θ:ℝ) (y:ℝ) :=
  ∃ d k,P d k ∧ |θ+y-spin d k| ≤ π
structure Reel (G:Filter ι) (u:ι→ Sheet) (P:Bool→ℕ→ Prop) (θ:ℝ)
    (Q:ℝ × ℝ→ℝ→ Prop):Prop where
  cont:∀ᶠ i in G,Continuous (surface (u i))
  view:∀ x∈ Icc (-1) 1,∀ y,Shown P θ y →
    Core G u (x,y)∨∃ b,Edge G u (x,y) b∧ Q (x,y) b
def Ceiling (G:Filter ι) (u:ι→ Sheet) (P:Bool→ℕ→ Prop) (θ:ℝ) (B:ℝ→ℝ) :=
  ∀ x∈ Icc (-1) 1,∀ y,Shown P θ y→ CapAt G u (x,y) (B y)
lemma visible (hn:∀ d k,k≤ n d→ P d k) {y:ℝ}
    (hy:y∈ Icc (endAt θ false (n false)) (endAt θ true (n true))):Shown P θ y:=by
  obtain ⟨d,k,hk,hh⟩:=locate hy
  exact ⟨d,k,hn d k hk,hh⟩
lemma Reel.project (b:Reel G u P θ Q) {p q:ℝ}
    (hv:∀ y∈ Icc p q,Shown P θ y):Film G u p q Q:=by
  refine ⟨b.cont.mono fun _ hi↦hi.continuousOn,fun z hz ↦ ?_⟩
  exact b.view _ hz.1 _ (hv _ hz.2)
lemma Reel.sub (b:Reel G u P θ (fun _ t↦t=0))
    (hθ : |θ| ≤ 4) (h₀:∀ d,P d 0) (h₁:∀ d,P d 1) (hs:Stop G u P θ)
    (hc:Ceiling G u P θ (fun y↦C*exp (r*|y|)))
    (hε:0<ε) (hC:0≤ C) (hr:0≤ r) (hr':r<π/2) : ¬ Peak G u ε:=by
  obtain ⟨H,hh⟩:=(quiet (G:=G) hε hr hr' C).exists
  obtain ⟨n,hn⟩:=span hθ h₀ h₁ H
  have hf:=b.project fun _↦visible hn.active (θ:=θ)
  refine held_test hf (by linarith [hn.past]) (by linarith [hn.future])
    (fun h↦hs _ _ (hn.active false _ le_rfl) (hn.low h))
    (fun h↦hs _ _ (hn.active true _ le_rfl) (hn.high h)) hC hr ?_ hh
  exact fun z hz↦hc _ hz.1 _ (visible hn.active hz.2)
lemma shown_past (hθ : |θ| ≤ 4) (hp:∀ k,P false k) {k:ℕ}
    (hn:∀ j≤ k,P true j) (y:ℝ) (hy:y≤ endAt θ true k):Shown P θ y:=by
  obtain ⟨n,hs⟩:=span (P:=fun _ _↦True) hθ (by simp) (by simp) (-y)
  have hd:endAt θ false (n false)< y:=by
    by_contra! h
    exact hs.low (by linarith) trivial
  refine visible (n:=fun d↦if d then k else n false) ?_ ⟨hd.le,hy⟩
  rintro (_|_) j hj
  · exact hp _
  exact hn _ hj
lemma shown_all (hθ : |θ| ≤ 4) (hp:∀ k,P false k) (hf:∀ k,P true k)
    (y:ℝ):Shown P θ y:=by
  obtain ⟨n,hs⟩:=span (P:=fun _ _↦True) hθ (by simp) (by simp) y
  exact shown_past hθ hp (k:=n true) (fun j _↦hf j) y
    (le_of_not_ge fun h↦hs.high h trivial)
lemma exit_or (h₀:P true 0) (h₁:P true 1) :
    (∀ k,P true k)∨∃ k,1≤ k∧(∀ j≤ k,P true j) ∧ ¬ P true (k+1):=by
  by_cases h:∀ k,P true k
  · exact Or.inl h
  push Not at h
  obtain ⟨n,hn⟩:=h
  have hn':1≤ n:=Nat.one_le_iff_ne_zero.mpr (fun he↦hn (he ▸ h₀))
  obtain ⟨k,hk,_,he,hs⟩:=find_end (P true) h₀ h₁ hn'
  exact Or.inr ⟨k,hk,he,hs.resolve_left fun heq↦hn (heq ▸ he k le_rfl)⟩
lemma Reel.one (b:Reel G u P θ (fun _ t↦t=0))
    (hθ : |θ| ≤ 4) (hp:∀ k,P false k) (h₀:P true 0) (h₁:P true 1)
    (hf:(∀ k,P true k)→ Reel G u P θ Sides) (hs:Stop G u P θ)
    (hc:Ceiling G u P θ (fun y↦C*exp (r*y)))
    (hε:0<ε) (hC:0≤ C) (hr:π/2< r) (hr':r<1.05*(π/2)) : ¬ Peak G u ε:=by
  rcases exit_or h₀ h₁ with h|⟨k,hk,hh,he⟩
  · obtain ⟨H,hH⟩:=(complete_strip (G:=G) hε hC hr hr').exists
    exact hH _ ((hf h).project fun y _↦shown_all hθ hp h y)
      (fun z hz↦hc _ hz.1 _ (shown_all hθ hp h z.2))
  have hq:=(golden _ hθ hk).2
  obtain ⟨H,hH,hh'⟩:=((Z27 (0:ℝ)).and
    (escape (G:=G) hε (by linarith [pi_pos]:0< r) C _ (zero_le_one.trans hq.le))).exists
  exact hh' _ (b.project fun y hy↦shown_past hθ hp hh y hy.2)
    (fun x hx↦hc _ hx _ (shown_past hθ hp hh (-H) (by linarith))) (hs _ _ (hh k le_rfl) he)
lemma Reel.flare {d M:ℝ} [G.NeBot] (b:Reel G u P θ (Flare d M))
    (hθ : |θ| ≤ 4) (hp:∀ k,P false k) (h₀:P true 0) (h₁:P true 1)
    (hf : ¬ ∀ k,P true k) (hs:Stop G u P θ)
    (hc:∀ x∈ Icc (-1) 1,∀ y≤0,Shown P θ y→ CapAt G u (x,y) (C*exp (r*y)))
    (hd:0< d) (hd':d≤1) (hm:0< M) (hr:π/2< r):False:=by
  obtain ⟨k,hk,hh,he⟩:=(exit_or h₀ h₁).resolve_left hf
  have hq:=(golden _ hθ hk).2
  obtain ⟨H,hH⟩:=(no_flare (G:=G) hr hd hm C).exists
  exact hH _ (hd'.trans_lt hq) _ (b.project fun y hy↦shown_past hθ hp hh y hy.2)
    (fun z hz↦hc _ hz.1 _ hz.2.2
      (shown_past hθ hp hh z.2 (hz.2.2.trans (zero_le_one.trans hq.le))))
    (hs _ _ (hh k le_rfl) he)
end
end Wedge
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Wedge
variable {D h:ℝ} {t:Strip D h} {z p:Plane} {b:Bool} {k:ℕ}
def Strip.fly (t:Strip D h) (b:Bool) :=
  recenter (step t.G (spin b 1)) t.o
def Strip.image (t:Strip D h) (z p:Plane):=t.ψ (z,unite p)
lemma turn_one (b:Bool):exp (↑(spin b 1)*I)=1:=by
  cases b <;> simp [spin,ofReal_neg,neg_mul,exp_neg]
lemma Strip.wrap (t:Strip D h) (b:Bool) (k:ℕ) (z p:Plane) :
    t.image (z+(0,spin b k)) p= t.image z ((t.fly b)^[k] p):=by
  induction k generalizing p with
  | zero => simp [spin,show ((0:ℝ),(0:ℝ))=(0:Plane) from rfl]
  | succ k ih =>
    have he:spin b (k+1)= spin b k+ spin b 1:=by
      cases b <;> simp [spin] <;> ring
    rw [he,show ((0,spin b k+spin b 1):Plane)=(0,spin b k)+(0,spin b 1) by
      simp [Prod.mk_add_mk],← add_assoc,Function.iterate_succ_apply,← ih]
    unfold image ψ fly
    rw [t.sys.seam _ _ _ (turn_one b),split_unite]
structure Clear (t:Strip D h):Prop where
  origin:‖t.o‖≤1/1000
  still:∀ p,‖t.K p‖≤1/1000000
lemma unite_room (hp:‖p‖≤206/100):‖unite p‖≤59/20:=by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hp
  have he:‖unite p‖^2= p.1*p.1+p.2*p.2:=by
    rw [← normSq_eq_norm_sq,normSq_apply]
    simp [unite_formula]
  nlinarith [(sq_le_sq.mpr (hp.1.trans (le_abs_self _))),
    (sq_le_sq.mpr (hp.2.trans (le_abs_self _)))]
lemma Clear.move (a:Clear t) (hz:Zone z) (p:Plane) :
    ‖t.image z p 1- unite p‖≤3/1000:=by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (unite p+ unite t.o) _).trans ?_
  rw [add_sub_cancel_left]
  have hs:‖t.image z p 1-(unite p+ unite t.o)‖≤420*(1/1000000) :=
    t.sys.walk a.still (show |z.1| ≤ 3/2 by linarith [hz.1]) hz.2 t.o _
  linarith [a.origin,unite.le_of_opNorm_le unite_le t.o]
lemma Clear.shift (a:Clear t) (hz:Zone z) (p:Plane) :
    ‖wPart (t.image z p)- p‖≤3/1000:=by
  have he:=splitC.le_of_opNorm_le splitC_le (t.image z p 1- unite p)
  rw [map_sub,split_unite,one_mul] at he
  exact he.trans (a.move hz p)
lemma Clear.step (a:Clear t) (b:Bool) (p:Plane) :
    ‖t.fly b p- p‖≤3/1000:=by
  have he : |spin b 1| ≤ 10:=by
    cases b <;> simp only [spin,Bool.false_eq_true,if_false,if_true,Nat.cast_one,one_mul,
      abs_neg,abs_le] <;> constructor <;> linarith [Real.pi_lt_four,Real.pi_pos]
  have hu (w:Plane):wPart (t.image 0 w)= w+t.o:=by
    change wPart (t.X (0,t.G (0,plant t.o (unite w))))= _
    rw [t.sys.radial.zero,t.sys.angle.zero,plant_start,wPart_start,split_unite]
  have hr:=t.sys.walk a.still (show |(0:ℝ)| ≤ 3/2 by norm_num)
    he t.o (unite p)
  have hh:‖t.image (0+(0,spin b 1)) p 1-(unite p+ unite t.o)‖≤420*(1/1000000):=by
    rw [zero_add]; exact hr
  rw [t.wrap,Function.iterate_one] at hh
  have hv:=splitC.le_of_opNorm_le splitC_le
    (t.image 0 (t.fly b p) 1-(unite p+ unite t.o))
  rw [map_sub,map_add,split_unite,split_unite,one_mul] at hv
  change ‖wPart (t.image 0 (t.fly b p))- _‖≤ _ at hv
  rw [hu,add_sub_add_right_eq_sub] at hv
  exact hv.trans (hh.trans (by norm_num))
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Wedge
variable {D h:ℝ} {t:Strip D h} {z p:Plane} {b:Bool} {k:ℕ}
/-- The edge distance uses the point in the image,so is unchanged under gluing. -/
def Strip.depth (t:Strip D h) (z p:Plane):ℝ :=
  min 1 (min (10*(6/5-|z.1|)) (100*(205/100-‖wPart (t.image z p)‖)))
def Strip.test (t:Strip D h) (z p:Plane):Prop :=
  |z.2| ≤ 4∧0< t.depth z p
lemma Strip.depth_seam (t:Strip D h) (b:Bool) (k:ℕ) (z p:Plane) :
    t.depth (z+(0,spin b k)) p= t.depth z ((t.fly b)^[k] p):=by
  simp only [depth,t.wrap,Prod.fst_add,add_zero]
lemma Strip.depth_le (t:Strip D h) (z p:Plane):t.depth z p≤1:=min_le_left _ _
lemma Strip.test.zone (a:t.test z p):Zone z:=by
  have hx:=a.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  exact ⟨by linarith,by linarith [a.1]⟩
lemma Clear.test_in (a:Clear t) (ht:t.test z p):‖p‖≤206/100:=by
  have ht':=ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hs:=a.shift ht.zone p
  rw [norm_sub_rev] at hs
  exact (Z18 p (wPart (t.image z p))).trans (by linarith)
lemma Clear.depth_one (a:Clear t) (hz:Zone z) (hx : |z.1| ≤ 11/10) (hp:‖p‖≤203/100) :
    t.depth z p=1:=by
  rw [Strip.depth,min_eq_left]
  refine le_min (by linarith) ?_
  linarith [Z18 (wPart (t.image z p)) p,a.shift hz p]
lemma Clear.high (a:Clear t) (hz:Zone z) (hp:201/100≤‖p‖) :
    3≤ t.roof z (unite p):=by
  have hs:=a.shift hz p
  rw [norm_sub_rev] at hs
  have hw:2≤‖t.image z p 1‖:=by
    have hu:‖wPart (t.image z p)‖≤1*‖t.image z p 1‖ :=
      splitC.le_of_opNorm_le splitC_le _
    linarith [Z18 p (wPart (t.image z p))]
  unfold Strip.image at hw
  rw [Strip.roof,Strip.rim,fence_outer hw]
  exact Z41 (abs_nonneg _)
lemma Clear.low (a:Clear t) (hz:Zone z) (hp:‖p‖≤1/4) :
    t.roof z (unite p) = |z.1| := by
  have hw:‖t.image z p 1‖≤1 :=
    (Z18 _ (unite p)).trans (by
      linarith [a.move hz p,unite.le_of_opNorm_le unite_le p])
  unfold Strip.image at hw
  rw [Strip.roof,Strip.rim,fence_zero hw,add_zero]
lemma Clear.middle (a:Clear t) (hz:Zone z) (hr:t.roof z (unite p)≤11/10) :
    ‖p‖≤201/100∧ t.depth z p=1:=by
  have hp:‖p‖≤201/100:=le_of_not_gt fun hn↦by linarith [a.high hz hn.le]
  refine ⟨hp,a.depth_one hz ?_ (by linarith)⟩
  exact (Z32 (fence_pos (t.image z p 1))).trans hr
lemma Clear.active (a:Clear t) (hz:Zone z) (hr:t.roof z (unite p)≤11/10)
    (b:Bool):Segment (t.fly b) (202/100) p 1:=by
  have hp:=(a.middle hz hr).1
  intro i hi
  interval_cases i
  · simpa only [Function.iterate_zero_apply] using hp.trans (by norm_num:(201:ℝ)/100≤202/100)
  rw [Function.iterate_one]
  exact (Z18 (t.fly b p) p).trans (by linarith [a.step b p])
lemma Clear.depart (a:Clear t) (hs:Segment (t.fly b) (202/100) p k)
    (hn : ¬ Segment (t.fly b) (202/100) p (k+1)) (hz:Zone z) :
    3≤ t.roof z (unite ((t.fly b)^[k] p)):=by
  apply a.high hz
  by_contra! he
  apply hn
  intro i hi
  rcases Nat.lt_or_eq_of_le hi with hl|rfl
  · exact hs i (by omega)
  rw [Function.iterate_succ_apply']
  exact (Z18 _ ((t.fly b)^[k] p)).trans (by linarith [a.step b ((t.fly b)^[k] p)])
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Wedge
variable {D h:ℝ} {ι:Type} {m:ℕ} {t:ι→ Strip D h}
lemma Strip.fly_eq (t:Strip D h) (b:Bool) (k:ℕ) (p:Plane) :
    (t.fly b)^[k] p= wPart (t.image (0+(0,spin b k)) p)- t.o:=by
  rw [t.wrap]
  change _= wPart (t.X (0,t.G (0,plant _ _)))- _
  rw [t.sys.radial.zero,t.sys.angle.zero,plant_start,wPart_start,split_unite,add_sub_cancel_right]
lemma Family.image (a:Family m t) :
    Budget (16*m) (fun i (x:Plane × Plane)↦(t i).image x.1 x.2) :=
  a.direct.comp (Budget.fixed (contDiff_fst.prodMk (unite.contDiff.comp contDiff_snd)))
lemma Family.fly (a:Family m t) (b:Bool) (k:ℕ) :
    Budget (16*m) (fun i↦((t i).fly b)^[k]):=by
  let z:Plane:=0+(0,spin b k)
  have hj:=(a.image.freeze (c:=fun _↦z) (A:=‖z‖) (fun _↦le_rfl)).post wPart.contDiff
  have ho:=Budget.const (n:=16*m) (X:=Plane) (fun i↦(t i).fixed)
  simp_rw [show ∀ i,((t i).fly b)^[k]= fun p↦wPart ((t i).image z p)-(t i).o from
    fun i↦funext ((t i).fly_eq b k)]
  exact (hj.pair ho).post (contDiff_fst.sub contDiff_snd)
lemma Family.depth_lip (a:Family m t) :
    ∃ L:ℝ,1≤ L∧∀ i (z p y q:Plane),‖(z,p)‖≤12→‖(y,q)‖≤12 →
    |(t i).depth z p-(t i).depth y q| ≤ L* dist (z,p) (y,q):=by
  obtain ⟨L,hL,hl⟩:=((a.image.post wPart.contDiff).reduce
    (by have:=a.degree; omega:1≤16*m)).lip (by norm_num:(1:ℝ)≤12)
  refine ⟨100*L,by linarith,fun i z p y q hx hy ↦ ?_⟩
  have hd:=dist_nonneg (x:=(z,p)) (y:=(y,q))
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_
    ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)))
  · rw [sub_self,abs_zero]; positivity
  · have he:abs (|z.1|-|y.1|)≤ dist (z,p) (y,q):=by
      rw [Z5]
      exact (abs_abs_sub_abs_le_abs_sub _ _).trans
        ((Real.norm_eq_abs _).ge.trans ((norm_fst_le (z-y)).trans (norm_fst_le ((z,p)-(y,q)))))
    rw [← mul_sub,sub_sub_sub_cancel_left,abs_mul,abs_sub_comm,Z23 (by norm_num:(0:ℝ)<10)]
    exact mul_le_mul (by linarith) he (abs_nonneg _) (by positivity)
  have hv:=hl i (z,p) hx (y,q) hy
  rw [Z5] at hv
  rw [← mul_sub,sub_sub_sub_cancel_left,abs_mul,abs_sub_comm,Z23 (by norm_num:(0:ℝ)<100),
    Z14]
  exact Z0 ((abs_norm_sub_norm_le _ _).trans hv) (by norm_num)
end
end Circuit
namespace Saddle
noncomputable section
open Real
def RateBand (h c:ℝ):=c∈ Icc (log (1+0.9*h)) (1/8)
def orders (h:ℝ) := ⌊π^2/ log (1+0.9*h)⌋₊ + 3
lemma rate_band {D:Bundle} {u:Plane→ℝ} {h R K:ℝ}
    (a:LinearData D R h K) (hr:0≤ R) (hu : |u 0| ≤ 1/4) :
    RateBand h (rate D u 0):=by
  obtain ⟨hl,hb⟩:=a.scale (p:=0) (by simpa) hu
  have hp:0<1+0.9*h:=by linarith [a.step]
  exact ⟨log_le_log hp hl,(log_le_sub_one_of_pos (hp.trans_le hl)).trans
    (by linarith [a.small])⟩
structure Tempo (h c s β:ℝ) (n j:ℕ) (γ:ℝ):Prop where
  bands:Weights.Bands s n j γ
  bound:n≤ orders h
  pos:0<β
  speed:c=β*(2*π)
  base:s*β=π/2
lemma tempo {ι:Type} {h:ℝ} (hh:0< h) (U:Ultrafilter ι)
    {f:ι→ℝ} (hf:∀ᶠ i in (U:Filter ι),RateBand h (f i)) :
    ∃ c s β n j γ,Z11 f U (𝓝 c)∧ Tempo h c s β n j γ:=by
  obtain ⟨c,hc,ht⟩:=(isCompact_Icc (a:=log (1+0.9*h)) (b:=(1:ℝ)/8)).ultrafilter_le_nhds'
    (U.map f) hf
  have hl:0< log (1+0.9*h):=log_pos (by linarith)
  have hp:=hl.trans_le hc.1
  let s:=π^2/c
  have hs:10≤ s:=by
    unfold s
    rw [le_div_iff₀ hp]
    nlinarith [hc.2,pi_gt_three]
  obtain ⟨n,j,γ,b⟩:=Weights.bands hs
  refine ⟨c,s,c/(2*π),⌊s⌋₊+3,j,γ,ht,⟨?_,?_,by positivity,
    (div_mul_cancel₀ _ (by positivity)).symm,?_⟩⟩
  · have hn:j ≤ ⌊s⌋₊ := Nat.le_floor (by linarith [b.sub,b.lo])
    exact ⟨by omega,by push_cast; linarith [Nat.lt_floor_add_one s],
      b.high,b.lo,b.hi,b.sub,b.cut,b.loss,b.loss'⟩
  · exact Nat.add_le_add_right (Nat.floor_mono
      (div_le_div_of_nonneg_left (sq_nonneg _) hl hc.1)) 3
  unfold s
  field_simp
open Weights
variable {h c s β γ:ℝ} {n j k:ℕ}
lemma Tempo.first (a:Tempo h c s β n j γ) (hk:0< k) (hk':k≤ j+1) :
    0< grades n j γ k∧ grades n j γ k< k∧ grades n j γ k*β<π/2:=by
  have h₁:(1:ℝ)≤ k:=by exact_mod_cast hk
  have h₂:=a.bands.gap_pos k
  have h₃:=a.bands.gap_top k
  refine ⟨by unfold grades; linarith,by unfold grades; linarith,?_⟩
  rw [← a.base]
  apply mul_lt_mul_of_pos_right _ a.pos
  rcases Nat.eq_or_lt_of_le hk' with rfl|hl
  · rw [Weights.top]; exact a.bands.sub
  have hm:(k:ℝ)≤ j:=by exact_mod_cast (show k≤ j by omega)
  unfold grades
  linarith [a.bands.sub,a.bands.lo]
lemma Tempo.two (a:Tempo h c s β n j γ) :
    0< s+0.002-0.02∧(s+0.002-0.02)*β<π/2:=by
  rw [← a.base]
  exact ⟨by linarith [a.bands.high],mul_lt_mul_of_pos_right (by linarith) a.pos⟩
lemma Tempo.one (a:Tempo h c s β n j γ) :
    π/2<(s+0.001)*β∧(s+0.001)*β<1.05*(π/2):=by
  rw [← a.base,← Z14]
  exact ⟨mul_lt_mul_of_pos_right (by linarith) a.pos,
    mul_lt_mul_of_pos_right (by linarith [a.bands.high]) a.pos⟩
end
end Saddle
namespace Saddle
noncomputable section
open Weights
variable {F G:Plane→ Plane} {J:Bool→ Plane→ Plane} {o p:Plane}
  {R h K c:ℝ} {u v:Plane→ℝ}
lemma derivative_along (hf:Differentiable ℝ F) (p:Plane) (n:ℕ) :
    Z3 ℝ (F^[n]) p= along F (Z3 ℝ F) p n:=by
  induction n with
  | zero => exact fderiv_id
  | succ n ih =>
    rw [Function.iterate_succ',fderiv_comp p (hf _) ((hf.iterate n) p),ih,along]
lemma centered_eq (hf:Differentiable ℝ F) (o:Plane) :
    centeredD F o= Z3 ℝ (recenter F o):=by
  funext p
  exact ((((hf (p+o)).hasFDerivAt.comp p ((hasFDerivAt_id p).add_const o)).sub_const o).fderiv).symm
structure Kinetic (J:Bool→ Plane→ Plane) (R h K c:ℝ) (u v:Plane→ℝ):Prop where
  pair:Return (J false) (J true) (Z3 ℝ (J false)) (Z3 ℝ (J true)) R h K
  rates:RateBand h c
  axes:Axes u v R (5*K)
  stretch:∀ b p k,Segment (J b) R p k →
    Stretch (Z3 ℝ ((J b)^[k]) p) u v p ((J b)^[k] p)
      (5*K*R) (if b then k*c else -(k*c))
lemma kinetic (hf:Differentiable ℝ (J false)) (hg:Differentiable ℝ (J true))
    (a:Return (J false) (J true) (Z3 ℝ (J false)) (Z3 ℝ (J true)) R h K) :
    ∃ c u v,Kinetic J R h K c u v:=by
  obtain ⟨u,hu⟩:=invariant a.left a.pull
  obtain ⟨v,hv⟩:=invariant a.right a.push
  obtain ⟨hs,ht⟩:=a.tracks hu hv
  refine ⟨_,_,_,a,rate_band a.pull a.left.radius.le (hu.narrow 0),axes hu hv a.pull.bound,?_⟩
  rintro (_|_) p k hk
  · rw [derivative_along hf]; exact hs.stretch hk
  rw [derivative_along hg]; exact ht.reverse hk
lemma Kinetic.stay (a:Kinetic J R h K c u v) (hs:Stays (J false) R p)
    {b:Bool} {k:ℕ} (hb:Segment (J b) R p k):Stays (J false) R ((J b)^[k] p):=by
  cases b
  · exact hs.iterate k
  exact a.pair.pullback hs hb
end
end Saddle
namespace Saddle
noncomputable section
variable {ι:Type} {J:ι→ Bool→ Plane→ Plane} {p:ι→ Plane}
  {c:ι→ℝ} {u v:ι→ Plane→ℝ} {h K:ℝ} {G:Filter ι}
def Active (G:Filter ι) (J:ι→ Bool→ Plane→ Plane) (p:ι→ Plane) (b:Bool) (k:ℕ) :=
  ∀ᶠ i in G,Segment (J i b) (202/100) (p i) k
def Stream (G:Filter ι) (J:ι→ Bool→ Plane→ Plane) (p:ι→ Plane) :=
  ∀ᶠ i in G,Stays (J i false) (215/100) (p i)
def Crew (G:Filter ι) (J:ι→ Bool→ Plane→ Plane) (h K:ℝ)
    (c:ι→ℝ) (u v:ι→ Plane→ℝ) :=
  ∀ᶠ i in G,Kinetic (J i) (215/100) h K (c i) (u i) (v i)
lemma Active.full {b:Bool} {k:ℕ} (a:Active G J p b k) :
    ∀ᶠ i in G,Segment (J i b) (215/100) (p i) k :=
  a.mono fun _ hi j hj↦(hi _ hj).trans (by norm_num)
lemma Crew.past (a:Crew G J h K c u v) (b:Stream G J p) (e:Active G J p false 0)
    (k:ℕ):Active G J p false k:=by
  unfold Active
  filter_upwards [a,b,e] with i hi hs he n _
  exact (hi.pair.left.stable hs n).trans (he 0 le_rfl)
lemma Crew.centre [G.NeBot] (a:Crew G J h K c u v) (b:Stream G J p)
    (e:∀ k,Active G J p true k) (d:Bool) (k:ℕ) :
    ∀ᶠ i in G,‖(J i d)^[k] (p i)‖≤1/4:=by
  obtain ⟨_,hh⟩:=a.exists
  obtain ⟨m,hm⟩:=length_limit (215/100) (by norm_num:(0:ℝ)<1/4) hh.pair.left.step
    hh.pair.left.small
  filter_upwards [a,b,(e (m+k)).full] with i hi hs he
  obtain ⟨ht,hg⟩:=hi.pair.central hs hm he
  cases d
  · exact (ht k).le
  exact (hg _ le_rfl).le
lemma Crew.stops [G.NeBot] (a:Crew G J h K c u v) (b:Stream G J p)
    {r:ℝ} (hr:0< r) (hp:∀ᶠ i in G,r≤‖p i‖) : ¬ ∀ k,Active G J p true k:=by
  obtain ⟨_,hh⟩:=a.exists
  obtain ⟨m,hm⟩:=length_limit (215/100) hr hh.pair.left.step hh.pair.left.small
  intro e
  obtain ⟨i,hi,hs,he,hr'⟩:=(a.and (b.and ((e m).full.and hp))).exists
  have hl:=hi.pair.centre hs he (Nat.zero_le _)
  rw [Nat.sub_zero,Function.iterate_zero_apply] at hl
  exact (hm _ le_rfl).not_ge (hr'.trans hl)
end
end Saddle
namespace Wedge
open Real
noncomputable section
variable {ι:Type} {G:Filter ι} {u:ι→ Sheet} {P:Bool→ℕ→ Prop}
  {C T c β θ y:ℝ} {d:Bool} {k:ℕ} {one:Bool}
def tiltTime (one:Bool) (t:ℝ):=if one then t else |t|
def lapse (d:Bool) (k:ℕ) (c:ℝ):=if d then k*c else -(k*c)
def fare (one:Bool) (T C:ℝ) (d:Bool) (k:ℕ) (c:ℝ) :=
  C* exp (T* tiltTime one (lapse d k c))
lemma fare_cont (one:Bool) (T C:ℝ) (d:Bool) (k:ℕ) :
    Continuous (fare one T C d k):=by
  cases one <;> cases d <;> unfold fare tiltTime lapse <;> simp only [Bool.false_eq_true,
    if_false,if_true] <;> fun_prop
lemma fare_le (hC:0≤ C) (hT:0≤ T) (hβ:0<β) (hc:c=β*(2*π))
    (hθ : |θ| ≤ 4) (hy : |θ+y-spin d k| ≤ π) :
    fare one T C d k c≤ C*exp (T*β*8)* exp (T*β*tiltTime one y):=by
  have hs:lapse d k c=β* spin d k:=by
    cases d <;> simp [lapse,spin,hc] <;> ring
  have ha : |spin d k- y| ≤ 8:=by
    rw [abs_le] at hθ hy ⊢
    constructor <;> linarith [pi_lt_four]
  have hl:tiltTime one (β* spin d k)≤β*(8+ tiltTime one y):=by
    cases one
    · simp only [tiltTime,Bool.false_eq_true,if_false,abs_mul,Z23 hβ]
      exact Z0 ((sub_le_iff_le_add.mp
        (abs_sub_abs_le_abs_sub _ _)).trans (by linarith)) hβ.le
    simp only [tiltTime,if_true]
    exact Z0 (by linarith [(abs_le.mp ha).2]) hβ.le
  rw [fare,hs,Z14 C,← exp_add]
  refine Z0 (exp_le_exp.mpr ?_) hC
  exact (Z0 hl hT).trans_eq (by ring)
def Toll (G:Filter ι) (u:ι→ Sheet) (P:Bool→ℕ→ Prop)
    (θ:ℝ) (one:Bool) (T C c:ℝ) :=
  ∀ x∈ Icc (-1) 1,∀ y d k,P d k → |θ+y-spin d k| ≤ π →
    CapAt G u (x,y) (fare one T C d k c)
lemma Toll.ceiling (a:Toll G u P θ one T C c)
    (hC:0≤ C) (hT:0≤ T) (hβ:0<β) (hc:c=β*(2*π)) (hθ : |θ| ≤ 4) :
    Ceiling G u P θ (fun y↦C*exp (T*β*8)* exp (T*β*tiltTime one y)):=by
  rintro x hx y ⟨d,k,hk,hy⟩ ε hε
  exact (a x hx y d k hk hy ε hε).mono fun _ hi ↦
    hi.trans (Z43 (fare_le hC hT hβ hc hθ hy) ε)
end
end Wedge
namespace Wedge
open Real
noncomputable section
open Wall Weights
variable {ι I:Type} {G:Filter ι} {L:Filter I} {N:Type} [Fintype N]
  {X:Type} [Z2 X] [Z7 ℝ X] {f:ι→ℝ × ℝ→ℂ→ℝ}
  {r:ι→ℝ} {w:ι→ℂ} {d₁:ι→ N→ℂ} {z l:ℝ × ℝ}
  {U M C K c τ γ α B D p:ℝ} {j:ℕ} {q:ℕ→ℝ} {g:I→ι} {y:I→ℝ × ℝ}
  {φ:ι→ X→ℂ} {d:ι→ N→ X} {m:ι→ X}
lemma retarget {y₀:ι→ℝ × ℝ}
    (h:Tube G f r y₀ w d₁ z l U M C K c τ j q)
    (ha:Z11 g L G) (hy:Z11 y L (𝓝 z)) :
    Tube L (f∘ g) (r∘ g) y (w∘ g) (d₁∘ g) z l U M C K c τ j q:=by
  refine ⟨h.scale.comp ha,hy,h.large,h.source,h.normal,h.degree,fun i↦h.steps (g i),?_⟩
  intro P hp δ hδ
  obtain ⟨A,J,K₀,lo,hA,hJ,hK₀,hh,hc⟩:=h.charts P hp δ hδ
  exact ⟨A,J,K₀,lo∘ g,hA,hJ,hK₀,hh.comp ha,ha.eventually hc⟩
structure Passage (G:Filter ι) (φ:ι→ X→ℂ) (d:ι→ N→ X) (m:ι→ X)
    (r:ι→ℝ) (w:ι→ℂ) (d₁:ι→ N→ℂ) (j:ℕ) (q:ℕ→ℝ) (τ:ℝ):Prop where
  grade:∃ γ α,Grades (Fintype.card N) j q τ γ α
  scale:Z11 r G (𝓝[>] 0)
  change:∃ B,1≤ B∧∀ᶠ i in G,Chart (φ i) (m i) (Fintype.card N) (r i) B ∧
    (∀ k,‖d i k‖≤ r i)
  fit:∀ᶠ i in G,φ i (m i)= w i∧∀ k,Z3 ℝ (φ i) (m i) (d i k)= r i• d₁ i k
def Dilates (G:Filter ι) (f:ι→ℝ × ℝ→ℂ→ℝ) (r:ι→ℝ) (w:ι→ℂ)
    (d₁:ι→ N→ℂ) (z:ℝ × ℝ) (U:ℝ) :=
  ∃ p D:ℝ,p< Fintype.card N∧∀ n:ℕ,0< n→∀ᶠ i in G,
    ∀ x,‖x-z‖≤ U → |mix (Finset.univ.toList.map (fun k↦n•(r i• d₁ i k)))
      (f i x) (w i)| ≤ D*(n:ℝ)^p
variable [DecidableEq N]
lemma Passage.zero [L.NeBot] (a:Passage G φ d m r w d₁ j q τ)
    (h:Tube G f r (fun _↦z) w d₁ z l U M C K c τ j q)
    (hd:Dilates G f r w d₁ z U)
    (hU:0< U) (hM:0< M) (hc:0≤ c)
    (ha:Z11 g L G) (hy:Z11 y L (𝓝 z)) :
    Z11 (fun i↦across (φ (g i)) (f (g i) (y i)) (m (g i)) (d (g i))) L (𝓝 0):=by
  obtain ⟨_,_,hg⟩:=a.grade
  obtain ⟨B,hB,hb⟩:=a.change
  obtain ⟨p,D,hp,ht⟩:=hd
  refine tube_zero (ψ:=φ∘ g) (d:=d∘ g) (m:=m∘ g) (D:=D) (retarget h ha hy)
    hg hU hB hM hc hp ?_ (ha.eventually hb) (ha.eventually a.fit)
  intro n hn
  filter_upwards [ha.eventually (ht n hn),hy.eventually (closedBall_mem_nhds z hU)] with i hi hh
  exact hi _ (by rwa [Z5] at hh)
lemma Passage.error (a:Passage G φ d m r w d₁ j q τ)
    (ha:Z11 g L G) {v:I→ℂ→ℝ}
    (ho:∀ P:ℝ,0< P→∃ A:ℝ,0≤ A∧∀ᶠ i in L,
      ∃ R,0≤ R∧ R*r (g i)≤1 ∧
        Osc (v i) (Z13 (w (g i)) (P*r (g i))) j (r (g i)) R τ A q) :
    Z11 (fun i↦across (φ (g i)) (v i) (m (g i)) (d (g i)) -
      linear (φ (g i)) (v i) (m (g i)) (d (g i))) L (𝓝 0):=by
  obtain ⟨_,_,hg⟩:=a.grade
  obtain ⟨B,hB,hb⟩:=a.change
  have hB':=zero_lt_one.trans_le hB
  obtain ⟨A,hA,ht⟩:=ho (room (Fintype.card N) B 1) (by unfold room; positivity)
  refine across_error (φ:=φ∘ g) (d:=d∘ g) (m:=m∘ g) (v:=v)
    hg (a.scale.comp ha) hB hA (ha.eventually hb) ?_
  filter_upwards [ht,ha.eventually a.fit] with i hi he
  simpa only [Function.comp_apply,he.1,room,mul_one,Z14] using hi
end
end Wedge
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Wedge Wall
variable {ι N:Type} [Fintype N] {G:Filter ι} {j m:ℕ} {q:ℕ→ℝ} {τ D h:ℝ}
  {φ:ι→ Plane→ℂ} {p:ι→ Plane} {d:ι→ N→ Plane} {r:ι→ℝ}
  {t:ι→ Strip D h} {L:ℝ} {w:ι→ℂ} {d₁:ι→ N→ℂ}
def Strip.crosses (t:Strip D h) (b:Bool) (k:ℕ) (p:Plane) :=
  unite ((t.fly b)^[k] p)
structure Crossing (G:Filter ι) (φ:ι→ Plane→ℂ) (p:ι→ Plane)
    (d:ι→ N→ Plane) (r:ι→ℝ) (j:ℕ) (q:ℕ→ℝ) (τ L:ℝ)
    (w:ι→ℂ) (d₁:ι→ N→ℂ):Prop where
  size:1≤ L
  mark:∀ i,‖w i‖≤59/20
  steps:∀ i k,‖d₁ i k‖≤1
  pass:Passage G φ d p (fun i↦L*r i) w d₁ j q τ
lemma crossing (hb:Budget (Fintype.card N+2) φ)
    (hg:∃ γ α,Grades (Fintype.card N) j q τ γ α)
    (hr:Z11 r G (𝓝[>] 0))
    (he:∀ᶠ i in G,‖p i‖≤3∧‖φ i (p i)‖≤59/20∧∀ k,‖d i k‖≤ r i) :
    ∃ L w d₁,Crossing G φ p d r j q τ L w d₁:=by
  obtain ⟨L,hL,hb'⟩:=hb 4 (by norm_num)
  have hp:0< L:=by linarith
  obtain ⟨hr,hpos⟩:=tendsto_nhdsWithin_iff.mp hr
  let w (i:ι):=if ‖φ i (p i)‖≤59/20 then φ i (p i) else 0
  let e (i:ι) (k:N):=(L*r i)⁻¹• Z3 ℝ (φ i) (p i) (d i k)
  let d₁ (i:ι) (k:N):=if ‖e i k‖≤1 then e i k else 0
  have ht:Z11 (fun i↦L*r i) G (𝓝 0):=by simpa using hr.const_mul L
  refine ⟨L,w,d₁,hL,fun i ↦ ?_,fun i k ↦ ?_,hg,tendsto_nhdsWithin_iff.mpr ⟨ht,?_⟩,
    ⟨L,hL,?_⟩,?_⟩
  · unfold w; split <;> first | assumption | norm_num
  · unfold d₁; split <;> first | assumption | norm_num
  · exact hpos.mono fun _ hi↦mul_pos hp hi
  · have ht':Z11 (fun i↦(Fintype.card N+1:ℝ)*(L*r i)) G (𝓝 0):=by
      simpa using ht.const_mul (Fintype.card N+1:ℝ)
    filter_upwards [he,hpos,ht'.eventually (gt_mem_nhds Z25)] with i hi hi' hi''
    refine ⟨⟨fun y hy k _ hk ↦ ?_⟩,fun k↦(hi.2.2 k).trans (Z22
      (le_of_lt hi') hL)⟩
    have hh:=hb' i y ((Z18 y (p i)).trans
      (by linarith [hi.1,show (Fintype.card N+1:ℝ)*(L*r i)<1 from hi'']))
    exact ⟨(hh.reg.of_le (smooth_order _)).contDiffAt,hh.bound k hk⟩
  filter_upwards [he,hpos] with i hi hi'
  have hs:=mul_pos hp (show 0< r i from hi')
  refine ⟨(if_pos hi.2.1).symm,fun k ↦ ?_⟩
  have hq:=(hb' i (p i) (by linarith [hi.1])).der.val
  have hk:‖e i k‖≤1:=by
    unfold e
    rw [Z36,Real.norm_eq_abs,abs_inv,Z23 hs,
      inv_mul_le_iff₀ hs,mul_one]
    exact ((Z3 ℝ (φ i) (p i)).le_of_opNorm_le hq _).trans
      (Z0 (hi.2.2 k) hp.le)
  simp only [d₁,if_pos hk,e,smul_inv_smul₀ hs.ne']
lemma Family.crossing (a:Family m t) (b:Bool) (k:ℕ)
    (hn:Fintype.card N+2≤16*m)
    (hg:∃ γ α,Grades (Fintype.card N) j q τ γ α)
    (hr:Z11 r G (𝓝[>] 0))
    (he:∀ᶠ i in G,‖p i‖≤3∧‖((t i).fly b)^[k] (p i)‖≤206/100 ∧
      ∀ v,‖d i v‖≤ r i) :
    ∃ L w d₁,Crossing G (fun i↦(t i).crosses b k) p d r j q τ L w d₁:=by
  refine Circuit.crossing (((a.fly b k).post unite.contDiff).reduce hn) hg hr ?_
  exact he.mono fun _ hi↦⟨hi.1,unite_room hi.2.1,hi.2.2⟩
lemma Strip.crosses_der (a:Strip D h) (b:Bool) (k:ℕ) (p e:Plane) :
    Z3 ℝ (a.crosses b k) p e= unite (Z3 ℝ ((a.fly b)^[k]) p e):=by
  have hf:Z4 ℝ ∞ ((a.fly b)^[k]):=by
    rw [show ((a.fly b)^[k])= fun x↦wPart (a.image (0+(0,spin b k)) x)-a.o from
      funext (a.fly_eq b k)]
    exact (wPart.contDiff.comp ((a.sys.chart_reg a.o).comp
      ((Z12 (c:=(0+(0,spin b k):Plane))).prodMk unite.contDiff))).sub Z12
  change Z3 ℝ (unite∘(a.fly b)^[k]) p e= _
  rw [fderiv_comp _ unite.differentiableAt (hf.differentiable (by simp) _),unite.fderiv]
  rfl
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Wedge Wall
variable {ι N:Type} [Fintype N] {G:Filter ι} {D h θ:ℝ} {z:Plane} {ϑ:ι→ℝ}
def Strip.expose (t:Strip D h) (f:Cn 2→ℝ) (θ:ℝ) (p:Plane) (d:N→ Plane) :
    Sheet:=fun x y↦mix (Finset.univ.toList.map d) (fun v↦f (t.image (x,θ+y) v)) p
lemma Strip.expose_cont (t:Strip D h) {f:Cn 2→ℝ} (hf:Continuous f)
    (θ:ℝ) (p:Plane) (d:N→ Plane) :
    Continuous (surface (t.expose f θ p d)):=by
  unfold surface expose
  generalize Finset.univ.toList.map d= l
  induction l generalizing p with
  | nil =>
    simp only [mix]
    exact hf.comp ((t.sys.chart_reg t.o).continuous.comp
      ((continuous_fst.prodMk (continuous_const.add continuous_snd)).prodMk continuous_const))
  | cons e l ih =>
    simp only [mix_cons]
    exact (ih _).sub (ih _)
def reframe (θ:ℝ) (b:Bool) (k:ℕ) (z:Plane):=(z.1,θ+z.2-spin b k)
lemma reframe_lim (hθ:Z11 ϑ G (𝓝 θ)) (b:Bool) (k:ℕ) (z:Plane) :
    Z11 (fun i:ι × Plane↦reframe (ϑ i.1) b k i.2) (G ×ˢ 𝓝 z)
      (𝓝 (reframe θ b k z)):=by
  have hy:Z11 (@Prod.snd ι Plane) (G ×ˢ 𝓝 z) (𝓝 z):=tendsto_snd
  exact (continuous_fst.continuousAt.tendsto.comp hy).prodMk_nhds
    (((hθ.comp tendsto_fst).add (continuous_snd.continuousAt.tendsto.comp hy)).sub_const _)
lemma Strip.frame_eq (t:Strip D h) (f:Cn 2→ℝ) (θ:ℝ) (p:Plane) (d:N→ Plane)
    (b:Bool) (k:ℕ) (z:Plane) :
    surface (t.expose f θ p d) z =
      across (t.crosses b k) (scan t.X t.G t.o f (reframe θ b k z)) p d:=by
  have he:(fun v↦f (t.image (z.1,θ+z.2) v)) =
      scan t.X t.G t.o f (reframe θ b k z)∘ t.crosses b k:=by
    funext v
    have eq:(reframe θ b k z+(0,spin b k))=(z.1,θ+z.2):=by
      ext <;> simp [reframe]
    rw [← eq,t.wrap]
    rfl
  unfold surface expose across
  rw [he]
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Wedge Wall
variable {ι N:Type} [Fintype N] [DecidableEq N] {G:Filter ι} {D h θ τ U M C L c:ℝ}
  {j m:ℕ} {q:ℕ→ℝ} {t:ι→ Strip D h} {f:ι→ Cn 2→ℝ} {p:ι→ Plane}
  {d:ι→ N→ Plane} {d₁:ι→ N→ℂ} {r ϑ a:ι→ℝ} {w:ι→ℂ}
  {b:ι→ Plane} {z l:Plane} {s:Bool} {k:ℕ} {I:Type} {F:Filter I}
lemma Crossing.zero [F.NeBot]
    (h₀:Crossing G (fun i↦(t i).crosses s k) p d r j q τ L w d₁)
    (hb:Family m t) (hn:2^Fintype.card N≤ m) (hτ:τ≤ Fintype.card N)
    (e:Input G t f a b (fun i↦L*r i) w d₁ z U M C τ j q)
    (he:Outside G t (fun i y↦b i+ a i• y) w (fun i↦L*r i) z l c)
    (hd:Dilates G (fun i↦(t i).pull (f i) (a i) (b i)) (fun i↦L*r i) w d₁ z U)
    (hC:0≤ C) (hM:0< M) (hU:0< U) (hu:U≤1) (hc:0≤ c)
    (hl:1/4≤ l.1^2+l.2^2) {g:I→ι} {y:I→ Plane}
    (ha:Z11 g F G) (hy:Z11 y F (𝓝 z)) :
    Z11 (fun i↦across ((t (g i)).crosses s k)
      ((t (g i)).pull (f (g i)) (a (g i)) (b (g i)) (y i)) (p (g i)) (d (g i))) F (𝓝 0):=by
  have:=ha.neBot
  obtain ⟨_,ht⟩:=e.tube hb hn hτ hC hu hl tendsto_const_nhds he
  exact h₀.pass.zero ht hd hU hM hc ha hy
structure Evidence (G:Filter ι) (t:ι→ Strip D h) (f:ι→ Cn 2→ℝ)
    (a:ι→ℝ) (b:ι→ Plane) (r:ι→ℝ) (w:ι→ℂ) (d₁:ι→ N→ℂ)
    (z:Plane) (τ:ℝ) (j:ℕ) (q:ℕ→ℝ):Prop where
  degree:τ≤ Fintype.card N
  localize:∃ U M C:ℝ,0< U∧ U≤1∧0< M∧0≤ C ∧
    Input G t f a b r w d₁ z U M C τ j q ∧
    Dilates G (fun i↦(t i).pull (f i) (a i) (b i)) r w d₁ z U
lemma Crossing.edge {U₀:Ultrafilter ι}
    (h₀:Crossing (↑U₀) (fun i↦(t i).crosses s k) p d r j q τ L w d₁)
    (hb:Family m t) (hn:2^Fintype.card N≤ m)
    (hθ:Z11 ϑ (↑U₀) (𝓝 θ)) (hz : |z.1| ≤ 4/3)
    (e:Evidence (↑U₀) t f (fun _↦1) (fun _↦0) (fun i↦L*r i)
      w d₁ (reframe θ s k z) τ j q)
    (hs:∀ ε:ℝ,0<ε→∀ᶠ i in (U₀:Filter ι),
      1-ε≤(t i).roof (reframe θ s k z) (w i)) :
    Edge (↑U₀) (fun i↦(t i).expose (f i) (ϑ i) (p i) (d i)) z 0:=by
  obtain ⟨_,_,_,hU,hu,hM,hC,hh,hd⟩:=e.localize
  obtain ⟨l,c,hl,hc,he⟩:=hb.exterior (z:=reframe θ s k z) hz
    (fun i↦(h₀.mark i).trans (by norm_num)) (tendsto_nhdsWithin_iff.mp hh.scale).1 hs
  have he':Outside (↑U₀) t (fun _ y↦(0:Plane)+(1:ℝ)• y) w (fun i↦L*r i)
      (reframe θ s k z) l c:=by simpa using he
  refine (h₀.zero hb hn e.degree hh he' hd hC hM hU hu hc hl tendsto_fst
    (reframe_lim hθ s k z)).congr ?_
  intro i
  rw [Strip.frame_eq _ _ _ _ _ s k]
  simp [Strip.pull,zoom]
lemma Crossing.cap
    (h₀:Crossing G (fun i↦(t i).crosses s k) p d r j q τ L w d₁)
    (hθ:Z11 ϑ G (𝓝 θ))
    (e:Input G t f (fun _↦1) (fun _↦0) (fun i↦L*r i)
      w d₁ (reframe θ s k z) U M C τ j q) (hU:0< U)
    {A:ℝ} (hm:∀ ε:ℝ,0<ε→∀ᶠ i in G,∀ y,‖y-reframe θ s k z‖≤ U →
      |Wedge.linear ((t i).crosses s k) (scan (t i).X (t i).G (t i).o (f i) y)
        (p i) (d i)| ≤ A+ε) :
    CapAt G (fun i↦(t i).expose (f i) (ϑ i) (p i) (d i)) z A:=by
  have ht:=reframe_lim hθ s k z
  have hg:=ht.eventually (closedBall_mem_nhds _ hU)
  let V (i:ι × Plane):=scan (t i.1).X (t i.1).G (t i.1).o (f i.1)
    (reframe (ϑ i.1) s k i.2)
  have herr:=h₀.pass.error (v:=V) (tendsto_fst (g:=𝓝 z)) (by
    intro P hP
    obtain ⟨A,hA,ho⟩:=e.charts P hP
    refine ⟨A,hA,?_⟩
    filter_upwards [hg,tendsto_fst.eventually ho,h₀.pass.scale.comp tendsto_fst |>.eventually
      self_mem_nhdsWithin] with i hi he hr
    obtain ⟨_,R,Λ,hh,hk⟩:=he
    have hp:0≤ L*r i.1:=le_of_lt hr
    refine ⟨R,zero_le_one.trans hh.1,(Z0
      (Z22 hp hh.2.1) (zero_le_one.trans hh.1)).trans hh.2.2,?_⟩
    have ho':=(hk _ (by rwa [Z5] at hi:‖reframe (ϑ i.1) s k i.2 -
      reframe θ s k z‖≤ U)).2.1
    simpa [Strip.pull,zoom,V] using ho')
  intro ε hε
  have hp:=half_pos hε
  filter_upwards [hg,tendsto_fst.eventually (hm _ hp),
    herr.abs.eventually_le_const (by simpa using hp : |(0:ℝ)| < ε/2)] with i hi he hh
  rw [Strip.frame_eq _ _ _ _ _ s k]
  have hw:=he _ (by rwa [Z5] at hi:‖reframe (ϑ i.1) s k i.2 -
      reframe θ s k z‖≤ U)
  exact le_trans (sub_le_iff_le_add.mp (le_trans (abs_sub_abs_le_abs_sub _ _) hh))
    (by unfold V; linarith)
lemma Crossing.reject [G.NeBot]
    (h₀:Crossing G (fun i↦(t i).crosses s k) p d r j q τ L w d₁)
    (hb:Family m t) (hn:2^Fintype.card N≤ m)
    (e:Evidence G t f a b (fun i↦L*r i) w d₁ z τ j q)
    (ho:∃ l c,1/4≤ l.1^2+l.2^2∧0≤ c ∧
      Outside G t (fun i y↦b i+ a i• y) w (fun i↦L*r i) z l c)
    {y:ι→ Plane} (hy:Z11 y G (𝓝 z)) {ε:ℝ} (he:0<ε)
    (hp:∀ᶠ i in G,ε ≤ |across ((t i).crosses s k)
      (scan (t i).X (t i).G (t i).o (f i) (b i+ a i• y i)) (p i) (d i)|):False:=by
  obtain ⟨l,c,hl,hc,hh⟩:=ho
  obtain ⟨_,_,_,hU,hu,hM,hC,hi,hd⟩:=e.localize
  have ht:=h₀.zero hb hn e.degree hi hh hd hC hM hU hu hc hl tendsto_id hy
  exact he.not_ge (by simpa using ge_of_tendsto ht.abs hp)
lemma Family.outer_limit
    (hb:Family m t) (hw:∀ i,‖w i‖≤59/20) (hr:Z11 r G (𝓝[>] 0))
    (ha:Z11 a G (𝓝 0)) (hz:∀ᶠ i in G,‖b i‖≤10)
    (he:∀ᶠ i in G,11/10≤(t i).roof (b i) (w i)) :
    ∃ l c,1/4≤ l.1^2+l.2^2∧0≤ c ∧
      Outside G t (fun i y↦b i+ a i• y) w r 0 l c:=by
  let b' (i:ι):=if ‖b i‖≤10 then b i else 0
  have hh:∀ᶠ i in G,b' i= b i:=hz.mono fun _ hi↦if_pos hi
  have ho:=hb.exterior_scaled (b₀:=b') (η:=1/10)
    (fun i↦(hw i).trans (by norm_num)) (tendsto_nhdsWithin_iff.mp hr).1 ha
    (by intro i; unfold b'; split <;> first | assumption | norm_num) (by norm_num)
    (by filter_upwards [hh,he] with i hi hv; rw [hi]; linarith)
  refine ⟨(1,0),1,by norm_num,by norm_num,fun P hP δ hδ ↦ ?_⟩
  obtain ⟨η,hη,hb'⟩:=ho P hP δ hδ
  refine ⟨η,hη,?_⟩
  filter_upwards [hh,hb'] with i hi hv
  rwa [hi] at hv
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Wall Wedge
variable {ι N:Type} [Fintype N] {D h K C θ δ:ℝ} {m k:ℕ}
  {t:Strip D h} {f:Cn 2→ℝ} {p z:Plane} {d:N→ Plane} {s:Bool}
lemma LocalBounds.flat (a:LocalBounds t m K C) {v:ℂ} (hv:‖v‖≤3)
    (hr:t.roof t.z v≤1) :
    t.read t.E v=0∧ t.read t.g v=0∧ t.S v=0∧ t.T v=0:=by
  have h0:t.root v=0:=by
    have he:skin (t.ψ (t.z,v))=0:=skin_zero.mpr (by
      rw [t.height_at (by linarith [t.x] : |t.z.1| ≤ 3/2)]
      exact hr)
    change radius _ _ _ (t.ψ (t.z,v))=0
    rw [radius,he,mul_zero]
  have hs:t.tick m v=0:=by
    have hb:=(t.bounds a.degree v).2.1
    exact eq_zero_of_pow_eq_zero (le_antisymm (hb.trans h0.le)
      (pow_nonneg (t.bounds a.degree v).1.1 _))
  have hr':=a.round v hv
  have hg:=(a.wind v hv).val v (mem_closedBall_self (by norm_num))
  simp only [hs,dist_self,mul_zero,add_zero,zero_pow (show 15*m≠0 by
    have:=a.degree; omega)] at hg
  rw [h0] at hr'
  exact ⟨norm_le_zero_iff.mp (by simpa using hr'.err),norm_le_zero_iff.mp hg,
    norm_le_zero_iff.mp (by simpa using hr'.left),norm_le_zero_iff.mp (by simpa using hr'.right)⟩
lemma LocalBounds.panel {hz:Zone (reframe θ s k z)}
    (a:LocalBounds (t.place _ hz) m K C) (hf:Z4 ℝ ∞ f)
    (hr:∀ v,‖v-p‖≤ reach (Finset.univ.toList.map d) →
      ‖t.crosses s k v‖≤3∧ t.roof (reframe θ s k z) (t.crosses s k v)≤1) :
    Panel (V:=ℂ) (t.expose f θ p d) z.1 z.2
      (fun v↦source t.u f t.d (t.image (z.1,θ+z.2) v)) p (Finset.univ.toList.map d):=by
  let a₀:=t.place _ hz
  refine ⟨t.crosses s k,scan t.X t.G t.o f,θ-spin s k,
    a₀.read a₀.E,a₀.read a₀.g,a₀.S,a₀.T,?_,?_⟩
  · intro v hv
    rw [show (z.1,θ-spin s k+z.2)= reframe θ s k z by ext <;> simp [reframe]; ring]
    obtain ⟨hl,hh⟩:=hr v hv
    obtain ⟨he,hg,hs,ht⟩:=a.flat hl hh
    have hr':Z4 ℝ ∞ (Function.uncurry (scan t.X t.G t.o f)) :=
      hf.comp (t.sys.chart_reg _)
    refine ⟨(hr'.of_le (smooth_order 2)).contDiffAt,he,hg,hs,ht,?_⟩
    have hw:(z.1,θ+z.2)= reframe θ s k z+(0,spin s k):=by
      ext <;> simp [reframe]
    rw [hw,t.wrap]
    exact a₀.operator hf (hl.trans (by norm_num))
  apply Eventually.of_forall
  intro y
  dsimp only
  rw [t.frame_eq _ _ _ _ s k,reframe,show θ-spin s k+y.2=θ+y.2-spin s k by ring]
  rfl
variable {t₀:ι→ Strip D h} {G:Filter ι} {r ϑ:ι→ℝ} {p₀:ι→ Plane}
  {d₀:ι→ N→ Plane} {f₀:ι→ Cn 2→ℝ}
lemma Family.internal (a:Family m t₀) (hr:Z11 r G (𝓝 0))
    (hθ:Z11 ϑ G (𝓝 θ)) {ε:ℝ} (he:0<ε)
    (hz : |z.1| ≤ 1) (hy : |θ+z.2-spin s k| ≤ Real.pi)
    (hp:∀ᶠ i in G,‖p₀ i‖≤3∧‖(t₀ i).crosses s k (p₀ i)‖≤59/20 ∧
      (t₀ i).roof (reframe θ s k z) ((t₀ i).crosses s k (p₀ i))≤1-ε) :
    ∀ᶠ i in G ×ˢ 𝓝 z,Zone (reframe (ϑ i.1) s k i.2) ∧
      ∀ v,‖v-p₀ i.1‖≤ r i.1→‖(t₀ i.1).crosses s k v‖≤3 ∧
        (t₀ i.1).roof (reframe (ϑ i.1) s k i.2) ((t₀ i.1).crosses s k v)≤1:=by
  have hm:=a.degree
  obtain ⟨K,hK,hb⟩:=(((a.fly s k).post unite.contDiff).reduce
    (by omega:1≤16*m)).lip (R:=4) (by norm_num)
  obtain ⟨L,hL,hl⟩:=(a.rim.reduce (by decide:1≤2)).lip (R:=12) (by norm_num)
  let q (i:ι × Plane):=reframe (ϑ i.1) s k i.2
  let b:=reframe θ s k z
  have hd:Z11 (fun i↦dist (q i) b) (G ×ˢ 𝓝 z) (𝓝 0):=by
    simpa [q,b] using (reframe_lim hθ s k z).dist (tendsto_const_nhds (x:=b))
  have hr':Z11 (fun i:ι × Plane↦K*r i.1) (G ×ˢ 𝓝 z) (𝓝 0):=by
    simpa using (hr.comp tendsto_fst).const_mul K
  have hh:Z11 (fun i:ι × Plane↦dist (q i) b+ L*max (dist (q i) b) (K*r i.1))
      (G ×ˢ 𝓝 z) (𝓝 0):=by simpa using hd.add ((hd.max hr').const_mul L)
  filter_upwards [tendsto_fst.eventually hp,hr'.eventually_le_const (by norm_num:(0:ℝ)<1/20),
    (hr.comp tendsto_fst).eventually_le_const Z25,
    hd.eventually_le_const (by norm_num:(0:ℝ)<1/3),hh.eventually_le_const he]
    with i hi hi' hi'' hi₀ hi₁
  have hx:=norm_fst_le (q i- b)
  have ht:=norm_snd_le (q i- b)
  rw [Prod.fst_sub,Real.norm_eq_abs,← Z5] at hx
  rw [Prod.snd_sub,Real.norm_eq_abs,← Z5] at ht
  have hx':=(abs_sub_abs_le_abs_sub (q i).1 b.1).trans hx
  have hq:Zone (q i) :=
    ⟨by change |b.1| ≤ 1 at hz; linarith,by
      change |b.2| ≤ Real.pi at hy
      linarith [abs_sub_abs_le_abs_sub (q i).2 b.2,Real.pi_lt_four]⟩
  refine ⟨hq,fun v hv ↦ ?_⟩
  have hv':‖v‖≤4:=(Z18 v (p₀ i.1)).trans
    (by change r i.1≤1 at hi''; linarith [hi.1])
  let u:=(t₀ i.1).crosses s k
  have hu:dist (u v) (u (p₀ i.1))≤ K*r i.1 :=
    (hb i.1 _ hv' _ (hi.1.trans (by norm_num))).trans
      (Z0 (by rwa [Z5]) (by linarith))
  have hw:‖u v‖≤3:=by
    rw [Z5] at hu
    linarith [Z18 (u v) (u (p₀ i.1)),show ‖u (p₀ i.1)‖≤59/20 from hi.2.1]
  have hb':‖b‖≤12:=by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (hz.trans (by norm_num)) (hy.trans (by linarith [Real.pi_lt_four]))
  have hq':‖q i‖≤12:=by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (hq.1.trans (by norm_num)) (hq.2.trans (by norm_num))
  have ha:=hl i.1 (q i,u v) (by rw [Prod.norm_def]; exact max_le hq' (hw.trans (by norm_num)))
    (b,u (p₀ i.1)) (by rw [Prod.norm_def]; exact max_le hb' (hi.2.1.trans (by norm_num)))
  rw [Real.dist_eq,Prod.dist_eq] at ha
  have hf:=ha.trans (Z0 (max_le_max le_rfl hu) (by linarith))
  refine ⟨hw,?_⟩
  change |(q i).1| + (t₀ i.1).rim (q i,u v)≤1
  have ho : |b.1| + (t₀ i.1).rim (b,u (p₀ i.1))≤1-ε:=hi.2.2
  linarith [le_trans (le_abs_self _) hf]
lemma Family.core [G.NeBot] (a:Family m t₀) (hr:Z11 r G (𝓝 0))
    (hθ:Z11 ϑ G (𝓝 θ)) {ε:ℝ} (he:0<ε)
    (hz : |z.1| ≤ 1) (hy : |θ+z.2-spin s k| ≤ Real.pi)
    (hp:∀ᶠ i in G,‖p₀ i‖≤3∧‖(t₀ i).crosses s k (p₀ i)‖≤59/20 ∧
      (t₀ i).roof (reframe θ s k z) ((t₀ i).crosses s k (p₀ i))≤1-ε)
    (hf:∀ᶠ i in G,Z4 ℝ ∞ (f₀ i)∧∀ v,‖d₀ i v‖≤ r i)
    (hc:Z11 (fun i:ι × Plane↦surface ((t₀ i.1).expose
      (source (t₀ i.1).u (f₀ i.1) (t₀ i.1).d) (ϑ i.1) (p₀ i.1) (d₀ i.1)) i.2)
      (G ×ˢ 𝓝 z) (𝓝 0)) :
    Core G (fun i↦(t₀ i).expose (f₀ i) (ϑ i) (p₀ i) (d₀ i)) z:=by
  obtain ⟨_,_,_,_,ha⟩:=a.ranges
  have ht:Z11 (fun i↦(Fintype.card N:ℝ)*r i) G (𝓝 0):=by
    simpa using hr.const_mul (Fintype.card N:ℝ)
  constructor
  · obtain ⟨i,_,_,hi⟩:=hp.exists
    unfold Strip.roof Strip.rim reframe at hi
    have hz' : |z.1| < 1:=by
      dsimp only at hi
      have hv:=fence_pos ((t₀ i).ψ ((z.1,θ+z.2-spin s k),(t₀ i).crosses s k (p₀ i)) 1)
      linarith
    exact abs_lt.mp hz'
  intro δ hδ
  filter_upwards [a.internal ht hθ he hz hy hp,tendsto_fst.eventually hf,
    hc.abs.eventually_le_const (by simpa using hδ : |(0:ℝ)| < δ)] with i hi hh hv
  refine (LocalBounds.panel (t:=t₀ i.1) (p:=p₀ i.1) (d:=d₀ i.1)
    (ha _ _ hi.1) hh.1 (fun v hv'↦hi.2 v (hv'.trans ?_))).regular hv
  have hl:∀ e∈ Finset.univ.toList.map (d₀ i.1),‖e‖≤ r i.1:=by
    intro e hmem
    obtain ⟨v,_,rfl⟩:=List.mem_map.mp hmem
    exact hh.2 v
  simpa using list_reach hl
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Wedge Wall
variable {ι N:Type} [Fintype N] {D h θ τ T C c:ℝ} {m j:ℕ} {q:ℕ→ℝ}
  {t:ι→ Strip D h} {G:Filter ι} {U:Ultrafilter ι} {r ϑ:ι→ℝ}
  {p:ι→ Plane} {d:ι→ N→ Plane} {f:ι→ Cn 2→ℝ} {s:Bool} {k:ℕ}
  {z:Plane} {one:Bool}
def playing (G:Filter ι) (t:ι→ Strip D h) (p:ι→ Plane) :=
  Active G (fun i↦(t i).fly) p
def showAt (t:ι→ Strip D h) (f:ι→ Cn 2→ℝ) (ϑ:ι→ℝ)
    (p:ι→ Plane) (d:ι→ N→ Plane) (i:ι) :=
  (t i).expose (f i) (ϑ i) (p i) (d i)
def exposed (G:Filter ι) (t:ι→ Strip D h) (p:ι→ Plane)
    (s:Bool) (k:ℕ) (z:Plane) :=
  ∀ ε:ℝ,0<ε→∀ᶠ i in G,1-ε≤(t i).roof z ((t i).crosses s k (p i))
structure Story (G:Filter ι) (t:ι→ Strip D h) (f:ι→ Cn 2→ℝ) (ϑ:ι→ℝ)
    (p:ι→ Plane) (d:ι→ N→ Plane) (r:ι→ℝ) (θ:ℝ) (m:ℕ):Prop where
  fam:Family m t
  scale:Z11 r G (𝓝[>] 0)
  limit:Z11 ϑ G (𝓝 θ)
  reg:∀ᶠ i in G,Clear (t i)∧ Z4 ℝ ∞ (f i)∧∀ v,‖d i v‖≤ r i
  rhs:∀ z:Plane,|z.1| ≤ 1→ Shown (playing G t p) θ z.2 →
    Z11 (fun i:ι × Plane↦surface ((t i.1).expose
      (source (t i.1).u (f i.1) (t i.1).d) (ϑ i.1) (p i.1) (d i.1)) i.2)
      (G ×ˢ 𝓝 z) (𝓝 0)
lemma Story.scene (a:Story (↑U) t f ϑ p d r θ m)
    (ha:playing (↑U) t p s k) (hz : |z.1| ≤ 1) (hy : |θ+z.2-spin s k| ≤ Real.pi)
    (he : ¬ exposed (↑U) t p s k (reframe θ s k z)) :
    Core (↑U) (showAt t f ϑ p d) z:=by
  unfold exposed at he
  push Not at he
  obtain ⟨ε,hε,hh⟩:=he
  refine a.fam.core (tendsto_nhdsWithin_iff.mp a.scale).1 a.limit hε hz hy ?_
    (a.reg.mono fun _ hi↦hi.2) (a.rhs z hz ⟨s,k,ha,hy⟩)
  filter_upwards [ha,hh] with i hi he
  exact ⟨(hi 0 (Nat.zero_le _)).trans (by norm_num),
    unite_room ((hi k le_rfl).trans (by norm_num)),he.le⟩
def Profit (G:Filter ι) (t:ι→ Strip D h) (f:ι→ Cn 2→ℝ) (p:ι→ Plane)
    (d:ι→ N→ Plane) (s:Bool) (k:ℕ) (z:Plane) (B:ℝ) :=
  ∃ V:ℝ,0< V∧∀ ε:ℝ,0<ε→∀ᶠ i in G,∀ y,‖y-z‖≤ V →
    |Wedge.linear ((t i).crosses s k) (scan (t i).X (t i).G (t i).o (f i) y)
      (p i) (d i)| ≤ B+ε
def Paid (G:Filter ι) (t:ι→ Strip D h) (f:ι→ Cn 2→ℝ) (p:ι→ Plane)
    (d:ι→ N→ Plane) (r:ι→ℝ) (θ:ℝ) (j:ℕ) (q:ℕ→ℝ)
    (τ:ℝ) (one:Bool) (T C c:ℝ) :=
  ∀ s k,playing G t p s k→∀ z:Plane,|z.1| ≤ 1 → |θ+z.2-spin s k| ≤ Real.pi →
    ∃ L w d₁,Crossing G (fun i↦(t i).crosses s k) p d r j q τ L w d₁ ∧
      Evidence G t f (fun _↦1) (fun _↦0) (fun i↦L*r i)
        w d₁ (reframe θ s k z) τ j q ∧
      Profit G t f p d s k (reframe θ s k z) (fare one T C s k c)
variable [DecidableEq N]
lemma Story.edge (a:Story (↑U) t f ϑ p d r θ m) (hn:2^Fintype.card N≤ m)
    (e:Paid (↑U) t f p d r θ j q τ one T C c)
    (ha:playing (↑U) t p s k) (hz : |z.1| ≤ 1) (hy : |θ+z.2-spin s k| ≤ Real.pi)
    (he:exposed (↑U) t p s k (reframe θ s k z)) :
    Edge (↑U) (showAt t f ϑ p d) z 0:=by
  obtain ⟨_,_,_,hc,hev,_⟩:=e s k ha z hz hy
  apply hc.edge a.fam hn a.limit (hz.trans (by norm_num)) hev
  intro ε hε
  filter_upwards [he ε hε,hc.pass.fit] with i hi hq
  rwa [← hq.1]
lemma Story.reel (a:Story (↑U) t f ϑ p d r θ m) (hn:2^Fintype.card N≤ m)
    (e:Paid (↑U) t f p d r θ j q τ one T C c)
    {Q:Plane→ℝ→ Prop} (hq:∀ s k,playing (↑U) t p s k→∀ z:Plane,|z.1| ≤ 1 →
      |θ+z.2-spin s k| ≤ Real.pi→ exposed (↑U) t p s k (reframe θ s k z)→ Q z 0) :
    Reel (↑U) (showAt t f ϑ p d) (playing (↑U) t p) θ Q:=by
  refine ⟨a.reg.mono fun i hi↦(t i).expose_cont hi.2.1.continuous _ _ _,?_⟩
  rintro x hx y ⟨s,k,ha,hy⟩
  have hz : |(x,y).1| ≤ 1:=abs_le.mpr hx
  by_cases he:exposed (↑U) t p s k (reframe θ s k (x,y))
  · exact Or.inr ⟨0,a.edge hn e ha hz hy he,hq _ _ ha _ hz hy he⟩
  exact Or.inl (a.scene ha hz hy he)
lemma Story.stop (a:Story (↑U) t f ϑ p d r θ m) (hn:2^Fintype.card N≤ m)
    (e:Paid (↑U) t f p d r θ j q τ one T C c) :
    Stop (↑U) (showAt t f ϑ p d) (playing (↑U) t p) θ:=by
  intro s k ha hh x hx
  have hz : |(x,endAt θ s k).1| ≤ 1:=abs_le.mpr hx
  have hy : |θ+(x,endAt θ s k).2-spin s k| ≤ Real.pi:=by
    simp [endAt,Real.pi_pos.le]
  apply a.edge hn e ha hz hy
  intro ε hε
  filter_upwards [a.reg,ha,Ultrafilter.eventually_not.mpr hh] with i hi he hn'
  exact le_trans (by linarith) (hi.1.depart he hn' (z:=reframe θ s k (x,endAt θ s k))
    ⟨hz.trans (by norm_num),hy.trans (by linarith [Real.pi_lt_four])⟩)
lemma Story.toll (a:Story (↑U) t f ϑ p d r θ m)
    (e:Paid (↑U) t f p d r θ j q τ one T C c) :
    Toll (↑U) (showAt t f ϑ p d) (playing (↑U) t p) θ one T C c:=by
  intro x hx y s k ha hy
  obtain ⟨_,_,_,hc,hev,V,hV,hh⟩:=e s k ha (x,y) (abs_le.mpr hx) hy
  obtain ⟨U',M,B,hU,_,_,_,hi,_⟩:=hev.localize
  apply hc.cap a.limit _ (lt_min hU hV) (fun ε he ↦
    (hh ε he).mono fun i hi z hz↦hi z (hz.trans (min_le_right _ _))) (C:=B) (M:=M)
  refine { hi with charts := ?_ }
  intro P hp
  obtain ⟨K,hK,hb⟩:=hi.charts P hp
  refine ⟨K,hK,?_⟩
  filter_upwards [hb] with i hii
  obtain ⟨ha,R,Λ,hr,hb'⟩:=hii
  exact ⟨ha,R,Λ,hr,fun y hy↦hb' y (hy.trans (min_le_left _ _))⟩
lemma Story.sides (a:Story (↑U) t f ϑ p d r θ m) (hn:2^Fintype.card N≤ m)
    (e:Paid (↑U) t f p d r θ j q τ one T C c)
    (hs:∀ s k,∀ᶠ i in (U:Filter ι),‖((t i).fly s)^[k] (p i)‖≤1/4) :
    Reel (↑U) (showAt t f ϑ p d) (playing (↑U) t p) θ Sides:=by
  apply a.reel hn e
  intro s k _ z hz hy he
  refine ⟨rfl,hz.antisymm ?_⟩
  by_contra! hx
  obtain ⟨i,⟨hi,_⟩,hs',he'⟩ :=
    (a.reg.and ((hs s k).and (he ((1-|z.1|)/2) (by linarith)))).exists
  have hl:=hi.low (z:=reframe θ s k z)
    ⟨hz.trans (by norm_num),hy.trans (by linarith [Real.pi_lt_four])⟩ hs'
  have ht:1-(1-|z.1|)/2 ≤ |z.1| := he'.trans_eq hl
  linarith
end
end Circuit
namespace Weights
noncomputable section
open Wall
lemma indexed {X:Type*} (l:List X) (n:ℕ) (he:l.length= n) :
    ∃ d:Fin n→ X,Finset.univ.toList.map d= l:=by
  let s:=(Finset.univ:Finset (Fin n)).toList
  have hs:s.length= n:=by simp [s]
  have hi (a:Fin n):s.idxOf a< l.length:=by
    rw [he.trans hs.symm,List.idxOf_lt_length_iff]
    simp [s]
  refine ⟨fun a↦l[s.idxOf a]'(hi a),?_⟩
  change s.map _= _
  apply List.ext_getElem (by simp [hs,he])
  intro i h₁ h₂
  have hx:i< s.length:=by omega
  have hy:s.Nodup:=Finset.nodup_toList _
  rw [List.getElem_map]
  simp [hy.idxOf_getElem i hx]
variable {X Y:Type} [Z2 X] [Z7 ℝ X]
  [Z2 Y] [Z7 ℝ Y]
lemma mix_pre (L:X →L[ℝ] Y) (d:List X) (v:Y→ℝ) (x:X) :
    mix d (v∘ L) x= mix (d.map L) v (L x):=by
  induction d generalizing x with
  | nil => rfl
  | cons a d ih => rw [List.map_cons,mix_cons,mix_cons,ih,ih,map_add]
end
end Weights
namespace Weights
noncomputable section
open Wall Saddle
variable {ι:Type} {G:Filter ι} {j n:ℕ} {q:ℕ→ℝ}
  {U V:ι→ Plane→ Plane→ℝ} {S:ι→ Set Plane} {p:ι→ Plane}
  {r R:ι→ℝ} {d:ι→ List Plane} {C B τ α L:ℝ}
def Load (G:Filter ι) (U:ι→ Plane→ Plane→ℝ) (S:ι→ Set Plane)
    (p:ι→ Plane) (d:ι→ List Plane) (r:ι→ℝ) (α B:ℝ) :=
  ∀ l:ℕ,0< l→∀ P:ℝ,0< P→∀ ε:ℝ,0<ε→∀ᶠ i in G,
    ∀ y∈ S i,∀ x∈ Z13 (p i) (P*r i),
      |mix ((d i).map (l • ·)) (U i y) x| ≤ (B+ε)*(l:ℝ)^α
def Ground (G:Filter ι) (U:ι→ Plane→ Plane→ℝ) (S:ι→ Set Plane)
    (p:ι→ Plane) (r R:ι→ℝ) (j:ℕ) (q:ℕ→ℝ) (τ C:ℝ) :=
  ∀ P:ℝ,0< P→∀ᶠ i in G,∀ y∈ S i,
    Ordinary (U i y) (Z13 (p i) (P*r i)) j (R i*r i) (C*(R i)^τ) q
lemma Ground.osc (h:Ground G U S p r R j q τ C)
    (hr:Z11 r G (𝓝[>] 0)) (hR:Z11 R G atTop) (hL:0< L)
    {P:ℝ} (hP:0< P) :
    ∀ᶠ i in G,∀ y∈ S i,
      Osc (U i y) (Z13 (p i) (P*r i)) j (L*r i) (R i/L) τ (C*L^τ) q:=by
  filter_upwards [h P hP,(tendsto_nhdsWithin_iff.mp hr).2,
    hR.eventually (Z27 L)] with i hi hr' hR' y hy
  have hp:0< r i:=hr'
  have h₁:1≤ R i/L:=(one_le_div hL).mpr hR'
  have ho:=hi y hy
  rw [show R i*r i= R i/L*(L*r i) by field_simp] at ho
  have h₂:1*(C*(R i)^τ)≤ C*L^τ*(R i/L)^τ:=by
    rw [one_mul,Z14,← Real.mul_rpow hL.le (by linarith),mul_div_cancel₀ _ hL.ne']
  simpa using ho.osc (mul_pos hL hp) h₁ Z21 h₂
lemma Ground.load {A:ι→ℝ}
    (h:Ground G U S p r R j q (q n) C) (hn:0< n) (hn':n≤ j+1)
    (hr:Z11 r G (𝓝[>] 0)) (hR:Z11 R G atTop)
    (ha:Z11 A G (𝓝 L)) (hL:0< L)
    (hd:∀ᶠ i in G,(d i).length= n∧∀ x∈ d i,‖x‖≤ A i*r i) :
    Load G U S p d r (q n) (C*L^(q n)):=by
  intro l hl P hP ε hε
  have hl':(0:ℝ)< l:=by exact_mod_cast hl
  have hv:=(ha.rpow_const (p:=q n) (.inl hL.ne')).const_mul C
  filter_upwards [h P hP,hd,(tendsto_nhdsWithin_iff.mp hr).2,
    ha.eventually (lt_mem_nhds hL),
    ((ha.const_mul (l:ℝ)).eventually (gt_mem_nhds (lt_add_one _))),
    hR.eventually (Z27 (l*L+1)),
    hv.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with i hi he hri hai ha' hR' hv' y hy x hx
  let e:=(d i).map (l • ·)
  have hlen:e.length= n:=(List.length_map _).trans he.1
  have hs:∀ a∈ e,‖a‖≤(l*A i)*r i:=by
    intro a he'
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp he'
    rw [Z14]
    exact norm_nsmul_le.trans (Z0 (he.2 b hb) hl'.le)
  have hb:=(hi y hy).mass (d:=e) (A:=1) (D:=C) hri (mul_pos hl' hai) (ha'.le.trans hR')
    Z21 hx (hlen.symm ▸ hn) (hlen.symm ▸ hn') hs (by rw [one_mul,hlen])
  simp only [one_mul,hlen,Real.mul_rpow hl'.le hai.le] at hb
  exact hb.trans (by rw [mul_comm ((l:ℝ)^(q n)),← Z14]; exact Z1 hv'.le (by positivity))
end
end Weights
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Wedge Wall Weights
variable {ι N:Type} [Fintype N] {G:Filter ι} {D h τ U M C L B α:ℝ}
  {j m:ℕ} {q:ℕ→ℝ} {t:ι→ Strip D h} {f:ι→ Cn 2→ℝ} {p:ι→ Plane}
  {d:ι→ N→ Plane} {d₁:ι→ N→ℂ} {r a:ι→ℝ} {w:ι→ℂ}
  {b:ι→ Plane} {z:Plane} {s:Bool} {k:ℕ} {S:ι→ Set Plane}
def Strip.view (t:Strip D h) (f:Cn 2→ℝ) (y x:Plane):=f (t.image y x)
def Strip.ship (t:Strip D h) (s:Bool) (k:ℕ) (p:Plane) (l:List Plane) :=
  l.map (Z3 ℝ ((t.fly s)^[k]) p)
def Charge (G:Filter ι) (t:ι→ Strip D h) (f:ι→ Cn 2→ℝ)
    (S:ι→ Set Plane) (p:ι→ Plane) (d:ι→ N→ Plane) (r:ι→ℝ)
    (s:Bool) (k:ℕ) (α B:ℝ) :=
  Load G (fun i↦(t i).view (f i)) S (fun i↦((t i).fly s)^[k] (p i))
    (fun i↦(t i).ship s k (p i) (Finset.univ.toList.map (d i))) r α B
lemma split_bound (v:ℂ):‖splitC v‖≤‖v‖ :=
  (splitC.le_of_opNorm_le splitC_le v).trans_eq (one_mul _)
lemma split_close {v w:ℂ} {P:ℝ} (h:v∈ Z13 w P) :
    splitC v∈ Z13 (splitC w) P:=by
  rw [Z17,Z5,← map_sub]
  exact (split_bound _).trans (by simpa [Z17,Z5] using h)
lemma Strip.view_split (t:Strip D h) (f:Cn 2→ℝ) (y:Plane) :
    scan t.X t.G t.o f y= t.view f y∘ splitC:=by
  ext1 x
  simp [scan,view,image,ψ,unite_split]
lemma osc_split {V:Plane→ℝ} {w:ℂ} {P r R:ℝ}
    (h:Osc V (Z13 (splitC w) P) j r R τ C q) :
    Osc (V∘ splitC) (Z13 w P) j r R τ C q:=by
  intro x hx l hl hl' ε hε hε' hs
  rw [mix_pre]
  simpa using h _ (split_close hx) (l.map splitC) (by simpa) (by simpa) ε hε hε'
    (by
      intro a ha
      obtain ⟨v,hv,rfl⟩:=List.mem_map.mp ha
      exact (split_bound v).trans (hs _ hv))
lemma Charge.profit [DecidableEq N] (a:Charge G t f S p d r s k α B)
    (hr:Z11 r G (𝓝[>] 0)) (hU:0< U)
    (hS:∀ᶠ i in G,∀ y,‖y-z‖≤ U→ y∈ S i) :
    Profit G t f p d s k z B:=by
  refine ⟨U,hU,fun ε hε ↦ ?_⟩
  filter_upwards [a 1 Nat.zero_lt_one 1 one_pos ε hε,hS,
    (tendsto_nhdsWithin_iff.mp hr).2] with i hi hs hi' y hy
  have hp:0< r i:=hi'
  have hv:=hi y (hs y hy) _ (mem_closedBall_self (by positivity))
  rw [Wedge.linear,Strip.view_split,mix_pre]
  simpa [Strip.ship,List.map_map,Function.comp_def,Strip.crosses_der,Strip.crosses,
    split_unite] using hv
lemma Crossing.load (h₀:Crossing G (fun i↦(t i).crosses s k) p d r j q τ L w d₁)
    (ht:Charge G t f S p d r s k α B) {n:ℕ} (hn:0< n)
    {P ε:ℝ} (hP:0< P) (hε:0<ε) :
    ∀ᶠ i in G,∀ y∈ S i,∀ v∈ Z13 (w i) (P*(L*r i)),
      |mix (Finset.univ.toList.map (fun e↦n•((L*r i)• d₁ i e)))
        (scan (t i).X (t i).G (t i).o (f i) y) v| ≤ (B+ε)*(n:ℝ)^α:=by
  have hL:0< L:=by linarith [h₀.size]
  filter_upwards [ht n hn _ (mul_pos hP hL) ε hε,h₀.pass.fit] with i hi he y hy v hv
  have hx:=split_close hv
  rw [← he.1,Strip.crosses,split_unite,← Z14] at hx
  rw [Strip.view_split,mix_pre]
  simp only [List.map_map,Function.comp_def,← he.2,Strip.crosses_der,map_nsmul,split_unite]
  simpa only [Strip.ship,List.map_map,Function.comp_def] using hi y hy _ hx
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Wedge Wall Weights
variable {ι N:Type} [Fintype N] {G:Filter ι} {D h τ U M C L B α:ℝ}
  {j m:ℕ} {q:ℕ→ℝ} {t:ι→ Strip D h} {f:ι→ Cn 2→ℝ} {p:ι→ Plane}
  {d:ι→ N→ Plane} {d₁:ι→ N→ℂ} {r a:ι→ℝ} {w:ι→ℂ}
  {b:ι→ Plane} {z:Plane} {s:Bool} {k:ℕ} {S:ι→ Set Plane}
def Prices (G:Filter ι) (t:ι→ Strip D h) (f:ι→ Cn 2→ℝ)
    (S:ι→ Set Plane) (p:ι→ Plane) (r:ι→ℝ) (j n:ℕ) (q:ℕ→ℝ) (τ:ℝ) :=
  ∀ L:ℝ,1≤ L→∃ C:ℝ,0≤ C∧∀ P:ℝ,0< P→∀ᶠ i in G,
    ∃ R Λ:ℝ,(1≤ R∧1≤Λ∧ R*(Λ*(L*r i))≤1)∧∀ y∈ S i,
      Zone y∧ Osc ((t i).view (f i) y) (Z13 (p i) (P*r i)) j (L*r i) R τ C q ∧
      ∀ v:ℂ,‖v‖≤3→∀ k:ℕ,k≤2^n →
        Z6 ℝ k ((t i).force (f i) y) v ∧
        ‖Z10 ℝ k ((t i).force (f i) y) v‖≤ C*R^τ*Λ^k
lemma Crossing.evidence (h₀:Crossing G (fun i↦(t i).crosses s k) p d r j q τ L w d₁)
    (ht:Charge G t f S p d r s k α B) (hb:0≤ B) (hα:α< Fintype.card N)
    (hc:Prices G t f S (fun i↦((t i).fly s)^[k] (p i)) r j (Fintype.card N) q τ)
    (hτ:τ≤ Fintype.card N) (hf:∀ᶠ i in G,Z4 ℝ ∞ (f i))
    (ha:∀ᶠ i in G,a i∈ Icc 0 1) (hw:Z11 (fun i↦a i/ r i) G atTop)
    (hU:0< U) (hu:U≤1) (hS:∀ᶠ i in G,∀ y,‖y-z‖≤ U→ b i+ a i• y∈ S i) :
    Evidence G t f a b (fun i↦L*r i) w d₁ z τ j q:=by
  have hL:0< L:=by linarith [h₀.size]
  obtain ⟨C,hC,hc⟩:=hc L h₀.size
  have hr:=h₀.pass.scale.mono_right nhdsWithin_le_nhds
  refine ⟨hτ,U,4*(B+1),C,hU,hu,by positivity,hC,
    ⟨h₀.pass.scale,?_,ha,hf,h₀.steps,?_⟩,α,B+1,hα,?_⟩
  · simpa only [div_div_eq_mul_div,div_div,mul_comm L] using
      hw.atTop_div_const hL
  · intro P hp
    refine ⟨C,hC,?_⟩
    have hsmall:=(hr.const_mul P).eventually (gt_mem_nhds
      (show P*0<1/20 by norm_num))
    filter_upwards [h₀.load ht (n:=1) Nat.zero_lt_one hp one_pos,hS,hsmall,h₀.pass.fit,
      hc _ (mul_pos hp hL)] with i hm hs he heq hi
    obtain ⟨R,Λ,he',hi⟩:=hi
    have hv:‖w i‖+ P*(L*r i)≤3:=by linarith [h₀.mark i]
    refine ⟨hv,R,Λ,he',?_⟩
    intro y hy
    obtain ⟨hz,ho,hf⟩:=hi _ (hs _ hy)
    refine ⟨hz,?_,?_⟩
    · unfold Strip.pull zoom
      rw [Strip.view_split,Z14 P] at *
      exact osc_split (by rwa [← heq.1,Strip.crosses,split_unite])
    intro v hvm
    have hv':‖v‖≤3:=by
      rw [Z17] at hvm
      rw [Z5] at hvm
      linarith [norm_sub_norm_le v (w i)]
    refine ⟨?_,hf v hv'⟩
    unfold Strip.pull zoom
    rw [show (4*(B+1))/4= B+1 by ring]
    simpa using hm _ (hs y hy) v hvm
  · intro n hn
    filter_upwards [h₀.load ht hn one_pos one_pos,hS,
      (tendsto_nhdsWithin_iff.mp h₀.pass.scale).2] with i hi hs hr' y hy
    exact hi _ (hs y hy) _ (mem_closedBall_self (Z31 Z21 (le_of_lt hr')))
def Driven (G:Filter ι) (t:ι→ Strip D h) (f:ι→ Cn 2→ℝ)
    (Λ A:ι→ℝ) (n:ℕ) :=
  ∀ᶠ i in G,∀ y,Zone y→∀ v:ℂ,‖v‖≤3→∀ k:ℕ,k≤2^n →
    Z6 ℝ k ((t i).force (f i) y) v ∧
      ‖Z10 ℝ k ((t i).force (f i) y) v‖≤ A i*(Λ i)^k
lemma prices_of_ground {R Λ:ι→ℝ} {n:ℕ}
    (ho:Ground G (fun i↦(t i).view (f i)) S p r R j q τ C)
    (hf:Driven G t f Λ (fun i↦C*(R i)^τ) n)
    (hC:0≤ C) (hr:Z11 r G (𝓝[>] 0)) (hR:Z11 R G atTop)
    (hΛ:∀ᶠ i in G,1≤Λ i∧ R i*(Λ i*r i)≤1)
    (hz:∀ᶠ i in G,∀ y∈ S i,Zone y) :
    Prices G t f S p r j n q τ:=by
  intro L hL
  have hl:=zero_lt_one.trans_le hL
  refine ⟨C*L^τ,by positivity,fun P hP ↦ ?_⟩
  filter_upwards [ho.osc hr hR hl hP,hR.eventually (Z27 L),hΛ,hf,hz]
    with i hi hri hh he hzi
  have h₁:=zero_lt_one.trans_le (hL.trans hri)
  refine ⟨R i/L,Λ i,⟨(one_le_div hl).mpr hri,hh.1,?_⟩,?_⟩
  · rw [show R i/L*(Λ i*(L*r i))= R i*(Λ i*r i) by field_simp]
    exact hh.2
  intro y hy
  refine ⟨hzi y hy,hi y hy,?_⟩
  rw [Z14 C,← Real.mul_rpow hl.le (by positivity),mul_div_cancel₀ _ hl.ne']
  exact he _ (hzi y hy)
end
end Circuit
namespace Weights
noncomputable section
open Wall Saddle
variable {ι:Type} {G:Filter ι} {j n:ℕ} {q:ℕ→ℝ}
  {U:ι→ Plane→ Plane→ℝ} {S:ι→ Set Plane} {p:ι→ Plane}
  {r R A:ι→ℝ} {d:ι→ List Plane} {C B τ α L:ℝ}
def Due (G:Filter ι) (U:ι→ Plane→ Plane→ℝ) (S:ι→ Set Plane)
    (p:ι→ Plane) (d:ι→ List Plane) (r:ι→ℝ) (B:ℝ) :=
  ∀ P:ℝ,0< P→∀ ε:ℝ,0<ε→∀ᶠ i in G,∀ y∈ S i,
    ∀ x∈ Z13 (p i) (P*r i),|mix (d i) (U i y) x| ≤ B+ε
lemma Due.scale (h:Due G U S p d (fun i↦A i*r i) B)
    (hr:Z11 r G (𝓝[>] 0)) (ha:Z11 A G (𝓝 L)) (hl:0< L) :
    Due G U S p d r B:=by
  intro P hP ε hε
  filter_upwards [h _ (div_pos hP (half_pos hl)) ε hε,ha.eventually (lt_mem_nhds
    (half_lt_self hl)),(tendsto_nhdsWithin_iff.mp hr).2] with i hi he hr' y hy x hx
  refine hi y hy x (closedBall_subset_closedBall ?_ hx)
  rw [← Z14]
  apply Z1 _ (le_of_lt hr')
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (half_pos hl)).mpr (Z0 he.le hP.le)
lemma Ground.scale (h:Ground G U S p r R j q τ C) (hC:0≤ C)
    (hr:Z11 r G (𝓝[>] 0)) (hR:Z11 R G atTop)
    (ha:Z11 A G (𝓝 L)) (hl:0< L) :
    Z11 (fun i↦A i*r i) G (𝓝[>] 0)∧ Z11 (fun i↦R i/A i) G atTop ∧
    ∃ D:ℝ,0≤ D∧ Ground G U S p (fun i↦A i*r i) (fun i↦R i/A i) j q τ D:=by
  obtain ⟨hr₀,hr₁⟩:=tendsto_nhdsWithin_iff.mp hr
  have h₁:=ha.eventually (lt_mem_nhds hl)
  refine ⟨tendsto_nhdsWithin_iff.mpr ⟨by simpa using ha.mul hr₀,?_⟩,?_,C*L^τ+1,by positivity,?_⟩
  · filter_upwards [hr₁,h₁] with i hi he using mul_pos he hi
  · simpa only [div_eq_mul_inv] using hR.atTop_mul_pos (inv_pos.mpr hl) (ha.inv₀ hl.ne')
  intro P hP
  have hv:=((ha.rpow_const (p:=τ) (.inl hl.ne')).const_mul C).eventually
    (gt_mem_nhds (lt_add_one _))
  filter_upwards [h _ (mul_pos hP (show 0< L+1 by positivity)),hv,h₁,hr₁,
    hR.eventually (eventually_gt_atTop 0),ha.eventually (gt_mem_nhds (lt_add_one _))]
    with i hi he ha' hr' hri hx y hy x hxx d hd hj ε hε hε' hs
  rw [show R i/ A i*(A i* r i)= R i* r i by field_simp] at hε' ⊢
  have hzx:=closedBall_subset_closedBall (show P*(A i*r i)≤ P*(L+1)*r i by
    rw [← Z14]; exact Z1
      (Z0 hx.le hP.le) (le_of_lt hr')) hxx
  refine (hi y hy x hzx d hd hj ε hε hε' hs).trans ?_
  rw [show R i^τ= A i^τ*(R i/A i)^τ by
    rw [← Real.mul_rpow ha'.le (by positivity),mul_div_cancel₀ _ ha'.ne'],← Z14]
  exact Z1 he.le (by positivity)
end
end Weights
namespace Weights
noncomputable section
open Wall Saddle
variable {ι:Type} {G:Filter ι} {j n:ℕ} {q:ℕ→ℝ}
  {U:ι→ Plane→ Plane→ℝ} {S:ι→ Set Plane} {p:ι→ Plane}
  {r R E M A:ι→ℝ} {d:ι→ List Plane} {C K B τ γ α t s h L:ℝ}
  {u v:ι→ Plane→ℝ} {F:ι→ Plane→ Plane}
def Pairs (G:Filter ι) (U:ι→ Plane→ Plane→ℝ) (S:ι→ Set Plane)
    (p:ι→ Plane) (r R:ι→ℝ) (u v:ι→ Plane→ℝ) (n:ℕ) (t:ℝ) (E:ι→ℝ) :=
  ∀ P:ℝ,0< P→∀ᶠ i in G,∀ y∈ S i,∀ x∈ Z13 (p i) (P*r i),
    Mixed (U i y) x (ray (u i) x) (other (v i) x) n (R i*r i) t (E i)
def Singles (G:Filter ι) (U:ι→ Plane→ Plane→ℝ) (S:ι→ Set Plane)
    (p:ι→ Plane) (r R:ι→ℝ) (F:ι→ Plane→ Plane)
    (u:ι→ Plane→ℝ) (n:ℕ) (s:ℝ) (M:ι→ℝ) :=
  ∀ P:ℝ,0< P→∀ᶠ i in G,∀ y∈ S i,∀ x∈ Z13 (p i) (P*r i),
    Stays (F i) (215/100) x→ Pure (U i y) x (ray (u i) x) n (R i*r i) s (M i)
lemma Ground.mixed (a:Ground G U S p r R j q τ C)
    (hg:Grades n j q τ γ α) (hC:0≤ C)
    (hr:Z11 r G (𝓝[>] 0)) (hR:Z11 R G atTop)
    (hw:∀ᶠ i in G,R i*r i≤1)
    (hx:∀ᶠ i in G,Axes (u i) (v i) (215/100) K∧‖p i‖≤206/100)
    (he:Pairs G U S p r R u v n t E)
    (hd:∀ ε:ℝ,0<ε→∀ᶠ i in G,∃ a b l,
      d i=(b• other (v i) (p i))::(a• ray (u i) (p i))::l ∧
      l.length+2= n∧(∀ y∈ l,‖y‖≤ r i) ∧
      0 < |a| ∧ 0 < |b| ∧ |a| ≤ r i ∧ |b| ≤ r i ∧
      E i≤(B+ε)*weight t (R i) (|a|/r i) (|b|/r i)) :
    Due G U S p d r B:=by
  intro P hP ε hε
  let T:=max 1 (K*P)
  have hT:1≤ T:=Z24 _ _
  have hT':0< T:=zero_lt_one.trans_le hT
  let Q:=(n+1:ℝ)*T+ P
  have hQ:0< Q:=by unfold Q; positivity
  have hdec:=decay (A:=2*(2*T)^n*C) (B:=0) hg hr hR Z25
  have hr₀:=hr.mono_right nhdsWithin_le_nhds
  filter_upwards [a.osc hr hR one_pos hQ,he P hP,hw,hx,hd _ (half_pos hε),
    (tendsto_nhdsWithin_iff.mp hr).2,hR.eventually (Z27 1),
    (hr₀.const_mul P).eventually (gt_mem_nhds (show P*0<1/20 by norm_num)),
    hdec.eventually (gt_mem_nhds (half_pos hε))]
    with i ho he hi hx hd hr' hR' hp hc y hy x hz
  simp only [one_mul,div_one,Real.one_rpow,mul_one] at ho
  obtain ⟨a,b,l,hd,hl,hs,ha,hb,ha',hb',hw'⟩:=hd
  have hz':=mem_closedBall.mp hz
  have hzx:‖x‖≤215/100:=by
    rw [Z5] at hz'
    linarith [norm_sub_norm_le x (p i),hx.2]
  have hS:∀ w,‖w-x‖≤(n+1:ℝ)*(T*r i)→ w∈ Z13 (p i) (Q*r i):=by
    intro w hw
    rw [Z17]
    have hm:=dist_triangle w x (p i)
    rw [Z5 w x] at hm
    unfold Q
    linarith
  have H:=mixed_shift hg hx.1 hr' hR' hi Z21 hC hT (Z26 _ _)
    (hx.2.trans (by norm_num)) hzx ((dist_comm _ _).le.trans hz')
    hl hs ha hb ha' hb' (he y hy x hz) (by simpa only [one_mul] using hw')
    (by simpa only [one_mul] using ho y hy) hS
  rw [hd]
  simp only [one_mul] at H
  linarith
lemma scale_local {T:ι→ Plane→ Plane→ℝ→ Prop}
    (e:∀ P:ℝ,0< P→∀ᶠ i in G,∀ y∈ S i,∀ x∈ Z13 (p i) (P*r i),T i y x (R i*r i))
    (hr:Z11 r G (𝓝[>] 0)) (ha:Z11 A G (𝓝 L)) (hl:0< L) :
    ∀ P:ℝ,0< P→∀ᶠ i in G,∀ y∈ S i,∀ x∈ Z13 (p i) (P*(A i*r i)),
      T i y x (R i/ A i*(A i*r i)):=by
  intro P hP
  filter_upwards [e _ (mul_pos hP (show 0< L+1 by positivity)),ha.eventually (lt_mem_nhds hl),
    ha.eventually (gt_mem_nhds (lt_add_one _)),(tendsto_nhdsWithin_iff.mp hr).2]
    with i hi hp he hri y hy x hx
  rw [show R i/A i*(A i*r i)= R i*r i by field_simp]
  refine hi y hy _ (closedBall_subset_closedBall ?_ hx)
  rw [← Z14]
  exact Z1 (Z0 he.le hP.le) (le_of_lt hri)
lemma Pairs.scale (e:Pairs G U S p r R u v n t E)
    (hr:Z11 r G (𝓝[>] 0)) (ha:Z11 A G (𝓝 L)) (hl:0< L) :
    Pairs G U S p (fun i↦A i*r i) (fun i↦R i/A i) u v n t E:=by
  exact scale_local (T:=fun i y x H ↦
    Mixed (U i y) x (ray (u i) x) (other (v i) x) n H t (E i)) e hr ha hl
lemma Singles.scale (e:Singles G U S p r R F u n s M)
    (hr:Z11 r G (𝓝[>] 0)) (ha:Z11 A G (𝓝 L)) (hl:0< L) :
    Singles G U S p (fun i↦A i*r i) (fun i↦R i/A i) F u n s M:=by
  exact scale_local (T:=fun i y x H↦Stays (F i) (215/100) x →
    Pure (U i y) x (ray (u i) x) n H s (M i)) e hr ha hl
lemma Ground.pure {J:ℝ} (a:Ground G U S p r R j q τ C)
    (hg:Grades n j q τ γ α) (hn:3≤ n) (hC:0≤ C) (hJ:0≤ J)
    (hr:Z11 r G (𝓝[>] 0)) (hR:Z11 R G atTop) (hst:s< t)
    (hw:∀ᶠ i in G,R i*r i≤1)
    (hx:∀ᶠ i in G,Axes (u i) (v i) (215/100) K∧ Model (F i) (215/100) h ∧
      Stays (F i) (215/100) (p i)∧‖p i‖≤206/100)
    (he:Pairs G U S p r R u v n t E) (hm:Singles G U S p r R F u n s M)
    (hE:∀ᶠ i in G,E i≤ J*(R i)^s)
    (hd:∀ ε:ℝ,0<ε→∀ᶠ i in G,∃ l:List ℝ,
      d i= l.map (· • ray (u i) (p i))∧ l.length= n∧(∀ y∈ l,|y| ≤ r i) ∧
      M i≤(B+ε)*(R i)^s) :
    Due G U S p d r B:=by
  intro P hP ε hε
  let L:=2+2*P
  have hL:2≤ L:=by unfold L; linarith
  have hL':0< L:=by linarith
  let T:=max 1 (K*L^2)
  have hT:1≤ T:=Z24 _ _
  have hT':0< T:=zero_lt_one.trans_le hT
  let Q:=(n+1:ℝ)*T+2*L
  have hQ:0< Q:=by unfold Q; positivity
  have hdec:=decay (A:=edgeCost n T*C) (B:=3*J*L^t) hg hr hR hst
  have hr₀:=hr.mono_right nhdsWithin_le_nhds
  filter_upwards [a.osc hr hR one_pos hQ,he L hL',hm L hL',hw,hx,hE,hd _ (half_pos hε),
    (tendsto_nhdsWithin_iff.mp hr).2,hR.eventually (Z27 L),
    (hr₀.const_mul L).eventually (gt_mem_nhds (show L*0<1/20 by norm_num)),
    hdec.eventually (gt_mem_nhds (half_pos hε))]
    with i ho he hm hi hx hE hd hr' hR' hp hc y hy x hz
  simp only [one_mul,div_one,Real.one_rpow,mul_one] at ho
  obtain ⟨l,hd,hl,hs,hw'⟩:=hd
  obtain ⟨hk,hf,hx,hp'⟩:=hx
  have h₁ : |(p i).1| + L*r i≤215/100:=by
    have hf:=norm_fst_le (p i)
    rw [Real.norm_eq_abs] at hf
    linarith
  have h₂:2*‖x-p i‖≤ L*r i:=by
    rw [Z17,Z5] at hz
    have:0< r i:=hr'
    unfold L
    linarith
  have H:=pure_shift hg hk hf hr' hi Z21 hC hJ hT hL hR' (Z26 _ _)
    hx h₁ h₂ hl hn hs (fun z hz hz'↦⟨hm y hy z hz' hz,he y hy z hz'⟩)
    (by simpa only [one_mul] using hw') (by simpa only [one_mul] using hE)
    (by simpa only [one_mul] using ho y hy)
    (fun z hz↦mem_closedBall.mpr (by rwa [Z5]))
  rw [hd]
  simp only [one_mul] at H
  linarith
end
end Weights
namespace Weights
noncomputable section
open Wall Saddle
variable {ι:Type} {G:Filter ι} {j n:ℕ} {q:ℕ→ℝ}
  {U:ι→ Plane→ Plane→ℝ} {S:ι→ Set Plane} {p:ι→ Plane}
  {r R E M A:ι→ℝ} {d:ι→ List Plane} {C K B τ γ α t s h L:ℝ}
  {u v:ι→ Plane→ℝ} {F:ι→ Plane→ Plane}
structure Basis (G:Filter ι) (U:ι→ Plane→ Plane→ℝ) (S:ι→ Set Plane)
    (p:ι→ Plane) (r R:ι→ℝ) (u v:ι→ Plane→ℝ) (K:ℝ)
    (n j:ℕ) (q:ℕ→ℝ) (τ:ℝ):Prop where
  grade:∃ γ α,Grades n j q τ γ α
  scale:Z11 r G (𝓝[>] 0)
  large:Z11 R G atTop
  small:∀ᶠ i in G,R i*r i≤1
  axes:∀ᶠ i in G,Axes (u i) (v i) (215/100) K∧‖p i‖≤206/100
  low:∃ C,0≤ C∧ Ground G U S p r R j q τ C
lemma Basis.chain (a:Basis G U S p r R u v K n j q τ)
    (ha:Z11 A G (𝓝 L)) (hl:0< L) :
    Basis G U S p (fun i↦A i*r i) (fun i↦R i/A i) u v K n j q τ:=by
  obtain ⟨C,hC,h⟩:=a.low
  obtain ⟨hr,hR,hg⟩:=h.scale hC a.scale a.large ha hl
  refine ⟨a.grade,hr,hR,?_,a.axes,hg⟩
  filter_upwards [a.small,ha.eventually (lt_mem_nhds hl)] with i hi hei
  rwa [show R i/A i*(A i*r i)= R i*r i by field_simp]
lemma Basis.duo (g:Basis G U S p r R u v K n j q τ)
    (he:Pairs G U S p r R u v n t E)
    (ha:Z11 A G (𝓝 L)) (hl:0< L)
    (hd:∀ ε:ℝ,0<ε→∀ᶠ i in G,∃ a b l,
      d i=(b• other (v i) (p i))::(a• ray (u i) (p i))::l ∧
      l.length+2= n∧(∀ y∈ l,‖y‖≤ A i*r i) ∧
      0 < |a| ∧ 0 < |b| ∧ |a| ≤ A i*r i ∧ |b| ≤ A i*r i ∧
      E i≤(B+ε)*weight t (R i/A i) (|a|/(A i*r i)) (|b|/(A i*r i))) :
    Load G U S p d r t B:=by
  intro m hm
  have hp:0<(m:ℝ):=by exact_mod_cast hm
  have hc:=ha.const_mul (m:ℝ)
  have hl':=mul_pos hp hl
  have f:=g.chain hc hl'
  obtain ⟨γ,α,hg⟩:=f.grade
  obtain ⟨C,hC,h⟩:=f.low
  have hdue:Due G U S p (fun i↦(d i).map (m • ·)) (fun i↦m*A i*r i) (B*(m:ℝ)^t):=by
    apply h.mixed hg hC f.scale f.large f.small f.axes (he.scale g.scale hc hl')
    intro ε hε
    filter_upwards [hd _ (div_pos hε (Real.rpow_pos_of_pos hp t)),
      g.large.eventually (eventually_gt_atTop 0),ha.eventually (lt_mem_nhds hl)]
      with i hi hr' hai
    obtain ⟨a,b,l,hd,hn,hs,hx,hy,hx',hy',hw⟩:=hi
    refine ⟨m*a,m*b,l.map (m • ·),?_,by simpa using hn,?_,?_,?_,?_,?_,?_⟩
    · rw [hd,List.map_cons,List.map_cons,← Nat.cast_smul_eq_nsmul ℝ,
        ← Nat.cast_smul_eq_nsmul ℝ m (a• _),smul_smul,smul_smul]
    · intro y hy
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hy
      rw [Z14]
      exact norm_nsmul_le.trans (Z0 (hs _ hx) hp.le)
    · rw [abs_mul,Z23 hp]; positivity
    · rw [abs_mul,Z23 hp]; positivity
    · rw [abs_mul,Z23 hp,Z14]; gcongr
    · rw [abs_mul,Z23 hp,Z14]; gcongr
    · rw [weight_dilate (div_pos hr' hai) hp] at hw
      rw [abs_mul,Z23 hp,abs_mul,Z23 hp,Z14 (m:ℝ),mul_div_mul_left _ _ hp.ne',
        mul_div_mul_left _ _ hp.ne',mul_comm (m:ℝ) (A i),← div_div]
      rwa [← Z14,add_mul,div_mul_cancel₀ _ (Real.rpow_pos_of_pos hp t).ne'] at hw
  intro P hP ε hε
  rw [add_mul]
  exact hdue.scale g.scale hc hl' P hP _ (mul_pos hε (Real.rpow_pos_of_pos hp t))
lemma Basis.solo {J:ℝ} (g:Basis G U S p r R u v K n j q τ)
    (hn:3≤ n) (hst:s< t)
    (hf:∀ᶠ i in G,Model (F i) (215/100) h∧ Stays (F i) (215/100) (p i))
    (he:Pairs G U S p r R u v n t E) (hm:Singles G U S p r R F u n s M)
    (ha:Z11 A G (𝓝 L)) (hl:0< L)
    (hJ:0≤ J) (hE:∀ᶠ i in G,E i≤ J*(R i/A i)^s)
    (hd:∀ ε:ℝ,0<ε→∀ᶠ i in G,∃ l:List ℝ,
      d i= l.map (· • ray (u i) (p i))∧ l.length= n∧(∀ x∈ l,|x| ≤ A i*r i) ∧
      M i≤(B+ε)*(R i/A i)^s) :
    Load G U S p d r s B:=by
  intro m hm'
  have hp:0<(m:ℝ):=by exact_mod_cast hm'
  have hc:=ha.const_mul (m:ℝ)
  have hl':=mul_pos hp hl
  have f:=g.chain hc hl'
  obtain ⟨γ,α,hg⟩:=f.grade
  obtain ⟨C,hC,ho⟩:=f.low
  have hpow:∀ᶠ i in G,(R i/A i)^s=(m:ℝ)^s*(R i/(m*A i))^s:=by
    filter_upwards [g.large.eventually (eventually_gt_atTop 0),
      ha.eventually (lt_mem_nhds hl)] with i hi hai
    rw [← Real.mul_rpow hp.le (by positivity),← mul_div_assoc,mul_div_mul_left _ _ hp.ne']
  have hdue:Due G U S p (fun i↦(d i).map (m • ·)) (fun i↦m*A i*r i) (B*(m:ℝ)^s):=by
    apply ho.pure (K:=K) (h:=h) hg hn hC (show 0≤ J*(m:ℝ)^s by positivity) f.scale f.large hst f.small _
      (he.scale g.scale hc hl') (hm.scale g.scale hc hl') _
    · intro ε hε
      filter_upwards [hd _ (div_pos hε (Real.rpow_pos_of_pos hp s)),hpow] with i hi hi'
      obtain ⟨l,hd,hn,hs,hw⟩:=hi
      refine ⟨l.map (fun x↦(m:ℝ)*x),?_,by simpa,?_,?_⟩
      · rw [hd,List.map_map,List.map_map]
        exact List.map_congr_left fun x _↦by
          simp only [Function.comp_def,mul_smul,Nat.cast_smul_eq_nsmul]
      · intro y hy
        obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hy
        rw [abs_mul,Z23 hp,Z14]
        exact Z0 (hs _ hx) hp.le
      · rwa [hi',← Z14,add_mul,div_mul_cancel₀ _ (Real.rpow_pos_of_pos hp s).ne'] at hw
    · filter_upwards [f.axes,hf] with i hi hj using ⟨hi.1,hj.1,hj.2,hi.2⟩
    · filter_upwards [hE,hpow] with i hi hj
      rwa [hj,← Z14] at hi
  intro P hP ε hε
  rw [add_mul]
  exact hdue.scale g.scale hc hl' P hP _ (mul_pos hε (Real.rpow_pos_of_pos hp s))
end
end Weights
namespace Weights
noncomputable section
open Wall Saddle Real
variable {ι:Type} {G:Filter ι} {j n:ℕ} {q:ℕ→ℝ}
  {U:ι→ Plane→ Plane→ℝ} {S:ι→ Set Plane} {p w:ι→ Plane}
  {r R E M z:ι→ℝ} {d:ι→ List Plane} {C K B τ t s h L:ℝ}
  {u v:ι→ Plane→ℝ} {F:ι→ Plane→ Plane} {A:ι→ Plane →L[ℝ] Plane}
lemma Ground.first (a:Ground G U S w r R j q (q n) C) (hn:0< n) (hn':n≤ j+1)
    (hr:Z11 r G (𝓝[>] 0)) (hR:Z11 R G atTop)
    (hz:Z11 z G (𝓝 L)) (hs:∀ᶠ i in G,Stretch (A i) (u i) (v i) (p i) (w i) B (z i))
    (hd:∀ᶠ i in G,(d i).length= n∧∀ y∈ d i,‖y‖≤ r i) :
    Load G U S w (fun i↦(d i).map (A i)) r (q n)
      (C*exp (q n*(3+B))*exp (q n*|L|)):=by
  rw [Z14,← exp_add,← mul_add,mul_comm (q n),exp_mul]
  apply a.load hn hn' hr hR (hz.abs.const_add (3+B)).rexp (exp_pos _)
  filter_upwards [hs,hd] with i hi hdi
  exact ⟨(List.length_map _).trans hdi.1,carry_ordinary hi hdi.2⟩
lemma Basis.second (a:Basis G U S w r R u v K n j q τ)
    (he:Pairs G U S w r R u v n t E)
    (hz:Z11 z G (𝓝 L)) (hs:∀ᶠ i in G,Stretch (A i) (u i) (v i) (p i) (w i) B (z i))
    (hC:0≤ C)
    (hd:∀ᶠ i in G,∃ a b l,d i=(b• other (v i) (p i))::(a• ray (u i) (p i))::l ∧
      l.length+2= n∧(∀ y∈ l,‖y‖≤ r i) ∧
      0 < |a| ∧ 0 < |b| ∧ |a| ≤ r i ∧ |b| ≤ r i ∧
      E i≤ C*weight t (R i) (|a|/r i) (|b|/r i)) :
    Load G U S w (fun i↦(d i).map (A i)) r t
      (C*exp ((t-0.02)*(3+B)+0.02*B)*exp ((t-0.02)*|L|)):=by
  rw [Z14,← exp_add,show (t-0.02)*(3+B)+0.02*B+(t-0.02)*|L| =
    (t-0.02)*(3+B+|L|)+0.02*B by ring]
  have hv:=hz.abs.const_add (3+B)
  apply a.duo he hv.rexp (exp_pos _)
  intro ε hε
  have ht:=(((hv.const_mul (t-0.02)).add_const (0.02*B)).rexp.const_mul C)
  filter_upwards [hd,hs,a.large.eventually (eventually_gt_atTop 0),
    (tendsto_nhdsWithin_iff.mp a.scale).2,ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))]
    with i hi hsi hRi hri hw
  obtain ⟨x,y,l,hd,hn,hl,hx,hy,hx',hy',hh⟩:=hi
  obtain ⟨x',y',he',hs',hx'',hy'',hx₁,hy₁,he⟩:=carry_two hsi hri hRi hl hx hy hx' hy' t
  refine ⟨x',y',l.map (A i),hd ▸ he',by simpa using hn,hs',hx'',hy'',hx₁,hy₁,?_⟩
  rw [mul_div_mul_right _ _ (ne_of_gt hri)] at he
  refine hh.trans ((Z0 he hC).trans ?_)
  rw [← Z14]
  exact Z1 hw.le weight_pos.le
lemma Basis.third (a:Basis G U S w r R u v K n j q τ)
    (hn:3≤ n) (hst:s< t)
    (hf:∀ᶠ i in G,Model (F i) (215/100) h∧ Stays (F i) (215/100) (w i))
    (he:Pairs G U S w r R u v n t E) (hm:Singles G U S w r R F u n s M)
    (hz:Z11 z G (𝓝 L)) (hs:∀ᶠ i in G,Stretch (A i) (u i) (v i) (p i) (w i) B (z i))
    (hC:0≤ C)
    (hd:∀ᶠ i in G,∃ l:List ℝ,
      d i= l.map (· • ray (u i) (p i))∧ l.length= n∧(∀ x∈ l,|x| ≤ r i) ∧
      E i≤ C*(R i)^s∧ M i≤ C*(R i)^s) :
    Load G U S w (fun i↦(d i).map (A i)) r s
      (C*exp (s*B)*exp (s*L)):=by
  rw [Z14,← exp_add,← mul_add]
  have hv:=hz.const_add B
  have hprice:∀ ε:ℝ,0<ε→∀ᶠ i in G,
      C*(R i)^s≤(C*exp (s*(B+L))+ε)*(R i/exp (B+z i))^s:=by
    intro ε hε
    have ht:=(hv.const_mul s).rexp.const_mul C
    filter_upwards [a.large.eventually (eventually_gt_atTop 0),
      ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with i hi he'
    rw [carry_scale (t:=s) one_pos hi (B+z i),mul_one,mul_one,← Z14]
    exact Z1 he'.le (by positivity)
  refine a.solo hn hst hf he hm hv.rexp (exp_pos _) (J:=C*exp (s*(B+L))+1)
    (by positivity) ?_ ?_
  · filter_upwards [hd,hprice _ one_pos] with i hi hi'
    obtain ⟨l,_,_,_,he,_⟩:=hi
    exact he.trans hi'
  intro ε hε
  filter_upwards [hd,hs,hprice _ hε] with i hi hi' hp
  obtain ⟨l,hd,hn,hl,_,hm⟩:=hi
  obtain ⟨l',hle,hn',hl'⟩:=carry_one hi' hl
  exact ⟨l',by rw [hd,hle],hn'.trans hn,hl',hm.trans hp⟩
end
end Weights
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
variable {ι:Type} {G:Filter ι} {U:Ultrafilter ι} {D h γ:ℝ}
  {m:ℕ} {t:ι→ Strip D h} {δ r:ι→ℝ} {p b:ι→ Plane} {z:Plane}
def Strip.canvas (t:Strip D h) (p:Plane) (δ:ℝ):Set Plane :=
  {y | |y.2| ≤ 4∧3*δ/4≤ t.depth y p}
lemma canvas_zone {x:Plane} {t₀:Strip D h} (hp:0<γ) (hi:z∈(t₀:Strip D h).canvas x γ):Zone z :=
  Strip.test.zone (p:=x) (t:=t₀) ⟨hi.1,lt_of_lt_of_le (by linarith) hi.2⟩
lemma Family.widen (a:Family m t)
    (hd:∀ᶠ i in G,δ i∈ Ioc 0 1∧‖p i‖≤3)
    (hr:Z11 (fun i↦δ i/r i) G atTop)
    (hr':Z11 r G (𝓝[>] 0)) {P:ℝ} (_hp:0< P) :
    ∀ᶠ i in G,∀ y∈(t i).canvas (p i) (δ i),∀ x∈ Z13 (p i) (P*r i),
      (t i).test y x∧δ i/2≤(t i).depth y x:=by
  obtain ⟨L,hL,hl⟩:=a.depth_lip
  obtain ⟨hr₀,hr₁⟩:=tendsto_nhdsWithin_iff.mp hr'
  filter_upwards [hd,hr.eventually (Z27 (4*L*P)),hr₁,
    (hr₀.const_mul P).eventually (gt_mem_nhds (show P*0<1 by norm_num))]
    with i hi hh hri hm y hy x hx
  have hz:=canvas_zone hi.1.1 hy
  have h₁:‖y‖≤12:=by
    simp only [Prod.norm_def,Real.norm_eq_abs]
    exact max_le (by linarith [hz.1]) (by linarith [hz.2])
  have h₂:=mem_closedBall.mp hx
  have h₃:‖x‖≤12:=by
    rw [Z5] at h₂
    linarith [norm_sub_norm_le x (p i),hi.2]
  have ht:=hl i y x y (p i) (by rw [Prod.norm_def]; exact max_le h₁ h₃)
    (by rw [Prod.norm_def]; exact max_le h₁ (by linarith [hi.2]))
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] at ht
  have hh':=(le_div_iff₀ hri).mp hh
  have hv:δ i/2≤(t i).depth y x:=by
    linarith [(abs_le.mp ht).1,hy.2,Z0 h₂ (show 0≤ L by linarith)]
  exact ⟨⟨hy.1,(half_pos hi.1.1).trans_le hv⟩,hv⟩
lemma Family.space (a:Family m t)
    (hd:∀ᶠ i in G,δ i∈ Ioc 0 1∧‖p i‖≤3∧‖b i‖≤10 ∧
      |(b i).2| ≤ 7/2∧δ i≤(t i).depth (b i) (p i)) :
    ∃ V:ℝ,0< V∧ V≤1∧∀ᶠ i in G,∀ y,‖y-b i‖≤ V*δ i →
      y∈(t i).canvas (p i) (δ i):=by
  obtain ⟨L,hL,hl⟩:=a.depth_lip
  have hp:0< L:=by linarith
  refine ⟨1/(4*L),by positivity,(div_le_one (by positivity)).mpr (by linarith),?_⟩
  filter_upwards [hd] with i hi y hy
  obtain ⟨hδ,hp',hy',he,hd'⟩:=hi
  have h₁:‖y-b i‖≤1/2 :=
    hy.trans ((Z9 (by positivity) hδ.2).trans
      (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith))
  have ht:=hl i (b i) (p i) y (p i)
    (by rw [Prod.norm_def]; exact max_le (by linarith) (by linarith))
    (by rw [Prod.norm_def]; exact max_le (by linarith [Z18 y (b i)]) (by linarith))
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,dist_comm,Z5] at ht
  have ht':=(abs_le.mp ht).2.trans (Z0 hy hp.le)
  rw [← Z14,show L*(1/(4*L))=1/4 by field_simp] at ht'
  have hy₂:=(norm_snd_le (y-b i)).trans h₁
  rw [Prod.snd_sub,Real.norm_eq_abs] at hy₂
  exact ⟨by linarith [abs_sub_abs_le_abs_sub y.2 (b i).2],by linarith⟩
lemma Family.steady (a:Family m t)
    (hd:∀ᶠ i in G,δ i∈ Ioc 0 1∧‖p i‖≤3∧‖b i‖≤10 ∧
      |(b i).2| ≤ 7/2∧δ i≤(t i).depth (b i) (p i))
    (hb:Z11 b G (𝓝 z)) (hg:0<γ) (hl:∀ᶠ i in G,γ≤δ i) :
    ∃ V:ℝ,0< V∧ V≤1∧∀ᶠ i in G,∀ y,‖y-z‖≤ V →
      y∈(t i).canvas (p i) (δ i):=by
  obtain ⟨V,hV,_,hc⟩:=a.space hd
  refine ⟨min 1 (V*γ/2),lt_min one_pos (by positivity),min_le_left _ _,?_⟩
  filter_upwards [hc,hl,hb.eventually (Metric.ball_mem_nhds z (show 0< V*γ/2 by positivity))]
    with i hi he h' y hy
  apply hi
  rw [← Z5]
  rw [← Z5] at hy
  rw [dist_comm] at h'
  exact (dist_triangle y z (b i)).trans (by
    linarith [Z0 he hV.le,hy.trans (min_le_right _ _)])
lemma canvas_inner {y:Plane} (hx : |y.1| ≤ 1) (hy : |y.2| ≤ Real.pi)
    (hc:∀ᶠ i in G,Clear (t i)∧δ i∈ Ioc 0 1∧‖p i‖≤202/100) :
    ∀ᶠ i in G,∀ z,‖z-y‖≤1/10→ z∈(t i).canvas (p i) (δ i):=by
  filter_upwards [hc] with i hi z hz
  have hz₁:=(norm_fst_le (z-y)).trans hz
  have hz₂:=(norm_snd_le (z-y)).trans hz
  rw [Prod.fst_sub,Real.norm_eq_abs] at hz₁
  rw [Prod.snd_sub,Real.norm_eq_abs] at hz₂
  have h₁ : |z.1| ≤ 11/10:=by linarith [abs_sub_abs_le_abs_sub z.1 y.1]
  have h₂ : |z.2| ≤ 4:=by linarith [abs_sub_abs_le_abs_sub z.2 y.2,Real.pi_lt_d2]
  exact ⟨h₂,by rw [hi.1.depth_one ⟨by linarith,by linarith⟩ h₁ (by linarith [hi.2.2])]
               linarith [hi.2.1.2]⟩
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Wedge Wall
variable {ι N:Type} [Fintype N] {G:Filter ι} {D h θ τ T C c:ℝ}
  {m j:ℕ} {q:ℕ→ℝ} {t:ι→ Strip D h} {δ r:ι→ℝ} {p:ι→ Plane}
  {d:ι→ N→ Plane} {f:ι→ Cn 2→ℝ} {s:Bool} {k:ℕ} {one:Bool}
def port (t:ι→ Strip D h) (p:ι→ Plane) (s:Bool) (k:ℕ) (i:ι) :=
  ((t i).fly s)^[k] (p i)
def arena (t:ι→ Strip D h) (p:ι→ Plane) (δ:ι→ℝ) (s:Bool) (k:ℕ)
    (i:ι):=(t i).canvas (port t p s k i) (δ i)
def Visit (G:Filter ι) (t:ι→ Strip D h) (p:ι→ Plane) (s:Bool) (k:ℕ) :=
  ∀ᶠ i in G,Segment ((t i).fly s) (206/100) (p i) k
structure Offer (G:Filter ι) (t:ι→ Strip D h) (f:ι→ Cn 2→ℝ) (p:ι→ Plane)
    (d:ι→ N→ Plane) (r δ:ι→ℝ) (m j:ℕ) (q:ℕ→ℝ) (τ:ℝ)
    (one:Bool) (T C c:ℝ):Prop where
  fam:Family m t
  count:2^Fintype.card N≤ m
  grade:∃ γ α,Grades (Fintype.card N) j q τ γ α
  deg:τ≤ Fintype.card N
  scale:Z11 r G (𝓝[>] 0)
  broad:Z11 (fun i↦δ i/r i) G atTop
  reg:∀ᶠ i in G,Clear (t i)∧ Z4 ℝ ∞ (f i)∧(∀ v,‖d i v‖≤ r i)∧δ i∈ Ioc 0 1
  cost:0≤ C
  supply:∀ s k,Visit G t p s k →
    Prices G t f (arena t p δ s k) (port t p s k) r j (Fintype.card N) q τ ∧
    ∃ α:ℝ,α< Fintype.card N ∧
      Charge G t f (arena t p δ s k) p d r s k α (fare one T C s k c)
lemma Offer.obtain (a:Offer G t f p d r δ m j q τ one T C c)
    (hv:Visit G t p s k) :
    ∃ L w d₁,Crossing G (fun i↦(t i).crosses s k) p d r j q τ L w d₁:=by
  have hn:=a.count
  have hs:=Nat.lt_two_pow_self (n:=Fintype.card N)
  refine a.fam.crossing s k (by omega) a.grade a.scale ?_
  filter_upwards [a.reg,hv] with i hi he
  exact ⟨(he 0 (Nat.zero_le _)).trans (by norm_num),he k le_rfl,hi.2.2.1⟩
lemma Offer.prove (a:Offer G t f p d r δ m j q τ one T C c)
    (hv:Visit G t p s k) {L U:ℝ} {w:ι→ℂ} {d₁:ι→ N→ℂ}
    (hx:Crossing G (fun i↦(t i).crosses s k) p d r j q τ L w d₁)
    {b:ι→ Plane} {l:ι→ℝ} {z:Plane}
    (hl:∀ᶠ i in G,l i∈ Icc 0 1)
    (hw:Z11 (fun i↦l i/r i) G atTop) (hU:0< U) (hu:U≤1)
    (hs:∀ᶠ i in G,∀ y,‖y-z‖≤ U→ b i+ l i• y∈ arena t p δ s k i) :
    Evidence G t f l b (fun i↦L*r i) w d₁ z τ j q:=by
  obtain ⟨hp,α,ha,hc⟩:=a.supply s k hv
  exact hx.evidence hc (Z31 a.cost (Real.exp_pos _).le) ha hp a.deg
    (a.reg.mono fun _ hi↦hi.2.1) hl hw hU hu hs
lemma Offer.large (a:Offer G t f p d r δ m j q τ one T C c) :
    Z11 (fun i↦1/r i) G atTop:=by
  simpa only [one_div,Function.comp_def] using tendsto_inv_nhdsGT_zero.comp a.scale
lemma Offer.paid [DecidableEq N] (a:Offer G t f p d r δ m j q τ one T C c) :
    Paid G t f p d r θ j q τ one T C c:=by
  intro s k ha z hx hy
  have hv:Visit G t p s k :=
    ha.mono fun _ hi j hj↦(hi j hj).trans (by norm_num)
  obtain ⟨L,w,d₁,hc⟩:=a.obtain hv
  have hz:∀ᶠ i in G,∀ y,‖y-reframe θ s k z‖≤1/10→ y∈ arena t p δ s k i:=by
    apply canvas_inner (p:=port t p s k) (y:=reframe θ s k z) hx hy
    filter_upwards [ha,a.reg] with i hi he using ⟨he.1,he.2.2.2,hi k le_rfl⟩
  refine ⟨L,w,d₁,hc,a.prove hv hc (.of_forall fun _↦by simp) a.large (by norm_num:(0:ℝ)<1/10)
    (by norm_num) (by simpa only [one_smul,zero_add] using hz),?_⟩
  obtain ⟨_,_,_,hch⟩:=a.supply s k hv
  exact hch.profit a.scale (by norm_num) hz
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Wedge Wall
variable {ι N:Type} [Fintype N] {G:Filter ι} {U:Ultrafilter ι} {D h θ τ T C c ε:ℝ}
  {m j:ℕ} {q:ℕ→ℝ} {t:ι→ Strip D h} {δ r:ι→ℝ} {p b:ι→ Plane}
  {d:ι→ N→ Plane} {f:ι→ Cn 2→ℝ} {s:Bool} {k:ℕ} {one:Bool} {z:Plane}
structure Dock (G:Filter ι) (t:ι→ Strip D h) (f:ι→ Cn 2→ℝ)
    (p:ι→ Plane) (d:ι→ N→ Plane) (b:ι→ Plane) (δ:ι→ℝ)
    (s:Bool) (k:ℕ) (ε:ℝ):Prop where
  visit:Visit G t p s k
  loc:∀ᶠ i in G,Zone (b i) ∧ |(b i).2| ≤ 7/2 ∧
    δ i=(t i).depth (b i) (port t p s k i)
  peak:∀ᶠ i in G,ε ≤ |across ((t i).crosses s k)
    (scan (t i).X (t i).G (t i).o (f i) (b i)) (p i) (d i)|
lemma Offer.dock (a:Offer G t f p d r δ m j q τ one T C c) (e:Dock G t f p d b δ s k ε) :
    ∀ᶠ i in G,δ i∈ Ioc 0 1∧‖port t p s k i‖≤3∧‖b i‖≤10 ∧
      |(b i).2| ≤ 7/2∧δ i≤(t i).depth (b i) (port t p s k i):=by
  filter_upwards [a.reg,e.visit,e.loc] with i hi hv he
  refine ⟨hi.2.2.2,(hv k le_rfl).trans (by norm_num),?_,he.2.1,he.2.2.le⟩
  simp only [Prod.norm_def,Real.norm_eq_abs]
  exact max_le (he.1.1.trans (by norm_num)) he.1.2
variable [DecidableEq N]
lemma Offer.thick [G.NeBot] (a:Offer G t f p d r δ m j q τ one T C c)
    (e:Dock G t f p d b δ s k ε) (he:0<ε) (hd:Z11 δ G (𝓝 0)):False:=by
  obtain ⟨L,w,d₁,hx⟩:=a.obtain e.visit
  obtain ⟨V,hV,hV',hs⟩:=a.fam.space (a.dock e)
  have ev:Evidence G t f δ b (fun i↦L*r i) w d₁ 0 τ j q:=by
    refine a.prove e.visit hx (a.reg.mono fun _ hi↦⟨hi.2.2.2.1.le,hi.2.2.2.2⟩)
      a.broad hV hV' ?_
    filter_upwards [hs,a.reg] with i hi hh y hy
    rw [sub_zero] at hy
    apply hi
    rw [add_sub_cancel_left,Z36,Real.norm_eq_abs,Z23 hh.2.2.2.1,mul_comm V]
    exact Z0 hy hh.2.2.2.1.le
  have hu:∀ᶠ i in G,11/10≤(t i).roof (b i) (w i):=by
    filter_upwards [a.reg,e.loc,hx.pass.fit,hd.eventually (gt_mem_nhds Z25)]
      with i hi hh hv hd'
    rw [← hv.1]
    by_contra! h
    exact hd'.ne (hh.2.2.trans (hi.1.middle hh.1 h.le).2)
  exact hx.reject a.fam a.count ev (a.fam.outer_limit hx.mark hx.pass.scale hd
    ((a.dock e).mono fun _ hi↦hi.2.2.1) hu)
    (y:=fun _↦0) tendsto_const_nhds he (by simpa using e.peak)
lemma Offer.safe (a:Offer (↑U) t f p d r δ m j q τ one T C c)
    (e:Dock (↑U) t f p d b δ s k ε) (he:0<ε)
    (hz:Z11 b (↑U) (𝓝 z)) :
    |z.1| < 1∧∀ᶠ i in (U:Filter ι),‖port t p s k i‖≤201/100:=by
  have hm:∀ᶠ i in (U:Filter ι),δ i∈ Icc (0:ℝ) 1 :=
    a.reg.mono fun _ hi↦⟨hi.2.2.2.1.le,hi.2.2.2.2⟩
  obtain ⟨γ,hg,hδ⟩:=(isCompact_Icc (a:=(0:ℝ)) (b:=1)).ultrafilter_le_nhds'
    (U.map δ) hm
  have hδ':Z11 δ (↑U) (𝓝 γ):=hδ
  have hγ:=hg.1.lt_of_ne (fun h↦a.thick e he (h.symm ▸ hδ'))
  obtain ⟨V,hV,hV',hs⟩:=a.fam.steady (a.dock e) hz (half_pos hγ)
    (hδ'.eventually (le_mem_nhds (half_lt_self hγ)))
  obtain ⟨L,w,d₁,hx⟩:=a.obtain e.visit
  have ev:Evidence (↑U) t f (fun _↦1) (fun _↦0) (fun i↦L*r i) w d₁ z τ j q :=
    a.prove e.visit hx (.of_forall fun _↦by simp) a.large hV hV'
      (by simpa only [one_smul,zero_add,arena] using hs)
  have hx₀:=(continuous_abs.tendsto z.1).comp ((continuous_fst.tendsto z).comp hz)
  have h₁ : |z.1| ≤ 4/3:=le_of_tendsto hx₀ (e.loc.mono fun _ hi↦hi.1.1)
  have h₂ : |z.2| ≤ 10:=le_of_tendsto ((continuous_abs.tendsto z.2).comp
    ((continuous_snd.tendsto z).comp hz)) (e.loc.mono fun _ hi↦hi.1.2)
  by_contra h
  have hw:∀ η:ℝ,0<η→∀ᶠ i in (U:Filter ι),1-η≤(t i).roof z (w i):=by
    intro η hη
    by_cases h₃ : |z.1| < 1
    · filter_upwards [Ultrafilter.eventually_not.mpr (fun he'↦h ⟨h₃,he'⟩),
        a.reg,hx.pass.fit] with i hi hr' hw
      rw [← hw.1]
      exact le_trans (by linarith) (hr'.1.high ⟨h₁,h₂⟩ (le_of_not_ge hi))
    exact .of_forall (fun i↦(show 1-η ≤ |z.1| by linarith).trans
      (Z32 (fence_pos _)))
  have ho:=a.fam.exterior h₁ (fun i↦(hx.mark i).trans (by norm_num))
    (hx.pass.scale.mono_right nhdsWithin_le_nhds) hw
  exact hx.reject a.fam a.count ev (by simpa only [one_smul,zero_add] using ho)
    hz he (by simpa using e.peak)
lemma wrap_angle (hθ : |θ| ≤ 4) :
    ∃ s:Bool,∃ k:ℕ,k≤1 ∧ |θ-spin s k| < 7/2:=by
  rcases le_or_gt (-Real.pi) θ with h|h
  · rcases le_or_gt θ Real.pi with h'|h'
    · exact ⟨true,0,by decide,by simp [spin,abs_lt]; constructor <;> linarith [Real.pi_lt_d2]⟩
    exact ⟨true,1,le_rfl,by simp [spin,abs_lt]; constructor <;>
      linarith [Real.pi_lt_d2,Real.pi_gt_three,(abs_le.mp hθ).2]⟩
  exact ⟨false,1,le_rfl,by simp [spin,abs_lt]; constructor <;>
    linarith [Real.pi_lt_d2,Real.pi_gt_three,(abs_le.mp hθ).1]⟩
def Launch (G:Filter ι) (t:ι→ Strip D h) (f:ι→ Cn 2→ℝ)
    (p:ι→ Plane) (d:ι→ N→ Plane) (b:ι→ Plane) (δ:ι→ℝ) (ε:ℝ) :=
  ∀ᶠ i in G,(t i).test (b i) (p i)∧δ i=(t i).depth (b i) (p i) ∧
    ε ≤ |mix (Finset.univ.toList.map (d i)) ((t i).view (f i) (b i)) (p i)|
lemma Offer.haven (a:Offer (↑U) t f p d r δ m j q τ one T C c)
    (e:Launch (↑U) t f p d b δ ε) (he:0<ε) :
    ∃ θ,|θ| ≤ 4∧ Z11 (fun i↦(b i).2) (↑U) (𝓝 θ) ∧
      ∀ᶠ i in (U:Filter ι),|(b i).1| ≤ 1∧‖p i‖≤2014/1000:=by
  have hm:∀ᶠ i in (U:Filter ι),b i∈ Z13 (0:Plane) 10:=by
    filter_upwards [e] with i hi
    rw [Z17,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (hi.1.zone.1.trans (by norm_num)) hi.1.zone.2
  obtain ⟨z,_,hz⟩:=(Z28 (0:Plane) 10).ultrafilter_le_nhds' (U.map b) hm
  have hb:Z11 b (↑U) (𝓝 z):=hz
  have hy:Z11 (fun i↦(b i).2) (↑U) (𝓝 z.2) :=
    (continuous_snd.tendsto z).comp hb
  have hθ:=le_of_tendsto hy.abs (e.mono fun _ hi↦hi.1.1)
  obtain ⟨s,k,hk,hsk⟩:=wrap_angle hθ
  let b' (i:ι):=b i-(0,spin s k)
  have hh:=(hy.sub_const (spin s k)).abs.eventually_le_const hsk
  have hloc:∀ᶠ i in (U:Filter ι),(t i).test (b' i) (port t p s k i) ∧
      δ i=(t i).depth (b' i) (port t p s k i):=by
    filter_upwards [e,hh] with i hi he
    have hm:=(t i).depth_seam s k (b' i) (p i)
    rw [show b' i+(0,spin s k)= b i by simp [b']] at hm
    exact ⟨⟨he.trans (by norm_num),hm ▸ hi.1.2⟩,hi.2.1.trans hm⟩
  have hv:Visit (↑U) t p s k:=by
    filter_upwards [a.reg,e,hloc] with i hi he hl j hj
    rcases eq_or_ne j 0 with hj'|hj'
    · subst j
      exact hi.1.test_in he.1
    rw [show j=k by omega]
    exact hi.1.test_in hl.1
  have hd:Dock (↑U) t f p d b' δ s k ε:=by
    refine ⟨hv,?_,?_⟩
    · filter_upwards [hloc,hh] with i hi hx using ⟨hi.1.zone,hx,hi.2⟩
    filter_upwards [e] with i hi
    have hs:(t i).view (f i) (b i) =
        scan (t i).X (t i).G (t i).o (f i) (b' i)∘(t i).crosses s k:=by
      funext v
      change f i ((t i).image (b i) v)= f i ((t i).image (b' i) _)
      rw [← (t i).wrap]
      simp [b']
    rw [across,← hs]
    exact hi.2.2
  obtain ⟨hx,hp⟩:=a.safe hd he (hb.sub_const (0,spin s k))
  have hx' : |z.1| < 1:=by simpa using hx
  refine ⟨_,hθ,hy,?_⟩
  have ht:Z11 (fun i↦(b i).1) (↑U) (𝓝 z.1) :=
    (continuous_fst.tendsto z).comp hb
  filter_upwards [a.reg,hp,ht.abs.eventually_le_const hx'] with i hi hpi hbi
  refine ⟨hbi,?_⟩
  unfold port at hpi
  interval_cases k
  · simpa using hpi.trans (by norm_num:(201:ℝ)/100≤2014/1000)
  rw [Function.iterate_one] at hpi
  linarith [norm_sub_norm_le (p i) ((t i).fly s (p i)),norm_sub_rev (p i) ((t i).fly s (p i)),
    hi.1.step s (p i)]
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Wedge Wall
variable {ι N:Type} [Fintype N] {G:Filter ι} {D h θ:ℝ} {m n:ℕ}
  {t:ι→ Strip D h} {r ϑ:ι→ℝ} {p:ι→ Plane} {d:ι→ N→ Plane}
  {f:ι→ Cn 2→ℝ} {s:Bool} {k:ℕ} {z:Plane}
def QuietForce (G:Filter ι) (t:ι→ Strip D h) (f:ι→ Cn 2→ℝ)
    (r:ι→ℝ) (n:ℕ) :=
  ∃ A:ι→ℝ,Z11 (fun i↦A i*(r i)^n) G (𝓝 0) ∧
    ∀ᶠ i in G,0≤ A i∧∀ y,Zone y→∀ v:ℂ,‖v‖≤3 →
      Jet ((t i).force (f i) y) v n (A i)
lemma family_rhs_aux {l:List Plane} {p:Plane} {r A B:ℝ} {g:Plane→ℂ} {u:ℂ→ℝ}
    (hr:0≤ r) (hA:0≤ A) (hB:1≤ B) (hn:l.length= n) (hl:∀ e∈ l,‖e‖≤ r)
    (hs:∀ v,‖v-p‖≤ n*r→ Jet g v n B∧ Jet u (g v) n A) :
    |mix l (u∘ g) p| ≤ n.factorial*B^n*(A*r^n):=by
  have hne:0≤ B:=zero_le_one.trans hB
  rw [← Real.norm_eq_abs,show (n.factorial:ℝ)*B^n*(A*r^n)=(n.factorial*A*B^n)*r^n by ring]
  apply le_trans _ (Z0 ((Weights.step_product hr hl).trans_eq
    (congrArg (fun j↦r^j) hn)) (by positivity:0≤(n.factorial:ℝ)*A*B^n))
  apply mix_smooth
  intro v hv
  rw [hn]
  obtain ⟨hg,hu⟩:=hs v (hv.trans (by simpa [hn] using list_reach hl))
  have hj:=hu.comp hg hB
  exact ⟨(hj.reg.of_le (smooth_order n)).contDiffAt,hj.bound n le_rfl⟩
lemma QuietForce.rhs (a:QuietForce G t f r (Fintype.card N)) (hb:Family m t)
    (hn:2^Fintype.card N≤ m) (hr:Z11 r G (𝓝[>] 0))
    (hd:∀ᶠ i in G,∀ v,‖d i v‖≤ r i)
    (hθ:Z11 ϑ G (𝓝 θ)) (hz : |z.1| ≤ 1) (hy : |θ+z.2-spin s k| ≤ Real.pi)
    (ha:playing G t p s k) :
    Z11 (fun i:ι × Plane↦surface ((t i.1).expose
      (source (t i.1).u (f i.1) (t i.1).d) (ϑ i.1) (p i.1) (d i.1)) i.2)
      (G ×ˢ 𝓝 z) (𝓝 0):=by
  obtain ⟨A,hA,he⟩:=a
  let n:=Fintype.card N
  have hm:n≤16*m:=by have:=Nat.lt_two_pow_self (n:=Fintype.card N); unfold n; omega
  have hφ:=(hb.fly s k).post unite.contDiff
  obtain ⟨B,hB,hg⟩:=hφ.reduce hm 4 (by norm_num)
  obtain ⟨K,hK,hl⟩:=(hφ.reduce (show 1≤16*m by have:=hb.degree; omega)).lip
    (R:=4) (by norm_num)
  let y (i:ι × Plane):=reframe (ϑ i.1) s k i.2
  have hy':∀ᶠ i in G ×ˢ 𝓝 z,Zone (y i):=by
    have H:=reframe_lim hθ s k z
    filter_upwards [((((continuous_fst.tendsto _).comp H).abs).eventually_le_const
      (show |(reframe θ s k z).1| < 4/3 from hz.trans_lt (by norm_num))),
      ((((continuous_snd.tendsto _).comp H).abs).eventually_le_const
      (show |(reframe θ s k z).2| < 10 from hy.trans_lt (by linarith [Real.pi_lt_four])))]
      with i h₁ h₂ using ⟨h₁,h₂⟩
  obtain ⟨hr₀,hr₁⟩:=tendsto_nhdsWithin_iff.mp hr
  have h₁:Z11 (fun i↦(n:ℝ)*r i) G (𝓝 0):=by simpa using hr₀.const_mul (n:ℝ)
  have h₂:Z11 (fun i↦K*((n:ℝ)*r i)) G (𝓝 0):=by simpa using h₁.const_mul K
  have hm':Z11 (fun i:ι × Plane↦n.factorial*B^n*(A i.1*r i.1^n))
      (G ×ˢ 𝓝 z) (𝓝 0):=by
    simpa [Function.comp_def,n] using (hA.const_mul (n.factorial*B^n)).comp
      (tendsto_fst (f:=G) (g:=𝓝 z))
  refine squeeze_zero_norm' ?_ hm'
  filter_upwards [hy',tendsto_fst.eventually he,tendsto_fst.eventually ha,
    tendsto_fst.eventually hr₁,tendsto_fst.eventually hd,
    tendsto_fst.eventually (h₁.eventually_le_const Z25),
    tendsto_fst.eventually (h₂.eventually_le_const (by norm_num:(0:ℝ)<1/20))]
    with i hi hfi hai hri hdi hv₁ hv₂
  rw [Real.norm_eq_abs,Strip.frame_eq _ _ _ _ _ s k,across]
  refine family_rhs_aux (le_of_lt hri) hfi.1 hB (by simp [n]) ?_ ?_
  · intro e he'
    obtain ⟨v,_,rfl⟩:=List.mem_map.mp he'
    exact hdi v
  intro v hv
  have hp:‖p i.1‖≤3:=(hai 0 (Nat.zero_le _)).trans (by norm_num)
  have hv':‖v‖≤4:=(Z18 v _).trans
    (add_le_add (hv.trans hv₁) hp |>.trans (by norm_num))
  refine ⟨hg i.1 v hv',hfi.2 _ hi _ ?_⟩
  have hφ':‖(t i.1).crosses s k (p i.1)‖≤59/20 :=
    unite_room ((hai k le_rfl).trans (by norm_num))
  have hv'':dist ((t i.1).crosses s k v) ((t i.1).crosses s k (p i.1))≤1/20 :=
    (hl i.1 v hv' _ (hp.trans (by norm_num))).trans
      ((Z0 (by rwa [Z5]:dist v (p i.1)≤ n*r i.1)
        (zero_le_one.trans hK)).trans hv₂)
  rw [Z5] at hv''
  exact (Z18 _ ((t i.1).crosses s k (p i.1))).trans (by linarith)
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Wedge Wall
variable {ι N:Type} [Fintype N] [DecidableEq N] {U:Ultrafilter ι} {D h τ T C c ε β:ℝ}
  {m j:ℕ} {q:ℕ→ℝ} {t:ι→ Strip D h} {δ r:ι→ℝ} {p b:ι→ Plane}
  {d:ι→ N→ Plane} {f:ι→ Cn 2→ℝ} {one:Bool}
lemma Offer.impossible (a:Offer (↑U) t f p d r δ m j q τ one T C c)
    (e:Launch (↑U) t f p d b δ ε) (he:0<ε)
    (hf:QuietForce (↑U) t f r (Fintype.card N))
    (hT:0≤ T) (hβ:0<β) (hc:c=β*(2*Real.pi))
    (hs:one= false→ T*β< Real.pi/2)
    (ho:one= true→ Real.pi/2< T*β∧ T*β<1.05*(Real.pi/2) ∧
      (playing (↑U) t p false 0→∀ k,playing (↑U) t p false k) ∧
      ((∀ k,playing (↑U) t p true k)→∀ s k,∀ᶠ i in (U:Filter ι),
        ‖port t p s k i‖≤1/4)):False:=by
  obtain ⟨θ,hθ,ht,hp⟩:=a.haven e he
  let y (i:ι):=(b i).2
  have hh:Story (↑U) t f y p d r θ m:=by
    refine ⟨a.fam,a.scale,ht,a.reg.mono (fun _ hi↦⟨hi.1,hi.2.1,hi.2.2.1⟩),?_⟩
    rintro z hz ⟨s,k,hk,hy⟩
    exact hf.rhs a.fam a.count a.scale (a.reg.mono fun _ hi↦hi.2.2.1) ht hz hy hk
  have hpeak:Peak (↑U) (showAt t f y p d) ε:=by
    apply Eventually.frequently
    filter_upwards [hp,e] with i hi he
    refine ⟨(b i).1,abs_le.mp hi.1,?_⟩
    simp only [showAt,Strip.expose,y,add_zero]
    exact he.2.2
  have h₁ (s):playing (↑U) t p s 1:=by
    filter_upwards [hp,a.reg] with i hi hreg k hk
    interval_cases k
    · exact hi.2.trans (by norm_num)
    rw [Function.iterate_one]
    exact (Z18 _ (p i)).trans (by linarith [hi.2,hreg.1.step s (p i)])
  have h₀ (s):playing (↑U) t p s 0 :=
    (h₁ s).mono fun _ hi k hk↦hi k (by omega)
  have paid:=a.paid (θ:=θ)
  have hv:=hh.reel a.count paid (Q:=fun _ t↦t=0) (fun _ _ _ _ _ _ _↦rfl)
  have hstop:=hh.stop a.count paid
  have hcap:=(hh.toll paid).ceiling a.cost hT hβ hc hθ
  have hC:=Z31 a.cost (Real.exp_pos (T*β*8)).le
  cases one
  · exact hv.sub hθ h₀ h₁ hstop hcap he hC (Z31 hT hβ.le) (hs rfl) hpeak
  obtain ⟨h₁',h₂',hp',hh'⟩:=ho rfl
  exact hv.one hθ (hp' (h₀ _)) (h₀ _) (h₁ _) (fun h↦hh.sides a.count paid (hh' h))
    hstop hcap he hC h₁' h₂' hpeak
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Wedge Wall Weights
variable {ι:Type} {G:Filter ι} {D h θ τ T C K c:ℝ}
  {m j n:ℕ} {q:ℕ→ℝ} {t:ι→ Strip D h} {δ r R g E M:ι→ℝ} {p:ι→ Plane}
  {d:ι→ Fin n→ Plane} {f:ι→ Cn 2→ℝ} {s:Bool} {k:ℕ} {u v:ι→ Plane→ℝ}
def Everywhere (G:Filter ι) (t:ι→ Strip D h) (δ:ι→ℝ)
    (P:ι→ Plane→ Plane→ Prop) :=
  ∀ᶠ i in G,∀ y x,(t i).test y x→δ i/2≤(t i).depth y x→ P i y x
structure Quote (G:Filter ι) (t:ι→ Strip D h) (f:ι→ Cn 2→ℝ) (δ r R:ι→ℝ)
    (p:ι→ Plane) (d:ι→ Fin n→ Plane) (m j:ℕ) (q:ℕ→ℝ) (τ C K c:ℝ)
    (g:ι→ℝ) (u v:ι→ Plane→ℝ):Prop where
  fam:Family m t
  count:2^n≤ m
  grade:∃ γ α,Grades n j q τ γ α
  deg:τ< n
  crew:Crew G (fun i↦(t i).fly) h K g u v
  lim:Z11 g G (𝓝 c)
  scale:Z11 r G (𝓝[>] 0)
  broad:Z11 (fun i↦δ i/r i) G atTop
  large:Z11 R G atTop
  reg:∀ᶠ i in G,Clear (t i)∧ Z4 ℝ ∞ (f i)∧(∀ v,‖d i v‖≤ r i)∧δ i∈ Ioc 0 1
  pos:0≤ C
  force:∃ Λ,Driven G t f Λ (fun i↦C*(R i)^τ) n ∧
    ∀ᶠ i in G,1≤Λ i∧ R i*(Λ i*r i)≤1
  low:Everywhere G t δ fun i y x ↦
    Ordinary ((t i).view (f i) y) {x} j (R i*r i) (C*(R i)^τ) q
def hook (t:ι→ Strip D h) (p:ι→ Plane) (s:Bool) (k:ℕ) (i:ι) :=
  Z3 ℝ (((t i).fly s)^[k]) (p i)
lemma Visit.full (e:Visit G t p s k) :
    ∀ᶠ i in G,Segment ((t i).fly s) (215/100) (p i) k :=
  e.mono fun _ hi l hl↦(hi _ hl).trans (by norm_num)
namespace Quote
variable (a:Quote G t f δ r R p d m j q τ C K c g u v)
include a
lemma wide (e:Visit G t p s k) {P:ι→ Plane→ Plane→ Prop} (b:Everywhere G t δ P)
    {L:ℝ} (hl:0< L) :
    ∀ᶠ i in G,∀ y∈ arena t p δ s k i,∀ x∈ Z13 (port t p s k i) (L*r i),P i y x:=by
  have ht:∀ᶠ i in G,δ i∈ Ioc 0 1∧‖port t p s k i‖≤3 :=
    (a.reg.and e).mono fun _ hi↦⟨hi.1.2.2.2,(hi.2 k le_rfl).trans (by norm_num)⟩
  filter_upwards [a.fam.widen ht a.broad a.scale hl,b] with i hi he y hy x hx
  exact he y x (hi _ hy _ hx).1 (hi _ hy _ hx).2
lemma ground (e:Visit G t p s k) :
    Ground G (fun i↦(t i).view (f i)) (arena t p δ s k) (port t p s k) r R j q τ C:=by
  intro P hP
  filter_upwards [a.wide e a.low hP] with i hi y hy x hx
  exact hi _ hy _ hx x rfl
lemma basis (e:Visit G t p s k) :
    Basis G (fun i↦(t i).view (f i)) (arena t p δ s k) (port t p s k) r R u v (5*K) n j q τ:=by
  refine ⟨a.grade,a.scale,a.large,?_,?_,C,a.pos,a.ground e⟩
  · obtain ⟨Λ,_,hΛ⟩:=a.force
    filter_upwards [hΛ,a.large.eventually (Z27 0),
      (tendsto_nhdsWithin_iff.mp a.scale).2] with i hi hR hr
    exact (Z0 (Z22 hr.le hi.1) hR).trans hi.2
  filter_upwards [a.crew,e] with i hi he using ⟨hi.axes,he k le_rfl⟩
lemma growth (e:Visit G t p s k) :
    Z11 (fun i↦lapse s k (g i)) G (𝓝 (lapse s k c)) ∧
    ∀ᶠ i in G,Stretch (hook t p s k i) (u i) (v i) (p i) (port t p s k i)
      (5*K*(215/100)) (lapse s k (g i)):=by
  refine ⟨?_,(a.crew.and e.full).mono fun _ hi↦hi.1.stretch _ _ _ hi.2⟩
  cases s
  · exact (a.lim.const_mul _).neg
  exact a.lim.const_mul _
lemma make {one:Bool} {B:ℝ} (hb:0≤ B)
    (ht:∀ s k,Visit G t p s k→∃ α:ℝ,α< n ∧
      Charge G t f (arena t p δ s k) p d r s k α (fare one T B s k c)) :
    Offer G t f p d r δ m j q τ one T B c:=by
  refine ⟨a.fam,by simpa using a.count,by simpa using a.grade,by simpa using a.deg.le,
    a.scale,a.broad,a.reg,hb,?_⟩
  intro s k e
  rw [Fintype.card_fin]
  refine ⟨?_,ht s k e⟩
  obtain ⟨Λ,hf,hΛ⟩:=a.force
  apply prices_of_ground (a.ground e) hf a.pos a.scale a.large hΛ
  filter_upwards [a.reg] with i hi y hy using canvas_zone hi.2.2.2.1 hy
end Quote
lemma Quote.first (a:Quote G t f δ r R p d m j q (q n) C K c g u v)
    (hn:0< n) (hl:n≤ j+1) :
    ∃ B,Offer G t f p d r δ m j q (q n) false (q n) B c:=by
  refine ⟨_,a.make (Z31 a.pos (Real.exp_pos (q n*(3+5*K*(215/100)))).le) ?_⟩
  intro s k e
  obtain ⟨hz,hs⟩:=a.growth e
  refine ⟨q n,a.deg,(a.ground e).first (d:=fun i↦Finset.univ.toList.map (d i))
    hn hl a.scale a.large hz hs ?_⟩
  filter_upwards [a.reg] with i hi
  refine ⟨by simp,?_⟩
  simpa using hi.2.2.1
def Coupled (G:Filter ι) (t:ι→ Strip D h) (f:ι→ Cn 2→ℝ) (δ r R:ι→ℝ)
    (u v:ι→ Plane→ℝ) (n:ℕ) (T:ℝ) (E:ι→ℝ) :=
  Everywhere G t δ fun i y x↦Mixed ((t i).view (f i) y) x (ray (u i) x) (other (v i) x)
    n (R i*r i) T (E i)
def Aligned (G:Filter ι) (t:ι→ Strip D h) (f:ι→ Cn 2→ℝ) (δ r R:ι→ℝ)
    (u:ι→ Plane→ℝ) (n:ℕ) (T:ℝ) (M:ι→ℝ) :=
  Everywhere G t δ fun i y x↦Stays ((t i).fly false) (215/100) x →
    Pure ((t i).view (f i) y) x (ray (u i) x) n (R i*r i) T (M i)
def Dyad (G:Filter ι) (p:ι→ Plane) (d:ι→ Fin n→ Plane)
    (r R:ι→ℝ) (u v:ι→ Plane→ℝ) (T:ℝ) (E:ι→ℝ) (A:ℝ) :=
  ∀ᶠ i in G,∃ a b l,Finset.univ.toList.map (d i) =
    (b• other (v i) (p i))::(a• ray (u i) (p i))::l ∧
    l.length+2= n∧(∀ y∈ l,‖y‖≤ r i) ∧
    0 < |a| ∧ 0 < |b| ∧ |a| ≤ r i ∧ |b| ≤ r i ∧
    E i≤ A*weight T (R i) (|a|/r i) (|b|/r i)
def Line (G:Filter ι) (p:ι→ Plane) (d:ι→ Fin n→ Plane)
    (r R:ι→ℝ) (u:ι→ Plane→ℝ) (T:ℝ) (E M:ι→ℝ) (A:ℝ) :=
  ∀ᶠ i in G,∃ l:List ℝ,Finset.univ.toList.map (d i)= l.map (· • ray (u i) (p i)) ∧
    l.length= n∧(∀ x∈ l,|x| ≤ r i)∧ E i≤ A*(R i)^T∧ M i≤ A*(R i)^T
lemma Quote.second {A:ℝ} (a:Quote G t f δ r R p d m j q τ C K c g u v)
    (ht:T< n) (he:Coupled G t f δ r R u v n T E)
    (hd:Dyad G p d r R u v T E A) (ha:0≤ A) :
    ∃ B,Offer G t f p d r δ m j q τ false (T-0.02) B c:=by
  let L:=5*K*(215/100)
  refine ⟨_,a.make (Z31 ha (Real.exp_pos ((T-0.02)*(3+L)+0.02*L)).le) ?_⟩
  intro s k e
  obtain ⟨hz,hs⟩:=a.growth e
  exact ⟨T,ht,(a.basis e).second (d:=fun i↦Finset.univ.toList.map (d i))
    (fun _ hP↦a.wide e he hP) hz hs ha hd⟩
lemma Quote.third {A W:ℝ} (a:Quote G t f δ r R p d m j q τ C K c g u v)
    (hn:3≤ n) (ht:T< n) (hw:T< W) (he:Coupled G t f δ r R u v n W E)
    (hm:Aligned G t f δ r R u n T M) (hp:Stream G (fun i↦(t i).fly) p)
    (hd:Line G p d r R u T E M A) (ha:0≤ A) :
    ∃ B,Offer G t f p d r δ m j q τ true T B c:=by
  refine ⟨_,a.make (Z31 ha (Real.exp_pos (T*(5*K*(215/100)))).le) ?_⟩
  intro s k e
  obtain ⟨hz,hs⟩:=a.growth e
  refine ⟨T,ht,(a.basis e).third (d:=fun i↦Finset.univ.toList.map (d i))
    (F:=fun i↦(t i).fly false) (h:=h) hn hw ?_
    (fun _ hP↦a.wide e he hP) (fun _ hP↦a.wide e hm hP) hz hs ha hd⟩
  filter_upwards [a.crew,hp,e.full] with i hi hpi hi' using ⟨hi.pair.left,hi.stay hpi hi'⟩
end
end Circuit
namespace Weights
noncomputable section
variable {ι:Type} {U:Ultrafilter ι}
lemma unbounded {P:ι→ℝ→ Prop}
    (hf:∀ᶠ i in (U:Filter ι),(∃ b,P i b)∧ Monotone (P i))
    (hn : ¬ ∃ b,(1:ℝ)≤ b∧∀ᶠ i in (U:Filter ι),P i b) :
    ∃ B:ι→ℝ,Z11 B U atTop ∧
      ∀ᶠ i in (U:Filter ι),1≤ B i∧ P i (2*B i) ∧ ¬P i (B i):=by
  let S:=fun i↦{x:ℝ | 1≤ x∧ P i x}
  have he:∀ᶠ i in (U:Filter ι),(S i).Nonempty:=by
    filter_upwards [hf] with i hi
    obtain ⟨b,hb⟩:=hi.1
    exact ⟨_,Z24 1 b,hi.2 (Z26 _ _) hb⟩
  have ha:Z11 (fun i↦sInf (S i)) U atTop:=by
    refine tendsto_atTop.2 fun b ↦ ?_
    have hh:∀ᶠ i in (U:Filter ι),¬P i (max 1 b) :=
      Ultrafilter.eventually_not.mpr (fun h↦hn ⟨_,Z24 _ _,h⟩)
    filter_upwards [he,hh,hf] with i hi h hi'
    exact le_csInf hi fun y hy↦le_of_not_gt fun h' ↦
      h (hi'.2 (h'.le.trans (Z26 _ _)) hy.2)
  refine ⟨fun i↦sInf (S i)/(3/2),ha.atTop_div_const (by norm_num),?_⟩
  filter_upwards [he,hf,ha.eventually (Z27 2)] with i hi h hh
  change 2≤ sInf (S i) at hh
  obtain ⟨x,hx,hx'⟩:=exists_lt_of_csInf_lt hi
    (show sInf (S i)<2*(sInf (S i)/(3/2)) by linarith)
  refine ⟨by linarith,h.2 hx'.le hx.2,fun hh' ↦ ?_⟩
  have hu:BddBelow (S i):=⟨1,fun _ h↦h.1⟩
  have hg:=csInf_le hu (show sInf (S i)/(3/2)∈ S i from ⟨by linarith,hh'⟩)
  linarith
lemma pick {X:Type} [Finite X] {P:ι→ X→ Prop}
    (he:∀ᶠ i in (U:Filter ι),∃ x,P i x) :
    ∃ x,∀ᶠ i in (U:Filter ι),P i x:=by
  by_contra! hn
  have hn':=eventually_all.mpr hn
  obtain ⟨_,⟨x,hx⟩,hn⟩:=(he.and hn').exists
  exact hn x hx
end
end Weights
namespace Weights
noncomputable section
open Wall
variable {A B C H L t R x y:ℝ} {j l n:ℕ} {q:ℕ→ℝ}
  {X:Type} [Z2 X] [Z7 ℝ X] {v:X→ℝ}
  {S:Set X} {z e f:X}
lemma weight_mul (hL:0< L) (hR:0< R) :
    weight t (L*R) x y= L^t* weight t R x y:=by
  rw [Real.rpow_def_of_pos hL,weight,weight,← Real.exp_add,Real.log_mul hL.ne' hR.ne']
  congr 1
  ring
lemma weight_mono (ht:0≤ t) (hL:0< L) (hl:L≤ H) :
    weight t L x y≤ weight t H x y :=
  by
    unfold weight
    exact Real.exp_le_exp.mpr (sub_le_sub_right (Z0 (Real.log_le_log hL hl) ht) _)
lemma gain {a b c:ℝ} (ha:0≤ A) (h:a≤ b) (hc:b*|c| ≤ C) (he:A*C≤ B) :
    a*|A*c| ≤ B:=by
  rw [abs_mul,Z20 ha,mul_left_comm]
  exact (Z0 ((Z1 h (abs_nonneg _)).trans hc)
    ha).trans he
omit [Z7 ℝ X] in
lemma Ordinary.reduce (a:Ordinary v S j H C q) (hl:l≤ j) (hh:L≤ H)
    (ha:0≤ A) (he:A*C≤ B) (hq:∀ k:ℕ,0< k→ k≤ l+1→0≤ q k) :
    Ordinary (fun x↦A*v x) S l L B q:=by
  intro p hp d hd hn r hr hr' hs
  rw [mix_mul]
  exact gain ha (Real.rpow_le_rpow (div_nonneg (hr.trans_le hr').le hr.le)
    (div_le_div_of_nonneg_right hh hr.le) (hq _ hd hn))
    (a p hp d hd (by omega) r hr (hr'.trans hh) hs) he
lemma Mixed.reduce (a:Mixed v z e f n H t C) (ht:0≤ t) (hh:L≤ H)
    (ha:0≤ A) (he:A*C≤ B):Mixed (fun x↦A*v x) z e f n L t B:=by
  intro r hr hr' x y hx hy hx' hy' d hd hs
  rw [mix_mul]
  exact gain ha (weight_mono ht (div_pos (hr.trans_le hr') hr)
    (div_le_div_of_nonneg_right hh hr.le)) (a r hr (hr'.trans hh) x y hx hy hx' hy' d hd hs) he
lemma Pure.reduce (a:Pure v z e n H t C) (ht:0≤ t) (hh:L≤ H)
    (ha:0≤ A) (he:A*C≤ B):Pure (fun x↦A*v x) z e n L t B:=by
  intro r hr hr' d hd hs
  rw [mix_mul]
  exact gain ha (Real.rpow_le_rpow (div_nonneg (hr.trans_le hr').le hr.le)
    (div_le_div_of_nonneg_right hh hr.le) ht) (a r hr (hr'.trans hh) d hd hs) he
end
end Weights
namespace Weights
noncomputable section
open Wall
lemma power_cap {x y:ℝ} {n:ℕ} (hx:1≤ x) (hx':x≤2) (hy:y≤ n) :
    x^y≤(2:ℝ)^n :=
  (Real.rpow_le_rpow_of_exponent_le hx hy).trans
    ((Real.rpow_natCast _ _).le.trans (by gcongr))
lemma Ordinary.double {X:Type} [Z2 X] {v:X→ℝ}
    {S:Set X} {H C:ℝ} {j n:ℕ} {q:ℕ→ℝ}
    (h:Ordinary v S j (H/2) C q) (hn:j+1≤ n)
    (hq:∀ k:ℕ,0< k→ k≤ j+1→ q k≤ k) (hC:0≤ C)
    (hb:∀ z∈ S,∀ u,‖u-z‖≤ n*H → |v u| ≤ C) :
    Ordinary v S j H ((2:ℝ)^n*(2^n*C)) q:=by
  intro z hz d hd hj r hr hr' hs
  have hl:=hj.trans hn
  have hy:q d.length≤ n:=(hq _ hd hj).trans (by exact_mod_cast hl)
  have hh:1≤ H/r:=(one_le_div hr).mpr hr'
  rcases le_total r (H/2) with hl'|hl'
  · rw [show H/r=2*(H/2/r) by ring,Real.mul_rpow (by norm_num)
      (div_nonneg (hr.trans_le hl').le hr.le),Z14]
    have hH:=hr.trans_le hr'
    have hh':=h z hz d hd hj r hr hl' hs
    exact mul_le_mul (power_cap (by norm_num) le_rfl hy)
      (hh'.trans (Z22 hC (one_le_pow₀ (by norm_num)))) (by positivity) (by positivity)
  have hv:=mix_bound (v:=v) (C:=C) (z:=z) d (fun u hu↦hb z hz u
    (hu.trans ((list_reach hs).trans (mul_le_mul (by exact_mod_cast hl) hr' hr.le
      (Nat.cast_nonneg n)))))
  exact mul_le_mul (power_cap hh ((Z44 hr).mpr (by linarith)) hy)
    (hv.trans (Z1 (pow_le_pow_right₀ (by norm_num) hl) hC))
    (abs_nonneg _) (by positivity)
end
end Weights
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
variable {ι:Type} {G:Filter ι} {D h τ C:ℝ} {n m:ℕ} {t:ι→ Strip D h}
  {f:ι→ Cn 2→ℝ} {r R Λ A B:ι→ℝ}
lemma force_smul {t:Strip D h} {v:Cn 2→ℝ} (hv:Z4 ℝ ∞ v) (a:ℝ) (z:Plane) :
    t.force (a• v) z= a• t.force v z:=by
  have he (x:Cn 2):levi (a• v) x= a• levi v x:=by
    have h:=levi_combo (U:=univ) isOpen_univ (f:=fun _↦(0:ℝ))
      contDiffOn_const (hv.of_le (by exact_mod_cast smooth_order 2)).contDiffOn a (mem_univ x)
    rw [show levi (fun _:Cn 2↦(0:ℝ)) x=0 by
      ext i j; simp [levi],zero_add] at h
    simp only [zero_add] at h
    exact h
  ext y
  simp only [Strip.force,scan,source,Pi.smul_apply,he,mixed,Matrix.mul_smul,Matrix.trace_smul,
    Complex.smul_re,smul_eq_mul]
  ring
def Power (G:Filter ι) (t:ι→ Strip D h) (f:ι→ Cn 2→ℝ)
    (Λ A:ι→ℝ) (m:ℕ) :=
  ∀ᶠ i in G,∀ y,Zone y→∀ v:ℂ,‖v‖≤3→∀ k:ℕ,k≤ m →
    Jet ((t i).force (f i) y) v k (A i*(Λ i)^k)
lemma Power.smul (a:Power G t f Λ A m) (hf:∀ᶠ i in G,Z4 ℝ ∞ (f i) ∧
    0≤ B i∧ B i*A i≤ C*(R i)^τ∧0≤Λ i) :
    Power G t (fun i↦B i• f i) Λ (fun i↦C*(R i)^τ) m:=by
  filter_upwards [a,hf] with i hi he y hy v hv k hk
  rw [force_smul he.1]
  refine ((hi _ hy _ hv k hk).const_smul (B i)).enlarge ?_
  rw [Z20 he.2.1,← Z14]
  exact Z1 he.2.2.1 (pow_nonneg he.2.2.2 _)
lemma Power.driven (a:Power G t f Λ A m) (h:2^n≤ m) :
    Driven G t f Λ A n:=by
  filter_upwards [a] with i hi y hy v hv k hk
  have ht:=hi _ hy _ hv k (hk.trans h)
  exact ⟨(ht.reg.of_le (smooth_order k)).contDiffAt,ht.bound _ le_rfl⟩
lemma Power.quiet (a:Power G t f Λ (fun i↦C*(R i)^τ) m)
    (hC:0≤ C) (hn:n≤ m) (ht:τ< n)
    (hR:Z11 R G atTop) (hc:∀ᶠ i in G,0< r i∧1≤Λ i∧ R i*(Λ i*r i)≤1) :
    QuietForce G t f r n:=by
  have he:=hR.eventually (eventually_gt_atTop 0)
  refine ⟨fun i↦C*(R i)^τ*(Λ i)^n,?_,?_⟩
  · have h:=((tendsto_rpow_neg_atTop (sub_pos.mpr ht)).comp hR).const_mul C
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
    · filter_upwards [hc,he] with i hi hi'
      have:=hi.1
      have:=zero_lt_one.trans_le hi.2.1
      positivity
    filter_upwards [hc,he] with i hi hi'
    have hr:=hi.1
    have hl:=zero_lt_one.trans_le hi.2.1
    have le:Λ i*r i≤(R i)⁻¹:=by rw [← one_div]; exact (le_div_iff₀' hi').mpr hi.2.2
    simp only [Function.comp_apply,neg_sub,Real.rpow_sub hi',Real.rpow_natCast]
    rw [Z14 _ (_^n) (_^n),← mul_pow]
    refine (Z0 (Z39 (by positivity) le n)
      (show 0≤ C*(R i)^τ by positivity)).trans_eq ?_
    rw [inv_pow,div_eq_mul_inv,Z14]
  filter_upwards [hc,he,a] with i hi hi' ha
  have hl:=zero_lt_one.trans_le hi.2.1
  exact ⟨by positivity,fun y hy v hv↦ha y hy v hv n hn⟩
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Wedge Wall Weights
variable {ι:Type} {G:Filter ι} {D h τ C K c A σ β γ:ℝ}
  {m j n l:ℕ} {q:ℕ→ℝ} {t:ι→ Strip D h} {δ r w H g B:ι→ℝ} {p b:ι→ Plane}
  {d:ι→ Fin n→ Plane} {f:ι→ Cn 2→ℝ} {u v:ι→ Plane→ℝ}
structure Setting (G:Filter ι) (t:ι→ Strip D h) (f:ι→ Cn 2→ℝ) (H:ι→ℝ)
    (m:ℕ) (C K c:ℝ) (g:ι→ℝ) (u v:ι→ Plane→ℝ):Prop where
  fam:Family m t
  crew:Crew G (fun i↦(t i).fly) h K g u v
  lim:Z11 g G (𝓝 c)
  scale:Z11 H G (𝓝[>] 0)
  big:1≤ C
  reg:∀ᶠ i in G,Clear (t i)∧ Z4 ℝ ∞ (f i) ∧
    ∀ y,Zone y→∀ x:Plane,‖x‖≤21/10 → |(t i).view (f i) y x| ≤ C
  force:Power G t f (fun i↦(H i)⁻¹) (fun _↦C) m
def Basic (t:Strip D h) (f:Cn 2→ℝ) (H C:ℝ) (j:ℕ) (q:ℕ→ℝ) :=
  ∀ y x,t.test y x→ Ordinary (t.view f y) {x} j (H*t.depth y x) C q
def ratio (H δ r:ι→ℝ) (i:ι):=H i*δ i/r i
def sized (f:ι→ Cn 2→ℝ) (w B:ι→ℝ) (i:ι):=(w i/B i)• f i
structure Spike (G:Filter ι) (t:ι→ Strip D h) (f:ι→ Cn 2→ℝ)
    (H B w δ r:ι→ℝ) (b p:ι→ Plane) (d:ι→ Fin n→ Plane) (A τ:ℝ):Prop where
  growth:Z11 B G atTop
  pos:0≤ A
  peak:∀ᶠ i in G,(t i).test (b i) (p i)∧δ i=(t i).depth (b i) (p i) ∧
    0< r i∧ r i≤ H i*δ i∧(∀ k,‖d i k‖≤ r i)∧0≤ w i ∧
    w i≤ A*(ratio H δ r i)^τ ∧
    B i≤ w i*|mix (Finset.univ.toList.map (d i)) ((t i).view (f i) (b i)) (p i)|
lemma Setting.small (a:Setting G t f H m C K c g u v) (n:ℕ) :
    ∀ᶠ i in G,0< H i∧ H i≤1∧ n*H i≤1/100:=by
  obtain ⟨h₁,h₂⟩:=tendsto_nhdsWithin_iff.mp a.scale
  have h₃:=h₁.const_mul (n:ℝ)
  rw [mul_zero] at h₃
  filter_upwards [h₂,h₁.eventually (ge_mem_nhds Z25),
    h₃.eventually (ge_mem_nhds (by norm_num:(0:ℝ)<1/100))] with i hi he hr using ⟨hi,he,hr⟩
lemma Spike.launch (s:Spike G t f H B w δ r b p d A τ) :
    Launch G t (sized f w B) p d b δ 1:=by
  filter_upwards [s.peak,s.growth.eventually (eventually_gt_atTop 0)] with i hi hb
  obtain ⟨ht,hd,_,_,_,hw,_,he⟩:=hi
  refine ⟨ht,hd,?_⟩
  change 1 ≤ |mix _ (fun x↦w i/B i*((t i).view (f i) (b i) x)) (p i)|
  rw [mix_mul,abs_mul,Z20 (by positivity:0≤ w i/B i),div_mul_eq_mul_div]
  exact (one_le_div hb).mpr he
lemma Spike.escape (s:Spike G t f H B w δ r b p d A τ)
    (a:Setting G t f H m C K c g u v) (ht:0≤τ):Z11 (ratio H δ r) G atTop:=by
  refine peaks_escape (w:=w) (z:=p) (n:=n) (d:=fun i↦Finset.univ.toList.map (d i))
    (V:=fun i↦(t i).view (f i) (b i)) ?_ s.pos (zero_le_one.trans a.big) ht s.growth ?_
  · exact s.peak.mono fun _ hi↦(one_le_div hi.2.2.1).mpr hi.2.2.2.1
  filter_upwards [s.peak,a.reg,a.small n] with i hi hu hh
  obtain ⟨hy,hδ,_,hr,hs,_,hw,hp⟩:=hi
  refine ⟨hp,hw,by simp,fun x hx↦hu.2.2 _ hy.zone _ ?_⟩
  have hd:∀ z∈ Finset.univ.toList.map (d i),‖z‖≤ r i:=by simpa using hs
  have h:=hx.trans (list_reach hd)
  simp only [List.length_map,Finset.length_toList,Finset.card_univ,Fintype.card_fin] at h
  have hl:=hr.trans (Z9 hh.1.le (hδ.le.trans ((t i).depth_le _ _)))
  exact (Z18 x (p i)).trans (by
    linarith [hu.1.test_in hy,hh.2.2,Z0 hl (Nat.cast_nonneg n)])
def halfR (H δ r:ι→ℝ) (i:ι):=ratio H δ r i/2
lemma halfR_mul {δ H r:ℝ} (hr:0< r) :
    H*δ/r/2*r= H*(δ/2):=by field_simp
lemma Spike.steps (s:Spike G t f H B w δ r b p d A τ)
    (a:Setting G t f H m C K c g u v) :
    Z11 r G (𝓝[>] 0)∧ Z11 (fun i↦δ i/r i) G atTop ∧
      ∀ᶠ i in G,1≤(H i)⁻¹∧ halfR H δ r i*((H i)⁻¹*r i)≤1:=by
  have hb:∀ᶠ i in G,0< r i∧ r i≤ H i∧(H i)⁻¹≤δ i/r i ∧
      1≤(H i)⁻¹∧ halfR H δ r i*((H i)⁻¹*r i)≤1:=by
    filter_upwards [s.peak,a.small n] with i hi he
    obtain ⟨ht,hδ,hr,h₁,_⟩:=hi
    have hd:=hδ.le.trans ((t i).depth_le _ _)
    have hp:=he.1
    refine ⟨hr,h₁.trans (Z9 hp.le hd),?_,one_le_inv₀ hp |>.mpr he.2.1,?_⟩
    · rw [le_div_iff₀ hr,inv_mul_le_iff₀ hp]
      exact h₁
    rw [halfR,ratio,show H i*δ i/r i/2*((H i)⁻¹*r i)=δ i/2 by field_simp]
    linarith
  refine ⟨tendsto_nhdsWithin_iff.mpr ⟨?_,hb.mono (fun _ h↦h.1)⟩,?_,hb.mono (fun _ h↦h.2.2.2)⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (a.scale.mono_right nhdsWithin_le_nhds) (hb.mono fun _ h↦h.1.le) (hb.mono fun _ h↦h.2.1)
  exact tendsto_atTop_mono' _ (hb.mono fun _ h↦h.2.2.1) (tendsto_inv_nhdsGT_zero.comp a.scale)
lemma Spike.quote (s:Spike G t f H B w δ r b p d A τ)
    (a:Setting G t f H m C K c g u v) (hn:2^n≤ m) (ht:0≤τ) (ht':τ< n)
    (hg:∃ γ α,Grades n j q τ γ α)
    (hq:∀ k:ℕ,0< k→ k≤ j+1→0≤ q k)
    (hl:∀ᶠ i in G,Basic (t i) (f i) (H i) (2*B i) j q) :
    (∃ Y,Quote G t (sized f w B) δ r (halfR H δ r) p d m j q τ Y K c g u v) ∧
    QuietForce G t (sized f w B) r n:=by
  obtain ⟨hr,hd,hc⟩:=s.steps a
  have hR:Z11 (halfR H δ r) G atTop:=(s.escape a ht).atTop_div_const (by norm_num)
  let Y:=2*A*(2:ℝ)^τ
  have hy:0≤ Y:=by have:=s.pos; unfold Y; positivity
  have hw:∀ᶠ i in G,0≤ w i/B i∧ C≤2*B i ∧
      w i/B i*(2*B i)≤ Y*(halfR H δ r i)^τ:=by
    filter_upwards [s.peak,s.growth.eventually (Z27 C),
      hR.eventually (eventually_gt_atTop 0)] with i hi hb he
    obtain ⟨_,_,_,_,_,hw,hb',_⟩:=hi
    have hi:=zero_lt_one.trans_le (a.big.trans hb)
    refine ⟨by positivity,by linarith,?_⟩
    rw [show w i/B i*(2*B i)=2*w i by field_simp]
    refine (Z0 hb' zero_le_two).trans_eq ?_
    unfold Y
    rw [Z14 (2*A),← Real.mul_rpow zero_le_two he.le,
      show 2*halfR H δ r i= ratio H δ r i by unfold halfR; ring,Z14]
  have hf:Power G t (sized f w B) (fun i↦(H i)⁻¹) (fun i↦Y*(halfR H δ r i)^τ) m:=by
    apply a.force.smul
    filter_upwards [hw,hc,a.reg] with i hi he ha
    exact ⟨ha.2.1,hi.1,(Z0 hi.2.1 hi.1).trans hi.2.2,
      zero_le_one.trans he.1⟩
  have hm:n≤ m:=(Nat.lt_two_pow_self (n:=n)).le.trans hn
  refine ⟨⟨Y,a.fam,hn,hg,ht',a.crew,a.lim,hr,hd,hR,?_,hy,⟨_,hf.driven hn,hc⟩,?_⟩,
    hf.quiet hy hm ht' hR ?_⟩
  · filter_upwards [a.reg,s.peak] with i he hi
    obtain ⟨ht,hδ,_,_,hs,_⟩:=hi
    rw [hδ]
    exact ⟨he.1,he.2.1.const_smul (w i/B i),hs,ht.2,(t i).depth_le _ _⟩
  · filter_upwards [hw,hl,a.small n,(tendsto_nhdsWithin_iff.mp hr).2] with i hi he hh hr' y x ht hx
    exact (he y x ht).reduce le_rfl
      ((halfR_mul hr').le.trans (Z0 hx hh.1.le)) hi.1 hi.2.2 hq
  exact ((tendsto_nhdsWithin_iff.mp hr).2.and hc)
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Wall Weights
variable {ι:Type} {G:Filter ι} {D h t₁ C K c σ β γ:ℝ}
  {m j n l:ℕ} {q:ℕ→ℝ} {t:ι→ Strip D h} {H g B:ι→ℝ}
  {f:ι→ Cn 2→ℝ} {u v:ι→ Plane→ℝ}
def PairsAt (t:Strip D h) (f:Cn 2→ℝ) (u v:Plane→ℝ) (H C:ℝ) (n:ℕ) (s:ℝ) :=
  ∀ y x,t.test y x →
    Mixed (t.view f y) x (ray u x) (other v x) n (H*t.depth y x) s C
def SingleAt (t:Strip D h) (f:Cn 2→ℝ) (u:Plane→ℝ) (H C:ℝ) (n:ℕ) (s:ℝ) :=
  ∀ y x,t.test y x→ Stays (t.fly false) (215/100) x →
    Pure (t.view f y) x (ray u x) n (H*t.depth y x) s C
lemma finite_bound {t:Strip D h} {f:Cn 2→ℝ} (ht:Clear t) (hf:Z4 ℝ ∞ f) (n:ℕ) :
    ∃ C,0≤ C∧∀ y x,t.test y x→ Smooth (t.view f y) x n C:=by
  let V:=fun a:Plane × Plane↦t.view f a.1 a.2
  have he:Z4 ℝ ∞ V :=
    hf.comp ((t.sys.chart_reg t.o).comp (contDiff_fst.prodMk (unite.contDiff.comp contDiff_snd)))
  let Z:={z:Plane // ‖z‖≤4}
  have hb:=(Budget.fixed (n:=n) (ι:=Z) he).freeze
    (c:=fun z↦z.1) (fun z↦z.2)
  obtain ⟨C,hC,h⟩:=hb (n+3) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  refine ⟨C,zero_le_one.trans hC,?_⟩
  intro y x hx p hp k _ hk
  have hy:‖y‖≤4:=by
    simp only [Prod.norm_def,max_le_iff,Real.norm_eq_abs]
    exact ⟨hx.zone.1.trans (by norm_num),hx.1⟩
  have h':=h ⟨y,hy⟩ p ((Z18 _ x).trans (by linarith [ht.test_in hx]))
  exact ⟨(h'.reg.of_le (smooth_order k)).contDiffAt,h'.bound _ hk⟩
lemma Setting.finite (a:Setting G t f H m C K c g u v)
    (e:Tempo h c σ β n j γ) :
    ∀ᶠ i in G,
      ((∃ b,Basic (t i) (f i) (H i) b j (grades n j γ)) ∧
        Monotone (fun b↦Basic (t i) (f i) (H i) b j (grades n j γ))) ∧
      ((∃ b,PairsAt (t i) (f i) (u i) (v i) (H i) b n (σ+0.002)) ∧
        Monotone (fun b↦PairsAt (t i) (f i) (u i) (v i) (H i) b n (σ+0.002))) ∧
      ((∃ b,SingleAt (t i) (f i) (u i) (H i) b n (σ+0.001)) ∧
        Monotone (fun b↦SingleAt (t i) (f i) (u i) (H i) b n (σ+0.001))):=by
  filter_upwards [a.reg,a.crew,a.small n] with i hi hu hs
  obtain ⟨L,hL,hl⟩:=finite_bound hi.1 hi.2.1 n
  have he (y x):=(Z9 hs.1.le ((t i).depth_le y x)).trans hs.2.1
  have hr (x):‖ray (u i) x‖=1:=vec_unit (hu.axes.slow x)
  have hn:=e.bands.size
  refine ⟨⟨⟨L,?_⟩,?_⟩,⟨⟨L,?_⟩,?_⟩,⟨⟨L,?_⟩,?_⟩⟩
  · intro y x hx
    exact smooth_ordinary (fun _ hz↦(mem_singleton_iff.mp hz).symm ▸ hl y x hx) (by omega)
      (he y x) hL (fun k hk hk'↦(e.first hk hk').2.1.le)
  · intro _ _ hb ha y x hx z hz d hd hd' r hr hr' h
    exact (ha y x hx z hz d hd hd' r hr hr' h).trans hb
  · intro y x hx
    exact (hl y x hx).mixed (he y x) hL (by linarith [e.bands.far])
      (hr x) (hu.axes.other_unit x)
  · intro _ _ hb ha y x hx r hr hr' a b ha' hb' ha'' hb'' d hd hs'
    exact (ha y x hx r hr hr' a b ha' hb' ha'' hb'' d hd hs').trans hb
  · intro y x hx _
    exact (hl y x hx).pure (by omega) (he y x) hL (by linarith [e.bands.far]) (hr x)
  intro _ _ hb ha y x hx h r hr hr' d hd hs'
  exact (ha y x hx h r hr hr' d hd hs').trans hb
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Wall Weights
variable {ι:Type} {U:Ultrafilter ι} {D h C K c σ β γ:ℝ}
  {m j n l:ℕ} {t:ι→ Strip D h} {H g B:ι→ℝ}
  {f:ι→ Cn 2→ℝ} {u v:ι→ Plane→ℝ}
lemma first_fail {t:Strip D h} {f:Cn 2→ℝ} {H B:ℝ} {q:ℕ→ℝ}
    (ha : ¬ Basic t f H B j q) :
    ∃ k:Fin (j+1),∃ b p r,∃ d:Fin (k.val+1)→ Plane,t.test b p ∧
      0< r∧ r≤ H*t.depth b p∧(∀ a,‖d a‖≤ r) ∧
      B≤(H*t.depth b p/r)^(q (k.val+1))*|mix (Finset.univ.toList.map d) (t.view f b) p| := by
  by_contra he
  apply ha
  intro b p ht x hx d hd hj r hr hr' hs
  rw [mem_singleton_iff] at hx
  subst x
  by_contra! hn
  let k:Fin (j+1):=⟨d.length-1,by omega⟩
  have hk:d.length= k.val+1:=by simp only [k]; omega
  obtain ⟨e,h⟩:=indexed d _ hk
  apply he
  refine ⟨k,b,p,r,e,ht,hr,hr',?_,?_⟩
  · rw [← h] at hs
    simpa using hs
  rw [h,← hk]
  exact hn.le
lemma Setting.first (a:Setting (↑U) t f H m C K c g u v)
    (e:Tempo h c σ β n j γ) (hn:2^n≤ m) :
    ∃ L,1≤ L∧∀ᶠ i in (U:Filter ι),Basic (t i) (f i) (H i) L j (grades n j γ):=by
  by_contra he
  obtain ⟨B,hB,h⟩:=Weights.unbounded ((a.finite e).mono fun _ hi↦hi.1) he
  obtain ⟨k,hk⟩:=Weights.pick (h.mono fun _ hi↦first_fail hi.2.2)
  obtain ⟨b,hk⟩:=Filter.skolem.mp hk
  obtain ⟨p,hk⟩:=Filter.skolem.mp hk
  obtain ⟨r,hk⟩:=Filter.skolem.mp hk
  obtain ⟨d,hk⟩:=Filter.skolem.mp hk
  let δ (i):=(t i).depth (b i) (p i)
  let q:=grades n j γ
  let w (i):=(ratio H δ r i)^(q (k.val+1))
  have hh:Spike (↑U) t f H B w δ r b p d 1 (q (k.val+1)):=by
    refine ⟨hB,Z21,?_⟩
    filter_upwards [hk] with i hi
    obtain ⟨ht,hr,hr',hs,hb⟩:=hi
    have hi':0< ratio H δ r i:=div_pos (hr.trans_le hr') hr
    exact ⟨ht,rfl,hr,hr',hs,(Real.rpow_pos_of_pos hi' _).le,le_of_eq (one_mul _).symm,hb⟩
  have hj:=Nat.le_of_lt_succ k.isLt
  have hkk:=Nat.succ_le_succ hj
  have hkn:k.val+1≤ n:=by have:=e.bands.size; omega
  obtain ⟨ht,ht',hs⟩:=e.first (Nat.succ_pos k.val) hkk
  have hb:∀ᶠ i in (U:Filter ι),Basic (t i) (f i) (H i) (2*B i) k.val q:=by
    filter_upwards [h] with i hi y x hy z hz d hd hl
    exact hi.2.1 y x hy z hz d hd (hl.trans hkk)
  obtain ⟨⟨_,hp⟩,hf⟩:=hh.quote a ((Nat.pow_le_pow_right (by decide) hkn).trans hn) ht.le ht'
    ⟨_,_,e.bands.ordinary hj⟩ (fun _ h₁ h₂↦(e.first h₁ (h₂.trans hkk)).1.le) hb
  obtain ⟨_,ho⟩:=hp.first (by omega) le_rfl
  exact ho.impossible hh.launch one_pos (by simpa using hf) ht.le e.pos e.speed
    (fun _↦hs) (by simp)
lemma Setting.extend (a:Setting (↑U) t f H m C K c g u v)
    (e:Tempo h c σ β n j γ) {L:ℝ} (hL:C≤ L)
    (ha:∀ᶠ i in (U:Filter ι),Basic (t i) (f i) (H i) L j (grades n j γ))
    {b p:ι→ Plane} (hb:∀ᶠ i in (U:Filter ι),(t i).test (b i) (p i)) :
    ∀ᶠ i in (U:Filter ι),let A:=H i*(t i).depth (b i) (p i); 
      Ordinary ((t i).view (f i) (b i)) (Z13 (p i) (n*A)) j A
        (2^n*(2^n*L)) (grades n j γ):=by
  let δ:=fun i↦(t i).depth (b i) (p i)
  let r:=fun i↦H i*δ i
  have hh:∀ᶠ i in (U:Filter ι),0< r i∧ r i≤ H i:=by
    filter_upwards [a.small n,hb] with i hi he using
      ⟨mul_pos hi.1 he.2,Z9 hi.1.le ((t i).depth_le _ _)⟩
  have hr:Z11 r U (𝓝[>] 0):=tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (a.scale.mono_right nhdsWithin_le_nhds) (hh.mono fun _ h↦h.1.le)
      (hh.mono fun _ h↦h.2),hh.mono fun _ h↦h.1⟩
  have he:Z11 (fun i↦δ i/r i) U atTop:=by
    apply (tendsto_inv_nhdsGT_zero.comp a.scale).congr'
    filter_upwards [hb] with i hi
    exact (div_mul_cancel_right₀ hi.2.ne' _).symm
  have hp:∀ᶠ i in (U:Filter ι),δ i∈ Ioc 0 1∧‖p i‖≤3:=by
    filter_upwards [hb,a.reg] with i hi hu using
      ⟨⟨hi.2,(t i).depth_le _ _⟩,(hu.1.test_in hi).trans (by norm_num)⟩
  have hn:=e.bands.size
  have hn':0<(n:ℝ):=by exact_mod_cast (show 0< n by omega)
  filter_upwards [a.fam.widen hp he hr hn',ha,a.reg,a.small n,hb,hh] with i hi hg hu hs ht hh'
  have hd:=hi (b i) ⟨ht.1,by unfold δ; linarith [ht.2]⟩
  have hL':=(zero_le_one.trans a.big).trans hL
  refine Ordinary.double ?_ (by omega) (fun _ hk hl↦(e.first hk hl).2.1.le) hL' ?_
  · intro x hx
    obtain ⟨ht',hh⟩:=hd _ hx
    have hl:H i*δ i/2≤ H i*(t i).depth (b i) x:=by
      rw [mul_div_assoc]
      exact Z0 hh hs.1.le
    have h:=(hg _ _ ht').reduce le_rfl hl Z21 (one_mul L).le
      (fun _ hk hl↦(e.first hk hl).1.le)
    simpa using h x rfl
  intro x hx y hy
  rw [Z17,Z5] at hx
  have hl:=(Z0 hh'.2 hn'.le).trans hs.2.2
  apply le_trans _ hL
  apply hu.2.2 _ ht.zone
  have hy':‖y-x‖≤ n*r i:=hy
  have hx':‖x-p i‖≤ n*r i:=hx
  linarith [Z18 y x,Z18 x (p i),hu.1.test_in ht]
lemma second_fail {t:Strip D h} {f:Cn 2→ℝ} {H B:ℝ} {u v:Plane→ℝ}
    (ha : ¬ PairsAt t f u v H B n σ) :
    ∃ b p r x y,∃ z:List Plane,∃ d:Fin n→ Plane,t.test b p∧0< r∧ r≤ H*t.depth b p ∧
      0 < |x| ∧ 0 < |y| ∧ |x| ≤ r ∧ |y| ≤ r∧ z.length+2= n ∧
      (∀ w∈ z,‖w‖≤ r) ∧
      Finset.univ.toList.map d=(y• other v p)::(x• ray u p)::z ∧
      B≤ weight σ (H*t.depth b p/r) (|x|/r) (|y|/r) *
        |mix (Finset.univ.toList.map d) (t.view f b) p| := by
  by_contra he
  apply ha
  intro b p ht r hr hr' x y hx hy hx' hy' z hz hs
  by_contra! hn
  obtain ⟨d,hd⟩:=indexed ((y• other v p)::(x• ray u p)::z) n hz
  exact he ⟨b,p,r,x,y,z,d,ht,hr,hr',hx,hy,hx',hy',hz,hs,hd,hd.symm ▸ hn.le⟩
lemma Setting.second (a:Setting (↑U) t f H m C K c g u v)
    (e:Tempo h c σ β n j γ) (hn:2^n≤ m) :
    ∃ L,1≤ L∧∀ᶠ i in (U:Filter ι),
      PairsAt (t i) (f i) (u i) (v i) (H i) L n (σ+0.002):=by
  by_contra he
  obtain ⟨B,hB,h⟩:=Weights.unbounded ((a.finite e).mono fun _ hi↦hi.2.1) he
  obtain ⟨b,hk⟩:=Filter.skolem.mp (h.mono fun _ hi↦second_fail hi.2.2)
  obtain ⟨p,hk⟩:=Filter.skolem.mp hk
  obtain ⟨r,hk⟩:=Filter.skolem.mp hk
  obtain ⟨x,hk⟩:=Filter.skolem.mp hk
  obtain ⟨y,hk⟩:=Filter.skolem.mp hk
  obtain ⟨z,hk⟩:=Filter.skolem.mp hk
  obtain ⟨d,hk⟩:=Filter.skolem.mp hk
  let δ:=fun i↦(t i).depth (b i) (p i)
  let T:=σ+0.002
  let w:=fun i↦weight T (ratio H δ r i) (|x i|/r i) (|y i|/r i)
  obtain ⟨J,hJ,hb⟩:=a.first e hn
  let L:=max C J
  have hl:1≤ L:=a.big.trans (Z24 _ _)
  have hL:∀ᶠ i in (U:Filter ι),Basic (t i) (f i) (H i) L j (grades n j γ):=by
    filter_upwards [hb,a.finite e] with i hi hu using hu.1.2 (Z26 C J) hi
  have hx:=a.extend e (Z24 C J) hL (b:=b) (p:=p) (hk.mono fun _ hi↦hi.1)
  let W:=(2:ℝ)^n*(2^n*L)
  have hw:1≤ W:=Z16 (one_le_pow₀ (by norm_num))
    (Z16 (one_le_pow₀ (by norm_num)) hl)
  have h₁:Spike (↑U) t f H B w δ r b p d (2^n*W) (σ+0.005):=by
    refine ⟨hB,by positivity,?_⟩
    filter_upwards [hk,hx,a.crew,h,a.small n] with i hi he hu ha hh
    obtain ⟨hz,hr,hr',hx,hy,hx',hy',hlen,hs,hd,hp⟩:=hi
    have hr₀:=hr.trans_le hr'
    have hR:1≤ ratio H δ r i:=(one_le_div hr).mpr hr'
    have hR':ratio H δ r i*r i= H i*δ i:=div_mul_cancel₀ _ hr.ne'
    have hv:‖other (v i) (p i)‖=1:=hu.axes.other_unit _
    have hu':‖ray (u i) (p i)‖=1:=vec_unit (hu.axes.slow _)
    have hd':∀ a∈ Finset.univ.toList.map (d i),‖a‖≤ r i:=by
      rw [hd]
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · simpa [Z36,hv] using hy'
      rcases List.mem_cons.mp hz with rfl|hz
      · simpa [Z36,hu'] using hx'
      exact hs _ hz
    refine ⟨hz,rfl,hr,hr',by simpa using hd',weight_pos.le,?_,hp⟩
    have hs':∃ a∈ Finset.univ.toList.map (d i),
        ‖a‖≤ min (|x i|/r i) (|y i|/r i)* r i:=by
      rw [hd,show min (|x i|/r i) (|y i|/r i)*r i= min |x i| |y i| by
        rw [min_div_div_right hr.le,div_mul_cancel₀ _ hr.ne']]
      rcases le_total |x i| |y i| with hxy|hxy
      · exact ⟨x i• ray (u i) (p i),by simp,by simp [Z36,hu',hxy]⟩
      exact ⟨y i• other (v i) (p i),by simp,by simp [Z36,hv,hxy]⟩
    have hδ:=(t i).depth_le (b i) (p i)
    change Ordinary _ _ _ (H i*δ i) W _ at he
    have he':Ordinary ((t i).view (f i) (b i)) (Z13 (p i) (n*(H i*δ i))) j (ratio H δ r i*r i) W
        (grades n j γ):=by rw [hR']; exact he
    rw [show σ+0.005=σ+0.002+0.003 by ring]
    apply e.bands.cutoff he' hr hR
      (hR'.le.trans ((Z9 hh.1.le hδ).trans hh.2.1)) hw
      ⟨div_pos hx hr,(div_le_one hr).mpr hx'⟩ ⟨div_pos hy hr,(div_le_one hr).mpr hy'⟩
      (by simp) hd' hs' _ (ha.1.trans hp)
    intro q hq
    rw [Z17,Z5]
    exact hq.trans (Z0 hr' (Nat.cast_nonneg _))
  have hb':∀ᶠ i in (U:Filter ι),Basic (t i) (f i) (H i) (2*B i) j (grades n j γ):=by
    filter_upwards [hL,hB.eventually (Z27 L),a.finite e] with i hi hu he
    exact he.1.2 (by linarith) hi
  obtain ⟨⟨_,hq⟩,hf⟩:=h₁.quote a hn (by linarith [e.bands.high]) (by linarith [e.bands.far])
    ⟨_,_,e.bands.higher (by linarith) le_rfl⟩ (fun _ h h'↦(e.first h h').1.le) hb'
  have h₂:Coupled (↑U) t (sized f w B) δ r (halfR H δ r) u v n T (fun i↦2*w i):=by
    filter_upwards [h,hk,a.small n] with i hi he hh q m hq hm
    have hb:=zero_lt_one.trans_le hi.1
    have hw:0< w i:=weight_pos
    exact (hi.2.1 _ _ hq).reduce (by linarith [e.bands.high])
      ((halfR_mul he.2.1).le.trans (Z0 hm hh.1.le))
      (div_pos hw hb).le (by apply le_of_eq; field_simp)
  have h₃:Dyad (↑U) p d r (halfR H δ r) u v T (fun i↦2*w i) (2*2^T):=by
    filter_upwards [hk] with i hi
    obtain ⟨_,hr,hr',hx,hy,hx',hy',hlen,hs,hd,_⟩:=hi
    refine ⟨x i,y i,z i,hd,hlen,hs,hx,hy,hx',hy',?_⟩
    have hh:0< halfR H δ r i:=div_pos (div_pos (hr.trans_le hr') hr) zero_lt_two
    unfold w
    rw [Z14,← weight_mul zero_lt_two hh,show 2*halfR H δ r i= ratio H δ r i by
      unfold halfR; ring]
  obtain ⟨_,ho⟩:=hq.second (by unfold T; linarith [e.bands.far]) h₂ h₃ (by positivity)
  exact ho.impossible h₁.launch one_pos (by simpa using hf) e.two.1.le e.pos e.speed
    (fun _↦e.two.2) (by simp)
lemma third_fail {t:Strip D h} {f:Cn 2→ℝ} {H B:ℝ} {u:Plane→ℝ}
    (ha : ¬ SingleAt t f u H B n σ) :
    ∃ b p r,∃ z:List ℝ,∃ d:Fin n→ Plane,t.test b p ∧
      Stays (t.fly false) (215/100) p∧0< r∧ r≤ H*t.depth b p ∧
      z.length= n∧(∀ a∈ z,|a| ≤ r) ∧
      Finset.univ.toList.map d= z.map (· • ray u p) ∧
      B≤(H*t.depth b p/r)^σ * |mix (Finset.univ.toList.map d) (t.view f b) p| := by
  by_contra he
  apply ha
  intro b p ht hp r hr hr' z hz hs
  by_contra! hn
  obtain ⟨d,hd⟩:=indexed (z.map (· • ray u p)) n (by simpa using hz)
  exact he ⟨b,p,r,z,d,ht,hp,hr,hr',hz,hs,hd,hd.symm ▸ hn.le⟩
lemma Setting.third (a:Setting (↑U) t f H m C K c g u v)
    (e:Tempo h c σ β n j γ) (hn:2^n≤ m) :
    ∃ L,1≤ L∧∀ᶠ i in (U:Filter ι),
      SingleAt (t i) (f i) (u i) (H i) L n (σ+0.001):=by
  by_contra he
  obtain ⟨B,hB,h⟩:=Weights.unbounded ((a.finite e).mono fun _ hi↦hi.2.2) he
  obtain ⟨b,hk⟩:=Filter.skolem.mp (h.mono fun _ hi↦third_fail hi.2.2)
  obtain ⟨p,hk⟩:=Filter.skolem.mp hk
  obtain ⟨r,hk⟩:=Filter.skolem.mp hk
  obtain ⟨z,hk⟩:=Filter.skolem.mp hk
  obtain ⟨d,hk⟩:=Filter.skolem.mp hk
  let δ:=fun i↦(t i).depth (b i) (p i)
  let T:=σ+0.001
  let w:=fun i↦(ratio H δ r i)^T
  have hp:Stream (↑U) (fun i↦(t i).fly) p:=hk.mono fun _ hi↦hi.2.1
  have h₁:Spike (↑U) t f H B w δ r b p d 1 T:=by
    refine ⟨hB,Z21,?_⟩
    filter_upwards [hk,a.crew] with i hi hu
    obtain ⟨hz,_,hr,hr',_,hs,hd,he⟩:=hi
    have hw:0< ratio H δ r i:=div_pos (hr.trans_le hr') hr
    refine ⟨hz,rfl,hr,hr',?_,(Real.rpow_pos_of_pos hw _).le,le_of_eq (one_mul _).symm,he⟩
    have hh:‖ray (u i) (p i)‖=1:=vec_unit (hu.axes.slow _)
    have hs':∀ a∈ Finset.univ.toList.map (d i),‖a‖≤ r i:=by
      rw [hd]
      simpa [Z36,hh] using hs
    simpa using hs'
  obtain ⟨J,_,hj⟩:=a.first e hn
  obtain ⟨L,_,hl⟩:=a.second e hn
  have hb':∀ᶠ i in (U:Filter ι),Basic (t i) (f i) (H i) (2*B i) j (grades n j γ):=by
    filter_upwards [hj,h,hB.eventually (Z27 J),a.finite e] with i hi he hu ha
    exact ha.1.2 (by linarith [he.1]) hi
  have ht:0≤ T:=by unfold T; linarith [e.bands.high]
  have ht':T< n:=by unfold T; linarith [e.bands.far]
  obtain ⟨⟨_,hq⟩,hf⟩:=h₁.quote a hn ht ht'
    ⟨_,_,e.bands.higher (by unfold T; linarith) (by unfold T; linarith)⟩
    (fun _ h h'↦(e.first h h').1.le) hb'
  have h₂:Coupled (↑U) t (sized f w B) δ r (halfR H δ r) u v n (σ+0.002)
      (fun i↦2*w i):=by
    filter_upwards [h,hk,hl,hB.eventually (Z27 L),a.small n] with
      i hi he ho hu hh q m hq hm
    have hb:=zero_lt_one.trans_le hi.1
    have hr:0< ratio H δ r i:=div_pos (he.2.2.1.trans_le he.2.2.2.1) he.2.2.1
    have hw:0< w i:=Real.rpow_pos_of_pos hr _
    exact (ho _ _ hq).reduce (by linarith [e.bands.high])
      ((halfR_mul he.2.2.1).le.trans (Z0 hm hh.1.le))
      (div_pos hw hb).le (by
        rw [div_mul_eq_mul_div,Z44 hb]
        exact (Z0 (hu.trans (by linarith:B i≤2*B i)) hw.le).trans_eq
          (by ring))
  have h₃:Aligned (↑U) t (sized f w B) δ r (halfR H δ r) u n T (fun i↦2*w i):=by
    filter_upwards [h,hk,a.small n] with i hi he hh q m hq hm hs
    have hb:=zero_lt_one.trans_le hi.1
    have hr:0< ratio H δ r i:=div_pos (he.2.2.1.trans_le he.2.2.2.1) he.2.2.1
    have hw:0< w i:=Real.rpow_pos_of_pos hr _
    exact (hi.2.1 _ _ hq hs).reduce ht
      ((halfR_mul he.2.2.1).le.trans (Z0 hm hh.1.le))
      (div_pos hw hb).le (by apply le_of_eq; field_simp)
  have h₄:Line (↑U) p d r (halfR H δ r) u T (fun i↦2*w i) (fun i↦2*w i) (2*2^T):=by
    filter_upwards [hk] with i hi
    obtain ⟨_,_,hr,hr',hlen,hs,hd,_⟩:=hi
    have hh:0< halfR H δ r i:=div_pos (div_pos (hr.trans_le hr') hr) zero_lt_two
    have he:2*w i≤2*2^T*(halfR H δ r i)^T:=by
      unfold w
      rw [Z14,← Real.mul_rpow zero_le_two hh.le,show 2*halfR H δ r i= ratio H δ r i by
        unfold halfR; ring]
    exact ⟨z i,hd,hlen,hs,he,he⟩
  obtain ⟨_,ho⟩:=hq.third (by have:=e.bands.size; omega) ht' (by unfold T; linarith)
    h₂ h₃ hp h₄ (by positivity)
  exact ho.impossible h₁.launch one_pos (by simpa using hf) ht e.pos e.speed (by simp)
    (fun _↦⟨e.one.1,e.one.2,a.crew.past hp,fun h'↦a.crew.centre hp h'⟩)
end
end Circuit
namespace Weights
noncomputable section
open Wall
lemma Ordinary.wider {X:Type} [Z2 X] {v:X→ℝ}
    {S:Set X} {H C L:ℝ} {j n:ℕ} {q:ℕ→ℝ}
    (h:Ordinary v S j (H/2) C q) (hn:j+1≤ n)
    (hq:∀ k:ℕ,0< k→ k≤ j+1→ q k≤ k) (hC:0≤ C) (hL:1≤ L)
    (hb:∀ z∈ S,∀ u,‖u-z‖≤ n*(L*H) → |v u| ≤ C) :
    Ordinary v S j (L*H) ((2*L)^n*(2^n*C)) q:=by
  intro z hz d hd hj r hr hr' hs
  have hl:=hj.trans hn
  have hy:q d.length≤ n:=(hq _ hd hj).trans (by exact_mod_cast hl)
  have cap {x:ℝ} (h₀:1≤ x) (h₁:x≤2*L):x^(q d.length)≤(2*L)^n :=
    (Real.rpow_le_rpow_of_exponent_le h₀ hy).trans
      ((Real.rpow_natCast _ _).le.trans (by gcongr))
  have h₁:1≤2*L:=by linarith
  have hL₀:=zero_lt_one.trans_le hL
  rcases le_total r (H/2) with hl'|hl'
  · have hH:=hr.trans_le hl'
    rw [show L*H/r=2*L*(H/2/r) by ring,Real.mul_rpow (by linarith)
      (div_nonneg (hr.trans_le hl').le hr.le),Z14]
    exact mul_le_mul (cap h₁ le_rfl)
      ((h z hz d hd hj r hr hl' hs).trans
      (Z22 hC (one_le_pow₀ (by norm_num)))) (by positivity) (by positivity)
  have hv:=mix_bound (v:=v) (C:=C) (z:=z) d (fun u hu↦hb z hz u
    (hu.trans ((list_reach hs).trans (mul_le_mul (by exact_mod_cast hl) hr' hr.le
      (Nat.cast_nonneg n)))))
  exact mul_le_mul (cap ((one_le_div hr).mpr hr')
    ((Z44 hr).mpr (by nlinarith)))
    (hv.trans (Z1 (pow_le_pow_right₀ (by norm_num) hl) hC))
    (abs_nonneg _) (by positivity)
end
end Weights
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Wedge Wall Weights
variable {ι:Type} {G:Filter ι} {D h τ C K c A σ β γ:ℝ}
  {m j n l:ℕ} {q:ℕ→ℝ} {t:ι→ Strip D h} {δ r w H g B:ι→ℝ} {p b:ι→ Plane}
  {d:ι→ Fin n→ Plane} {f:ι→ Cn 2→ℝ} {u v:ι→ Plane→ℝ}
lemma Setting.prices (a:Setting G t f H m C K c g u v)
    (e:Tempo h c σ β n j γ) (hn:2^n≤ m)
    (ha:∀ᶠ i in G,Basic (t i) (f i) (H i) A j (grades n j γ))
    (hb:1≤ A) {s:Bool} {k:ℕ} (hv:Visit G t p s k) :
    Prices G t f (arena t p (fun _↦1) s k) (port t p s k) H j n (grades n j γ) τ:=by
  intro L hL
  let B:=max A C
  have hB:0≤ B:=zero_le_one.trans (hb.trans (Z24 _ _))
  have hC:=zero_le_one.trans a.big
  have h₁:=zero_lt_one.trans_le hL
  refine ⟨max ((2*L)^n*(2^n*B)) (C*L^(2^n)),by positivity,fun P hP ↦ ?_⟩
  have hh:∀ᶠ i in G,(1:ℝ)∈ Ioc 0 1∧‖port t p s k i‖≤3 :=
    hv.mono fun _ hi↦⟨⟨one_pos,le_rfl⟩,(hi k le_rfl).trans (by norm_num)⟩
  have hlim:Z11 (fun i↦1/H i) G atTop:=by
    simpa only [one_div,Function.comp_def] using tendsto_inv_nhdsGT_zero.comp a.scale
  have h₀:=a.scale.mono_right nhdsWithin_le_nhds
  filter_upwards [a.fam.widen hh hlim a.scale hP,ha,a.reg,a.force.driven hn,hv,
    (tendsto_nhdsWithin_iff.mp a.scale).2,hlim.eventually (Z27 L),
    (h₀.const_mul (P+n*L)).eventually (ge_mem_nhds
      (by rw [mul_zero]; norm_num:(P+n*L)*0<1/50))]
    with i hwide hi hreg hforce he hp hl hsize
  have hpos:0< H i:=hp
  have hlh:=(le_div_iff₀ hpos).mp hl
  refine ⟨1,(L*H i)⁻¹,⟨le_rfl,one_le_inv₀ (by positivity) |>.mpr hlh,by field_simp; norm_num⟩,?_⟩
  intro y hy
  have hz:=canvas_zone (x:=port t p s k i) one_pos hy
  refine ⟨hz,?_,?_⟩
  · have hb₁:Ordinary ((t i).view (f i) y) (Z13 (port t p s k i) (P*H i)) j
        (H i/2) B (grades n j γ):=by
      intro x hx
      obtain ⟨ht,hd⟩:=hwide y hy x hx
      have ho:=(hi _ _ ht).reduce (A:=1) (B:=B) (L:=H i/2) le_rfl
        (by nlinarith) Z21 (by rw [one_mul]; exact Z24 _ _)
        (fun _ hq hq'↦(e.first hq hq').1.le)
      simpa using ho x rfl
    have hj:j+1≤ n:=by have:=e.bands.size; omega
    have ho:=hb₁.wider hj (fun _ hk hk'↦(e.first hk hk').2.1.le) hB hL (by
      intro x hx w hw
      apply le_trans (hreg.2.2 _ hz _ _) (Z26 A C)
      rw [Z17,Z5] at hx
      have h₃:‖port t p s k i‖≤206/100:=he _ le_rfl
      linarith [norm_sub_norm_le x (port t p s k i),norm_sub_norm_le w x])
    rw [← one_mul (L*H i)] at ho
    simpa only [one_mul] using ho.osc (A:=1) (τ:=τ) (D:=max ((2*L)^n*(2^n*B)) (C*L^(2^n)))
      (by positivity) le_rfl Z21 (by rw [one_mul,Real.one_rpow,mul_one]; exact Z24 _ _)
  intro w hw l hl
  obtain ⟨h₁',h₂⟩:=hforce y hz w hw l hl
  refine ⟨h₁',h₂.trans ?_⟩
  rw [Real.one_rpow,mul_one,show (H i)⁻¹= L*(L*H i)⁻¹ by field_simp,mul_pow,← Z14]
  exact Z1
    ((Z0 (pow_le_pow_right₀ hL hl) hC).trans (Z26 _ _))
    (by positivity)
lemma Setting.clipped (a:Setting G t f H m C K c g u v)
    {s:Bool} {k:ℕ} (hv:Visit G t p s k)
    (hd:∀ᶠ i in G,∀ l,‖d i l‖≤ H i) :
    Charge G t f (arena t p (fun _↦1) s k) p d H s k 0 (2^n*C):=by
  obtain ⟨L,hl,he⟩:=((a.fam.fly s k).reduce (show 0+1≤16*m by
    have:=a.fam.degree; omega)).der 3 (by norm_num)
  intro l _ P _ ε hε
  have h₀:=a.scale.mono_right nhdsWithin_le_nhds
  have hx:=(h₀.const_mul (P+n*(l*L))).eventually (ge_mem_nhds
    (by rw [mul_zero]; norm_num:(P+n*(l*L))*0<1/50))
  filter_upwards [a.reg,hv,hd,hx] with i hr h hh hs y hy x hx
  let D:=((t i).ship s k (p i) (Finset.univ.toList.map (d i))).map (l • ·)
  have hn:D.length= n:=by simp [D,Strip.ship]
  have h₁:‖hook t p s k i‖≤ L:=(he i _ ((h 0 (Nat.zero_le _)).trans (by norm_num))).val
  have he':∀ b∈ D,‖b‖≤ l*L*H i:=by
    intro b hb
    simp only [D,Strip.ship,List.mem_map] at hb
    obtain ⟨_,⟨_,⟨j,_,rfl⟩,rfl⟩,rfl⟩:=hb
    rw [← Nat.cast_smul_eq_nsmul ℝ,Z36,Real.norm_natCast,Z14]
    exact Z0 (((hook t p s k i).le_of_opNorm_le h₁ _).trans
      (Z0 (hh j) (by linarith))) (Nat.cast_nonneg _)
  have hv':=list_reach he'
  rw [hn] at hv'
  rw [Z17,Z5] at hx
  rw [Real.rpow_zero,mul_one]
  refine le_trans (mix_bound D ?_) (by rw [hn]; exact Z32 hε.le)
  intro w hw
  apply hr.2.2 y (canvas_zone one_pos hy)
  change ‖x- port t p s k i‖≤ P*H i at hx
  have h₂:‖port t p s k i‖≤206/100:=h k le_rfl
  linarith [norm_sub_norm_le x (port t p s k i),norm_sub_norm_le w x]
lemma Setting.flat_offer (a:Setting G t f H m C K c g u v)
    (e:Tempo h c σ β n j γ) (hn:2^n≤ m)
    (ha:∀ᶠ i in G,Basic (t i) (f i) (H i) A j (grades n j γ))
    (hb:1≤ A) (hd:∀ᶠ i in G,∀ l,‖d i l‖≤ H i) :
    Offer G t f p d H (fun _↦1) m j (grades n j γ) σ false 0 (2^n*C) c:=by
  have hl:Z11 (fun i↦1/H i) G atTop:=by
    simpa only [one_div,Function.comp_def] using tendsto_inv_nhdsGT_zero.comp a.scale
  have hg:=e.bands.higher (le_refl σ) (by norm_num)
  have hs:=e.bands.size
  have hc:=zero_le_one.trans a.big
  refine ⟨a.fam,by simpa using hn,by rw [Fintype.card_fin]; exact ⟨_,_,hg⟩,
    by rw [Fintype.card_fin]; linarith [e.bands.far],a.scale,hl,?_,by positivity,?_⟩
  · exact (a.reg.and hd).mono fun _ hi↦⟨hi.1.1,hi.1.2.1,hi.2,one_pos,le_rfl⟩
  intro s k hv
  rw [Fintype.card_fin]
  refine ⟨a.prices e hn ha hb hv,0,by exact_mod_cast (show 0< n by omega),?_⟩
  simpa only [fare,zero_mul,Real.exp_zero,mul_one] using a.clipped hv hd
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Wedge Wall Weights
variable {ι:Type} {G:Filter ι} {D h τ C K c A σ β γ:ℝ}
  {m j n l:ℕ} {q:ℕ→ℝ} {t:ι→ Strip D h} {δ r w H g B:ι→ℝ} {p b:ι→ Plane}
  {d:ι→ Fin n→ Plane} {f:ι→ Cn 2→ℝ} {u v:ι→ Plane→ℝ}
def lineStep (n:ℕ) (H:ι→ℝ) (u:ι→ Plane→ℝ) (p:ι→ Plane)
    (i:ι) (_:Fin n):=H i• ray (u i) (p i)
lemma Setting.line_le (a:Setting G t f H m C K c g u v) (p:ι→ Plane) (n:ℕ) :
    ∀ᶠ i in G,∀ l,‖lineStep n H u p i l‖≤ H i:=by
  filter_upwards [a.crew,a.small n] with i hi hh l
  rw [lineStep,Z36,show ‖ray (u i) (p i)‖=1 from vec_unit (hi.axes.slow _),
    Real.norm_eq_abs,Z23 hh.1,mul_one]
lemma Setting.line_profit (a:Setting G t f H m C K c g u v)
    (hs:Stream G (fun i↦(t i).fly) p)
    (ht:0≤τ)
    (ha:∀ᶠ i in G,SingleAt (t i) (f i) (u i) (H i) A n τ)
    (hA:1≤ A) :
    ∃ B,0≤ B∧∀ s k,playing G t p s k→∀ z:Plane,|z.1| ≤ 1 →
      |z.2| ≤ Real.pi→ Profit G t f p (lineStep n H u p) s k z (fare true τ B s k c):=by
  let M:=max A (2^n*C+1)
  have hM:0< M:=zero_lt_one.trans_le (hA.trans (Z24 _ _))
  let B:=5*K*(215/100)
  refine ⟨M*Real.exp (τ*B),by positivity,?_⟩
  intro s k he z hx hy
  have hv:Visit G t p s k:=he.mono fun _ hi j hj↦(hi j hj).trans (by norm_num)
  have hw:∀ᶠ i in G,∀ y,‖y-z‖≤1/10→ y∈ arena t p (fun _↦1) s k i:=by
    apply canvas_inner (p:=port t p s k) hx hy
    filter_upwards [he,a.reg] with i hi hh using ⟨hh.1,⟨one_pos,le_rfl⟩,hi _ le_rfl⟩
  obtain ⟨V,hV,hv'⟩:=(a.clipped hv (a.line_le p n)).profit a.scale
    (by norm_num:(0:ℝ)<1/10) hw
  refine ⟨min V (1/10),lt_min hV (by norm_num),?_⟩
  intro ε hε
  have hz:Z11 (fun i↦lapse s k (g i)) G (𝓝 (lapse s k c)):=by
    cases s
    · exact (a.lim.const_mul _).neg
    exact a.lim.const_mul _
  rw [fare,tiltTime,if_pos rfl,Z14,← Real.exp_add,← mul_add]
  have hlim:=((hz.const_add B).const_mul τ).rexp.const_mul M
  filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)),ha,a.crew,
    a.small n,a.reg,hv' 1 one_pos,he,hv.full,hs,hw] with i hb hi hu hh hr hl he' hfull hp
      hcan y hnear
  apply le_trans _ hb.le
  have hz':Zone y:=canvas_zone one_pos (hcan y (hnear.trans (min_le_right _ _)))
  have hfit:(t i).depth y (port t p s k i)=1:=by
    apply hr.1.depth_one hz' _ ((he' k le_rfl).trans (by norm_num))
    have h₁:=(norm_fst_le (y-z)).trans (hnear.trans (min_le_right _ _))
    rw [Prod.fst_sub,Real.norm_eq_abs] at h₁
    linarith [abs_sub_abs_le_abs_sub y.1 z.1]
  let L:=Real.exp (B+lapse s k (g i))
  rcases le_total 1 L with hL|hL
  · refine (hl y (hnear.trans (min_le_left _ _))).trans ((Z26 A _).trans ?_)
    exact le_mul_of_one_le_right hM.le (Real.one_le_exp_iff.mpr (Z31 ht
      (Real.one_le_exp_iff.mp hL)))
  let l:=Finset.univ.toList.map (fun _:Fin n↦H i)
  have hd:∀ x∈ l,|x| ≤ H i:=by
    intro x hx
    obtain ⟨_,_,rfl⟩:=List.mem_map.mp hx
    exact (Z23 hh.1).le
  obtain ⟨d',hd',hlen,hstep⟩:=carry_one (hu.stretch s (p i) k hfull) hd
  have htest:(t i).test y (port t p s k i) :=
    ⟨(hcan y (hnear.trans (min_le_right _ _))).1,by rw [hfit]; exact one_pos⟩
  have hm:=hi _ _ htest (hu.stay hp hfull)
  rw [hfit,mul_one,← one_mul (H i)] at hm
  have hd'':=hm.mass hh.1 (show 0< L from Real.exp_pos _) hL Z21
    (hlen.trans (by simp [l])) hstep (D:=M)
    (by rw [one_mul,Real.one_rpow,mul_one]; exact Z24 _ _)
  rw [show Real.exp (τ*(B+lapse s k (g i)))= L^τ from
    by unfold L; rw [← Real.exp_mul,mul_comm]]
  unfold port at hd''
  rw [← hd'] at hd''
  rw [Wedge.linear,Strip.view_split,mix_pre]
  simp only [List.map_map,Function.comp_def,Strip.crosses_der,Strip.crosses,split_unite]
  simpa [lineStep,l,List.map_map,Function.comp_def,Strip.crosses_der,Strip.crosses,
    split_unite,port] using hd''
lemma Setting.line_paid (a:Setting G t f H m C K c g u v)
    (e:Tempo h c σ β n j γ) (hn:2^n≤ m)
    (hs:Stream G (fun i↦(t i).fly) p)
    (ho:∃ L,1≤ L∧∀ᶠ i in G,Basic (t i) (f i) (H i) L j (grades n j γ))
    (ha:∃ A,1≤ A∧∀ᶠ i in G,SingleAt (t i) (f i) (u i) (H i) A n (σ+0.001)) :
    ∃ B,0≤ B∧ Paid G t f p (lineStep n H u p) H 0 j (grades n j γ) σ true (σ+0.001) B c:=by
  obtain ⟨L,hL,ho⟩:=ho
  obtain ⟨A,hA,ha⟩:=ha
  have h₁:=a.flat_offer (p:=p) e hn ho hL (a.line_le p n)
  obtain ⟨B,hB,hb⟩:=a.line_profit hs (by linarith [e.bands.high]) ha hA
  refine ⟨B,hB,?_⟩
  intro s k hk z hx hy
  obtain ⟨l,w,d₁,hc,he,_⟩:=h₁.paid s k hk z hx hy
  exact ⟨l,w,d₁,hc,he,hb s k hk _ hx hy⟩
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Wedge Wall Weights
variable {ι:Type} {G:Filter ι} {D h τ C K c A σ β γ:ℝ}
  {m j n l:ℕ} {q:ℕ→ℝ} {t:ι→ Strip D h} {δ r w H g B:ι→ℝ} {p b:ι→ Plane}
  {d:ι→ Fin n→ Plane} {f:ι→ Cn 2→ℝ} {u v:ι→ Plane→ℝ}
variable {U:Ultrafilter ι} {F:ι→ Cn 2→ℝ}
  {s:Bool} {k:ℕ} {z:Plane} {δ ρ:ℝ}
def Calm (G:Filter ι) (t:ι→ Strip D h) (F:ι→ Cn 2→ℝ) :=
  (∀ᶠ i in G,Z4 ℝ ∞ (F i)) ∧
  ∀ ε:ℝ,0<ε→∀ᶠ i in G,∀ y,Zone y→∀ w,‖w‖≤3→(t i).roof y w≤1 →
    |(t i).force (F i) y w| ≤ ε
lemma Family.calm [G.NeBot] (a:Family m t) (hF:Calm G t F)
    (hr:Z11 H G (𝓝[>] 0)) (hs:∀ᶠ i in G,∀ v,‖d i v‖≤ H i)
    (ha:playing G t p s k) (hz : |z.1| ≤ 1) (hy : |0+z.2-spin s k| ≤ Real.pi)
    {ε:ℝ} (he:0<ε) (hg:∀ᶠ i in G,
      (t i).roof (reframe 0 s k z) ((t i).crosses s k (p i))≤1-ε) :
    Core G (showAt t F (fun _↦0) p d) z:=by
  have hp:=ha.and hg
  obtain ⟨_,_,_,_,hb⟩:=a.ranges
  have ht:Z11 (fun i↦(n:ℝ)*H i) G (𝓝 0):=by
    simpa using (hr.mono_right nhdsWithin_le_nhds).const_mul (n:ℝ)
  constructor
  · obtain ⟨i,_,hi⟩:=hp.exists
    unfold Strip.roof Strip.rim reframe at hi
    dsimp only at hi
    have hv:=fence_pos ((t i).ψ ((z.1,0+z.2-spin s k),(t i).crosses s k (p i)) 1)
    exact abs_lt.mp (by linarith)
  intro δ hδ
  have hi:=a.internal ht (tendsto_const_nhds (x:=(0:ℝ))) he hz hy (s:=s) (k:=k)
    (p₀:=p) (hp.mono fun i h↦⟨(h.1 0 (Nat.zero_le _)).trans (by norm_num),
      unite_room ((h.1 k le_rfl).trans (by norm_num)),h.2⟩)
  filter_upwards [hi,tendsto_fst.eventually hF.1,tendsto_fst.eventually hs,
    tendsto_fst.eventually (hF.2 (δ/2^n) (by positivity))] with i hv hf hh hc
  have hl:reach (Finset.univ.toList.map (d i.1))≤ n*H i.1:=by
    have hl':∀ e∈ Finset.univ.toList.map (d i.1),‖e‖≤ H i.1:=by
      simpa using hh
    simpa using list_reach hl'
  refine (LocalBounds.panel (t:=t i.1) (p:=p i.1) (d:=d i.1)
    (hb _ _ hv.1) hf (fun v hv'↦hv.2 v (hv'.trans hl))).regular
      ((mix_bound _ (C:=δ/2^n) ?_).trans (by simp; field_simp; exact le_rfl))
  intro v hv'
  have he':=hv.2 v (hv'.trans hl)
  have he'':=hc _ hv.1 _ he'.1 he'.2
  rw [show (i.2.1,0+i.2.2)= reframe 0 s k i.2+(0,spin s k) by ext <;> simp [reframe],
    Strip.wrap]
  exact he''
def lit (t:ι→ Strip D h) (p:ι→ Plane) (d:ι→ Fin n→ Plane)
    (f:ι→ Cn 2→ℝ) :=
  showAt t f (fun _↦0) p d
structure Lamp (G:Filter ι) (t:ι→ Strip D h) (p:ι→ Plane) (d:ι→ Fin n→ Plane)
    (f F:ι→ Cn 2→ℝ) (δ:ℝ) (θ:Plane→ℝ):Prop where
  pos:0<δ
  small:δ≤1
  band:∀ z,θ z∈ Icc 0 1
  off:∀ z,1 ≤ |z.2| → θ z=0
  bright:∀ y,|y| ≤ δ→θ (1,y)=1
  change:∀ s k,playing G t p s k→∀ z:Plane,|z.1| ≤ 1 → |0+z.2-spin s k| ≤ Real.pi →
    Z11 (fun i:ι × Plane↦surface (lit t p d F i.1) i.2 -
      surface (lit t p d f i.1) i.2) (G ×ˢ 𝓝 z) (𝓝 (θ z))
variable {θ:Plane→ℝ} {T B₀:ℝ}
lemma Lamp.edge (l:Lamp (↑U) t p d f F δ θ) (a:Family m t)
    (hn:2^n≤ m) (e:Paid (↑U) t f p d H 0 j q τ true T B₀ c)
    (ha:playing (↑U) t p s k) (hz : |z.1| ≤ 1) (hy : |0+z.2-spin s k| ≤ Real.pi)
    (he:exposed (↑U) t p s k (reframe 0 s k z)) :
    Edge (↑U) (lit t p d F) z (θ z):=by
  obtain ⟨_,_,_,hc,hev,_⟩:=e s k ha z hz hy
  have hr:Edge (↑U) (lit t p d f) z 0:=by
    apply hc.edge a (by simpa using hn) tendsto_const_nhds (hz.trans (by norm_num)) hev
    intro ε hε
    filter_upwards [he ε hε,hc.pass.fit] with i hi hq
    rwa [← hq.1]
  unfold Edge at hr ⊢
  simpa only [sub_add_cancel,add_zero] using (l.change _ _ ha z hz hy).add hr
lemma paid_toll (e:Paid G t f p d H 0 j q τ true T B₀ c) :
    Toll G (lit t p d f) (playing G t p) 0 true T B₀ c:=by
  intro x hx y s k ha hy
  obtain ⟨_,_,_,hc,hev,V,hV,hh⟩:=e s k ha (x,y) (abs_le.mpr hx) hy
  obtain ⟨U',M,B',hU,_,_,_,hi,_⟩:=hev.localize
  apply hc.cap tendsto_const_nhds _ (lt_min hU hV) (fun ε he ↦
    (hh ε he).mono fun i hi z hz↦hi z (hz.trans (min_le_right _ _))) (C:=B') (M:=M)
  refine { hi with charts := ?_ }
  intro P hp
  obtain ⟨K,hK,hb⟩:=hi.charts P hp
  refine ⟨K,hK,?_⟩
  filter_upwards [hb] with i hii
  obtain ⟨ha,R,Λ,hr,hb'⟩:=hii
  exact ⟨ha,R,Λ,hr,fun y hy↦hb' y (hy.trans (min_le_left _ _))⟩
lemma Lamp.cap (l:Lamp G t p d f F δ θ)
    (hc:Ceiling G (lit t p d f) (playing G t p) 0 (fun y↦B₀*Real.exp (T*y)))
    (ht:0< T) (x:ℝ) (hx:x∈ Icc (-1) 1) (y:ℝ) (_hy:y≤0)
    (ha:Shown (playing G t p) 0 y) :
    CapAt G (lit t p d F) (x,y) ((B₀+Real.exp T)*Real.exp (T*y)):=by
  obtain ⟨s,k,he,h⟩:=ha
  have hp:=l.change s k he (x,y) (abs_le.mpr hx) h
  have hb : |θ (x,y)| ≤ Real.exp T*Real.exp (T*y):=by
    rw [Z20 (l.band _).1,← Real.exp_add]
    rcases le_total 1 |y| with h|h
    · rw [l.off _ h]
      exact (Real.exp_pos _).le
    exact (l.band _).2.trans (Real.one_le_exp_iff.mpr (by nlinarith [(abs_le.mp h).1]))
  intro ε hε
  filter_upwards [hc x hx y ⟨s,k,he,h⟩ (ε/2) (by positivity),
    hp.abs.eventually_le_const (lt_add_of_pos_right _ (half_pos hε))]
    with i hi hh
  rw [add_mul]
  linarith [abs_sub_abs_le_abs_sub (surface (lit t p d F i.1) i.2)
    (surface (lit t p d f i.1) i.2)]
lemma Setting.west (a:Setting G t f H m C K c g u v)
    (hp:∀ᶠ i in G,‖p i‖≤1/4) (hs:Stream G (fun i↦(t i).fly) p)
    (hy : |0+z.2-spin s k| ≤ Real.pi) (hz:z.2≤1) :
    ∀ᶠ i in G,‖port t p s k i‖≤1/4:=by
  cases s
  · filter_upwards [hp,hs,a.crew] with i hi he hh using
      (hh.pair.left.stable he k).trans hi
  cases k
  · exact hp
  rename_i k
  have he:(1:ℝ)≤((k+1:ℕ):ℝ):=by simp
  have hl:=Z22 (by positivity:(0:ℝ)≤2*Real.pi) he
  simp only [spin,if_true] at hy
  exfalso
  linarith [(abs_le.mp hy).1,Real.pi_gt_three]
lemma Setting.glow (a:Setting (↑U) t f H m C K c g u v)
    (e:Tempo h c σ β n j γ) (hn:2^n≤ m) (hρ:0<ρ)
    (hp:∀ᶠ i in (U:Filter ι),ρ≤‖p i‖∧‖p i‖≤1/4)
    (hs:Stream (↑U) (fun i↦(t i).fly) p)
    (hF:Calm (↑U) t F) (l:Lamp (↑U) t p (lineStep n H u p) f F δ θ):False:=by
  let d:=lineStep n H u p
  obtain ⟨A,hA,hb⟩:=a.line_paid e hn hs (a.first e hn) (a.third e hn)
  have hT:0<σ+0.001:=by linarith [e.bands.high]
  have hr:=e.one.1
  have h₁ (s):playing (↑U) t p s 1:=by
    filter_upwards [hp,a.reg] with i hi he k hk
    interval_cases k
    · exact hi.2.trans (by norm_num)
    rw [Function.iterate_one]
    exact (Z18 _ (p i)).trans (by linarith [hi.2,he.1.step s (p i)])
  have h₀ (s):playing (↑U) t p s 0 :=
    (h₁ s).mono fun _ hi k hk↦hi k (by omega)
  have ht:=(paid_toll hb).ceiling hA hT.le e.pos e.speed (by norm_num)
  have hl:Reel (↑U) (lit t p d F) (playing (↑U) t p) 0 (Flare δ (1/2)):=by
    refine ⟨hF.1.mono fun i hi↦(t i).expose_cont hi.continuous _ _ _,?_⟩
    rintro x hx y ⟨s,k,ha,hy⟩
    have hz : |(x,y).1| ≤ 1:=abs_le.mpr hx
    by_cases he:exposed (↑U) t p s k (reframe 0 s k (x,y))
    · have hu:y≤1 → |x| = 1:=by
        intro h
        apply le_antisymm (abs_le.mpr hx)
        by_contra! h'
        have hw:=a.west (z:=(x,y)) (hp.mono fun _ hi↦hi.2) hs hy h
        obtain ⟨i,hi,hh,hh'⟩:=(hw.and (a.reg.and (he ((1-|x|)/2) (by linarith)))).exists
        have he':=hh.1.low (z:=reframe 0 s k (x,y))
          ⟨hz.trans (by norm_num),hy.trans (by linarith [Real.pi_lt_four])⟩ hi
        have:1-(1-|x|)/2 ≤ |x| := hh'.trans_eq he'
        linarith
      refine Or.inr ⟨θ (x,y),l.edge a.fam hn hb ha hz hy he,(l.band _).1,
        fun h↦hu (h.trans Z21),?_⟩
      intro hd
      have hx':=hu ((le_abs_self y).trans (hd.trans l.small))
      rcases eq_or_eq_neg_of_abs_eq hx' with he|he
      · right; rw [he,l.bright y hd]; norm_num
      exact Or.inl he
    unfold exposed at he
    push Not at he
    obtain ⟨ε,hε,hh⟩:=he
    exact Or.inl (a.fam.calm hF a.scale (a.line_le p n) ha hz hy hε
      (hh.mono fun _ hi↦hi.le))
  have hstop:Stop (↑U) (lit t p d F) (playing (↑U) t p) 0:=by
    intro s k ha hn' x hx
    have hk:1≤ k:=Nat.one_le_iff_ne_zero.mpr fun h₀'↦hn' (h₀' ▸ h₁ s)
    have hz : |(x,endAt 0 s k).1| ≤ 1:=abs_le.mpr hx
    have hy : |0+(x,endAt 0 s k).2-spin s k| ≤ Real.pi:=by
      simp [endAt,Real.pi_pos.le]
    have h₃:=golden 0 (by norm_num) hk
    have he':θ (x,endAt 0 s k)=0:=l.off _ (by
      cases s
      · exact (by linarith [h₃.1]:1 ≤ -endAt 0 false k).trans (neg_le_abs _)
      exact h₃.2.le.trans (le_abs_self _))
    refine (congrArg (Edge (↑U) (lit t p d F) (x,endAt 0 s k)) he').mp
      (l.edge a.fam hn hb ha hz hy ?_)
    intro ε hε
    filter_upwards [a.reg,ha,Ultrafilter.eventually_not.mpr hn'] with i hi he he'
    exact le_trans (by linarith) (hi.1.depart he he' (z:=reframe 0 s k (x,endAt 0 s k))
      ⟨hz.trans (by norm_num),hy.trans (by linarith [Real.pi_lt_four])⟩)
  exact hl.flare (by norm_num) (a.crew.past hs (h₀ false)) (h₀ true) (h₁ true)
    (a.crew.stops hs hρ (hp.mono fun _ hi↦hi.1)) hstop
    (l.cap ht (by linarith [Real.pi_pos])) l.pos l.small (by norm_num) hr
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
def arcRegion:=polar '' ball ((1,0):Plane) (1/10)
lemma arc_covers {z:Plane} (hz:z∈ ball ((1,0):Plane) (1/10)) :
    Covers 0 z ∧ |z.1-1| < 1/10 ∧ |z.2| < 1/10:=by
  rw [mem_ball,Z5,Prod.norm_def,max_lt_iff,Prod.fst_sub,Prod.snd_sub,
    Real.norm_eq_abs,Real.norm_eq_abs,sub_zero] at hz
  refine ⟨?_,hz⟩
  simp only [Covers,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,Real.norm_eq_abs,max_lt_iff]
  exact ⟨abs_lt.mpr (by constructor <;> linarith [(abs_lt.mp hz.1).1,(abs_lt.mp hz.1).2]),
    by linarith [hz.2]⟩
lemma arc_open:IsOpen arcRegion:=by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  let f (w:ℂ):=start w 0
  have hc:Continuous f:=by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_id
    · exact continuous_const
  have he:(f (polar z)) 0= polar z:=rfl
  have hb:=(arc_covers hz).1
  have hl:Z11 (branch 0∘ f) (𝓝 (polar z)) (𝓝 z):=by
    simpa only [ContinuousAt,Function.comp_apply,branch_eq he hb] using
      ((branch_reg 0).continuous.comp hc).continuousAt (x:=polar z)
  exact (show ∀ᶠ x in 𝓝 (polar z),x∈ arcRegion from by
    filter_upwards [hl.eventually (isOpen_ball.mem_nhds hz),
      hc.continuousAt.eventually (window he hb)] with w hw hs using ⟨_,hw,hs⟩)
lemma arc_unique {z:Plane} (hz : |z.2| ≤ 4) (he:polar z∈ arcRegion) :
    z∈ ball ((1,0):Plane) (1/10):=by
  obtain ⟨v,hv,he⟩:=he
  obtain ⟨k,hk⟩:=exp_eq_exp_iff_exists_int.mp he
  have h:v.2= z.2+ k*(2*Real.pi):=by
    simpa [unite_formula] using congrArg Complex.im hk
  have h₁:=(arc_covers hv).2.2
  have h₂ : |(k:ℝ)*(2*Real.pi)| < 5:=by
    obtain ⟨_,_⟩:=abs_le.mp hz
    obtain ⟨_,_⟩:=abs_lt.mp h₁
    rw [abs_lt]
    constructor <;> linarith
  have h₀:k=0:=by
    by_contra h₀
    have h₃:(1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs h₀
    rw [abs_mul,Z23 (by positivity:(0:ℝ)<2*Real.pi)] at h₂
    nlinarith [Real.pi_gt_three]
  have he':v= z:=by
    have hu:unite v= unite z:=by simpa [h₀] using hk
    simpa only [split_unite] using congrArg splitC hu
  exact he' ▸ hv
structure Flash where
  lamp:ℂ→ℝ
  dot:Plane→ℝ
  smooth:Z4 ℝ ∞ lamp
  regular:Z4 ℝ ∞ dot
  band:∀ z,lamp z∈ Icc 0 1
  range:∀ z,dot z∈ Icc 0 1
  inside:∀ z,lamp z≠0→ z∈ arcRegion
  arc:∀ y,|y| ≤ 1/20→ lamp (polar (1,y))=1
  center:dot 0=1
  small:∀ p,1≤‖p‖→ dot p=0
lemma flash_exists:Nonempty Flash:=by
  let f (y:ℝ):=polar (1,y)
  have hc:Continuous f:=polar_reg.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨a,ha,ha₁,ha₀,ha₂⟩:=mask ((Z28 (0:ℝ) (1/20)).image hc).isClosed
    arc_open (by
      rintro _ ⟨y,hy,rfl⟩
      refine ⟨(1,y),?_,rfl⟩
      simp only [Z15,Real.norm_eq_abs] at hy
      simp [mem_ball,Z5,Prod.norm_def,Real.norm_eq_abs]
      linarith)
  obtain ⟨b,hb,hb₁,hb₀,hb₂⟩:=mask (isClosed_singleton (X:=Plane) (x:=0))
    (isOpen_ball (x:=(0:Plane)) (ε:=1)) (singleton_subset_iff.mpr (mem_ball_self one_pos))
  exact ⟨a,b,ha,hb,ha₂,hb₂,fun z hz↦by_contra fun h↦hz (ha₀ z h),
    fun y hy↦(ha₁.filter_mono (nhds_le_nhdsSet (mem_image_of_mem f
      (mem_closedBall_zero_iff.mpr (by simpa using hy))))).self_of_nhds,
    (hb₁.filter_mono (nhds_le_nhdsSet (mem_singleton _))).self_of_nhds,
    fun p hp↦hb₀ _ (by simpa using not_lt_of_ge hp)⟩
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Wedge Wall
variable {D h H ρ c K:ℝ} {t:Strip D h} {a:Flash} {N n k:ℕ}
  {m:Fin N→ Plane} {b:Fin N→ℝ} {z:Plane} {s:Bool}
def Flash.stampDot (a:Flash) (H:ℝ) (p:Plane):=a.dot (H⁻¹• p)
def Strip.index (t:Strip D h) (p:Cn 2):=splitC (key t.X t.G t.o 0 p)
def Strip.probe (t:Strip D h) (a:Flash) (H:ℝ) (m:Fin N→ Plane)
    (b:Fin N→ℝ) (p:Cn 2) :=
  a.lamp (p 0)*signal m b (a.stampDot H) (t.index p)
lemma Strip.index_reg (t:Strip D h):Z4 ℝ ∞ t.index :=
  splitC.contDiff.comp (t.sys.key_reg _ _)
lemma Strip.probe_reg (t:Strip D h) (a:Flash) (H:ℝ) (m:Fin N→ Plane)
    (b:Fin N→ℝ):Z4 ℝ ∞ (t.probe a H m b):=by
  unfold probe signal Flash.stampDot
  have:=t.index_reg
  have:=a.smooth
  have:=a.regular
  fun_prop
lemma Flash.off (a:Flash) (hH:0< H) (p:Plane) (hp:H≤‖p‖) :
    a.stampDot H p=0:=by
  apply a.small
  rw [Z36,Real.norm_eq_abs,abs_inv,Z23 hH,← div_eq_inv_mul]
  exact (one_le_div hH).mpr hp
lemma Strip.probe_at (t:Strip D h) (a:Flash) (H:ℝ) (m:Fin N→ Plane)
    (b:Fin N→ℝ) (hz : |z.2| ≤ 4) (p:Plane) :
    t.probe a H m b (t.image z p)= a.lamp (polar z)*signal m b (a.stampDot H) p:=by
  rw [probe,show t.image z p 0= polar z from t.sys.base _ _ _]
  by_cases ho:a.lamp (polar z)=0
  · simp [ho]
  have he:=(arc_covers (arc_unique hz (a.inside _ ho))).1
  have hr:=t.sys.unread t.o he (unite p)
  unfold index image ψ
  rw [hr,split_unite]
lemma Strip.probe_sheet (t:Strip D h) (a:Flash) (H:ℝ) (m:Fin N→ Plane)
    (b:Fin N→ℝ) (hz : |0+z.2-spin s k| ≤ 4) (p:Plane) (e:Plane) (n:ℕ) :
    mix (List.replicate n e) (fun w↦t.probe a H m b (t.image z w)) p =
      a.lamp (polar (reframe 0 s k z)) *
      mix (List.replicate n e) (signal m b (a.stampDot H)∘(t.fly s)^[k]) p:=by
  have he (w:Plane):t.image z w= t.image (reframe 0 s k z) (((t.fly s)^[k]) w):=by
    rw [← t.wrap,show reframe 0 s k z+(0,spin s k)= z by ext <;> simp [reframe]]
  rw [← Weights.mix_mul]
  congr 2
  funext w
  rw [he,t.probe_at _ _ _ _ hz]
  rfl
lemma mix_diff {X:Type} [Z2 X] (l:List X) (f g:X→ℝ) (p:X) :
    mix l f p- mix l g p= mix l (fun x↦f x-g x) p:=by
  induction l generalizing p with
  | nil => rfl
  | cons x l ih =>
    rw [mix_cons,mix_cons,mix_cons,← ih,← ih]
    ring
def Flash.glint (a:Flash) (z:Plane):=if |z.2| ≤ Real.pi then a.lamp (polar z) else 0
lemma Flash.dim (a:Flash) (hz:1 ≤ |z.2|):a.glint z=0:=by
  unfold glint
  split
  · rename_i hy
    by_contra h
    have he:=arc_unique (hy.trans Real.pi_lt_four.le) (a.inside _ h)
    linarith [(arc_covers he).2.2]
  rfl
lemma far_spin (hk:0< k) (hy : |0+z.2-spin s k| ≤ Real.pi):1 ≤ |z.2| := by
  have hl:2*Real.pi≤ k*(2*Real.pi) :=
    Z22 (by positivity) (by exact_mod_cast hk)
  have:=abs_le.mp hy
  cases s <;> simp only [spin,Bool.false_eq_true,if_false,if_true] at this <;>
    linarith [Real.pi_gt_three,le_abs_self z.2,neg_le_abs z.2]
lemma Strip.light {u v:Plane→ℝ} {F f:Cn 2→ℝ} {i:Fin N} {L:ℝ}
    (hH:0< H) (hρ:0<ρ) (hr:Rack (t.fly false) (215/100) h ρ H n m)
    (hu:Kinetic t.fly (215/100) h K c u v) (hb:(-1:ℝ)^n*b i=1)
    (hf:F- f= t.probe a H m b)
    (hz : |0+z.2-spin s k| ≤ 4)
    (hg:Segment (t.fly s) (215/100) (m i) k)
    (hL:L+H≤ h*ρ/4)
    (hl:∀ y,dist y (m i)≤ n*H→ dist ((t.fly s)^[k] y) ((t.fly s)^[k] (m i))≤ L) :
    let d:Fin n→ Plane:=fun _↦H• ray u (m i)
    surface (t.expose F 0 (m i) d) z- surface (t.expose f 0 (m i) d) z =
      if k=0 then a.lamp (polar z) else 0:=by
  simp only [surface,expose,zero_add,mix_diff]
  simp only [← Pi.sub_apply,hf]
  simp
  rw [t.probe_sheet _ _ _ _ hz]
  cases k with
  | zero =>
    rw [Function.iterate_zero,Function.comp_id,hr.hit b (a.off hH) hH hu.axes.slow]
    simp [Flash.stampDot,a.center,hb,reframe,spin]
  | succ k =>
    rw [hr.miss b (a.off hH) hH hu.axes.slow i hu.pair hρ hL hl (Nat.succ_pos k)
      (by cases s; exact Or.inl rfl; exact Or.inr ⟨rfl,hg⟩)]
    simp
def Beam (t:Strip D h) (a:Flash) (H ρ:ℝ) (n:ℕ) (p:Plane) (W:Cn 2→ℝ) :=
  ∃ (N:ℕ) (m:Fin N→ Plane) (b:Fin N→ℝ) (i:Fin N),
    Rack (t.fly false) (215/100) h ρ H n m∧ p= m i∧(-1:ℝ)^n*b i=1 ∧
      W= t.probe a H m b
lemma Beam.site {p:Plane} {W:Cn 2→ℝ} (b:Beam t a H ρ n p W) :
    Site (t.fly false) (215/100) h ρ p:=by
  obtain ⟨_,_,_,i,h,rfl,_⟩:=b
  exact h.sites i
section
variable {ι:Type} {G:Filter ι} {U:Ultrafilter ι} {σ β γ C:ℝ}
  {l j:ℕ} {S:ι→ Strip D h} {r g:ι→ℝ} {p:ι→ Plane}
  {f F:ι→ Cn 2→ℝ} {u v:ι→ Plane→ℝ}
lemma Setting.lamp (b:Setting G S f r l C K c g u v)
    (hh:0< h) (hρ:0<ρ)
    (he:∀ᶠ i in G,Beam (S i) a (r i) ρ n (p i) (F i- f i)) :
    Lamp G S p (lineStep n r u p) f F (1/20) a.glint:=by
  refine ⟨by norm_num,by norm_num,?_,fun _ hz↦a.dim hz,?_,?_⟩
  · intro z
    unfold Flash.glint
    split
    · exact a.band _
    exact ⟨le_rfl,Z21⟩
  · intro y hy
    exact (if_pos (by linarith [Real.pi_gt_three] : |y| ≤ Real.pi)).trans (a.arc y hy)
  intro s k ha z _ hy
  obtain ⟨L,hL,hl⟩:=((b.fam.fly s k).reduce (by
    have:=b.fam.degree; omega:1≤16*l)).lip (R:=4) (by norm_num)
  have ht:Z11 (fun i↦L*(n*r i)+r i) G (𝓝 0):=by
    have h₀:=b.scale.mono_right nhdsWithin_le_nhds
    simpa using ((h₀.const_mul (n:ℝ)).const_mul L).add h₀
  have hlim:Z11 (fun i:ι × Plane↦if k=0 then a.lamp (polar i.2) else 0)
      (G ×ˢ 𝓝 z) (𝓝 (a.glint z)):=by
    by_cases hk:k=0
    · simp [hk,spin] at hy
      simp only [hk,if_true,Flash.glint,if_pos hy]
      exact ((a.smooth.continuous.comp polar_reg.continuous).continuousAt.tendsto.comp tendsto_snd)
    simp only [if_neg hk,a.dim (far_spin (Nat.pos_of_ne_zero hk) hy)]
    exact tendsto_const_nhds
  refine hlim.congr' ?_
  have h₁:∀ᶠ w in 𝓝 z,|0+w.2-spin s k| < 4 :=
    (show Continuous (fun y:Plane ↦ |0+y.2-spin s k|) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (hy.trans_lt Real.pi_lt_four))
  have h₂:=ht.eventually (ge_mem_nhds (by positivity:(0:ℝ)<h*ρ/4))
  filter_upwards [tendsto_snd.eventually h₁,tendsto_fst.eventually
    (he.and (b.crew.and (b.small n |>.and (h₂.and (Active.full ha)))))] with i hy' hi
  obtain ⟨⟨N,m,b',j,hr,hp,hb,hf⟩,hu,hs,hm,hg⟩:=hi
  dsimp only [lit,showAt]
  unfold lineStep
  rw [hp] at hg ⊢
  symm
  refine Strip.light hs.1 hρ hr hu hb hf hy'.le hg hm ?_
  intro y h
  have hz:‖m j‖≤215/100:=hg 0 (Nat.zero_le _)
  have hw:‖y‖≤4:=by
    rw [Z5] at h
    linarith [norm_sub_norm_le y (m j),hs.2.2]
  exact (hl i.1 y hw (m j) (hz.trans (by norm_num))).trans
    (Z0 h (by linarith))
lemma Setting.obstruct (b:Setting (↑U) S f r l C K c g u v)
    (e:Tempo h c σ β n j γ) (hn:2^n≤ l) (hh:0< h) (hρ:0<ρ)
    (hρ':(1+h/8)*ρ≤1/4)
    (he:∀ᶠ i in (U:Filter ι),Beam (S i) a (r i) ρ n (p i) (F i- f i))
    (hc:Calm (↑U) S F):False :=
  b.glow e hn hρ (he.mono fun _ hi↦⟨hi.site.lower,hi.site.upper.trans hρ'⟩)
    (he.mono fun _ hi↦hi.site.bounded) hc (b.lamp hh hρ he)
end
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Wall
variable {D h H A B:ℝ} {m:ℕ} {z:Plane} {w:ℂ} {a:Flash}
abbrev Data:=ℂ × ℂ × ℂ × ℂ × ℂ × ℝ
def Flash.pulse (a:Flash) (x:Plane × ℂ) :=
  a.lamp (polar x.1)*a.dot (splitC x.2)
def Flash.kernel (a:Flash) (x:Plane × Data) :=
  (1-Real.smoothTransition (x.2.2.2.2.2.2-1)) *
    normalForm (fun _↦x.2.2.1) (fun _↦x.2.2.2.1)
      (fun _↦x.2.2.2.2.1) (fun _↦x.2.2.2.2.2.1)
      (Function.curry a.pulse) x.1 x.2.1
lemma Flash.pulse_reg (a:Flash):Z4 ℝ ∞ a.pulse :=
  (a.smooth.comp (polar_reg.comp contDiff_fst)).mul
    (a.regular.comp (splitC.contDiff.comp contDiff_snd))
lemma Flash.kernel_reg (a:Flash):Z4 ℝ ∞ a.kernel:=by
  have h₁:Z4 ℝ ∞ (Z3 ℝ a.pulse) :=
    a.pulse_reg.fderiv_right (by simp)
  have h₂:Z4 ℝ ∞ (Z3 ℝ (Z3 ℝ a.pulse)):=h₁.fderiv_right (by simp)
  unfold Flash.kernel
  simp only [normalForm,diag2,Function.uncurry_curry]
  have:Z4 ℝ ∞ Real.smoothTransition:=Real.smoothTransition.contDiff
  fun_prop
lemma wall_affine (E g S T:ℂ→ℂ) (u:Plane→ℂ→ℝ)
    {f:Plane × ℂ→ℝ} (hf:Z4 ℝ ∞ f) (b:ℝ) (c:ℂ) (r:ℝ)
    (he:Function.uncurry u =ᶠ[𝓝 (z,w)]
      fun q↦b* f (q.1,r•(q.2-c))) :
    normalForm E g S T u z w =
    b* normalForm (fun _↦r• E w) (fun _↦r• g w)
      (fun _↦r• S w) (fun _↦r• T w) (Function.curry f) z (r•(w-c)):=by
  let L:=(ContinuousLinearMap.fst ℝ Plane ℂ).prod
    (r• ContinuousLinearMap.snd ℝ Plane ℂ)
  let v:=((0:Plane),-(r• c))
  let P (q:Plane × ℂ):=f (v+L q)
  have hP:Z4 ℝ ∞ P:=hf.comp (show Z4 ℝ ∞ (fun q↦v+L q) by fun_prop)
  have eq:Function.uncurry u =ᶠ[𝓝 (z,w)] b• P:=by
    filter_upwards [he] with q hq
    rw [hq]
    change b* f _= b* f (0+q.1,-(r• c)+r• q.2)
    rw [zero_add,smul_sub,sub_eq_neg_add]
  have d:Z3 ℝ (b• P)= b• Z3 ℝ P:=funext fun x ↦
    fderiv_const_smul ((hP.differentiable (by simp)) x) b
  have dd:Differentiable ℝ (Z3 ℝ P) :=
    (hP.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hz:v+L (z,w)=(z,r•(w-c)):=by
    change (0+z,-(r• c)+r• w)= _
    rw [zero_add,smul_sub,sub_eq_neg_add]
  have hdiag (i:Plane) (j:ℂ) :
      diag2 (Function.uncurry u) (z,w) (i,j)= b* diag2 f (z,r•(w-c)) (i,r• j):=by
    rw [diag2,(eq.fderiv).fderiv_eq,d,fderiv_const_smul (dd _)]
    change b* diag2 P (z,w) (i,j)= _
    unfold P
    rw [diag2_affine (hf.of_le (show (2:WithTop ℕ∞) ≤ ∞ by exact_mod_cast smooth_order 2)).contDiffAt,hz]
    rfl
  have hd:Z3 ℝ P (z,w)=(Z3 ℝ f (z,r•(w-c))).comp L:=by
    rw [← hz]
    exact (((hf.differentiable (by simp)) _).hasFDerivAt.comp (z,w)
      (L.hasFDerivAt.const_add v)).fderiv
  simp only [normalForm,Function.uncurry_curry,hdiag,smul_zero,eq.fderiv_eq,d,
    Pi.smul_apply,hd,smul_apply,smul_eq_mul,
    ContinuousLinearMap.comp_apply,show L (0,g w)=(0,r• g w) from rfl]
  ring
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Wall Interp
variable {D h H K C:ℝ} {m:ℕ} {w c:ℂ} {t:Strip D h}
  {ι:Type} {S:ι→ Strip D h}
def Strip.data (t:Strip D h) (m:ℕ) (w:ℂ):Data :=
  (w,t.read t.E w,t.read t.g w,t.S w,t.T w,t.read (shape (8*m)) w)
def Strip.input (t:Strip D h) (m:ℕ) (H:ℝ) (c w:ℂ) :=
  (t.z,H⁻¹•(t.data m w-(c,0)))
lemma Family.data (b:Family m S):Budget m (fun i↦(S i).data m):=by
  refine Budget.ident.pair ((b.read (b.first.reduce (by omega)) (by omega)).pair ?_)
  refine (b.read (b.second.reduce (by omega)) (by omega)).pair ?_
  refine (b.read ((b.speed 1).reduce (by omega)) (by omega)).pair ?_
  exact (b.read ((b.speed I).reduce (by omega)) (by omega)).pair
    (b.read (Budget.fixed (shape_reg _)) (by omega))
lemma LocalBounds.input (a:LocalBounds t m K C) (hc:1≤ C) (hH:0< H)
    (hw:‖w‖≤3) (he:‖w-c‖≤2*H) (hs:t.read (shape (8*m)) w≤2*H) :
    ‖t.input m H c w‖≤10+2*C:=by
  have hm:=a.degree
  have h₀:0≤ t.read (shape (8*m)) w:=(shape_le (by omega:0<8*m) _).1
  have ht:t.tick m w≤2*H :=
    (Z19 h₀ (min_le_left 1 _)).trans hs
  have hd {X:ℂ→ℂ} {n:ℕ} (hn:0< n) (e:Vanish X w n (t.tick m w) (1/2) C C) :
      ‖X w‖≤2*C*H:=by
    have hh:=e.val _ (mem_closedBall_self (by norm_num))
    rw [dist_self,mul_zero,add_zero] at hh
    exact hh.trans ((Z0
      ((pow_le_of_le_one e.sc e.sm hn.ne').trans ht) e.cap).trans_eq (by ring))
  rw [Strip.input,Prod.norm_def,max_le_iff,Z36,Real.norm_eq_abs,abs_inv,Z23 hH,
    inv_mul_le_iff₀ hH]
  constructor
  · have:=t.x
    have:=t.y
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
    constructor <;> linarith [t.x,t.y]
  have hu:2*C*H≤ H*(10+2*C):=by nlinarith
  simp only [Strip.data,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,max_le_iff]
  exact ⟨by nlinarith,(hd (by omega:0<8*m) (a.speed _ hw _ (.inl rfl))).trans hu,
    (hd (by omega:0<15*m) (a.wind _ hw)).trans hu,
    (hd (by omega:0<8*m) (a.speed _ hw _ (.inr (.inl rfl)))).trans hu,
    (hd (by omega:0<8*m) (a.speed _ hw _ (.inr (.inr rfl)))).trans hu,
    by rw [Real.norm_eq_abs,Z20 h₀]; nlinarith⟩
lemma Family.kernel (b:Family m S) (a:Flash) :
    ∃ B:ℝ,1≤ B∧∀ i,∀ H:ℝ,0< H→ H≤1→∀ c:ℂ,‖c‖≤1 →
      ∀ w:ℂ,‖w‖≤3→‖w-c‖≤2*H→(S i).read (shape (8*m)) w≤2*H →
      ∀ k≤ m,Jet (a.kernel∘(S i).input m H c) w k (B*(H⁻¹)^k):=by
  obtain ⟨K,C,_,hc,hb⟩:=b.local_bounds
  obtain ⟨A,ha,hd⟩:=b.data 3 (by norm_num)
  obtain ⟨L,hl,he⟩:=compact_jet a.kernel_reg (Z28 0 (10+2*C)) m
  have hL:1≤(m.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos m
  refine ⟨m.factorial*L*(10+A)^m,Z16
    (Z16 hL hl) (one_le_pow₀ (by linarith)),?_⟩
  intro i H hH hH' c h₀ w hw hw' ht k hk
  have hi:=one_le_inv₀ hH |>.mpr hH'
  have hj:Jet ((S i).input m H c) w m (H⁻¹*(10+A)):=by
    have hu:‖(S i).z‖≤10:=by
      rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
      exact ⟨(S i).x.trans (by norm_num),(S i).y⟩
    refine (Jet.const (hu.trans ?_)).pair ?_
    · exact (by linarith:(10:ℝ)≤10+A).trans (Z22 (by linarith) hi)
    have hh:‖((c,0):Data)‖≤1:=by simp [Prod.norm_def,h₀]
    refine (((hd i _ hw).sub (Jet.const hh)).const_smul H⁻¹).enlarge ?_
    rw [abs_inv,Z23 hH]
    exact Z0 (by linarith) (by positivity)
  have hg:=he _ (mem_closedBall_zero_iff.mpr ((hb i).input hc hH hw hw' ht))
  have hi':1≤ H⁻¹*(10+A):=Z16 hi (by linarith)
  have jk:Jet ((S i).input m H c) w k _ :=
    ⟨hj.reg,fun l h↦hj.bound l (h.trans hk)⟩
  have jg:Jet a.kernel ((S i).input m H c w) k _ :=
    ⟨hg.reg,fun l h↦hg.bound l (h.trans hk)⟩
  refine (jg.comp jk hi').enlarge ?_
  rw [mul_pow,mul_comm ((H⁻¹)^k),← Z14]
  gcongr
  · linarith
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Wall
variable {D h H:ℝ} {m N:ℕ} {t:Strip D h} {a:Flash}
  {p:Fin N→ Plane} {b:Fin N→ℝ} {w:ℂ}
structure Pins (H:ℝ) (p:Fin N→ Plane) (b:Fin N→ℝ):Prop where
  loc:∀ i,‖p i‖≤1/4
  unit:∀ i,|b i| ≤ 1
  sep:∀ i j,i≠ j→3*H≤ dist (p i) (p j)
def shade (m:ℕ) (H:ℝ) (q:Cn 2) :=
  1-Real.smoothTransition (H⁻¹* shape (8*m) q-1)
lemma shade_reg (m:ℕ) (H:ℝ):Z4 ℝ ∞ (shade m H) :=
  contDiff_const.sub ((Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_const.mul (shape_reg _)).sub Z12))
lemma Pins.alone (hp:Pins H p b) (a:Flash) (hH:0< H)
    (i:Fin N) (x:Plane) (hx:dist x (p i)<2*H) :
    signal p b (a.stampDot H) x= b i* a.stampDot H (x-p i):=by
  unfold signal
  rw [Finset.sum_eq_single i]
  · intro j _ hj
    rw [a.off hH _ (by
      rw [← Z5]
      linarith [hp.sep i j hj.symm,dist_triangle_left (p i) (p j) x,dist_comm x (p j)]),mul_zero]
  · simp
lemma Pins.wall (hp:Pins H p b) (a:Flash) (hH:0< H)
    (hz:Covers 0 t.z) (hw:‖w‖≤7/2) (i:Fin N)
    (hi:dist (splitC w) (p i)<2*H) (m:ℕ) :
    shade m H (t.ψ (t.z,w))* t.read (source t.u (t.probe a H p b) t.d) w =
      b i* a.kernel (t.input m H (unite (p i)) w):=by
  have e:Function.uncurry (scan t.X t.G t.o (t.probe a H p b)) =ᶠ[𝓝 (t.z,w)]
      fun q↦b i* a.pulse (q.1,H⁻¹•(q.2-unite (p i))):=by
    have hc:Continuous (fun v:Plane × ℂ↦splitC v.2) :=
      splitC.continuous.comp continuous_snd
    filter_upwards [hc.continuousAt.eventually
      (isOpen_ball.mem_nhds (show splitC w∈ ball (p i) (2*H) from hi)),
      continuous_fst.continuousAt.eventually
        (isOpen_ball.mem_nhds (show t.z∈ ball ((0,0):Plane) 2 by
          rwa [mem_ball,Z5]))] with q he hg
    rw [Z5] at hg
    change t.probe _ _ _ _ (chart _ _ _ (q.1,q.2))= _
    rw [Strip.probe,t.sys.base,Strip.index,t.sys.unread _ hg,
      hp.alone a hH i _ he,Flash.pulse,map_smul,map_sub,split_unite,Flash.stampDot]
    ring
  rw [← t.operator (t.probe_reg a H p b) hw,wall_affine _ _ _ _ _ a.pulse_reg _ _ _ e]
  have aux:t.input m H (unite (p i)) w=(t.z,H⁻¹•(w-unite (p i)),H⁻¹• t.read t.E w,
      H⁻¹• t.read t.g w,H⁻¹• t.S w,H⁻¹• t.T w,H⁻¹* t.read (shape (8*m)) w):=by
    change (t.z,H⁻¹•(w-unite (p i),(t.data m w).2-0))= _
    rw [sub_zero]
    rfl
  rw [aux,Flash.kernel,mul_left_comm]
  rfl
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
variable {D h H:ℝ} {N:ℕ} {t:Strip D h} {a:Flash}
  {p:Fin N→ Plane} {b:Fin N→ℝ} {q:Cn 2}
lemma source_reg {u v d:Cn 2→ℝ} (hu:Z4 ℝ ∞ u)
    (hv:Z4 ℝ ∞ v) (hd:Z4 ℝ ∞ d⁻¹) :
    Z4 ℝ ∞ (source u v d):=by
  have hl {f:Cn 2→ℝ} (hf:Z4 ℝ ∞ f) (i j:Fin 2) :
      Z4 ℝ ∞ fun x↦levi f x i j:=by
    exact contDiff_iff_contDiffAt.mpr fun x↦levi_reg (m := ∞) (by simpa using hf.contDiffAt) i j
  unfold source
  simp only [div_eq_mul_inv]
  refine ContDiff.mul (g:=d⁻¹) (contDiff_const.mul (((contDiff_apply ℝ ℂ 0).norm_sq ℝ))
    |>.mul ?_) hd
  simp only [mixed,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.adjugate_fin_two]
  exact Complex.reCLM.contDiff.comp
    ((((hl hu 1 1).mul (hl hv 0 0)).add ((hl hu 0 1).neg.mul (hl hv 1 0))).add
      (((hl hu 1 0).neg.mul (hl hv 0 1)).add ((hl hu 0 0).mul (hl hv 1 1))))
lemma source_off {u v d:Cn 2→ℝ} (hv:v =ᶠ[𝓝 q] 0) :
    source u v d =ᶠ[𝓝 q] 0:=by
  filter_upwards [(hv.fderiv (𝕜:=ℝ)).fderiv (𝕜:=ℝ)] with y he
  have hz:levi v y=0:=by
    ext i j
    simp [levi,he]
  simp [source,hz,mixed]
lemma probe_support (t:Strip D h) (a:Flash) (hH:0< H)
    (p:Fin N→ Plane) (b:Fin N→ℝ) (q:Cn 2)
    (he : ¬t.probe a H p b =ᶠ[𝓝 q] 0) :
    (∃ z,z∈ Z13 ((1,0):Plane) (1/10)∧ polar z= q 0) ∧
      ∃ i,dist (t.index q) (p i)≤ H:=by
  constructor
  · by_contra hc
    have hc':q 0∉ polar '' Z13 ((1,0):Plane) (1/10):=hc
    have hu:=((Z28 ((1,0):Plane) (1/10)).image
      polar_reg.continuous).isClosed.isOpen_compl.mem_nhds hc'
    apply he
    filter_upwards [(continuous_apply 0).continuousAt.eventually hu] with x hx
    have hz:a.lamp (x 0)=0:=by
      by_contra hz
      obtain ⟨z,hz,h⟩:=a.inside _ hz
      exact hx ⟨z,ball_subset_closedBall hz,h⟩
    simp [Strip.probe,hz]
  · by_contra! hs
    have hh:∀ᶠ x in 𝓝 q,∀ i,H< dist (t.index x) (p i):=by
      exact eventually_all.mpr fun i ↦
        ((t.index_reg.continuous.dist continuous_const).continuousAt).eventually
          (lt_mem_nhds (hs i))
    apply he
    filter_upwards [hh] with x hx
    rw [Strip.probe,signal_off b (a.off hH) (fun i↦(hx i).le),mul_zero]
    rfl
lemma shade_off {m:ℕ} (hH:0< H) (hs:2*H< shape (8*m) q) :
    shade m H =ᶠ[𝓝 q] 0:=by
  filter_upwards [(shape_reg (8*m)).continuous.continuousAt.eventually
    (lt_mem_nhds hs)] with x hx
  rw [shade,Real.smoothTransition.one_of_one_le,sub_self]
  · rfl
  have hh:=(lt_inv_mul_iff₀ hH).mpr (show H*2< shape (8*m) x by linarith)
  linarith
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
variable {D h H:ℝ} {ι:Type} {m N:ℕ} {S:ι→ Strip D h}
  {t:Strip D h} {a:Flash} {z y:Plane} {v:ℂ}
def Strip.lowerAt (t:Strip D h) (y:Plane) (x:ℂ) :=
  key t.X t.G t.o 0 (t.ψ (y,x))
lemma Strip.replace (t:Strip D h) (he:polar z= polar y) (hz:Covers 0 z) (x:ℂ) :
    t.ψ (z,t.lowerAt y x)= t.ψ (y,x):=by
  have hb:t.ψ (y,x) 0= polar z:=(t.sys.base t.o y x).trans he.symm
  have hv:=t.sys.restore t.o (window hb hz)
  change t.ψ (branch 0 _,t.lowerAt y x)= _ at hv
  rwa [branch_eq hb hz] at hv
lemma arc_room (hz:z∈ Z13 ((1,0):Plane) (1/10)):Covers 0 z∧ Zone z:=by
  rw [Z17,Z5,Prod.norm_def,max_le_iff,Prod.fst_sub,Prod.snd_sub,
    Real.norm_eq_abs,Real.norm_eq_abs,sub_zero] at hz
  have h₁:=abs_le.mp hz.1
  have h₂ : |z.1| ≤ 4/3:=abs_le.mpr (by constructor <;> linarith)
  simp only [Covers,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,Real.norm_eq_abs,
    max_lt_iff,Zone]
  exact ⟨⟨by linarith,by linarith [hz.2]⟩,h₂,by linarith [hz.2]⟩
lemma Family.lowerAt (b:Family m S) :
    ∃ B≥(1:ℝ),∀ i y,Zone y→∀ x:ℂ,‖x‖≤3→ Jet ((S i).lowerAt y) x m B:=by
  have hh:=key_budget b.flows.1 b.flows.2 (fun i↦(S i).fixed)
    (a:=fun _↦0) (fun _↦by norm_num)
  have hv:Budget m (fun p:ι × {z // Zone z}↦(S p.1).lowerAt p.2.val):=by
    refine (((hh.comp b.direct).along Prod.fst).reduce (by omega)).freeze (A:=10) ?_
    intro p
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
    exact ⟨p.2.property.1.trans (by norm_num),p.2.property.2⟩
  obtain ⟨B,hB,hf⟩:=hv 3 (by norm_num)
  exact ⟨B,hB,fun i y hy↦hf (i,⟨y,hy⟩)⟩
lemma Family.shaded (b:Family m S) (a:Flash) :
    ∃ C:ℝ,1≤ C∧∀ i,Z4 ℝ ∞ (S i).u →
      ∀ H:ℝ,0< H→ H≤1/4→∀ {N:ℕ} {p:Fin N→ Plane} {s:Fin N→ℝ},
      Pins H p s→∀ y,Zone y→∀ v:ℂ,‖v‖≤3→∀ k≤ m,
      Jet (fun x↦shade m H ((S i).ψ (y,x)) *
        (S i).force ((S i).probe a H p s) y x) v k (C*(H⁻¹)^k):=by
  let V (p:ι × {z // Zone z}):=(S p.1).place p.2.val p.2.property
  have hv:Family m V :=
    ⟨b.degree,b.field.along Prod.fst,b.weight.along Prod.fst,b.inv.along Prod.fst⟩
  obtain ⟨B,hB,hk⟩:=hv.kernel a
  obtain ⟨A,hA,hj⟩:=b.lowerAt
  refine ⟨m.factorial* B* A^m,Z16
    (Z16 (by exact_mod_cast Nat.factorial_pos m) hB)
    (one_le_pow₀ hA),?_⟩
  intro i hu H hH hH' N p s hp y hy v h₁ k hkm
  let t:=S i
  let q:=t.ψ (y,v)
  let L:=t.lowerAt y
  have hL:Jet L v k A:=⟨(hj i y hy v h₁).reg,fun l hl ↦
    (hj i y hy v h₁).bound l (hl.trans hkm)⟩
  let R (q:Cn 2):=shade m H q* source t.u (t.probe a H p s) t.d q
  let g (x:ℂ):=t.ψ (y,x)
  have hg:Z4 ℝ ∞ g :=
    (t.sys.chart_reg _).comp (contDiff_const.prodMk contDiff_id)
  have hr:Z4 ℝ ∞ R:=(shade_reg m H).mul
    (source_reg hu (t.probe_reg a H p s) (b.inv.reg i))
  change Jet (R∘ g) v k _
  by_cases h₀:R =ᶠ[𝓝 q] 0
  · have hh:(R∘ g) =ᶠ[𝓝 v] 0:=h₀.comp_tendsto hg.continuous.continuousAt
    exact (Jet.const (y:=(0:ℝ)) (by rw [norm_zero]; positivity)).congr hh.symm (hr.comp hg)
  have hs:shape (8*m) q≤2*H:=by
    by_contra! h
    apply h₀
    filter_upwards [shade_off hH h] with x hx
    simp [R,hx]
  have hw : ¬t.probe a H p s =ᶠ[𝓝 q] 0:=by
    intro e
    apply h₀
    filter_upwards [source_off (u:=t.u) (d:=t.d) e] with x hx
    simp [R,hx]
  obtain ⟨⟨z,hz,hz'⟩,j,hc⟩:=probe_support t a hH p s q hw
  have he:polar z= polar y:=hz'.trans (t.sys.base t.o y v)
  obtain ⟨hz₀,hz₁⟩:=arc_room hz
  change dist (splitC (L v)) (p j)≤ H at hc
  have hd:‖L v-unite (p j)‖≤2*H:=by
    have h:=unite.le_of_opNorm_le unite_le (splitC (L v)-p j)
    rw [map_sub,unite_split] at h
    exact h.trans (Z0 (by rwa [← Z5]:‖splitC (L v)-p j‖≤ H) (by norm_num))
  have hc':‖unite (p j)‖≤1:=(unite.le_of_opNorm_le unite_le _).trans
    (by linarith [hp.loc j])
  have ht:‖L v‖≤3:=(Z18 _ (unite (p j))).trans (by linarith)
  let d:=V (i,⟨z,hz₁⟩)
  have hm:d.read (shape (8*m)) (L v)≤2*H:=by
    change shape (8*m) (t.ψ (z,t.lowerAt y v))≤ _
    rw [t.replace he hz₀]
    exact hs
  have ho:=hk (i,⟨z,hz₁⟩) H hH (by linarith) _ hc' _ ht hd hm k hkm
  refine ((((ho.comp hL hA).const_smul (s j)).enlarge ?_).congr ?_ (hr.comp hg))
  · have h₁:(k.factorial:ℝ)≤ m.factorial:=by exact_mod_cast Nat.factorial_le hkm
    have h₂:=hp.unit j
    calc
      _≤1*(m.factorial*(B*(H⁻¹)^k)*A^m):=by gcongr
      _= _:=by ring
  · have h₁:Continuous (fun x↦splitC (L x)):=splitC.continuous.comp hL.reg.continuous
    filter_upwards [h₁.continuousAt.eventually
      (isOpen_ball.mem_nhds (show splitC (L v)∈ ball (p j) (2*H) from by
        rw [mem_ball]; linarith)),
      hL.reg.continuous.continuousAt.eventually
        (isOpen_ball.mem_nhds (show L v∈ ball 0 (7/2) by rw [mem_ball_zero_iff]; linarith))]
      with x hx h₁
    have ht':‖L x‖≤7/2:=(mem_ball_zero_iff.mp h₁).le
    change s j* a.kernel (d.input m H (unite (p j)) (L x))= R (g x)
    rw [← hp.wall a hH (show Covers 0 d.z from hz₀) ht' j hx]
    change R (t.ψ (z,t.lowerAt y x))= _
    rw [t.replace he hz₀]
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
abbrev Coeff:=Matrix (Fin 2) (Fin 2) ℂ
def raw (A:Cn 2→ Coeff) (f:Cn 2→ℝ) (z:Cn 2):=mixed (A z) (levi f z)
variable {A:Cn 2→ Coeff} {f g:Cn 2→ℝ} {D B:ℝ}
lemma raw_sub (A:Cn 2→ Coeff) (hf:Z4 ℝ ∞ f) (hg:Z4 ℝ ∞ g) :
    raw A (f-g)= raw A f- raw A g:=by
  have le:(2:ℕ∞ω) ≤ ∞ := by exact_mod_cast smooth_order 2
  ext z
  have he:=levi_combo isOpen_univ (hf.of_le le).contDiffOn
    (hg.of_le le).contDiffOn (-1) (mem_univ z)
  simp only [neg_smul,one_smul,← sub_eq_add_neg] at he
  change levi (f-g) z= _ at he
  simp only [raw,Pi.sub_apply,he,mixed,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]
structure Shield (A:Cn 2→ Coeff) (D:ℝ):Prop where
  pos:0< D
  bound:∀ z,‖z‖≤7→(A z).PosSemidef∧ D≤(A z).trace.re
lemma Shield.upper (a:Shield A D) (hf:Z4 ℝ ∞ f) (hB:0≤ B)
    (hr:∀ z,‖z‖≤7 → -B≤ raw A f z) (hb:∀ z,‖z‖=7→ f z≤1) :
    ∀ z,‖z‖≤7→ f z≤1+(2*(B+1)/D)*98:=by
  let δ:=2*(B+1)/D
  let g:=fun z↦f z+δ• quad z
  have hD:=a.pos
  have hδ:0≤δ:=by unfold δ; positivity
  have h₁:Z4 ℝ 2 f:=hf.of_le (by exact_mod_cast smooth_order 2)
  have hg:Z4 ℝ 2 g:=h₁.add (smooth_quad.const_smul δ)
  intro z hz
  obtain ⟨x,hx,hmax⟩:=(Z28 (0:Cn 2) 7).exists_isMaxOn
    ⟨z,mem_closedBall_zero_iff.mpr hz⟩ hg.continuous.continuousOn
  have h:=mem_closedBall_zero_iff.mp hx
  have he:‖x‖=7:=by
    by_contra ne
    have hp:=minus_levi_psd isOpen_univ hg.contDiffOn (mem_univ x)
      (hmax.isLocalMax (closedBall_mem_nhds_of_mem
        (mem_ball_zero_iff.mpr (h.lt_of_ne ne))))
    have hm:=mixed_nonneg (a.bound x h).1 hp
    rw [show levi g x= _ from levi_combo isOpen_univ h₁.contDiffOn
      smooth_quad.contDiffOn δ (mem_univ x),levi_quad] at hm
    have hu:mixed (A x) (-(levi f x+δ•((1/2:ℝ)•(1:Coeff)))) =
        -(raw A f x)-δ/2*(A x).trace.re:=by
      simp [mixed,raw,Matrix.adjugate_fin_two,Matrix.trace_fin_two,Matrix.vecMul,dotProduct,
        Fin.sum_univ_two,Complex.real_smul]
      ring
    rw [hu] at hm
    have hd:δ*D=2*(B+1):=div_mul_cancel₀ _ hD.ne'
    linarith [hr _ h,Z0 (a.bound x h).2 hδ]
  have hq (i:Fin 2):((x i).re)^2≤7^2:=by
    exact sq_le_sq' (by linarith [(abs_le.mp ((abs_re_le_norm (x i)).trans
      ((norm_le_pi_norm x i).trans h))).1]) ((abs_le.mp ((abs_re_le_norm _).trans
      ((norm_le_pi_norm x i).trans h))).2)
  have hq':quad x≤98:=by unfold quad; linarith [hq 0,hq 1]
  have hq₀:0≤ quad z:=add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hmax':f z+δ* quad z≤ f x+δ* quad x:=hmax (mem_closedBall_zero_iff.mpr hz)
  change _≤1+δ*98
  linarith [hb x he,Z0 hq' hδ,Z31 hδ hq₀]
lemma Shield.barrier (a:Shield A D) (hf:Z4 ℝ ∞ f) (hB:0≤ B)
    (hr:∀ z,‖z‖≤7 → |raw A f z| ≤ B) (hb:∀ z,‖z‖=7 → |f z| ≤ 1) :
    ∀ z,‖z‖≤7 → |f z| ≤ 1+(2*(B+1)/D)*98:=by
  have he:raw A (-f) = -raw A f:=by
    have:=raw_sub A (f:=0) Z12 hf
    have hz:raw A 0=0:=by
      ext z
      simp [raw,mixed,show levi (0:Cn 2→ℝ) z=0 by ext; simp [levi]]
    simpa [hz] using this
  intro z hz
  refine abs_le.mpr ⟨neg_le.mp ?_,a.upper hf hB
    (fun y hy↦(abs_le.mp (hr _ hy)).1) (fun y hy↦(abs_le.mp (hb _ hy)).2) z hz⟩
  exact a.upper (f := -f) hf.neg hB (fun y hy↦by rw [he,Pi.neg_apply]; exact neg_le_neg (abs_le.mp
    (hr y hy)).2) (fun y hy↦neg_le.mp (abs_le.mp (hb y hy)).1) z hz
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
variable {D h H C:ℝ} {N m:ℕ} {t:Strip D h} {a:Flash}
  {p:Fin N→ Plane} {s:Fin N→ℝ} {q:Cn 2} {F W:Cn 2→ℝ}
  {ι:Type} {S:ι→ Strip D h}
def Flicker (t:Strip D h) (a:Flash) (H:ℝ) (W:Cn 2→ℝ) :=
  ∃ (N:ℕ) (p:Fin N→ Plane) (s:Fin N→ℝ),Pins H p s∧ W= t.probe a H p s
lemma Flicker.reg (e:Flicker t a H W):Z4 ℝ ∞ W:=by
  obtain ⟨_,_,_,_,rfl⟩:=e
  exact t.probe_reg _ _ _ _
lemma Flicker.support (e:Flicker t a H W) (hH:0< H) (hH':H≤1/4)
    (he : ¬W =ᶠ[𝓝 q] 0) :
    ‖q‖≤5∧1≤‖q 0‖∧∃ z w,Zone z∧‖w‖≤3∧ q= t.ψ (z,w):=by
  obtain ⟨N,p,s,hp,rfl⟩:=e
  obtain ⟨⟨z,hz,hz'⟩,j,hc⟩:=probe_support t a hH p s q he
  obtain ⟨hz₀,hz₁⟩:=arc_room hz
  let w:=key t.X t.G t.o 0 q
  have hw:‖t.index q‖≤1/2:=by
    rw [Z5] at hc
    linarith [Z18 (t.index q) (p j),hp.loc j]
  have h₁:‖w‖≤3:=by
    have h:=unite.le_of_opNorm_le unite_le (t.index q)
    rw [Strip.index,unite_split] at h
    change ‖splitC w‖≤1/2 at hw
    unfold w at *
    linarith
  have h₂:=t.sys.restore t.o (window hz'.symm hz₀)
  change t.ψ (branch 0 q,w)= _ at h₂
  rw [branch_eq hz'.symm hz₀] at h₂
  refine ⟨h₂ ▸ ?_,?_,z,w,hz₁,h₁,h₂.symm⟩
  · exact (t.sys.inside t.small (hz₁.1.trans (by norm_num)) hz₁.2 t.fixed
      (h₁.trans (by norm_num))).1
  · rw [← hz',polar_norm,Real.one_le_exp_iff]
    rw [Z17,Z5,Prod.norm_def,max_le_iff,Prod.fst_sub,
      Real.norm_eq_abs] at hz
    linarith [(abs_le.mp hz.1).1]
lemma Family.raw_bound (b:Family m S) (a:Flash) :
    ∃ B:ℝ,1≤ B∧∀ i,Z4 ℝ ∞ (S i).u →
    ∀ H,0< H→ H≤1/4→∀ W,Flicker (S i) a H W →
    ∀ q,|shade m H q* raw (levi (S i).u) W q| ≤ B:=by
  obtain ⟨B,hB,hk⟩:=b.shaded a
  refine ⟨max 1 (1+2*B*D),Z24 _ _,?_⟩
  intro i hu H hH hH' W he q
  refine le_trans ?_ (Z26 _ _)
  have hD:=(S i).dim
  by_cases hw:W =ᶠ[𝓝 q] 0
  · have hz:levi W q=0:=by
      ext j k
      simp [levi,(hw.fderiv (𝕜:=ℝ)).fderiv_eq]
    simp only [raw,hz,mixed,Matrix.trace_zero,Complex.zero_re,mul_zero,abs_zero]
    positivity
  obtain ⟨_,hz,y,v,hy,hv,rfl⟩:=he.support hH hH' hw
  obtain ⟨N,p,s,hp,rfl⟩:=he
  have ht:=(hk i hu H hH hH' hp y hy v hv 0 (Nat.zero_le _)).val
  let q:=(S i).ψ (y,v)
  have h₁ : |shade m H q* source (S i).u ((S i).probe a H p s) (S i).d q| ≤ B:=by
    simpa only [Real.norm_eq_abs,pow_zero,mul_one,Strip.force,scan,q,Strip.ψ] using ht
  let r:=shade m H q* raw (levi (S i).u) ((S i).probe a H p s) q
  have hd:=(S i).positive q
  rw [show shade m H q* source (S i).u ((S i).probe a H p s) (S i).d q =
      4*‖q 0‖^2*r/(S i).d q by unfold r source raw; ring,
    abs_div,abs_mul,Z23 hd,Z20 (by positivity:0≤4*‖q 0‖^2),
    Z44 hd] at h₁
  change |r| ≤ _
  have h₂:(S i).d q≤2*D:=by linarith [(abs_le.mp ((S i).close q)).2]
  change 1≤‖q 0‖ at hz
  nlinarith [Z1 (one_le_pow₀ hz (n:=2)) (abs_nonneg r),
    Z0 h₂ (by linarith:0≤ B)]
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
variable {D h H:ℝ} {m:ℕ} {t:Strip D h} {a:Flash}
  {F W:Cn 2→ℝ} {ι:Type} {S:ι→ Strip D h}
def miss (A:Cn 2→ Coeff) (u F W:Cn 2→ℝ) (m:ℕ) (H:ℝ) (q:Cn 2) :=
  raw A F q-(1-shade m H q)* raw (levi u) W q
structure Fit (t:Strip D h) (a:Flash) (F W:Cn 2→ℝ) (m:ℕ) (H:ℝ):Prop where
  pos:0< H
  small:H≤1/4
  reg:Z4 ℝ ∞ t.u
  smooth:Z4 ℝ ∞ F
  flick:Flicker t a H W
  bd:∀ z,‖z‖=7 → |F z| ≤ 1
  weak:∃ A,Shield A (D/2)∧∀ z,‖z‖≤7 →
    |miss A t.u F W m H z| ≤ 1 ∧ |raw A W z- raw (levi t.u) W z| ≤ 1
  strong:∀ z,‖z‖≤5→ Jet (miss (levi t.u) t.u F W m H) z m H
lemma Family.size (b:Family m S) (a:Flash) :
    ∃ C:ℝ,1≤ C∧∀ i F W H,Fit (S i) a F W m H→∀ z,‖z‖≤7 → |(F-W) z| ≤ C:=by
  obtain ⟨B,hB,hb⟩:=b.raw_bound a
  refine ⟨max 1 (1+2*(B+2+1)/(D/2)*98),Z24 _ _,?_⟩
  intro i F W H e z hz
  obtain ⟨A,hA,hr⟩:=e.weak
  refine (hA.barrier (f:=F-W) (e.smooth.sub e.flick.reg) (show 0≤ B+2 by linarith)
    ?_ ?_ z hz).trans (Z26 _ _)
  · intro q hq
    have hl:=hb i e.reg H e.pos e.small W e.flick q
    obtain ⟨h₁,h₂⟩:=hr q hq
    rw [raw_sub A e.smooth e.flick.reg,Pi.sub_apply]
    unfold miss at h₁
    rw [abs_le] at hl h₁ h₂ ⊢
    constructor <;> linarith
  · intro q hq
    have h₀:W =ᶠ[𝓝 q] 0:=by
      by_contra hw
      linarith [(e.flick.support e.pos e.small hw).1]
    simpa only [Pi.sub_apply,h₀.eq_of_nhds,Pi.zero_apply,sub_zero] using e.bd _ hq
def Strip.unit (t:Strip D h) (q:Cn 2):=4*‖q 0‖^2* t.d⁻¹ q
lemma Family.unit (b:Family m S):Budget m (fun i↦(S i).unit) :=
  ((Budget.fixed (contDiff_const.mul ((contDiff_apply ℝ ℂ 0).norm_sq ℝ))).pair
    (b.inv.reduce (by omega))).post (contDiff_fst.mul contDiff_snd)
lemma Family.convert (b:Family m S) :
    ∃ B:ℝ,1≤ B∧∀ i y,Zone y→∀ w:ℂ,‖w‖≤3 →
    ∀ {H:ℝ} {f:Cn 2→ℝ},Jet f ((S i).ψ (y,w)) m H →
      Jet (fun x↦(S i).unit ((S i).ψ (y,x))* f ((S i).ψ (y,x))) w m (B*H):=by
  have hf:Budget m (fun p:ι × {z // Zone z}↦fun x:ℂ↦(S p.1).ψ (p.2.val,x)):=by
    refine ((b.direct.along Prod.fst).reduce (by omega)).freeze (A:=10) ?_
    intro p
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
    exact ⟨p.2.property.1.trans (by norm_num),p.2.property.2⟩
  obtain ⟨A,hA,h₁⟩:=hf 3 (by norm_num)
  obtain ⟨C,hC,h₂⟩:=((b.unit.along Prod.fst).comp hf) 3 (by norm_num)
  refine ⟨max 1 (2^m*C*(m.factorial*A^m)),Z24 _ _,?_⟩
  intro i y hy w hw H f h
  have e:=(h₂ (i,⟨y,hy⟩) w hw).smul (h.comp (f:=fun x↦(S i).ψ (y,x)) (h₁ (i,⟨y,hy⟩) w hw) hA)
  refine e.enlarge ?_
  exact (by ring:_=2^m*C*(m.factorial*A^m)*H).trans_le
    (Z1 (Z26 _ _) h.nonneg)
lemma Family.residual (b:Family m S) (a:Flash) :
    ∃ C:ℝ,1≤ C∧∀ i F W H,Fit (S i) a F W m H→∀ y,Zone y →
      ∀ w:ℂ,‖w‖≤3 →
      ((S i).roof y w≤1 → |(S i).force F y w| ≤ C*H) ∧
      ∀ k≤ m,Jet ((S i).force (F-W) y) w k (C*(H⁻¹)^k):=by
  obtain ⟨A,hA,hk⟩:=b.shaded a
  obtain ⟨B,hB,hf⟩:=b.convert
  refine ⟨B+A,by linarith,?_⟩
  intro i F W H e y hy w hw
  let R:=(S i).ψ
  let G:=fun x↦(S i).unit (R (y,x))* miss (levi (S i).u) (S i).u F W m H (R (y,x))
  have hh:=((S i).place y hy).inside (hw.trans (by norm_num))
  have hg:Jet G w m (B*H):=hf i y hy w hw (e.strong _ hh.1)
  have hp:=e.pos
  have h₀:=e.small
  constructor
  · intro hr
    have hm:=b.degree
    have he:skin (R (y,w))=0:=skin_zero.mpr (by
      rw [(S i).height_at (hy.1.trans (by norm_num) : |y.1| ≤ 3/2)]
      exact hr)
    have hz:shape (8*m) (R (y,w))=0 :=
      eq_zero_of_pow_eq_zero (le_antisymm ((shape_le (by omega:0<8*m) _).2.2.1.trans he.le)
        (pow_nonneg (shape_le (by omega:0<8*m) _).1 _))
    have hs:shade m H (R (y,w))=1:=by
      rw [shade,hz,mul_zero,Real.smoothTransition.zero_of_nonpos (by norm_num),sub_zero]
    have hx:(S i).force F y w= G w:=by
      unfold G miss
      rw [hs]
      change source _ _ _ (R (y,w))= _
      simp only [source,Strip.unit,raw,Pi.inv_apply,div_eq_mul_inv]
      ring
    rw [hx,← Real.norm_eq_abs]
    exact hg.val.trans (by nlinarith)
  intro k hk'
  obtain ⟨N,p,s,hps,hW⟩:=e.flick
  let Z:=fun x↦shade m H (R (y,x))*(S i).force W y x
  have hz:Jet Z w k (A*(H⁻¹)^k):=by
    unfold Z
    rw [hW]
    exact hk _ e.reg H hp h₀ hps y hy w hw k hk'
  have hx:(S i).force (F-W) y= G-Z:=by
    funext x
    change 4*‖R (y,x) 0‖^2* raw (levi (S i).u) (F-W) (R (y,x))/(S i).d (R (y,x))= _
    rw [raw_sub _ e.smooth e.flick.reg]
    change _=(S i).unit _* miss _ _ F W _ _ _ -
      shade _ _ _*(4*‖R (y,x) 0‖^2* raw (levi (S i).u) W (R (y,x))/(S i).d (R (y,x)))
    simp only [Pi.sub_apply,miss,Strip.unit,Pi.inv_apply,div_eq_mul_inv]
    ring
  rw [hx]
  have hg':Jet G w k (B*H):=⟨hg.reg,fun l hl↦hg.bound l (hl.trans hk')⟩
  refine (hg'.sub hz).enlarge ?_
  rw [add_mul]
  exact Z43 (Z0
    ((by linarith:H≤1).trans (one_le_pow₀ ((one_le_inv₀ hp).mpr (by linarith))))
    (by linarith)) _
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
variable {D h K ρ:ℝ} {m:ℕ} {ι:Type} {S:ι→ Strip D h}
lemma Family.block (b:Family m S) (hh:0< h) (hρ:0<ρ)
    (hρ':(1+h/8)*ρ≤1/4) (hm:2^(orders h)≤ m) (a:Flash) (K:ℝ) :
    ∀ᶠ H in 𝓝[>] (0:ℝ),∀ i,Clear (S i) →
      (∃ c u v,Kinetic (S i).fly (215/100) h K c u v) →
        ∃ n≤ orders h,∀ p F W,Beam (S i) a H ρ n p W →
          Fit (S i) a F W m H→ False:=by
  classical
  by_contra hn
  rw [Filter.not_eventually] at hn
  push Not at hn
  simp only [and_true] at hn
  let G:Filter ℝ:=(𝓝[>] 0) ⊓ 𝓟 {H | ∃ i,Clear (S i) ∧
    (∃ c u v,Kinetic (S i).fly (215/100) h K c u v) ∧
    ∀ n≤ orders h,∃ p F W,Beam (S i) a H ρ n p W∧ Fit (S i) a F W m H}
  have hG:G.NeBot:=frequently_iff_neBot.mp hn
  let U:=Ultrafilter.of G
  have h₀:(U:Filter ℝ)≤𝓝[>] 0:=(Ultrafilter.of_le G).trans inf_le_left
  have he:∀ᶠ H in (U:Filter ℝ),∃ i,Clear (S i) ∧
      (∃ c u v,Kinetic (S i).fly (215/100) h K c u v) ∧
      ∀ n≤ orders h,∃ p F W,Beam (S i) a H ρ n p W∧ Fit (S i) a F W m H :=
    ((Ultrafilter.of_le G).trans inf_le_right) (mem_principal_self _)
  obtain ⟨H,i,-⟩:=he.exists
  let _:Nonempty ι:=⟨i⟩
  obtain ⟨s,hs,hs'⟩:=he.exists_mem
  have hw:∀ r∈ s,∃ i:ι,∃ c u v,
      Clear (S i)∧ Kinetic (S i).fly (215/100) h K c u v ∧
      ∀ n≤ orders h,∃ p F W,Beam (S i) a r ρ n p W∧ Fit (S i) a F W m r:=by
    intro r hr
    obtain ⟨k,hc,⟨c,u,v,hk⟩,hr⟩:=hs' r hr
    exact ⟨k,c,u,v,hc,hk,hr⟩
  choose! I g u v ha using hw
  have hr:=(show ∀ᶠ r in (U:Filter ℝ),r∈ s from hs).mono ha
  obtain ⟨c,σ,β,n,j,γ,hc,ht⟩:=tempo hh U
    (f:=g) (hr.mono fun _ h↦h.2.1.rates)
  have hn':2^n≤ m:=(Nat.pow_le_pow_right (by decide:0<2) ht.bound).trans hm
  have hg:=hr.mono fun _ h↦h.2.2 n ht.bound
  obtain ⟨s',hs₁,hs₂⟩:=hg.exists_mem
  choose! p F W hFW using hs₂
  have he':=(show ∀ᶠ r in (U:Filter ℝ),r∈ s' from hs₁).mono hFW
  let V (r:ℝ):=S (I r)
  let f (r:ℝ):=F r-W r
  obtain ⟨A,hA,hsize⟩:=b.size a
  obtain ⟨B,hB,hres⟩:=b.residual a
  have hs:Setting (↑U) V f id m (max A B) K c g u v:=by
    refine ⟨⟨b.degree,b.field.along I,b.weight.along I,b.inv.along I⟩,
      hr.mono fun _ h↦h.2.1,hc,tendsto_id.mono_right h₀,hA.trans (Z24 _ _),?_,?_⟩
    · filter_upwards [hr,he'] with r h e
      refine ⟨h.1,e.2.smooth.sub e.2.flick.reg,?_⟩
      intro y hy x hx
      have hu:‖unite x‖≤7/2:=by
        have hh:‖unite x‖^2= x.1*x.1+x.2*x.2:=by
          rw [← normSq_eq_norm_sq,normSq_apply]
          simp [unite_formula]
        rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs] at hx
        nlinarith [(sq_le_sq.mpr (hx.1.trans (le_abs_self _))),
          (sq_le_sq.mpr (hx.2.trans (le_abs_self _)))]
      exact (hsize (I r) _ _ _ e.2 _ ((((S (I r)).place y hy).inside hu).1.trans
        (by norm_num))).trans (Z24 _ _)
    · filter_upwards [he'] with r e y hy w hw k hk
      exact ((hres (I r) _ _ _ e.2 y hy w hw).2 k hk).enlarge
        (Z1 (Z26 _ _) (pow_nonneg (inv_nonneg.mpr e.2.pos.le) _))
  refine hs.obstruct (F:=F) (p:=p) (a:=a) ht hn' hh hρ hρ' ?_ ⟨?_,?_⟩
  · filter_upwards [he'] with r e
    simpa only [f,sub_sub_cancel,V,id] using e.1
  · exact he'.mono fun _ e↦e.2.smooth
  · intro ε hε
    have hl:=tendsto_id.mono_right (h₀.trans nhdsWithin_le_nhds)
    have ht':Z11 (fun r:ℝ↦B*r) (↑U) (𝓝 0):=by
      simpa only [mul_zero,id] using hl.const_mul B
    filter_upwards [he',ht'.eventually (ge_mem_nhds hε)] with r e hr y hy w hw h
    exact ((hres (I r) _ _ _ e.2 y hy w hw).1 h).trans hr
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
abbrev Second:=Cn 2 →L[ℝ] Cn 2 →L[ℝ] ℝ
def form (h:Second):Coeff :=
  let x:=fun j↦(Pi.single j 1:Cn 2)
  let y:=fun j↦(Pi.single j Complex.I:Cn 2)
  Matrix.of fun i j ↦
    ((h (x i) (x j)+ h (y i) (y j):ℝ) +
      Complex.I*(h (x i) (y j)- h (y i) (x j):ℝ))/4
def product (p:Second × Second):=mixed (form p.1) (form p.2)
lemma form_scale (a:ℝ) (p:Second):form (a• p)= a• form p:=by
  ext i j
  simp [form,Complex.real_smul]
  ring
lemma product_reg:Z4 ℝ ∞ product:=by
  have hl (i j:Fin 2):Z4 ℝ ∞ fun x↦form x i j:=by
    simp only [form,Matrix.of_apply]
    have H (a b:Cn 2):Z4 ℝ ∞ fun x:Second↦x a b :=
      (contDiff_id.clm_apply Z12).clm_apply Z12
    refine ContDiff.div_const (ContDiff.add (Complex.ofRealCLM.contDiff.comp ?_)
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ?_))) _
    · exact (H _ _).add (H _ _)
    · exact (H _ _).sub (H _ _)
  unfold product
  simp only [mixed,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.adjugate_fin_two]
  exact Complex.reCLM.contDiff.comp
    (((((hl 1 1).comp contDiff_fst).mul ((hl 0 0).comp contDiff_snd)).add
      (((hl 0 1).comp contDiff_fst).neg.mul ((hl 1 0).comp contDiff_snd))).add
      ((((hl 1 0).comp contDiff_fst).neg.mul ((hl 0 1).comp contDiff_snd)).add
        (((hl 0 0).comp contDiff_fst).mul ((hl 1 1).comp contDiff_snd))))
lemma product_scale (a b:ℝ) (p q:Second) :
    product (a• p,b• q)=(a*b)* product (p,q):=by
  have he:mixed (a• form p) (b• form q)= a* mixed (form p) (b• form q):=by
    simpa [show mixed 0 (b• form q)=0 by simp [mixed]] using
      mixed_sub (form p) 0 (b• form q) a
  simp only [product,form_scale,he]
  simp only [mixed,Matrix.mul_smul,Matrix.trace_smul,Complex.smul_re,
    smul_eq_mul]
  ring
lemma raw_jet (m:ℕ):∃ L:ℝ,1≤ L ∧
    ∀ {u v:Cn 2→ℝ} {p A B},0< A→0< B →
      Jet u p (m+2) A→ Jet v p (m+2) B→ Jet (raw (levi u) v) p m (L*A*B):=by
  obtain ⟨C,hc,hd⟩:=compact_jet product_reg (Z28 0 1) m
  refine ⟨m.factorial*C,Z16 (by exact_mod_cast Nat.factorial_pos m)
    hc,?_⟩
  intro u v p A B ha hb hu hv
  have a:=hu.der.der.const_smul A⁻¹
  have b:=hv.der.der.const_smul B⁻¹
  rw [Z23 (inv_pos.mpr ha),inv_mul_cancel₀ ha.ne'] at a
  rw [Z23 (inv_pos.mpr hb),inv_mul_cancel₀ hb.ne'] at b
  have d:=a.pair b
  have h:=((hd _ (mem_closedBall_zero_iff.mpr d.val)).comp (f:=fun y ↦
    ((A⁻¹• Z3 ℝ (Z3 ℝ u)) y,(B⁻¹• Z3 ℝ (Z3 ℝ v)) y)) d le_rfl).const_smul (A*B)
  rw [one_pow,mul_one,Z23 (mul_pos ha hb),mul_comm (A*B),← Z14] at h
  convert h using 1
  ext x
  simp only [Function.comp_apply,Pi.smul_apply,product_scale,smul_eq_mul]
  rw [← mul_inv,← Z14,mul_inv_cancel₀ (mul_pos ha hb).ne',one_mul]
  rfl
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
lemma inside_jet {n k:ℕ} {p:Cn 2} {t P T:ℝ} {u:Cn 2→ℝ}
    (hp:‖p‖≤5) (ht:0< t) (ht':t≤1) (hk:k≤ n)
    (hP:0≤ P) (h:∀ x,‖x‖≤7→ Jet u x n T ∧ |u x| ≤ P)
    (hT:t^n*T≤ P):Jet u p k (Interp.price n* P/ t^k):=by
  have hu:=(h p (by linarith)).1.reg
  have hs (x) (hx:x∈ Z13 p t):=h x (by
    have he:=norm_sub_norm_le x p
    rw [Z17,Z5] at hx
    linarith)
  refine ⟨hu,fun i hi↦(le_div_iff₀ (by positivity)).2 ?_⟩
  rw [mul_comm]
  exact (Z1 (pow_le_pow_of_le_one ht.le ht' hi)
    (Z8 _)).trans (Interp.estimate ht.le hP (hi.trans hk)
      (fun x _↦(hu.of_le (smooth_order n)).contDiffAt)
      (fun x hx↦by simpa using (hs x hx).2)
      (fun x hx↦(Z0 ((hs x hx).1.bound n le_rfl)
        (pow_nonneg ht.le n)).trans hT))
def high (m:ℕ):=20*(m+2)
def factor (m:ℕ) (C:ℝ):=Interp.price (high m)* C
lemma one_factor {m:ℕ} {C:ℝ} (hc:1≤ C):1≤ factor m C :=
  Z16 (Interp.price_ge _) hc
lemma inside_small {m:ℕ} {p:Cn 2} {t C:ℝ} {u:Cn 2→ℝ}
    (hp:‖p‖≤5) (ht:0< t) (ht':t≤1) (hc:1≤ C)
    (h:∀ x,‖x‖≤7→ Jet u x (high m) C ∧ |u x| ≤ C*(t^(m+2))^4) :
    Jet u p (m+2) (factor m C*(t^(m+2))^3):=by
  apply (inside_jet hp ht ht' (show m+2≤ high m by unfold high; omega)
    (by positivity) h ?_).enlarge
  · unfold factor
    apply le_of_eq
    field_simp
  · rw [mul_comm,← pow_mul]
    exact Z0 (pow_le_pow_of_le_one ht.le ht' (by unfold high; omega))
      (by positivity)
lemma inside_big {m:ℕ} {p:Cn 2} {t C:ℝ} {u:Cn 2→ℝ}
    (hp:‖p‖≤5) (ht:0< t) (ht':t≤1) (hc:1≤ C)
    (h:∀ x,‖x‖≤7→ Jet u x (high m) (C/(t^(m+2))^16) ∧ |u x| ≤ C) :
    Jet u p (m+2) (factor m C/t^(m+2)):=by
  refine inside_jet hp ht ht' (by unfold high; omega) (by positivity) h ?_
  rw [← mul_div_assoc,Z44 (by positivity),mul_comm,← pow_mul]
  exact Z0 (pow_le_pow_of_le_one ht.le ht' (by unfold high; omega))
    (by positivity)
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
variable {D h H r:ℝ} {m:ℕ} {t:Strip D h} {a:Flash}
  {F W V:Cn 2→ℝ} {ι:Type} {S:ι→ Strip D h}
lemma Flicker.abs (e:Flicker t a H W) (hH:0< H) (q:Cn 2) : |W q| ≤ 1:=by
  obtain ⟨N,p,s,hp,rfl⟩:=e
  unfold Strip.probe
  rw [abs_mul,Z20 (a.band _).1]
  apply mul_le_one₀ (a.band _).2 (abs_nonneg _)
  by_cases h:∃ i,dist (t.index q) (p i)<2*H
  · obtain ⟨i,hi⟩:=h
    rw [hp.alone a hH i _ hi,abs_mul,Flash.stampDot,Z20 (a.range _).1]
    exact mul_le_one₀ (hp.unit i) (a.range _).1 (a.range _).2
  · push Not at h
    rw [signal,Finset.sum_eq_zero (fun i _↦by
      rw [a.off hH _ (by rw [← Z5]; linarith [h i]),mul_zero])]
    simp
lemma raw_left (hv:Z4 ℝ ∞ V) (hu:Z4 ℝ ∞ F) (W:Cn 2→ℝ) :
    raw (levi (V-F)) W= raw (levi V) W- raw (levi F) W:=by
  have le:(2:ℕ∞ω) ≤ ∞ := by exact_mod_cast smooth_order 2
  ext z
  have he:=levi_combo isOpen_univ (hv.of_le le).contDiffOn
    (hu.of_le le).contDiffOn (-1) (mem_univ z)
  simp only [neg_smul,one_smul,← sub_eq_add_neg] at he
  change levi (V-F) z= _ at he
  simpa only [raw,Pi.sub_apply,he,one_smul,one_mul] using mixed_sub (levi V z) (levi F z) (levi W z) 1
structure Close (t:Strip D h) (a:Flash) (V F W:Cn 2→ℝ) (m:ℕ)
    (H C r:ℝ):Prop where
  pos:0< H
  small:H≤1/4
  reg:Z4 ℝ ∞ t.u
  avg:Z4 ℝ ∞ V
  smooth:Z4 ℝ ∞ F
  flick:Flicker t a H W
  bd:∀ z,‖z‖=7 → |F z| ≤ 1
  shield:Shield (levi V) (D/2)
  weak:∀ z,‖z‖≤7→ Jet (miss (levi V) t.u F W m H) z m (H/2)
  near:∀ z,‖z‖≤7→ Jet (V-t.u) z (high m) C ∧ |(V-t.u) z| ≤ C*(r^(m+2))^4
  top:∀ z,‖z‖≤7→ Jet F z (high m) (C/(r^(m+2))^16)
  cycle:∀ z,‖z‖≤7→ Jet W z (m+2) (1/r^(m+2))
lemma Family.change_symbol (b:Family m S) (a:Flash) {C:ℝ} (hc:1≤ C) :
    ∃ J:ℝ,1≤ J∧∀ i V F W H r,Close (S i) a V F W m H C r →
    0< r→ r≤1→ J*r^(m+2)≤ H→ Fit (S i) a F W m H:=by
  obtain ⟨B,hB,hb⟩:=b.raw_bound a
  obtain ⟨L,hL,hl⟩:=raw_jet m
  let T:=max C (2+2*(B+2+1)/(D/2)*98)
  have ht:1≤ T:=hc.trans (Z24 _ _)
  have hu:=one_factor (m:=m) hc
  have hv:=one_factor (m:=m) ht
  let J:=2* L* factor m C* factor m T
  refine ⟨J,Z16
    (Z16 (Z16 (by norm_num) hL) hu) hv,?_⟩
  intro i V F W H r e hr hr' hj
  have hH:=e.small
  have aux (f:Cn 2→ℝ) (x) (hx:‖x‖≤5)
      (hf:Jet f x (m+2) (factor m T/ r^(m+2))) :
      Jet (raw (levi (V-(S i).u)) f) x m (H/2):=by
    apply (hl (by positivity) (by positivity) (inside_small hx hr hr' hc e.near) hf).enlarge
    calc
      _= J*(r^(m+2))^2/2:=by unfold J; field_simp
      _≤ H/2:=by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        refine le_trans ?_ hj
        have:0≤ J:=by unfold J; positivity
        exact Z0 (pow_le_of_le_one (by positivity)
          (pow_le_one₀ hr.le hr') (by decide)) this
  have weak (x) (hx:‖x‖≤7) :
      |miss (levi V) (S i).u F W m H x| ≤ 1 ∧
      |raw (levi V) W x- raw (levi (S i).u) W x| ≤ 1:=by
    refine ⟨(show _≤ H/2 from (e.weak _ hx).val).trans (by linarith),?_⟩
    by_cases hw:W =ᶠ[𝓝 x] 0
    · have hz:levi W x=0:=by
        ext j k
        simp [levi,(hw.fderiv (𝕜:=ℝ)).fderiv_eq]
      simp [raw,hz,mixed]
    have w:=(e.cycle _ hx).enlarge (div_le_div_of_nonneg_right hv (by positivity))
    have ha:=(aux W x (e.flick.support e.pos e.small hw).1 w).val
    rw [raw_left e.avg e.reg,Pi.sub_apply,Real.norm_eq_abs] at ha
    linarith
  refine ⟨e.pos,e.small,e.reg,e.smooth,e.flick,e.bd,⟨levi V,e.shield,weak⟩,?_⟩
  have h₀ (z) (hz:‖z‖≤7) : |(F-W) z| ≤ 1+2*(B+2+1)/(D/2)*98:=by
    refine e.shield.barrier (f:=F-W) (e.smooth.sub e.flick.reg)
      (show 0≤ B+2 by linarith) ?_ ?_ z hz
    · intro q hq
      have hl:=hb i e.reg H e.pos e.small W e.flick q
      obtain ⟨h₁,h₂⟩:=weak q hq
      rw [raw_sub _ e.smooth e.flick.reg,Pi.sub_apply]
      unfold miss at h₁
      rw [abs_le] at hl h₁ h₂ ⊢
      constructor <;> linarith
    · intro q hq
      have h₀:W =ᶠ[𝓝 q] 0:=by
        by_contra hw
        linarith [(e.flick.support e.pos e.small hw).1]
      simpa only [Pi.sub_apply,h₀.eq_of_nhds,Pi.zero_apply,sub_zero] using e.bd _ hq
  have h₁ (z) (hz:‖z‖≤7):Jet F z (high m) (T/(r^(m+2))^16) ∧ |F z| ≤ T:=by
    refine ⟨(e.top z hz).enlarge (div_le_div_of_nonneg_right (Z24 _ _)
      (by positivity)),le_trans ?_ (Z26 _ _)⟩
    have h₂:=h₀ z hz
    rw [Pi.sub_apply,abs_le] at h₂
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (e.flick.abs e.pos z)).1,
      (abs_le.mp (e.flick.abs e.pos z)).2]
  intro z hz
  have h₂:=(e.weak z (by linarith)).sub (aux F z hz (inside_big hz hr hr' ht h₁))
  rw [add_halves,raw_left e.avg e.reg] at h₂
  convert h₂ using 1
  ext x
  simp only [miss,Pi.sub_apply]
  ring
end
end Circuit
namespace Mesh
open Evolution
noncomputable section
abbrev Series (n:ℕ):=∀ i:Fin (n+1),(Cn 2) [×i.val]→L[ℝ] ℝ
def coeff (n:ℕ) (f:Cn 2→ℝ) (x:Cn 2):Series n :=
  fun i↦Z10 ℝ i.val f x
def eval {n:ℕ} (x:Cn 2):Series n →ₗ[ℝ] ℝ where
  toFun p:=∑ i:Fin (n+1),(i.val.factorial:ℝ)⁻¹* p i (fun _↦x)
  map_add' _ _:=by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a p:=by simp [Finset.mul_sum,mul_left_comm a]
lemma eval_reg {n:ℕ} (p:Series n):Z4 ℝ ∞ (fun x↦eval x p):=by
  simp only [eval,LinearMap.coe_mk,AddHom.coe_mk]
  exact ContDiff.sum fun i _↦contDiff_const.mul
    ((p i).contDiff.comp (contDiff_pi.mpr fun _↦contDiff_id))
lemma taylor {f:Cn 2→ℝ} {n:ℕ} {B:ℝ} (hf:∀ x,Jet f x (n+1) B)
    (x d:Cn 2) : |f (x+d)-eval d (coeff n f x)| ≤ B*‖d‖^(n+1):=by
  let L:=(ContinuousLinearMap.id ℝ ℝ).smulRight d
  let g (y):=f (x+y)
  let h:=g∘ L
  have hg:Z4 ℝ ∞ g:=(hf x).reg.comp (contDiff_const.add contDiff_id)
  have hh:Z4 ℝ ∞ h:=hg.comp L.contDiff
  have he (t:ℝ) (ht:t∈ Icc (0:ℝ) 1) (i:ℕ) :
      iteratedDerivWithin i h (Icc 0 1) t= Z10 ℝ i f (x+t• d) (fun _↦d):=by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
      (hh.of_le (smooth_order i)).contDiffAt ht,iteratedDeriv_eq_iteratedFDeriv]
    unfold h
    rw [L.iteratedFDeriv_comp_right hg _ (smooth_order i)]
    simp only [g,iteratedFDeriv_comp_add_left,ContinuousMultilinearMap.compContinuousLinearMap_apply,
      L,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul]
  have ha:∀ y∈ Icc (0:ℝ) 1,
      ‖iteratedDerivWithin (n+1) h (Icc 0 1) y‖≤ B*‖d‖^(n+1):=by
    intro y hy
    rw [he _ hy]
    refine ((Z10 ℝ (n+1) f _).le_opNorm _).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact Z1 ((hf _).bound _ le_rfl) (by positivity)
  have hb:=taylor_mean_remainder_bound (by norm_num:(0:ℝ)≤1)
    (hh.of_le (by simpa using smooth_order (n+1))).contDiffOn (right_mem_Icc.mpr (by norm_num)) ha
  have hc:taylorWithinEval h n (Icc 0 1) 0 1= eval d (coeff n f x):=by
    rw [taylor_within_apply,← Fin.sum_univ_eq_sum_range]
    simp only [he _ (left_mem_Icc.mpr (by norm_num)),zero_smul,add_zero,sub_zero,one_pow,
      mul_one,smul_eq_mul,eval,coeff,LinearMap.coe_mk,AddHom.coe_mk]
  rw [hc,show h 1= f (x+d) by simp [h,g,L],sub_zero,one_pow,mul_one,Real.norm_eq_abs] at hb
  exact hb.trans (div_le_self (Z31 (hf x).nonneg (pow_nonneg (Z8 d) (n+1)))
    (show 1≤(n.factorial:ℝ) by exact_mod_cast Nat.factorial_pos n))
end
end Mesh
namespace Evolution
noncomputable section
variable {X Y Z:Type} [Z2 X] [Z7 ℝ X]
  [Z2 Y] [Z7 ℝ Y] [Z2 Z] [Z7 ℝ Z]
  {f:X→ Y} {g:X→ Z} {x:X} {A B T:ℝ} {n:ℕ}
lemma Jet.sum {ι:Type} {F:ι→ X→ Y} (s:Finset ι)
    (h:∀ i∈ s,Jet (F i) x n A) :
    Jet (fun y↦∑ i∈ s,F i y) x n (s.card*A):=by
  refine ⟨ContDiff.sum (fun i hi↦(h i hi).reg),fun j hj ↦ ?_⟩
  rw [iteratedFDeriv_sum (fun i hi↦(h i hi).reg.of_le (smooth_order j)),Finset.sum_apply]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun i hi↦(h i hi).bound j hj)).trans (by simp))
lemma positive_inv (n:ℕ) :
    ∃ C:ℝ,1≤ C∧∀ {f:X→ℝ} {x A P},1≤ A→1≤ P →
      (∀ y,1≤ P*f y)→ Jet f x n A→ Jet f⁻¹ x n (C*P*(P*A)^n):=by
  have hi:ContDiffOn ℝ ∞ (fun y:ℝ↦y⁻¹) (Ioi 0) :=
    contDiffOn_id.inv (fun y hy↦(mem_Ioi.mp hy).ne')
  obtain ⟨g,hg,he,-⟩:=extend_near (isClosed_singleton (x:=(1:ℝ))) isOpen_Ioi
    (singleton_subset_iff.mpr (show 1∈ Ioi (0:ℝ) from mem_Ioi.mpr one_pos)) hi
  obtain ⟨B,hb,hd⟩:=compact_jet hg (isCompact_singleton (x:=(1:ℝ))) n
  refine ⟨n.factorial*B,Z16
    (by exact_mod_cast Nat.factorial_pos n) hb,?_⟩
  intro f x A P ha hp hl hf
  have h (y):0< f y:=pos_of_mul_pos_right (show 0< P*f y by linarith [hl y]) (by linarith)
  have hx : |(f x)⁻¹| ≤ P:=by
    rw [Z23 (inv_pos.mpr (h x)),inv_le_iff_one_le_mul₀ (h x)]
    exact hl x
  let u:=(f x)⁻¹• f
  have hu:Jet u x n (P*A) :=
    (hf.const_smul _).enlarge (Z1 hx hf.nonneg)
  have hx':u x=1:=inv_mul_cancel₀ (h x).ne'
  have hd':=(hd _ (mem_singleton_iff.mpr hx')).comp (f:=u) hu
    (Z16 hp ha)
  apply ((hd'.const_smul (f x)⁻¹).enlarge (B:=(n.factorial:ℝ)*B*P*(P*A)^n) ?_).congr
    ?_ (hf.reg.inv (fun y↦(h y).ne'))
  · rw [← Z14,mul_comm |(f x)⁻¹|]
    gcongr
  · filter_upwards [hu.reg.continuous.continuousAt.eventually
      (he.filter_mono (nhds_le_nhdsSet (mem_singleton_iff.mpr hx')))] with y hy
    change (f x)⁻¹* g (u y)=(f y)⁻¹
    rw [hy]
    change (f x)⁻¹*((f x)⁻¹*f y)⁻¹= _
    have:=h x
    field_simp
end
end Evolution
namespace Mesh
open Evolution
noncomputable section
abbrev Point:=Cn 2
lemma slide {f:Point→ℝ} {v:Point} {A:ℝ} {n:ℕ} (x:Point)
    (h:Jet f (x-v) n A):Jet (fun y↦f (y-v)) x n A:=by
  refine ⟨h.reg.comp (contDiff_id.sub Z12),fun i hi ↦ ?_⟩
  simpa only [← sub_eq_neg_add,iteratedFDeriv_comp_add_left] using
    (show ‖Z10 ℝ i (fun y↦f (-v+y)) x‖≤ A by
      rw [iteratedFDeriv_comp_add_left,← sub_eq_neg_add]
      exact h.bound _ hi)
lemma global_jet {f:Point→ℝ} {R:ℝ} (hf:Z4 ℝ ∞ f)
    (hz:∀ x,R<‖x‖→ f x=0) (n:ℕ) :
    ∃ C:ℝ,1≤ C∧∀ x,Jet f x n C:=by
  obtain ⟨C,hc,hh⟩:=compact_jet hf (Z28 0 R) n
  refine ⟨C,hc,fun x ↦ ?_⟩
  by_cases hx:‖x‖≤ R
  · exact hh x (mem_closedBall_zero_iff.mpr hx)
  apply (Jet.const (y:=(0:ℝ)) (by simp; linarith:‖(0:ℝ)‖≤ C)).congr _ hf
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hx))]
    with y hy
  exact (hz _ hy).symm
structure Mask (r R:ℝ) where
  f:Point→ℝ
  reg:Z4 ℝ ∞ f
  good:∀ x,f x∈ Icc 0 1
  on:∀ x,‖x‖≤ r→ f x=1
  off:∀ x,R≤‖x‖→ f x=0
lemma mask_exists {r R:ℝ} (hr:r< R):Nonempty (Mask r R):=by
  obtain ⟨f,hf,he,h₀,h⟩:=mask (isClosed_closedBall (x:=(0:Point)) (ε:=r))
    isOpen_ball (closedBall_subset_ball hr)
  exact ⟨f,hf,h,fun x hx↦(he.filter_mono (nhds_le_nhdsSet
    (mem_closedBall_zero_iff.mpr hx))).self_of_nhds,fun x hx↦h₀ x
    (fun h↦hx.not_gt (mem_ball_zero_iff.mp h))⟩
variable (η:Mask 1 2) (χ:Mask 5 6) (Q:ℝ)
def hat (g x:Point):=η.f (Q•(x-g))
lemma hat_jet (k:ℕ):∃ A:ℝ,1≤ A∧∀ Q:ℝ,1≤ Q →
    ∀ g x,Jet (hat η Q g) x k (A*Q^k):=by
  obtain ⟨A,ha,hb⟩:=global_jet η.reg (fun x h↦η.off x h.le) k
  refine ⟨A,ha,fun Q hQ g x↦slide (f:=fun v↦η.f (Q• v)) x ?_⟩
  let L:Point →L[ℝ] Point:=Q• ContinuousLinearMap.id ℝ Point
  have hl:‖L‖≤ Q:=by
    rw [show L= _ from rfl,Z36,Real.norm_eq_abs,Z23 (by linarith)]
    exact Z9 (by linarith) (ContinuousLinearMap.norm_id_le)
  change Jet (η.f∘ L) _ _ _
  refine ⟨η.reg.comp L.contDiff,fun i hi ↦ ?_⟩
  rw [L.iteratedFDeriv_comp_right η.reg _ (i:=i) (smooth_order i)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul ((hb _).bound i hi) ((Z39 (Z8 _) hl i).trans
    (pow_le_pow_right₀ hQ hi)) (by positivity) (by linarith)
def total (F:Finset Point) (x:Point):=(1-χ.f x)+∑ g∈ F,hat η Q g x
def Net (Q:ℝ) (F:Finset Point) :=
  ∀ x:Point,‖x‖≤6→∃ g∈ F,Q*‖x-g‖≤1
lemma total_ge {F} (hQ:1≤ Q) (h:Net Q F) (x):1≤ total η χ Q F x:=by
  have hn (g:Point) (_:g∈ F):0≤ hat η Q g x:=(η.good _).1
  by_cases hx:‖x‖≤6
  · obtain ⟨g,hg,hg'⟩:=h x hx
    have he:hat η Q g x=1:=η.on _ (by
      rwa [Z36,Real.norm_eq_abs,Z23 (by linarith:0< Q)])
    unfold total
    linarith [(χ.good x).2,Finset.single_le_sum hn hg]
  · unfold total
    rw [χ.off x (le_of_not_ge hx)]
    linarith [Finset.sum_nonneg hn]
def cost (p k:ℕ):=p*k+k*k+k
lemma divisor (p k:ℕ) {M:ℝ} (hm:1≤ M) :
    ∃ B:ℝ,1≤ B∧∀ Q:ℝ,1≤ Q→∀ F,Net Q F→(F.card:ℝ)≤ M*Q^p →
      ∀ x,Jet (total η χ Q F)⁻¹ x k (B*Q^((p+k)*k)):=by
  obtain ⟨A,ha,hb⟩:=hat_jet η k
  obtain ⟨C,hc,hd⟩:=global_jet χ.reg (fun x h↦χ.off x h.le) k
  obtain ⟨B,hB,hb'⟩:=positive_inv (X:=Point) k
  let T:=(1+C)+M*A
  have ht:1≤ T:=by unfold T; nlinarith
  refine ⟨B*T^k,Z16 hB (one_le_pow₀ ht),?_⟩
  intro Q hQ F he hF x
  have h:Jet (total η χ Q F) x k (T*Q^(p+k)):=by
    apply (((Jet.const (x:=x) (y:=(1:ℝ)) (by simp:‖(1:ℝ)‖≤1)).sub
      (hd x)).add (Jet.sum F (fun i _↦hb Q hQ i x))).enlarge
    unfold T
    rw [add_mul,pow_add]
    exact add_le_add (le_mul_of_one_le_right (by linarith)
      (Z16 (one_le_pow₀ hQ) (one_le_pow₀ hQ)))
      ((Z1 hF (by positivity)).trans (by ring_nf; exact le_rfl))
  simpa only [one_mul,mul_one,mul_pow,← pow_mul,← Z14] using
    hb' (Z16 ht (one_le_pow₀ hQ)) (P:=1) le_rfl
      (fun y↦by simpa only [one_mul] using total_ge η χ Q hQ he y) h
end
end Mesh
namespace Mesh
open Evolution
noncomputable section
variable {n d:ℕ} (b:Module.Basis (Fin d) ℝ (Series n))
    (η:Mask 1 2) (χ:Mask 5 6)
def tile (Q:ℝ) (F:Finset Point) (j : ↥F × Fin d) (x:Point) :=
  χ.f x*(total η χ Q F x)⁻¹ *
    (hat η Q j.1 x* eval (x-j.1.val) (b j.2))
lemma tile_bound (p k:ℕ) {M:ℝ} (hm:1≤ M) :
    ∃ L:ℝ,1≤ L∧∀ Q:ℝ,1≤ Q→∀ F,Net Q F→(F.card:ℝ)≤ M*Q^p →
      ∀ j x,Jet (tile b η χ Q F j) x k (L*Q^cost p k):=by
  choose D hD hd using fun i↦compact_jet (eval_reg (b i)) (Z28 0 2) k
  let E:=1+∑ i,D i
  have hE:1≤ E:=Z32 (Finset.sum_nonneg fun i _↦by linarith [hD i])
  obtain ⟨A,ha,hb⟩:=hat_jet η k
  obtain ⟨B,hB,hb'⟩:=divisor η χ p k hm
  obtain ⟨C,hc,hc'⟩:=global_jet χ.reg (fun x h↦χ.off x h.le) k
  let L:=2^k*(2^k*C*B)*(2^k*A*E)
  refine ⟨max 1 L,Z24 _ _,?_⟩
  intro Q hQ F he hF j x
  have ht:Jet (fun x↦hat η Q j.1 x* eval (x-j.1.val) (b j.2)) x k (2^k*(A*Q^k)*E):=by
    refine Jet.cut ((eval_reg (b j.2)).comp (contDiff_id.sub Z12))
      (hb Q hQ j.1 x).reg (isClosed_closedBall (x:=j.1.val) (ε:=2)) ?_
      (fun y _↦hb _ hQ _ y) ?_ (by positivity) (by linarith) _
    · intro y hy
      rw [Z17,Z5,not_le] at hy
      apply η.off
      rw [Z36,Real.norm_eq_abs,Z23 (by linarith:0< Q)]
      exact hy.le.trans (Z22 (Z8 _) hQ)
    · intro y hy
      refine (slide (v:=j.1.val) (f:=fun z↦eval z (b j.2)) y
        (hd j.2 _ (mem_closedBall_zero_iff.mpr (by rwa [Z17,Z5] at hy)))).enlarge ?_
      exact (Finset.single_le_sum (s:=Finset.univ) (f:=D)
        (fun i _↦by linarith [hD i]) (Finset.mem_univ j.2)).trans
        (Z41 Z21)
  apply (((hc' x).smul (hb' Q hQ F he hF x)).smul ht).enlarge
  refine le_trans ?_ (Z1 (Z26 1 L) (by positivity))
  rw [show cost p k=(p+k)*k+k by unfold cost; ring,pow_add]
  unfold L
  apply le_of_eq
  ring
def entry (F:Finset Point) (f:Point→ℝ) (j : ↥F × Fin d) :=
  b.equivFunL (coeff n f j.1.val) j.2
lemma tile_error {Q B:ℝ} {F:Finset Point} (hQ:1≤ Q) (h:Net Q F)
    {f:Point→ℝ} (hf:∀ x,Jet f x (n+1) B) (hs:∀ x,5<‖x‖→ f x=0)
    (x:Point) :
    |f x-∑ j,entry b F f j* tile b η χ Q F j x| ≤ B*(2/Q)^(n+1):=by
  have hp:=(hf x).nonneg
  have hq:0< Q:=by linarith
  let c:=χ.f x
  have hc:c*f x= f x:=by
    rcases le_or_gt ‖x‖ 5 with hl|hl
    · rw [show c=1 from χ.on _ hl,one_mul]
    · rw [hs _ hl,mul_zero]
  let T:=total η χ Q F x
  have ht:0< T:=lt_of_lt_of_le one_pos (total_ge η χ Q hQ h x)
  let e (g:Point):=eval (x-g) (coeff n f g)
  let w (g:Point):=hat η Q g x
  have ts:T=(1-c)+∑ i : ↥F,w i:=by rw [Finset.sum_coe_sort]; rfl
  have ei (g : ↥F) :
      ∑ i:Fin d,entry b F f (g,i)* tile b η χ Q F (g,i) x =
        (c*T⁻¹*w g)* e g:=by
    have el:e g=∑ i,b.repr (coeff n f g) i* eval (x-g.val) (b i):=by
      have hv:=congrArg (eval (x-g.val)) (b.sum_repr (coeff n f g))
      simpa only [map_sum,map_smul,smul_eq_mul,e] using hv.symm
    rw [el,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [entry,Module.Basis.equivFunL_apply,tile,c,T,w]
    ring
  have eq:(f x-∑ j,entry b F f j* tile b η χ Q F j x)*T =
      c*∑ i : ↥F,w i*(f x-e i):=by
    rw [Fintype.sum_prod_type]
    simp only [ei,Z14 c,← Finset.mul_sum,mul_sub,Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    have ha:f x*T= c*((∑ i : ↥F,w i)*f x):=by
      rw [ts,mul_add,mul_one_sub,← Z14,mul_comm (f x) c,hc,
        sub_self,zero_add]
      rw [mul_right_comm,hc]
    rw [sub_mul,ha]
    field_simp
    rw [← Finset.sum_div,← mul_div_assoc,mul_div_cancel_left₀ _ ht.ne']
  apply le_of_mul_le_mul_right _ ht
  rw [← Z23 ht,← abs_mul,eq,Z23 ht,abs_mul,Z20 (χ.good x).1]
  refine (Z19 (abs_nonneg _) (χ.good x).2).trans ?_
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _≤∑ i : ↥F,w i*(B*(2/Q)^(n+1)):=by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul,Z20 (show 0≤ w i from (η.good _).1)]
      by_cases hi:w i=0
      · simp [hi]
      have hw:‖x-i.val‖≤2/Q:=by
        rw [le_div_iff₀ hq,mul_comm]
        by_contra! hl
        exact hi (η.off _ (by rw [Z36,Real.norm_eq_abs,Z23 hq]; exact hl.le))
      apply Z0 _ (η.good _).1
      have hu:=taylor hf i (x-i.val)
      rw [add_sub_cancel] at hu
      exact hu.trans (Z0 (Z39 (Z8 _) hw _) hp)
    _≤ _:=by
      rw [← Finset.sum_mul,mul_comm,ts]
      exact Z0 (Z41
        (sub_nonneg.mpr (χ.good _).2)) (by positivity)
end
end Mesh
namespace Mesh
open Evolution
noncomputable section
def blend {d:ℕ} (φ:Fin d→ Point→ℝ) (a:Fin d→ℝ) (x:Point) :=
  ∑ i,a i*φ i x
structure Grid (n p:ℕ) (C:ℝ) (A:ℕ→ℝ) (Q:ℝ)
    {d:ℕ} (φ:Fin d→ Point→ℝ):Prop where
  size:(d:ℝ)≤ C*Q^p
  off:∀ i x,6≤‖x‖→φ i x=0
  jet:∀ k i x,Jet (φ i) x k (A k*Q^cost p k)
  approx:∀ {B:ℝ} {f:Point→ℝ},(∀ x,Jet f x (n+1) B) →
    (∀ x,5<‖x‖→ f x=0)→∃ a,(∀ i,|a i| ≤ C*B) ∧
      ∀ x,|f x- blend φ a x| ≤ B*(2/Q)^(n+1)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/mo-423746.lean#L1111-L1121 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/statements/mo-423746.lean
section TaylorJets
variable {P:Type*} [Z2 P] [Z7 ℝ P]
private theorem multilinear_finiteDimensional [Z30 ℝ P] (i:ℕ) :
    Z30 ℝ (P [×i]→L[ℝ] ℝ):=by
  let b:=Module.finBasis ℝ P
  let L:(P [×i]→L[ℝ] ℝ) →ₗ[ℝ] ((Fin i→ Fin (Module.finrank ℝ P))→ℝ) :=
    { toFun:=fun c v↦c (fun j↦b (v j))
      map_add':=by intro c d; rfl
      map_smul':=by intro a c; rfl }
  apply FiniteDimensional.of_injective L
  intro c d h
  exact ContinuousMultilinearMap.toMultilinearMap_injective (Module.Basis.ext_multilinear
    (fun _↦b) (fun v↦congrFun h v))
end TaylorJets
lemma grids:∃ p:ℕ,∀ n:ℕ,∃ (C:ℝ) (A:ℕ→ℝ),1≤ C∧(∀ k,1≤ A k) ∧
    ∀ Q:ℝ,1≤ Q→∃ (d:ℕ) (φ:Fin d→ Point→ℝ),Grid n p C A Q φ:=by
  obtain ⟨M,p,hM,hm⟩:=exists_net (Z13 (0:Point) 6) isBounded_closedBall
  obtain ⟨η⟩:=mask_exists (by norm_num:(1:ℝ)<2)
  obtain ⟨χ⟩:=mask_exists (by norm_num:(5:ℝ)<6)
  refine ⟨p,fun n ↦ ?_⟩
  have:Module.Finite ℝ (Series n):=Module.Finite.pi
    (h:=fun i↦multilinear_finiteDimensional (P:=Point) i.val)
  let d:=Module.finrank ℝ (Series n)
  let b:Module.Basis (Fin d) ℝ (Series n):=Module.finBasis ℝ _
  choose A hA ha using fun k↦tile_bound b η χ p k (Z24 1 M)
  let T:=b.equivFunL.toContinuousLinearMap
  let C:=max 1 (max (M*d) ‖T‖)
  refine ⟨C,A,Z24 _ _,hA,?_⟩
  intro Q hQ
  obtain ⟨F,hF,hx⟩:=hm Q⁻¹ (by positivity) (inv_le_one_of_one_le₀ hQ)
  rw [inv_pow,div_inv_eq_mul] at hF
  have h:Net Q F:=by
    intro x hs
    obtain ⟨g,hg,hg'⟩:=hx x (mem_closedBall_zero_iff.mpr hs)
    exact ⟨g,hg,(Z0 hg' (by positivity:0≤ Q)).trans
      (mul_inv_cancel₀ (by positivity:Q≠0)).le⟩
  let u:=Fintype.equivFin (↥F × Fin d)
  refine ⟨_,fun i↦tile b η χ Q F (u.symm i),?_,?_,?_,?_⟩
  · simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.cast_mul]
    have hc:M*d≤ C:=(Z24 _ _).trans (Z26 _ _)
    rw [mul_comm M] at hc
    rw [mul_comm]
    exact (Z0 hF (by positivity)).trans
      (by rw [← Z14]; gcongr)
  · intro i x hx
    simp only [tile,χ.off x hx,zero_mul]
  · exact fun k i x↦ha k Q hQ F h
      (hF.trans (Z1 (Z26 _ _) (by positivity))) _ x
  · intro B f hf hs
    refine ⟨entry b F f∘ u.symm,?_,?_⟩
    · intro i
      let j:=u.symm i
      have he:‖coeff n f j.1.val‖≤ B :=
        (pi_norm_le_iff_of_nonneg (hf 0).nonneg).mpr fun k↦(hf _).bound k k.isLt.le
      have hc:‖T‖≤ C:=(Z26 _ _).trans (Z26 _ _)
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (T (coeff n f j.1.val)) j.2).trans
        ((T.le_opNorm _).trans (mul_le_mul hc he (Z8 _)
          ((Z8 T).trans hc)))
    · intro x
      simp only [blend,Function.comp_apply]
      rw [Fintype.sum_equiv u.symm _ (fun j↦entry b F f j* tile b η χ Q F j x)
        (fun _↦rfl)]
      exact tile_error b η χ hQ h hf hs x
end
end Mesh
namespace Mesh
open Evolution
noncomputable section
variable {d n p:ℕ} {φ:Fin d→ Point→ℝ} {a:Fin d→ℝ}
  {f:Point→ℝ} {B C Q:ℝ} {A:ℕ→ℝ}
lemma blend_jet {x:Point} (h:∀ j,Jet (φ j) x n C) (ha:∀ j,|a j| ≤ B) :
    Jet (blend φ a) x n (d*(B*C)):=by
  have h':=Jet.sum (F:=fun j↦a j•φ j) Finset.univ
    (fun j _↦((h j).const_smul (a j)).enlarge
      (Z1 (ha j) (h j).nonneg))
  simp only [Finset.card_univ,Fintype.card_fin,Pi.smul_apply,smul_eq_mul] at h'
  exact h'
lemma error {t:ℝ} (ht:0< t) (ht':t≤1) (hb:0≤ B)
    (hf:∀ x,Jet f x (n+1) B) (he:∀ x,|f x| ≤ B*t^(n+1)) :
    ∀ x,Jet f x n (Interp.price (n+1)*B*t):=by
  intro x
  refine ⟨(hf x).reg,fun i hi ↦ ?_⟩
  have hu:=Interp.estimate (p:=x) (f:=f) ht.le
    (by positivity:0≤ B*t^(n+1)) (hi.trans (Nat.le_succ _))
    (fun y _↦((hf y).reg.of_le (smooth_order _)).contDiffAt)
    (fun y _↦he y) (fun y _↦(Z0
      ((hf y).bound _ le_rfl) (pow_nonneg ht.le _)).trans (mul_comm ..).le)
  apply le_of_mul_le_mul_left _ (pow_pos ht n)
  refine (Z1 (pow_le_pow_of_le_one ht.le ht' hi)
    (Z8 _)).trans (hu.trans ?_)
  rw [pow_succ]
  apply le_of_eq
  ring
def load (p m:ℕ):=p+cost p (m+1)
def deg (p m:ℕ):=(load p m+1)*(m+1)
def fee (p m:ℕ) (C:ℝ) (A:ℕ→ℝ) :=
  max (1+C ^ 2* A (m+1)) (2^(deg p m+1))
lemma Grid.predict {m:ℕ} (g:Grid (deg p m) p C A Q φ)
    (hc:1≤ C) (ha:∀ k,1≤ A k) (hq:1≤ Q)
    (hf:∀ x,Jet f x (deg p m+1) B) (hs:∀ x,5<‖x‖→ f x=0) :
    ∃ a,(∀ i,|a i| ≤ C*B) ∧
      ∀ x,Jet (f-blend φ a) x m (Interp.price (m+1)*fee p m C A*B/Q):=by
  obtain ⟨a,h₁,h₂⟩:=g.approx hf hs
  refine ⟨a,h₁,?_⟩
  have hb:=(hf 0).nonneg
  have hA:=ha (m+1)
  have hF:0≤ fee p m C A:=by unfold fee; positivity
  let t:=Q⁻¹^(load p m+1)
  have ht:0< t:=by unfold t; positivity
  have ht':t≤1:=pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hq)
  let Z:=fee p m C A*B*Q^(load p m)
  have he:Interp.price (m+1)*fee p m C A*B/Q= Interp.price (m+1)*Z*t:=by
    unfold Z t
    rw [pow_succ,inv_pow]
    have:0< Q:=by linarith
    field_simp
  rw [he]
  apply error ht ht' (by unfold Z; positivity)
  · intro x
    have hl:m+1≤ deg p m+1:=by unfold deg; nlinarith
    have hh:Jet f x (m+1) B :=
      ⟨(hf x).reg,fun i hi↦(hf x).bound i (hi.trans hl)⟩
    apply (hh.sub (blend_jet (fun j↦g.jet (m+1) j x) h₁)).enlarge
    calc
      _≤ B*Q^(load p m)+ C*Q^p*(C*B*(A (m+1)*Q^(cost p (m+1)))):=by
        exact add_le_add (le_mul_of_one_le_right hb (one_le_pow₀ hq))
          (Z1 g.size (by positivity))
      _=(1+C ^ 2* A (m+1))*B*Q^(load p m):=by unfold load; rw [pow_add]; ring
      _≤ Z:=by
        exact Z1 (Z1
          (Z24 _ _) hb) (by positivity)
  · intro x
    rw [Pi.sub_apply]
    refine (h₂ x).trans ?_
    unfold Z t
    rw [← pow_mul,← deg,div_pow,← mul_div_assoc,inv_pow,← div_eq_mul_inv]
    apply le_trans _ (Z1
      (Z1 (Z1 (Z26 _ _)
        hb) (by positivity)) (by positivity))
    rw [pow_succ]
    have:0< Q:=by linarith
    field_simp
    exact le_trans (Z0 (pow_le_pow_right₀ hq (Nat.le_succ _)) hb)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq))
end
end Mesh
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
variable {ι:Type} {D h H:ℝ} {m n:ℕ} {S:ι→ Strip D h} {x:Cn 2}
lemma Family.flick (b:Family m S) (a:Flash) (hn:n≤16*m) :
    ∃ A≥(1:ℝ),∀ i H,0< H→ H≤1/4→∀ W,
      Flicker (S i) a H W→∀ x,Jet W x n (A*(H⁻¹)^n):=by
  have e:Budget n (fun i↦(S i).index) :=
    ((key_budget b.flows.1 b.flows.2 (fun i↦(S i).fixed)
      (a:=fun _↦0) (fun _↦by norm_num)).reduce hn).post splitC.contDiff
  obtain ⟨A,ha,hA⟩:=e 5 (by norm_num)
  obtain ⟨B,hb,hB⟩:=compact_jet a.regular (Z28 0 1) n
  obtain ⟨C,hc,hC⟩:=compact_jet (a.smooth.comp (contDiff_apply ℝ ℂ 0 :
    Z4 ℝ ∞ fun q:Cn 2↦q 0)) (Z28 0 5) n
  let L:=2^n*C*(n.factorial*B*(A+1)^n)
  refine ⟨max 1 L,Z24 _ _,?_⟩
  intro i H hH hH' W hw x
  by_cases hf:W =ᶠ[𝓝 x] 0
  · exact (Jet.const (y:=(0:ℝ)) (by simp; positivity :
      ‖(0:ℝ)‖≤ max 1 L*(H⁻¹)^n)).congr hf.symm hw.reg
  have hx:=(hw.support hH hH' hf).1
  obtain ⟨N,p,s,hp,rfl⟩:=hw
  obtain ⟨-,j,hj⟩:=probe_support (S i) a hH p s x hf
  let g:=H⁻¹•((S i).index- fun _↦p j)
  have hu:g x∈ Z13 0 1:=by
    rw [Z15]
    simp only [g,Pi.smul_apply,Pi.sub_apply,Z36,Real.norm_eq_abs,abs_inv,
      Z23 hH,← Z5,← div_eq_inv_mul]
    exact (div_le_one hH).mpr hj
  have hg:=((hA i x hx).sub (Jet.const ((hp.loc j).trans (by norm_num :
    (1:ℝ)/4≤1)))).const_smul H⁻¹
  rw [Z23 (inv_pos.mpr hH)] at hg
  have ht:=((hB _ hu).comp (f:=g) hg (Z16
    ((one_le_inv₀ hH).mpr (by linarith)) (by linarith))).const_smul (s j)
  have he:=(hC _ (mem_closedBall_zero_iff.mpr hx)).smul ht
  refine (he.enlarge ?_).congr ?_ ((S i).probe_reg _ _ _ _)
  · apply le_trans _ (Z1 (Z26 _ _) (by positivity))
    rw [mul_pow]
    calc
      _≤2^n*C*(1*(n.factorial*B*((H⁻¹)^n*(A+1)^n))):=by gcongr; exact hp.unit _
      _= _:=by unfold L; ring
  · filter_upwards [((S i).index_reg.continuous.dist continuous_const).continuousAt.eventually
      (gt_mem_nhds (show dist ((S i).index x) (p j)<2*H by linarith))] with y hy
    rw [Strip.probe,hp.alone a hH j _ hy]
    rfl
def basePay (m:ℕ) (H:ℝ) (q:Cn 2):=skin q^2+ shade m (H/2) q
lemma base_floor (hm:0< m) (hH:0< H) (hH':H≤1) (x:Cn 2) :
    (H/2)^(16*m)≤ basePay m H x:=by
  unfold basePay shade
  by_cases e:shape (8*m) x≤ H/2
  · rw [Real.smoothTransition.zero_of_nonpos (by
      linarith [(inv_mul_le_iff₀ (by positivity:0< H/2)).mpr
        (show shape (8*m) x≤ H/2*1 by linarith)])]
    linarith [sq_nonneg (skin x),pow_le_one₀ (by positivity:0≤ H/2) (by linarith) (n:=16*m)]
  · have le:=(Z39 (show 0≤ H/2 by positivity) (not_le.mp e).le (8*m)).trans
      (shape_le (by omega:0<8*m) x).2.2.1
    rw [show 16*m=8*m*2 by omega,pow_mul]
    exact (Z39 (by positivity) le 2).trans (Z32
      (sub_nonneg.mpr (Real.smoothTransition.le_one _)))
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
variable {ι:Type} {D h H:ℝ} {m n l:ℕ} {S:ι→ Strip D h} {x:Cn 2}
lemma shade_bound (m n:ℕ) (hm:0< m) :
    ∃ A≥(1:ℝ),∀ H:ℝ,0< H→ H≤1→∀ x,‖x‖≤5 →
      Jet (shade m H) x n (A*(H⁻¹)^n):=by
  let g:=fun z:ℝ↦1-Real.smoothTransition (z-1)
  have hg:Z4 ℝ ∞ g:=contDiff_const.sub ((Real.smoothTransition.contDiff
    (n := ⊤)).comp (contDiff_id.sub Z12))
  obtain ⟨A,ha,hA⟩:=compact_jet (shape_reg (8*m)) (Z28 0 5) n
  obtain ⟨B,hb,hB⟩:=compact_jet hg (isCompact_Icc (a:=(0:ℝ)) (b:=2)) n
  let C:ℝ:=n.factorial*B*A^n
  refine ⟨max 1 C,Z24 _ _,fun H hH hl x hx ↦ ?_⟩
  by_cases hs:2*H< shape (8*m) x
  · exact (Jet.const (y:=(0:ℝ)) (by simp; positivity :
      ‖(0:ℝ)‖≤ max 1 C*(H⁻¹)^n)).congr (shade_off hH hs).symm (shade_reg _ _)
  have he:0≤ shape (8*m) x:=(shape_le (by omega) x).1
  have hi:H⁻¹*shape (8*m) x≤2 :=
    (inv_mul_le_iff₀ hH).mpr (by linarith)
  have hu:=(hA _ (mem_closedBall_zero_iff.mpr hx)).const_smul H⁻¹
  rw [Z23 (inv_pos.mpr hH)] at hu
  have hv:=(hB _ ⟨Z31 (by positivity) he,hi⟩).comp (f:=H⁻¹• shape (8*m))
    hu (Z16 ((one_le_inv₀ hH).mpr hl) ha)
  refine hv.enlarge (le_trans ?_ (Z1 (Z26 1 C)
    (by positivity:0≤(H⁻¹)^n)))
  unfold C
  rw [mul_pow]
  exact le_of_eq (by ring)
def rate (h:ℝ) (m:ℕ) (H:ℝ) (x:Cn 2) :=
  (h^2)⁻¹*((1-shade m H x)*(basePay m H x)⁻¹)
lemma rate_eq (hh:0< h) (hH:0< H) (x:Cn 2) (hm:0< m) :
    h^2* skin x^2* rate h m H x=1-shade m H x:=by
  unfold rate
  by_cases e:shape (8*m) x≤ H
  · simp [shade,Real.smoothTransition.zero_of_nonpos
      (show H⁻¹* shape (8*m) x-1≤0 by
        linarith [(inv_mul_le_iff₀ hH).mpr (show shape (8*m) x≤ H*1 by linarith)])]
  · have h₀:basePay m H x= skin x^2:=by
      have h':=(shade_off (m:=m) (q:=x) (H:=H/2) (by positivity)
        (by linarith:2*(H/2)<shape (8*m) x)).self_of_nhds
      change shade m (H/2) x=0 at h'
      rw [basePay,h',add_zero]
    have h₁:0< skin x:=lt_of_lt_of_le (pow_pos (by linarith) _)
      (shape_le (show 0<8*m by omega) x).2.2.1
    rw [h₀]
    field_simp
def rateCost (m n:ℕ):=n+16*m+(16*m+n)*n
lemma rate_bound (hm:0< m) (h:ℝ) (n:ℕ) :
    ∃ A≥(1:ℝ),∀ H:ℝ,0< H→ H≤1→∀ x,‖x‖≤5 →
      Jet (rate h m H) x n (A*(H⁻¹)^(rateCost m n)):=by
  obtain ⟨A,ha,hA⟩:=shade_bound m n hm
  obtain ⟨B,hb,hB⟩:=compact_jet (skin_reg.pow 2) (Z28 0 5) n
  obtain ⟨C,hc,hC⟩:=positive_inv (X:=Cn 2) n
  let Y:=B+A*2^n
  let L:ℝ := |(h^2)⁻¹| *(2^n*(1+A)*(C*2^(16*m)*(2^(16*m)*Y)^n))
  refine ⟨max 1 L,Z24 _ _,fun H hH hl x hx ↦ ?_⟩
  have hl':=(one_le_inv₀ hH).mpr hl
  have hY:1≤ Y:=hb.trans (Z32 (by positivity))
  have hd:Jet (basePay m H) x n (Y*(H⁻¹)^n):=by
    have hd:=(hB _ (mem_closedBall_zero_iff.mpr hx)).add
      (hA (H/2) (by positivity) (by linarith) x hx)
    refine hd.enlarge ?_
    rw [show (H/2)⁻¹=2*H⁻¹ by ring,mul_pow]
    unfold Y
    rw [add_mul,Z14 A]
    gcongr
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl')
  let P:ℝ:=(2*H⁻¹)^(16*m)
  have hh:=hC (P:=P) (Z16 hY (one_le_pow₀ hl'))
    (one_le_pow₀ (Z16 (by norm_num) hl')) (fun y↦by
      have hd:=base_floor hm hH hl y
      unfold P
      rw [show 2*H⁻¹=(H/2)⁻¹ by ring,inv_pow,← div_eq_inv_mul]
      exact (one_le_div (by positivity)).mpr hd) hd
  have hu:Jet ((fun _↦(1:ℝ))-shade m H) x n ((1+A)*(H⁻¹)^n):=by
    apply ((Jet.const (by simp:‖(1:ℝ)‖≤1)).sub (hA H hH hl x hx)).enlarge
    rw [add_mul,one_mul]
    exact Z43 (one_le_pow₀ hl') _
  have hv:=(hu.smul hh).const_smul (h^2)⁻¹
  refine hv.enlarge (le_trans ?_ (Z1 (Z26 1 L)
    (by positivity:0≤(H⁻¹)^(rateCost m n))))
  unfold L P rateCost
  simp only [mul_pow,pow_add,pow_mul]
  exact le_of_eq (by ring)
def costed (t:Strip D h) (W:Cn 2→ℝ) (m:ℕ) (H:ℝ) :=
  rate h m H• raw (levi t.u) W
lemma wave_costed (t:Strip D h) (W:Cn 2→ℝ)
    (hm:0< m) (hh:0< h) (hH:0< H) (x:Cn 2) :
    wave h (costed t W m H) x=(1-shade m H x)*raw (levi t.u) W x:=by
  change _*(rate h m H x* raw (levi t.u) W x)= _
  rw [← Z14,rate_eq hh hH _ hm]
lemma Flicker.zero {t:Strip D h} {a:Flash} {W:Cn 2→ℝ}
    (hw:Flicker t a H W) (hH:0< H) (hl:H≤1/4) (hx:5<‖x‖) :
    costed t W m H x=0:=by
  have hf:W =ᶠ[𝓝 x] 0:=by_contra (fun h↦hx.not_ge (hw.support hH hl h).1)
  have hz:levi W x=0:=by
    ext i j
    simp [levi,((hf.fderiv (𝕜:=ℝ)).fderiv (𝕜:=ℝ)).self_of_nhds]
  simp [costed,raw,hz,mixed]
def tariff (m n:ℕ):=rateCost m n+(n+2)
lemma Family.tariff_bound (b:Family l S) (hm:0< m) (a:Flash)
    (hn:n+2≤16*l) {B:ℝ} (hb:1≤ B) :
    ∃ C≥(1:ℝ),∀ i H,0< H→ H≤1/4 →
      (∀ x,‖x‖≤5→ Jet (S i).u x (n+2) B) →
      ∀ W,Flicker (S i) a H W→∀ x,Jet (costed (S i) W m H) x n (C*(H⁻¹)^tariff m n):=by
  obtain ⟨A,ha,hA⟩:=b.flick a hn
  obtain ⟨C,hc,hC⟩:=rate_bound hm h n
  obtain ⟨L,hl,hL⟩:=raw_jet n
  let M:=2^n*C*(L*B*A)
  refine ⟨max 1 M,Z24 _ _,fun i H hH ht hu W hw x ↦ ?_⟩
  have aux (y) (hy:‖y‖≤5) :
      Jet (costed (S i) W m H) y n (max 1 M*(H⁻¹)^tariff m n):=by
    have hh:=hL (by positivity) (by positivity) (hu y hy) (hA i H hH ht W hw y)
    refine ((hC H hH (by linarith) y hy).smul hh).enlarge (le_trans ?_
      (Z1 (Z26 1 M)
        (by positivity:0≤(H⁻¹)^tariff m n)))
    unfold M tariff
    rw [pow_add]
    exact le_of_eq (by ring)
  rcases le_or_gt ‖x‖ 5 with h|h
  · exact aux x h
  refine (Jet.const (y:=(0:ℝ)) (by simp; positivity :
    ‖(0:ℝ)‖≤ max 1 M*(H⁻¹)^tariff m n)).congr ?_ (aux 0 (by simp)).reg
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with y hy
  exact (hw.zero hH ht hy).symm
end
end Circuit
namespace Mesh
open Evolution
noncomputable section
def cube (d M:ℕ):=Fintype.piFinset fun _:Fin d↦Finset.Icc (-(M:ℤ)) M
lemma in_cube {d M:ℕ} {x:Fin d→ℤ} :
    x∈ cube d M↔∀ i,|(x i:ℝ)| ≤ M:=by
  rw [cube,Fintype.mem_piFinset]
  refine forall_congr' fun i ↦ ?_
  rw [Finset.mem_Icc,abs_le]
  norm_cast
lemma cube_card (d M:ℕ):(cube d M).card=(2*M+1)^d:=by
  have e:(Finset.Icc (-(M:ℤ)) M).card=2*M+1:=by rw [Int.card_Icc]; omega
  simp [cube,Fintype.card_piFinset,e]
lemma cube_bound {M d T:ℕ} (ht:T*d≤ M) :
    (cube d (M+T)).card≤3*(cube d M).card:=by
  rw [cube_card,cube_card]
  have he:(T:ℝ)*d≤ M:=by exact_mod_cast ht
  have hi:(0:ℝ)<2*M+1:=by positivity
  let a:=2*(T:ℝ)/(2*M+1)
  have hv:(d:ℝ)*a≤1:=by
    unfold a
    rw [← mul_div_assoc,Z44 hi]
    nlinarith
  have e:(2*((M:ℝ)+T)+1)^d≤3*(2*(M:ℝ)+1)^d:=calc
    _=((a+1)*(2*(M:ℝ)+1))^d:=by
      unfold a
      rw [add_mul,div_mul_cancel₀ _ hi.ne']
      ring
    _≤(Real.exp a*(2*(M:ℝ)+1))^d:=by
      have:0≤ a:=by unfold a; positivity
      gcongr
      exact Real.add_one_le_exp _
    _≤ _:=by
      rw [mul_pow,←Real.exp_nat_mul]
      exact Z1 ((Real.exp_le_exp.mpr hv).trans
        (by linarith [Real.exp_one_lt_d9])) (by positivity)
  exact_mod_cast e
lemma cubes (d:ℕ) {B ε:ℝ} (hb:0≤ B) (he:0<ε) (he':ε≤1) :
    ∃ s t:Finset (Fin d→ℤ),s.Nonempty∧ t.card≤3*s.card ∧
      (∀ x∈ s,∀ i,|ε*(x i:ℝ)| ≤ d*(B+2)) ∧
      ∀ a:Fin d→ℝ,(∀ i,|a i| ≤ B)→∃ b:Fin d→ℤ,
        (∀ x∈ s,x+b∈ t)∧∀ i,|a i-ε*(b i:ℝ)| ≤ ε:=by
  let T := ⌈B/ε+1⌉₊
  let M:=T*d
  refine ⟨cube d M,cube d (M+T),⟨0,in_cube.mpr (by simp)⟩,
    cube_bound le_rfl,?_,fun a ha ↦ ?_⟩
  · intro x hx i
    rw [abs_mul,Z23 he]
    have ht:(T:ℝ)*ε≤ B+2:=by
      have h:=Z1 (Nat.ceil_lt_add_one
        (by positivity:0≤ B/ε+1)).le he.le
      rw [add_mul,add_mul,div_mul_cancel₀ _ he.ne'] at h
      change (T:ℝ)*ε≤ _ at h
      linarith
    refine (Z0 (in_cube.mp hx i) he.le).trans ?_
    unfold M
    rw [Nat.cast_mul,←Z14,mul_comm ε,mul_comm]
    gcongr
  · let b:Fin d→ℤ:=fun i↦round (a i/ε)
    have h i : |a i-ε*(b i:ℝ)| ≤ ε:=by
      have hh:=abs_sub_round (a i/ε)
      rw [show a i-ε*(b i:ℝ)=(a i/ε-b i)*ε by field_simp,abs_mul,Z23 he]
      exact Z19 he.le (hh.trans (by norm_num))
    refine ⟨b,fun x hx↦in_cube.mpr fun i ↦ ?_,h⟩
    have h₁ : |(b i:ℝ)| ≤ B/ε+1:=by
      rw [← div_self he.ne']
      rw [←add_div,le_div_iff₀ he,mul_comm,←show |ε*(b i:ℝ)| = ε * |(b i:ℝ)| by rw [abs_mul,Z23 he]]
      linarith [h i,ha i,abs_sub_abs_le_abs_sub (a i) (ε*b i),
        abs_sub_abs_le_abs_sub (ε*b i) (a i),abs_sub_comm (a i) (ε*b i)]
    rw [Pi.add_apply,Int.cast_add,Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (in_cube.mp hx i) (h₁.trans (Nat.le_ceil _)))
end
end Mesh
namespace Mesh
open Evolution
noncomputable section
structure Page (m k n:ℕ) (B τ L:ℝ) where
  d:ℕ
  s:Finset (Fin d→ℤ)
  t:Finset (Fin d→ℤ)
  ink:(Fin d→ℤ)→ Point→ℝ
  live:s.Nonempty
  count:t.card≤3*s.card
  add:∀ x y,ink (x+y)= ink x+ ink y
  off:∀ x q,6≤‖q‖→ ink x q=0
  stop:∀ x∈ s,∀ q,Jet (ink x) q k L
  draw:∀ f:Point→ℝ,(∀ q,Jet f q n B)→(∀ x,5<‖x‖→ f x=0) →
    ∃ b,(∀ x∈ s,x+b∈ t)∧∀ q,Jet (f-ink b) q m τ
variable {p m k d:ℕ} {C Q B τ:ℝ} {A:ℕ→ℝ} {φ:Fin d→ Point→ℝ}
def paper (p k:ℕ) (C Q B:ℝ) (A:ℕ→ℝ) :=
  C*Q^p*(C*Q^p*(C*B+2)*(A k*Q^(cost p k)))
lemma Grid.page (g:Grid (deg p m) p C A Q φ)
    (hc:1≤ C) (ha:∀ k,1≤ A k) (hq:1≤ Q) (hb:0≤ B) (ht:0<τ)
    (he:Interp.price (m+1)*fee p m C A*B/Q≤τ/2) (k:ℕ) :
    Nonempty (Page m k (deg p m+1) B τ (paper p k C Q B A)):=by
  let M:=A m*Q^cost p m
  have hm:0≤ M:=by unfold M; have:=ha m; positivity
  let ε:=min 1 (τ/2/(1+d*M))
  have hp:0<ε:=by unfold ε; positivity
  obtain ⟨s,t,hs,hd,hf,hg⟩:=cubes d (show 0≤ C*B by positivity) hp (min_le_left _ _)
  let ink:=fun y:Fin d→ℤ↦blend φ (fun j↦ε*y j)
  refine ⟨⟨d,s,t,ink,hs,hd,?_,?_,?_,?_⟩⟩
  · intro x y
    ext q
    simp [ink,blend,mul_add,add_mul,Finset.sum_add_distrib]
  · intro x q h
    simp [ink,blend,fun i↦g.off i q h]
  · intro x h q
    refine (blend_jet (fun j↦g.jet k j q) (a:=fun j↦ε*x j) (hf x h)).enlarge ?_
    unfold paper
    have:=ha k
    have:=g.size
    gcongr
  · intro f h h'
    obtain ⟨a,ha',ha''⟩:=g.predict hc ha hq h h'
    obtain ⟨b,hb',hb''⟩:=hg a ha'
    refine ⟨b,hb',fun q ↦ ?_⟩
    have hi:f-ink b= f-blend φ a+ blend φ (fun j↦a j-ε*b j):=by
      ext
      simp only [ink,blend,Pi.add_apply,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
      ring
    rw [hi]
    refine ((ha'' q).add (blend_jet (a:=fun j↦a j-ε*b j)
      (fun j↦g.jet m j q) hb'')).enlarge ?_
    have hu:=(le_div_iff₀ (show 0<1+d*M by positivity)).mp
      (show ε≤τ/2/(1+d*M) from min_le_right _ _)
    change _+ d*(ε*M)≤τ
    linarith
end
end Mesh
namespace Mesh
open Evolution
noncomputable section
def Ready (p m:ℕ):=∀ (k b:ℕ) (B:ℝ),1≤ B →
  ∃ E:ℕ,2≤ E∧∀ᶠ H:ℝ in 𝓝[>] 0,
    Nonempty (Page m k (deg p m+1) (B*(H⁻¹)^b) (H^2) ((H⁻¹)^E))
lemma ready (m:ℕ):∃ p,Ready p m:=by
  obtain ⟨p,hp⟩:=grids
  obtain ⟨C,A,hc,ha,hg⟩:=hp (deg p m)
  refine ⟨p,fun k b B hb ↦ ?_⟩
  let Z:=max 1 (2*Interp.price (m+1)*fee p m C A*B)
  let e:=(b+2)*p
  let f:=(b+2)*cost p k
  let L:=C*Z^p*(C*Z^p*(C*B+2)*(A k*Z^cost p k))
  have hz:1≤ Z:=Z24 _ _
  have hl:=ha k
  refine ⟨e+(e+b+f)+2,by omega,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),tendsto_inv_nhdsGT_zero.eventually
    (Z27 L)] with H hH h₀ hL
  change 0< H at hH
  have hi:1≤ H⁻¹:=(one_le_inv₀ hH).mpr (le_of_lt h₀)
  let Q:=Z*(H⁻¹)^(b+2)
  have hq:1≤ Q:=Z16 hz (one_le_pow₀ hi)
  obtain ⟨d,φ,g⟩:=hg Q hq
  have he:Interp.price (m+1)*fee p m C A*(B*(H⁻¹)^b)/Q≤ H^2/2:=by
    rw [Z44 (by linarith:0< Q)]
    unfold Q
    rw [pow_add,inv_pow H 2]
    have h:=Z1 (Z26 1
      (2*Interp.price (m+1)*fee p m C A*B)) (by positivity:0≤(H⁻¹)^b)
    rw [show H^2/2*(Z*((H⁻¹)^b*(H^2)⁻¹))= Z*(H⁻¹)^b/2 by field_simp]
    unfold Z
    linarith
  obtain ⟨x⟩:=g.page hc ha hq (by positivity) (by positivity) he k
  refine ⟨{ x with stop:=fun i h q↦(x.stop i h q).enlarge ?_ }⟩
  calc
    paper p k C Q (B*(H⁻¹)^b) A
      ≤ C*Q^p*(C*Q^p*((C*B+2)*(H⁻¹)^b)*(A k*Q^cost p k)):=by
        apply Z0 _ (by positivity)
        apply Z1 _ (by positivity)
        apply Z0 _ (by positivity)
        rw [add_mul,Z14 C]
        exact Z42 (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hi)) _
    _=(H⁻¹)^(e+(e+b+f))*L:=by
      unfold Q L e f
      simp only [mul_pow,pow_add,pow_mul]
      ring
    _≤ _:=by
      rw [pow_add _ _ 2]
      exact Z0 (hL.trans (le_self_pow₀ hi (by decide:(2:ℕ)≠0))) (by positivity)
end
end Mesh
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
variable {D h H C r:ℝ} {m:ℕ} {t:Strip D h} {a:Flash}
  {X Y W:Cn 2→ℝ}
structure Clash (t:Strip D h) (m:ℕ) (H r C:ℝ) (X Y:Cn 2→ℝ) where
  V:Cn 2→ℝ
  F:Cn 2→ℝ
  avg:Z4 ℝ ∞ V
  smooth:Z4 ℝ ∞ F
  bd:∀ z,‖z‖=7 → |F z| ≤ 1
  shield:Shield (levi V) (D/2)
  eq:∀ z,‖z‖≤7→ Jet (raw (levi V) F-wave h (X-Y)) z m (H/4)
  near:∀ z,‖z‖≤7→ Jet (V-t.u) z (high m) C ∧ |(V-t.u) z| ≤ C*(r^(m+2))^4
  top:∀ z,‖z‖≤7→ Jet F z (high m) (C/(r^(m+2))^16)
def Clash.flip (b:Clash t m H r C X Y):Clash t m H r C Y X where
  V:=b.V
  F := -b.F
  avg:=b.avg
  smooth:=b.smooth.neg
  bd:=by simpa using b.bd
  shield:=b.shield
  eq z hz:=by
    have h₁:=raw_sub (levi b.V) (Z12 (c:=(0:ℝ))) b.smooth
    have h₂:raw (levi b.V) (-b.F) = -raw (levi b.V) b.F:=by
      change raw (levi b.V) (0-b.F)= raw (levi b.V) 0- _ at h₁
      rw [zero_sub,show raw (levi b.V) 0=0 by
        ext z
        simp [raw,show levi 0 z=0 by ext; simp [levi],mixed],zero_sub] at h₁
      exact h₁
    rw [h₂,show wave h (Y-X) = -wave h (X-Y) by ext; simp [wave]; ring,neg_sub_neg,← neg_sub]
    exact (b.eq z hz).neg
  near:=b.near
  top z hz:=(b.top z hz).neg
lemma wave_jet (h:ℝ) (m:ℕ):∃ A:ℝ,1≤ A∧∀ {Z:Cn 2→ℝ} {x B},
    ‖x‖≤7→ Jet Z x m B→ Jet (wave h Z) x m (A*B):=by
  obtain ⟨A,ha,hh⟩:=compact_jet ((Z12 (c:=h^2)).mul (skin_reg.pow 2))
    (Z28 0 7) m
  exact ⟨2^m*A,Z16 (one_le_pow₀ (by norm_num)) ha,
    fun hx hz↦(hh _ (mem_closedBall_zero_iff.mpr hx)).smul hz⟩
lemma Clash.close (b:Clash t m H r C X Y) (hm:0< m) (hh:0< h)
    (hp:0< H) (hs:H≤1/4) (hu:Z4 ℝ ∞ t.u) (hw:Flicker t a H W)
    (hy:∀ z,‖z‖≤7→ Jet (wave h (costed t W m H-(X-Y))) z m (H/4))
    (hj:∀ z,Jet W z (m+2) (1/r^(m+2))):Close t a b.V b.F W m H C r:=by
  refine ⟨hp,hs,hu,b.avg,b.smooth,hw,b.bd,b.shield,fun z hz ↦ ?_,b.near,b.top,fun z _↦hj z⟩
  rw [show miss (levi b.V) t.u b.F W m H=(raw (levi b.V) b.F-wave h (X-Y)) -
      wave h (costed t W m H-(X-Y)) by
    ext x
    rw [miss,← wave_costed t W hm hh hp]
    simp only [Pi.sub_apply,wave]
    ring]
  exact ((b.eq z hz).sub (hy z hz)).enlarge (by linarith)
def bits {N:ℕ} (w:Fin N→ Bool) (j:Fin N):ℝ:=if w j then 1 else 0
lemma contrast {N:ℕ} {i j:Fin N→ Bool} (e:i≠ j) (n:ℕ) :
    (∃ k,(-1:ℝ)^n*(bits j k-bits i k)=1)∨(∃ k,(-1:ℝ)^n*(bits i k-bits j k)=1):=by
  obtain ⟨k,hk⟩:=Function.ne_iff.mp e
  have h:(-1:ℝ)^n=1∨(-1:ℝ)^n = -1:=by
    rcases Nat.even_or_odd n with h|h <;> simp [h.neg_one_pow]
  suffices (-1:ℝ)^n*(bits j k-bits i k)=1∨(-1:ℝ)^n*(bits i k-bits j k)=1 from
    this.imp (fun h↦⟨k,h⟩) (fun h↦⟨k,h⟩)
  unfold bits
  cases hi:i k <;> cases hj:j k <;> rcases h with h|h <;> simp_all
lemma probe_minus {N:ℕ} (p:Fin N→ Plane) (c d:Fin N→ℝ) :
    t.probe a H p (c-d)= t.probe a H p c- t.probe a H p d:=by
  ext x
  simp [Strip.probe,signal,sub_mul,Finset.sum_sub_distrib,mul_sub]
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Mesh
variable {D h ρ C K:ℝ} {ι:Type} {m n l:ℕ} {S:ι→ Strip D h}
lemma Family.cut (b:Family l S) (hle:m≤ l) (hm:2≤ m):Family m S :=
  ⟨hm,b.field.reduce (by omega),b.weight.reduce (by omega),b.inv.reduce (by omega)⟩
def SplitPage (t:Strip D h) (m N:ℕ) (H r C:ℝ) {k n:ℕ} {B τ L:ℝ}
    (P:Page m k n B τ L) :=
  ∃ d:Fin (2^N)→ Fin P.d→ℤ,(∀ x∈ P.s,∀ i,x+d i∈ P.t) ∧
    ∀ x y,Clash t m H r C (P.ink x) (P.ink y)→∀ i j,i≠ j→ x+d i≠ y+d j
lemma Family.separate (b:Family l S) (a:Flash) (K:ℝ) (hh:0< h)
    (hρ:0<ρ) (hρ':(1+h/8)*ρ≤1/4) (hc:1≤ C) (hm:2≤ m)
    (ht:2^orders h≤ m) (hle:m≤ l) (hn:n+2≤16*l) :
    ∃ B≥(1:ℝ),∀ᶠ H in 𝓝[>] (0:ℝ),∀ {k:ℕ} {L r:ℝ}
      (P:Page m k n (B*(H⁻¹)^tariff m n) (H^2) L),0< r→ r≤ H^2 →
      ∀ N:ℕ,0< N→8*N*((orders h+2+1:ℝ)*H)≤ h*ρ →
      ∀ i,Clear (S i)→(∃ c u v,Kinetic (S i).fly (215/100) h K c u v) →
        (∀ x,‖x‖≤5→ Jet (S i).u x (n+2) C)→ SplitPage (S i) m N H r C P:=by
  classical
  have bm:=b.cut hle hm
  obtain ⟨J,hJ,hj⟩:=bm.change_symbol a hc
  obtain ⟨A,hA,ha⟩:=b.flick a (n:=m+2) (by omega)
  obtain ⟨B,hB,hb⟩:=b.tariff_bound (show 0< m by omega) a hn hc
  obtain ⟨U,hU,hu⟩:=wave_jet h m
  refine ⟨B,hB,?_⟩
  filter_upwards [bm.block hh hρ hρ' ht a K,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num:(0:ℝ)<1/4)),
    tendsto_inv_nhdsGT_zero.eventually (Z27 (max J (max A (8*U))))]
    with H hr hH hs hx
  change 0< H at hH
  change H<1/4 at hs
  rw [← one_div,le_div_iff₀ hH] at hx
  have h₁:=(Z1 (Z24 _ _) hH.le).trans hx
  have h₂:=(Z1
    ((Z24 _ _).trans (Z26 _ _)) hH.le).trans hx
  have h₃:=(Z1
    ((Z26 _ _).trans (Z26 _ _)) hH.le).trans hx
  intro k L r P hr₀ hr₁ N hN hsize i hi hkin hi'
  obtain ⟨j,hj',hj₁⟩:=hr i hi hkin
  obtain ⟨c,u,v,hk⟩:=hkin
  obtain ⟨p,hp⟩:=hk.pair.left.rack hρ (hρ'.trans (by norm_num:(1:ℝ)/4≤215/100))
    (orders h+2) hN (by push_cast; exact hsize)
  have hu':=(hi' 0 (by simp)).reg
  have pin (s:Fin N→ℝ) (hs:∀ j,|s j| ≤ 1):Pins H p s:=by
    refine ⟨fun j↦(hp.sites j).upper.trans hρ',hs,fun i j hij ↦ ?_⟩
    refine le_trans ?_ (hp.apart i j hij)
    push_cast
    gcongr
    linarith [(Nat.cast_nonneg (α:=ℝ) (orders h))]
  let W (x:Fin N→ Bool):=(S i).probe a H p (bits x)
  have flick (x):Flicker (S i) a H (W x) :=
    ⟨_,p,bits x,pin _ (fun q↦by unfold bits; split <;> norm_num),rfl⟩
  choose d hd hd' using fun x↦P.draw (costed (S i) (W x) m H) (hb i H hH hs.le hi' (W x) (flick x))
    (fun _ h↦(flick x).zero hH hs.le h)
  have contra (x y) (hx:Clash (S i) m H r C (P.ink x) (P.ink y)) (w z:Fin N→ Bool)
      (hw:x+d w= y+d z) (hh':∃ b,(-1:ℝ)^j*(bits z b-bits w b)=1):False:=by
    obtain ⟨j₀,h₀⟩:=hh'
    have ha':Flicker (S i) a H (W z-W w):=by
      refine ⟨_,p,bits z-bits w,pin _ ?_,(probe_minus _ _ _).symm⟩
      intro q
      simp only [Pi.sub_apply,bits]
      split <;> split <;> norm_num
    have hr₂:r≤1:=by nlinarith
    have hr₃:=pow_le_of_le_one hr₀.le hr₂ (show m+2≠0 by omega)
    refine hj₁ (p j₀) hx.F (W z-W w) ⟨_,p,bits z-bits w,j₀,
      ⟨hp.sites,fun i k e↦le_trans ?_ (hp.apart i k e)⟩,rfl,h₀,(probe_minus _ _ _).symm⟩
      (hj i _ _ _ H r (hx.close (by omega) hh hH hs.le hu' ha' ?_ ?_)
        hr₀ hr₂ (by nlinarith [Z0 (hr₃.trans hr₁) (by linarith:0≤ J),Z1 h₁ hH.le]))
    · push_cast
      gcongr
      exact_mod_cast (by omega:j≤ orders h+2)
    · intro q hq
      have he:=congrArg P.ink hw
      rw [P.add,P.add] at he
      have h₄:costed (S i) (W z-W w) m H-(P.ink x- P.ink y) =
          costed (S i) (W z) m H- P.ink (d z)-(costed (S i) (W w) m H- P.ink (d w)):=by
        have h₅:P.ink x-P.ink y= P.ink (d z)-P.ink (d w):=by
          rw [sub_eq_sub_iff_add_eq_add]; rwa [add_comm (P.ink (d z))]
        rw [h₅,costed,costed,costed,raw_sub _ (flick z).reg (flick w).reg,smul_sub]
        abel
      rw [h₄]
      exact (hu hq ((hd' z q).sub (hd' w q))).enlarge (by nlinarith [Z1 h₃ hH.le])
    · intro q
      apply (ha i H hH hs.le _ ha' q).enlarge
      rw [inv_pow,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      calc
        _≤ A*(H^2)^(m+2):=by gcongr
        _=(A*H^(m+2))*H^(m+2):=by rw [←pow_mul,mul_comm 2,pow_mul,sq]; ring
        _≤ _:=Z19 (by positivity)
          ((Z0 (pow_le_of_le_one hH.le (by linarith)
            (by omega:m+2≠0)) (by linarith:0≤ A)).trans h₂)
  let e:=(Fintype.equivFinOfCardEq (by simp :
    Fintype.card (Fin N→ Bool)=2^N)).symm
  refine ⟨d∘ e,fun x hx j↦hd _ x hx,fun x y hxy I J hij eq ↦ ?_⟩
  rcases contrast (e.injective.ne hij) j with h|h
  · exact contra x y hxy _ _ eq h
  · exact contra y x hxy.flip _ _ eq.symm h
end
end Circuit
namespace Mesh
open Evolution
noncomputable section
def rim (Z:Set Point) (R:ℝ):={x | ∃ z∈ Z,z∉ interior Z∧ dist x z≤ R}
lemma grow {Z:Set Point} {R R':ℝ} (h:R≤ R') :
    rim Z R⊆ rim Z R' :=
  fun _ ⟨z,hz,hi,hx⟩↦⟨z,hz,hi,hx.trans h⟩
structure Ring (Z K:Set Point) (N L:ℕ) (r δ R:ℝ) where
  S:ℕ→ Set Point
  μ:ℕ→ℝ
  pos:0< r
  lim:r≤1
  all:∀ l≤ L,S l⊆ K
  mono:∀ l,S (l+1)⊆ S l
  mu:∀ l,0<μ l
  half:∀ l,μ l/2≤μ (l+1)
  edge:∀ z∈ Z,z∉ interior Z→ z∈ S L
  value:μ L=2*(N+1:ℝ)*(1/2)^L
  shell:∀ a b:Point→ℝ,(∀ x∈ rim Z R,δ≤ a x∧ a x= b x) →
    ShellData S μ L r N a b
lemma rings {Z K:Set Point} {δ R:ℝ} (N u:ℕ) (hδ:0<δ) (hR:0< R)
    (hK:rim Z R⊆ K) :
    ∃ r₀:ℝ,0< r₀∧∀ t:ℕ,0< t →
      Nonempty (Ring Z K N (u*t) (r₀/t) δ R):=by
  let T:=4*((N:ℝ)+1)/δ
  let A:=1+T*(N+1)
  have ht:0< T:=by unfold T; positivity
  have ha:1≤ A:=Z32 (by positivity)
  let b:=min 1 (min (R/(u+1)) (1/4/(T*(N+1)*(A+4))))
  have hb:0< b:=by unfold b; positivity
  refine ⟨b/(2*(1024*A)^2),by positivity,fun t ht₀ ↦ ?_⟩
  have ht₁:1≤(t:ℝ):=by exact_mod_cast ht₀
  have hbt:b/t≤ b:=div_le_self hb.le ht₁
  let L:=u*t
  let s:=Real.sqrt (b/t)
  have hs:0< s:=by unfold s; positivity
  have he:s^2= b/t:=Real.sq_sqrt (by positivity)
  have hr:b/(2*(1024*A)^2)/t≤ s^2:=by
    rw [he]
    exact div_le_div_of_nonneg_right (div_le_self hb.le
      (by nlinarith [one_le_pow₀ (show 1≤1024*A by linarith) (n:=2)])) (by positivity)
  have sub (l:ℕ):rim Z ((↑(L-l):ℝ)*s^2)⊆ rim Z R:=by
    apply grow
    rw [he]
    calc
      _≤ L*(b/t):=Z1 (by exact_mod_cast Nat.sub_le L l) (by positivity)
      _= u*b:=by unfold L; rw [Nat.cast_mul]; field_simp
      _≤ R:=by
        have hi:=(le_div_iff₀ (by positivity:0<(u:ℝ)+1)).mp
          (show b≤ R/(u+1) by unfold b; exact (min_le_right _ _).trans (min_le_left _ _))
        linarith
  refine ⟨⟨fun l↦rim Z ((↑(L-l):ℝ)*s^2),fun l↦2*(N+1:ℝ)*(1/2)^l,
    by positivity,hr.trans (he.le.trans (hbt.trans (min_le_left _ _))),
    fun l _↦(sub l).trans hK,fun l↦grow (by gcongr; omega),
    fun _↦by positivity,fun l↦le_of_eq (by rw [pow_succ]; ring),
    fun z hz hi↦⟨z,hz,hi,by simp [L]⟩,rfl,?_⟩⟩
  intro a d had
  refine ⟨by simp,s,T,δ,A,hs,hδ,ht,ha,div_mul_cancel₀ _ hδ.ne',
    Z41 Z21,?_,hr,?_,?_⟩
  · have hi:=(le_div_iff₀ (by positivity:0< T*(N+1)*(A+4))).mp
      ((he.le.trans hbt).trans ((min_le_right _ _).trans (min_le_right _ _) :
        b≤1/4/(T*(N+1)*(A+4))))
    linarith
  · rw [div_pow s,show s^4=(s^2)^2 by ring,he]
    field_simp
    norm_num
  · intro l hl p hp
    obtain ⟨z,hz,hi,hp⟩:=hp
    have incl:Z13 p (s^2)⊆ rim Z ((↑(L-l):ℝ)*s^2):=by
      intro x hx
      refine ⟨z,hz,hi,(dist_triangle x p z).trans ?_⟩
      rw [show L-l=L-(l+1)+1 by unfold L; omega,Nat.cast_add,Nat.cast_one]
      linarith [mem_closedBall.mp hx]
    exact ⟨incl,fun x hx↦had x (sub l (incl (ball_subset_closedBall hx)))⟩
end
end Mesh
namespace Mesh
open Evolution
noncomputable section
variable {d:ℕ}
def width (L:ℕ) (C r:ℝ) (p:ℕ):=4*(L*⌈C/r^p⌉₊)+2
lemma width_count {L p:ℕ} {C r:ℝ} {s t:Finset (Fin d→ℤ)} (hs:s.Nonempty)
    (hc:t.card≤3*s.card) :
    16^(L*⌈C/r^p⌉₊)*t.card< s.card*2^width L C r p:=by
  let k:=L*⌈C/r^p⌉₊
  rw [width,pow_add,pow_mul 2 4]
  calc
    _≤16^k*(3*s.card):=Nat.mul_le_mul_left _ hc
    _= s.card*16^k*3:=by ring
    _< s.card*16^k*4:=Nat.mul_lt_mul_of_pos_left (by decide)
      (Nat.mul_pos (Finset.card_pos.mpr hs) (by positivity))
    _= _:=by rw [Z14]; rfl
lemma width_lim (u p:ℕ) {C r:ℝ} (hc:0≤ C) (hr:0< r) :
    Z11 (fun t:ℕ↦(width (u*t) C (r/t) p:ℝ)*(1/2)^t) atTop (𝓝 0):=by
  let A:ℝ:=4*u*(C/r^p+1)+2
  have he:=(tendsto_pow_const_mul_const_pow_of_lt_one (p+1)
    (by norm_num:(0:ℝ)≤1/2) (by norm_num)).const_mul A
  rw [mul_zero] at he
  refine squeeze_zero' (Eventually.of_forall (fun _↦by positivity)) ?_ he
  filter_upwards [Z27 (1:ℕ)] with t ht
  have ht':1≤(t:ℝ):=by exact_mod_cast ht
  have hle:(⌈C/(r/t)^p⌉₊:ℝ)≤(C/r^p+1)*t^p:=by
    apply le_trans (Nat.ceil_lt_add_one (by positivity)).le
    rw [div_pow,div_div_eq_mul_div,add_mul,one_mul,mul_comm (C/r^p),←mul_div_assoc,mul_comm ((t:ℝ)^p)]
    exact Z42 (one_le_pow₀ ht') _
  rw [← Z14]
  refine Z1 ?_ (by positivity)
  unfold width A
  push_cast
  calc
    _≤4*(u*t*((C/r^p+1)*t^p))+2:=by gcongr
    _≤ _:=by
      have h:=one_le_pow₀ (n:=p+1) ht'
      rw [pow_succ] at h ⊢
      linarith
end
end Mesh
namespace Mesh
open Evolution
noncomputable section
variable {Z K:Set Point} {N p m k b:ℕ} {C δ R B ε β:ℝ}
def amp (m:ℕ) (r:ℝ):=(r^(m+2))^16
structure Leaf (Z K:Set Point) (N p m k:ℕ) (C δ R:ℝ) where
  d:ℕ
  s:Finset (Fin d→ℤ)
  t:Finset (Fin d→ℤ)
  ink:(Fin d→ℤ)→ Point→ℝ
  H:ℝ
  r:ℝ
  L:ℕ
  J:ℕ
  w:ℝ
  ring:Ring Z K N L w δ R
  live:s.Nonempty
  bound:16^(L*⌈C/w^p⌉₊)*t.card< s.card*J
  pos:0< r
  le:r≤ H
  top:H≤1
  fee:ring.μ L=2*(N+1:ℝ)*H*amp m r
  off:∀ x q,6≤‖q‖→ ink x q=0
  jet:∀ x∈ s,∀ q,Jet (amp m r• ink x) q k ((r^(m+2))^8)
abbrev Rule:=ℝ→ℝ→ℕ→∀ d:ℕ,Finset (Fin d→ℤ)→ Finset (Fin d→ℤ) →
  ((Fin d→ℤ)→ Point→ℝ)→ Prop
def Leaf.good (a:Leaf Z K N p m k C δ R) (P:Rule) :=
  P a.H a.r a.J a.d a.s a.t a.ink
lemma leaves (hc:0≤ C) (hδ:0<δ) (hr:0< R) (hK:rim Z R⊆ K)
    (e:ℕ) (rd:Ready e m) (hb:1≤ B) (hβ:0<β) (he:0<ε)
    (P:Rule) (h:∀ᶠ H:ℝ in 𝓝[>] 0,∀ {L r:ℝ}
      (a:Page m k (deg e m+1) (B*(H⁻¹)^b) (H^2) L),0< r→ r≤ H^2 →
      ∀ j:ℕ,0< j→(j:ℝ)*H≤β→ P H r (2^j) a.d a.s a.t a.ink) :
    ∃ a:Leaf Z K N p m k C δ R,a.H≤ε∧ a.good P:=by
  obtain ⟨E,hE,hp⟩:=rd k b B hb
  let u:=E*((m+2)*16)+1
  obtain ⟨v,hv,hs⟩:=rings N u hδ hr hK
  have hw:=width_lim u p hc hv
  have ht:Z11 (fun j:ℕ↦(1/2:ℝ)^j) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num),Eventually.of_forall fun _↦by simp only [mem_Ioi]; positivity⟩
  obtain ⟨j,hj,hj',⟨a⟩,ha,ha'⟩:=((eventually_gt_atTop (0:ℕ)).and
    ((hw.eventually (ge_mem_nhds hβ)).and (ht.eventually (hp.and
      (h.and (eventually_nhdsWithin_of_eventually_nhds
        (ge_mem_nhds (lt_min he Z25)))))))).exists
  let H:ℝ:=(1/2)^j
  have hH:0< H:=by unfold H; positivity
  have h1:H≤1:=ha'.trans (min_le_right _ _)
  let r:=H^E
  have hr0:0< r:=pow_pos hH _
  have hr2:r≤ H^2:=pow_le_pow_of_le_one hH.le h1 hE
  have hrH:r≤ H:=hr2.trans (pow_le_of_le_one hH.le h1 (by decide))
  obtain ⟨g⟩:=hs j hj
  let l:Leaf Z K N p m k C δ R :=
    ⟨a.d,a.s,a.t,a.ink,H,r,u*j,2^width (u*j) C (v/j) p,v/j,g,a.live,
      width_count a.live a.count,hr0,hrH,h1,by
        rw [g.value,show u*j=j*u by ring,pow_mul]
        unfold amp r u H
        rw [pow_succ,pow_mul _ E,pow_mul _ (m+2)]
        ring,
      a.off,by
        intro x hx q
        apply ((a.stop x hx q).const_smul (amp m r)).enlarge
        change |amp m r| *(H⁻¹)^E≤ _
        rw [inv_pow,Z23 (by unfold amp; positivity),← div_eq_mul_inv]
        apply (Z44 hr0).mpr
        change amp m r≤ _
        rw [amp,←pow_mul r,←pow_mul r]
        exact (pow_le_pow_of_le_one hr0.le (hrH.trans h1)
          (show (m+2)*8+1≤(m+2)*16 by omega)).trans (pow_succ _ _).le⟩
  exact ⟨l,ha'.trans (min_le_left _ _),ha a hr0 hr2 _ (by unfold width; omega) hj'⟩
end
end Mesh
namespace Mesh
open Evolution
noncomputable section
variable {Z K:Set Point} {N p m k:ℕ} {C δ R ε:ℝ}
lemma Leaf.hpos (a:Leaf Z K N p m k C δ R):0< a.H:=a.pos.trans_le a.le
def Leaf.term (a:Leaf Z K N p m k C δ R) (x:a.s):=amp m a.r• a.ink x
lemma Leaf.small (a:Leaf Z K N p m k C δ R) (x:a.s) (q:Point) :
    Jet (a.term x) q k a.H:=by
  apply (a.jet x x.2 q).enlarge
  rw [←pow_mul]
  exact (pow_le_of_le_one a.pos.le (a.le.trans a.top) (by omega)).trans a.le
structure Book (Z K:Set Point) (N p m k:ℕ) (C δ R:ℝ) where
  a:∀ n:ℕ,Leaf Z K N p m (n+k) C δ R
  half:∀ n,2*(a (n+1)).H≤(a n).H
  gap:∀ n,2*(a (n+1)).H≤(a n).H^2*amp m (a n).r
lemma books (he:0<ε) (P:ℕ→ Rule)
    (ex:∀ n:ℕ,∀ e:ℝ,0< e→∃ a:Leaf Z K N p m (n+k) C δ R,
      a.H≤ e∧ a.good (P n)) :
    ∃ b:Book Z K N p m k C δ R,2*(b.a 0).H≤ε∧∀ n,(b.a n).good (P n):=by
  choose pick le good using ex
  let a:∀ n:ℕ,Leaf Z K N p m (n+k) C δ R :=
    Nat.rec (motive:=fun n↦Leaf Z K N p m (n+k) C δ R) (pick 0 (ε/2) (by positivity))
      (fun n l↦pick (n+1) (min l.H (l.H^2*amp m l.r)/2) (by
        have:=l.hpos
        have:=l.pos
        unfold amp
        positivity))
  have step (n:ℕ):2*(a (n+1)).H≤ min (a n).H ((a n).H^2*amp m (a n).r):=by
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num:(0:ℝ)<2)).mp (le (n+1) _ _)
  refine ⟨⟨a,fun n↦(step n).trans (min_le_left _ _),fun n ↦
    (step n).trans (min_le_right _ _)⟩,?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by norm_num:(0:ℝ)<2)).mp (le 0 _ _)
  intro n
  cases n with
  | zero => exact good 0 _ _
  | succ n => exact good (n+1) _ _
variable (b:Book Z K N p m k C δ R)
abbrev Book.Path:=∀ n,↥(b.a n).s
def Book.tail (x:b.Path) (n:ℕ) (q:Point) :=
  ∑' j,(b.a (j+n)).term (x (j+n)) q
lemma Book.geom (j n:ℕ):(b.a (j+n)).H≤(1/2:ℝ)^j*(b.a n).H:=by
  induction j with
  | zero => rw [Nat.zero_add,pow_zero,one_mul]
  | succ j ih =>
    rw [Nat.succ_add,pow_succ]
    linarith [b.half (j+n)]
lemma Book.tail_jet (x:b.Path) (n:ℕ) (q:Point) :
    Jet (b.tail x n) q k (2*(b.a n).H):=by
  let f (j:ℕ):=(b.a (j+n)).term (x (j+n))
  let v (_:ℕ) (j:ℕ):=(1/2:ℝ)^j*(b.a n).H
  have hv (d:ℕ):Summable (v d) :=
    (summable_geometric_of_lt_one (by norm_num:(0:ℝ)≤1/2) (by norm_num)).mul_right _
  have h (j:ℕ) (y:Point):Jet (f j) y (j+n+k) (v 0 j) :=
    ((b.a (j+n)).small (x _) y).enlarge (b.geom _ _)
  have hs (j:ℕ):=(h j q).reg
  have h' (l j:ℕ) (y:Point) (hl:l≤ j+n+k) :
      ‖Z10 ℝ l (f j) y‖≤ v l j:=(h j y).bound l hl
  refine ⟨contDiff_tsum_of_eventually (v:=v) hs (fun d _↦hv d) ?_,?_⟩
  · intro d _
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Z27 d] with j hj y
    exact h' d j y (by omega)
  intro d hd
  have hlt (l:ℕ) (hl:(l:ℕ∞)≤↑k):l≤ k:=by exact_mod_cast hl
  unfold Book.tail
  rw [iteratedFDeriv_tsum_apply (N:=k) (v:=v)
    (fun j↦(hs j).of_le (smooth_order k)) (fun i _↦hv i)
    (fun i j y hi↦h' i j y ((hlt i hi).trans (Nat.le_add_left _ _))) (by exact_mod_cast hd)]
  have he (j:ℕ):=h' d j q (hd.trans (Nat.le_add_left _ _))
  have hsum:=(hv d).of_nonneg_of_le (fun _↦Z8 _) he
  refine (norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_le_tsum he (hv d)).trans ?_)
  unfold v
  rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num
end
end Mesh
namespace Mesh
open Evolution
noncomputable section
variable {Z K:Set Point} {N p m k:ℕ} {C δ R:ℝ}
  (b:Book Z K N p m k C δ R) (x y:b.Path)
def Book.tint:=1+ b.tail x 0
lemma Book.white {q:Point} (hq:6≤‖q‖):b.tint x q=1:=by
  have e (n:ℕ):(b.a n).term (x n) q=0:=by
    rw [Leaf.term,Pi.smul_apply,(b.a n).off _ _ hq,smul_zero]
  simp only [Book.tint,Pi.add_apply,Book.tail,e,tsum_zero,Pi.one_apply,add_zero]
lemma Book.turn (n:ℕ) :
    b.tail x n=(b.a n).term (x n)+ b.tail x (n+1):=by
  ext q
  have e:Summable (fun j:ℕ↦(b.a (j+n)).term (x (j+n)) q) :=
    .of_norm_bounded ((summable_geometric_of_lt_one
      (by norm_num:(0:ℝ)≤1/2) (by norm_num)).mul_right (b.a n).H)
      (fun j↦((b.a (j+n)).small (x _) q).val.trans (b.geom j n))
  unfold Book.tail
  rw [e.tsum_eq_zero_add,Pi.add_apply]
  congr 1
  · rw [Nat.zero_add]
  apply tsum_congr
  intro j
  exact congrArg (fun i↦(b.a i).term (x i) q) (show j+1+n= j+(n+1) by omega)
lemma Book.same (n:ℕ) (h:∀ i< n,x i= y i) :
    b.tint x- b.tint y= b.tail x n- b.tail y n:=by
  induction n with
  | zero => simp [Book.tint]
  | succ n ih =>
    rw [ih (fun i hi↦h i (by omega)),b.turn x n,b.turn y n,h n (by omega)]
    abel
lemma Book.diff (n:ℕ) (h:∀ i< n,x i= y i) (q:Point) :
    |b.tint x q- b.tint y q| ≤ 4*((b.a n).r^(m+2))^8:=by
  have step (w:b.Path) : |b.tail w n q| ≤ 2*((b.a n).r^(m+2))^8:=by
    rw [b.turn w n,Pi.add_apply]
    refine (abs_add_le _ _).trans ?_
    have ha:=((b.a n).jet (w n) (w n).2 q).val
    have hb:=(b.tail_jet w (n+1) q).val
    rw [Real.norm_eq_abs] at ha hb
    have hc:=b.gap n
    have hd:(b.a n).H^2* amp m (b.a n).r≤((b.a n).r^(m+2))^8 :=
      (Z19 (by unfold amp; positivity)
        (pow_le_one₀ (b.a n).hpos.le (b.a n).top)).trans
        (pow_le_pow_of_le_one (pow_nonneg (b.a n).pos.le _)
          (pow_le_one₀ (b.a n).pos.le ((b.a n).le.trans (b.a n).top)) (by decide))
    unfold Leaf.term
    linarith
  rw [← Pi.sub_apply,b.same x y n h,Pi.sub_apply]
  exact (abs_sub _ _).trans (by linarith [step x,step y])
lemma Book.gap_jet (n:ℕ) (h:∀ i< n,x i= y i) (q:Point) :
    Jet ((amp m (b.a n).r)⁻¹•(b.tint x- b.tint y) -
      ((b.a n).ink (x n)-(b.a n).ink (y n))) q k (2*(b.a n).H^2):=by
  have ha:0< amp m (b.a n).r:=by unfold amp; exact pow_pos (pow_pos (b.a n).pos _) _
  rw [b.same x y n h,b.turn x n,b.turn y n,Leaf.term,Leaf.term,
    smul_sub,smul_add,smul_add,inv_smul_smul₀ ha.ne',inv_smul_smul₀ ha.ne',
    show ∀ a b c d:Point→ℝ,a+b-(c+d)-(a-c)= b-d from by intros; abel,←smul_sub]
  apply (((b.tail_jet x (n+1) q).sub (b.tail_jet y (n+1) q)).const_smul _).enlarge
  rw [Z23 (inv_pos.mpr ha),inv_mul_le_iff₀ ha]
  linarith [b.gap n]
end
end Mesh
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Mesh
abbrev Scalar:=Point→ℝ
def Bias (k:ℕ) (ε:ℝ) (c:Scalar) :=
  (∀ x,Jet (c-1) x k ε)∧∀ q,6≤‖q‖→ c q=1
def mid (v w:Scalar):=(1/2:ℝ)•(v+w)
structure Layout (W:Set Coeff) (B:Set Point) (N m k:ℕ) (D h:ℝ) where
  K:Set Point
  Z:Set Point
  T:ℝ
  δ:ℝ
  R:ℝ
  Q:ℝ
  M:ℕ
  compact:IsCompact K
  sub:K⊆ B
  inside:IsCompact Z
  inner:Z⊆ K
  quad_le:∀ z∈ Z,quad z≤ T
  tp:0≤ T
  dp:0<δ
  rp:0< R
  big:1≤ Q
  margin:rim Z R⊆ K
  ord:m≤ k
  dye:Scalar→ Scalar
  pull:Scalar→ Scalar
  valid:∀ c,Bias k (1/2) c→ OMA.Proof87968.Data B N (dye c)
  rim_eq:∀ c d,Bias k (1/2) c→ Bias k (1/2) d →
    ∀ z∈ rim Z R,δ≤ dye c z∧ dye c z= dye d z
  dist:∀ c d ε,Bias k (1/2) c→ Bias k (1/2) d→0<ε→(∀ x,|c x-d x| ≤ ε) →
    ∀ z∈ Z,∀ A∈ W,2 * |dye c z-dye d z| < Q*ε* A.trace.re
  bd:∀ u v μ,(∀ z∈ Z,z∉ interior Z → |v z-u z| ≤ μ) →
    ∀ q,‖q‖=7 → |pull v q-pull u q| ≤ Q*μ
  near:∀ u v μ,(∀ z∈ Z,|v z-u z| ≤ μ) →
    ∀ q,‖q‖≤7 → |pull v q-pull u q| ≤ Q*μ
  jet:∀ n,∃ A:ℝ,1≤ A∧∀ v,InWindow W B K M n v →
    ∀ q,‖q‖≤7→ Jet (pull v) q (high m) A
  avg:∀ n v w,InWindow W B K M n v→ InWindow W B K M n w →
    Shield (levi (mid (pull v) (pull w))) (D/2)
  eq:∀ n c d v w,InWindow W B K M n v→ InWindow W B K M n w →
    Paired Z (dye c) (dye d) v w→∀ α:ℝ,∀ z,‖z‖≤7 →
    raw (levi (mid (pull v) (pull w))) (α•(pull v-pull w)) z= wave h (α•(c-d)) z
lemma boundary_jet {f g:Scalar} {n:ℕ} {A:ℝ} (hf:Z4 ℝ ∞ f)
    (e:∀ x,‖x‖≤7→ f x= g x) (hg:∀ x,‖x‖≤7→ Jet g x n A)
    (x:Point) (hx:‖x‖≤7):Jet f x n A:=by
  refine ⟨hf,fun j hj ↦ ?_⟩
  have hh:EqOn (Z10 ℝ j f) (Z10 ℝ j g) (ball 0 7):=by
    intro z hz
    have h:f =ᶠ[𝓝 z] g:=by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      exact e y (mem_closedBall_zero_iff.mp (ball_subset_closedBall hy))
    exact (h.iteratedFDeriv ℝ j).eq_of_nhds
  have he:=hh.closure (hf.continuous_iteratedFDeriv (smooth_order _))
    ((hg x hx).reg.continuous_iteratedFDeriv (smooth_order _))
  rw [closure_ball _ (by norm_num)] at he
  rw [he (mem_closedBall_zero_iff.mpr hx)]
  exact (hg x hx).bound j hj
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Mesh
variable {W:Set Coeff} {B:Set Point} {N k m p:ℕ} {D h C:ℝ}
  (g:Layout W B N m k D h)
abbrev Layout.Run (p:ℕ) (C:ℝ):=Book g.Z g.K N p m k C g.δ g.R
def Layout.fine (r:ℝ):=g.Q*(4*(r^(m+2))^8)
set_option maxHeartbeats 900000 in
lemma raw_reg {f v:Scalar} (hf:Z4 ℝ ∞ f) (hv:Z4 ℝ ∞ v) :
    Z4 ℝ ∞ (raw (levi f) v):=by
  have h2 {g:Scalar} (e:Z4 ℝ ∞ g) :
      Z4 ℝ ∞ (Z3 ℝ (Z3 ℝ g)) :=
    (e.fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)
  change Z4 ℝ ∞ (product∘ fun q ↦
    (Z3 ℝ (Z3 ℝ f) q,Z3 ℝ (Z3 ℝ v) q))
  exact product_reg.comp ((h2 hf).prodMk (h2 hv))
def Layout.cross (n:ℕ) (A:ℝ) (e:g.Run p C) :=
  ∀ (t:Strip D h) (y z:e.Path) (u v w:Scalar),t.u= g.pull u →
    InWindow W B g.K g.M n u→ InWindow W B g.K g.M n v→ InWindow W B g.K g.M n w →
    (∀ i< n,y i= z i) →
    (∀ a∈(e.a n).ring.S (e.a n).L,|v a-u a| ≤ (e.a n).ring.μ (e.a n).L) →
    (∀ a∈(e.a n).ring.S (e.a n).L,|w a-u a| ≤ (e.a n).ring.μ (e.a n).L) →
    (∀ a∈ g.Z,|v a-u a| ≤ (e.a n).ring.μ (e.a n).L+g.fine (e.a n).r*g.T) →
    (∀ a∈ g.Z,|w a-u a| ≤ (e.a n).ring.μ (e.a n).L+g.fine (e.a n).r*g.T) →
    Paired g.Z (g.dye (e.tint y)) (g.dye (e.tint z)) v w →
    Nonempty (Clash t m (e.a n).H (e.a n).r A ((e.a n).ink (y n)) ((e.a n).ink (z n)))
set_option maxHeartbeats 1500000 in
lemma Layout.force (n:ℕ):∃ E:ℝ,0< E∧∃ A:ℝ,1≤ A ∧
    ∀ A'≥ A,∀ {p C} (e:g.Run p C),(e.a n).H≤ E→ g.cross n A' e:=by
  obtain ⟨J,hj,hf⟩:=g.jet n
  obtain ⟨U,hu,hw⟩:=wave_jet h m
  have hQ:0< g.Q:=lt_of_lt_of_le Z25 g.big
  have hT:=g.tp
  refine ⟨min (1/(8*U)) (1/(4*g.Q*(N+1))),by positivity,
    max (J+J) (1+g.Q*4*g.T*g.Q),le_max_of_le_left (by linarith),?_⟩
  intro A ha p C e he t y z u v w tu eu ev ew hxy sv sw bv bw eq
  let a:=e.a n
  let r:=a.r^(m+2)
  let m₀:=amp m a.r
  let F:=m₀⁻¹•(g.pull v-g.pull w)
  let V:=mid (g.pull v) (g.pull w)
  have hr:0< r:=pow_pos a.pos _
  have h₁:r≤1:=pow_le_one₀ a.pos.le (a.le.trans a.top)
  have hl:0< m₀:=pow_pos hr _
  have h₂:J+J≤ A:=(Z24 _ _).trans ha
  have h₃:1+g.Q*4*g.T*g.Q≤ A:=(Z26 _ _).trans ha
  have hμ:2*(g.Q* a.ring.μ a.L)≤ m₀:=by
    rw [a.fee]
    have ht:=(le_div_iff₀ (show 0<4*g.Q*(N+1) by positivity)).mp
      (he.trans (min_le_right _ _))
    change 2*(g.Q*(2*(N+1:ℝ)*a.H*m₀))≤ m₀
    change a.H* _≤ _ at ht
    linarith [Z1 ht hl.le]
  have b₀:‖(0:Point)‖≤7:=by simp
  have hv:=(hf v ev 0 b₀).reg
  have hb:=(hf w ew 0 b₀).reg
  have vs:Z4 ℝ ∞ V:=(hv.add hb).const_smul (1/2:ℝ)
  have fs:Z4 ℝ ∞ F:=(hv.sub hb).const_smul m₀⁻¹
  refine ⟨⟨V,F,vs,fs,?_,g.avg n v w ev ew,?_,?_,?_⟩⟩
  · intro x hx
    have hv':=g.bd u v _ (fun q h h'↦sv q (a.ring.edge q h h')) x hx
    have hw':=g.bd u w _ (fun q h h'↦sw q (a.ring.edge q h h')) x hx
    rw [show F x= m₀⁻¹*(g.pull v x- g.pull w x) by rfl,abs_mul,
      Z23 (inv_pos.mpr hl),inv_mul_le_iff₀ hl]
    exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp hv').1,(abs_le.mp hv').2,
      (abs_le.mp hw').1,(abs_le.mp hw').2])
  · intro x hx
    apply boundary_jet (g:=wave h (m₀⁻¹•(e.tint y- e.tint z) -
        (a.ink (y n)- a.ink (z n)))) _ _ _ x hx
    · apply (raw_reg vs fs).sub
      have ireg (i:a.s):Z4 ℝ ∞ (a.ink i):=by
        have eq₀:a.ink i= m₀⁻¹• a.term i:=(inv_smul_smul₀ hl.ne' _).symm
        rw [eq₀]; exact (a.small i 0).reg.const_smul m₀⁻¹
      exact (contDiff_const.mul (skin_reg.pow 2)).mul ((ireg (y n)).sub (ireg (z n)))
    · intro q hq
      rw [Pi.sub_apply,g.eq n _ _ _ _ ev ew eq _ q hq]
      simp only [wave,Pi.sub_apply,mul_sub,a]
    intro q hq
    have heq:=e.gap_jet y z n hxy q
    apply (hw hq (Z:=_) (B:=2*a.H^2) ⟨heq.reg,fun j hj↦heq.bound j (hj.trans g.ord)⟩).enlarge
    have ht:=(le_div_iff₀ (show 0<8*U by linarith)).mp (he.trans (min_le_left _ _))
    nlinarith [Z1 ht a.hpos.le]
  · intro x hx
    rw [tu]
    refine ⟨((((hf v ev x hx).add (hf w ew x hx)).const_smul (1/2:ℝ)).sub
      (hf u eu x hx)).enlarge (by norm_num; linarith),?_⟩
    have hM:g.Q*(a.ring.μ a.L+g.fine a.r*g.T)≤ A*r^4:=by
      have h₄:=pow_le_pow_of_le_one hr.le h₁ (by decide:4≤8)
      have h₅:m₀≤ r^4:=pow_le_pow_of_le_one hr.le h₁ (by decide:4≤16)
      change g.Q*(a.ring.μ a.L+ g.Q*(4*r^8)*g.T)≤ _
      linarith [Z1 h₃ (pow_nonneg hr.le 4),
        Z0 h₄ (by positivity:0≤ g.Q*4*g.T*g.Q)]
    have hxv:=abs_le.mp ((g.near u v _ bv x hx).trans hM)
    have hxw:=abs_le.mp ((g.near u w _ bw x hx).trans hM)
    change |1/2*(g.pull v x+g.pull w x)-g.pull u x| ≤ A*r^4
    exact abs_le.mpr (by constructor <;> linarith)
  · intro x hx
    apply (((hf v ev x hx).sub (hf w ew x hx)).const_smul m₀⁻¹).enlarge
    rw [Z23 (inv_pos.mpr hl),inv_mul_eq_div]
    exact div_le_div_of_nonneg_right h₂ hl.le
end
end Circuit
namespace Circuit
open Lift Complex Saddle Evolution
noncomputable section
open Mesh
variable {W:Set Coeff} {B:Set Point} {N k m p l d:ℕ} {D h C:ℝ}
  (g:Layout W B N m k D h)
def Layout.Pool (d l n:ℕ) :=
  ∃ (ι:Type) (S:ι→ Strip D h) (K A:ℝ),Family l S ∧
    ∀ c,Bias k (1/2) c→∀ u,BoundedTrial W B g.K N g.M n (g.dye c) u →
    ∃ i,(S i).u= g.pull u∧ Clear (S i) ∧
      (∃ r v w,Kinetic (S i).fly (215/100) h K r v w) ∧
      ∀ x,‖x‖≤5→ Jet (S i).u x (d+2) A
def Layout.accept (n:ℕ) (A:ℝ):Rule:=fun H r J d s t f ↦
  ∀ c,Bias k (1/2) c→∀ u,BoundedTrial W B g.K N g.M n (g.dye c) u →
    ∃ T:Strip D h,T.u= g.pull u∧∃ b:Fin J→ Fin d→ℤ,
      (∀ x∈ s,∀ i,x+b i∈ t) ∧
      ∀ x y,Clash T m H r A (f x) (f y)→∀ i j,i≠ j→ x+b i≠ y+b j
lemma Layout.prepare (hh:0< h) (hc:0≤ C) (hm:2≤ m)
    (ht:2^orders h≤ m) (hl:m≤ l) (rd:Ready d m) (hd:deg d m+1+2≤16*l)
    (n:ℕ) (a:g.Pool (deg d m+1) l n) :
    ∃ P:Rule,(∀ ε>(0:ℝ),∃ b:Leaf g.Z g.K N p m (n+k) C g.δ g.R,b.H≤ε∧ b.good P) ∧
      ∀ e:g.Run p C,(e.a n).good P→∃ A,g.cross n A e∧(e.a n).good (g.accept n A):=by
  obtain ⟨ι,S,K,I,hs,ha⟩:=a
  obtain ⟨ε,hε,U,hu,hf⟩:=g.force n
  let A:=max U I
  obtain ⟨f⟩:=flash_exists
  let ρ:=1/4/(1+h/8)
  have hp:0<ρ:=by unfold ρ; positivity
  obtain ⟨F,hF,he⟩:=hs.separate f K hh hp (by
    unfold ρ; rw [mul_div_cancel₀ _ (by positivity)]) (hu.trans (Z24 U I))
    hm ht hl hd
  refine ⟨(fun H r J d s t f↦H≤ε∧ g.accept n A H r J d s t f),?_,
    fun e h↦⟨A,hf A (Z24 _ _) e h.1,h.2⟩⟩
  intro η hη
  apply leaves hc g.dp g.rp g.margin d rd (b:=tariff m (deg d m+1)) hF
    (show 0< h*ρ/(8*((orders h:ℝ)+2+1)) by positivity) hη
  filter_upwards [he,eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds hε)]
    with H hs hH L r b hr hr' j hj hβ
  refine ⟨hH,?_⟩
  intro c hb u hu
  obtain ⟨i,hi,cl,hk,hJ⟩:=ha c hb u hu
  refine ⟨S i,hi,hs b hr hr' j hj ?_ i cl hk (fun x hx↦(hJ x hx).enlarge (Z26 _ _))⟩
  linarith [(le_div_iff₀ (show 0<8*((orders h:ℝ)+2+1) by positivity)).mp hβ]
lemma Layout.pulse (hh:0< h) (hm:2≤ m) (ht:2^orders h≤ m)
    (hl:m≤ l) (rd:Ready d m) (hd:deg d m+1+2≤16*l)
    (b:∀ n,g.Pool (deg d m+1) l n):PulseModel W B N:=by
  classical
  refine ⟨g.K,g.M,g.compact,g.sub,g.Z,g.T,g.inside,g.inner,g.quad_le,?_⟩
  intro C p hc
  choose P ex hs using fun n↦g.prepare (p:=p) hh hc hm ht hl rd hd n (b n)
  obtain ⟨e,h₀,he⟩:=books (by norm_num:(0:ℝ)<1/2) P ex
  have reg (x:e.Path):Bias k (1/2) (e.tint x):=by
    refine ⟨fun q ↦ ?_,fun _ h↦e.white x h⟩
    rw [Book.tint,add_sub_cancel_left]
    exact (e.tail_jet x 0 q).enlarge h₀
  refine ⟨fun n↦(e.a n).d,fun n↦(e.a n).s,fun n↦(e.a n).t,
    fun x↦g.dye (e.tint x),fun n↦(e.a n).live,fun x↦g.valid _ (reg x),?_⟩
  intro n
  let a:=e.a n
  have hp:=a.pos
  have hQ:=g.big
  refine ⟨a.L,a.J,a.w,g.fine a.r,a.ring.S,a.ring.μ,a.ring.pos,a.ring.lim,
    a.ring.all,a.ring.mono,a.ring.mu,a.ring.half,a.bound,a.ring.edge,
    by unfold Layout.fine; positivity,?_,?_,?_⟩
  · intro x y h
    exact g.dist _ _ _ (reg x) (reg y) (by positivity)
      (e.diff x y n (fun i hi↦(h i hi).symm))
  · intro x y _
    exact a.ring.shell _ _ (g.rim_eq _ _ (reg y) (reg x))
  intro _ x u hu
  obtain ⟨A,force,h⟩:=hs n e (he n)
  obtain ⟨T,hT,d₀,hd₀,hcut⟩:=h _ (reg x) u hu
  refine ⟨d₀,fun y↦hd₀ y y.2,?_⟩
  intro y z v w hv hw hy hz sv sw bv bw eq
  obtain ⟨cl⟩:=force T y z u v w hT (to_window hu) hv hw
    (fun i hi↦(hy i hi).trans (hz i hi).symm) sv sw bv bw eq
  exact hcut _ _ cl
end
end Circuit
namespace Circuit

open Lift Complex Saddle Evolution

noncomputable section

open Mesh

lemma Bias.jet {k n : ℕ} {c : Scalar} (hc : Bias k (1/2) c) (hn : n ≤ k) (x : Point) :
    Jet c x n 2 := by
  have h : Jet (c-1) x n (1/2) :=
    ⟨(hc.1 x).reg,fun i hi ↦ (hc.1 x).bound i (hi.trans hn)⟩
  simpa only [sub_add_cancel] using!
    (h.add (show Jet (1:Scalar) x n 1 from Jet.const (by simp : ‖(1:ℝ)‖ ≤ 1))).enlarge
      (show (1/2:ℝ)+1 ≤ 2 by norm_num)

lemma Bias.value {k : ℕ} {c : Scalar} (hc : Bias k (1/2) c) (p : Point) :
    c p ∈ Icc (1/2) 2 := by
  have h := (hc.1 p).val
  simp only [Pi.sub_apply,Pi.one_apply,Real.norm_eq_abs,abs_le] at h
  constructor <;> linarith

def Device (D h ε : ℝ) (χ : Scalar) :=
  ∃ K : ℝ, ∀ {k : ℕ} {c u : Scalar}, 2 ≤ k → Bias k (1/2) c → Patch u D 2 ε →
    (∀ q, ‖q‖ < 8 → (levi u q).det = paint D h c q) →
    ∃ t : Strip D h, t.u = u ∧ t.K = direction D χ u ∧ t.c = c ∧ t.d = mainD D χ u ∧
      Clear t ∧ ∃ r v w, Kinetic t.fly (215/100) h K r v w

lemma devices {D : ℝ} (hD : 0 < D) {χ : Scalar} (hc : Screen χ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), Device D h ε χ := by
  obtain ⟨L,hL,hl⟩ := fence_lip
  obtain ⟨η,B,hη,_,_,hb⟩ := holonomy hD.ne' (show 0 < (1/1000:ℝ) by norm_num) (by norm_num)
  let δ := min η (min (1/1000000) (1/10/L))
  have hδ : 0 < δ := by unfold δ; positivity
  have hs : δ ≤ 1/1000000 := (min_le_right _ _).trans (min_le_left _ _)
  have hLδ : L*δ ≤ 1/10 := (le_div_iff₀' (by linarith : 0 < L)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ε,hε,he⟩ := hc.near hD hδ
  obtain ⟨A,hA,ha⟩ := compact_jet (skin_reg.pow 2) (isCompact_closedBall 0 4) 2
  refine ⟨ε,hε,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0 < min (1/10) (δ/(2^2*A*2)) by positivity))] with h hh ht
  change 0 < h at hh
  obtain ⟨ht,hb'⟩ := lt_min_iff.mp ht
  refine ⟨B/h,?_⟩
  intro k c u hk hw hu hd
  have h₁ := he hu (fun p hp ↦ hd p (by linarith)) (fun p _ ↦ paint_eq D h c p)
    (fun p hp ↦ (paint_jet D (hw.jet hk p) (ha p (mem_closedBall_zero_iff.mpr hp.le)) h).enlarge
      (by rw [abs_of_pos hh]; exact ((lt_div_iff₀ (by positivity)).mp hb').le))
  have h₂ := h₁
  have hδη : δ ≤ η := min_le_left _ _
  have hv := flow_exists (h₁.slope 0).reg (hc.compact u D)
  obtain ⟨X,hX⟩ := hv 1 0
  obtain ⟨G,hG⟩ := hv I 0
  obtain ⟨Y,hY⟩ := hv 0 1
  obtain ⟨V,hV⟩ := hv 0 I
  obtain ⟨o,ho,_,hr⟩ := hb (R := 215/100)
    ⟨fun p ↦ (h₂.slope p).enlarge hδη,h₂.conn,h₂.value,h₂.reciprocal,
      fun p hp ↦ (h₂.seed_err p hp).enlarge hδη,fun p hp ↦ (h₂.inv_err p hp).enlarge hδη⟩
    hh ht.le (by norm_num) (by norm_num) hG hY hV
  have heq (p : Point) (hp : ‖p‖ < 8) (hx : |height (p 0)| < 3/2) :
      Connection u p (direction D χ u) (mainD D χ u) (wave h c) := by
    apply hc.conn hu hD hp
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hp),
      paint_off D h c (by linarith [(abs_lt.mp hx).1] : -3/2 < height (p 0))] with q hq hy
    rw [hd q hq,hy]
  let t : Strip D h := ⟨_,X,G,o,0,u,c,_,hD,hh,⟨(h₁.slope 0).reg,hX,hG⟩,
    ho.trans (by norm_num),by norm_num,by norm_num,hw.value,hc.close hu,
    ⟨δ,L,by linarith,fun p ↦ (h₁.slope p).val,hl,hL,by linarith⟩,heq⟩
  refine ⟨t,rfl,rfl,rfl,rfl,⟨ho,fun p ↦ (h₁.slope p).val.trans hs⟩,?_⟩
  have hg (s : ℝ) := (step_reg hG s).differentiable (by simp)
  have hf (b : Bool) : Differentiable ℝ (t.fly b) := by
    exact ((hg _).comp (differentiable_id.add_const o)).sub_const o
  apply kinetic (hf false) (hf true)
  rw [centered_eq (hg _) o,centered_eq (hg _) o] at hr
  simpa [t,Strip.fly,Wedge.spin] using hr
lemma Device.pool {D h ε : ℝ} {χ : Scalar} {W : Set Coeff} {B : Set Point}
    {N m k l d n : ℕ} (b : Device D h ε χ) (hx : Screen χ) (hD : 0 < D)
    (g : Layout W B N m k D h) (hl : 2 ≤ l) (hk : 16*l ≤ k)
    (hg : ∃ A : ℝ, 1 ≤ A ∧ ∀ c, Bias k (1/2) c → ∀ u,
      BoundedTrial W B g.K N g.M n (g.dye c) u →
      Patch (g.pull u) D 2 ε ∧ Patch (g.pull u) D (16*l) A ∧
      (∀ q, ‖q‖ < 8 → (levi (g.pull u) q).det = paint D h c q) ∧
      ∀ q, ‖q‖ ≤ 5 → Jet (g.pull u) q (d+2) A) : g.Pool d l n := by
  obtain ⟨A,hA,ha⟩ := hg
  obtain ⟨L,_,hL⟩ := hx.bounds hD (16*l) hA
  obtain ⟨K,hK⟩ := b
  let J := {t : Strip D h // ∀ p, Jet t.K p (16*l) (L*A) ∧
    Jet t.c p (16*l) 2 ∧ Jet t.d⁻¹ p (16*l) L}
  refine ⟨J,Subtype.val,K,A,⟨hl,Budget.of_global (fun i p ↦ (i.property p).1),
    Budget.of_global (fun i p ↦ (i.property p).2.1),
    Budget.of_global (fun i p ↦ (i.property p).2.2)⟩,?_⟩
  intro c hc u hu
  obtain ⟨hs,hp,he,hj⟩ := ha c hc u hu
  obtain ⟨t,tu,tk,tc,td,ht,hr⟩ := hK (by omega) hc hs he
  have ht' : ∀ p, Jet t.K p (16*l) (L*A) ∧ Jet t.c p (16*l) 2 ∧ Jet t.d⁻¹ p (16*l) L := by
    intro p
    rw [tk,tc,td]
    exact ⟨(hL hp le_rfl p).2.2.2,hc.jet hk p,(hL hp le_rfl p).2.1⟩
  exact ⟨⟨t,ht'⟩,tu,ht,hr,by change ∀ q, ‖q‖ ≤ 5 → Jet t.u q (d+2) A; rwa [tu]⟩

end

end Circuit

namespace Circuit

open Lift Complex Saddle Evolution

noncomputable section

open Mesh

def conjug (P A : Coeff) := P*A*P.conjTranspose

lemma conjug_det {P : Coeff} (hp : P.det = 1) (A : Coeff) : (conjug P A).det = A.det := by
  simp [conjug,Matrix.det_mul,Matrix.det_conjTranspose,hp]

lemma normalize {A : Coeff} (ha : A.PosSemidef) (hn : A ≠ 0) :
    ∃ P : Coeff, P.det = 1 ∧ (conjug P A) 0 1 = 0 ∧
      0 < ((conjug P A) 1 1).re ∧ 0 < A.trace.re := by
  have ht : 0 < A.trace.re := by
    obtain ⟨h₀,h₁⟩ := Complex.nonneg_iff.mp ha.trace_nonneg
    exact lt_of_le_of_ne h₀ (fun he ↦ hn (ha.trace_eq_zero_iff.mp (Complex.ext he.symm h₁.symm)))
  have aux (u : ℂ) (hu : 0 < u.re) : u ≠ 0 := by rintro rfl; exact lt_irrefl _ hu
  by_cases h : 0 < (A 1 1).re
  · refine ⟨!![1,-(A 0 1)/(A 1 1);0,1],?_,?_,?_,ht⟩
    · simp [Matrix.det_fin_two]
    · simp [conjug,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,div_mul_cancel₀ _ (aux _ h)]
    · simpa [conjug,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] using h
  have h' : 0 < (A 0 0).re := by
    rw [Matrix.trace_fin_two,Complex.add_re] at ht
    linarith
  refine ⟨!![(A 1 0)/(A 0 0),-1;1,0],?_,?_,?_,ht⟩
  · simp [Matrix.det_fin_two]
  · simp [conjug,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,div_mul_cancel₀ _ (aux _ h')]
  · simpa [conjug,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] using h'

def region (P : Coeff) (D ε τ : ℝ) : Set Coeff :=
  {A | ‖conjug P A 0 1‖ < ε ∧ |(conjug P A 1 1).re-D| < min (D/2) ε ∧ τ < A.trace.re}

lemma region_open (P : Coeff) (D ε τ : ℝ) : IsOpen (region P D ε τ) := by
  have h (i j : Fin 2) : Continuous fun A ↦ conjug P A i j := by
    simp only [conjug,Matrix.mul_apply,Fin.sum_univ_two]
    fun_prop
  exact (isOpen_lt (h 0 1).norm continuous_const).inter
    ((isOpen_lt ((Complex.continuous_re.comp (h 1 1)).sub continuous_const).abs continuous_const).inter
      (isOpen_lt continuous_const (show Continuous (fun A : Coeff ↦ A.trace.re) by
        simp only [Matrix.trace_fin_two]; fun_prop)))

def frame (P : Coeff) (hp : P.det = 1) : Point ≃L[ℂ] Point :=
  (P.transpose.toLinearEquiv' (P.transpose.invertibleOfIsUnitDet (by simp [hp]))).toContinuousLinearEquiv

lemma frame_single (P : Coeff) (hp : P.det = 1) (j : Fin 2) :
    frame P hp (Pi.single j 1) = P j := by
  change P.transpose.mulVec _ = _
  rw [Matrix.mulVec_single_one]
  rfl

end

end Circuit

namespace Circuit

open Lift Complex Saddle Evolution

noncomputable section

open Mesh

def line (P : Coeff) : Point →L[ℝ] Point :=
  P.transpose.toLin'.toContinuousLinearMap.restrictScalars ℝ

def site (P : Coeff) (b : Point) (r : ℝ) (q : Point) := b + (r • line P) q

lemma site_reg (P : Coeff) (b : Point) (r : ℝ) : ContDiff ℝ ∞ (site P b r) :=
  contDiff_const.add (r • line P).contDiff

lemma site_equiv {P : Coeff} (hp : P.det = 1) (b : Point) {r : ℝ} (hr : 0 < r) :
    ∃ e : Point ≃ₜ Point, ⇑e = site P b r ∧ ContDiff ℝ ∞ (⇑e.symm) := by
  let e := ((frame P hp).toHomeomorph.trans (Homeomorph.smulOfNeZero r hr.ne')).trans
    (Homeomorph.addLeft b)
  refine ⟨e,rfl,?_⟩
  have hv : ContDiff ℝ ∞ (fun x : Point ↦ r⁻¹ • (-b+x)) := by fun_prop
  exact ((frame P hp).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp hv

lemma site_levi {u : Scalar} (hu : ContDiff ℝ ∞ u) (P : Coeff) (hp : P.det = 1) (b : Point)
    {r : ℝ} (hr : 0 < r) (q : Point) :
    levi ((r^2)⁻¹ • (u ∘ site P b r)) q = conjug P (levi u (site P b r q)) := by
  let L := r • line P
  let z := site P b r q
  let f := u ∘ site P b r
  have hf : ContDiff ℝ ∞ f := hu.comp (site_reg _ _ _)
  have hd (y : Point) : HasFDerivAt (site P b r) L y := L.hasFDerivAt.const_add _
  have he : fderiv ℝ f = fun y ↦ (fderiv ℝ u (site P b r y)).comp L := funext fun y ↦
    (((hu.differentiable (by simp)) _).hasFDerivAt.comp y (hd y)).fderiv
  have h₁ := (((hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp))
    _).hasFDerivAt.comp q (hd q)
  have hh (x y : Point) :
      fderiv ℝ (fderiv ℝ ((r^2)⁻¹ • f)) q x y = fderiv ℝ (fderiv ℝ u) z (line P x) (line P y) := by
    rw [show fderiv ℝ ((r^2)⁻¹ • f) = (r^2)⁻¹ • fderiv ℝ f from funext fun t ↦
      fderiv_const_smul ((hf.differentiable (by simp)) t) _,
      fderiv_const_smul (((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) _),he]
    erw [(h₁.clm_comp (hasFDerivAt_const L q)).fderiv]
    simp [L,z]
    field_simp
  have ho (i : Fin 2) : line P (Pi.single i 1) = P i := frame_single P hp i
  have hi (i : Fin 2) : line P (Pi.single i I) = I • P i := by
    rw [← I_smul_single]
    exact (map_smul (frame P hp) I (Pi.single i 1)).trans (congrArg (I • ·) (ho i))
  ext i j
  change form (fderiv ℝ (fderiv ℝ ((r^2)⁻¹ • f)) q) i j = _
  simp only [form,Matrix.of_apply,hh,ho,hi]
  rw [sesq_eq_sum,Finset.sum_comm]
  simp only [conjug,Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul,starRingEnd_apply]
  rfl

end

end Circuit

namespace Circuit

open Lift Complex Saddle Evolution

noncomputable section

open Mesh

lemma site_est {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {u : Point → Y} {A T : ℝ} {b x : Point} {P : Coeff} {r : ℝ} {n : ℕ}
    (hu : Jet u (site P b r x) n A) (hr : ‖r • line P‖ ≤ 1)
    (h₁ : A * ‖r • line P‖ ≤ T) (h₀ : ‖u (site P b r x)‖ ≤ T) :
    Jet (u ∘ site P b r) x n T := by
  let g := fun z ↦ u (b+z)
  have hg : ContDiff ℝ ∞ g := hu.reg.comp (contDiff_const.add contDiff_id)
  refine ⟨hu.reg.comp (site_reg P b r),fun i hi ↦ ?_⟩
  change ‖iteratedFDeriv ℝ i (g ∘ (r • line P)) x‖ ≤ T
  rcases i with _|i
  · simpa [site,g] using h₀
  rw [(r • line P).iteratedFDeriv_comp_right hg _ (i := i+1) (smooth_order _)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,g,iteratedFDeriv_comp_add_left]
  exact (mul_le_mul (hu.bound _ hi) (pow_le_of_le_one (norm_nonneg _) hr (by omega))
    (by positivity) hu.nonneg).trans h₁

lemma site_jet {u : Scalar} {A : ℝ} {b x : Point} {P : Coeff} {r : ℝ} {n : ℕ}
    (hu : Jet u (site P b r x) n A) (hr : ‖r • line P‖ ≤ 1) :
    Jet ((r^2)⁻¹ • (u ∘ site P b r)) x n (|(r^2)⁻¹| * A) :=
  (site_est hu hr (mul_le_of_le_one_right hu.nonneg hr) hu.val).const_smul _

lemma transformed (P : Coeff) (D : ℝ) {A : ℝ} (hA : 1 ≤ A) (n : ℕ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {u : Scalar} {x : Point}, Jet u x (n+2) A →
      Jet (fun p ↦ conjug P (levi u p) 0 1) x n T ∧
      Jet (fun p ↦ (conjug P (levi u p) 1 1).re-D) x n T := by
  have hf (i j : Fin 2) : ContDiff ℝ ∞ fun x ↦ form x i j := by
    simp only [form,Matrix.of_apply]
    have H (a b : Point) : ContDiff ℝ ∞ fun x : Second ↦ x a b :=
      (contDiff_id.clm_apply contDiff_const).clm_apply contDiff_const
    refine ContDiff.div_const (ContDiff.add (Complex.ofRealCLM.contDiff.comp ?_)
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ?_))) _
    · exact (H _ _).add (H _ _)
    · exact (H _ _).sub (H _ _)
  have hc (i j : Fin 2) : ContDiff ℝ ∞ fun x ↦ conjug P (form x) i j := by
    simp only [conjug,Matrix.mul_apply,Fin.sum_univ_two]
    fun_prop
  obtain ⟨B,_,hb⟩ := compact_jet (hc 0 1) (isCompact_closedBall 0 A) n
  obtain ⟨C,_,he⟩ := compact_jet
    ((Complex.reCLM.contDiff.comp (hc 1 1)).sub (contDiff_const (c := D)))
    (isCompact_closedBall 0 A) n
  refine ⟨max 1 (max (n.factorial*B*A^n) (n.factorial*C*A^n)),le_max_left _ _,?_⟩
  intro u x hu
  have h := mem_closedBall_zero_iff.mpr hu.der.der.val
  exact ⟨((hb _ h).comp hu.der.der hA).enlarge ((le_max_left _ _).trans (le_max_right _ _)),
    ((he _ h).comp hu.der.der hA).enlarge ((le_max_right _ _).trans (le_max_right _ _))⟩

end

end Circuit

namespace Circuit

open Lift Complex Saddle Evolution

noncomputable section

open Mesh

structure Box (B : Set Point) (P : Coeff) (T ε : ℝ) where
  b : Point
  r : ℝ
  e : Point ≃ₜ Point
  er : ⇑e = site P b r
  smooth : ContDiff ℝ ∞ (⇑e.symm)
  place : ∀ q, ‖q‖ ≤ 10 → e q ∈ B
  pos : 0 < r
  short : ‖r • line P‖ ≤ 1
  tiny : T*‖r • line P‖ ≤ ε

variable {B : Set Point} {P : Coeff} {T ε : ℝ}

lemma box_exists (hB : IsOpen B) (hn : B.Nonempty) (hp : P.det = 1)
    (hT : 1 ≤ T) (hε : 0 < ε) : Nonempty (Box B P T ε) := by
  obtain ⟨b,hb⟩ := hn
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp hB b hb
  let r := min (min 1 (ε/T)) (δ/11) / (‖line P‖+1)
  have hr : 0 < r := by unfold r; positivity
  have hs : ‖r • line P‖ ≤ min (min 1 (ε/T)) (δ/11) := by
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    refine (mul_le_mul_of_nonneg_left (show ‖line P‖ ≤ ‖line P‖+1 by linarith) hr.le).trans ?_
    exact (div_mul_cancel₀ _ (by positivity : ‖line P‖+1 ≠ 0)).le
  obtain ⟨e,he,h₀⟩ := site_equiv hp b hr
  refine ⟨b,r,e,he,h₀,?_,hr,(le_min_iff.mp (le_min_iff.mp hs).1).1,
    (le_div_iff₀' (by linarith : 0 < T)).mp (le_min_iff.mp (le_min_iff.mp hs).1).2⟩
  intro q hq
  apply hd
  rw [he,site,mem_ball,dist_eq_norm,add_sub_cancel_left]
  exact ((r • line P).le_of_opNorm_le (le_min_iff.mp hs).2 _).trans_lt
    ((mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ δ/11)).trans_lt (by linarith))

namespace Box
variable (g : Box B P T ε)

def disk (a : ℝ) := g.e '' closedBall 0 a

lemma compact (a : ℝ) : IsCompact (g.disk a) := (isCompact_closedBall _ _).image g.e.continuous

lemma sub : g.disk 9 ⊆ B := by
  rintro _ ⟨q,hq,rfl⟩
  exact g.place q ((mem_closedBall_zero_iff.mp hq).trans (by norm_num))

lemma boundary (q : Point) :
    (g.e q ∈ g.disk 7 ∧ g.e q ∉ interior (g.disk 7)) ↔ ‖q‖ = 7 := by
  simp only [disk,← g.e.image_interior,interior_closedBall _ (by norm_num : (7:ℝ) ≠ 0),
    g.e.injective.mem_set_image,mem_closedBall_zero_iff,mem_ball_zero_iff,not_lt]
  exact le_antisymm_iff.symm

lemma room : ∃ R : ℝ, 0 < R ∧ ∀ x ∈ rim (g.disk 7) R, ‖g.e.symm x‖ ∈ Ioo 6 8 := by
  have ht := (g.compact 7).diff (isOpen_interior (s := g.disk 7))
  obtain ⟨R,hR,hr⟩ := ht.exists_cthickening_subset_open
    (isOpen_Ioo.preimage g.e.symm.continuous.norm :
      IsOpen {x | ‖g.e.symm x‖ ∈ Ioo (6:ℝ) 8}) (by
      intro x hx
      obtain ⟨q,rfl⟩ := g.e.surjective x
      change ‖g.e.symm (g.e q)‖ ∈ Ioo (6:ℝ) 8
      rw [g.e.symm_apply_apply,(g.boundary q).mp hx]
      norm_num)
  refine ⟨R,hR,?_⟩
  rintro x ⟨z,hz,hi,hd⟩
  exact hr (mem_cthickening_of_dist_le x z R _ ⟨hz,hi⟩ hd)

lemma extension (hb : IsOpen B) (u : Scalar) :
    ∃ v : Scalar, (ContDiffOn ℝ ∞ u B → ContDiff ℝ ∞ v) ∧ v =ᶠ[𝓝ˢ (g.disk 9)] u := by
  by_cases h : ContDiffOn ℝ ∞ u B
  · obtain ⟨v,hv,he,_⟩ := extend_near (g.compact 9).isClosed hb g.sub h
    exact ⟨v,fun _ ↦ hv,he⟩
  exact ⟨u,fun he ↦ (h he).elim,EventuallyEq.rfl⟩

def extU (hb : IsOpen B) (u : Scalar) := (g.extension hb u).choose
def pull (hb : IsOpen B) (u : Scalar) := (g.r^2)⁻¹ • (g.extU hb u ∘ g.e)

lemma exactU (hb : IsOpen B) (u : Scalar) {q : Point} (hq : ‖q‖ ≤ 9) :
    g.extU hb u =ᶠ[𝓝 (g.e q)] u :=
  (g.extension hb u).choose_spec.2.filter_mono
    (nhds_le_nhdsSet ⟨q,mem_closedBall_zero_iff.mpr hq,rfl⟩)

lemma pull_reg (hb : IsOpen B) {u : Scalar} (hu : ContDiffOn ℝ ∞ u B) :
    ContDiff ℝ ∞ (g.pull hb u) := by
  unfold pull
  rw [g.er]
  exact contDiff_const.smul (((g.extension hb u).choose_spec.1 hu).comp (site_reg _ _ _))

lemma pull_le (hb : IsOpen B) {q : Point} (hq : ‖q‖ ≤ 9) {u v : Scalar} {μ Q : ℝ}
    (hQ : |(g.r^2)⁻¹| ≤ Q) (hw : |v (g.e q)-u (g.e q)| ≤ μ) :
    |g.pull hb v q-g.pull hb u q| ≤ Q*μ := by
  simp only [pull,Pi.smul_apply,Function.comp_apply,smul_eq_mul,
    (g.exactU hb u hq).eq_of_nhds,(g.exactU hb v hq).eq_of_nhds,← mul_sub,abs_mul]
  exact mul_le_mul hQ hw (abs_nonneg _) ((abs_nonneg _).trans hQ)

end Box

end

end Circuit

namespace Circuit

open Lift Complex Saddle Evolution

noncomputable section

open Mesh

lemma lift_bound {g f : Scalar} {x : Point} {N n : ℕ} {A : ℝ}
    (hc : ContDiff ℝ ∞ g) (he : g =ᶠ[𝓝 x] f)
    (hs : ∑ j ∈ Finset.range N, ‖iteratedFDeriv ℝ j f x‖ ≤ A) (hn : n < N) :
    Jet g x n A := by
  refine ⟨hc,fun j hj ↦ ?_⟩
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
  exact (Finset.single_le_sum (f := fun j ↦ ‖iteratedFDeriv ℝ j f x‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (hj.trans_lt hn))).trans hs

variable {P : Coeff} {B : Set Point} {T ε D τ : ℝ}
    {M n N : ℕ} {u : Scalar} (g : Box B P T ε)

lemma Box.levi_ext (hb : IsOpen B) (hp : P.det = 1) (hu : ContDiffOn ℝ ∞ u B) (q : Point) :
    levi (g.pull hb u) q = conjug P (levi (g.extU hb u) (g.e q)) := by
  unfold pull
  rw [g.er]
  exact site_levi ((g.extension hb u).choose_spec.1 hu) P hp _ g.pos _

lemma Box.levi_at (hb : IsOpen B) (hp : P.det = 1) (hu : ContDiffOn ℝ ∞ u B)
    {q : Point} (hq : ‖q‖ ≤ 9) :
    levi (g.pull hb u) q = conjug P (levi u (g.e q)) := by
  rw [g.levi_ext hb hp hu]
  simp only [levi,(g.exactU hb u hq).fderiv.fderiv_eq]

lemma Box.entries (hb : IsOpen B) (hp : P.det = 1) (hu : ContDiffOn ℝ ∞ u B)
    (he : ∀ q, ‖q‖ ≤ 9 → levi u (g.e q) ∈ region P D ε τ)
    {A U : ℝ} (hA : U*‖g.r • line P‖ ≤ A) (heA : ε ≤ A)
    (hj : ∀ x, ‖x‖ ≤ 9 → Jet (fun p ↦ conjug P (levi (g.extU hb u) p) 0 1) (g.e x) n U ∧
      Jet (fun p ↦ (conjug P (levi (g.extU hb u) p) 1 1).re-D) (g.e x) n U) :
    Patch (g.pull hb u) D n A := by
  refine ⟨g.pull_reg hb hu,fun p h ↦ ?_,fun p h ↦ ?_⟩
  · rw [density,g.levi_at hb hp hu h]
    exact ((he p h).2.1.trans_le (min_le_left _ _)).le
  have h₀ := he p h
  have h₁ := hj p h
  have ht := (g.levi_at hb hp hu h).symm.trans (g.levi_ext hb hp hu p)
  unfold region at h₀
  simp only [mem_ofPred_eq,ht] at h₀
  have hd : (density (g.pull hb u) - fun _ ↦ D) =
      (fun z ↦ (conjug P (levi (g.extU hb u) z) 1 1).re-D) ∘ g.e := by
    ext q; simp only [density,Pi.sub_apply,g.levi_ext hb hp hu,Function.comp_apply]
  have hx : cross (g.pull hb u) =
      (fun z ↦ conjug P (levi (g.extU hb u) z) 0 1) ∘ g.e := by
    ext q; simp only [cross,g.levi_ext hb hp hu,Function.comp_apply]
  rw [hd,hx,g.er]
  rw [g.er] at h₁ h₀
  exact ⟨site_est h₁.2 g.short hA (by rw [Real.norm_eq_abs]; exact h₀.2.1.le.trans ((min_le_right _ _).trans heA)),site_est h₁.1 g.short hA (h₀.1.le.trans heA)⟩
lemma Box.pull_jet (hb : IsOpen B) {j : ℕ} (hj : j ≤ M) {W : Set Coeff}
    (hu : InWindow W B (g.disk 9) M n u) {x : Point} (hx : ‖x‖ ≤ 9) :
    Jet (g.pull hb u) x j (|(g.r^2)⁻¹| * n) := by
  have he := lift_bound ((g.extension hb u).choose_spec.1 hu.1) (g.exactU hb u hx)
    (hu.2.2 _ ⟨x,mem_closedBall_zero_iff.mpr hx,rfl⟩) (Nat.lt_succ_of_le hj)
  rw [g.er] at he
  unfold pull
  rw [g.er]
  exact site_jet he g.short

lemma Box.low_patch (hb : IsOpen B) (hp : P.det = 1)
    (ht : ∀ {v : Scalar} {x : Point}, Jet v x (2+2) (max 1 N) →
      Jet (fun p ↦ conjug P (levi v p) 0 1) x 2 T ∧
      Jet (fun p ↦ (conjug P (levi v p) 1 1).re-D) x 2 T)
    {a : Scalar} (hu : Trial (region P D ε τ) B N a u) : Patch (g.pull hb u) D 2 ε := by
  refine g.entries hb hp hu.1 (fun q hq ↦ (hu.2 _ (g.place q (by linarith))).2.2.1)
    g.tiny le_rfl ?_
  intro x hx
  exact ht ((lift_bound ((g.extension hb u).choose_spec.1 hu.1) (g.exactU hb u hx)
    (hu.2 _ (g.place x (by linarith))).2.2.2 (by decide : 2+2 < 9)).enlarge (le_max_right _ _))
lemma Box.high_patch (hb : IsOpen B) (hp : P.det = 1)
    (D τ : ℝ) (j n : ℕ) (hj : j+2 ≤ M) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ v, InWindow (region P D ε τ) B (g.disk 9) M n v →
      Patch (g.pull hb v) D j A := by
  obtain ⟨U,hU,ht⟩ := transformed P D (le_max_left 1 (n:ℝ)) j
  refine ⟨max U ε,hU.trans (le_max_left _ _),?_⟩
  intro v hu
  refine g.entries hb hp hu.1 (fun q hq ↦ (hu.2.1 _ (g.place q (by linarith))).2)
    ((mul_le_of_le_one_right (zero_le_one.trans hU) g.short).trans (le_max_left _ _))
    (le_max_right _ _) ?_
  intro x hx
  exact ht ((lift_bound ((g.extension hb v).choose_spec.1 hu.1) (g.exactU hb v hx)
    (hu.2.2 _ ⟨x,mem_closedBall_zero_iff.mpr hx,rfl⟩) (Nat.lt_succ_of_le hj)).enlarge
      (le_max_right _ _))

end

end Circuit

namespace Circuit

open Lift Complex Saddle Evolution

noncomputable section

open Mesh
variable {P : Coeff} {B : Set Point} {T ε D τ : ℝ} {M n : ℕ} {v w : Scalar}

lemma levy_lin (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (a : ℝ) (x : Point) :
    levi (v + a • w) x = levi v x + a • levi w x :=
  levi_combo isOpen_univ (hv.of_le (by exact_mod_cast smooth_order 2)).contDiffOn
    (hw.of_le (by exact_mod_cast smooth_order 2)).contDiffOn a (mem_univ x)

lemma levy_scale (hv : ContDiff ℝ ∞ v) (a : ℝ) (x : Point) :
    levi (a • v) x = a • levi v x := by
  have h := levy_lin (v := 0) contDiff_const hv a x
  rw [show levi (0:Scalar) x = 0 by ext i j; simp [levi],zero_add,zero_add] at h
  exact h

lemma levy_mid (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (x : Point) :
    levi (mid v w) x = (1/2:ℝ) • (levi v x + levi w x) := by
  simpa only [mid,levy_scale (v := v+w) (hv.add hw),one_smul] using
    congrArg ((1/2:ℝ) • ·) (levy_lin hv hw 1 x)

lemma mid_raw (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (x : Point) (α : ℝ) :
    raw (levi (mid v w)) (α • (v-w)) x =
      α * ((levi v x).det.re - (levi w x).det.re) := by
  have he := mixed_identity (levi w x) (levi v x) 0
  rw [add_comm,zero_smul,sub_zero,zero_mul,sub_zero] at he
  have hl := levy_lin hv hw (-1) x
  simp only [neg_smul,one_smul,← sub_eq_add_neg] at hl
  rw [raw,levy_mid hv hw,levy_scale (v := v-w) (hv.sub hw),hl]
  have ht := mixed_sub (levi v x+levi w x) 0 (levi v x-levi w x) (1/2)
  rw [sub_zero,he,show mixed 0 (levi v x-levi w x) = 0 by simp [mixed]] at ht
  rw [mixed,Matrix.mul_smul,Matrix.trace_smul,Complex.smul_re,smul_eq_mul]
  unfold mixed at ht
  rw [ht]
  ring

variable (g : Box B P T ε)

lemma Box.avg (hb : IsOpen B) (hp : P.det = 1) (hD : 0 < D)
    (hv : InWindow (region P D ε τ) B (g.disk 9) M n v)
    (hw : InWindow (region P D ε τ) B (g.disk 9) M n w) :
    Shield (levi (mid (g.pull hb v) (g.pull hb w))) (D/2) := by
  refine ⟨by positivity,fun z hz ↦ ?_⟩
  have ht (f : Scalar) (hf : InWindow (region P D ε τ) B (g.disk 9) M n f) :
      (levi (g.pull hb f) z).PosSemidef ∧ D/2 ≤ (levi (g.pull hb f) z).trace.re := by
    obtain ⟨ha,he⟩ := hf.2.1 _ (g.place z (by linarith))
    rw [g.levi_at hb hp hf.1 (by linarith)]
    have hps : (conjug P (levi f (g.e z))).PosSemidef := ha.mul_mul_conjTranspose_same _
    have hd := (Complex.nonneg_iff.mp (hps.diag_nonneg (i := 0))).1
    have hi := (abs_lt.mp (he.2.1.trans_le (min_le_left _ _))).1
    refine ⟨hps,?_⟩
    rw [Matrix.trace_fin_two,Complex.add_re]; linarith
  obtain ⟨hv₁,hv₂⟩ := ht v hv
  obtain ⟨hw₁,hw₂⟩ := ht w hw
  rw [levy_mid (g.pull_reg hb hv.1) (g.pull_reg hb hw.1)]
  refine ⟨(hv₁.add hw₁).smul (by norm_num),?_⟩
  rw [Matrix.trace_smul,Matrix.trace_add,Complex.smul_re,smul_eq_mul,Complex.add_re]
  linarith

lemma Box.compare (hb : IsOpen B) (hp : P.det = 1)
    (hv : ContDiffOn ℝ ∞ v B) (hw : ContDiffOn ℝ ∞ w B)
    {a b : Scalar} (he : Paired (g.disk 7) a b v w)
    (α : ℝ) (z : Point) (hz : ‖z‖ ≤ 7) :
    raw (levi (mid (g.pull hb v) (g.pull hb w))) (α • (g.pull hb v-g.pull hb w)) z =
      α * (a (g.e z) - b (g.e z)) := by
  have hi := mixed_identity (levi w (g.e z)) (levi v (g.e z)) 0
  rw [add_comm,zero_smul,sub_zero,zero_mul,sub_zero,he _ ⟨z,mem_closedBall_zero_iff.mpr hz,rfl⟩] at hi
  rw [mid_raw (g.pull_reg hb hv) (g.pull_reg hb hw),
    g.levi_at hb hp hv (by linarith),g.levi_at hb hp hw (by linarith),
    conjug_det hp,conjug_det hp]
  exact congrArg (α * ·) (by linarith)

end

end Circuit

namespace Circuit

open Lift Complex Saddle Evolution

noncomputable section

open Mesh

structure Veil (χ : Scalar) : Prop where
  reg : ContDiff ℝ ∞ χ
  nn : ∀ x, 0 ≤ χ x
  off : ∀ x, 10 ≤ ‖x‖ → χ x = 0
  full : ∀ x, ‖x‖ ≤ 9 → χ x = 1

lemma veil_exists : ∃ χ, Veil χ := by
  obtain ⟨χ,hc,h₁,h₀,h⟩ := mask (isClosed_closedBall (x := (0:Point)) (ε := 9))
    (isOpen_ball (x := (0:Point)) (ε := 10)) (closedBall_subset_ball (by norm_num))
  exact ⟨χ,hc,fun x ↦ (h x).1,fun x hx ↦ h₀ x (by simpa using hx),
    fun x hx ↦ (h₁.filter_mono (nhds_le_nhdsSet (mem_closedBall_zero_iff.mpr hx))).self_of_nhds⟩

lemma skin_outer {x : Point} (hx : 6 ≤ ‖x‖) : skin x ≠ 0 := by
  intro he
  have h := skin_zero.mp he
  have hf := fence_pos (x 1)
  have hh : -3/2 ≤ height (x 0) := by linarith [neg_le_abs (height (x 0))]
  have ht := exp_edge (x := height (x 0)) (by linarith [le_abs_self (height (x 0))])
  rw [height_norm hh] at ht
  have h₁ : ‖x 1‖ < 2 := lt_of_not_ge fun hn ↦ by
    rw [fence_outer hn] at h
    linarith [abs_nonneg (height (x 0))]
  have h₂ : ‖x‖ ≤ 5 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
    fin_cases i
    · exact ht.le
    exact h₁.le.trans (by norm_num)
  linarith

variable {P : Coeff} {B : Set Point} {T ε D h : ℝ} {N k : ℕ} {χ c : Scalar}
  (g : Box B P T ε)

lemma paint_min (D : ℝ) (hh : 0 < h) :
    ∃ δ > (0:ℝ), ∀ x : Point, ‖x‖ ∈ Icc 6 8 → δ ≤ paint D h 1 x := by
  let s := closedBall (0:Point) 8 \ ball 0 6
  have hs : IsCompact s := (isCompact_closedBall _ _).diff isOpen_ball
  by_cases hn : s.Nonempty
  · obtain ⟨x,⟨hx,hy⟩,he⟩ := hs.exists_isMinOn hn
      (paint_reg D h (show ContDiff ℝ ∞ (1:Scalar) from contDiff_const)).continuous.continuousOn
    have hp := paint_pos D hh (c := 1) (p := x) (by simp)
      ((mem_closedBall_zero_iff.mp hx).trans (by norm_num))
    refine ⟨_,lt_of_le_of_ne hp.1 (fun hz ↦ skin_outer (not_lt.mp (mt mem_ball_zero_iff.mpr hy))
      (hp.2.mp hz.symm)),?_⟩
    exact fun y h ↦ he ⟨mem_closedBall_zero_iff.mpr h.2,mt mem_ball_zero_iff.mp h.1.not_gt⟩
  exact ⟨1,one_pos,fun y h ↦ (hn ⟨y,mem_closedBall_zero_iff.mpr h.2,
    mt mem_ball_zero_iff.mp h.1.not_gt⟩).elim⟩

def Box.dye (χ : Scalar) (D h : ℝ) (c : Scalar) : Scalar :=
  (χ * paint D h c) ∘ g.e.symm

lemma Box.dye_eq (ha : Veil χ) (D h : ℝ) (c : Scalar) {q : Point} (hq : ‖q‖ ≤ 9) :
    g.dye χ D h c (g.e q) = paint D h c q := by
  simp [Box.dye,ha.full q hq]

lemma Box.rim_bounds (ha : Veil χ) (D : ℝ) (hh : 0 < h) (k : ℕ) :
    ∃ δ R : ℝ, 0 < δ ∧ 0 < R ∧ rim (g.disk 7) R ⊆ g.disk 9 ∧
      ∀ c d, Bias k (1/2) c → Bias k (1/2) d →
        ∀ z ∈ rim (g.disk 7) R, δ ≤ g.dye χ D h c z ∧ g.dye χ D h c z = g.dye χ D h d z := by
  obtain ⟨R,hR,hr⟩ := g.room
  obtain ⟨δ,hδ,hd⟩ := paint_min D hh
  refine ⟨δ,R,hδ,hR,fun z hz ↦ ⟨g.e.symm z,mem_closedBall_zero_iff.mpr
    ((hr z hz).2.le.trans (by norm_num)),g.e.apply_symm_apply z⟩,?_⟩
  intro c d hc he z hz
  obtain ⟨x,rfl⟩ := g.e.surjective z
  have h := hr (g.e x) hz
  rw [g.e.symm_apply_apply] at h
  have hx : ‖x‖ ≤ 9 := h.2.le.trans (by norm_num)
  rw [g.dye_eq ha D _ c hx,g.dye_eq ha D _ d hx]
  have hu := hd x ⟨h.1.le,h.2.le⟩
  simpa [paint,wave,hc.2 _ h.1.le,he.2 _ h.1.le] using hu

end

end Circuit

namespace Circuit

open Lift Complex Saddle Evolution

noncomputable section

open Mesh

variable {P : Coeff} {B : Set Point} {T ε D h : ℝ} {N k : ℕ} {χ c : Scalar}
  (g : Box B P T ε)

lemma Box.dye_bound (ha : Veil χ) (D : ℝ) (N : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ {k}, N ≤ k → ∀ c, Bias k (1/2) c → ∀ z,
      Jet (g.dye χ D h c) z N ((1/2:ℝ)^N) := by
  obtain ⟨A,hA,hx⟩ := compact_jet ha.reg (isCompact_closedBall 0 10) N
  obtain ⟨L,hL,hl⟩ := compact_jet g.smooth (g.compact 10) N
  obtain ⟨U,hU,hu⟩ := compact_jet (seed_reg D) (isCompact_closedBall 0 10) N
  obtain ⟨V,hV,hv⟩ := compact_jet (skin_reg.pow 2) (isCompact_closedBall 0 10) N
  let F (h : ℝ) := (N.factorial:ℝ)*(2^N*A*(|h| * (U+|h| * (2^N*V*2))))*L^N
  have h₀ : F 0 < (1/2:ℝ)^N := by simp [F]
  have hf : Continuous F := by unfold F; fun_prop
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (hf.continuousAt.eventually (gt_mem_nhds h₀))] with h hh
  intro k hk c hc z
  have hd : ContDiff ℝ ∞ (g.dye χ D h c) :=
    (ha.reg.mul (paint_reg D h (hc.jet hk 0).reg)).comp g.smooth
  by_cases hz : ‖g.e.symm z‖ ≤ 10
  · have hm := mem_closedBall_zero_iff.mpr hz
    have hj := (hv _ hm).smul (hc.jet hk (g.e.symm z))
    have hq := ((hu _ hm).add (hj.const_smul h)).const_smul h
    have hp : paint D h c = h • (seed D + h • ((fun q ↦ skin q ^ 2) * c)) := funext (paint_eq D h c)
    have hw := (hx _ hm).smul hq
    rw [Box.dye,hp]
    exact (hw.comp (hl z ⟨_,hm,g.e.apply_symm_apply z⟩) hL).enlarge (le_of_lt hh)
  have he : (fun _ : Point ↦ (0:ℝ)) =ᶠ[𝓝 z] g.dye χ D h c := by
    filter_upwards [g.e.symm.continuous.norm.continuousAt.eventually
      (lt_mem_nhds (not_le.mp hz))] with q hq
    simp only [Box.dye,Function.comp_apply,Pi.mul_apply,ha.off _ (le_of_lt hq),zero_mul]
  exact (Jet.const (by rw [norm_zero]; positivity)).congr he hd

lemma Box.dye_data (ha : Veil χ) (D : ℝ) (N : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ {k}, N ≤ k → ∀ c, Bias k (1/2) c →
      OMA.Proof87968.Data B N (g.dye χ D h c) := by
  filter_upwards [self_mem_nhdsWithin,g.dye_bound ha D N] with h hh he
  change 0 < h at hh
  intro k hk c hc
  have ht := he hk c hc
  refine ⟨(ht 0).reg,?_,?_,?_,fun l hl z ↦ (ht z).bound l hl⟩
  · intro z
    change 0 ≤ χ (g.e.symm z) * paint D h c (g.e.symm z)
    rcases le_total 10 ‖g.e.symm z‖ with h₀|h₀
    · rw [ha.off _ h₀,zero_mul]
    exact mul_nonneg (ha.nn _) (paint_pos D hh ((by norm_num : (0:ℝ) < 1/2).trans_le
      (hc.value _).1) h₀).1
  · intro z hz
    have hn : 10 < ‖g.e.symm z‖ := lt_of_not_ge fun hn ↦
      hz (by simpa using g.place (g.e.symm z) hn)
    simp [Box.dye,ha.off _ hn.le]
  let q : Point := fun _ ↦ 7
  have hq : ‖q‖ = 7 := by simp [q,pi_norm_const]
  refine ⟨g.e q,g.place _ (by linarith),?_⟩
  rw [g.dye_eq ha D h c (by linarith)]
  have hp := paint_pos D hh (c := c) (p := q)
    ((by norm_num : (0:ℝ) < 1/2).trans_le (hc.value _).1) (by linarith)
  exact lt_of_le_of_ne hp.1 fun hn ↦ skin_outer (by linarith : 6 ≤ ‖q‖) (hp.2.mp hn.symm)
lemma Box.compare_dye (ha : Veil χ) (D h : ℝ) {τ : ℝ} (ht : 0 < τ) :
    ∃ Q : ℝ, 1 ≤ Q ∧ |(g.r^2)⁻¹| ≤ Q ∧
      ∀ c d : Scalar, ∀ a > 0, (∀ x, |c x-d x| ≤ a) →
        ∀ z ∈ g.disk 7, ∀ A ∈ region P D ε τ,
          2 * |g.dye χ D h c z-g.dye χ D h d z| < Q * a * A.trace.re := by
  obtain ⟨L,hL,hl⟩ := compact_jet (skin_reg.pow 2) (isCompact_closedBall 0 7) 0
  let Q := max 1 (max |(g.r^2)⁻¹| (2*h^2*L/τ))
  have h₁ : 1 ≤ Q := le_max_left _ _
  have h₂ : 2*h^2*L ≤ Q*τ := (div_le_iff₀ ht).mp
    ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨Q,h₁,(le_max_left _ _).trans (le_max_right _ _),?_⟩
  rintro c d a h₀ he _ ⟨q,hq,rfl⟩ A hA
  have hq' : ‖q‖ ≤ 9 := (mem_closedBall_zero_iff.mp hq).trans (by norm_num)
  rw [g.dye_eq ha D h c hq',g.dye_eq ha D h d hq',paint,paint,add_sub_add_left_eq_sub,
    wave,wave,← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hs : skin q^2 ≤ L := by simpa using (hl q hq).val
  calc
    _ = 2*h^2*skin q^2*|c q-d q| := by ring
    _ ≤ 2*h^2*L*a := mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity))
      (he _) (abs_nonneg _) (by positivity)
    _ ≤ Q*τ*a := mul_le_mul_of_nonneg_right h₂ h₀.le
    _ = Q*a*τ := by ring
    _ < _ := mul_lt_mul_of_pos_left hA.2.2 (by positivity)

end

end Circuit

namespace Circuit

open Lift Complex Saddle Evolution

noncomputable section

open Mesh

variable {B : Set Point} {P : Coeff} {T D ε τ h : ℝ} {χ : Scalar} {k M m N : ℕ}
    (g : Box B P T ε)

lemma Box.build (hb : IsOpen B) (hp : P.det = 1) (hD : 0 < D) (ht : 0 < τ)
    (ha : Veil χ) (hh : 0 < h) (hm : m ≤ k) (hM : high m ≤ M)
    (hd : ∀ c, Bias k (1/2) c → OMA.Proof87968.Data B N (g.dye χ D h c)) :
    ∃ L : Layout (region P D ε τ) B N m k D h, L.K = g.disk 9 ∧ L.M = M ∧
      L.pull = g.pull hb ∧ L.dye = g.dye χ D h := by
  obtain ⟨Q,hQ,hq,hc⟩ := g.compare_dye ha D h ht
  obtain ⟨δ,R,hδ,hR,hmarg,hrim⟩ := g.rim_bounds ha D hh k
  obtain ⟨U,hu⟩ := (g.compact 7).bddAbove_image (show ContinuousOn quad (g.disk 7) by
    unfold quad; fun_prop)
  refine ⟨⟨g.disk 9,g.disk 7,max 0 U,δ,R,Q,M,g.compact 9,g.sub,g.compact 7,
    image_mono (closedBall_subset_closedBall (by norm_num)),
    fun z hz ↦ (hu (mem_image_of_mem _ hz)).trans (le_max_right _ _),
    le_max_left _ _,hδ,hR,hQ,hmarg,hm,g.dye χ D h,g.pull hb,hd,hrim,
    fun c d a _ _ ↦ hc c d a,?_,?_,?_,fun _ _ _ hv hw ↦ g.avg hb hp hD hv hw,?_⟩,
    rfl,rfl,rfl,rfl⟩
  · intro u v μ hu q hq'
    obtain ⟨h₁,h₂⟩ := (g.boundary q).mpr hq'
    exact g.pull_le hb (by linarith : ‖q‖ ≤ 9) hq (hu _ h₁ h₂)
  · intro u v μ hu q hq'
    exact g.pull_le hb (by linarith : ‖q‖ ≤ 9) hq (hu _ ⟨q,mem_closedBall_zero_iff.mpr hq',rfl⟩)
  · intro n
    exact ⟨max 1 (|(g.r^2)⁻¹| * n),le_max_left _ _,fun v hv q hq' ↦
      (g.pull_jet hb hM hv (by linarith : ‖q‖ ≤ 9)).enlarge (le_max_right _ _)⟩
  · intro n c d v w hv hw he a z hz
    have hz' : ‖z‖ ≤ 9 := by linarith
    rw [g.compare hb hp hv.1 hw.1 he a z hz,g.dye_eq ha D h c hz',g.dye_eq ha D h d hz']
    simp only [paint,wave,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
    ring

lemma Box.bounds (hb : IsOpen B) (hp : P.det = 1) (ha : Veil χ) (h : ℝ)
    {d j : ℕ} (hj : j+2 ≤ M) (hd : d+2 ≤ M)
    (ht : ∀ {v : Scalar} {x : Point}, Jet v x (2+2) (max 1 N) →
      Jet (fun p ↦ conjug P (levi v p) 0 1) x 2 T ∧
      Jet (fun p ↦ (conjug P (levi v p) 1 1).re-D) x 2 T)
    (τ : ℝ) (n k : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ c, Bias k (1/2) c → ∀ u,
      BoundedTrial (region P D ε τ) B (g.disk 9) N M n (g.dye χ D h c) u →
      Patch (g.pull hb u) D 2 ε ∧ Patch (g.pull hb u) D j A ∧
      (∀ q, ‖q‖ < 8 → (levi (g.pull hb u) q).det = paint D h c q) ∧
      ∀ q, ‖q‖ ≤ 5 → Jet (g.pull hb u) q (d+2) A := by
  obtain ⟨A,hA,hp'⟩ := g.high_patch hb hp D τ j n hj
  refine ⟨max A (|(g.r^2)⁻¹| * n),hA.trans (le_max_left _ _),?_⟩
  intro c _ u hu
  have hw := to_window hu
  have he := hp' u hw
  refine ⟨g.low_patch hb hp ht hu.1,⟨he.reg,he.close,?_⟩,?_,?_⟩
  · intro p hq
    exact ⟨(he.jets p hq).1.enlarge (le_max_left _ _),(he.jets p hq).2.enlarge (le_max_left _ _)⟩
  · intro q hq
    have hq' : ‖q‖ ≤ 9 := by linarith
    rw [g.levi_at hb hp hw.1 hq',conjug_det hp,(hu.1.2 _ (g.place q (by linarith))).2.1,
      g.dye_eq ha D h c hq']
  · intro q hq
    exact (g.pull_jet hb hd hw (by linarith : ‖q‖ ≤ 9)).enlarge (le_max_right _ _)

end

end Circuit

namespace Circuit

open Lift Complex Saddle Evolution

noncomputable section

open Mesh

lemma local_pulse (pages : ∀ m, ∃ p, Ready p m) : LocalPulse := by
  intro A hA _ hn
  obtain ⟨P,hp,ho,hD,ht⟩ := normalize hA hn
  let D := (conjug P A 1 1).re
  let τ := A.trace.re/2
  have ht' : 0 < τ := by unfold τ; positivity
  obtain ⟨χ,hχ⟩ := screen_exists
  obtain ⟨ε,hε,hdev⟩ := devices hD hχ
  refine ⟨region P D ε τ,region_open _ _ _ _,?_,?_⟩
  · refine ⟨by rwa [ho,norm_zero],?_,by unfold τ; linarith⟩
    unfold D
    rw [sub_self,abs_zero]
    positivity
  intro N B hB hb
  obtain ⟨T,hT,hts⟩ := transformed P D (le_max_left 1 (N:ℝ)) 2
  obtain ⟨g⟩ := box_exists hB hb hp hT hε
  obtain ⟨ξ,hξ⟩ := veil_exists
  obtain ⟨h,⟨hh,hc⟩,hg⟩ :=
    ((eventually_mem_nhdsWithin.and hdev).and (g.dye_data hξ D N)).exists
  change 0 < h at hh
  let m := 2^orders h+2
  obtain ⟨p,hr⟩ := pages m
  let d := deg p m+1
  let l := m+d+2
  let k := 16*l+N
  let M := high m+16*l+2
  have hm : 2 ≤ m := Nat.le_add_left _ _
  have hl : m ≤ l := by unfold l; omega
  have hk : 16*l ≤ k := by unfold k; omega
  have hd : d+2 ≤ 16*l := by unfold l; omega
  have hM : 16*l+2 ≤ M := by unfold M; omega
  obtain ⟨G,hK,hord,hpull,hdata⟩ := g.build hB hp hD ht' hξ hh
    (show m ≤ k by omega) (show high m ≤ M by unfold M; omega)
    (hg (show N ≤ k by unfold k; omega))
  apply G.pulse hh hm (Nat.le_add_right _ _) hl hr hd
  intro n
  apply hc.pool hχ hD G (hm.trans hl) hk
  rw [hK,hord,hpull,hdata]
  exact g.bounds hB hp hξ h hM (show d+2 ≤ M by omega) hts τ n k

end

end Circuit

end OMA.Proof87968

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_87968.main) := by
  exact OMA.Proof87968.disproof_of_localPulse
    (OMA.Proof87968.Circuit.local_pulse OMA.Proof87968.Mesh.ready)
