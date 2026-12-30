import OMAReductions.R_wp_grand_riemann_hypothesis_R1

-- Reduction of wp-grand-riemann-hypothesis.R1.H1
-- Credit: @kimihiro64
/-!
Rank one. Extract the unitary character, isolate every norm twist,
and restore the finite set of omitted local factors explicitly.
The two inputs concern the full Dedekind product and the regular
character product. The pole-clearing convention follows
GeneralLinearForms.Link.Critical, constantterm/gln at
9924a353b78b2920c20fdf585ae0e302d6206451.
The punctured-domain argument adapts @kumagi's halfplane_punctured in
wp-grand-riemann-hypothesis.R1.H2.R1. The prime norm argument follows
wp-grand-riemann-hypothesis.R1.H1.R1.H1.R1 by Xavier Butler (Apache-2.0).
-/

namespace OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2
open OMA.S_wp_grand_riemann_hypothesis
open NumberField IsDedekindDomain

/-- Full Dedekind product with its simple pole cleared. -/
def H1 : Prop :=
  forall (K : Type) [Field K] [NumberField K],
    Exists fun H : Complex -> Complex =>
      DifferentiableOn Complex H {z | 0 < z.re} /\
      (forall z : Complex, 0 < z.re -> H z = 0 -> z.re = 1 / 2) /\
      forall z : Complex, 1 < z.re ->
        HasProd (fun v : HeightOneSpectrum (RingOfIntegers K) =>
          Inv.inv (1 - (Ideal.absNorm v.asIdeal : Complex) ^ (-z))) (H z / (z - 1))

/-- Regular character products. Exclude all norm powers on the retained places. -/
def H2 : Prop :=
  forall (K : Type) [Field K] [NumberField K] (chi : GLA K 1 -> Complex),
    Continuous chi -> IsSmooth chi ->
    (forall x y, chi (x * y) = chi x * chi y) ->
    (forall x, Norm.norm (chi x) = 1) ->
    (forall g : Matrix.GeneralLinearGroup (Fin 1) K,
      chi (Matrix.GeneralLinearGroup.map (algebraMap K (Adeles K)) g) = 1) ->
    forall (S : Finset (HeightOneSpectrum (RingOfIntegers K)))
      (b : HeightOneSpectrum (RingOfIntegers K) -> Complex),
      (forall v, Not (Membership.mem S v) ->
        (forall u, IsInMaximalCompactAt v u -> chi u = 1) /\
        (forall R : Finset (GLA K 1), IsHeckeCosetReps v 1 R -> R.sum chi = b v)) ->
      (forall v, Not (Membership.mem S v) -> Norm.norm (b v) = 1) ->
      Not (Exists fun t : Real => forall v, Not (Membership.mem S v) ->
        b v = (Ideal.absNorm v.asIdeal : Complex) ^ ((t : Complex) * Complex.I)) ->
      Exists fun H : Complex -> Complex =>
        DifferentiableOn Complex H {z | 0 < z.re} /\
        (forall z : Complex, 0 < z.re -> H z = 0 -> z.re = 1 / 2) /\
        forall z : Complex, 1 < z.re ->
          HasProd (fun v : {v // Not (Membership.mem S v)} =>
            Inv.inv (1 - b v.val * (Ideal.absNorm v.val.asIdeal : Complex) ^ (-z))) (H z)

theorem norm_gt_one {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (RingOfIntegers K)) : 1 < Ideal.absNorm v.asIdeal := by
  have hi := v.isMaximal
  have hf := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have hn := Ideal.Quotient.nontrivial_iff.mpr v.isPrime.ne_top
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact Finite.one_lt_card

private theorem local_ne (q : Nat) (hq : 1 < q) (z : Complex) (hz : 0 < z.re) :
    Not (1 - (q : Complex) ^ (-z) = 0) := by
  have hqr : 1 < (q : Real) := by exact_mod_cast hq
  have hlt : Norm.norm ((q : Complex) ^ (-z)) < 1 := by
    rw [<- Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : (0 : Real) < q),
      Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hqr (neg_lt_zero.mpr hz)
  intro h
  rw [<- sub_eq_zero.mp h, norm_one] at hlt
  exact lt_irrefl _ hlt

private theorem omit_finite {V : Type} (q : V -> Nat) (hq : forall v, 1 < q v)
    (S : Finset V) (z L : Complex) (hz : 0 < z.re)
    (h : HasProd (fun v => Inv.inv (1 - (q v : Complex) ^ (-z))) L) :
    HasProd (fun v : {v // Not (Membership.mem S v)} =>
      Inv.inv (1 - (q v.val : Complex) ^ (-z)))
      (L * S.prod (fun v => 1 - (q v : Complex) ^ (-z))) := by
  classical
  let d (v : V) := 1 - (q v : Complex) ^ (-z)
  let g (v : V) := if Membership.mem S v then d v else 1
  have hg : HasProd g (S.prod d) := by
    have he : S.prod d = S.prod g := Finset.prod_congr rfl (fun v hv => (if_pos hv).symm)
    rw [he]
    exact hasProd_prod_of_ne_finset_one (fun v hv => if_neg hv)
  let f (v : V) := Inv.inv (d v)
  apply (hasProd_subtype_iff_mulIndicator (s := compl (S : Set V)) (f := f)).mpr
  have he : (compl (S : Set V)).mulIndicator f = fun v => f v * g v := by
    funext v
    by_cases hv : Membership.mem S v
    . have hne : Not (d v = 0) := local_ne _ (hq v) _ hz
      simp [Set.mulIndicator, hv, g, f, hne]
    . simp [Set.mulIndicator, hv, g]
  rw [he]
  exact h.mul hg

private theorem domain_connected (E : Finset Complex) :
    IsPreconnected (Inter.inter {z : Complex | 0 < z.re} (compl (E : Set Complex))) := by
  let p (w : Complex) : Complex := Complex.mk (Real.exp w.re) w.im
  have hp : Continuous p := by
    have e (w : Complex) : p w = ((Real.exp w.re : Real) : Complex) +
        (w.im : Complex) * Complex.I := (Complex.re_add_im (p w)).symm
    simp_rw [funext e]
    fun_prop
  have hi : Function.Injective p := by
    intro x y h
    have hr := congrArg (fun z : Complex => z.re) h
    have hi' := congrArg (fun z : Complex => z.im) h
    change Real.exp x.re = Real.exp y.re at hr
    change x.im = y.im at hi'
    exact Complex.ext (Real.exp_injective hr) hi'
  have hf := E.finite_toSet.preimage hi.injOn
  have hc := (Set.Countable.isConnected_compl_of_one_lt_rank (by simp) hf.countable).isPreconnected
  have he : Set.image p (compl (Set.preimage p (E : Set Complex))) =
      Inter.inter {z : Complex | 0 < z.re} (compl (E : Set Complex)) := by
    ext z
    constructor
    case mp =>
      intro h
      cases h with
      | intro w hw =>
        cases hw with
        | intro hw hwz =>
          subst z
          exact And.intro (Real.exp_pos _) hw
    case mpr =>
      intro hz
      let w := Complex.mk (Real.log z.re) z.im
      have h : p w = z := Complex.ext (Real.exp_log hz.1) rfl
      refine Exists.intro w (And.intro ?_ h)
      change Not (Membership.mem (E : Set Complex) (p w))
      rw [h]
      exact hz.2
  rw [<- he]
  exact hc.image _ hp.continuousOn

/-- The equality includes poles of the formal denominator that are outside E. -/
private theorem continue_product (E : Finset Complex) (F H : Complex -> Complex) (D : Complex -> Complex)
    (hd : Differentiable Complex D) (hn : forall z : Complex, 1 < z.re -> Not (D z = 0))
    (hF : DifferentiableOn Complex F (compl (E : Set Complex)))
    (hH : DifferentiableOn Complex H {z | 0 < z.re})
    (h : forall z : Complex, 1 < z.re -> F z = H z / D z)
    (s : Complex) (hs : 0 < s.re) (hsE : Not (Membership.mem E s)) :
    F s * D s = H s := by
  let U := Inter.inter {z : Complex | 0 < z.re} (compl (E : Set Complex))
  have ho : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    E.finite_toSet.isClosed.isOpen_compl
  have ha : AnalyticOnNhd Complex (fun z => F z * D z) U :=
    ((hF.mono Set.inter_subset_right).mul hd.differentiableOn).analyticOnNhd ho
  have hb : AnalyticOnNhd Complex H U := (hH.mono Set.inter_subset_left).analyticOnNhd ho
  let M := E.sum (fun w => |w.re|)
  have hm : 0 <= M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let u := ((M + 2 : Real) : Complex)
  have hu : u.re = M + 2 := rfl
  have hu1 : 1 < u.re := by linarith
  have huU : Membership.mem U u := by
    refine And.intro (by change 0 < u.re; linarith) ?_
    intro e
    have huM : |u.re| <= M := Finset.single_le_sum (f := fun w : Complex => |w.re|)
      (fun _ _ => abs_nonneg _) (show Membership.mem E u from e)
    linarith [le_abs_self u.re]
  have hev : Filter.EventuallyEq (nhds u) (fun z => F z * D z) H :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hu1)
      (fun z hz => (eq_div_iff (hn z hz)).mp (h z hz))
  exact ha.eqOn_of_preconnected_of_eventuallyEq hb (domain_connected E) huU hev
    (show Membership.mem U s from And.intro hs hsE)

private theorem scalar_law {K : Type} [Field K] [NumberField K]
    (f : GLA K 1 -> Complex) (w : Units (Adeles K) -> Complex)
    (h : IsUnitaryCuspForm f w) (x y : GLA K 1) :
    f (x * y) = w (Matrix.GeneralLinearGroup.det x) * f y := by
  have hx : Matrix.GeneralLinearGroup.scalar (Fin 1) (Matrix.GeneralLinearGroup.det x) = x := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i j
    change Matrix.scalar (Fin 1) x.val.det 0 0 = x.val 0 0
    rw [Matrix.det_fin_one]
    simp
  exact (congrArg (fun r => f (r * y)) hx.symm).trans (h.2.2.2.2.2.1 _ y)

theorem main : H1 → H2 → OMA.R_wp_grand_riemann_hypothesis_R1.H1 := by
  classical
  intro ded reg K _ _ f w hf S c hc norms F E hF hp s hsE hs hz _
  let V := HeightOneSpectrum (RingOfIntegers K)
  let q (v : V) := Ideal.absNorm v.asIdeal
  let b (v : V) := c v 1
  have hs0 : 0 < s.re := by linarith
  by_cases twist : Exists fun t : Real => forall v, Not (Membership.mem S v) ->
      b v = (q v : Complex) ^ ((t : Complex) * Complex.I)
  . let t := twist.choose
    let u (z : Complex) := z - (t : Complex) * Complex.I
    have ur (z : Complex) : (u z).re = z.re := by simp [u]
    have du : Differentiable Complex u := differentiable_id.sub_const _
    have uq (v : V) : Not ((q v : Complex) = 0) :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt (norm_gt_one v)))
    let A (z : Complex) := S.prod (fun v => 1 - (q v : Complex) ^ (-u z))
    have da : Differentiable Complex A := by
      refine Differentiable.fun_finsetProd (f := fun v z => 1 - (q v : Complex) ^ (-u z)) ?_
      intro v _
      exact (differentiable_const _).sub (du.neg.const_cpow (Or.inl (uq v)))
    have an : Not (A s = 0) := by
      exact Finset.prod_ne_zero_iff.mpr (fun v _ => local_ne _ (norm_gt_one v) _ (by rw [ur]; exact hs0))
    have data := ded K
    let H := data.choose
    have h := data.choose_spec
    have dh : DifferentiableOn Complex (fun z => H (u z)) {z | 0 < z.re} := by
      exact h.1.comp du.differentiableOn (fun z hz' => show 0 < (u z).re by rw [ur]; exact hz')
    have dn (z : Complex) (h1 : 1 < z.re) : Not (u z - 1 = 0) := by
      intro he
      have er := congrArg Complex.re (sub_eq_zero.mp he)
      rw [ur, Complex.one_re] at er
      exact (ne_of_gt h1) er
    have agree (z : Complex) (h1 : 1 < z.re) : F z = H (u z) * A z / (u z - 1) := by
      have h1' : 1 < (u z).re := by rw [ur]; exact h1
      have hh := omit_finite q (fun v => norm_gt_one v) S (u z) _ (by linarith) (h.2.2 _ h1')
      rw [hp z h1, mul_div_right_comm]
      refine Eq.trans ?_ hh.tprod_eq
      apply tprod_congr
      intro v
      have hw : b v.val = (q v.val : Complex) ^ ((t : Complex) * Complex.I) :=
        twist.choose_spec v.val v.property
      change Inv.inv (1 - b v.val * (q v.val : Complex) ^ (-z)) =
        Inv.inv (1 - (q v.val : Complex) ^ (-u z))
      rw [hw, <- Complex.cpow_add _ _ (uq v.val)]
      have eq : (t : Complex) * Complex.I + -z = -u z := by unfold u; ring
      rw [eq]
    have hcont := continue_product E F (fun z => H (u z) * A z) (fun z => u z - 1)
      (du.sub_const 1) dn hF (dh.mul da.differentiableOn) agree s hs0 hsE
    rw [hz, zero_mul] at hcont
    have hroot := (mul_eq_zero.mp hcont.symm).resolve_right an
    have line := h.2.1 (u s) (by rw [ur]; exact hs0) hroot
    rw [ur] at line
    exact (ne_of_gt hs) line
  . have h1 : Not (f 1 = 0) := by
      intro zero
      have ne := hf.1
      have e := scalar_law f w hf ne.choose 1
      rw [mul_one, zero, mul_zero] at e
      exact ne.choose_spec e
    let chi (g : GLA K 1) := f g / f 1
    have cv (x : GLA K 1) : chi x = w (Matrix.GeneralLinearGroup.det x) := by
      apply (div_eq_iff h1).mpr
      simpa only [mul_one] using scalar_law f w hf x 1
    have cm (x y : GLA K 1) : chi (x * y) = chi x * chi y := by
      rw [cv x]
      unfold chi
      rw [scalar_law f w hf, mul_div_assoc]
    have cu (x : GLA K 1) : Norm.norm (chi x) = 1 := by
      rw [cv]; exact hf.2.2.2.2.1 _
    have cr (g : Matrix.GeneralLinearGroup (Fin 1) K) :
        chi (Matrix.GeneralLinearGroup.map (algebraMap K (Adeles K)) g) = 1 := by
      apply (div_eq_iff h1).mpr
      simpa only [mul_one, one_mul] using hf.2.2.2.1 g 1
    have cs : IsSmooth chi := by
      have hj := hf.2.2.2.2.2.2.1
      refine Exists.intro hj.choose (And.intro hj.choose_spec.1 ?_)
      intro a ha harch g
      unfold chi
      rw [hj.choose_spec.2 a ha harch g]
    have hchar := reg K chi (hf.2.1.div_const _) cs cm cu cr S b
    have hsystem : forall v, Not (Membership.mem S v) ->
        (forall u, IsInMaximalCompactAt v u -> chi u = 1) /\
        (forall R : Finset (GLA K 1), IsHeckeCosetReps v 1 R -> R.sum chi = b v) := by
      intro v hv
      constructor
      . intro u hu
        apply (div_eq_iff h1).mpr
        simpa only [one_mul] using (hc v hv).1 1 u hu
      . intro R hR
        unfold chi
        rw [<- Finset.sum_div]
        apply (div_eq_iff h1).mpr
        simpa only [one_mul] using (hc v hv).2 1 le_rfl R hR 1
    have data := hchar hsystem (fun v hv => (norms v hv).2) twist
    let H := data.choose
    have h := data.choose_spec
    have eqn (z : Complex) (h1' : 1 < z.re) : F z = H z / 1 := by
      rw [div_one, hp z h1']
      exact (h.2.2 z h1').tprod_eq
    have cont := continue_product E F H (fun _ => 1) (differentiable_const _)
      (fun _ _ => one_ne_zero) hF h.1 eqn s hs0 hsE
    rw [hz, zero_mul] at cont
    exact (ne_of_gt hs) (h.2.1 s hs0 cont.symm)

end OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2
