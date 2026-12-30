import OMAReductions.R_wp_grand_riemann_hypothesis_R1

-- Reduction of wp-grand-riemann-hypothesis.R1.H2
-- Credit: @kimihiro64
/-!
Split off the local polynomial factorization. The global input is the
pole-cleared partial Euler product in the convention of
GeneralLinearForms.Link.Critical, constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451,
AutomorphicForms/GeneralLinear/NumberFields/LFunctions/RiemannHypothesis/
GrandRiemannHypothesisStatement.lean, expressed using the LTS eigenvalues.
The reduction neither imports GLN nor assumes the two form definitions
are definitionally equal. The global step must construct this data.

The punctured half-plane argument adapts @kumagi's halfplane_punctured in
reductions/wp-grand-riemann-hypothesis.R1.H2.R1.lean (Apache-2.0).
-/

namespace OMA.R_wp_grand_riemann_hypothesis_R1_H2_R2

open OMA.S_wp_grand_riemann_hypothesis
open NumberField IsDedekindDomain

/-- Factor a polynomial of degree at most n with constant coefficient one,
counting roots with multiplicity and permitting zero parameters. -/
def H1 : Prop :=
  forall (n : Nat) (b : Nat -> Complex), b 0 = 1 ->
    Exists fun A : Multiset Complex => A.card = n /\
      forall X : Complex, (Finset.range (n + 1)).sum (fun k => b k * X ^ k) =
        (A.map (fun a => 1 - a * X)).prod

/-- Construct the pole-cleared function from the normalized local parameters.
The multiset T keeps every polar shift with its multiplicity. -/
def H2 : Prop :=
  forall (K : Type) [Field K] [NumberField K] (n : Nat), 2 <= n ->
  forall (f : GLA K n -> Complex) (w : Units (Adeles K) -> Complex), IsUnitaryCuspForm f w ->
  forall (S : Finset (HeightOneSpectrum (RingOfIntegers K)))
    (c : HeightOneSpectrum (RingOfIntegers K) -> Nat -> Complex),
    (forall v, Not (Membership.mem S v) -> IsSphericalHeckeEigenformAt f v (c v)) ->
    forall A : {v // Not (Membership.mem S v)} -> Multiset Complex,
    (forall v, (A v).card = n /\ forall X : Complex,
      let q := Ideal.absNorm v.val.asIdeal
      (Finset.range (n + 1)).sum (fun k => (-1 : Complex) ^ k * c v.val k *
        (q : Complex) ^ (-(((k * (n - k) : Nat) : Complex) / 2)) * X ^ k) =
        ((A v).map (fun a => 1 - a * X)).prod) ->
    Exists fun T : Multiset Real => Exists fun H : Complex -> Complex =>
      DifferentiableOn Complex H {z | 0 < z.re} /\
      (forall z : Complex, 0 < z.re -> H z = 0 -> z.re = 1 / 2) /\
      forall z : Complex, 1 < z.re ->
        HasProd (fun v => Inv.inv ((A v).map (fun a =>
          1 - a * (Ideal.absNorm v.val.asIdeal : Complex) ^ (-z))).prod)
          (H z / (T.map (fun t : Real => z - 1 - (t : Complex) * Complex.I)).prod)

theorem poles_diff (T : Multiset Real) : Differentiable Complex
    (fun z => (T.map (fun t : Real => z - 1 - (t : Complex) * Complex.I)).prod) := by
  induction T using Multiset.induction_on with
  | empty => exact differentiable_const _
  | cons t T ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact ((differentiable_id.sub_const _).sub_const _).mul ih

private theorem poles_nonzero (T : Multiset Real) (z : Complex) (hz : 1 < z.re) :
    Not ((T.map (fun t : Real => z - 1 - (t : Complex) * Complex.I)).prod = 0) := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons t T ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    refine mul_ne_zero ?_ ih
    intro e
    have er := congrArg Complex.re e
    simp at er
    linarith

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

theorem main : H1 → H2 → OMA.R_wp_grand_riemann_hypothesis_R1.H2 := by
  intro factor critical K _ _ n hn f w hf S c hc normed F E hF hp s hsE hs hzero _
  let V := {v // Not (Membership.mem S v)}
  let q (v : V) := Ideal.absNorm v.val.asIdeal
  let b (v : V) (k : Nat) := (-1 : Complex) ^ k * c v.val k *
    (q v : Complex) ^ (-(((k * (n - k) : Nat) : Complex) / 2))
  have b0 : forall v, b v 0 = 1 := by
    intro v
    simp [b, (normed v.val v.property).1]
  choose A hA using fun v => factor n (b v) (b0 v)
  have cert := critical K n hn f w hf S c hc A hA
  let ht := cert.choose_spec
  let H := ht.choose
  have hd := ht.choose_spec
  let D (z : Complex) := (cert.choose.map (fun t : Real => z - 1 - (t : Complex) * Complex.I)).prod
  have agree : forall z : Complex, 1 < z.re -> F z = H z / D z := by
    intro z hz
    rw [hp z hz]
    change partialLFunction K n S c z = ht.choose z / D z
    refine Eq.trans ?_ (hd.2.2 z hz).tprod_eq
    unfold partialLFunction
    apply tprod_congr
    intro v
    change localFactor n (q v) (c v.val) z =
      Inv.inv ((A v).map (fun a => 1 - a * (q v : Complex) ^ (-z))).prod
    rw [<- (hA v).2 ((q v : Complex) ^ (-z))]
    unfold localFactor
    congr 1
    refine Finset.sum_congr rfl ?_
    intro k _
    have hq0 : Not ((q v : Complex) = 0) :=
      Nat.cast_ne_zero.mpr ((Ideal.absNorm_eq_zero_iff (I := v.val.asIdeal)).not.mpr v.val.ne_bot)
    unfold b
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hq0, <- mul_neg, Complex.cpow_nat_mul]
    ring
  have hs0 : 0 < s.re := by linarith
  have eqn := continue_product E F H D (poles_diff cert.choose)
    (poles_nonzero cert.choose) hF hd.1 agree s hs0 hsE
  rw [hzero, zero_mul] at eqn
  exact (ne_of_gt hs) (hd.2.1 s hs0 eqn.symm)

end OMA.R_wp_grand_riemann_hypothesis_R1_H2_R2
