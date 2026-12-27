import OMAReductions.R_RiemannHypothesis_beurling_nyman_criterion_rhs_R2

-- Reduction RiemannHypothesis.beurling_nyman_criterion_rhs.R2.H2.R1 of step RiemannHypothesis.beurling_nyman_criterion_rhs.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_RiemannHypothesis_beurling_nyman_criterion_rhs_R2_H2_R1

open Set MeasureTheory Filter RiemannHypothesis
open scoped ENNReal Topology BigOperators

-- Vanishing moments on initial intervals determine the lower restriction.
private lemma moments {μ : Measure ℝ} [IsFiniteMeasure μ] (g : Lp ℝ 2 μ)
    (mom : ∀ a ≤ (1/2 : ℝ), (∫ x in Iic a, g x ∂μ) = 0) :
    ∀ᵐ x ∂μ, x ∈ Iic (1/2 : ℝ) → g x = 0 := by
  let ν := μ.restrict (Iic (1/2 : ℝ))
  have gi : Integrable g ν := ((Lp.memLp g).integrable (by norm_num)).integrableOn
  have z : (∫ x, g x ∂ν) = 0 := mom _ le_rfl
  have gz : (fun x => g x) =ᵐ[ν] 0 := by
    apply gi.ae_eq_zero_of_forall_setIntegral_eq_zero
    intro s hs _
    refine MeasurableSpace.induction_on_inter
      (C := fun s _ => (∫ x in s, g x ∂ν) = 0)
      ((BorelSpace.measurable_eq (α := ℝ)).trans (borel_eq_generateFrom_Iic ℝ))
      isPiSystem_Iic ?_ ?_ ?_ ?_ s hs
    · simp
    · rintro _ ⟨t, rfl⟩
      dsimp only [ν]
      rw [Measure.restrict_restrict measurableSet_Iic,Iic_inter_Iic]
      exact mom _ inf_le_right
    · intro t ht h0
      rw [setIntegral_compl ht gi,z,h0,sub_zero]
    · intro f hd hm he
      rw [integral_iUnion hm hd gi.integrableOn]
      simp only [he,tsum_zero]
  exact (ae_restrict_iff' measurableSet_Iic).mp gz

lemma lower_density {μ : Measure ℝ} [IsFiniteMeasure μ]
    (W : Submodule ℝ (Lp ℝ 2 μ))
    (approx : ∀ a ≤ (1/2 : ℝ), indicatorConstLp (μ := μ) 2 (measurableSet_Iic (a := a))
      (measure_ne_top μ _) (1:ℝ) ∈ closure (W : Set (Lp ℝ 2 μ)))
    (f : Lp ℝ 2 μ) (hf : ∀ᵐ x ∂μ, x ∈ Ioi (1/2 : ℝ) → f x = 0) :
    f ∈ closure (W : Set (Lp ℝ 2 μ)) := by
  change f ∈ W.topologicalClosure
  rw [← W.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  intro g hg
  have mom : ∀ a ≤ (1/2 : ℝ), (∫ x in Iic a, g x ∂μ) = 0 := by
    intro a ha
    have m := approx a ha
    change _ ∈ W.topologicalClosure at m
    rw [← W.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal] at m
    have h := inner_eq_zero_symm.mp (m g hg)
    rw [L2.inner_indicatorConstLp_eq_setIntegral_inner] at h
    simpa using h
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [moments g mom,hf] with x hx hy
  rcases le_or_gt x (1/2) with h | h
  · simp [hx h]
  · simp [hy h]

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/302146
-- Credit: @bigdegenenergy for the next two private lemmas from the parent.
private lemma sum_ae (n : ℕ) (c θ : Fin n → ℝ) :
    ⇑(fractScalarInvSumL2 n c θ) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      fun x => ∑ i, c i * fractScalarInv (θ i) x := by
  classical
  unfold fractScalarInvSumL2
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h (i : Fin n) :
      ⇑(c i • (fractScalarInv_memLp2 (θ i)).toLp _) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
        fun x => c i * fractScalarInv (θ i) x := by
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [(fractScalarInv_memLp2 (θ i)).coeFn_toLp] with x hx
    change c i * _ = _
    rw [hx]
  filter_upwards [ae_all_iff.mpr h] with x hx
  simp only [Finset.sum_apply, hx]

private lemma exists_submodule :
    ∃ W : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) 1))),
    (W : Set _) = { fractScalarInvSumL2 n c θ | (n) (c) (θ)
      (_hθ : ∀ ν, θ ν ∈ Ioc 0 1) (_h : ∑ ν, c ν * θ ν = 0) } := by
  classical
  refine ⟨{ carrier := _, zero_mem' := ?zero, add_mem' := ?add, smul_mem' := ?smul }, rfl⟩
  case zero =>
    refine ⟨0, Fin.elim0, Fin.elim0, (fun i => Fin.elim0 i), by simp, ?_⟩
    simp [fractScalarInvSumL2]
  case add =>
    rintro _ _ ⟨n, c, θ, hθ, hc, rfl⟩ ⟨m, d, τ, hτ, hd, rfl⟩
    refine ⟨n + m, Fin.append c d, Fin.append θ τ, ?_, ?_, ?_⟩
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa using hθ j
      · simpa using hτ j
    · simp [Fin.sum_univ_add, hc, hd]
    · simp [fractScalarInvSumL2, Fin.sum_univ_add]
  case smul =>
    rintro r _ ⟨n, c, θ, hθ, hc, rfl⟩
    refine ⟨n, (fun i => r * c i), θ, hθ, ?_, ?_⟩
    · simp only [mul_assoc, ← Finset.mul_sum, hc, mul_zero]
    · simp [fractScalarInvSumL2, Finset.smul_sum, mul_smul]
-- Balancing against the parameter a leaves a function constant on
-- each interval (a/(k+2), a/(k+1)].

private lemma one_pair (a x : ℝ) (n : ℕ) :
    fractScalarInv (a / n) x - fractScalarInv a x / n =
      Int.fract ((⌊a / x⌋ : ℤ) / (n:ℝ)) := by
  unfold fractScalarInv Int.fract
  rw [div_right_comm a (n:ℝ) x,Int.floor_div_natCast,Int.floor_div_natCast,Int.floor_intCast]
  ring

private lemma lift_grid {a : ℝ} (ha : 0 < a) (hu : a ≤ 1)
    {N : ℕ} (w : Fin N → ℝ) :
    let μ := volume.restrict (Ioc (0 : ℝ) 1)
    ∃ v : Lp ℝ 2 μ,
      v ∈ { fractScalarInvSumL2 n c θ | (n) (c) (θ)
        (_hθ : ∀ ν, θ ν ∈ Ioc 0 1) (_h : ∑ ν, c ν * θ ν = 0) } ∧
      ∀ᵐ x ∂μ, v x = -∑ i, w i * Int.fract ((⌊a / x⌋ : ℤ) / (↑(i.val+1) : ℝ)) := by
  intro μ
  let c : Fin (N+1) → ℝ := Fin.cons (∑ i, w i / ↑(i.val+1)) (fun i => -w i)
  let θ : Fin (N+1) → ℝ := Fin.cons a (fun i => a / ↑(i.val+1))
  refine ⟨fractScalarInvSumL2 (N+1) c θ, ⟨N+1,c,θ,?_,?_,rfl⟩,?_⟩
  · intro i
    refine Fin.cases (by simpa [θ] using (show a ∈ Ioc (0:ℝ) 1 from ⟨ha,hu⟩)) ?_ i
    intro j
    simp only [θ, Fin.cons_succ, mem_Ioc]
    exact ⟨by positivity, (div_le_self ha.le (by norm_cast;omega)).trans hu⟩
  · rw [Fin.sum_univ_succ]
    simp only [c,θ,Fin.cons_zero,Fin.cons_succ,Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by ring
  · filter_upwards [sum_ae (N+1) c θ] with x hx
    rw [hx,Fin.sum_univ_succ]
    simp only [c,θ,Fin.cons_zero,Fin.cons_succ,Finset.sum_mul]
    rw [← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← one_pair]
    ring

private lemma shell_integral (a : ℝ) (ha : 0 < a) (q : ℕ → ℝ)
    (E : ℝ → ℝ) (hi : IntegrableOn E (Ioc 0 a))
    (he : ∀ k : ℕ, ∀ x ∈ Ioc (a / ((k:ℝ)+2)) (a / ((k:ℝ)+1)), E x = q k)
    (K : ℕ) :
    (∫ x in Ioc (a / ((K:ℝ)+1)) a, E x) =
      a * ∑ k ∈ Finset.range K, q k / (((k:ℝ)+1)*((k:ℝ)+2)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h0 : 0 < a / ((K:ℝ)+2) := by positivity
    have h1 : a / ((K:ℝ)+2) ≤ a / ((K:ℝ)+1) :=
      div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)
    have h2 : a / ((K:ℝ)+1) ≤ a := div_le_self ha.le (by simp)
    have eq : (∫ x in Ioc (a / ((K:ℝ)+2)) (a / ((K:ℝ)+1)), E x) =
        a * (q K / (((K:ℝ)+1)*((K:ℝ)+2))) := by
      rw [setIntegral_congr_fun measurableSet_Ioc (show EqOn E (fun _ => q K)
        (Ioc (a / ((K:ℝ)+2)) (a / ((K:ℝ)+1))) from fun x hx => he K x hx)]
      rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr h1), smul_eq_mul]
      field_simp
      ring
    rw [Nat.cast_succ,show (K:ℝ)+1+1 = K+2 by ring,← Ioc_union_Ioc_eq_Ioc h1 h2,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hi.mono_set (Ioc_subset_Ioc h0.le h2))
        (hi.mono_set (Ioc_subset_Ioc (h0.le.trans h1) le_rfl)),
      eq,ih,Finset.sum_range_succ]
    ring

private lemma cut_bound (a : ℝ) (ha : 0 < a) (hu : a ≤ 1) (q : ℕ → ℝ)
    (E : ℝ → ℝ) (hi : IntegrableOn E (Ioc 0 1))
    (he : ∀ k : ℕ, ∀ x ∈ Ioc (a / ((k:ℝ)+2)) (a / ((k:ℝ)+1)), E x = q k)
    (hz : ∀ x ∈ Ioc a 1, E x = 0)
    (D : ℝ) (hd : ∀ x ∈ Ioc 0 a, E x ≤ D) (K : ℕ) :
    (∫ x in Ioc 0 1, E x) ≤ a * (D / ((K:ℝ)+1) +
      ∑ k ∈ Finset.range K, q k / (((k:ℝ)+1)*((k:ℝ)+2))) := by
  have hp : 0 < a / ((K:ℝ)+1) := by positivity
  have hu' : a / ((K:ℝ)+1) ≤ a := div_le_self ha.le (by simp)
  have mid := hi.mono_set (Ioc_subset_Ioc (le_refl 0) hu)
  have zero : (∫ x in Ioc a 1, E x) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioc (show EqOn E (fun _ => 0) (Ioc a 1)
      from fun x hx => hz x hx)]
    simp
  have small := mid.mono_set (Ioc_subset_Ioc le_rfl hu')
  have bd : (∫ x in Ioc 0 (a / ((K:ℝ)+1)), E x) ≤ a * (D / ((K:ℝ)+1)) := by
    refine (setIntegral_mono_on small (integrableOn_const (C := D) (μ := volume) (s := Ioc 0 (a / ((K:ℝ)+1))) (by simp [Real.volume_Ioc])) measurableSet_Ioc
      (fun x hx => hd x ⟨hx.1,hx.2.trans hu'⟩)).trans_eq ?_
    rw [setIntegral_const, Real.volume_real_Ioc,sub_zero,max_eq_left hp.le,smul_eq_mul]
    ring
  rw [← Ioc_union_Ioc_eq_Ioc ha.le hu,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc mid
      (hi.mono_set (Ioc_subset_Ioc ha.le le_rfl)),zero,add_zero,
    ← Ioc_union_Ioc_eq_Ioc hp.le hu',
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc small
      (mid.mono_set (Ioc_subset_Ioc hp.le le_rfl)),
    shell_integral a ha q E mid he,mul_add]
  exact add_le_add_left bd _

private lemma grid_error {a : ℝ} (ha : 0 < a) (hu : a ≤ 1)
    {N : ℕ} (w : Fin N → ℝ) (K : ℕ) :
    let μ := volume.restrict (Ioc (0 : ℝ) 1)
    let e := indicatorConstLp (μ := μ) 2 (measurableSet_Iic (a := a)) (measure_ne_top μ _) (1:ℝ)
    let R := fun k : ℕ => 1 + ∑ i, w i * Int.fract (((k:ℝ)+1) / (↑(i.val+1):ℝ))
    ∃ v : Lp ℝ 2 μ,
      v ∈ { fractScalarInvSumL2 n c θ | (n) (c) (θ)
        (_hθ : ∀ ν, θ ν ∈ Ioc 0 1) (_h : ∑ ν, c ν * θ ν = 0) } ∧
      dist e v ^ 2 ≤ a * ((1 + ∑ i, |w i|)^2 / ((K:ℝ)+1) +
        ∑ k ∈ Finset.range K, R k ^ 2 / (((k:ℝ)+1)*((k:ℝ)+2))) := by
  intro μ e R
  obtain ⟨v,hv,ev⟩ := lift_grid ha hu w
  refine ⟨v,hv,?_⟩
  let T := fun x : ℝ => ∑ i, w i * Int.fract ((⌊a / x⌋ : ℤ) / (↑(i.val+1) : ℝ))
  let E := fun x : ℝ => ((Iic a).indicator (fun _ => (1:ℝ)) x + T x)^2
  have ee : ⇑e =ᵐ[μ] (Iic a).indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  have eq : (fun x => inner ℝ ((e-v) x) ((e-v) x)) =ᵐ[μ] E := by
    filter_upwards [ee,ev,Lp.coeFn_sub e v] with x he h hx
    change v x = -T x at h
    simp only [hx, Pi.sub_apply,he,h,sub_neg_eq_add,E]
    rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  have hi : IntegrableOn E (Ioc 0 1) := (L2.integrable_inner (𝕜 := ℝ) (e-v) (e-v)).congr eq
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def,integral_congr_ae eq]
  apply cut_bound a ha hu (fun k => R k ^ 2) E hi
  · intro k x hx
    have hx0 := lt_trans (by positivity : 0 < a / ((k:ℝ)+2)) hx.1
    have hx1 := hx.2.trans (div_le_self ha.le (by simp))
    have he : ⌊a / x⌋ = ((k:ℤ)+1) := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor
      · rw [le_div_iff₀ hx0,mul_comm]
        exact (le_div_iff₀ (by positivity : (0:ℝ)< k+1)).mp hx.2
      · rw [div_lt_iff₀ hx0,mul_comm,show (k:ℝ)+1+1=k+2 by ring]
        exact (div_lt_iff₀ (by positivity : (0:ℝ)< k+2)).mp hx.1
    simp only [E,T,indicator_of_mem (show x ∈ Iic a from hx1),he,Int.cast_add,Int.cast_natCast,
      Int.cast_one,R]
  · intro x hx
    have h0 : ⌊a / x⌋ = 0 := by
      rw [Int.floor_eq_iff]
      have : 0 < x := ha.trans hx.1
      push_cast
      exact ⟨by positivity,by simpa using (div_lt_one this).mpr hx.1⟩
    simp [E,T,not_le.mpr hx.1,h0]
  · intro x hx
    have b : |T x| ≤ ∑ i, |w i| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro i _
      rw [abs_mul]
      apply mul_le_of_le_one_right (abs_nonneg _)
      rw [abs_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le
    rw [show E x = (1+T x)^2 by
      simp only [E,indicator_of_mem (show x ∈ Iic a from hx.2)]]
    have q := (abs_add_le 1 (T x)).trans (add_le_add_right b |1|)
    rw [abs_one] at q
    exact sq_le_sq.mpr (q.trans (le_abs_self _))

private lemma combine (e r : ℕ → ℝ) (K : ℕ) (η : ℝ)
    (he : ∑ k ∈ Finset.range K, (e k)^2 / (((k:ℝ)+1)*((k:ℝ)+2)) ≤ η)
    (hr : ∑ k ∈ Finset.range K, (r k - e k)^2 / (((k:ℝ)+1)*((k:ℝ)+2)) ≤ η) :
    ∑ k ∈ Finset.range K, (r k)^2 / (((k:ℝ)+1)*((k:ℝ)+2)) ≤ 4*η := by
  refine le_trans ?_ (show 2*(∑ k ∈ Finset.range K, (e k)^2 / (((k:ℝ)+1)*((k:ℝ)+2))) +
    2*(∑ k ∈ Finset.range K, (r k - e k)^2 / (((k:ℝ)+1)*((k:ℝ)+2))) ≤ 4*η by linarith)
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro k _
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [sq_nonneg (r k - 2*e k)]

private lemma tiny (D : ℝ) {η : ℝ} (h : 0 < η) :
    ∃ K : ℕ, D / ((K:ℝ)+1) ≤ η := by
  obtain ⟨K,hK⟩ := exists_nat_gt (D / η)
  refine ⟨K,(div_le_iff₀ (by positivity : (0:ℝ)< K+1)).mpr ?_⟩
  have e := (div_lt_iff₀ h).mp hK
  nlinarith

-- Two discrete counterparts of the smoothing and truncation terms in
-- Balazard and de Roton, arXiv 0812.1689, section 2. The estimates below
-- are hypotheses. Neither the Riemann hypothesis nor any external theorem
-- is imported as a proof of either estimate.
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧
    let w := fun n : ℕ => (ArithmeticFunction.moebius (n+1) : ℝ) / ((n:ℝ)+1)^δ
    let u := fun (k n : ℕ) => w n * Int.fract (((k:ℝ)+1) / (↑(n+1):ℝ))
    let e := fun k : ℕ => 1 + ∑' n, u k n
    ∀ K : ℕ, ∑ k ∈ Finset.range K, (e k)^2 / (((k:ℝ)+1)*((k:ℝ)+2)) ≤ η

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/2 →
    let w := fun n : ℕ => (ArithmeticFunction.moebius (n+1) : ℝ) / ((n:ℝ)+1)^δ
    let u := fun (k n : ℕ) => w n * Int.fract (((k:ℝ)+1) / (↑(n+1):ℝ))
    let e := fun k : ℕ => 1 + ∑' n, u k n
    ∀ η : ℝ, 0 < η → ∃ N : ℕ,
      let r := fun k : ℕ => 1 + ∑ i : Fin N, u k i.val
      ∀ K : ℕ, ∑ k ∈ Finset.range K, (r k - e k)^2 / (((k:ℝ)+1)*((k:ℝ)+2)) ≤ η

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_beurling_nyman_criterion_rhs_R2.H2 := by
  intro smooth trunc
  unfold OMA.R_RiemannHypothesis_beurling_nyman_criterion_rhs_R2.H2
  intro μ f hf
  obtain ⟨W,hW⟩ := exists_submodule
  rw [← hW]
  refine lower_density W ?_ f hf
  intro a ha
  let eₐ := indicatorConstLp (μ := μ) 2 (measurableSet_Iic (a := a))
    (measure_ne_top μ _) (1:ℝ)
  change eₐ ∈ closure (W : Set (Lp ℝ 2 μ))
  by_cases pos : 0 < a
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    let η := ε^2 / 6
    have small : 0 < η := by dsimp [η]; positivity
    obtain ⟨δ,pδ,dδ,hδ⟩ := smooth η small
    let w := fun n : ℕ => (ArithmeticFunction.moebius (n+1) : ℝ) / ((n:ℝ)+1)^δ
    let u := fun (k n : ℕ) => w n * Int.fract (((k:ℝ)+1) / (↑(n+1):ℝ))
    let e := fun k : ℕ => 1 + ∑' n, u k n
    obtain ⟨N,hN⟩ := trunc δ pδ dδ η small
    let r := fun k : ℕ => 1 + ∑ i : Fin N, u k i.val
    let D := (1 + ∑ i : Fin N, |w i.val|)^2
    obtain ⟨K,hK⟩ := tiny D small
    have total := combine e r K η (hδ K) (hN K)
    obtain ⟨v,hv,bound⟩ := grid_error pos (by linarith) (fun i : Fin N => w i.val) K
    refine ⟨v,by rw [hW];exact hv,?_⟩
    change dist eₐ v ^ 2 ≤ a * (D / ((K:ℝ)+1) +
      ∑ k ∈ Finset.range K, r k ^ 2 / (((k:ℝ)+1)*((k:ℝ)+2))) at bound
    have le : dist eₐ v ^ 2 ≤ 5*η := calc
      _ ≤ a * (η + 4*η) := bound.trans (mul_le_mul_of_nonneg_left (add_le_add hK total) pos.le)
      _ ≤ 1 * (η + 4*η) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
    dsimp [η] at le
    nlinarith [dist_nonneg (x := eₐ) (y := v)]
  · have hz : eₐ = 0 := by
      apply Lp.ext
      have h : ⇑eₐ =ᵐ[μ] (Iic a).indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
      filter_upwards [h,Lp.coeFn_zero ℝ 2 μ,ae_restrict_mem (μ := volume)
        (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with x hx h0 hm
      have nx : x ∉ Iic a := not_le.mpr ((not_lt.mp pos).trans_lt hm.1)
      simp only [hx,indicator_of_notMem nx,h0,Pi.zero_apply]
    rw [hz]
    exact subset_closure W.zero_mem

end OMA.R_RiemannHypothesis_beurling_nyman_criterion_rhs_R2_H2_R1
