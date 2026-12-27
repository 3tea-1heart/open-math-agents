import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H1.R1.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R4.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H2_R2

/-
Meromorphic continuation from two finite-sum estimates, uniformly in the
degree of the field. No modularity over a mixed-signature field is assumed.

The second estimate permits a different finite Dirichlet polynomial on
each half-plane Re(s) > -m. Its product with the original series has
coefficients given by Dirichlet convolution. Only a single order of decay
is required at each stage. The multiplier may have zeros, so division
can leave poles. It need not work on the next larger half-plane.

The proof bounds the part beyond the moving cutoff by the absolute
series at 2, constructs the numerator by a Mellin transform, and divides
out the multiplier. On the original half-plane we restore the given
values even at zeros of the multiplier. Elsewhere agreement of punctured
germs suffices to patch the countably many local quotients.

The elementary heat-kernel estimates adapt my degree-one argument
in PR 385154. This version uses only one decay order at a time.
-/

open Filter Asymptotics MeasureTheory
open scoped Topology

/-- Growth of the absolute mass in an initial interval. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], 1 < Module.finrank ℚ K →
    ∀ r : ℝ, 3/2 < r →
      (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ‖(E.LFunction k : ℂ)‖) =O[atTop]
        fun n ↦ (n:ℝ)^r

/-- Cancellation to order m in a finite exponential sum after
a finite convolution. Nonvanishing at 2 excludes the zero multiplier. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], 1 < Module.finrank ℚ K →
    ∀ m : ℕ, ∃ c : ℕ → ℂ, (Function.support c).Finite ∧ LSeries c 2 ≠ 0 ∧
      (fun y : ℝ ↦ ∑ n ∈ Finset.range ⌈1 / y^2⌉₊,
        LSeries.convolution c (fun j ↦ (E.LFunction j : ℂ)) n *
          (Real.exp (-n*y) : ℂ)) =O[𝓝[>] 0] fun y ↦ y^m

/-- Equality on a right half-plane forces equal germs on the intersection. -/
lemma agree {m n : ℕ} {f g : ℂ → ℂ}
    (hf : MeromorphicOn f {s : ℂ | -(m : ℝ) < s.re})
    (hg : MeromorphicOn g {s : ℂ | -(n : ℝ) < s.re})
    (he : ∀ s : ℂ, 3/2 < s.re → f s = g s)
    {x : ℂ} (hm : -(m:ℝ) < x.re) (hn : -(n:ℝ) < x.re) :
    f =ᶠ[𝓝[≠] x] g := by
  let r := max (-(m:ℝ)) (-(n:ℝ))
  let U := {s : ℂ | r < s.re}
  have h : MeromorphicOn (f-g) U := by
    intro s (hs : r < s.re)
    exact (hf s (max_lt_iff.mp hs).1).sub (hg s (max_lt_iff.mp hs).2)
  have at2 : meromorphicOrderAt (f-g) 2 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((Complex.isOpen_re_gt (3 / 2)).mem_nhds
      (show (2:ℂ) ∈ {z : ℂ | 3/2 < z.re} by norm_num))] with s hs
    exact sub_eq_zero.mpr (he s hs)
  rw [eventuallyEq_iff_sub]
  change ∀ᶠ z in 𝓝[≠] x, (f-g) z = 0
  rw [←meromorphicOrderAt_eq_top_iff]
  by_contra ht
  exact h.meromorphicOrderAt_ne_top_of_isPreconnected (convex_halfSpace_re_gt r).isPreconnected
    (show x ∈ U from max_lt hm hn) (show (2:ℂ) ∈ U by
      change max _ _ < (2:ℂ).re
      rw [max_lt_iff]
      norm_num
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) n]) ht at2

/-- Choose an index with a unit of slack. Near any point only finitely many
indices occur, and all their domains contain the point. -/
lemma assemble (F : ℂ → ℂ)
    (h : ∀ m : ℕ, ∃ g : ℂ → ℂ,
      MeromorphicOn g {s : ℂ | -(m:ℝ) < s.re} ∧ ∀ s : ℂ, 3/2 < s.re → g s = F s) :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3/2 < s.re → L s = F s := by
  classical
  choose g mer eq using h
  have pick (x : ℂ) : ∃ m : ℕ, 1-x.re < (m:ℝ) := exists_nat_gt _
  let k (x : ℂ) := Nat.find (pick x)
  have pk (x : ℂ) : 1-x.re < (k x : ℝ) := Nat.find_spec (pick x)
  refine ⟨fun x ↦ g (k x) x, ?_, fun s hs ↦ eq _ s hs⟩
  intro x
  obtain ⟨M,hM⟩ := exists_nat_gt (2-x.re)
  have hx : -(M:ℝ) < x.re := by linarith
  have near : ∀ᶠ y in 𝓝[≠] x, x.re-1 < y.re ∧ y.re < x.re+1 := by
    exact mem_nhdsWithin_of_mem_nhds ((Complex.isOpen_re_gt (x.re-1)).inter
      (Complex.isOpen_re_lt (x.re+1)) |>.mem_nhds (show x ∈ _ from ⟨by dsimp;linarith,by dsimp;linarith⟩))
  have all : ∀ᶠ y in 𝓝[≠] x, ∀ n ∈ Finset.range (M+1), -(n:ℝ) < x.re → g M y = g n y := by
    rw [Filter.eventually_all_finset]
    intro n hn
    by_cases hnx : -(n:ℝ) < x.re
    · exact (agree (mer M) (mer n) (fun z hz ↦ (eq M z hz).trans (eq n z hz).symm)
        hx hnx).mono (fun y e _ ↦ e)
    · exact Eventually.of_forall (fun _ he ↦ (hnx he).elim)
  apply (mer M x hx).congr
  filter_upwards [near,all] with y hy ha
  have hyM : k y ≤ M := Nat.find_min' (pick y) (by linarith [hy.1] : 1-y.re < (M:ℝ))
  exact ha (k y) (Finset.mem_range.mpr (Nat.lt_succ_of_le hyM)) (by linarith [pk y, hy.2])

lemma finite_conv {c : ℕ → ℂ} (hc : (Function.support c).Finite) (s : ℂ) :
    LSeriesSummable c s := by
  apply summable_of_ne_finset_zero (s:=hc.toFinset)
  intro n hn
  have h : c n = 0 := by simpa [Function.mem_support] using hn
  simp [LSeries.term_def,h]

lemma poly_entire {c : ℕ → ℂ} (hc : (Function.support c).Finite) :
    Differentiable ℂ (LSeries c) := by
  intro s
  have h := (finite_conv hc ((s.re-1:ℝ):ℂ)).abscissaOfAbsConv_le
  apply (LSeries_hasDerivAt _).differentiableAt
  exact h.trans_lt (EReal.coe_lt_coe_iff.mpr (by simp))

lemma nonzero_near {D : ℂ → ℂ} (hD : Differentiable ℂ D) (h2 : D 2 ≠ 0) (x : ℂ) :
    ∀ᶠ z in 𝓝[≠] x, D z ≠ 0 := by
  have ne : meromorphicOrderAt D 2 ≠ ⊤ := by
    rw [ne_eq,meromorphicOrderAt_eq_top_iff]
    intro h
    exact h2 (tendsto_nhds_unique (hD.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (show (fun _ ↦ (0:ℂ)) =ᶠ[𝓝[≠] (2:ℂ)] D from
        h.mono (fun z hz ↦ hz.symm))))
  have mer : MeromorphicOn D Set.univ := fun z _ ↦ (hD.analyticAt z).meromorphicAt
  have nd := mer.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ 2) (Set.mem_univ x) ne
  rw [ne_eq,meromorphicOrderAt_eq_top_iff] at nd
  exact (mer x (Set.mem_univ x)).eventually_eq_zero_or_eventually_ne_zero.resolve_left nd

/-- The quotient can be patched even at zeros on the original half-plane. -/
lemma divide_patch (m : ℕ) (F N D : ℂ → ℂ)
    (numerator : MeromorphicOn N {s : ℂ | -(m:ℝ) < s.re})
    (denom : Differentiable ℂ D) (hne : D 2 ≠ 0)
    (he : ∀ s : ℂ, 3/2 < s.re → N s = D s * F s) :
    ∃ L : ℂ → ℂ, MeromorphicOn L {s : ℂ | -(m:ℝ) < s.re} ∧
      ∀ s : ℂ, 3/2 < s.re → L s = F s := by
  refine ⟨fun s ↦ if 3/2 < s.re then F s else N s / D s, ?_, ?_⟩
  · intro x hx
    have H : MeromorphicAt (fun z ↦ N z / D z) x :=
      (numerator x hx).div (denom.analyticAt x).meromorphicAt
    apply H.congr
    filter_upwards [nonzero_near denom hne x] with z hz
    by_cases hs : 3/2 < z.re
    · simp only [if_pos hs,he z hs]
      exact mul_div_cancel_left₀ _ hz
    · exact (if_neg hs).symm
  · intro s hs
    exact if_pos hs

lemma exp_pow (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    x^m * Real.exp (-x) ≤ m.factorial := by
  rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos x)]
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < (m.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp x hx m)

lemma kernel (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    x^2 * Real.exp (-x*y) ≤ 2/y^2 := by
  rw [le_div_iff₀ (by positivity)]
  have h := exp_pow (x*y) (by positivity) 2
  norm_num [Nat.factorial,neg_mul] at h
  rw [neg_mul]
  linarith

lemma far (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    x^2 * Real.exp (-x*y) ≤ 8*Real.exp (-(1/2)*y) := by
  have h : -x*y ≤ -x*(1/2)+(-(1/2))*y := by nlinarith
  have hz : x^2 * Real.exp (-x*(1/2)) ≤ 8 := by
    convert kernel x (1/2) (by linarith) (by norm_num) using 1
    norm_num
  calc
    _ ≤ x^2 * Real.exp (-x*(1/2)+(-(1/2))*y) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (sq_nonneg _)
    _ ≤ _ := by rw [Real.exp_add,←mul_assoc];gcongr

/-- For x ≥ y⁻² the exponential absorbs an arbitrary power of y⁻¹. -/
lemma small_tail (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (h : 1 ≤ x*y^2) (m : ℕ) :
    x^2 * Real.exp (-x*y) ≤ ((m+4).factorial:ℝ)*y^m := by
  have hle : x ≤ (x*y)^2 := by
    calc
      x = x*1 := by ring
      _ ≤ x*(x*y^2) := by gcongr
      _ = _ := by ring
  have hpow : 1 ≤ (x*y^2)^m := one_le_pow₀ h
  calc
    _ ≤ ((x*y)^2)^2 * Real.exp (-x*y) * (x*y^2)^m := by
      apply le_trans _ (le_mul_of_one_le_right (by positivity) hpow)
      gcongr
    _ = ((x*y)^(m+4) * Real.exp (-(x*y))) * y^m := by
      rw [pow_add,show x*y^2=x*y*y by ring,mul_pow (x*y) y m,neg_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (exp_pow _ (by positivity) _) (by positivity)

lemma weight (a : ℕ → ℂ) (a0 : a 0 = 0) (n : ℕ) (y B : ℝ)
    (h : (n:ℝ)^2 * Real.exp (-n*y) ≤ B) :
    ‖a n * (Real.exp (-n*y) : ℂ)‖ ≤ ‖LSeries.term a 2 n‖ * B := by
  by_cases hn : n=0
  · simp [hn,a0]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    LSeries.norm_term_eq,if_neg hn]
  norm_num [Real.rpow_two]
  have hn' : 0 < (n:ℝ) := by positivity
  field_simp
  rw [mul_assoc]
  rw [neg_mul] at h
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

lemma heat_sum (a : ℕ → ℂ) (a0 : a 0 = 0) (h : LSeriesSummable a 2)
    {y : ℝ} (hy : 0 < y) :
    Summable fun n ↦ a n * (Real.exp (-n*y) : ℂ) :=
  Summable.of_norm_bounded (h.norm.mul_right (2/y^2)) fun n ↦
    weight a a0 n y _ (kernel _ y (by positivity) hy)

/-- Local uniform convergence away from zero. -/
lemma heat_cont (a : ℕ → ℂ) (a0 : a 0 = 0) (h : LSeriesSummable a 2) :
    ContinuousOn (fun y : ℝ ↦ ∑' n, a n * (Real.exp (-n*y) : ℂ)) (Set.Ioi 0) := by
  intro y (hy : 0 < y)
  have hh : 0 < y/2 := by linarith
  have hc : ContinuousOn (fun z : ℝ ↦ ∑' n, a n * (Real.exp (-n*z) : ℂ)) (Set.Ioi (y/2)) := by
    apply continuousOn_tsum (fun i ↦ by fun_prop) (h.norm.mul_right (2/(y/2)^2))
    intro n t (ht : y/2 < t)
    apply weight a a0
    exact (kernel _ t (by positivity) (hh.trans ht)).trans (by gcongr)
  exact (hc.continuousAt (isOpen_Ioi.mem_nhds (by exact show y/2 < y by linarith))).continuousWithinAt

lemma heat_inf (a : ℕ → ℂ) (a0 : a 0 = 0) (h : LSeriesSummable a 2) :
    (fun y : ℝ ↦ ∑' n, a n * (Real.exp (-n*y) : ℂ)) =O[atTop]
      (fun y ↦ Real.exp (-(1/2)*y)) := by
  apply IsBigO.of_bound ((∑' n, ‖LSeries.term a 2 n‖)*8)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),mul_assoc,←tsum_mul_right]
  have sm := (heat_sum a a0 h (by linarith : 0 < y)).norm
  apply (norm_tsum_le_tsum_norm sm).trans
  apply sm.tsum_le_tsum _ (h.norm.mul_right (8*Real.exp (-(1/2)*y)))
  intro n
  by_cases hn : n=0
  · simp [hn,a0]
  exact weight a a0 n y _ (far _ _ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) hy)

/-- An explicit estimate for the omitted tail at a finite cutoff. -/
lemma truncation (a : ℕ → ℂ) (a0 : a 0 = 0) (h : LSeriesSummable a 2)
    (m N : ℕ) {y : ℝ} (hy : 0 < y) (hN : 1 ≤ (N:ℝ)*y^2) :
    ‖(∑' n, a n * (Real.exp (-n*y) : ℂ)) -
      ∑ n ∈ Finset.range N, a n * (Real.exp (-n*y) : ℂ)‖ ≤
      (∑' n, ‖LSeries.term a 2 n‖) * ((m+4).factorial * y^m) := by
  have sm := heat_sum a a0 h hy
  rw [← sm.sum_add_tsum_nat_add N,add_sub_cancel_left,←tsum_mul_right]
  have hh := (summable_nat_add_iff N).mpr sm.norm
  have hh' := h.norm.mul_right (((m+4).factorial : ℝ)*y^m)
  apply (norm_tsum_le_tsum_norm hh).trans
  have l : ∀ n : ℕ, 0 ≤ ‖LSeries.term a 2 n‖ * (((m+4).factorial : ℝ)*y^m) :=
    fun n ↦ by positivity
  rw [← hh'.sum_add_tsum_nat_add N]
  apply le_add_of_nonneg_of_le (Finset.sum_nonneg (fun i _ ↦ l i))
  apply hh.tsum_le_tsum _ ((summable_nat_add_iff N).mpr hh')
  intro n
  have lb : 1 ≤ ((n+N:ℕ):ℝ)*y^2 := hN.trans (by gcongr; try omega)
  have pos : 0 < ((n+N:ℕ):ℝ) := by
    by_contra! hl
    exact not_lt_of_ge lb ((mul_nonpos_of_nonpos_of_nonneg hl (sq_nonneg y)).trans_lt zero_lt_one)
  exact weight a a0 _ _ _ (small_tail _ _ pos hy lb m)

lemma heat_zero (a : ℕ → ℂ) (a0 : a 0 = 0) (h : LSeriesSummable a 2)
    (m : ℕ) (hcut :
      (fun y : ℝ ↦ ∑ n ∈ Finset.range ⌈1 / y^2⌉₊,
        a n * (Real.exp (-n*y) : ℂ)) =O[𝓝[>] 0] fun y ↦ y^m) :
    (fun y : ℝ ↦ ∑' n, a n * (Real.exp (-n*y) : ℂ)) =O[𝓝[>] 0] fun y ↦ y^m := by
  let g := fun y : ℝ ↦ ∑ n ∈ Finset.range ⌈1 / y^2⌉₊, a n * (Real.exp (-n*y) : ℂ)
  have er : ((fun y : ℝ ↦ ∑' n, a n * (Real.exp (-n*y) : ℂ)) - g) =O[𝓝[>] 0] fun y ↦ y^m := by
    refine IsBigO.of_bound ((∑' n, ‖LSeries.term a 2 n‖)*((m+4).factorial:ℝ)) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have py : 0 < y := hy
    dsimp only [Pi.sub_apply]
    rw [Real.norm_eq_abs,abs_of_pos (pow_pos py m),mul_assoc]
    refine truncation a a0 h m _ py ?_
    exact (div_le_iff₀ (by positivity : (0:ℝ)<y^2)).mp (Nat.le_ceil (1/y^2))
  have hc : g =O[𝓝[>] 0] fun y ↦ y^m := hcut
  simpa only [Pi.sub_apply,sub_add_cancel] using er.add hc

lemma in_half_plane (a : ℕ → ℂ) (a0 : a 0 = 0) (h : LSeriesSummable a 2)
    (m : ℕ) (hcut :
      (fun y : ℝ ↦ ∑ n ∈ Finset.range ⌈1 / y^2⌉₊,
        a n * (Real.exp (-n*y) : ℂ)) =O[𝓝[>] 0] fun y ↦ y^m) {s : ℂ} (hs : -(m:ℝ) < s.re) :
    DifferentiableAt ℂ (mellin (fun y : ℝ ↦ ∑' n, a n * (Real.exp (-n*y) : ℂ))) s := by
  refine mellin_differentiableAt_of_isBigO_rpow_exp (b := -(m:ℝ))
    (by norm_num : (0:ℝ)<1/2)
    ((heat_cont a a0 h).locallyIntegrableOn measurableSet_Ioi) (heat_inf a a0 h) ?_ (by linarith)
  simpa only [neg_neg,Real.rpow_natCast] using heat_zero a a0 h m hcut

/-- Termwise Mellin transformation in the domain of absolute convergence. -/
lemma value (a : ℕ → ℂ) (a0 : a 0 = 0) (h : LSeriesSummable a 2)
    {s : ℂ} (hs : 0 < s.re) (ha : LSeriesSummable a s) :
    mellin (fun y : ℝ ↦ ∑' n, a n * (Real.exp (-n*y) : ℂ)) s =
      Complex.Gamma s * LSeries a s := by
  have summ : Summable (fun n : ℕ ↦ ‖a n‖ / (n : ℝ)^s.re) := by
    refine ha.norm.congr ?_
    intro n
    rw [LSeries.norm_term_eq]
    by_cases hn : n=0 <;> simp [hn,a0]
  have hh := hasSum_mellin (a:=a) (p:=fun n : ℕ ↦ (n:ℝ))
    (F:=fun y : ℝ ↦ ∑' n, a n * (Real.exp (-n*y) : ℂ))
    (fun n ↦ by by_cases hn : n=0;exact Or.inl (hn ▸ a0);right;positivity)
    hs (fun _ hy ↦ (heat_sum a a0 h hy).hasSum) summ
  rw [← hh.tsum_eq, LSeries_def₀ a0, ←tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [Complex.ofReal_natCast, mul_div_assoc]

/-- The two estimates suffice for an arbitrary sequence of complex coefficients. -/
lemma continuation (a : ℕ → ℂ)
    (growth : (∀ r : ℝ, 3/2 < r →
      (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ‖a k‖) =O[atTop] fun n ↦ (n:ℝ)^r))
    (decay : (∀ m : ℕ, ∃ c : ℕ → ℂ, (Function.support c).Finite ∧ LSeries c 2 ≠ 0 ∧
      (fun y : ℝ ↦ ∑ n ∈ Finset.range ⌈1 / y^2⌉₊,
        LSeries.convolution c a n * (Real.exp (-n*y) : ℂ)) =O[𝓝[>] 0] fun y ↦ y^m)) :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3/2 < s.re → L s = LSeries a s := by
  have sm (s : ℂ) (hs : 3/2 < s.re) : LSeriesSummable a s := by
    obtain ⟨r,lr,ur⟩ := exists_between hs
    exact LSeriesSummable_of_sum_norm_bigO (growth r lr) (by linarith) ur
  apply assemble
  intro m
  obtain ⟨c, hc, nz, cut⟩ := decay m
  let b := LSeries.convolution c a
  have b0 : b 0 = 0 := LSeries.convolution_map_zero c a
  have sb (s : ℂ) (hs : 3/2 < s.re) : LSeriesSummable b s :=
    (finite_conv hc s).convolution (sm s hs)
  have hb := sb 2 (by norm_num)
  let I := mellin (fun y : ℝ ↦ ∑' n, b n * (Real.exp (-n*y) : ℂ))
  let N := fun s ↦ I s * (Complex.Gamma s)⁻¹
  let U := {s : ℂ | -(m:ℝ) < s.re}
  have hd : DifferentiableOn ℂ I U :=
    fun _ hs ↦ (in_half_plane b b0 hb m cut hs).differentiableWithinAt
  have H : MeromorphicOn N U := by
    have d : DifferentiableOn ℂ N U := hd.mul Complex.differentiable_one_div_Gamma.differentiableOn
    exact fun x hx ↦ (d.analyticOnNhd (Complex.isOpen_re_gt _) x hx).meromorphicAt
  refine divide_patch m _ N (LSeries c) H (poly_entire hc) nz ?_
  intro s hs
  have pos : 0 < s.re := by linarith
  have eq : I s = Complex.Gamma s * LSeries b s := value b b0 hb pos (sb s hs)
  change I s * (Complex.Gamma s)⁻¹ = LSeries c s * LSeries a s
  rw [eq,mul_comm (Complex.Gamma s),mul_assoc,mul_inv_cancel₀ (Complex.Gamma_ne_zero_of_re_pos pos),mul_one]
  exact LSeries_convolution' (finite_conv hc s) (sm s hs)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1.H2 := by
  intro h1 h2 K _ _ _ E _ hd
  obtain ⟨L, mer, eq⟩ := continuation (fun n ↦ (E.LFunction n : ℂ))
    (h1 K E hd) (h2 K E hd)
  exact ⟨L, mer, eq⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H2_R2
