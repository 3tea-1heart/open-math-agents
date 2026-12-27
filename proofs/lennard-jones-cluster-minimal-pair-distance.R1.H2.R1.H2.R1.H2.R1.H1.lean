import OMAReductions.R_lennard_jones_cluster_minimal_pair_distance_R1_H2_R1_H2_R1_H2_R1

-- Credit: @mattdax
-- Credit: @bigdog69-lab, @drdedge (PR #371363, the near-zero injectivity and double-pair sum helpers)
-- Source: https://arxiv.org/abs/2511.15008 (pair energy and variational setup)
namespace LJDirectionalHessian
open OMA.S_lennard_jones_cluster_minimal_pair_distance
open Finset Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

private def quad (s a b t : ℝ) : ℝ := s + 2*a*t + b*t^2
private def qdot (a b t : ℝ) : ℝ := 2*a + 2*b*t
private noncomputable def pot (s a b t : ℝ) : ℝ :=
  (quad s a b t ^ 6)⁻¹ - (quad s a b t ^ 3)⁻¹
private noncomputable def force (s a b t : ℝ) : ℝ :=
  qdot a b t * (3*(quad s a b t ^ 4)⁻¹ - 6*(quad s a b t ^ 7)⁻¹)
private noncomputable def stiffness (s a b : ℝ) : ℝ :=
  b * ((s^4)⁻¹ - 2*(s^7)⁻¹) + a^2 * (28*(s^8)⁻¹ - 8*(s^5)⁻¹)

private lemma quad_deriv (s a b t : ℝ) :
    HasDerivAt (quad s a b) (qdot a b t) t := by
  unfold quad qdot
  convert (((hasDerivAt_const t s).add ((hasDerivAt_id' t).const_mul (2*a))).add
    (((hasDerivAt_id' t).fun_pow 2).const_mul b)) using 1 <;> try rfl
  norm_num
  ring

private lemma qdot_deriv (a b t : ℝ) : HasDerivAt (qdot a b) (2*b) t := by
  unfold qdot
  convert ((hasDerivAt_id' t).const_mul (2*b)).const_add (2*a) using 1 <;> try rfl
  norm_num

private lemma pot_deriv (s a b t : ℝ) (h : quad s a b t ≠ 0) :
    HasDerivAt (pot s a b) (force s a b t) t := by
  have hq := quad_deriv s a b t
  have h6 := (hq.fun_pow 6).fun_inv (pow_ne_zero _ h)
  have h3 := (hq.fun_pow 3).fun_inv (pow_ne_zero _ h)
  convert h6.sub h3 using 1 <;> try rfl
  unfold force
  field_simp
  ring

private lemma force_deriv_zero (s a b : ℝ) (hs : s ≠ 0) :
    HasDerivAt (force s a b) (6 * stiffness s a b) 0 := by
  have hq := quad_deriv s a b 0
  have h0 : quad s a b 0 ≠ 0 := by simpa [quad]
  have h4 := ((hq.fun_pow 4).fun_inv (pow_ne_zero _ h0)).const_mul 3
  have h7 := ((hq.fun_pow 7).fun_inv (pow_ne_zero _ h0)).const_mul 6
  have hd := (qdot_deriv a b 0).mul (h4.sub h7)
  convert hd using 1 <;> try rfl
  simp [quad, qdot, stiffness, Pi.sub_apply]
  field_simp
  ring

private lemma sqdist_quad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y u v : E) (t : ℝ) :
    dist (x + t • u) (y + t • v)^2 =
      quad (dist x y^2) ⟪u-v,x-y⟫_ℝ (‖u-v‖^2) t := by
  simp only [dist_eq_norm, add_sub_add_comm, ← smul_sub, norm_add_sq_real,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, quad]
  rw [real_inner_comm (x-y) (u-v)]
  ring

private lemma pair_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y u v : E) :
    (fun t : ℝ => pairEnergy (dist (x + t • u) (y + t • v))) =
      pot (dist x y^2) ⟪u-v,x-y⟫_ℝ (‖u-v‖^2) := by
  funext t
  unfold pairEnergy pot
  rw [← sqdist_quad x y u v t]
  simp only [← pow_mul]

private lemma localMin_second_nonneg {f : ℝ → ℝ} {a : ℝ}
    (hl : IsLocalMin f 0) (hd : HasDerivAt f a 0) : 0 ≤ deriv (deriv f) 0 := by
  by_contra! hn
  have hd0 : deriv f 0 = 0 := hd.deriv.trans (hl.hasDerivAt_eq_zero hd)
  have hm := isLocalMax_of_deriv_deriv_neg hn hd0 hd.continuousAt
  have he : f =ᶠ[𝓝 0] (fun _ => f 0) := by
    filter_upwards [hl, hm] with t h₁ h₂
    exact le_antisymm h₂ h₁
  have hz := he.deriv.deriv_eq
  simp at hz
  linarith


/-- For finitely many distinct sites, assigning any velocities keeps
the sites distinct on some open time interval about zero. -/
theorem injective_near_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (x u : Fin N → E)
    (hx : Function.Injective x) :
    ∀ᶠ t : ℝ in 𝓝 0, Function.Injective (fun i => x i + t • u i) := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, i ≠ j → x i + t • u i ≠ x j + t • u j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have hc : ContinuousAt (fun t : ℝ => (x i + t • u i) - (x j + t • u j)) 0 := by
      fun_prop
    have h0 : (x i + (0 : ℝ) • u i) - (x j + (0 : ℝ) • u j) ≠ 0 := by
      simpa only [zero_smul, add_zero, sub_ne_zero] using hx.ne hij
    filter_upwards [hc.eventually_ne h0] with t ht _
    exact sub_ne_zero.mp ht
  filter_upwards [he] with t ht
  intro i j h
  exact Classical.byContradiction fun hne => ht i j hne h


theorem pair_sum {N : ℕ} (f : Fin N → Fin N → ℝ) (hd : ∀ i, f i i = 0) :
    (∑ i, ∑ j ∈ Finset.Ioi i, (f i j + f j i)) = ∑ i, ∑ j, f i j := by
  have hi : ∀ i : Fin N, Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by
    exact fun i => Finset.ext fun j => by simp
  have hs : (∑ i, ∑ j, if i < j then f j i else 0) =
      ∑ i, ∑ j, if j < i then f i j else 0 := by rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, hi, Finset.sum_filter]
  rw [hs]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt]
  · subst j
    simp [hd]
  · simp [h, h.not_gt]


end LJDirectionalHessian
namespace LJDirectionalHessian
open OMA.S_lennard_jones_cluster_minimal_pair_distance
open Finset Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

private lemma hessian_nonneg {n : ℕ} (x v : Fin n → EuclideanSpace ℝ (Fin 3))
    (hx : IsOptimal x) :
    0 ≤ ∑ i, ∑ j,
      let s := dist (x i) (x j)^2
      let u := v i-v j
      ‖u‖^2 * ((s^4)⁻¹ - 2*(s^7)⁻¹) +
        ⟪u,x i-x j⟫_ℝ^2 * (28*(s^8)⁻¹ - 8*(s^5)⁻¹) := by
  let s := fun i j : Fin n => dist (x i) (x j)^2
  let a := fun i j : Fin n => ⟪v i-v j,x i-x j⟫_ℝ
  let b := fun i j : Fin n => ‖v i-v j‖^2
  let k := fun i j => stiffness (s i j) (a i j) (b i j)
  let f := fun t : ℝ => energy (fun i => x i + t • v i)
  let g := fun t : ℝ => ∑ i, ∑ j ∈ Finset.Ioi i, force (s i j) (a i j) (b i j) t
  have hinj := injective_near_zero x v hx.1
  have hl : IsLocalMin f 0 := by
    filter_upwards [hinj] with t ht
    simpa only [f, zero_smul, add_zero] using hx.2 _ ht
  have hfirst (t : ℝ) (ht : Function.Injective (fun i => x i + t • v i)) :
      HasDerivAt f (g t) t := by
    simp only [f, g, energy]
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j hj => ?_
    have hij := (Finset.mem_Ioi.mp hj).ne
    have hh : quad (s i j) (a i j) (b i j) t ≠ 0 := by
      dsimp [s,a,b]
      rw [← sqdist_quad]
      exact pow_ne_zero _ (dist_ne_zero.mpr (ht.ne hij))
    rw [pair_eq]
    exact pot_deriv (s i j) (a i j) (b i j) t hh
  have hfirst0 := hfirst 0 (by simpa using hx.1)
  have hgEq : deriv f =ᶠ[𝓝 0] g := by
    filter_upwards [hinj] with t ht
    exact (hfirst t ht).deriv
  have hg : HasDerivAt g (∑ i, ∑ j ∈ Finset.Ioi i, 6 * k i j) 0 := by
    simp only [g,k]
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j hj => ?_
    apply force_deriv_zero
    exact pow_ne_zero _ (dist_ne_zero.mpr (hx.1.ne (Finset.mem_Ioi.mp hj).ne))
  have hsecond := hg.congr_of_eventuallyEq hgEq
  have hpos := localMin_second_nonneg hl hfirst0
  rw [hsecond.deriv] at hpos
  have hsum : (∑ i, ∑ j ∈ Finset.Ioi i, 6 * k i j) = 6 * ∑ i, ∑ j ∈ Finset.Ioi i, k i j := by
    simp only [Finset.mul_sum]
  rw [hsum] at hpos
  have hone : 0 ≤ ∑ i, ∑ j ∈ Finset.Ioi i, k i j := by linarith
  have hd (i : Fin n) : k i i = 0 := by simp [k,s,a,b,stiffness]
  have hsym (i j : Fin n) : k j i = k i j := by
    dsimp [k,s,a,b,stiffness]
    rw [dist_comm (x j)]
    have haeq : ⟪v j-v i,x j-x i⟫_ℝ = ⟪v i-v j,x i-x j⟫_ℝ := by
      calc
        _ = ⟪-(v i-v j), -(x i-x j)⟫_ℝ := by congr 1 <;> abel
        _ = _ := inner_neg_neg _ _
    rw [norm_sub_rev (v j) (v i), haeq]
  have hdouble : (∑ i, ∑ j ∈ Finset.Ioi i, (k i j + k j i)) = 2 * ∑ i, ∑ j ∈ Finset.Ioi i, k i j := by
    simp only [Finset.mul_sum, two_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym i j]
  change 0 ≤ ∑ i, ∑ j, k i j
  rw [← pair_sum k hd, hdouble]
  positivity

end LJDirectionalHessian

theorem OMA.solution : OMA.R_lennard_jones_cluster_minimal_pair_distance_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n x hx v
  exact LJDirectionalHessian.hessian_nonneg x v hx
