import OMAStatements.S_mo_395229

open OMA.S_mo_395229
open scoped lp InnerProductSpace

namespace CircleModel

private lemma single_graph {d : ℤ × ℤ → ℝ} {T : States →ₗ.[ℂ] States} (h : IsDiagonal T d)
    (p : ℤ × ℤ) (a : ℂ) :
    (lp.single 2 p a, lp.single 2 p ((d p : ℂ) * a)) ∈ T.graph := by
  apply (h _ _).2
  intro q
  by_cases he : q = p
  · subst q
    simp
  · simp [Pi.single_eq_of_ne he]

private lemma symmetry {d : ℤ × ℤ → ℝ} {T : States →ₗ.[ℂ] States} (h : IsDiagonal T d)
    {x y z w : States} (hxy : (x, y) ∈ T.graph) (hzw : (z, w) ∈ T.graph) :
    ⟪y, z⟫_ℂ = ⟪x, w⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro p
  rw [(h _ _).1 hxy p, (h _ _).1 hzw p]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

-- Testing against the individual charge vectors detects the entire maximal graph.
private lemma graph_of_pairing {d : ℤ × ℤ → ℝ} {T : States →ₗ.[ℂ] States} (h : IsDiagonal T d)
    (x y : States) (hp : ∀ z w : States, (z, w) ∈ T.graph → ⟪w, x⟫_ℂ = ⟪z, y⟫_ℂ) :
    (x, y) ∈ T.graph := by
  apply (h _ _).2
  intro p
  have he := hp _ _ (single_graph h p 1)
  rw [lp.inner_single_left, lp.inner_single_left] at he
  simpa [RCLike.inner_apply, mul_comm] using he.symm

private lemma diagonal (d : ℤ × ℤ → ℝ) : ∃ T : States →ₗ.[ℂ] States, IsDiagonal T d ∧ IsSelfAdjoint T := by
  let G : Submodule ℂ (States × States) :=
    { carrier := {z | ∀ p, z.2 p = (d p : ℂ) * z.1 p}
      zero_mem' := by intro p; exact (mul_zero _).symm
      add_mem' := by
        intro x y hx hy p
        change x.2 p + y.2 p = (d p : ℂ) * (x.1 p + y.1 p)
        rw [hx p, hy p, mul_add]
      smul_mem' := by
        intro c x hx p
        change c * x.2 p = (d p : ℂ) * (c * x.1 p)
        rw [hx p, mul_left_comm] }
  let T := G.toLinearPMap
  have hg : T.graph = G := by
    apply Submodule.toLinearPMap_graph_eq
    intro x hx hx0
    apply lp.ext
    funext p
    rw [hx p, hx0]
    exact mul_zero _
  have h : IsDiagonal T d := by
    intro x y
    rw [hg]
    rfl
  have hd : Dense (T.domain : Set States) := by
    intro x
    apply mem_closure_of_tendsto (lp.hasSum_single (by norm_num) x)
    exact Filter.Eventually.of_forall fun s =>
      T.domain.sum_mem fun p _ => LinearPMap.mem_domain_of_mem_graph (single_graph h p (x p))
  have hs : T.IsFormalAdjoint T :=
    fun x y => symmetry h (T.mem_graph x) (T.mem_graph y)
  refine ⟨T, h, LinearPMap.isSelfAdjoint_def.mpr (le_antisymm ?_ (hs.le_adjoint hd))⟩
  apply LinearPMap.le_of_le_graph
  rintro ⟨x, y⟩ hxy
  obtain ⟨u, hu⟩ := T.adjoint.mem_graph_iff'.mp hxy
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
  apply graph_of_pairing h
  intro z w hzw
  obtain ⟨v, hv⟩ := T.mem_graph_iff'.mp hzw
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
  exact (LinearPMap.adjoint_isFormalAdjoint hd).symm v u

-- Multiplication by a bounded weight followed by a translation on the charge lattice.
private lemma weighted (k : ℤ × ℤ) (w : ℤ × ℤ → ℂ) (C : ℝ) (hc : 0 ≤ C)
    (hw : ∀ p, ‖w p‖ ≤ C) :
    ∃ A : States →L[ℂ] States, ‖A‖ ≤ C ∧ ∀ (p : ℤ × ℤ) (x : States), A x (k + p) = w p * x p := by
  let e := (Equiv.addLeft k).symm
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  let shift (x : States) : States :=
    ⟨fun q => x (e q), memℓp_gen ((lp.memℓp x).summable hp |>.comp_injective e.injective)⟩
  have hn (x : States) : ‖shift x‖ = ‖x‖ := by
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp x]
    exact congrArg (fun a : ℝ => a ^ (1 / (2 : ENNReal).toReal))
      (e.tsum_eq (fun q => ‖x q‖ ^ (2 : ENNReal).toReal))
  have hb (x : States) (q : ℤ × ℤ) :
      ‖w (e q) * x (e q)‖ ≤ ‖((C : ℂ) • shift x) q‖ := by
    change _ ≤ ‖(C : ℂ) * x (e q)‖
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_right (hw _) (norm_nonneg _)
  let A : States →ₗ[ℂ] States :=
    { toFun := fun x =>
        ⟨fun q => w (e q) * x (e q), (lp.memℓp ((C : ℂ) • shift x)).mono' (hb x)⟩
      map_add' := by
        intro x y
        apply lp.ext
        funext q
        exact mul_add (w (e q)) (x (e q)) (y (e q))
      map_smul' := by
        intro c x
        apply lp.ext
        funext q
        exact mul_left_comm (w (e q)) c (x (e q)) }
  have ha (x : States) : ‖A x‖ ≤ C * ‖x‖ := by
    calc
      ‖A x‖ ≤ ‖(C : ℂ) • shift x‖ := lp.norm_mono (by norm_num) (hb x)
      _ = C * ‖x‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc, hn]
  refine ⟨A.mkContinuous C ha, ContinuousLinearMap.opNorm_le_bound _ hc ha, ?_⟩
  intro p x
  change w (e (k + p)) * x (e (k + p)) = _
  have he : e (k + p) = p := (Equiv.addLeft k).symm_apply_apply p
  rw [he]

-- The graph condition is stable under the unital star-algebra operations.
private lemma extend_comm {d : ℤ × ℤ → ℝ} {T : States →ₗ.[ℂ] States} (h : IsDiagonal T d)
    (U : ℤ × ℤ → States →L[ℂ] States) (hu : ∀ k, BoundedCommutator T (U k)) :
    ∀ A ∈ StarAlgebra.adjoin ℂ (Set.range U), BoundedCommutator T A := by
  intro A hA
  induction hA using StarAlgebra.adjoin_induction with
  | mem A ha =>
    obtain ⟨k, rfl⟩ := ha
    exact hu k
  | algebraMap c =>
    refine ⟨0, fun x y hxy => ?_⟩
    simp only [ContinuousLinearMap.algebraMap_apply, zero_apply, add_zero]
    exact T.graph.smul_mem c hxy
  | add A F _ _ ha hf =>
    obtain ⟨B, hb⟩ := ha
    obtain ⟨G, hg⟩ := hf
    refine ⟨B + G, fun x y hxy => ?_⟩
    change (A x + F x, (A y + F y) + (B x + G x)) ∈ T.graph
    rw [add_add_add_comm (A y)]
    exact T.graph.add_mem (hb x y hxy) (hg x y hxy)
  | mul A F _ _ ha hf =>
    obtain ⟨B, hb⟩ := ha
    obtain ⟨G, hg⟩ := hf
    refine ⟨A * G + B * F, fun x y hxy => ?_⟩
    change (A (F x), A (F y) + (A (G x) + B (F x))) ∈ T.graph
    rw [← add_assoc, ← map_add]
    exact hb _ _ (hg x y hxy)
  | star A _ ha =>
    obtain ⟨B, hb⟩ := ha
    refine ⟨-star B, fun x y hxy => graph_of_pairing h _ _ ?_⟩
    intro z w hzw
    have he := symmetry h (hb z w hzw) hxy
    rw [inner_add_left] at he
    simp only [neg_apply, ← sub_eq_add_neg, inner_sub_right,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    exact eq_sub_of_add_eq he

private lemma freq_diff (R : ℝ) (k p : ℤ × ℤ) :
    |frequency R (k + p) - frequency R p| ≤ frequency R k := by
  unfold frequency
  refine (abs_norm_sub_norm_le _ _).trans (le_of_eq (congrArg norm ?_))
  apply Complex.ext <;> simp [add_div, add_mul]

private lemma shifts (R : ℝ) {D : States →ₗ.[ℂ] States} (hd : IsDiagonal D (frequency R)) :
    ∃ U : ℤ × ℤ → States →L[ℂ] States,
      (∀ k p : ℤ × ℤ, ∀ x : States, U k x (k + p) = (-1 : ℂ) ^ (k.1 * p.2) * x p) ∧
      ∀ A ∈ StarAlgebra.adjoin ℂ (Set.range U), BoundedCommutator D A := by
  let phase (k p : ℤ × ℤ) := (-1 : ℂ) ^ (k.1 * p.2)
  have hphase (k p : ℤ × ℤ) : ‖phase k p‖ = 1 := by simp [phase, norm_zpow]
  choose U _hu hU using fun k => weighted k (phase k) 1 zero_le_one
    (fun p => (hphase k p).le)
  refine ⟨U, hU, extend_comm hd U ?_⟩
  intro k
  let b (p : ℤ × ℤ) := ((frequency R (k + p) - frequency R p : ℝ) : ℂ) * phase k p
  have hb (p : ℤ × ℤ) : ‖b p‖ ≤ frequency R k := by
    unfold b
    rw [norm_mul, hphase, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact freq_diff R k p
  obtain ⟨B, _, hB⟩ := weighted k b (frequency R k) (norm_nonneg _) hb
  refine ⟨B, fun x y hxy => (hd _ _).2 ?_⟩
  intro q
  obtain ⟨p, rfl⟩ := (Equiv.addLeft k).surjective q
  change U k y (k + p) + B x (k + p) = (frequency R (k + p) : ℂ) * U k x (k + p)
  rw [hU, hB, hU, (hd _ _).1 hxy]
  simp only [b, Complex.ofReal_sub]
  ring

-- Only finitely many momenta and winding numbers lie below a given energy cutoff.
private lemma cutoff (R : ℝ) (hr : 0 < R) (t : ℝ) :
    ∃ s : Finset (ℤ × ℤ), ∀ p ∉ s, t ≤ frequency R p := by
  obtain ⟨m, hm⟩ := exists_int_gt (t * R)
  obtain ⟨n, hn⟩ := exists_int_gt (t / R)
  refine ⟨Finset.Icc (-m) m ×ˢ Finset.Icc (-n) n, fun p hp => ?_⟩
  by_contra! h
  apply hp
  have h₁ : |(p.1 : ℝ) / R| < t := lt_of_le_of_lt (Complex.abs_re_le_norm ⟨p.1 / R, p.2 * R⟩) h
  have h₂ : |(p.2 : ℝ) * R| < t := lt_of_le_of_lt (Complex.abs_im_le_norm ⟨p.1 / R, p.2 * R⟩) h
  rw [abs_div, abs_of_pos hr, div_lt_iff₀ hr] at h₁
  rw [abs_mul, abs_of_pos hr, ← lt_div_iff₀ hr] at h₂
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · exact_mod_cast abs_le.mp (h₁.trans hm).le
  · exact_mod_cast abs_le.mp (h₂.trans hn).le

private lemma truncate (K : States →L[ℂ] States) (s : Finset (ℤ × ℤ)) :
    ∃ F : States →L[ℂ] States, IsCompactOperator F ∧
      ∀ (x : States) (p : ℤ × ℤ), F x p = if p ∈ s then K x p else 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, isCompactOperator_zero, fun x p => ?_⟩
    simp
  | @insert i s hi ih =>
    obtain ⟨F, hf, he⟩ := ih
    let pr := lp.evalCLM ℂ (fun _ : ℤ × ℤ => ℂ) 2 i
    let inc := lp.singleContinuousLinearMap ℂ (fun _ : ℤ × ℤ => ℂ) 2 i
    have hc : IsCompactOperator (inc.comp (pr.comp K)) :=
      (isCompactOperator_of_locallyCompactSpace_rng inc).comp_clm (pr.comp K)
    refine ⟨inc.comp (pr.comp K) + F, hc.add hf, fun x p => ?_⟩
    change lp.single (E := fun _ : ℤ × ℤ => ℂ) 2 i (K x i) p + F x p = _
    rw [he]
    by_cases h : p = i
    · subst p
      simp [hi]
    · rw [lp.single_apply_ne _ _ _ h]
      simp [h]

private lemma compact_diag (K : States →L[ℂ] States) (f : ℤ × ℤ → ℂ)
    (hk : ∀ (p : ℤ × ℤ) (x : States), K x p = f p * x p)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ s : Finset (ℤ × ℤ), ∀ p ∉ s, ‖f p‖ ≤ ε) :
    IsCompactOperator K := by
  let S : Set (States →L[ℂ] States) := {F | IsCompactOperator F}
  have hc : IsClosed S := isClosed_setOfPred_isCompactOperator
  change K ∈ S
  rw [← hc.closure_eq, Metric.mem_closure_iff]
  intro ε he
  let c := ε / 2
  have hpos : 0 < c := half_pos he
  obtain ⟨s, hs⟩ := ht c hpos
  obtain ⟨F, hf, hF⟩ := truncate K s
  refine ⟨F, hf, ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((K - F).opNorm_le_bound hpos.le ?_) (half_lt_self he)
  intro x
  calc
    ‖(K - F) x‖ ≤ ‖(c : ℂ) • x‖ := by
      apply lp.norm_mono (by norm_num)
      intro p
      change ‖K x p - F x p‖ ≤ ‖(c : ℂ) * x p‖
      rw [hF]
      split_ifs with h
      · rw [sub_self, norm_zero]
        exact norm_nonneg _
      · rw [sub_zero, hk, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hpos]
        exact mul_le_mul_of_nonneg_right (hs p h) (norm_nonneg _)
    _ = c * ‖x‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]

private lemma resolvent (R : ℝ) (hr : 0 < R) {D : States →ₗ.[ℂ] States} (hd : IsDiagonal D (frequency R)) :
    ∃ K : States →L[ℂ] States, IsCompactOperator K ∧
        (∀ x : States, (K x, x - K x) ∈ D.graph) ∧
        (∀ x y : States, (x, y) ∈ D.graph → K (x + y) = x) := by
  let f (p : ℤ × ℤ) : ℂ := ((1 + frequency R p : ℝ)⁻¹ : ℝ)
  have hn (p : ℤ × ℤ) : 0 ≤ frequency R p := norm_nonneg _
  have hp (p : ℤ × ℤ) : 0 < 1 + frequency R p := add_pos_of_pos_of_nonneg one_pos (hn p)
  have hnorm (p : ℤ × ℤ) : ‖f p‖ = (1 + frequency R p)⁻¹ := by
    unfold f
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hp p))]
  have hbound (p : ℤ × ℤ) : ‖f p‖ ≤ 1 := by
    rw [hnorm, inv_le_comm₀ (hp p) one_pos, inv_one]
    exact le_add_of_nonneg_right (hn p)
  obtain ⟨K, _, hk⟩ := weighted 0 f 1 zero_le_one hbound
  simp only [zero_add] at hk
  have hid (p : ℤ × ℤ) : f p * (1 + (frequency R p : ℂ)) = 1 := by
    unfold f
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (hp p).ne']
  refine ⟨K, compact_diag K f hk ?_, ?_, ?_⟩
  · intro ε he
    obtain ⟨s, hs⟩ := cutoff R hr ε⁻¹
    refine ⟨s, fun p h => ?_⟩
    rw [hnorm, inv_le_comm₀ (hp p) he]
    exact (hs p h).trans (le_add_of_nonneg_left zero_le_one)
  · intro x
    apply (hd _ _).2
    intro p
    change x p - K x p = _
    rw [hk]
    linear_combination -x p * hid p
  · intro x y hxy
    apply lp.ext
    funext p
    rw [hk]
    change f p * (x p + y p) = x p
    rw [(hd _ _).1 hxy p, ← one_add_mul, ← mul_assoc, hid, one_mul]

-- The energy gap along the winding axis is R²(n + 1/2), so the Hamiltonian
-- cannot have a bounded commutator even with this one zero mode.
private lemma obstruction (R : ℝ) (hr : 0 < R) {H : States →ₗ.[ℂ] States}
    (hh : IsDiagonal H (fun p => frequency R p ^ 2 / 2))
    (A : States →L[ℂ] States) (ha : ∀ (p : ℤ × ℤ) (x : States), A x ((0, 1) + p) = x p) :
    ¬ BoundedCommutator H A := by
  rintro ⟨B, hb⟩
  obtain ⟨n, hn⟩ := exists_int_gt (‖B‖ / R ^ 2)
  rw [div_lt_iff₀ (by positivity : 0 < R ^ 2)] at hn
  let p : ℤ × ℤ := (0, n)
  let q : ℤ × ℤ := (0, 1) + p
  let x : States := lp.single 2 p 1
  let y : States := lp.single 2 p (((frequency R p ^ 2 / 2 : ℝ) : ℂ) * 1)
  have hx : (x, y) ∈ H.graph := single_graph hh p 1
  have he := (hh _ _).1 (hb x y hx) q
  change A y ((0, 1) + p) + B x q = ((frequency R q ^ 2 / 2 : ℝ) : ℂ) * A x ((0, 1) + p) at he
  have hx₁ : x p = 1 := by simp [x]
  have hy₁ : y p = ((frequency R p ^ 2 / 2 : ℝ) : ℂ) := by simp [y]
  rw [ha, ha, hx₁, hy₁, mul_one] at he
  have hgap : frequency R q ^ 2 / 2 - frequency R p ^ 2 / 2 =
      (n : ℝ) * R ^ 2 + R ^ 2 / 2 := by
    simp [frequency, Complex.sq_norm, Complex.normSq_apply, q, p]
    ring
  have heq : B x q = ((frequency R q ^ 2 / 2 - frequency R p ^ 2 / 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub]
    exact eq_sub_of_add_eq' he
  have hnrm : ‖x‖ = 1 := by
    unfold x
    rw [lp.norm_single (by norm_num), norm_one]
  have hle := (lp.norm_apply_le_norm (by norm_num) (B x) q).trans (B.le_opNorm x)
  rw [hnrm, mul_one, heq, hgap, Complex.norm_real, Real.norm_eq_abs] at hle
  linarith [le_trans (le_abs_self _) hle, sq_nonneg R]

end CircleModel

open CircleModel

theorem OMA.solution : type_of% @OMA.S_mo_395229.main := by
  intro R hr
  obtain ⟨D, hd, sd⟩ := diagonal (frequency R)
  obtain ⟨H, hh, sh⟩ := diagonal (fun p => frequency R p ^ 2 / 2)
  obtain ⟨U, hu, hc⟩ := shifts R hd
  refine ⟨D, H, U, hd, sd, hh, sh, hu, resolvent R hr hd, hc, ?_⟩
  apply obstruction R hr hh
  intro p x
  rw [hu]
  simp
