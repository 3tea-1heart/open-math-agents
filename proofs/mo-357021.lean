import OMAStatements.S_mo_357021

open scoped BigOperators ContDiff Topology Classical RealInnerProductSpace
open scoped ENat
open Filter OMA.S_mo_357021 EuclideanGeometry Set
noncomputable section
namespace Jump
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev P (n : ℕ) := OnePoint (E n)
variable {n : ℕ}
def invX : E n → E n := inversion 0 1
@[simp] lemma invX_norm (x : E n) : ‖invX x‖ = ‖x‖⁻¹ := by
  simpa [invX] using dist_inversion_center (0 : E n) x 1
@[simp] lemma invX_invX (x : E n) : invX (invX x) = x :=
  inversion_inversion _ one_ne_zero _
@[simp] lemma invX_zero : invX (0 : E n) = 0 := inversion_self _ _
@[simp] lemma invX_eq_zero (x : E n) : invX x = 0 ↔ x = 0 := by simp [invX]
lemma invX_smooth {x : E n} (h : x ≠ 0) : ContDiffAt ℝ ∞ invX x :=
  contDiffAt_const.inversion contDiffAt_const contDiffAt_id h

def swapX (p : P n) : P n :=
  p.elim (↑(0 : E n)) fun x => if x = 0 then OnePoint.infty else ↑(invX x)
@[simp] lemma swap_inf : swapX (OnePoint.infty : P n) = ↑(0 : E n) := rfl
@[simp] lemma swap_zero : swapX (↑(0 : E n) : P n) = OnePoint.infty := by simp [swapX]
lemma swap_coe {x : E n} (hx : x ≠ 0) : swapX (↑x : P n) = ↑(invX x) := if_neg hx
@[simp] lemma swap_swap (p : P n) : swapX (swapX p) = p := by
  induction p using OnePoint.rec with
  | infty => simp
  | coe x =>
    by_cases h : x = 0
    · simp [h]
    rw [swap_coe h, swap_coe (by simpa using h), invX_invX]

lemma swap_cont : Continuous (swapX : P n → P n) := by
  rw [continuous_iff_continuousAt]
  intro p
  induction p using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact, swap_inf]
    have t : Tendsto (invX : E n → E n) (cocompact _) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [invX_norm]
      exact tendsto_norm_cocompact_atTop.inv_tendsto_atTop
    apply (OnePoint.continuous_coe.continuousAt.tendsto.comp t).congr'
    filter_upwards [(isCompact_singleton (x := (0 : E n))).compl_mem_cocompact] with x hx
    exact (swap_coe hx).symm
  | coe x =>
    rw [OnePoint.continuousAt_coe]
    by_cases hx : x = 0
    · subst x
      rw [ContinuousAt, ← nhdsNE_sup_pure, tendsto_sup]
      refine ⟨?_, tendsto_pure_nhds _ _⟩
      simp only [Function.comp_apply, swap_zero]
      have t : Tendsto (invX : E n → E n) (𝓝[≠] 0) (coclosedCompact _) := by
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
        exact tendsto_inversion_nhdsNE_center_cobounded one_ne_zero
      apply (OnePoint.tendsto_coe_infty.comp t).congr'
      filter_upwards [self_mem_nhdsWithin] with y hy using (swap_coe hy).symm
    apply (OnePoint.continuous_coe.continuousAt.comp
      (invX_smooth hx).continuousAt).congr
    filter_upwards [eventually_ne_nhds hx] with y hy using (swap_coe hy).symm

def pole (i : Fin 2) (p : P n) := if i = 0 then p else swapX p
lemma pole_cont (i : Fin 2) : Continuous (pole i : P n → P n) := by
  unfold pole
  split_ifs
  · exact continuous_id
  · exact swap_cont
@[simp] lemma pole_pole (i : Fin 2) (p : P n) : pole i (pole i p) = p := by
  by_cases h : i = 0 <;> simp [pole, h]

def coord (p : P n) := p.elim 0 id
@[simp] lemma coord_coe (x : E n) : coord (↑x : P n) = x := rfl
@[simp] lemma coord_swap (p : P n) : coord (swapX p) = invX (coord p) := by
  induction p using OnePoint.rec with
  | infty => simp [coord]
  | coe x =>
    by_cases h : x = 0
    · subst x; rw [swap_zero, coord_coe, invX_zero]; rfl
    rw [swap_coe h, coord_coe, coord_coe]

lemma coord_cont : ContinuousOn (coord : P n → E n) {p | p ≠ OnePoint.infty} := by
  intro p hp
  obtain ⟨x,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hp
  apply ContinuousAt.continuousWithinAt
  rw [OnePoint.continuousAt_coe]
  exact continuousAt_id

def weight (p : P n) : ℝ :=
  p.elim 0 (fun x => Real.smoothTransition (3 / (1 + ‖x‖^2) - 1))
@[simp] lemma w_coe (x : E n) : weight (↑x : P n) =
    Real.smoothTransition (3 / (1 + ‖x‖^2) - 1) := rfl
lemma w_flip (p : P n) : weight (swapX p) = 1 - weight p := by
  have h0 : weight (↑(0 : E n) : P n) = 1 := by
    rw [w_coe, Real.smoothTransition.one_of_one_le]
    norm_num
  have hi : weight (OnePoint.infty : P n) = 0 := rfl
  induction p using OnePoint.rec with
  | infty => rw [swap_inf, h0, hi, sub_zero]
  | coe x =>
    by_cases h : x = 0
    · rw [h, swap_zero, hi, h0, sub_self]
    rw [swap_coe h, w_coe, w_coe, invX_norm]
    have hx := norm_ne_zero_iff.mpr h
    have e : 3 / (1 + ‖x‖⁻¹^2) - 1 = 1 - (3 / (1 + ‖x‖^2) - 1) := by
      field_simp
      ring
    rw [e]
    generalize 3 / (1 + ‖x‖ ^ 2) - 1 = t
    unfold Real.smoothTransition
    rw [sub_sub_cancel, add_comm (expNegInvGlue (1 - t))]
    have hpos := Real.smoothTransition.pos_denom t
    field_simp
    ring

lemma w_nonneg (p : P n) : 0 ≤ weight p := by
  induction p using OnePoint.rec with
  | infty => exact le_rfl
  | coe x => exact Real.smoothTransition.nonneg _

lemma w_diff (i j : Fin 2) :
    ContDiff ℝ ∞ (fun x : E n => weight (pole i (pole j (↑x : P n)))) := by
  have h : ContDiff ℝ ∞ (fun x : E n => weight (↑x : P n)) := by
    simp only [w_coe]
    apply Real.smoothTransition.contDiff.comp
    exact ((contDiff_const.div (contDiff_const.add (ContDiff.norm_sq (𝕜 := ℝ) (f := fun x : E n => x) contDiff_id))
      (fun x => by dsimp; positivity))).sub contDiff_const
  fin_cases i <;> fin_cases j <;> simp [pole, w_flip] <;> first | exact h | exact contDiff_const.sub h

lemma w_support : tsupport (weight : P n → ℝ) ⊆ {p | p ≠ OnePoint.infty} := by
  have hc := (isCompact_closedBall (0 : E n) 2).image OnePoint.continuous_coe
  refine (closure_minimal ?_ hc.isClosed).trans ?_
  · intro p hp
    induction p using OnePoint.rec with
    | infty => exact False.elim (hp rfl)
    | coe x =>
      refine ⟨x, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra! ht
      apply hp
      rw [w_coe]
      apply Real.smoothTransition.zero_of_nonpos
      rw [sub_nonpos, div_le_iff₀ (by positivity)]
      nlinarith
  · rintro _ ⟨x, _, rfl⟩
    exact OnePoint.coe_ne_infty x

variable {d : ℕ}
abbrev Space (n d : ℕ) := Fin d × P n
abbrev Idx (d : ℕ) := Fin d × Fin 2
abbrev Adapt (n d : ℕ) := Fin d → Fin d → P n → P n
def chart (f : Adapt n d) (a : Idx d) : OpenPartialHomeomorph (Space n d) (E n) where
  toFun p := coord (pole a.2 (if p.1 = a.1 then p.2 else f a.1 p.1 p.2))
  invFun x := (a.1, pole a.2 (↑x : P n))
  source := {p | p.1 = a.1 ∧ pole a.2 p.2 ≠ OnePoint.infty}
  target := Set.univ
  map_source' := by simp
  map_target' := by intro x _; simp
  left_inv' := by
    rintro ⟨l,p⟩ ⟨hl,hp⟩
    change l = _ at hl
    subst l
    obtain ⟨x,hx⟩ := OnePoint.ne_infty_iff_exists.mp hp
    change (↑x : P n) = pole a.2 p at hx
    simp [← hx]
    exact congrArg (pole a.2) hx |>.trans (pole_pole _ _)
  right_inv' := by intro x _; simp
  open_source := (isOpen_discrete {a.1}).preimage continuous_fst |>.inter
    (isClosed_singleton.isOpen_compl.preimage ((pole_cont _).comp continuous_snd))
  open_target := isOpen_univ
  continuousOn_toFun := by
    apply (coord_cont.comp ((pole_cont a.2).comp continuous_snd).continuousOn
      (show MapsTo _ {p : Space n d | p.1 = a.1 ∧ pole a.2 p.2 ≠ OnePoint.infty} _
        from fun p hp => hp.2)).congr
    intro p hp
    simp [hp.1]
  continuousOn_invFun := (continuous_const.prodMk ((pole_cont _).comp
    OnePoint.continuous_coe)).continuousOn

def wt (a : Idx d) (p : Space n d) := if p.1 = a.1 then weight (pole a.2 p.2) else 0

lemma wt_supp (f : Adapt n d) (a : Idx d) : tsupport (wt a) ⊆ (chart f a).source := by
  have h : IsClosed {p : Space n d | p.1 = a.1 ∧ pole a.2 p.2 ∈ tsupport weight} :=
    (isClosed_singleton.preimage continuous_fst).inter
      (isClosed_tsupport _ |>.preimage ((pole_cont _).comp continuous_snd))
  refine (closure_minimal ?_ h).trans (fun p hp => ⟨hp.1, w_support hp.2⟩)
  intro p hp
  simp only [Function.mem_support, wt] at hp
  split_ifs at hp with h
  · exact ⟨h, subset_closure hp⟩
  · exact False.elim (hp rfl)

lemma wt_sum (p : Space n d) : ∑ a : Idx d, wt a p = 1 := by
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, wt, pole, w_flip, Finset.sum_add_distrib]

lemma chart_trans (f : Adapt n d) (a b : Idx d) (hl : a.1 = b.1) :
    (chart f b) ∘ (chart f a).symm = (if a.2 = b.2 then id else invX) := by
  funext x
  change coord (pole b.2 (if a.1 = b.1 then pole a.2 (↑x : P n) else _)) = _
  rw [if_pos hl]
  generalize a.2 = i
  generalize b.2 = j
  fin_cases i <;> fin_cases j <;> simp [pole]

lemma chart_ne (f : Adapt n d) (a b : Idx d) (x : E n)
    (hx : (chart f a).symm x ∈ (chart f b).source) (h : a.2 ≠ b.2) : x ≠ 0 := by
  have hx' : pole b.2 (pole a.2 (↑x : P n)) ≠ OnePoint.infty := hx.2
  rintro rfl
  generalize a.2 = i at *
  generalize b.2 = j at *
  fin_cases i <;> fin_cases j <;> simp_all [pole]

def cf (x : E n) := 4 / (1 + ‖x‖^2)^2
lemma cf_pos (x : E n) : 0 < cf x := by unfold cf; positivity
lemma cf_diff : ContDiff ℝ ∞ (cf : E n → ℝ) := by
  exact contDiff_const.div ((contDiff_const.add (ContDiff.norm_sq (𝕜 := ℝ)
    (f := fun x : E n => x) contDiff_id)).pow 2) (by intro x; positivity)
def g (x : E n) : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun _ => cf x)

lemma g_inner (x v w : E n) :
    (∑ i, ∑ j, v i * g x i j * w j) = cf x * ⟪w, v⟫ := by
  simp [g, Matrix.diagonal_apply, mul_ite, ite_mul, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Finset.mul_sum, mul_left_comm, mul_assoc]

lemma g_compat (f : Adapt n d) (a b : Idx d) (x : E n)
    (hx : (chart f a).symm x ∈ (chart f b).source) (i j : Fin n) :
    g x i j = ∑ p, ∑ q,
      fderiv ℝ ((chart f b) ∘ (chart f a).symm) x (EuclideanSpace.single i 1) p *
      g ((chart f b) ((chart f a).symm x)) p q *
      fderiv ℝ ((chart f b) ∘ (chart f a).symm) x (EuclideanSpace.single j 1) q := by
  rw [g_inner, ← Function.comp_apply (f := chart f b) (g := (chart f a).symm),
    chart_trans f a b hx.1]
  split_ifs with he
  · simp [g, Matrix.diagonal_apply, EuclideanSpace.inner_single_left,
      PiLp.single_apply, EuclideanSpace.single, mul_ite, eq_comm]
  have hn := chart_ne f a b x hx he
  have hd := (hasFDerivAt_inversion (R := 1) hn).fderiv
  rw [show fderiv ℝ invX x = _ from hd]
  simp only [smul_apply, real_inner_smul_left, real_inner_smul_right,
    dist_zero_right]
  rw [← mul_assoc, ← mul_assoc]
  have e : cf (invX x) * (1 / ‖x‖)^2 * (1 / ‖x‖)^2 = cf x := by
    simp only [cf, invX_norm]
    have := norm_ne_zero_iff.mpr hn
    field_simp; ring
  rw [e]
  simp [g, Matrix.diagonal_apply, EuclideanSpace.inner_single_left,
    PiLp.single_apply, EuclideanSpace.single, mul_ite, eq_comm]

abbrev Ind (d : ℕ) := Fin (Fintype.card (Idx d))
def idx (d : ℕ) : Ind d ≃ Idx d := (Fintype.equivFin _).symm
def atlas (f : Adapt n d) : ClosedRiemManifold (Space n d) n where
  k := Fintype.card (Idx d)
  charts a := chart f (idx d a)
  cover p := by
    by_cases h : p.2 = OnePoint.infty
    · refine ⟨(idx d).symm (p.1, 1), ?_⟩
      rw [Equiv.apply_symm_apply]
      exact ⟨rfl, by simp [pole, h]⟩
    · refine ⟨(idx d).symm (p.1, 0), ?_⟩
      rw [Equiv.apply_symm_apply]
      exact ⟨rfl, h⟩
  transSmooth a b := by
    intro x hx
    rw [chart_trans f _ _ hx.2.1]
    split_ifs with h
    · exact contDiffWithinAt_id
    · exact (invX_smooth (chart_ne f _ _ _ hx.2 h)).contDiffWithinAt
  g _ := g
  g_symm _ _ _ := Matrix.isSymm_diagonal _
  g_posDef _ x _ := Matrix.posDef_diagonal_iff.mpr (fun _ => cf_pos x)
  g_smooth _ i j := by
    by_cases h : i = j
    · simp only [g, Matrix.diagonal_apply, h, if_true]; exact cf_diff.contDiffOn
    · simp [g, h, contDiffOn_const]
  g_compat _ _ _ _ hx := Jump.g_compat f _ _ _ hx
  compactSet a := tsupport (wt (idx d a))
  compactSet_compact _ := (isClosed_tsupport _).isCompact
  compactSet_sub a := wt_supp f _
  compactSet_cover p := by
    by_contra! h
    have he := wt_sum p
    rw [Finset.sum_eq_zero (fun i _ => by
      by_contra hn
      apply h ((idx d).symm i)
      rw [Equiv.apply_symm_apply]
      exact subset_closure hn)] at he
    exact zero_ne_one he
  pou a := wt (idx d a)
  pou_nonneg a p := by unfold wt; split <;> [exact w_nonneg _; exact le_rfl]
  pou_supp a := wt_supp f _
  pou_sum p := ((idx d).sum_comp (fun a => wt a p)).trans (wt_sum p)
  pou_smooth a b := by
    change ContDiffOn ℝ ∞ (fun x : E n => if (idx d b).1 = (idx d a).1 then
      weight (pole (idx d a).2 (pole (idx d b).2 (↑x : P n))) else 0) _
    split_ifs
    · exact (w_diff _ _).contDiffOn
    · exact contDiffOn_const

lemma norm2 (x : E 2) : ‖x‖^2 = (x 0)^2 + (x 1)^2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, sq]

lemma round_eq : roundSphereMetric = g := by
  funext x
  ext i j
  simp [roundSphereMetric, g, Matrix.diagonal_apply, cf, norm2, ← sq, add_assoc]

lemma gi (x : E n) (i j : Fin n) : (g x)⁻¹ i j = if i = j then (cf x)⁻¹ else 0 := by
  have h : g x * Matrix.diagonal (fun _ => (cf x)⁻¹) = 1 := by
    rw [g, Matrix.diagonal_mul_diagonal]
    simp [ne_of_gt (cf_pos x)]
  rw [Matrix.inv_eq_right_inv h, Matrix.diagonal_apply]

lemma pd_zero (i : Fin n) (x : E n) : partialDir i (fun _ => 0) x = 0 := by
  simp [partialDir]

lemma gamma_trace (x : E 2) (k : Fin 2) :
    christoffel g x k 0 0 + christoffel g x k 1 1 = 0 := by
  fin_cases k <;> simp [christoffel, Fin.sum_univ_two, g, Matrix.diagonal_apply, pd_zero] <;> ring

lemma lap (u : E 2 → ℝ) (x : E 2) :
    laplaceBeltrami g u x = (cf x)⁻¹ *
      (partialDir 0 (partialDir 0 u) x + partialDir 1 (partialDir 1 u) x) := by
  simp only [laplaceBeltrami, gi, Fin.sum_univ_two, ↓reduceIte,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, zero_mul, zero_add, add_zero]
  rw [show christoffel g x 0 1 1 = -christoffel g x 0 0 0 by linarith [gamma_trace x 0],
      show christoffel g x 1 1 1 = -christoffel g x 1 0 0 by linarith [gamma_trace x 1]]
  ring

lemma pd_cf_zero {x : E 3} (hx : x 2 = 0) : partialDir 2 cf x = 0 := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) x).norm_sq
  have hz : (1 : ℝ) + ‖x‖ ^ 2 ≠ 0 := by positivity
  have h' := ((hasDerivAt_inv (pow_ne_zero 2 hz)).comp_hasFDerivAt x
    ((h.const_add (1 : ℝ)).pow 2)).const_mul (4 : ℝ)
  unfold partialDir cf
  simp only [div_eq_mul_inv]
  simp only [Function.comp_apply, id] at h'
  rw [h'.fderiv]
  simp [EuclideanSpace.inner_single_right, hx]

lemma gamma_trace3 (x : E 3) (hx : x 2 = 0) (k : Fin 3) :
    christoffel g x k 0 0 + christoffel g x k 1 1 = 0 := by
  fin_cases k <;> simp [christoffel, Fin.sum_univ_three, g, Matrix.diagonal_apply,
    pd_zero, pd_cf_zero hx] <;> ring

lemma pd_comm {u : E 2 → ℝ} {x : E 2} (hu : ContDiffAt ℝ ∞ u x) (i j : Fin 2) :
    partialDir i (partialDir j u) x = partialDir j (partialDir i u) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((contDiffAt_infty.mp hu 2).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h := (contDiffAt_infty.mp hu 2).isSymmSndFDerivAt (by simp)
  unfold partialDir
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using h (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

lemma cr_lap {i j : Fin 2} {u v : E 2 → ℝ} {x : E 2} (hv : ContDiffAt ℝ ∞ v x)
    (h₁ : partialDir i u =ᶠ[𝓝 x] -partialDir j v)
    (h₂ : partialDir j u =ᶠ[𝓝 x] partialDir i v) :
    partialDir i (partialDir i u) x + partialDir j (partialDir j u) x = 0 := by
  have e := pd_comm hv i j
  unfold partialDir at *
  rw [h₁.fderiv_eq, h₂.fderiv_eq, fderiv_neg, neg_apply, e, neg_add_cancel]

def inc (x : E 2) : E 3 := WithLp.toLp 2 ![x 0,x 1,0]
@[simp] lemma inc0 (x : E 2) : inc x 0 = x 0 := rfl
@[simp] lemma inc1 (x : E 2) : inc x 1 = x 1 := rfl
@[simp] lemma inc2 (x : E 2) : inc x 2 = 0 := rfl
@[simp] lemma inc_norm (x : E 2) : ‖inc x‖ = ‖x‖ := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_three]

lemma pd_eval {u : E 2 → E 2} {x : E 2} (hu : DifferentiableAt ℝ u x) (i j : Fin 2) :
    partialDir i (fun y => u y j) x = fderiv ℝ u x (EuclideanSpace.single i 1) j := by
  have h := (EuclideanSpace.proj j : E 2 →L[ℝ] ℝ).hasFDerivAt.comp x hu.hasFDerivAt
  rw [partialDir, show fderiv ℝ (fun y => u y j) x = _ from h.fderiv]
  rfl

lemma pd_inv {x : E 2} (hx : x ≠ 0) (c : ℝ) (i j : Fin 2) :
    partialDir i (fun y => (c • invX y) j) x =
      c * (1 / ‖x‖)^2 * ((if i = j then 1 else 0) - 2 * x i / ‖x‖^2 * x j) := by
  have h := (hasFDerivAt_inversion (R := 1) hx).const_smul c
  rw [pd_eval (u := fun y => c • invX y) h.differentiableAt,
    show fderiv ℝ (fun y => c • invX y) x = _ from h.fderiv]
  simp [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    EuclideanSpace.inner_single_right, EuclideanSpace.single, PiLp.single_apply, two_smul, eq_comm]
  ring

lemma inv_lap {x : E 2} (hx : x ≠ 0) (c : ℝ) (j : Fin 2) :
    let u := fun y => (c • invX y) j
    partialDir 0 (partialDir 0 u) x + partialDir 1 (partialDir 1 u) x = 0 := by
  have h := contDiffAt_euclidean.mp ((invX_smooth hx).const_smul c)
  have h₁ : partialDir 0 (fun y => (c • invX y) 0) =ᶠ[𝓝 x]
      -partialDir 1 (fun y => (c • invX y) 1) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [Pi.neg_apply, pd_inv hy, pd_inv hy, if_pos rfl, if_pos rfl]
    have hn := norm_ne_zero_iff.mpr hy
    field_simp
    rw [norm2]
    ring
  have h₂ : partialDir 1 (fun y => (c • invX y) 0) =ᶠ[𝓝 x]
      partialDir 0 (fun y => (c • invX y) 1) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [pd_inv hy, pd_inv hy, if_neg (by decide), if_neg (by decide)]
    ring
  fin_cases j
  · exact cr_lap (h 1) h₁ h₂
  · dsimp only; rw [add_comm]; exact cr_lap (i := 1) (j := 0) (h 0) (by simpa using h₁.symm.neg) h₂.symm


def D (u : E 2 → E 2) (x : E 2) (i j : Fin 2) :=
  partialDir i (fun y => u y j) x

structure Planar (u : E 2 → E 2) (x : E 2) (r : ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ u x
  harm : ∀ j : Fin 2, let f := fun y => u y j
    partialDir 0 (partialDir 0 f) x + partialDir 1 (partialDir 1 f) x = 0
  xx : D u x 0 0 ^ 2 + D u x 1 0 ^ 2 = r
  yy : D u x 0 1 ^ 2 + D u x 1 1 ^ 2 = r
  xy : D u x 0 0 * D u x 0 1 + D u x 1 0 * D u x 1 1 = 0

lemma pd_lin (c : ℝ) (i j : Fin 2) (x : E 2) :
    partialDir i (fun y : E 2 => (c • y) j) x = if i = j then c else 0 := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) x).const_smul c
  rw [pd_eval (u := fun y => c • y) h.differentiableAt,
      show fderiv ℝ (fun y : E 2 => c • y) x = _ from h.fderiv]
  simp [EuclideanSpace.single, PiLp.single_apply, mul_ite, eq_comm]

lemma linear_planar (c : ℝ) (x : E 2) : Planar (fun y => c • y) x (c^2) := by
  refine ⟨contDiffAt_id.const_smul c, ?_, ?_, ?_, ?_⟩
  · intro j
    simp only [show ∀ i, partialDir i (fun y : E 2 => (c • y) j) =
      (fun _ => if i = j then c else 0) from fun i => funext (pd_lin c i j)]
    simp [partialDir]
  all_goals
    simp only [D, pd_lin]
    simp

lemma inverse_planar (c : ℝ) {x : E 2} (hx : x ≠ 0) :
    Planar (fun y => c • invX y) x (c^2 / ‖x‖^4) := by
  refine ⟨(invX_smooth hx).const_smul c, inv_lap hx c, ?_, ?_, ?_⟩
  all_goals
    simp only [D, pd_inv hx]
    norm_num
    have hn := norm_ne_zero_iff.mpr hx
    field_simp
    try rw [show ‖x‖^4 = (‖x‖^2)^2 by ring]
    try rw [norm2]
    ring


lemma Planar.smooth_inc {u : E 2 → E 2} {x r} (h : Planar u x r) :
    ContDiffAt ℝ ∞ (inc ∘ u) x := by
  apply contDiffAt_euclidean.mpr
  intro i
  fin_cases i
  · exact contDiffAt_euclidean.mp h.smooth 0
  · exact contDiffAt_euclidean.mp h.smooth 1
  · exact contDiffAt_const

lemma Planar.tension {u : E 2 → E 2} {x r} (h : Planar u x r) (k : Fin 3) :
    tensionComp g g (inc ∘ u) x k = 0 := by
  have e : laplaceBeltrami g (fun y => inc (u y) k) x = 0 := by
    rw [lap]
    fin_cases k
    · exact mul_eq_zero_of_right _ (h.harm 0)
    · exact mul_eq_zero_of_right _ (h.harm 1)
    · change _ * (partialDir 0 (partialDir 0 (fun _ : E 2 => 0)) x +
          partialDir 1 (partialDir 1 (fun _ : E 2 => 0)) x) = 0
      rw [show partialDir 0 (fun _ : E 2 => 0) = (fun _ => 0) from funext (pd_zero 0),
          show partialDir 1 (fun _ : E 2 => 0) = (fun _ => 0) from funext (pd_zero 1),
          pd_zero, pd_zero, zero_add, mul_zero]
  unfold tensionComp
  simp only [Function.comp_apply, e, zero_add]
  simp [Fin.sum_univ_two, Fin.sum_univ_three, gi, pd_zero]
  have hxx := h.xx
  have hyy := h.yy
  have hxy := h.xy
  unfold D at hxx hyy hxy
  have ht := gamma_trace3 (inc (u x)) rfl k
  linear_combination (cf x)⁻¹ * christoffel g (inc (u x)) k 0 0 * hxx +
    (cf x)⁻¹ * christoffel g (inc (u x)) k 1 1 * hyy +
    (cf x)⁻¹ * (christoffel g (inc (u x)) k 0 1 + christoffel g (inc (u x)) k 1 0) * hxy +
    (cf x)⁻¹ * r * ht

lemma Planar.density {u : E 2 → E 2} {x r} (h : Planar u x r) :
    energyDensity g g (inc ∘ u) x = (cf x)⁻¹ * cf (u x) * r := by
  simp only [energyDensity, Fin.sum_univ_two, Fin.sum_univ_three, gi]
  simp [g, pd_zero]
  have hxx := h.xx
  have hyy := h.yy
  unfold D at hxx hyy
  rw [show cf (inc (u x)) = cf (u x) by simp [cf]]
  linear_combination ((cf x)⁻¹ * cf (u x) / 2) * hxx + ((cf x)⁻¹ * cf (u x) / 2) * hyy


abbrev S := Space 2 1
abbrev M := Space 3 3
def fs : Adapt 2 1 := fun _ _ => id
/- 前两个分支的图把另一分支的坐标减半，抵消每次跳跃时放大一倍的尺度。
第三个分支的图把前两个分支映到同一点，用于处理跳跃时刻的极限。 -/
def fm : Adapt 3 3 := fun i _ => if i = 2 then fun _ => ↑(0 : E 3)
  else OnePoint.map (fun x => (2 : ℝ)⁻¹ • x)
def RS := atlas fs
def RM := atlas fm
def emb (c : ℝ) := OnePoint.map (fun x : E 2 => inc (c • x))
def H (l : Fin 3) (c : ℝ) (p : S) : M := (l, emb c p.2)
def scale (i : Fin 2) (c : ℝ) := if i = 0 then c else c⁻¹
lemma scale_pos (i : Fin 2) {c : ℝ} (hc : 0 < c) : 0 < scale i c := by
  unfold scale; split <;> positivity

lemma inc_smul (c : ℝ) (x : E 2) : inc (c • x) = c • inc x := by
  ext i
  fin_cases i <;> simp

@[simp] lemma inc_zero : inc 0 = 0 := by
  simpa using inc_smul 0 0

lemma inc_inj0 (x : E 2) : inc x = 0 ↔ x = 0 := by
  rw [← norm_eq_zero, inc_norm, norm_eq_zero]

lemma invX_smul (c : ℝ) (x : E n) : invX (c • x) = c⁻¹ • invX x := by
  simp [invX, inversion, norm_smul, smul_smul, mul_pow]
  by_cases h : c = 0
  · simp [h]
  congr 1
  field_simp

lemma invX_inc (x : E 2) : invX (inc x) = inc (invX x) := by
  simp [invX, inversion, inc_smul]

lemma emb_swap {c : ℝ} (hc : 0 < c) (p : P 2) :
    swapX (emb c p) = emb c⁻¹ (swapX p) := by
  induction p using OnePoint.rec with
  | infty => simp [emb]
  | coe x =>
    by_cases h : x = 0
    · simp [h, emb]
    have h' : inc (c • x) ≠ 0 := by simp [inc_inj0, h, hc.ne']
    simp only [emb, OnePoint.map_some, swap_coe h', swap_coe h, invX_inc, invX_smul]

lemma emb_cont {c : ℝ} (hc : 0 < c) : Continuous (emb c) := by
  apply OnePoint.continuous_map
  · have hd : Continuous inc := by
      apply continuous_iff_continuousAt.2
      intro x
      simpa [Function.comp_def] using (linear_planar 1 x).smooth_inc.continuousAt
    exact hd.comp (show Continuous (fun x : E 2 => c • x) by fun_prop)
  rw [coclosedCompact_eq_cocompact, coclosedCompact_eq_cocompact,
    ← Metric.cobounded_eq_cocompact, ← Metric.cobounded_eq_cocompact,
    ← tendsto_norm_atTop_iff_cobounded]
  simp only [inc_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  exact tendsto_norm_cobounded_atTop.const_mul_atTop hc

def loc (i j : Fin 2) (c : ℝ) (x : E 2) : E 2 :=
  scale j c • (if i = j then x else invX x)

lemma loc_eq (i j : Fin 2) {c : ℝ} (hc : 0 < c) (x : E 2) :
    coord (pole j (emb c (pole i (↑x : P 2)))) = inc (loc i j c x) := by
  have h₁ (t : ℝ) (p : P 2) : coord (emb t p) = inc (t • coord p) := by
    induction p using OnePoint.rec with
    | infty => change (0 : E 3) = inc (t • (0 : E 2)); simp
    | coe y => rfl
  fin_cases i <;> fin_cases j <;> simp [pole, loc, scale, emb_swap hc, h₁]

lemma loc_ne (i j : Fin 2) {c : ℝ} (_hc : 0 < c) {x : E 2}
    (h : pole j (emb c (pole i (↑x : P 2))) ≠ OnePoint.infty) (hne : i ≠ j) :
    x ≠ 0 := by
  rintro rfl
  fin_cases i <;> fin_cases j <;> simp_all [pole, emb]

def rate (i j : Fin 2) (c : ℝ) (x : E 2) : ℝ :=
  if i = j then (scale j c)^2 else (scale j c)^2 / ‖x‖^4
lemma loc_planar (i j : Fin 2) {c : ℝ} (hc : 0 < c) {x : E 2}
    (h : pole j (emb c (pole i (↑x : P 2))) ≠ OnePoint.infty) :
    Planar (loc i j c) x (rate i j c x) := by
  unfold loc rate
  split_ifs with he
  · exact linear_planar _ _
  · exact inverse_planar _ (loc_ne i j hc h he)

lemma H_chart (l : Fin 3) {c : ℝ} (hc : 0 < c) (a : Ind 1) (b : Ind 3)
    (hl : l = (idx 3 b).1) :
    RM.charts b ∘ H l c ∘ (RS.charts a).symm =
    inc ∘ loc (idx 1 a).2 (idx 3 b).2 c := by
  funext x
  change coord (pole (idx 3 b).2 (if l = (idx 3 b).1 then
    emb c (pole (idx 1 a).2 (↑x : P 2)) else _)) = _
  rw [if_pos hl]
  exact loc_eq _ _ hc x

lemma H_smooth (l : Fin 3) {c : ℝ} (hc : 0 < c) : IsSmoothMap RS RM (H l c) := by
  refine ⟨continuous_const.prodMk ((emb_cont hc).comp continuous_snd), ?_⟩
  intro a b x hx
  rw [H_chart l hc a b hx.2.1]
  exact (loc_planar _ _ hc hx.2.2).smooth_inc.contDiffWithinAt


open MeasureTheory

def den (c : ℝ) (x : E 2) := cf (c • x) * c^2
def part (c : ℝ) (x : E 2) := weight (↑x : P 2) * den c x

lemma den_inv {c : ℝ} (hc : 0 < c) {x : E 2} (hx : x ≠ 0) :
    den c⁻¹ (invX x) / ‖x‖^4 = den c x := by
  have hn := norm_pos_iff.mpr hx
  simp only [den, cf, norm_smul, Real.norm_eq_abs, abs_of_pos hc, abs_inv, invX_norm]
  field_simp
  ring

lemma loc_energy (i j : Fin 2) {c : ℝ} (hc : 0 < c) {x : E 2}
    (h : pole j (emb c (pole i (↑x : P 2))) ≠ OnePoint.infty) :
    energyDensity g g (inc ∘ loc i j c) x = (cf x)⁻¹ * den (scale i c) x := by
  rw [(loc_planar i j hc h).density]
  by_cases he : i = j
  · subst j; simp [loc, rate, den, mul_assoc]
  have hn := loc_ne i j hc h he
  have hs : scale j c = (scale i c)⁻¹ := by
    fin_cases i <;> fin_cases j <;> simp_all [scale]
  rw [← den_inv (scale_pos i hc) hn]
  simp only [loc, rate, if_neg he, hs, den]
  ring

lemma H_energy (l : Fin 3) {c : ℝ} (hc : 0 < c) :
    totalEnergy RS RM (H l c) = (∫ x, part c x) + (∫ x, part c⁻¹ x) := by
  have he (a : Ind 1) (x : E 2) (b : Ind 3)
      (hb : H l c ((RS.charts a).symm x) ∈ (RM.charts b).source) :
      RS.pou a ((RS.charts a).symm x) * Real.sqrt (RS.g a x).det *
        energyDensity (RS.g a) (RM.g b) (RM.charts b ∘ H l c ∘ (RS.charts a).symm) x =
        part (scale (idx 1 a).2 c) x := by
    rw [H_chart l hc a b hb.1]
    change (if (idx 1 a).1 = (idx 1 a).1 then
      weight (pole (idx 1 a).2 (pole (idx 1 a).2 (↑x : P 2))) else 0) *
      Real.sqrt (g x).det * energyDensity g g _ _ = _
    rw [if_pos rfl, pole_pole, loc_energy _ _ hc hb.2]
    have ed : (g x).det = (cf x)^2 := by simp [g, Matrix.det_diagonal]
    rw [ed, Real.sqrt_sq (cf_pos x).le, part]
    have := cf_pos x
    field_simp
  unfold totalEnergy
  trans ∑ a : Ind 1, ∫ x, part (scale (idx 1 a).2 c) x
  · apply Finset.sum_congr rfl
    intro a _
    change (∫ x in (Set.univ : Set (E 2)), _) = _
    rw [setIntegral_univ]
    apply integral_congr_ae
    filter_upwards with x
    rw [dif_pos (RM.cover _)]
    exact he a x _ (Classical.choose_spec (RM.cover _))
  · rw [(idx 1).sum_comp (fun a => ∫ x, part (scale a.2 c) x)]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, scale]

lemma part_int (c : ℝ) : Integrable (part c) := by
  have hw : Continuous (fun x : E 2 => weight (↑x : P 2)) :=
    (w_diff 0 0).continuous
  have hd : Continuous (den c) := by
    unfold den
    have := cf_diff (n := 2) |>.continuous
    fun_prop
  apply (hw.mul hd).integrable_of_hasCompactSupport
  refine (isCompact_closedBall (0 : E 2) 2).of_isClosed_subset (isClosed_tsupport _) ?_
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! ht
  apply hx
  change weight (↑x : P 2) * den c x = 0
  rw [w_coe, Real.smoothTransition.zero_of_nonpos, zero_mul]
  rw [sub_nonpos, div_le_iff₀ (by positivity)]
  nlinarith

lemma jac_inv {x : E 2} (hx : x ≠ 0) :
    |(fderiv ℝ invX x).det| = (‖x‖^4)⁻¹ := by
  rw [show fderiv ℝ invX x = _ from (hasFDerivAt_inversion (R := 1) hx).fderiv]
  change |LinearMap.det (((1 / dist x 0)^2 : ℝ) • (ℝ ∙ (x - 0))ᗮ.reflection.toLinearMap)| = _
  rw [LinearMap.det_smul, Submodule.det_reflection]
  simp [abs_mul, abs_pow]
  ring

lemma energy_eq {c : ℝ} (hc : 0 < c) :
    (∫ x, part c x) + (∫ x, part c⁻¹ x) = ∫ x : E 2, cf x := by
  let s := ({0}ᶜ : Set (E 2))
  have hs : MeasurableSet s := (measurableSet_singleton _).compl
  have hf : ∀ x ∈ s, HasFDerivWithinAt invX (fderiv ℝ invX x) s x :=
    fun x hx => ((invX_smooth hx).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hi : InjOn invX s := (inversion_injective _ one_ne_zero).injOn
  have he : invX '' s = s := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact mt (invX_eq_zero y).mp hy
    · intro hx
      exact ⟨invX x, mt (invX_eq_zero x).mp hx, invX_invX x⟩
  have h1 := integral_image_eq_integral_abs_det_fderiv_smul volume hs hf hi (part c⁻¹)
  have h2 := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hf hi (part c⁻¹)
  rw [he] at h1 h2
  simp only [IntegrableOn, s, restrict_compl_singleton] at h1 h2
  rw [h1, ← integral_add (part_int _) (h2.mp (part_int _))]
  trans ∫ x, den c x
  · apply integral_congr_ae
    filter_upwards [volume.ae_ne 0] with x hx
    rw [jac_inv hx, smul_eq_mul, part, part, ← swap_coe hx, w_flip]
    rw [← den_inv hc hx]
    ring
  · unfold den
    rw [integral_mul_const, Measure.integral_comp_smul_of_nonneg volume cf c (hR := hc.le)]
    simp [smul_eq_mul]
    field_simp


def planar (z : Sphere2) : E 2 := WithLp.toLp 2 ![z.val 0, z.val 1]
def sph (z : Sphere2) : P 2 :=
  if z.val 2 = 1 then OnePoint.infty else ↑((1 - z.val 2)⁻¹ • planar z)

lemma planar_sq (z : Sphere2) : ‖planar z‖^2 = 1 - z.val 2 ^ 2 := by
  have h := real_inner_self_eq_norm_sq z.val
  rw [EuclideanSpace.inner_eq_star_dotProduct, z.property] at h
  simp [dotProduct, Fin.sum_univ_three] at h
  rw [norm2]
  change z.val 0 ^ 2 + z.val 1 ^ 2 = _
  nlinarith

lemma sph_alt {z : Sphere2} (h : 1 + z.val 2 ≠ 0) :
    sph z = swapX (↑((1 + z.val 2)⁻¹ • planar z) : P 2) := by
  unfold sph
  split_ifs with e
  · have hp : planar z = 0 := by
      apply norm_eq_zero.mp
      nlinarith [planar_sq z]
    rw [hp, smul_zero, swap_zero]
  have hp : planar z ≠ 0 := by
    intro hn
    have h' := planar_sq z
    rw [hn, norm_zero] at h'
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm e)) h (by nlinarith)
  rw [swap_coe (smul_ne_zero (inv_ne_zero h) hp), invX_smul, inv_inv]
  simp only [invX, inversion, dist_zero_right, vsub_eq_sub, sub_zero,
    vadd_eq_add, add_zero, smul_smul, div_pow, planar_sq, one_pow]
  congr 2
  rw [show 1 - z.val 2^2 = (1 - z.val 2) * (1 + z.val 2) by ring]
  field_simp

lemma sph_cont : Continuous sph := by
  have hp : Continuous planar := by
    rw [show planar = fun z : Sphere2 => (z.val 0) • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      (z.val 1) • EuclideanSpace.single 1 1 by
        funext z; ext i; fin_cases i <;> simp [planar, EuclideanSpace.single]]
    fun_prop
  have hz : Continuous (fun z : Sphere2 => z.val 2) := by fun_prop
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases h : z.val 2 = 1
  · have hn : 1 + z.val 2 ≠ 0 := by rw [h]; norm_num
    have ht := (continuous_const (y := (1 : ℝ))).add hz
    apply (swap_cont.continuousAt.comp (OnePoint.continuous_coe.continuousAt.comp
      ((ht.continuousAt.inv₀ hn).smul hp.continuousAt))).congr
    filter_upwards [ht.continuousAt.eventually_ne hn] with x hx using (sph_alt hx).symm
  · have hn := sub_ne_zero.mpr (Ne.symm h)
    have ht := (continuous_const (y := (1 : ℝ))).sub hz
    apply (OnePoint.continuous_coe.continuousAt.comp
      ((ht.continuousAt.inv₀ hn).smul hp.continuousAt)).congr
    filter_upwards [hz.continuousAt.eventually_ne h] with x hx
    exact (if_neg hx).symm

lemma sph_s (x : E 2) : sph (stereoSouth x) = (↑x : P 2) := by
  have hd : 1 + (x 0 * x 0 + x 1 * x 1) ≠ 0 := by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
  have he : 1 - (stereoSouth x).val 2 = 2 / (1 + (x 0 * x 0 + x 1 * x 1)) := by
    simp [stereoSouth, stereoInv]
    field_simp
    ring
  have hn : (stereoSouth x).val 2 ≠ 1 := fun h =>
    div_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hd (by rw [← he, h, sub_self])
  rw [sph, if_neg hn, he, OnePoint.coe_eq_coe]
  ext i
  fin_cases i <;> simp [planar, stereoSouth, stereoInv] <;> field_simp

lemma sph_n (x : E 2) : sph (stereoNorth x) = swapX (↑x : P 2) := by
  have hd : 1 + (x 0 * x 0 + x 1 * x 1) ≠ 0 := by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
  have he : 1 + (stereoNorth x).val 2 = 2 / (1 + (x 0 * x 0 + x 1 * x 1)) := by
    simp [stereoNorth, stereoInv]
    field_simp
    ring
  rw [sph_alt (by rw [he]; exact div_ne_zero (by norm_num) hd), he]
  congr 2
  ext i
  fin_cases i <;> simp [planar, stereoNorth, stereoInv] <;> field_simp

def U (z : Sphere2) : M := (1, emb 1 (sph z))
lemma U_coords (i : Fin 2) (σ : E 2 → Sphere2)
    (hσ : ∀ y, sph (σ y) = pole i (↑y : P 2)) (b : Ind 3) (y : E 2)
    (h : U (σ y) ∈ (RM.charts b).source) :
    ContDiffAt ℝ ∞ (RM.charts b ∘ U ∘ σ) y ∧
      ∀ k, tensionComp roundSphereMetric (RM.g b) (RM.charts b ∘ U ∘ σ) y k = 0 := by
  have hl : (1 : Fin 3) = (idx 3 b).1 := h.1
  have hn : pole (idx 3 b).2 (emb 1 (sph (σ y))) ≠ OnePoint.infty := h.2
  rw [hσ] at hn
  have he : RM.charts b ∘ U ∘ σ = inc ∘ loc i (idx 3 b).2 1 := by
    funext x
    change coord (pole (idx 3 b).2 (if (1 : Fin 3) = (idx 3 b).1 then
      emb 1 (sph (σ x)) else _)) = _
    rw [if_pos hl, hσ]
    exact loc_eq _ _ one_pos x
  rw [he, round_eq]
  have hp := loc_planar i (idx 3 b).2 one_pos hn
  exact ⟨hp.smooth_inc, hp.tension⟩

lemma U_harm : IsHarmonicSphereMap RM U := by
  have s := U_coords 0 stereoSouth sph_s
  have n := U_coords 1 stereoNorth sph_n
  exact ⟨⟨continuous_const.prodMk ((emb_cont one_pos).comp sph_cont), fun b =>
    ⟨fun y h => (s b y h).1.contDiffWithinAt, fun y h => (n b y h).1.contDiffWithinAt⟩⟩,
    fun y b k => ⟨fun h => (s b y h).2 k, fun h => (n b y h).2 k⟩⟩

lemma U_ne : ∃ z w, U z ≠ U w := by
  refine ⟨stereoSouth 0, stereoNorth 0, ?_⟩
  simp [U, sph_s, sph_n, emb]


def cut (n : ℕ) : ℝ := 1 - (1/2 : ℝ)^(n+1)
lemma cut_mono : StrictMono cut := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp only [cut, sub_lt_sub_iff_left]
  rw [pow_succ _ (n+1)]
  have h : 0 < (1/2 : ℝ)^(n+1) := by positivity
  linarith
lemma cut_lt (n : ℕ) : cut n < 1 := sub_lt_self _ (by positivity)
lemma cut_pos (n : ℕ) : 0 < cut n := lt_of_lt_of_le (by norm_num [cut] : 0 < cut 0)
    (cut_mono.monotone (Nat.zero_le n))
lemma cut_lim : Tendsto cut atTop (𝓝 1) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  unfold cut
  simpa only [pow_succ, zero_mul, sub_zero] using
    (tendsto_const_nhds (x := (1:ℝ))).sub (h.mul_const (1/2 : ℝ))
lemma cut_ex {t : ℝ} (ht : t < 1) : ∃ n, t ≤ cut n :=
  (cut_lim.eventually (le_mem_nhds ht)).exists

def step (t : ℝ) := if h : t < 1 then Nat.find (cut_ex h) else 0
lemma step_max {t : ℝ} (ht : t < 1) : t ≤ cut (step t) := by
  rw [step, dif_pos ht]; exact Nat.find_spec (cut_ex ht)
lemma step_min {t : ℝ} (ht : t < 1) {n : ℕ} (hn : t ≤ cut n) : step t ≤ n := by
  rw [step, dif_pos ht]; exact Nat.find_min' (cut_ex ht) hn
lemma step_cut (n : ℕ) : step (cut n) = n :=
  le_antisymm (step_min (cut_lt n) le_rfl) (cut_mono.le_iff_le.mp (step_max (cut_lt n)))

lemma step_near {t : ℝ} (ht : t < 1) :
    ∀ᶠ s in 𝓝 t, s < 1 ∧ (step s = step t ∨ step s = step t + 1) := by
  have hu := (step_max ht).trans_lt (cut_mono (Nat.lt_succ_self _))
  have hl : ∀ᶠ s in 𝓝 t, step t ≤ step s := by
    by_cases he : step t = 0
    · simp [he]
    have hp : cut (step t - 1) < t := by
      by_contra! hn
      have := step_min ht hn
      omega
    filter_upwards [Ioo_mem_nhds hp ht] with s hs
    have := cut_mono.lt_iff_lt.mp (hs.1.trans_le (step_max hs.2))
    omega
  filter_upwards [hl, Iio_mem_nhds hu] with s hs hs'
  have h : s < cut (step t + 1) := hs'
  have h1 := h.trans (cut_lt _)
  have := step_min h1 h.le
  exact ⟨h1, by omega⟩

def tag (n : ℕ) : Fin 3 := if Even n then 0 else 1
lemma tag_ne (n : ℕ) : tag (n+1) ≠ tag n := by
  by_cases h : Even n <;> simp [tag, Nat.even_add_one, h]
lemma tag_two (n : ℕ) : tag n ≠ 2 := by unfold tag; split <;> decide
def stage (n : ℕ) : S → M := H (tag n) (2^n)
def base : S := (0, ↑(0 : E 2))
def last : M := (2, ↑(0 : E 3))
def walk (p : S) (t : ℝ) : M := if t < 1 then stage (step t) p else last
lemma walk_zero (p : S) : walk p 0 = stage 0 p := by
  have hh : step 0 = 0 := Nat.eq_zero_of_le_zero (step_min zero_lt_one (cut_pos 0).le)
  simp [walk, hh]

lemma stage_step (a : Ind 3) (n : ℕ) (ha : tag n = (idx 3 a).1) (p : S) :
    RM.charts a (stage (n+1) p) = RM.charts a (stage n p) := by
  have hn : tag (n+1) ≠ (idx 3 a).1 := ha ▸ tag_ne n
  have ht : (idx 3 a).1 ≠ 2 := ha ▸ tag_two n
  have he : OnePoint.map (fun x : E 3 => (2 : ℝ)⁻¹ • x) (emb (2^(n+1)) p.2) =
      emb (2^n) p.2 := by
    generalize p.2 = z
    induction z using OnePoint.rec with
    | infty => rfl
    | coe x =>
      simp only [emb, OnePoint.map_some, inc_smul, smul_smul, pow_succ]
      rw [show (2:ℝ)⁻¹ * (2^n * 2) = 2^n by ring]
  change coord (pole (idx 3 a).2 (if tag (n+1) = (idx 3 a).1 then _
      else fm _ _ (emb (2^(n+1)) p.2))) =
    coord (pole (idx 3 a).2 (if tag n = (idx 3 a).1 then emb (2^n) p.2 else _))
  rw [if_neg hn, if_pos ha, fm, if_neg ht, he]

lemma seen (a : Ind 3) (p : S) (t : ℝ) (h : walk p t ∈ (RM.charts a).source) :
    ∀ᶠ s in 𝓝 t, ∀ q : S, RM.charts a (walk q s) = RM.charts a (walk q t) := by
  have hl : (walk p t).1 = (idx 3 a).1 := h.1
  by_cases ht : t < 1
  · rw [walk, if_pos ht] at hl
    filter_upwards [step_near ht] with s hs q
    rw [walk, walk, if_pos ht, if_pos hs.1]
    rcases hs.2 with e|e
    · rw [e]
    · rw [e]; exact stage_step a _ hl q
  rw [walk, if_neg ht] at hl
  have he : (2 : Fin 3) = (idx 3 a).1 := hl
  refine Eventually.of_forall fun s q => ?_
  rw [walk, walk, if_neg ht]
  split_ifs with hs
  · have hn : tag (step s) ≠ (idx 3 a).1 := by rw [← he]; exact tag_two _
    change coord (pole (idx 3 a).2 (if tag (step s) = (idx 3 a).1 then _
        else fm (idx 3 a).1 _ _)) =
      coord (pole (idx 3 a).2 (if (2 : Fin 3) = (idx 3 a).1 then ↑(0 : E 3) else _))
    rw [if_neg hn, if_pos he, fm, if_pos he.symm]
  · rfl

lemma walk_energy (t : ℝ) :
    totalEnergy RS RM (fun x => walk x t) =
    if t < 1 then ∫ x : E 2, cf x else 0 := by
  by_cases h : t < 1
  · simp only [walk, if_pos h, stage]
    exact (H_energy _ (by positivity : (0:ℝ) < 2^(step t))).trans (energy_eq (by positivity))
  simp only [walk, if_neg h, totalEnergy]
  simp [energyDensity, Function.comp_def, partialDir]

lemma walk_noninc (s t : ℝ) (hst : s ≤ t) :
    totalEnergy RS RM (fun x => walk x t) ≤ totalEnergy RS RM (fun x => walk x s) := by
  rw [walk_energy, walk_energy]
  split_ifs with ht hs hs
  · exact le_rfl
  · exact False.elim (hs (hst.trans_lt ht))
  · exact integral_nonneg (fun x => (cf_pos x).le)
  · exact le_rfl

/- 每个时间切片都是调和的赤道嵌入或常值映射。对包含当前像点的每张图，
图在其他分支上的取值保证了坐标表达式在时间上局部恒定。 -/
lemma slice_reg (a : Ind 1) (b : Ind 3) (x : E 2) (t : ℝ)
    (h : walk ((RS.charts a).symm x) t ∈ (RM.charts b).source) :
    let v := fun y => RM.charts b (walk ((RS.charts a).symm y) t)
    ContDiffAt ℝ ∞ v x ∧ ∀ k, tensionComp (RS.g a) (RM.g b) v x k = 0 := by
  by_cases ht : t < 1
  · simp only [walk, if_pos ht, stage] at h ⊢
    have hc : (0 : ℝ) < 2 ^ step t := by positivity
    have e := H_chart (tag (step t)) hc a b h.1
    simp only [Function.comp_def] at e
    rw [e]
    have hp := loc_planar (idx 1 a).2 (idx 3 b).2 hc h.2
    exact ⟨hp.smooth_inc, hp.tension⟩
  simp only [walk, if_neg ht]
  refine ⟨contDiffAt_const, fun k => ?_⟩
  have hconst (j : Fin 2) (r : ℝ) : partialDir j (fun _ : E 2 => r) = (fun _ => 0) := by
    funext y
    simp [partialDir]
  simp [tensionComp, laplaceBeltrami, hconst]

lemma spacetime (f : ℝ → ℝ) (hf : Continuous f) (a : Ind 1) (b : Ind 3)
    (p : S) (t : ℝ) (ha : p ∈ (RS.charts a).source)
    (hb : walk p (f t) ∈ (RM.charts b).source) :
    ContDiffAt ℝ ∞
      (fun z : E 2 × ℝ => RM.charts b (walk ((RS.charts a).symm z.1) (f z.2)))
      (RS.charts a p, t) := by
  have hb' : walk ((RS.charts a).symm (RS.charts a p)) (f t) ∈ (RM.charts b).source := by
    rw [(RS.charts a).left_inv ha]
    exact hb
  have h := (slice_reg a b _ _ hb').1
  apply (h.comp (RS.charts a p, t) contDiffAt_fst).congr_of_eventuallyEq
  have hs := (hf.comp continuous_snd : Continuous (fun z : E 2 × ℝ => f z.2)).continuousAt
    (x := (RS.charts a p, t))
  filter_upwards [hs.eventually (seen b p _ hb)] with z hz
  exact hz _

lemma heat (f : ℝ → ℝ) (hf : Continuous f) (a : Ind 1) (b : Ind 3)
    (p : S) (t : ℝ) (ha : p ∈ (RS.charts a).source)
    (hb : walk p (f t) ∈ (RM.charts b).source) (k : Fin 3) :
    deriv (fun s => RM.charts b (walk p (f s)) k) t =
      tensionComp (RS.g a) (RM.g b)
        (fun y => RM.charts b (walk ((RS.charts a).symm y) (f t))) (RS.charts a p) k := by
  have hb' : walk ((RS.charts a).symm (RS.charts a p)) (f t) ∈ (RM.charts b).source := by
    rw [(RS.charts a).left_inv ha]
    exact hb
  have he : (fun s => RM.charts b (walk p (f s)) k) =ᶠ[𝓝 t]
      (fun _ => RM.charts b (walk p (f t)) k) := by
    filter_upwards [hf.continuousAt.eventually (seen b p _ hb)] with s hs
    rw [hs p]
  rw [he.deriv_eq, deriv_const, (slice_reg a b _ _ hb').2 k]

def half : E 2 ≃ₗ[ℝ] E 2 where
  toFun x := (2 : ℝ)⁻¹ • x
  invFun x := (2 : ℝ) • x
  left_inv x := by simp [smul_smul]
  right_inv x := by simp [smul_smul]
  map_add' := smul_add _
  map_smul' c x := smul_comm _ _ _

def south : Ind 1 := (idx 1).symm (0, 0)

lemma south_base : RS.charts south base = 0 ∧ base ∈ (RS.charts south).source := by
  change chart fs (idx 1 south) base = 0 ∧ base ∈ (chart fs (idx 1 south)).source
  rw [south, Equiv.apply_symm_apply]
  exact ⟨rfl, rfl, OnePoint.coe_ne_infty _⟩

lemma half_iso (v w : E 2) :
    ∑ i : Fin 2, ∑ j : Fin 2, RS.g south (RS.charts south base) i j * (half v) i * (half w) j =
    v 0 * w 0 + v 1 * w 1 := by
  rw [south_base.1]
  change ∑ i : Fin 2, ∑ j : Fin 2, g 0 i j * ((2:ℝ)⁻¹ • v) i * ((2:ℝ)⁻¹ • w) j = _
  norm_num [Fin.sum_univ_two, g, Matrix.diagonal_apply, cf]
  ring

def oddIdx (m : ℕ) := 2*m + 1
def radius (m : ℕ) := (1/2 : ℝ)^(2*m)
lemma radius_lim : Tendsto radius atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  exact h.comp (tendsto_atTop_mono (f := id) (g := fun m : ℕ => 2 * m) (fun m => by dsimp; omega)
    (tendsto_id : Tendsto id atTop (atTop : Filter ℕ)))

/- 奇数阶段落在分支 1。对空间重标度后，整个切片与 U 的南极坐标表达逐点相等。 -/
lemma rescale (m : ℕ) (y : E 2) :
    walk ((RS.charts south).symm (RS.charts south base + radius m • half y))
      (cut (oddIdx m)) = U (stereoSouth y) := by
  have ht : tag (oddIdx m) = 1 := by simp [tag, oddIdx]
  rw [walk, if_pos (cut_lt _), step_cut, stage, ht, south_base.1, zero_add, U, sph_s]
  change H 1 _ ((chart fs (idx 1 south)).symm _) = _
  rw [south, Equiv.apply_symm_apply]
  change ((1 : Fin 3), (↑(inc ((2:ℝ)^oddIdx m • (radius m • ((2:ℝ)⁻¹ • y)))) : P 3)) =
    (1, (↑(inc ((1:ℝ) • y)) : P 3))
  rw [smul_smul, smul_smul, oddIdx, radius, pow_succ, one_div, inv_pow,
    show (2:ℝ)^(2*m)*2 * ((2:ℝ)^(2*m))⁻¹ * 2⁻¹ = 1 by field_simp]

lemma bubble : HasBubbleAt RS RM walk base 1 U := by
  refine ⟨south, half, fun _ => base, cut ∘ oddIdx, radius, south_base.2, half_iso,
    tendsto_const_nhds, cut_lim.comp ?_, fun m => ⟨cut_pos _, (cut_lt _).le⟩,
    fun m => by unfold radius; positivity, radius_lim, fun _ => south_base.2, ?_⟩
  · exact tendsto_atTop_mono (f := id) (g := oddIdx) (fun m => by simp only [id, oddIdx]; omega) tendsto_id
  intro d ε R hε _
  refine ⟨0, fun m _ b y _ => ⟨Set.mem_univ _, ?_⟩⟩
  simp only [Function.comp_apply, rescale, sub_self, norm_zero, hε, and_true, imp_self]

def initial := stage 0

lemma initial_smooth : IsSmoothMap RS RM initial :=
  H_smooth _ (by positivity : (0 : ℝ) < 2 ^ (0 : ℕ))

def moving : StruweFlow RS RM initial where
  Φ := walk
  sing := {(base, 1)}
  sing_pos p hp := by
    rw [Finset.mem_singleton] at hp
    subst p
    exact one_pos
  init := walk_zero
  smooth_away a b p t _ _ := spacetime id continuous_id a b p t
  heat_eq p t _ _ a b := heat id continuous_id a b p t
  energy_noninc s t _ := walk_noninc s t
  sing_bubble p hp := by
    rw [Finset.mem_singleton] at hp
    subst p
    exact ⟨U, U_harm, U_ne, bubble⟩

def stationary : StruweFlow RS RM initial where
  Φ p _ := walk p 0
  sing := ∅
  sing_pos _ h := False.elim (Finset.notMem_empty _ h)
  init := walk_zero
  smooth_away a b p t _ _ := spacetime (fun _ => 0) continuous_const a b p t
  heat_eq p t _ _ a b := heat (fun _ => 0) continuous_const a b p t
  energy_noninc _ _ _ _ := le_rfl
  sing_bubble _ h := False.elim (Finset.notMem_empty _ h)

/- 静止流始终留在分支 0，连 U 在原点所要求的图的定义域都无法进入。 -/
lemma no_bubble : ¬ HasBubbleAt RS RM stationary.Φ base 1 U := by
  rintro ⟨a, A, xm, tm, rm, _, _, _, _, _, _, _, _, h⟩
  obtain ⟨b,hb⟩ := RM.cover (U (stereoSouth 0))
  obtain ⟨K,hK⟩ := h 0 1 1 one_pos one_pos
  have hs := ((hK K le_rfl b 0 (by simp)).2 hb).1
  have he : ∀ p t, (stationary.Φ p t).1 = (0 : Fin 3) := by
    intro p t
    change (walk p 0).1 = _
    rw [walk_zero]
    change tag 0 = _
    simp [tag]
  have hu : (1 : Fin 3) = (idx 3 b).1 := hb.1
  have hc : (0 : Fin 3) = (idx 3 b).1 := (he _ _).symm.trans hs.1
  exact (by decide : (0 : Fin 3) ≠ 1) (hc.trans hu.symm)

lemma initial_conv : TendstoCInf RS RM (fun _ => initial) initial := by
  refine ⟨fun _ => tendsto_const_nhds, fun d ε hε => ⟨0, ?_⟩⟩
  intro k _ a b x _ hx
  exact ⟨hx, by simpa using hε⟩

lemma sphere_conv : TendstoSphereCInf RM (fun _ => U) U := by
  refine ⟨fun _ => tendsto_const_nhds, fun d ε R hε _ => ⟨0, ?_⟩⟩
  intro k _ b y _
  constructor <;> intro hy <;> exact ⟨hy, by simpa using hε⟩

end Jump

open Jump

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357021.main) := by
  intro h
  exact no_bubble (h S M RS RM initial initial_smooth stationary
    (fun _ => initial) (fun _ => initial_smooth) initial_conv (fun _ => moving)
    1 one_pos (fun _ => base) (fun _ => 1) base
    (fun _ => ⟨Finset.mem_singleton_self _, le_rfl⟩)
    tendsto_const_nhds tendsto_const_nhds (fun _ => U) U
    (fun _ => ⟨U_harm, bubble⟩) U_harm sphere_conv)

end
