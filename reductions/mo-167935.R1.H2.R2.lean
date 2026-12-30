import OMAReductions.R_mo_167935_R1

-- Credit: @kumagi
/-!
# Nonzero coordinates and local action increments

Source: MathOverflow 167935, last question, with the reciprocal affine model
fixed by the upstream statement. This is a conditional reduction.

The geometric search is for n+1 scalar functions on a closed non-torus.
The reciprocal coordinates can be omitted: their contribution changes the
weight of each signed area to 1 minus the reciprocal fourth power of the
modulus. Smoothness and separation of tangent vectors pass to the graph.
Compactness promotes continuous injectivity to a topological embedding.

Only germs of primitives are needed, subject to a period test. A move within
a patch adds the difference of the two values of its primitive. Any finite
chain ending at the same point must return the real coordinate to its initial
value. Reachability from one point is clopen, and path independence produces
a global smooth primitive. A global primitive conversely gives these data by
using it on every patch, since the increments telescope.

The separate analytic task is the finite-dimensional immersion criterion in
the chart-based definition. The varying modulus follows from the sibling
obstruction of @bigdegenenergy, reproduced and credited below.
-/
namespace OMA.R_mo_167935_R1_H2_R2

open scoped Manifold ContDiff
open OMA.S_mo_167935
open Filter Topology

/-- A finite chain through overlapping patches carries a real coordinate.
Zero change on every closed chain gives a potential, locally a translate of
each patch primitive. This does not require a simply connected domain. -/
lemma glue {L : Type} [TopologicalSpace L] [ConnectedSpace L]
    (U : L → Set L) (P : L → L → ℝ) (nb : ∀ x, U x ∈ 𝓝 x)
    (period : (∀ x : L, ∀ s t : ℝ, Relation.ReflTransGen
        (fun a b : L × ℝ => ∃ i, a.1 ∈ U i ∧ b.1 ∈ U i ∧ b.2 - a.2 = P i b.1 - P i a.1)
        (x, s) (x, t) → s = t)) :
    ∃ h : L → ℝ, ∀ x, ∃ c : ℝ, h =ᶠ[𝓝 x] fun y => P x y + c := by
  let R (a b : L × ℝ) := ∃ i, a.1 ∈ U i ∧ b.1 ∈ U i ∧ b.2 - a.2 = P i b.1 - P i a.1
  have rev {a b} (e : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
    induction e with
    | refl => exact .refl
    | tail _ step ih =>
      obtain ⟨i, x, y, d⟩ := step
      exact (Relation.ReflTransGen.single (r := R) ⟨i, y, x, by linarith⟩).trans ih
  obtain ⟨o⟩ := (inferInstance : Nonempty L)
  let S : Set L := {x | ∃ t, Relation.ReflTransGen R (o, 0) (x, t)}
  have move {x y i} (hx : x ∈ U i) (hy : y ∈ U i) (a : x ∈ S) : y ∈ S := by
    obtain ⟨t, path⟩ := a
    refine ⟨t + (P i y - P i x), path.tail ⟨i, hx, hy, ?_⟩⟩
    simp
  have cl : IsClopen S := by
    constructor
    · apply isOpen_compl_iff.mp
      refine isOpen_iff_mem_nhds.mpr fun x hx => Filter.mem_of_superset (nb x) ?_
      intro y hy h
      exact hx (move hy (mem_of_mem_nhds (nb x)) h)
    · refine isOpen_iff_mem_nhds.mpr fun x hx => Filter.mem_of_superset (nb x) ?_
      exact fun _ hy => move (mem_of_mem_nhds (nb x)) hy hx
  have all := cl.eq_univ ⟨o, 0, .refl⟩
  have reached (x : L) : ∃ t, Relation.ReflTransGen R (o, 0) (x, t) :=
    show x ∈ S by rw [all]; trivial
  choose h path using reached
  refine ⟨h, fun x => ⟨h x - P x x, ?_⟩⟩
  filter_upwards [nb x] with y hy
  have e : R (x, h x) (y, P x y + (h x - P x x)) :=
    ⟨x, mem_of_mem_nhds (nb x), hy, by dsimp; ring⟩
  exact period y _ _ ((rev (path y)).trans ((path x).tail e))

/-- Inverting a complex coordinate reverses the angular term and rescales
it by the reciprocal fourth power of the radius. -/
lemma reciprocal_area (z w : ℂ) (hz : z ≠ 0) :
    (z⁻¹).re * (-(w / z^2)).im - (z⁻¹).im * (-(w / z^2)).re =
      -(z.re * w.im - z.im * w.re) / (Complex.normSq z)^2 := by
  have pos := Complex.normSq_pos.mpr hz
  rw [Complex.inv_re, Complex.inv_im, Complex.neg_im, Complex.neg_re,
    Complex.div_im, Complex.div_re, map_pow, pow_two z, Complex.mul_re, Complex.mul_im]
  field_simp
  simp only [Complex.normSq_apply]
  ring

section Coordinates

variable {n : ℕ} {L : Type} [TopologicalSpace L]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) L]

lemma reciprocal_smooth (f : L → ℂ) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ f)
    (ne : ∀ x, f x ≠ 0) : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ (fun x => (f x)⁻¹) := by
  intro x
  have hi : ContDiffAt ℝ ∞ (fun z : ℂ => z⁻¹) (f x) :=
    (contDiffAt_id (𝕜 := ℝ) (n := ∞) (x := f x)).inv (ne x)
  exact hi.contMDiffAt.comp x (hf x)

lemma reciprocal_derivative (f : L → ℂ) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ f)
    (ne : ∀ x, f x ≠ 0) (x : L) (v : TangentSpace (𝓡 n) x) :
    mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (fun y => (f y)⁻¹) x v =
      -((show ℂ from mfderiv (𝓡 n) 𝓘(ℝ, ℂ) f x v) / f x ^ 2) := by
  have hi := ((hasDerivAt_inv (ne x)).hasFDerivAt.restrictScalars ℝ).hasMFDerivAt
  have hc := hi.comp x ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt
  change mfderiv (𝓡 n) 𝓘(ℝ, ℂ) ((fun z : ℂ => z⁻¹) ∘ f) x v = _
  rw [hc.mfderiv]
  change (show ℂ from mfderiv (𝓡 n) 𝓘(ℝ, ℂ) f x v) * (-(f x ^ 2)⁻¹) = _
  rw [mul_neg, div_eq_mul_inv]

lemma project_derivative (F : L → Ambient n) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, Ambient n) ∞ F)
    (x : L) (v : TangentSpace (𝓡 n) x) (j : Fin (n+1) ⊕ Fin (n+1)) :
    (mfderiv (𝓡 n) 𝓘(ℝ, Ambient n) F x v) j =
      mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (fun y => F y j) x v := by
  let p : Ambient n →L[ℝ] ℂ := ContinuousLinearMap.proj j
  have hc := p.hasMFDerivAt.comp x ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt
  exact (congrArg (fun A => A v) hc.mfderiv).symm

lemma translate_derivative (P h : L → ℝ) (x : L) (c : ℝ)
    (sm : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ P x)
    (eq : h =ᶠ[𝓝 x] fun y => P y + c) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ h x ∧
      mfderiv (𝓡 n) 𝓘(ℝ, ℝ) h x = mfderiv (𝓡 n) 𝓘(ℝ, ℝ) P x := by
  refine ⟨(sm.add contMDiffAt_const).congr_of_eventuallyEq eq, ?_⟩
  rw [eq.mfderiv_eq]
  change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (P + fun _ => c) x = _
  rw [mfderiv_add (sm.mdifferentiableAt (by simp)) mdifferentiableAt_const,
      mfderiv_const]
  exact add_zero (show TangentSpace (𝓡 n) x →L[ℝ] ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) P x)

end Coordinates

/-- Pull the ambient Liouville form back to the nonzero coordinates.
The second summand on each coordinate comes from the reciprocal graph. -/
lemma pullback {n : ℕ} {L : Type} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) L]
    (z : Fin (n+1) → L → ℂ) (sm : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ (z i))
    (ne : ∀ i x, z i x ≠ 0)
    (F : L → Ambient n) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, Ambient n) ∞ F)
    (left : ∀ x i, F x (.inl i) = z i x) (right : ∀ x i, F x (.inr i) = (z i x)⁻¹)
    (x : L) (v : TangentSpace (𝓡 n) x) :
    liouville (F x) (mfderiv (𝓡 n) 𝓘(ℝ, Ambient n) F x v) =
      (∑ i, (1 - 1 / (Complex.normSq (z i x))^2) *
        ((z i x).re * (show ℂ from mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (z i) x v).im -
         (z i x).im * (show ℂ from mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (z i) x v).re)) / 2 := by
  unfold liouville
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hleft : (fun y => F y (.inl i)) = z i := funext fun y => left y i
  have hright : (fun y => F y (.inr i)) = fun y => (z i y)⁻¹ := funext fun y => right y i
  rw [project_derivative F hf x v (.inl i), project_derivative F hf x v (.inr i),
    hleft, hright, left, right]
  let w : ℂ := mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (z i) x v
  let u : ℂ := mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (fun y => (z i y)⁻¹) x v
  have du : u = -(w / z i x ^ 2) := reciprocal_derivative (z i) (sm i) (ne i) x v
  change (z i x).re * w.im - (z i x).im * w.re +
    (((z i x)⁻¹).re * u.im - ((z i x)⁻¹).im * u.re) =
      (1 - 1 / (Complex.normSq (z i x))^2) * ((z i x).re * w.im - (z i x).im * w.re)
  rw [du, reciprocal_area (z i x) w (ne i x)]
  ring

-- Source: proofs/mo-167935.R1.H1.lean, upstream blob c0d2870d68f83741a9d8e4607c5a770b8e709b4a.
-- The following obstruction is reused with its solution theorem renamed.
-- Credit: @bigdegenenergy

section

open scoped Manifold ContDiff Topology
open OMA.S_mo_167935 (Ambient)

/-- In immersion charts the inverse chart composed with the parametrization has injective
derivative. -/
private lemma localParam {n : ℕ} {L : Type} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) L] [IsManifold (𝓡 n) ∞ L]
    {F : L → Ambient n} (hF : Manifold.IsSmoothEmbedding (𝓡 n) 𝓘(ℝ, Ambient n) ∞ F)
    (x : L) :
    ∃ (φ : EuclideanSpace ℝ (Fin n) → L) (p : EuclideanSpace ℝ (Fin n)),
      φ p = x ∧ DifferentiableAt ℝ (F ∘ φ) p ∧ Function.Injective (fderiv ℝ (F ∘ φ) p) := by
  let h := hF.isImmersion.isImmersionAt x
  let p := h.domChart x
  let G := F ∘ h.domChart.symm
  have hp : p ∈ h.domChart.target := h.domChart.map_source h.mem_domChart_source
  have hpx : h.domChart.symm p = x := h.domChart.left_inv h.mem_domChart_source
  have hGx : G p = F x := congrArg F hpx
  have hd := contMDiffAt_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas hp
  have hG : DifferentiableAt ℝ G p := by
    apply mdifferentiableAt_iff_differentiableAt.mp
    exact (hF.isImmersion.contMDiff.contMDiffAt (x := h.domChart.symm p)).mdifferentiableAt
      (by simp) |>.comp p (hd.mdifferentiableAt (by simp))
  have hc : DifferentiableAt ℝ h.codChart (G p) := by
    rw [hGx]
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((contMDiffAt_of_mem_maximalAtlas h.codChart_mem_maximalAtlas h.mem_codChart_source).mdifferentiableAt (by simp))
  let B : EuclideanSpace ℝ (Fin n) →L[ℝ] Ambient n :=
    h.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)
  have he : h.codChart ∘ G =ᶠ[𝓝 p] B := by
    filter_upwards [h.domChart.open_target.mem_nhds hp] with y hy
    apply h.writtenInCharts
    rw [OpenPartialHomeomorph.extend_target']
    exact ⟨y, hy, rfl⟩
  have he' := (hc.hasFDerivAt.comp p hG.hasFDerivAt).congr_of_eventuallyEq he.symm
  refine ⟨h.domChart.symm, p, hpx, hG, ?_⟩
  intro a b hab
  have hB : B a = B b := by
    rw [← he'.unique B.hasFDerivAt]; exact congrArg (fderiv ℝ h.codChart (G p)) hab
  exact congrArg Prod.fst (h.equiv.injective hB)

/-- A function that is constant everywhere has zero derivative. -/
private lemma derivativeOfConstant {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → V} {p : E} {D : E →L[ℝ] V}
    (hd : HasFDerivAt f D p) {c : V} (hc : ∀ y, f y = c) (v : E) : D v = 0 := by
  obtain rfl := funext hc
  simp [hd.unique (hasFDerivAt_const c p)]

private lemma tangentRank {n : ℕ} (hn : 0 < n) (z w : Fin (n + 1) → ℂ)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] Ambient n) (hD : Function.Injective D)
    (hz : ∑ i, z i = -1) (hzw : ∀ i, z i * w i = 1)
    (hP : ∀ v i, D v (.inl i) * w i + z i * D v (.inr i) = 0)
    (hN : ∀ v i, (D v (.inl i)).re * (z i).re + (D v (.inl i)).im * (z i).im = 0)
    (hS : ∀ v, ∑ i, D v (.inl i) = 0)
    (hcase : (∃ i, (z i).im ≠ 0) ∨ ((∀ i, (z i).im = 0) ∧ (∀ v i, (D v (.inl i)).im = 0))) : False := by
  have hnz (i) : z i ≠ 0 := left_ne_zero_of_mul_eq_one (hzw i)
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := fun v i => (D v (.inl i) / z i).im
      map_add' := by intros; ext; simp [add_div]
      map_smul' := by intros; ext; simp [mul_div_assoc] }
  -- the real part of `D v (inl i) / z i` vanishes, so `D v (inl i)` is `T v i • z i` turned by `I`
  have rep (v) (i) : D v (.inl i) = T v i • z i * Complex.I := by
    have h := Complex.re_add_im (D v (.inl i) / z i)
    rw [Complex.div_re, ← add_div, hN v i, zero_div, Complex.ofReal_zero, zero_add,
      eq_div_iff (hnz i)] at h
    rw [Complex.real_smul, mul_right_comm]
    exact h.symm
  have zeroAux (v) (hv : ∀ i, D v (.inl i) = 0) : v = 0 := hD <| funext fun
    | .inl i => by simp [hv]
    | .inr i => by simpa [hv, hnz] using hP v i
  rcases hcase with ⟨i, hi⟩ | hreal
  · let A := Fintype.linearCombination ℝ z
    -- weights summing to `-1` together with the nonreal weight `z i` reach every complex number
    have hA : Function.Surjective A := fun t => by
      let a := t.im / (z i).im
      let b := a * (z i).re - t.re
      refine ⟨fun j => b + if j = i then a else 0, ?_⟩
      simp only [A, Fintype.linearCombination_apply, add_smul, Finset.sum_add_distrib,
        ← Finset.smul_sum, hz, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ]
      apply Complex.ext
      · simp [b]
      · simp [a, div_mul_cancel₀ _ hi]
    have hker (v) : T v ∈ LinearMap.ker A := by
      have h := hS v
      simp_rw [rep v, ← Finset.sum_mul, mul_eq_zero, Complex.I_ne_zero, or_false] at h
      exact LinearMap.mem_ker.2 h
    have hle := LinearMap.finrank_le_finrank_of_injective (f := T.codRestrict _ hker)
      ((injective_iff_map_eq_zero _).2 fun v hv => zeroAux v fun j => by
        simp [rep, show T v = 0 from congrArg Subtype.val hv])
    have hr := A.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hA] at hr
    simp at hr hle
    omega
  · have hall := fun v => zeroAux v fun i => by
      have : (z i).re ≠ 0 := fun H => hnz i (Complex.ext H (hreal.1 i))
      exact Complex.ext (by simpa [hreal.2, this] using hN v i) (hreal.2 v i)
    simpa using hall (EuclideanSpace.single ⟨0, hn⟩ 1)

lemma fixed_obstruction : OMA.R_mo_167935_R1.H1 := by
  intro n hn L _ _ _ ⟨x₀⟩ F hF hp hm
  obtain ⟨x, hx⟩ : ∃ x : L, (∃ i, (F x (.inl i)).im ≠ 0) ∨ ∀ y i, (F y (.inl i)).im = 0 := by
    by_contra! h
    obtain ⟨y, i, e⟩ := (h x₀).2
    exact e ((h y).1 i)
  obtain ⟨φ, p, rfl, hd, hinj⟩ := localParam hF x
  have hj := hasFDerivAt_pi'.1 hd.hasFDerivAt
  apply tangentRank hn _ _ _ hinj (eq_neg_of_add_eq_zero_right (hp (φ p)).2) (hp (φ p)).1
  · intro v i
    simpa [mul_comm, add_comm] using
      derivativeOfConstant ((hj (.inl i)).mul (hj (.inr i))) (fun y => (hp (φ y)).1 i) v
  · intro v i
    have := derivativeOfConstant (hj (.inl i)).norm_sq
      (fun y => congrArg (· ^ 2) (hm i (φ y) (φ p))) v
    simp at this
    linarith
  · intro v
    simpa using derivativeOfConstant ((HasFDerivAt.fun_sum fun i _ => hj (.inl i)).const_add 1)
      (fun y => (hp (φ y)).2) v
  · refine hx.imp id fun hr => ⟨hr _, fun v i => ?_⟩
    simpa using derivativeOfConstant (Complex.imCLM.hasFDerivAt.comp p (hj (.inl i)))
      (fun y => hr (φ y) i) v

end

/-- Seek an injective parametrization into the punctured affine hyperplane.
The differentials separate tangent vectors. On a patch about each point
there is an action increment. Closed chains return the real coordinate to
its starting value. No global primitive or inverse coordinates are requested. -/
def H1 : Prop :=
  ∃ (n : ℕ) (_ : 0 < n) (L : Type) (_ : TopologicalSpace L)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) L) (_ : IsManifold (𝓡 n) ∞ L)
    (_ : T2Space L) (_ : CompactSpace L) (_ : ConnectedSpace L)
    (z : Fin (n+1) → L → ℂ) (U : L → Set L) (P : L → L → ℝ),
    (∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ (z i)) ∧
    (∀ i x, z i x ≠ 0) ∧
    (∀ x, 1 + ∑ i, z i x = 0) ∧
    (∀ x y, (∀ i, z i x = z i y) → x = y) ∧
    (∀ x (v w : TangentSpace (𝓡 n) x),
      (∀ i, mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (z i) x v = mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (z i) x w) →
      v = w) ∧
    IsEmpty (Diffeomorph (𝓡 n) (.pi fun _ : Fin n => 𝓡 1) L (Fin n → Circle) ∞) ∧
    (∀ x, U x ∈ 𝓝 x) ∧
    (∀ x, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (P x) x) ∧
    (∀ x (v : TangentSpace (𝓡 n) x),
      (∑ i, (1 - 1 / (Complex.normSq (z i x))^2) *
        ((z i x).re * (show ℂ from mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (z i) x v).im -
         (z i x).im * (show ℂ from mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (z i) x v).re)) / 2 =
          mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (P x) x v) ∧
    (∀ x : L, ∀ s t : ℝ, Relation.ReflTransGen
        (fun a b : L × ℝ => ∃ i, a.1 ∈ U i ∧ b.1 ∈ U i ∧ b.2 - a.2 = P i b.1 - P i a.1)
        (x, s) (x, t) → s = t)

/-- A separate differential topology task. The finite-dimensional immersion
criterion is stated for boundaryless sources and the ambient vector space. -/
def H2 : Prop :=
  ∀ (n : ℕ) (L : Type) [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) L] [IsManifold (𝓡 n) ∞ L]
    [T2Space L] [CompactSpace L] (F : L → Ambient n),
    ContMDiff (𝓡 n) 𝓘(ℝ, Ambient n) ∞ F →
    (∀ x, Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, Ambient n) F x)) →
    Manifold.IsImmersion (𝓡 n) 𝓘(ℝ, Ambient n) ∞ F

theorem main : H1 → H2 → OMA.R_mo_167935_R1.H2 := by
  intro data rank
  obtain ⟨n, hn, L, t, charts, mf, haus, comp, conn, z, U, P, sm, ne, total,
    sep, jet, nt, nb, loc, action, period⟩ := data
  let F : L → Ambient n := fun x => Sum.elim (fun i => z i x) (fun i => (z i x)⁻¹)
  have hf : ContMDiff (𝓡 n) 𝓘(ℝ, Ambient n) ∞ F := by
    apply contMDiff_pi_space.mpr
    rintro (i | i)
    · exact sm i
    · exact reciprocal_smooth (z i) (sm i) (ne i)
  have into (x) : F x ∈ pairOfPants n :=
    ⟨fun i => mul_inv_cancel₀ (ne i x), total x⟩
  have inj : Function.Injective F := by
    intro x y e
    exact sep x y fun i => congrFun e (.inl i)
  have immersion : Manifold.IsImmersion (𝓡 n) 𝓘(ℝ, Ambient n) ∞ F := by
    apply rank n L F hf
    intro x v w e
    apply jet x v w
    intro i
    have component (u : TangentSpace (𝓡 n) x) :
        (mfderiv (𝓡 n) 𝓘(ℝ, Ambient n) F x u) (.inl i) =
          mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (z i) x u := project_derivative F hf x u (.inl i)
    exact (component v).symm.trans ((congrFun e (.inl i)).trans (component w))
  have emb : Manifold.IsSmoothEmbedding (𝓡 n) 𝓘(ℝ, Ambient n) ∞ F :=
    ⟨immersion, (hf.continuous.isClosedEmbedding inj).isEmbedding⟩
  obtain ⟨h, germ⟩ := glue U P nb period
  have trans (x : L) : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ h x ∧
      mfderiv (𝓡 n) 𝓘(ℝ, ℝ) h x = mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (P x) x := by
    obtain ⟨c, eq⟩ := germ x
    exact translate_derivative (P x) h x c (loc x) eq
  refine ⟨n, hn, L, t, charts, mf, haus, comp, conn, F, h, emb, into, fun x => (trans x).1,
    ?_, nt, OMA.R_mo_167935_R1.varying_modulus fixed_obstruction n hn L F emb into⟩
  intro x v
  rw [pullback z sm ne F hf (fun _ _ => rfl) (fun _ _ => rfl), (trans x).2]
  exact action x v

end OMA.R_mo_167935_R1_H2_R2
