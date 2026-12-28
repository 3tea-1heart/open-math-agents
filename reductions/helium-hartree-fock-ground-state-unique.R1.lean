import OMAStatements.S_helium_hartree_fock_ground_state_unique

-- Reduction helium-hartree-fock-ground-state-unique.R1 of Is the Hartree-Fock ground state of helium unique, with both electrons in one orbital?
-- Credit: @Katsurado
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_helium_hartree_fock_ground_state_unique_R1

open OMA.S_helium_hartree_fock_ground_state_unique MeasureTheory Filter Topology
open Metric
open scoped ENNReal

/- A scalar criterion for the unrestricted two-electron problem.

H1 concerns just one spatial mode. For any such minimizer p, H2 asks for
an estimate on pairs of spatial product functions. One can search for q
by polarizing the shifted one-body energy d. A candidate for T would be
a real square root of the Coulomb kernel applied to the transition density
conj(p) (f − ⟨p,f⟩ p). The argument needs only the displayed inequality
and square integrability, so other choices are possible.

The apparent difficulty with a spatial test is the reference cross term.
In the four spin channels the tested tensors are the minors of a common
two-row array. Their partial contractions satisfy a Plücker identity.
This lets the two squared norms absorb all reference cross terms, even
when the occupied orbitals mix the spin coordinates. Orthonormality
eliminates q. The result is an explicit lower bound for the energy loss
in terms of the overlap with the reference determinant (shell_gap).
No uniqueness of the restricted minimizer is assumed. -/

/-- Attainment of the spatial, restricted minimum. No uniqueness is needed. -/
def H1 : Prop :=
  let V := fun f : E3 → ℂ =>
    MemLp f 2 ∧ ∃ g : Fin 3 → E3 → ℂ, (∀ a, MemLp (g a) 2) ∧ IsWeakGrad f g
  let e := fun (Z : ℕ) (f : E3 → ℂ) =>
    (1 / 2 : ℝ) * dirichlet f - ∫ x, (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2
  let E := fun (Z : ℕ) (p : E3 → ℂ) =>
    2 * e Z p + ∫ x, ∫ y, ‖p x‖ ^ 2 * ‖p y‖ ^ 2 / dist x y
  ∀ Z : ℕ, 2 ≤ Z → Z ≤ 34 →
    ∃ p, V p ∧ inner2 p p = 1 ∧ ∀ u, V u → inner2 u u = 1 → E Z p ≤ E Z u

/-- A scalar coercivity test. For a spatial minimizer p, the test vectors
    are arbitrary tensors f ⊗ g − h ⊗ k, with no orthogonality constraints.
    The one-body cross term is q. The coupling to the reference and the
    cost of both partial contractions use the same map T into L². -/
def H2 : Prop :=
  let V := fun f : E3 → ℂ =>
    MemLp f 2 ∧ ∃ g : Fin 3 → E3 → ℂ, (∀ a, MemLp (g a) 2) ∧ IsWeakGrad f g
  let e := fun (Z : ℕ) (f : E3 → ℂ) =>
    (1 / 2 : ℝ) * dirichlet f - ∫ x, (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2
  let E := fun (Z : ℕ) (p : E3 → ℂ) =>
    2 * e Z p + ∫ x, ∫ y, ‖p x‖ ^ 2 * ‖p y‖ ^ 2 / dist x y
  ∀ Z : ℕ, 2 ≤ Z → Z ≤ 34 → ∀ p, V p → inner2 p p = 1 →
    (∀ u, V u → inner2 u u = 1 → E Z p ≤ E Z u) →
    ∃ r : ℝ, 0 < r ∧ ∃ (q : (E3 → ℂ) → (E3 → ℂ) → ℂ) (T : (E3 → ℂ) → E3 → ℂ),
      (∀ f, V f → MemLp (T f) 2) ∧
      let m := fun f => (inner2 f f).re
      let s := inner2 p
      let d := fun f => e Z f - (E Z p + r) / 2 * m f
      let L := fun f g => ∫ x, T f x * T g x
      let B := fun u : E3 → ℂ => ∫ x, ‖u x‖ ^ 2
      ∀ f g h k, V f → V g → V h → V k →
        let z := s f * s g - s h * s k
        2 * (star z * (L f g - L h k)).re + B (s g • T f - s k • T h) +
            B (s h • T k - s f • T g) - r * ‖z‖ ^ 2 ≤
          d f * m g + m f * d g + d h * m k + m h * d k -
            2 * (q f h * inner2 g k + inner2 f h * q g k).re +
            ∫ x, ∫ y, ‖f x * g y - h x * k y‖ ^ 2 / dist x y

lemma square_as_product (z : ℂ) : (↑(‖z‖ ^ 2) : ℂ) = star z * z := by
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, starRingEnd_apply]

/-- The two spin components give an exact determinant defect. -/
lemma minor_square (a b c d : ℂ) :
    ‖a * d - b * c‖ ^ 2 + ‖star a * c + star b * d‖ ^ 2 =
      (‖a‖ ^ 2 + ‖b‖ ^ 2) * (‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add, Complex.ofReal_mul, square_as_product, star_add,
    star_sub, star_mul, star_star]
  ring

lemma inner_self_mass (f : E3 → ℂ) : inner2 f f = ↑(∫ x, ‖f x‖ ^ 2) := by
  unfold inner2
  rw [← integral_complex_ofReal]
  exact integral_congr_ae (Eventually.of_forall fun x => (square_as_product _).symm)

lemma inner_mass_nonneg (f : E3 → ℂ) : 0 ≤ (inner2 f f).re := by
  rw [inner_self_mass, Complex.ofReal_re]
  exact integral_nonneg fun _ => sq_nonneg _

lemma inner_flip (f g : E3 → ℂ) : inner2 g f = star (inner2 f g) := by
  unfold inner2
  change _ = starRingEnd ℂ _
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [starRingEnd_apply, star_mul, star_star]

lemma inner_sub_right {g f p : E3 → ℂ} (hg : MemLp g 2) (hf : MemLp f 2) (hp : MemLp p 2)
    (a : ℂ) : inner2 g (fun x => f x - a * p x) = inner2 g f - a * inner2 g p := by
  unfold inner2
  have h : (fun x => star (g x) * (f x - a * p x)) =
      fun x => star (g x) * f x - a * (star (g x) * p x) := by
    funext x
    ring
  have hi : Integrable (fun x => star (g x) * f x) := hg.star.integrable_mul hf
  have hj : Integrable (fun x => star (g x) * p x) := hg.star.integrable_mul hp
  rw [h, integral_sub hi (hj.const_mul a), integral_const_mul]

/-- Equality in the scalar projection estimate also gives the exact
    coefficient, including for a zero spin component. -/
lemma projection_test {p f : E3 → ℂ} (hp : MemLp p 2) (hu : inner2 p p = 1) (hf : MemLp f 2) :
    ‖inner2 p f‖ ^ 2 ≤ (inner2 f f).re ∧
      (‖inner2 p f‖ ^ 2 = (inner2 f f).re → ∀ᵐ x, f x = inner2 p f * p x) := by
  let a := inner2 p f
  let t := fun x => f x - a * p x
  have ht : MemLp t 2 := hf.sub (hp.const_mul a)
  have hpt : inner2 p t = 0 := by
    rw [show inner2 p t = _ from inner_sub_right hp hf hp a, hu, mul_one, sub_self]
  have htf : inner2 t f = inner2 f f - star a * a := by
    rw [inner_flip f t, show inner2 f t = _ from inner_sub_right hf hf hp a, star_sub,
      star_mul, ← inner_flip, ← inner_flip f p, ← inner_flip]
    exact congrArg (inner2 f f - ·) (mul_comm _ _)
  have hx : (∫ x, ‖t x‖ ^ 2) = (inner2 f f).re - ‖inner2 p f‖ ^ 2 := by
    have he : inner2 t t = inner2 f f - ↑(‖a‖ ^ 2) := by
      rw [show inner2 t t = _ from inner_sub_right ht hf hp a, htf, inner_flip p t, hpt,
        star_zero, mul_zero, sub_zero, square_as_product]
    rw [inner_self_mass t] at he
    simpa only [Complex.ofReal_re, Complex.sub_re] using congrArg Complex.re he
  have hn : 0 ≤ fun x => ‖t x‖ ^ 2 := fun _ => sq_nonneg _
  refine ⟨sub_nonneg.mp (hx ▸ integral_nonneg hn), fun he => ?_⟩
  have hz := (integral_eq_zero_iff_of_nonneg hn ht.norm.integrable_sq).mp
    (hx.trans (sub_eq_zero.mpr he.symm))
  filter_upwards [hz] with x h
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))

lemma orbital_mass {φ : Fin 2 → Fin 2 → E3 → ℂ} (hφ : Admissible φ) (i : Fin 2) :
    (∑ σ, (inner2 (φ i σ) (φ i σ)).re) = 1 := by
  simpa only [innerSO, Complex.re_sum, if_true, Complex.one_re] using
    congrArg Complex.re (hφ.2 i i)

/-- The reference determinant has overlap at most one. Equality pins
    down each component of both occupied spinors almost everywhere. -/
lemma shell_rigidity {p : E3 → ℂ} (hp : MemLp p 2) (hu : inner2 p p = 1)
    {φ : Fin 2 → Fin 2 → E3 → ℂ} (hφ : Admissible φ) :
    let a := fun i σ => inner2 p (φ i σ)
    let z := a 0 0 * a 1 1 - a 1 0 * a 0 1
    ‖z‖ ^ 2 ≤ 1 ∧
      (1 ≤ ‖z‖ ^ 2 → ∀ i, ∃ χ : Fin 2 → ℂ, ∀ σ, ∀ᵐ x, φ i σ x = χ σ * p x) := by
  intro a z
  let t := fun i => ∑ σ, ‖a i σ‖ ^ 2
  have ht (i) : 0 ≤ t i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle (i σ) := (projection_test hp hu (hφ.1 i σ).1).1
  have hm (i) : t i ≤ 1 := (Finset.sum_le_sum fun σ _ => hle i σ).trans_eq (orbital_mass hφ i)
  have hz : ‖z‖ ^ 2 ≤ t 0 * t 1 := by
    simp only [t, Fin.sum_univ_two]
    unfold z
    rw [mul_comm (a 1 0) (a 0 1), ← minor_square]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hb (i) : ‖z‖ ^ 2 ≤ t i := by
    fin_cases i
    · exact hz.trans (mul_le_of_le_one_right (ht _) (hm _))
    · exact hz.trans (mul_le_of_le_one_left (ht _) (hm _))
  refine ⟨(hb 0).trans (hm 0), fun h i => ⟨a i, fun σ => ?_⟩⟩
  have he : (∑ τ, ((inner2 (φ i τ) (φ i τ)).re - ‖a i τ‖ ^ 2)) = 0 := by
    rw [Finset.sum_sub_distrib, orbital_mass hφ i]
    exact sub_eq_zero.mpr (le_antisymm (h.trans (hb i)) (hm i))
  have he' := (Finset.sum_eq_zero_iff_of_nonneg
    (fun τ _ => sub_nonneg.mpr (hle i τ))).mp he σ (Finset.mem_univ _)
  exact (projection_test hp hu (hφ.1 i σ).1).2 (sub_eq_zero.mp he').symm

lemma zero_gradient :
    IsWeakGrad (fun _ => 0) (fun _ _ => 0) := by
  intro ψ _ _ a
  simp

lemma zero_dirichlet : dirichlet (fun _ => 0) = 0 := by
  let S := {e : ℝ | ∃ g : Fin 3 → E3 → ℂ, (∀ a, MemLp (g a) 2) ∧
    IsWeakGrad (fun _ => 0) g ∧ e = ∑ a, ∫ x, ‖g a x‖ ^ 2}
  have h0 : (0 : ℝ) ∈ S :=
    ⟨fun _ _ => 0, fun _ => MemLp.zero, zero_gradient, by simp⟩
  have hb : ∀ e ∈ S, 0 ≤ e := by
    rintro _ ⟨g, _, _, rfl⟩
    exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  exact le_antisymm (csInf_le ⟨0, hb⟩ h0) (le_csInf ⟨0, h0⟩ hb)

lemma shell_admissible {p : E3 → ℂ}
    (hp : OMA.S_helium_hartree_fock_ground_state_unique.H1 p) (hu : inner2 p p = 1) :
    Admissible (fun i σ : Fin 2 => if i = σ then p else fun _ => 0) := by
  have hz : OMA.S_helium_hartree_fock_ground_state_unique.H1 (fun _ => 0) :=
    ⟨MemLp.zero, fun _ _ => 0, fun _ => MemLp.zero, zero_gradient⟩
  constructor
  · intro i σ
    dsimp only
    split <;> assumption
  · have h : (∫ x, starRingEnd ℂ (p x) * p x) = 1 := hu
    intro i j
    fin_cases i <;> fin_cases j <;> simp [innerSO, inner2, Fin.sum_univ_two, h]

lemma shell_numerator (p : E3 → ℂ) (x y : E3) :
    let φ := fun i σ : Fin 2 => if i = σ then p else fun _ => 0
    density φ x * density φ y - ∑ σ, ∑ τ, ‖gamma φ x σ y τ‖ ^ 2 =
      2 * (‖p x‖ ^ 2 * ‖p y‖ ^ 2) := by
  intro φ
  simp [density, gamma, φ, Fin.sum_univ_two]
  ring

lemma shell_energy (p : E3 → ℂ) (Z : ℕ) :
    hfEnergy (N := 2) Z (fun i σ : Fin 2 => if i = σ then p else fun _ => 0) =
      2 * ((1 / 2 : ℝ) * dirichlet p - ∫ x, (Z : ℝ) / ‖x‖ * ‖p x‖ ^ 2) +
      ∫ x, ∫ y, ‖p x‖ ^ 2 * ‖p y‖ ^ 2 / dist x y := by
  unfold hfEnergy
  simp_rw [shell_numerator p, mul_div_assoc, integral_const_mul]
  simp [Fin.sum_univ_two, zero_dirichlet]
  ring

/-- Pointwise, the direct energy minus exchange is a sum of four
    squared two-by-two determinants. -/
lemma spin_identity (φ : Fin 2 → Fin 2 → E3 → ℂ) (x y : E3) :
    density φ x * density φ y - ∑ σ, ∑ τ, ‖gamma φ x σ y τ‖ ^ 2 =
      ∑ σ, ∑ τ, ‖φ 0 σ x * φ 1 τ y - φ 1 σ x * φ 0 τ y‖ ^ 2 := by
  have hd (x) : density φ x = ∑ σ, (‖φ 0 σ x‖ ^ 2 + ‖φ 1 σ x‖ ^ 2) := by
    unfold density
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ _ => Fin.sum_univ_two _
  rw [hd, hd, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hg : ‖gamma φ x σ y τ‖ =
      ‖star (φ 0 σ x) * φ 0 τ y + star (φ 1 σ x) * φ 1 τ y‖ := by
    rw [← norm_star (gamma φ x σ y τ)]
    simp only [gamma, Fin.sum_univ_two, star_add, star_mul, star_star, mul_comm]
  rw [hg, ← minor_square, add_sub_cancel_right]

/- The LTS Wiki argument below controls the singularity using a mollifier.
   The test bump is real valued, so the real weak-gradient convention here
   suffices. The following adaptations include the referenced dependencies. -/
section
open Set
open scoped Convolution

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55d76a17593f3d8b183d9bef67218a78d8fb6c55/proofs/hartree-fock-binds-a-negative-atomic-ion.R1.H3.R1.H3.lean#L32-L34 (via LTS Wiki)
lemma memLp_two_integrable_conj_mul {f g : E3 → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    Integrable (fun x => starRingEnd ℂ (f x) * g x) :=
  hf.star.integrable_mul hg

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55d76a17593f3d8b183d9bef67218a78d8fb6c55/proofs/hartree-fock-binds-a-negative-atomic-ion.R1.H3.R1.H3.lean#L36-L38 (via LTS Wiki)
lemma memLp_two_integrable_norm_mul {f g : E3 → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    Integrable (fun x => ‖f x‖ * ‖g x‖) :=
  hf.norm.integrable_mul hg.norm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55d76a17593f3d8b183d9bef67218a78d8fb6c55/proofs/hartree-fock-binds-a-negative-atomic-ion.R1.H3.R1.H3.lean#L111-L165 (via LTS Wiki)
lemma integral_eq_zero_of_partial_hasDerivAt (α : Fin 3) {F dF : E3 → ℝ}
    (hF : Integrable F) (hdF : Integrable dF)
    (hderiv : ∀ x : E3, HasDerivAt (fun t : ℝ => F (x + t • EuclideanSpace.single α (1 : ℝ))) (dF x) 0) :
    ∫ x : E3, dF x = 0 := by
  let toE3 : (ℝ × (Fin 2 → ℝ)) ≃ᵐ E3 :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) α).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  have hmp : MeasurePreserving toE3 volume volume := by
    refine (PiLp.volume_preserving_toLp (Fin 3)).comp ?_
    exact (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) α).symm
  have hF' : Integrable (F ∘ toE3) := hmp.integrable_comp_emb toE3.measurableEmbedding |>.2 hF
  have hdF' : Integrable (dF ∘ toE3) := hmp.integrable_comp_emb toE3.measurableEmbedding |>.2 hdF
  have hswap : MeasurePreserving Prod.swap (volume.prod volume : Measure ((Fin 2 → ℝ) × ℝ))
      (volume.prod volume : Measure (ℝ × (Fin 2 → ℝ))) := Measure.measurePreserving_swap
  have hF_prod : Integrable (fun p : (Fin 2 → ℝ) × ℝ => F (toE3 (p.2, p.1))) :=
    (hswap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).2 hF'
  have hdF_prod : Integrable (fun p : (Fin 2 → ℝ) × ℝ => dF (toE3 (p.2, p.1))) :=
    (hswap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).2 hdF'
  have hF_ae : ∀ᵐ y : Fin 2 → ℝ, Integrable (fun t : ℝ => F (toE3 (t, y))) :=
    (integrable_prod_iff hF_prod.aestronglyMeasurable).1 hF_prod |>.1
  have hdF_ae : ∀ᵐ y : Fin 2 → ℝ, Integrable (fun t : ℝ => dF (toE3 (t, y))) :=
    (integrable_prod_iff hdF_prod.aestronglyMeasurable).1 hdF_prod |>.1
  have hline : ∀ (y : Fin 2 → ℝ) (t s : ℝ),
      toE3 (t + s, y) = toE3 (t, y) + s • EuclideanSpace.single α (1 : ℝ) := by
    intro y t s
    ext β
    simp only [toE3, MeasurableEquiv.trans_apply, MeasurableEquiv.toLp_apply,
      MeasurableEquiv.piFinSuccAbove_symm_apply, PiLp.add_apply, PiLp.smul_apply,
      EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]
    by_cases hβα : β = α
    · subst hβα
      simp [Fin.insertNth_apply_same]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hβα
      simp [Fin.insertNth_apply_succAbove, (Fin.succAbove_ne α j)]
  have hzero_ae : ∀ᵐ y : Fin 2 → ℝ, ∫ t : ℝ, dF (toE3 (t, y)) = 0 := by
    filter_upwards [hF_ae, hdF_ae] with y hFy hdFy
    refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun t => F (toE3 (t, y)))
      (f' := fun t => dF (toE3 (t, y))) ?_ hdFy hFy
    intro t
    have h1 := hderiv (toE3 (t, y))
    have h2 : (fun s : ℝ => F (toE3 (t + s, y))) =
        (fun s : ℝ => F (toE3 (t, y) + s • EuclideanSpace.single α (1 : ℝ))) := by
      ext s; rw [hline y t s]
    have h3 : HasDerivAt (fun s : ℝ => F (toE3 (t + s, y))) (dF (toE3 (t, y))) ((fun u : ℝ => u - t) t) := by
      simp only [sub_self]; rw [h2]; exact h1
    have h4 : HasDerivAt (fun u : ℝ => u - t) 1 t := (hasDerivAt_id t).sub_const t
    have h5 := h3.comp (h := fun u : ℝ => u - t) t h4
    simpa [Function.comp_def, mul_one, add_sub_cancel] using h5
  calc ∫ x : E3, dF x
      = ∫ p : ℝ × (Fin 2 → ℝ), dF (toE3 p) := (hmp.integral_comp toE3.measurableEmbedding dF).symm
    _ = ∫ p : (Fin 2 → ℝ) × ℝ, dF (toE3 (p.2, p.1)) :=
        (hswap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding (dF ∘ toE3)).symm
    _ = ∫ y : Fin 2 → ℝ, ∫ t : ℝ, dF (toE3 (t, y)) := integral_prod _ hdF_prod
    _ = ∫ _ : Fin 2 → ℝ, (0 : ℝ) := integral_congr_ae hzero_ae
    _ = 0 := integral_zero _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55d76a17593f3d8b183d9bef67218a78d8fb6c55/proofs/hartree-fock-binds-a-negative-atomic-ion.R1.H3.R1.H3.lean#L168-L284 (via LTS Wiki)
lemma bump_conv_memLp_and_norm_sq_le (b : ContDiffBump (0 : E3)) {h : E3 → ℂ} (hh : MemLp h 2) :
    let η : E3 → ℝ := b.normed volume
    let w : E3 → ℂ := η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h
    MemLp w 2 ∧ (∫ x, ‖w x‖ ^ 2) ≤ ∫ x, ‖h x‖ ^ 2 := by
  intro η w
  have hη_nonneg : ∀ t, 0 ≤ η t := b.nonneg_normed
  have hη_int : Integrable η := b.integrable_normed
  have hη_one : ∫ t, η t = 1 := b.integral_normed
  have hη_cont : Continuous η := b.continuous_normed
  have hη_supp : HasCompactSupport η := b.hasCompactSupport_normed
  have hη_L2 : MemLp η 2 := hη_cont.memLp_of_hasCompactSupport hη_supp
  -- Continuity of w
  have hw_cont : Continuous w :=
    hη_supp.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hη_cont
      (hh.locallyIntegrable (by norm_num))
  -- Pointwise Jensen bound: ‖w x‖² ≤ ∫ t, η t * ‖h (x - t)‖²
  have hη_bdd : ∃ C : ℝ, ∀ t : E3, η t ≤ C := by
    obtain ⟨C, hC⟩ := hη_cont.bounded_above_of_compact_support hη_supp
    exact ⟨C, fun t => by rw [← Real.norm_of_nonneg (hη_nonneg t)]; exact hC t⟩
  obtain ⟨Cη, hCη⟩ := hη_bdd
  have h_pt : ∀ x : E3, ‖w x‖ ^ 2 ≤ ∫ t, η t * ‖h (x - t)‖ ^ 2 := by
    intro x
    have hshift : MemLp (fun t => h (x - t)) 2 :=
      hh.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
    have h_int_prod : Integrable (fun t => η t * ‖h (x - t)‖) :=
      hη_L2.integrable_mul hshift.norm
    have h_int_sq : Integrable (fun t => η t * ‖h (x - t)‖ ^ 2) := by
      refine (hshift.norm.integrable_sq.const_mul Cη).mono'
        (hη_cont.aestronglyMeasurable.mul hshift.norm.integrable_sq.aestronglyMeasurable)
        (Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hη_nonneg t) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hCη t) (sq_nonneg _)
    have h_norm_le : ‖w x‖ ≤ ∫ t, η t * ‖h (x - t)‖ := by
      change ‖∫ t, η t • h (x - t)‖ ≤ ∫ t, η t * ‖h (x - t)‖
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [norm_smul, Real.norm_of_nonneg (hη_nonneg t)]
    set c : ℝ := ∫ t, η t * ‖h (x - t)‖
    have h_sq_nonneg : 0 ≤ ∫ t, η t * (‖h (x - t)‖ - c) ^ 2 :=
      integral_nonneg fun t => mul_nonneg (hη_nonneg t) (sq_nonneg _)
    have h_expand : (∫ t, η t * (‖h (x - t)‖ - c) ^ 2) =
        (∫ t, η t * ‖h (x - t)‖ ^ 2) - 2 * c * (∫ t, η t * ‖h (x - t)‖) + c ^ 2 * (∫ t, η t) := by
      have h1 : (fun t => η t * (‖h (x - t)‖ - c) ^ 2) =
          (fun t => (η t * ‖h (x - t)‖ ^ 2 - 2 * c * (η t * ‖h (x - t)‖)) + c ^ 2 * η t) := by
        ext t; ring
      rw [h1]
      have hA : Integrable (fun t => η t * ‖h (x - t)‖ ^ 2 - 2 * c * (η t * ‖h (x - t)‖)) :=
        h_int_sq.sub (h_int_prod.const_mul (2 * c))
      have hB : Integrable (fun t => c ^ 2 * η t) := hη_int.const_mul (c ^ 2)
      rw [integral_add hA hB, integral_sub h_int_sq (h_int_prod.const_mul (2 * c)),
        integral_const_mul, integral_const_mul]
    rw [h_expand, hη_one] at h_sq_nonneg
    have hc_sq : c ^ 2 ≤ ∫ t, η t * ‖h (x - t)‖ ^ 2 := by nlinarith
    exact (pow_le_pow_left₀ (norm_nonneg _) h_norm_le 2).trans hc_sq
  -- Tonelli in ENNReal to prove both integrability of ‖w x‖² and the L² bound
  have h_meas_pair : AEMeasurable (fun p : E3 × E3 => ENNReal.ofReal (η p.2 * ‖h (p.1 - p.2)‖ ^ 2))
      (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : E3 × E3 => η p.2) (volume.prod volume) :=
      (hη_cont.comp continuous_snd).aestronglyMeasurable
    have hqmp : Measure.QuasiMeasurePreserving (fun p : E3 × E3 => p.1 - p.2)
        (volume.prod volume) volume :=
      Measure.quasiMeasurePreserving_fst.comp
        (measurePreserving_sub_prod (volume : Measure E3) (volume : Measure E3)).quasiMeasurePreserving
    have h2 : AEStronglyMeasurable (fun p : E3 × E3 => ‖h (p.1 - p.2)‖ ^ 2) (volume.prod volume) :=
      hh.norm.integrable_sq.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
    exact (h1.mul h2).aemeasurable.ennreal_ofReal
  have h_lint : (∫⁻ x, ENNReal.ofReal (‖w x‖ ^ 2)) ≤ ENNReal.ofReal (∫ x, ‖h x‖ ^ 2) := by
    calc (∫⁻ x, ENNReal.ofReal (‖w x‖ ^ 2))
        ≤ ∫⁻ x, ENNReal.ofReal (∫ t, η t * ‖h (x - t)‖ ^ 2) :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (h_pt x)
      _ = ∫⁻ x, ∫⁻ t, ENNReal.ofReal (η t * ‖h (x - t)‖ ^ 2) := by
          refine lintegral_congr fun x => ?_
          have hshift : MemLp (fun t => h (x - t)) 2 :=
            hh.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
          have h_int_sq : Integrable (fun t => η t * ‖h (x - t)‖ ^ 2) := by
            refine (hshift.norm.integrable_sq.const_mul Cη).mono'
              (hη_cont.aestronglyMeasurable.mul hshift.norm.integrable_sq.aestronglyMeasurable)
              (Eventually.of_forall fun t => ?_)
            rw [Real.norm_of_nonneg (mul_nonneg (hη_nonneg t) (sq_nonneg _))]
            exact mul_le_mul_of_nonneg_right (hCη t) (sq_nonneg _)
          exact ofReal_integral_eq_lintegral_ofReal h_int_sq
            (Eventually.of_forall fun t => mul_nonneg (hη_nonneg t) (sq_nonneg _))
      _ = ∫⁻ t, ∫⁻ x, ENNReal.ofReal (η t * ‖h (x - t)‖ ^ 2) := by
          rw [← lintegral_prod _ h_meas_pair, lintegral_prod_symm _ h_meas_pair]
      _ = ∫⁻ t, ENNReal.ofReal (η t) * ∫⁻ x, ENNReal.ofReal (‖h (x - t)‖ ^ 2) := by
          refine lintegral_congr fun t => ?_
          simp_rw [ENNReal.ofReal_mul (hη_nonneg t)]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ∫⁻ t, ENNReal.ofReal (η t) * ∫⁻ x, ENNReal.ofReal (‖h x‖ ^ 2) := by
          refine lintegral_congr fun t => ?_
          congr 1
          exact (measurePreserving_sub_right volume t).lintegral_comp_emb
            (MeasurableEquiv.subRight t).measurableEmbedding (fun x => ENNReal.ofReal (‖h x‖ ^ 2))
      _ = (∫⁻ t, ENNReal.ofReal (η t)) * (∫⁻ x, ENNReal.ofReal (‖h x‖ ^ 2)) := by
          exact lintegral_mul_const' _ _ (by
            rw [← ofReal_integral_eq_lintegral_ofReal hh.norm.integrable_sq
              (Eventually.of_forall fun _ => sq_nonneg _)]
            exact ENNReal.ofReal_ne_top)
      _ = ENNReal.ofReal (∫ t, η t) * ENNReal.ofReal (∫ x, ‖h x‖ ^ 2) := by
          rw [ofReal_integral_eq_lintegral_ofReal hη_int (Eventually.of_forall hη_nonneg),
            ofReal_integral_eq_lintegral_ofReal hh.norm.integrable_sq
              (Eventually.of_forall fun _ => sq_nonneg _)]
      _ = ENNReal.ofReal (∫ x, ‖h x‖ ^ 2) := by
          rw [hη_one, ENNReal.ofReal_one, one_mul]
  have hw_sq_int : Integrable (fun x => ‖w x‖ ^ 2) := by
    refine ⟨(hw_cont.norm.pow 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
    exact lt_of_le_of_lt h_lint ENNReal.ofReal_lt_top
  have hw_memLp : MemLp w 2 := by
    rw [memLp_two_iff_integrable_sq_norm hw_cont.aestronglyMeasurable]
    exact hw_sq_int
  have hw_le : (∫ x, ‖w x‖ ^ 2) ≤ ∫ x, ‖h x‖ ^ 2 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hw_sq_int
      (Eventually.of_forall fun _ => sq_nonneg _)
    rw [← h1] at h_lint
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)).1 h_lint
  exact ⟨hw_memLp, hw_le⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55d76a17593f3d8b183d9bef67218a78d8fb6c55/proofs/hartree-fock-binds-a-negative-atomic-ion.R1.H3.R1.H3.lean#L287-L361 (via LTS Wiki)
lemma bump_conv_hasDerivAt_coord (b : ContDiffBump (0 : E3)) {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ}
    (hf : MemLp f 2 ∧ (∀ a, MemLp (g a) 2) ∧ IsWeakGrad f g) (α : Fin 3) (x : E3) :
    let η : E3 → ℝ := b.normed volume
    HasDerivAt
      (fun t : ℝ => (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) (x + t • EuclideanSpace.single α (1 : ℝ)))
      ((η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g α) x) 0 := by
  intro η
  have hη_supp : HasCompactSupport η := b.hasCompactSupport_normed
  have hη_cd : ContDiff ℝ 1 η := b.contDiff_normed
  have hfd := hη_supp.hasFDerivAt_convolution_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) hη_cd
    (hf.1.locallyIntegrable (by norm_num)) x
  have hline : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single α (1 : ℝ))
      (EuclideanSpace.single α (1 : ℝ)) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single α (1 : ℝ))).const_add x
    simpa using h1
  have hfd0 : HasFDerivAt (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f)
      ((fderiv ℝ η ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL E3, volume] f) x)
      ((fun t : ℝ => x + t • EuclideanSpace.single α (1 : ℝ)) 0) := by
    simpa only [zero_smul, add_zero] using hfd
  have hcomp := hfd0.comp_hasDerivAt 0 hline
  -- Identify the derivative value using IsWeakGrad
  suffices hval :
      ((fderiv ℝ η ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL E3, volume] f) x)
        (EuclideanSpace.single α (1 : ℝ)) =
      (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g α) x by
    exact hcomp.congr_deriv hval
  simp only [convolution_def]
  have hint := (hη_supp.fderiv ℝ).convolutionExists_left
    ((ContinuousLinearMap.lsmul ℝ ℝ).precompL E3)
    (hη_cd.continuous_fderiv one_ne_zero) (hf.1.locallyIntegrable (by norm_num)) x
  rw [ContinuousLinearMap.integral_apply hint]
  simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply,
    Complex.real_smul]
  -- Change variable t ↦ x - t on both sides
  have hsub : (∫ t : E3, ((fderiv ℝ η t (EuclideanSpace.single α (1 : ℝ)) : ℝ) : ℂ) * f (x - t)) =
      ∫ y : E3, ((fderiv ℝ η (x - y) (EuclideanSpace.single α (1 : ℝ)) : ℝ) : ℂ) * f y := by
    exact (Measure.measurePreserving_sub_left volume x).integral_comp
      (MeasurableEquiv.subLeft x).measurableEmbedding
      (fun y => ((fderiv ℝ η (x - y) (EuclideanSpace.single α (1 : ℝ)) : ℝ) : ℂ) * f y) |>
      fun h => by simpa [sub_sub_cancel] using h
  have hsubR : (∫ t : E3, (η t : ℂ) * g α (x - t)) =
      ∫ y : E3, (η (x - y) : ℂ) * g α y := by
    exact (Measure.measurePreserving_sub_left volume x).integral_comp
      (MeasurableEquiv.subLeft x).measurableEmbedding
      (fun y => (η (x - y) : ℂ) * g α y) |>
      fun h => by simpa [sub_sub_cancel] using h
  rw [hsub, hsubR]
  let ψ : E3 → ℝ := fun y => η (x - y)
  have hψ_cd : ContDiff ℝ 1 ψ := b.contDiff_normed.comp (contDiff_const.sub contDiff_id)
  have hψ_supp : HasCompactSupport ψ :=
    b.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)
  have hψ_fderiv : ∀ y : E3, fderiv ℝ ψ y (EuclideanSpace.single α (1 : ℝ)) =
      -(fderiv ℝ η (x - y) (EuclideanSpace.single α (1 : ℝ))) := by
    intro y
    have h1 : HasFDerivAt (fun y : E3 => x - y) (-(ContinuousLinearMap.id ℝ E3)) y :=
      (hasFDerivAt_id y).const_sub x
    have h2 : HasFDerivAt η (fderiv ℝ η (x - y)) (x - y) :=
      (b.contDiff_normed.differentiable one_ne_zero (x - y)).hasFDerivAt
    have h3 : HasFDerivAt ψ ((fderiv ℝ η (x - y)).comp (-(ContinuousLinearMap.id ℝ E3))) y :=
      h2.comp y h1
    rw [h3.fderiv]
    simp
  have hwk := hf.2.2 ψ hψ_cd hψ_supp α
  simp_rw [hψ_fderiv, Complex.ofReal_neg, mul_neg, integral_neg, neg_inj] at hwk
  have hcomm1 : (∫ y : E3, ((fderiv ℝ η (x - y) (EuclideanSpace.single α (1 : ℝ)) : ℝ) : ℂ) * f y) =
      ∫ y : E3, f y * ((fderiv ℝ η (x - y) (EuclideanSpace.single α (1 : ℝ)) : ℝ) : ℂ) := by
    congr 1; ext y; ring
  have hcomm2 : (∫ y : E3, (η (x - y) : ℂ) * g α y) = ∫ y : E3, g α y * ψ y := by
    congr 1; ext y; simp [ψ, mul_comm]
  rw [hcomm1, hwk, ← hcomm2]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55d76a17593f3d8b183d9bef67218a78d8fb6c55/proofs/hartree-fock-binds-a-negative-atomic-ion.R1.H3.R1.H3.lean#L364-L671 (via LTS Wiki)
lemma regularized_coulomb_bound (b : ContDiffBump (0 : E3)) {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ}
    (hf : MemLp f 2 ∧ (∀ a, MemLp (g a) 2) ∧ IsWeakGrad f g) (a : E3) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    let η : E3 → ℝ := b.normed volume
    let u : E3 → ℂ := η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
    (∫ x, ‖u x‖ ^ 2 / Real.sqrt (‖x - a‖ ^ 2 + δ ^ 2)) ≤
      (c / 2) * (∫ x, ‖f x‖ ^ 2) + (1 / (2 * c)) * (∑ α : Fin 3, ∫ x, ‖g α x‖ ^ 2) := by
  intro η u
  let v : Fin 3 → E3 → ℂ := fun α => η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g α
  obtain ⟨hu_L2, hu_le⟩ := bump_conv_memLp_and_norm_sq_le b hf.1
  have hv_L2 : ∀ α, MemLp (v α) 2 := fun α => (bump_conv_memLp_and_norm_sq_le b (hf.2.1 α)).1
  have hv_le : ∀ α, (∫ x, ‖v α x‖ ^ 2) ≤ ∫ x, ‖g α x‖ ^ 2 :=
    fun α => (bump_conv_memLp_and_norm_sq_le b (hf.2.1 α)).2
  let r : E3 → ℝ := fun x => Real.sqrt (‖x - a‖ ^ 2 + δ ^ 2)
  have hr_pos : ∀ x, 0 < r x := fun x => Real.sqrt_pos.2 (by positivity)
  have hr_ge : ∀ x, δ ≤ r x := fun x => by
    rw [← Real.sqrt_sq hδ.le]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖x - a‖])
  have hr_sq : ∀ x, (r x) ^ 2 = ‖x - a‖ ^ 2 + δ ^ 2 := fun x => Real.sq_sqrt (by positivity)
  have hr_cont : Continuous r :=
    Real.continuous_sqrt.comp (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const)
  let V : Fin 3 → E3 → ℝ := fun α x => (x α - a α) / r x
  let dV : Fin 3 → E3 → ℝ := fun α x => 1 / r x - (x α - a α) ^ 2 / (r x) ^ 3
  have hV_sq_sum : ∀ x, ∑ α : Fin 3, (V α x) ^ 2 = ‖x - a‖ ^ 2 / (r x) ^ 2 := by
    intro x
    have hnorm : ‖x - a‖ ^ 2 = ∑ α : Fin 3, (x α - a α) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp [Real.norm_eq_abs, sq_abs]
    simp only [V, div_pow, ← Finset.sum_div, hnorm]
  have hV_sq_le_one : ∀ x, ∑ α : Fin 3, (V α x) ^ 2 ≤ 1 := by
    intro x
    rw [hV_sq_sum, div_le_one (pow_pos (hr_pos x) 2), hr_sq]
    linarith [sq_nonneg δ]
  have hV_abs_le : ∀ α x, |V α x| ≤ 1 := by
    intro α x
    have h1 : (V α x) ^ 2 ≤ ∑ β : Fin 3, (V β x) ^ 2 :=
      Finset.single_le_sum (fun β _ => sq_nonneg (V β x)) (Finset.mem_univ α)
    have h2 : (V α x) ^ 2 ≤ 1 := h1.trans (hV_sq_le_one x)
    nlinarith [sq_abs (V α x)]
  have hdV_bounds : ∀ α x, 0 ≤ dV α x ∧ dV α x ≤ 1 / δ := by
    intro α x
    have hrx := hr_pos x
    have hxa : (x α - a α) ^ 2 ≤ (r x) ^ 2 := by
      have h1 : (x α - a α) ^ 2 ≤ ∑ β : Fin 3, (x β - a β) ^ 2 :=
        Finset.single_le_sum (f := fun β : Fin 3 => (x β - a β) ^ 2)
          (fun β _ => sq_nonneg _) (Finset.mem_univ α)
      have hnorm : ‖x - a‖ ^ 2 = ∑ β : Fin 3, (x β - a β) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun β _ => by simp [Real.norm_eq_abs, sq_abs]
      rw [hr_sq, hnorm]
      linarith [sq_nonneg δ]
    constructor
    · simp only [dV]
      rw [sub_nonneg, div_le_div_iff₀ (pow_pos hrx 3) hrx]
      nlinarith
    · simp only [dV]
      have hsub : 1 / r x - (x α - a α) ^ 2 / (r x) ^ 3 ≤ 1 / r x :=
        sub_le_self _ (div_nonneg (sq_nonneg _) (pow_nonneg hrx.le 3))
      exact hsub.trans (one_div_le_one_div_of_le hδ (hr_ge x))
  have hV_cont_all : ∀ α : Fin 3, Continuous (V α) := fun α =>
    ((EuclideanSpace.proj α).continuous.sub continuous_const).div hr_cont (fun x => (hr_pos x).ne')
  have hdV_cont_all : ∀ α : Fin 3, Continuous (dV α) := fun α =>
    (continuous_const.div hr_cont fun x => (hr_pos x).ne').sub
      ((((EuclideanSpace.proj α).continuous.sub continuous_const).pow 2).div
        (hr_cont.pow 3) fun x => (pow_pos (hr_pos x) 3).ne')
  -- Integration by parts for each α : Fin 3
  have hibp : ∀ α : Fin 3,
      (∫ x, (dV α x * ‖u x‖ ^ 2 + V α x * (2 * (starRingEnd ℂ (u x) * v α x).re))) = 0 := by
    intro α
    let F : E3 → ℝ := fun x => V α x * ‖u x‖ ^ 2
    let dF : E3 → ℝ := fun x => dV α x * ‖u x‖ ^ 2 + V α x * (2 * (starRingEnd ℂ (u x) * v α x).re)
    have hV_cont : Continuous (V α) := hV_cont_all α
    have hdV_cont : Continuous (dV α) := hdV_cont_all α
    have hF_int : Integrable F := by
      refine hu_L2.norm.integrable_sq.mono' (hV_cont.aestronglyMeasurable.mul hu_L2.norm.integrable_sq.aestronglyMeasurable) ?_
      refine Eventually.of_forall fun x => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_left (sq_nonneg _) (hV_abs_le α x)
    have hdF1_int : Integrable (fun x => dV α x * ‖u x‖ ^ 2) := by
      refine (hu_L2.norm.integrable_sq.const_mul (1 / δ)).mono'
        (hdV_cont.aestronglyMeasurable.mul hu_L2.norm.integrable_sq.aestronglyMeasurable) ?_
      refine Eventually.of_forall fun x => ?_
      rw [norm_mul, Real.norm_of_nonneg (hdV_bounds α x).1, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hdV_bounds α x).2 (sq_nonneg _)
    have hdF2_int : Integrable (fun x => V α x * (2 * (starRingEnd ℂ (u x) * v α x).re)) := by
      have hprod := (memLp_two_integrable_norm_mul hu_L2 (hv_L2 α)).const_mul 2
      have hmeas : AEStronglyMeasurable (fun x => V α x * (2 * (starRingEnd ℂ (u x) * v α x).re)) volume :=
        hV_cont.aestronglyMeasurable.mul
          (Complex.reCLM.continuous.comp_aestronglyMeasurable
            (memLp_two_integrable_conj_mul hu_L2 (hv_L2 α)).aestronglyMeasurable |>.const_mul 2)
      refine hprod.mono' hmeas ?_
      refine Eventually.of_forall fun x => ?_
      rw [norm_mul, Real.norm_eq_abs, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hre : ‖(starRingEnd ℂ (u x) * v α x).re‖ ≤ ‖u x‖ * ‖v α x‖ := by
        calc ‖(starRingEnd ℂ (u x) * v α x).re‖
            ≤ ‖starRingEnd ℂ (u x) * v α x‖ := Complex.abs_re_le_norm _
          _ = ‖u x‖ * ‖v α x‖ := by simp
      calc |V α x| * (2 * ‖(starRingEnd ℂ (u x) * v α x).re‖)
          ≤ 1 * (2 * (‖u x‖ * ‖v α x‖)) :=
            mul_le_mul (hV_abs_le α x) (mul_le_mul_of_nonneg_left hre (by norm_num))
              (by positivity) (by norm_num)
        _ = 2 * (‖u x‖ * ‖v α x‖) := one_mul _
    refine integral_eq_zero_of_partial_hasDerivAt α hF_int (hdF1_int.add hdF2_int) ?_
    intro x
    -- Derivative of t ↦ V α (x + t • e_α) at 0
    have hV_deriv : HasDerivAt (fun t : ℝ => V α (x + t • EuclideanSpace.single α (1 : ℝ))) (dV α x) 0 := by
      have hcoord : ∀ t : ℝ, (x + t • EuclideanSpace.single α (1 : ℝ)) α - a α = (x α - a α) + t := by
        intro t; simp; ring
      have hnorm_sq : ∀ t : ℝ, ‖(x + t • EuclideanSpace.single α (1 : ℝ)) - a‖ ^ 2 =
          ‖x - a‖ ^ 2 + 2 * (x α - a α) * t + t ^ 2 := by
        intro t
        have heq : (x + t • EuclideanSpace.single α (1 : ℝ)) - a =
            (x - a) + t • EuclideanSpace.single α (1 : ℝ) := by abel
        rw [heq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        have h1 : ∀ β : Fin 3, ‖((x - a) + t • EuclideanSpace.single α (1 : ℝ)) β‖ ^ 2 =
            ‖(x - a) β‖ ^ 2 + (if β = α then 2 * (x α - a α) * t + t ^ 2 else 0) := by
          intro β
          by_cases hβα : β = α
          · subst hβα
            simp [Real.norm_eq_abs, sq_abs]
            ring
          · simp [hβα]
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      have hfn : (fun t : ℝ => V α (x + t • EuclideanSpace.single α (1 : ℝ))) =
          (fun t : ℝ => ((x α - a α) + t) / Real.sqrt (‖x - a‖ ^ 2 + 2 * (x α - a α) * t + t ^ 2 + δ ^ 2)) := by
        ext t; simp only [V, r, hcoord t, hnorm_sq t]
      rw [hfn]
      have hnum : HasDerivAt (fun t : ℝ => (x α - a α) + t) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add (x α - a α)
      have hpoly : HasDerivAt (fun t : ℝ => ‖x - a‖ ^ 2 + 2 * (x α - a α) * t + t ^ 2 + δ ^ 2)
          (2 * (x α - a α)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => ‖x - a‖ ^ 2 + 2 * (x α - a α) * t)
            (2 * (x α - a α) * 1) 0 :=
          ((hasDerivAt_id (0 : ℝ)).const_mul (2 * (x α - a α))).const_add (‖x - a‖ ^ 2)
        have h2 : HasDerivAt (fun t : ℝ => t ^ 2) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) 0 :=
          hasDerivAt_pow 2 (0 : ℝ)
        have h3 := (h1.add h2).add_const (δ ^ 2)
        exact h3.congr_deriv (by simp)
      have hpos0 : ‖x - a‖ ^ 2 + 2 * (x α - a α) * 0 + (0 : ℝ) ^ 2 + δ ^ 2 ≠ 0 := by
        simp; positivity
      have hden := hpoly.sqrt hpos0
      have hdiv := hnum.div hden (by
        have hpos' : 0 < ‖x - a‖ ^ 2 + 2 * (x α - a α) * 0 + (0 : ℝ) ^ 2 + δ ^ 2 := by
          simp; positivity
        exact (Real.sqrt_pos.2 hpos').ne')
      refine hdiv.congr_deriv ?_
      have hrx : 0 < r x := hr_pos x
      have hsq : Real.sqrt (‖x - a‖ ^ 2 + 2 * (x α - a α) * 0 + (0 : ℝ) ^ 2 + δ ^ 2) = r x := by
        simp [r]
      rw [hsq]
      simp only [dV, add_zero, one_mul]
      field_simp [hrx.ne']
    -- Derivative of t ↦ ‖u (x + t • e_α)‖² at 0
    have hu_deriv : HasDerivAt (fun t : ℝ => ‖u (x + t • EuclideanSpace.single α (1 : ℝ))‖ ^ 2)
        (2 * (starRingEnd ℂ (u x) * v α x).re) 0 := by
      have h1 := bump_conv_hasDerivAt_coord b hf α x
      have hre : HasDerivAt (fun t : ℝ => (u (x + t • EuclideanSpace.single α (1 : ℝ))).re) (v α x).re 0 :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h1
      have him : HasDerivAt (fun t : ℝ => (u (x + t • EuclideanSpace.single α (1 : ℝ))).im) (v α x).im 0 :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h1
      have hsq : (fun t : ℝ => ‖u (x + t • EuclideanSpace.single α (1 : ℝ))‖ ^ 2) =
          (fun t : ℝ => (u (x + t • EuclideanSpace.single α (1 : ℝ))).re ^ 2 +
            (u (x + t • EuclideanSpace.single α (1 : ℝ))).im ^ 2) := by
        ext t
        rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      rw [hsq]
      have h2 := (hre.pow 2).add (him.pow 2)
      refine h2.congr_deriv ?_
      simp only [zero_smul, add_zero, Nat.cast_ofNat, Complex.mul_re, Complex.conj_re,
        Complex.conj_im]
      ring
    have hmul := hV_deriv.mul hu_deriv
    refine hmul.congr_deriv ?_
    simp only [zero_smul, add_zero]
  -- Sum hibp over α and apply pointwise inequalities
  have hint_each : ∀ α : Fin 3, Integrable (fun x => dV α x * ‖u x‖ ^ 2 + V α x * (2 * (starRingEnd ℂ (u x) * v α x).re)) := by
    intro α
    have hV_cont : Continuous (V α) := hV_cont_all α
    have hdV_cont : Continuous (dV α) := hdV_cont_all α
    refine Integrable.add ?_ ?_
    · refine (hu_L2.norm.integrable_sq.const_mul (1 / δ)).mono'
        (hdV_cont.aestronglyMeasurable.mul hu_L2.norm.integrable_sq.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul, Real.norm_of_nonneg (hdV_bounds α x).1, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hdV_bounds α x).2 (sq_nonneg _)
    · refine ((memLp_two_integrable_norm_mul hu_L2 (hv_L2 α)).const_mul 2).mono'
        (hV_cont.aestronglyMeasurable.mul
          ((Complex.reCLM.continuous.comp_aestronglyMeasurable
            (memLp_two_integrable_conj_mul hu_L2 (hv_L2 α)).aestronglyMeasurable).const_mul 2))
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul, Real.norm_eq_abs, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hre : ‖(starRingEnd ℂ (u x) * v α x).re‖ ≤ ‖u x‖ * ‖v α x‖ :=
        (Complex.abs_re_le_norm _).trans_eq (by simp)
      calc |V α x| * (2 * ‖(starRingEnd ℂ (u x) * v α x).re‖)
          ≤ 1 * (2 * (‖u x‖ * ‖v α x‖)) :=
            mul_le_mul (hV_abs_le α x) (mul_le_mul_of_nonneg_left hre (by norm_num))
              (by positivity) (by norm_num)
        _ = 2 * (‖u x‖ * ‖v α x‖) := one_mul _
  have hsum_zero : (∫ x, ∑ α : Fin 3, (dV α x * ‖u x‖ ^ 2 + V α x * (2 * (starRingEnd ℂ (u x) * v α x).re))) = 0 := by
    rw [integral_finsetSum Finset.univ (fun α _ => hint_each α)]
    exact Finset.sum_eq_zero fun α _ => hibp α
  -- Pointwise lower bound on the integrand
  have hpt_ineq : ∀ x : E3,
      2 * (‖u x‖ ^ 2 / r x) - c * ‖u x‖ ^ 2 - (1 / c) * (∑ α : Fin 3, ‖v α x‖ ^ 2) ≤
      ∑ α : Fin 3, (dV α x * ‖u x‖ ^ 2 + V α x * (2 * (starRingEnd ℂ (u x) * v α x).re)) := by
    intro x
    have hdiv_ge : 2 / r x ≤ ∑ α : Fin 3, dV α x := by
      have hnorm : ‖x - a‖ ^ 2 = ∑ α : Fin 3, (x α - a α) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun α _ => by simp [Real.norm_eq_abs, sq_abs]
      have hsum : ∑ α : Fin 3, dV α x = 3 / r x - ‖x - a‖ ^ 2 / (r x) ^ 3 := by
        simp only [dV, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_ofNat, ← Finset.sum_div, hnorm]
        ring
      rw [hsum]
      have hrx := hr_pos x
      have hsq := hr_sq x
      have h1 : ‖x - a‖ ^ 2 / (r x) ^ 3 ≤ 1 / r x := by
        rw [div_le_div_iff₀ (pow_pos hrx 3) hrx]
        nlinarith [sq_nonneg δ]
      have h32 : 3 / r x - 2 / r x = 1 / r x := by ring
      linarith
    have hcross : ∀ α : Fin 3,
        -(c * (V α x) ^ 2 * ‖u x‖ ^ 2 + (1 / c) * ‖v α x‖ ^ 2) ≤
        V α x * (2 * (starRingEnd ℂ (u x) * v α x).re) := by
      intro α
      have hre : |(starRingEnd ℂ (u x) * v α x).re| ≤ ‖u x‖ * ‖v α x‖ := by
        simpa [Real.norm_eq_abs, norm_mul] using Complex.abs_re_le_norm (starRingEnd ℂ (u x) * v α x)
      have habs : |V α x * (2 * (starRingEnd ℂ (u x) * v α x).re)| ≤
          2 * (|V α x| * ‖u x‖) * ‖v α x‖ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have := mul_le_mul_of_nonneg_left hre (by positivity : 0 ≤ |V α x| * 2)
        linarith
      have hamgm : 2 * (|V α x| * ‖u x‖) * ‖v α x‖ ≤
          c * (V α x) ^ 2 * ‖u x‖ ^ 2 + (1 / c) * ‖v α x‖ ^ 2 := by
        have hsq : 0 ≤ (c * (|V α x| * ‖u x‖) - ‖v α x‖) ^ 2 := sq_nonneg _
        have h1 : c * (2 * (|V α x| * ‖u x‖) * ‖v α x‖) ≤
            c * (c * (V α x) ^ 2 * ‖u x‖ ^ 2 + (1 / c) * ‖v α x‖ ^ 2) := by
          have hc1 : c * (1 / c) = 1 := by field_simp [hc.ne']
          have hv2 : |V α x| ^ 2 = (V α x) ^ 2 := sq_abs _
          have hmul_eq : c * (c * (V α x) ^ 2 * ‖u x‖ ^ 2 + (1 / c) * ‖v α x‖ ^ 2) =
              c ^ 2 * (|V α x| ^ 2 * ‖u x‖ ^ 2) + ‖v α x‖ ^ 2 := by
            rw [mul_add, ← mul_assoc c (1 / c), hc1, one_mul, hv2]; ring
          rw [hmul_eq]
          nlinarith
        exact le_of_mul_le_mul_left h1 hc
      linarith [neg_abs_le (V α x * (2 * (starRingEnd ℂ (u x) * v α x).re))]
    have hsum1 : 2 * (‖u x‖ ^ 2 / r x) ≤ ∑ α : Fin 3, dV α x * ‖u x‖ ^ 2 := by
      rw [← Finset.sum_mul]
      have hmul := mul_le_mul_of_nonneg_right hdiv_ge (sq_nonneg ‖u x‖)
      have heq : 2 * (‖u x‖ ^ 2 / r x) = 2 / r x * ‖u x‖ ^ 2 := by ring
      linarith
    have hsum2 : -(c * ‖u x‖ ^ 2 + (1 / c) * ∑ α : Fin 3, ‖v α x‖ ^ 2) ≤
        ∑ α : Fin 3, V α x * (2 * (starRingEnd ℂ (u x) * v α x).re) := by
      calc -(c * ‖u x‖ ^ 2 + (1 / c) * ∑ α : Fin 3, ‖v α x‖ ^ 2)
          ≤ -(c * (∑ α : Fin 3, (V α x) ^ 2) * ‖u x‖ ^ 2 + (1 / c) * ∑ α : Fin 3, ‖v α x‖ ^ 2) := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hV_sq_le_one x) hc.le)
              (sq_nonneg ‖u x‖)
            linarith
        _ = ∑ α : Fin 3, -(c * (V α x) ^ 2 * ‖u x‖ ^ 2 + (1 / c) * ‖v α x‖ ^ 2) := by
            simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Finset.sum_mul]
        _ ≤ ∑ α : Fin 3, V α x * (2 * (starRingEnd ℂ (u x) * v α x).re) :=
            Finset.sum_le_sum fun α _ => hcross α
    rw [Finset.sum_add_distrib]
    linarith
  -- Integrate hpt_ineq
  have h_ur_int : Integrable (fun x => ‖u x‖ ^ 2 / r x) := by
    have hmeas : AEStronglyMeasurable (fun x : E3 => ‖u x‖ ^ 2 / r x) volume := by
      simp_rw [div_eq_mul_inv]
      exact hu_L2.norm.integrable_sq.aestronglyMeasurable.mul
        (hr_cont.inv₀ fun x => (hr_pos x).ne').aestronglyMeasurable
    refine (hu_L2.norm.integrable_sq.const_mul (1 / δ)).mono' hmeas
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hr_pos x).le), div_eq_mul_inv, mul_comm,
      one_div]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (hr_ge x)) (sq_nonneg _)
  have h_vsum_int : Integrable (fun x => ∑ α : Fin 3, ‖v α x‖ ^ 2) :=
    integrable_finsetSum Finset.univ fun α _ => (hv_L2 α).norm.integrable_sq
  have h_lhs1_int : Integrable (fun x => 2 * (‖u x‖ ^ 2 / r x) - c * ‖u x‖ ^ 2) :=
    (h_ur_int.const_mul 2).sub (hu_L2.norm.integrable_sq.const_mul c)
  have h_lhs_int : Integrable (fun x => (2 * (‖u x‖ ^ 2 / r x) - c * ‖u x‖ ^ 2) -
      (1 / c) * (∑ α : Fin 3, ‖v α x‖ ^ 2)) :=
    h_lhs1_int.sub (h_vsum_int.const_mul (1 / c))
  have h_rhs_int : Integrable (fun x => ∑ α : Fin 3,
      (dV α x * ‖u x‖ ^ 2 + V α x * (2 * (starRingEnd ℂ (u x) * v α x).re))) :=
    integrable_finsetSum Finset.univ fun α _ => hint_each α
  have h_int_le := integral_mono h_lhs_int h_rhs_int hpt_ineq
  rw [hsum_zero, integral_sub h_lhs1_int (h_vsum_int.const_mul (1 / c)),
    integral_sub (h_ur_int.const_mul 2) (hu_L2.norm.integrable_sq.const_mul c),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ (fun α _ => (hv_L2 α).norm.integrable_sq)] at h_int_le
  have hv_sum_le : (∑ α : Fin 3, ∫ x, ‖v α x‖ ^ 2) ≤ ∑ α : Fin 3, ∫ x, ‖g α x‖ ^ 2 :=
    Finset.sum_le_sum fun α _ => hv_le α
  have h1 : 2 * (∫ x, ‖u x‖ ^ 2 / r x) ≤
      c * (∫ x, ‖f x‖ ^ 2) + (1 / c) * (∑ α : Fin 3, ∫ x, ‖g α x‖ ^ 2) := by
    have hmul1 : c * (∫ x, ‖u x‖ ^ 2) ≤ c * (∫ x, ‖f x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hu_le hc.le
    have hmul2 : (1 / c) * (∑ α : Fin 3, ∫ x, ‖v α x‖ ^ 2) ≤
        (1 / c) * (∑ α : Fin 3, ∫ x, ‖g α x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hv_sum_le (by positivity)
    linarith
  have hdiv2 : (c / 2) * (∫ x, ‖f x‖ ^ 2) + (1 / (2 * c)) * (∑ α : Fin 3, ∫ x, ‖g α x‖ ^ 2) =
      (c * (∫ x, ‖f x‖ ^ 2) + (1 / c) * (∑ α : Fin 3, ∫ x, ‖g α x‖ ^ 2)) / 2 := by
    ring
  rw [hdiv2]
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55d76a17593f3d8b183d9bef67218a78d8fb6c55/proofs/hartree-fock-binds-a-negative-atomic-ion.R1.H3.R1.H3.lean#L674-L776 (via LTS Wiki)
lemma coulomb_grad_bound_param {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (hf : MemLp f 2 ∧ (∀ a, MemLp (g a) 2) ∧ IsWeakGrad f g) (a : E3)
    {c : ℝ} (hc : 0 < c) :
    Integrable (fun x => ‖f x‖ ^ 2 / ‖x - a‖) ∧
    (∫ x, ‖f x‖ ^ 2 / ‖x - a‖) ≤
      (c / 2) * (∫ x, ‖f x‖ ^ 2) + (1 / (2 * c)) * (∑ α : Fin 3, ∫ x, ‖g α x‖ ^ 2) := by
  let b : ℕ → ContDiffBump (0 : E3) := fun n =>
    { rIn := 1 / (2 * ((n : ℝ) + 1))
      rOut := 1 / ((n : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_lt_div_iff₀ (by positivity) hn]
        linarith }
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n, 0 < δ n := fun n => by positivity
  let u : ℕ → E3 → ℂ := fun n => (b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have h_rOut_tendsto : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h_ratio : ∀ᶠ n in atTop, (b n).rOut ≤ 2 * (b n).rIn := by
    refine Eventually.of_forall fun n => ?_
    simp only [b]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    field_simp [hn.ne']
    linarith
  have h_ae_tendsto : ∀ᵐ x : E3, Tendsto (fun n => u n x) atTop (𝓝 (f x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (μ := volume) (φ := b) (K := 2) h_rOut_tendsto h_ratio (hf.1.locallyIntegrable (by norm_num))
  have h_ae_ne : ∀ᵐ x : E3, x ≠ a := by
    rw [ae_iff]
    have : {x : E3 | ¬ x ≠ a} = {a} := by ext x; simp
    rw [this]
    exact measure_singleton a
  let B : ℝ := (c / 2) * (∫ x, ‖f x‖ ^ 2) + (1 / (2 * c)) * (∑ α : Fin 3, ∫ x, ‖g α x‖ ^ 2)
  have hB_nonneg : 0 ≤ B := by
    have h1 : 0 ≤ ∫ x, ‖f x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have h2 : 0 ≤ ∑ α : Fin 3, ∫ x, ‖g α x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    positivity
  let F : ℕ → E3 → ENNReal := fun n x =>
    ENNReal.ofReal (‖u n x‖ ^ 2 / Real.sqrt (‖x - a‖ ^ 2 + (δ n) ^ 2))
  have hF_meas : ∀ n, AEMeasurable (F n) volume := by
    intro n
    have hu_cont : Continuous (u n) :=
      (b n).hasCompactSupport_normed.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (b n).continuous_normed (hf.1.locallyIntegrable (by norm_num))
    have hr_cont : Continuous (fun x : E3 => Real.sqrt (‖x - a‖ ^ 2 + (δ n) ^ 2)) :=
      Real.continuous_sqrt.comp (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const)
    exact ((hu_cont.norm.pow 2).div hr_cont fun x =>
      (Real.sqrt_pos.2 (by positivity)).ne').measurable.ennreal_ofReal.aemeasurable
  have hF_bound : ∀ n, (∫⁻ x, F n x) ≤ ENNReal.ofReal B := by
    intro n
    have hreg := regularized_coulomb_bound (b n) hf a (hδ_pos n) hc
    have hu_L2 : MemLp (u n) 2 := (bump_conv_memLp_and_norm_sq_le (b n) hf.1).1
    have h_int : Integrable (fun x => ‖u n x‖ ^ 2 / Real.sqrt (‖x - a‖ ^ 2 + (δ n) ^ 2)) := by
      have hr_cont : Continuous (fun x : E3 => Real.sqrt (‖x - a‖ ^ 2 + (δ n) ^ 2)) :=
        Real.continuous_sqrt.comp (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const)
      have hmeas : AEStronglyMeasurable (fun x : E3 => ‖u n x‖ ^ 2 / Real.sqrt (‖x - a‖ ^ 2 + (δ n) ^ 2)) volume := by
        simp_rw [div_eq_mul_inv]
        exact hu_L2.norm.integrable_sq.aestronglyMeasurable.mul
          (hr_cont.inv₀ fun x => (Real.sqrt_pos.2 (by positivity)).ne').aestronglyMeasurable
      refine (hu_L2.norm.integrable_sq.const_mul (1 / δ n)).mono' hmeas
        (Eventually.of_forall fun x => ?_)
      have hr_ge : δ n ≤ Real.sqrt (‖x - a‖ ^ 2 + (δ n) ^ 2) := by
        conv_lhs => rw [← Real.sqrt_sq (hδ_pos n).le]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖x - a‖])
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)), div_eq_mul_inv,
        mul_comm, one_div]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (hδ_pos n) hr_ge) (sq_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal h_int (Eventually.of_forall fun _ =>
      div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))]
    exact ENNReal.ofReal_le_ofReal hreg
  have h_lim : ∀ᵐ x : E3, Tendsto (fun n => F n x) atTop (𝓝 (ENNReal.ofReal (‖f x‖ ^ 2 / ‖x - a‖))) := by
    filter_upwards [h_ae_tendsto, h_ae_ne] with x hux hxa
    have hpos : 0 < ‖x - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hxa)
    have hnum : Tendsto (fun n => ‖u n x‖ ^ 2) atTop (𝓝 (‖f x‖ ^ 2)) :=
      (hux.norm).pow 2
    have hden : Tendsto (fun n => Real.sqrt (‖x - a‖ ^ 2 + (δ n) ^ 2)) atTop (𝓝 ‖x - a‖) := by
      have h1 : Tendsto (fun n => ‖x - a‖ ^ 2 + (δ n) ^ 2) atTop (𝓝 (‖x - a‖ ^ 2 + 0 ^ 2)) :=
        tendsto_const_nhds.add (h_rOut_tendsto.pow 2)
      rw [zero_pow two_ne_zero, add_zero] at h1
      simpa [Real.sqrt_sq (norm_nonneg _)] using h1.sqrt
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hnum.div hden hpos.ne')
  have h_fatou : (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2 / ‖x - a‖)) ≤ ENNReal.ofReal B := by
    calc (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2 / ‖x - a‖))
        = ∫⁻ x, liminf (fun n => F n x) atTop := by
          refine lintegral_congr_ae ?_
          filter_upwards [h_lim] with x hx
          exact hx.liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, F n x) atTop := lintegral_liminf_le' hF_meas
      _ ≤ ENNReal.ofReal B := by
          exact liminf_le_of_frequently_le' (Eventually.of_forall hF_bound).frequently
  have h_int : Integrable (fun x => ‖f x‖ ^ 2 / ‖x - a‖) := by
    have hmeas : AEStronglyMeasurable (fun x : E3 => ‖f x‖ ^ 2 / ‖x - a‖) volume := by
      simp_rw [div_eq_mul_inv]
      exact hf.1.norm.integrable_sq.aestronglyMeasurable.mul
        ((measurable_inv.comp (continuous_id.sub continuous_const).norm.measurable).aestronglyMeasurable)
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => div_nonneg (sq_nonneg _) (norm_nonneg _))]
    exact lt_of_le_of_lt h_fatou ENNReal.ofReal_lt_top
  refine ⟨h_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h_int
    (Eventually.of_forall fun _ => div_nonneg (sq_nonneg _) (norm_nonneg _))] at h_fatou
  exact (ENNReal.ofReal_le_ofReal_iff hB_nonneg).1 h_fatou

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55d76a17593f3d8b183d9bef67218a78d8fb6c55/proofs/hartree-fock-binds-a-negative-atomic-ion.R1.H3.R1.H3.lean#L778-L835 (via LTS Wiki)
lemma coulomb_grad_bound {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (hf : MemLp f 2 ∧ (∀ a, MemLp (g a) 2) ∧ IsWeakGrad f g) (a : E3) :
    Integrable (fun x => ‖f x‖ ^ 2 / ‖x - a‖) ∧
    (∫ x, ‖f x‖ ^ 2 / ‖x - a‖) ≤
      Real.sqrt (∑ α : Fin 3, ∫ x, ‖g α x‖ ^ 2) * Real.sqrt (∫ x, ‖f x‖ ^ 2) := by
  have h1 := coulomb_grad_bound_param hf a one_pos
  refine ⟨h1.1, ?_⟩
  set A : ℝ := ∫ x, ‖f x‖ ^ 2
  set B : ℝ := ∑ α : Fin 3, ∫ x, ‖g α x‖ ^ 2
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  by_cases hA0 : A = 0
  · -- If A = 0, then f = 0 a.e., or simply let c → ∞
    have hle : ∀ c : ℝ, 0 < c → (∫ x, ‖f x‖ ^ 2 / ‖x - a‖) ≤ (1 / (2 * c)) * B := by
      intro c hc
      have := (coulomb_grad_bound_param hf a hc).2
      simpa [A, B, hA0] using this
    have hnonpos : (∫ x, ‖f x‖ ^ 2 / ‖x - a‖) ≤ 0 := by
      by_contra hpos
      push Not at hpos
      set I := ∫ x, ‖f x‖ ^ 2 / ‖x - a‖
      have hc : 0 < (B + 1) / I := by positivity
      have := hle ((B + 1) / I) hc
      have : (1 / (2 * ((B + 1) / I))) * B = I * (B / (2 * (B + 1))) := by
        field_simp [hpos.ne', (by linarith : B + 1 ≠ 0)]
      have hlt : B / (2 * (B + 1)) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      nlinarith
    simpa [A, hA0] using hnonpos
  · by_cases hB0 : B = 0
    · have hle : ∀ c : ℝ, 0 < c → (∫ x, ‖f x‖ ^ 2 / ‖x - a‖) ≤ (c / 2) * A := by
        intro c hc
        have := (coulomb_grad_bound_param hf a hc).2
        simpa [A, B, hB0] using this
      have hnonpos : (∫ x, ‖f x‖ ^ 2 / ‖x - a‖) ≤ 0 := by
        by_contra hpos
        push Not at hpos
        set I := ∫ x, ‖f x‖ ^ 2 / ‖x - a‖
        have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
        have hc : 0 < I / A := by positivity
        have := hle (I / A) hc
        have : (I / A) / 2 * A = I / 2 := by field_simp [hApos.ne']
        linarith
      simpa [B, hB0] using hnonpos
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      let c := Real.sqrt B / Real.sqrt A
      have hc : 0 < c := by positivity
      have h := (coulomb_grad_bound_param hf a hc).2
      have heq : (c / 2) * A + (1 / (2 * c)) * B = Real.sqrt B * Real.sqrt A := by
        have hAsq : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA
        have hBsq : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB
        have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.2 hApos).ne'
        have hsB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.2 hBpos).ne'
        simp only [c]
        field_simp [hsA, hsB]
        nlinarith [hAsq, hBsq]
      linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55d76a17593f3d8b183d9bef67218a78d8fb6c55/proofs/hartree-fock-binds-a-negative-atomic-ion.R1.H3.R1.H3.lean#L892-L929 (via LTS Wiki)
lemma coulomb_prod_integrable_sq {u v : E3 → ℂ} {gv : Fin 3 → E3 → ℂ}
    (hu : MemLp u 2) (hv : MemLp v 2 ∧ (∀ a, MemLp (gv a) 2) ∧ IsWeakGrad v gv) :
    Integrable (fun p : E3 × E3 => ‖u p.1‖ ^ 2 * ‖v p.2‖ ^ 2 / dist p.1 p.2)
      (volume.prod volume) := by
  let C : ℝ := Real.sqrt (∑ α : Fin 3, ∫ y, ‖gv α y‖ ^ 2) * Real.sqrt (∫ y, ‖v y‖ ^ 2)
  have hmeas : AEStronglyMeasurable
      (fun p : E3 × E3 => ‖u p.1‖ ^ 2 * ‖v p.2‖ ^ 2 / dist p.1 p.2) (volume.prod volume) := by
    simp_rw [div_eq_mul_inv]
    have h1 : AEStronglyMeasurable (fun p : E3 × E3 => ‖u p.1‖ ^ 2) (volume.prod volume) :=
      hu.norm.integrable_sq.aestronglyMeasurable.comp_fst
    have h2 : AEStronglyMeasurable (fun p : E3 × E3 => ‖v p.2‖ ^ 2) (volume.prod volume) :=
      hv.1.norm.integrable_sq.aestronglyMeasurable.comp_snd
    have h3 : AEStronglyMeasurable (fun p : E3 × E3 => (dist p.1 p.2)⁻¹) (volume.prod volume) :=
      (measurable_inv.comp continuous_dist.measurable).aestronglyMeasurable
    exact (h1.mul h2).mul h3
  rw [integrable_prod_iff hmeas]
  constructor
  · refine Eventually.of_forall fun x => ?_
    have hi := (coulomb_grad_bound hv x).1.const_mul (‖u x‖ ^ 2)
    refine hi.congr (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [dist_comm, dist_eq_norm, mul_div_assoc]
  · have hmeas_int : AEStronglyMeasurable
        (fun x : E3 => ∫ y : E3, ‖‖u x‖ ^ 2 * ‖v y‖ ^ 2 / dist x y‖) volume :=
      hmeas.norm.integral_prod_right'
    refine (hu.norm.integrable_sq.const_mul C).mono' hmeas_int (Eventually.of_forall fun x => ?_)
    have hnn : ∀ y : E3, 0 ≤ ‖u x‖ ^ 2 * ‖v y‖ ^ 2 / dist x y :=
      fun y => div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) dist_nonneg
    rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
    have heq : (∫ y : E3, ‖‖u x‖ ^ 2 * ‖v y‖ ^ 2 / dist x y‖) =
        ‖u x‖ ^ 2 * ∫ y : E3, ‖v y‖ ^ 2 / ‖y - x‖ := by
      trans ∫ y : E3, ‖u x‖ ^ 2 * (‖v y‖ ^ 2 / ‖y - x‖)
      · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [Real.norm_of_nonneg (hnn y), dist_comm, dist_eq_norm, mul_div_assoc]
      · exact integral_const_mul _ _
    rw [heq, mul_comm C]
    exact mul_le_mul_of_nonneg_left (coulomb_grad_bound hv x).2 (sq_nonneg _)

end

lemma wedge_integrable {φ : Fin 2 → Fin 2 → E3 → ℂ} (hφ : Admissible φ)
    (σ τ : Fin 2) :
    Integrable (fun z : E3 × E3 =>
      ‖φ 0 σ z.1 * φ 1 τ z.2 - φ 1 σ z.1 * φ 0 τ z.2‖ ^ 2 / dist z.1 z.2)
        (volume.prod volume) := by
  have hh (i j) : Integrable
      (fun z : E3 × E3 => ‖φ i σ z.1‖ ^ 2 * ‖φ j τ z.2‖ ^ 2 / dist z.1 z.2)
        (volume.prod volume) := by
    obtain ⟨hj, g, hg, hw⟩ := hφ.1 j τ
    exact coulomb_prod_integrable_sq (gv := g) (hφ.1 i σ).1 ⟨hj, hg, hw⟩
  have hm (i j) : AEMeasurable (fun z : E3 × E3 => φ i σ z.1 * φ j τ z.2)
      (volume.prod volume) :=
    ((hφ.1 i σ).1.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      ((hφ.1 j τ).1.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  refine (((hh 0 1).add (hh 1 0)).const_mul 2).mono' ?_ (Eventually.of_forall fun z => ?_)
  · exact ((((hm 0 1).sub (hm 1 0)).norm.pow_const (2 : ℕ)).div
      (measurable_fst.dist measurable_snd).aemeasurable).aestronglyMeasurable
  · simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) dist_nonneg),
      ← add_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ dist_nonneg
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2) ?_
    rw [norm_mul, norm_mul]
    nlinarith only [sq_nonneg (‖φ 0 σ z.1‖ * ‖φ 1 τ z.2‖ - ‖φ 1 σ z.1‖ * ‖φ 0 τ z.2‖)]

lemma spin_integral {φ : Fin 2 → Fin 2 → E3 → ℂ} (hφ : Admissible φ) :
    (∫ x, ∫ y, (density φ x * density φ y -
       ∑ σ, ∑ τ, ‖gamma φ x σ y τ‖ ^ 2) / dist x y) =
      ∑ σ, ∑ τ, ∫ x, ∫ y,
        ‖φ 0 σ x * φ 1 τ y - φ 1 σ x * φ 0 τ y‖ ^ 2 / dist x y := by
  let D := fun σ τ (z : E3 × E3) =>
    ‖φ 0 σ z.1 * φ 1 τ z.2 - φ 1 σ z.1 * φ 0 τ z.2‖ ^ 2 / dist z.1 z.2
  have hd (σ τ) : Integrable (D σ τ) (volume.prod volume) := wedge_integrable hφ σ τ
  have hr (σ) := integrable_finsetSum Finset.univ (fun τ _ => hd σ τ)
  have ht := integrable_finsetSum Finset.univ (fun σ _ => hr σ)
  simp_rw [spin_identity, Finset.sum_div]
  refine (integral_prod _ ht).symm.trans ?_
  rw [integral_finsetSum _ (fun σ _ => hr σ)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_finsetSum _ (fun τ _ => hd σ τ)]
  exact Finset.sum_congr rfl fun τ _ => integral_prod _ (hd σ τ)

lemma product_control {f g : E3 → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    2 * ‖∫ x, f x * g x‖ ≤ (∫ x, ‖f x‖ ^ 2) + ∫ x, ‖g x‖ ^ 2 := by
  have hi : Integrable (fun x => f x * g x) := hf.integrable_mul hg
  have hj : Integrable (fun x => ‖f x‖ ^ 2) := hf.norm.integrable_sq
  have hk : Integrable (fun x => ‖g x‖ ^ 2) := hg.norm.integrable_sq
  apply le_trans (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by norm_num))
  rw [← integral_const_mul, ← integral_add hj hk]
  apply integral_mono (hi.norm.const_mul 2) (hj.add hk)
  intro x
  change 2 * ‖f x * g x‖ ≤ ‖f x‖ ^ 2 + ‖g x‖ ^ 2
  rw [norm_mul]
  nlinarith only [sq_nonneg (‖f x‖ - ‖g x‖)]

lemma bilinear_control {f g h k : E3 → ℂ}
    (hf : MemLp f 2) (hg : MemLp g 2) (hh : MemLp h 2) (hk : MemLp k 2)
    (a b c t : ℂ) :
    let L := fun u v : E3 → ℂ => ∫ x, u x * v x
    2 * ‖a * c * L f g - a * t * L f k - b * c * L h g + b * t * L h k‖ ≤
      (∫ x, ‖(a • f - b • h) x‖ ^ 2) + ∫ x, ‖(c • g - t • k) x‖ ^ 2 := by
  intro L
  have he : (∫ x, (a • f - b • h) x * (c • g - t • k) x) =
      a * c * L f g - a * t * L f k - b * c * L h g + b * t * L h k := by
    have hfg : Integrable (fun x => a * c * (f x * g x)) := (hf.integrable_mul hg).const_mul _
    have hfk : Integrable (fun x => a * t * (f x * k x)) := (hf.integrable_mul hk).const_mul _
    have hhg : Integrable (fun x => b * c * (h x * g x)) := (hh.integrable_mul hg).const_mul _
    have hhk : Integrable (fun x => b * t * (h x * k x)) := (hh.integrable_mul hk).const_mul _
    unfold L
    simp_rw [← integral_const_mul]
    have h₁ : Integrable (fun x => a * c * (f x * g x) - a * t * (f x * k x)) :=
      hfg.sub hfk
    have h₂ : Integrable (fun x => a * c * (f x * g x) - a * t * (f x * k x) -
        b * c * (h x * g x)) := h₁.sub hhg
    rw [← integral_sub hfg hfk, ← integral_sub h₁ hhg, ← integral_add h₂ hhk]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [← he]
  exact product_control ((hf.const_smul a).sub (hh.const_smul b))
    ((hg.const_smul c).sub (hk.const_smul t))

/-- A bound on the product zK controls the real cross term even though
    the latter contains the conjugate of z. No division by z is needed. -/
lemma absorb_cross {z K P T : ℂ} {b c : ℝ}
    (he : z * K = P - T) (hp : 2 * ‖P‖ ≤ b) (ht : 2 * ‖T‖ ≤ c) :
    0 ≤ 2 * (star z * K).re + b + c := by
  have h := (neg_le_abs (star z * K).re).trans (Complex.abs_re_le_norm _)
  have hx : ‖star z * K‖ = ‖z * K‖ := by rw [norm_mul, norm_star, norm_mul]
  rw [hx, he] at h
  linarith only [hp, ht, h.trans (norm_sub_le P T)]

/-- The two possible pairings of the partial contractions differ by a
    product of determinants. This is the two-row Plücker relation. -/
lemma plucker_bound (u v : Fin 2 → E3 → ℂ) (a b : Fin 2 → ℂ)
    (hu : ∀ σ, MemLp (u σ) 2) (hv : ∀ σ, MemLp (v σ) 2) (σ τ : Fin 2) :
    let z := a σ * b τ - b σ * a τ
    let L := fun f g : E3 → ℂ => ∫ x, f x * g x
    let C := fun i j => ∫ x, ‖(b j • u i - a j • v i) x‖ ^ 2
    0 ≤ 2 * (star z * (L (u σ) (v τ) - L (v σ) (u τ))).re +
      (C σ σ + C τ τ) + (C σ τ + C τ σ) := by
  intro z L C
  have h := bilinear_control (hu σ) (hu τ) (hv σ) (hv τ)
  exact absorb_cross (by unfold z L; ring)
    (h (b σ) (a σ) (b τ) (a τ)) (h (b τ) (a τ) (b σ) (a σ))

/-- The diagonal spin channels have zero reference amplitude, but their
    contraction terms absorb part of the off-diagonal cost. -/
lemma mix_sum (a b : Fin 2 → ℂ) (K : Fin 2 → Fin 2 → ℂ) (C : Fin 2 → Fin 2 → ℝ)
    (r : ℝ) :
    let z := fun i j => a i * b j - b i * a j
    (∀ i j, 0 ≤ 2 * (star (z i j) * K i j).re +
      (C i i + C j j) + (C i j + C j i)) →
    -(2 * r * ‖z 0 1‖ ^ 2) ≤
      ∑ i, ∑ j, (2 * (star (z i j) * K i j).re + C i j + C j i - r * ‖z i j‖ ^ 2) := by
  intro z h
  have hdiag (i) : z i i = 0 := by unfold z; ring
  have hflip : z 1 0 = -z 0 1 := by unfold z; ring
  have h₁ := h 0 1
  have h₂ := h 1 0
  simp only [Fin.sum_univ_two, hdiag, hflip, star_zero, zero_mul, Complex.zero_re,
    norm_zero, norm_neg, zero_pow (by decide : 2 ≠ 0)] at h₁ h₂ ⊢
  linarith only [h₁, h₂]

/-- A one-body cross coefficient can be chosen freely in a spatial
    estimate. The spin sum cancels it through orthogonality. -/
lemma cross_cancellation {φ : Fin 2 → Fin 2 → E3 → ℂ} (hφ : Admissible φ)
    (q : (E3 → ℂ) → (E3 → ℂ) → ℂ) :
    (∑ σ, ∑ τ, 2 * (q (φ 0 σ) (φ 1 σ) * inner2 (φ 1 τ) (φ 0 τ) +
      inner2 (φ 0 σ) (φ 1 σ) * q (φ 1 τ) (φ 0 τ)).re) = 0 := by
  have hu : (∑ σ, inner2 (φ 0 σ) (φ 1 σ)) = 0 := (hφ.2 0 1).trans (if_neg (by decide))
  have hv : (∑ τ, inner2 (φ 1 τ) (φ 0 τ)) = 0 := (hφ.2 1 0).trans (if_neg (by decide))
  simp only [← Finset.mul_sum, ← Complex.re_sum]
  simp only [Finset.sum_add_distrib,
    ← Finset.sum_mul_sum, hu, hv, zero_mul, mul_zero, add_zero, Complex.zero_re]

lemma scalar_sum {φ : Fin 2 → Fin 2 → E3 → ℂ} (hφ : Admissible φ)
    (d : (E3 → ℂ) → ℝ) (q : (E3 → ℂ) → (E3 → ℂ) → ℂ)
    (D : Fin 2 → Fin 2 → ℝ) :
    let m := fun f => (inner2 f f).re
    (∑ σ, ∑ τ, (d (φ 0 σ) * m (φ 1 τ) + m (φ 0 σ) * d (φ 1 τ) +
      d (φ 1 σ) * m (φ 0 τ) + m (φ 1 σ) * d (φ 0 τ) -
      2 * (q (φ 0 σ) (φ 1 σ) * inner2 (φ 1 τ) (φ 0 τ) +
        inner2 (φ 0 σ) (φ 1 σ) * q (φ 1 τ) (φ 0 τ)).re + D σ τ)) =
      2 * (∑ i, ∑ σ, d (φ i σ)) + ∑ σ, ∑ τ, D σ τ := by
  intro m
  have hm (i) : (∑ σ, m (φ i σ)) = 1 := orbital_mass hφ i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul_sum, cross_cancellation hφ q, hm, one_mul, mul_one, sub_zero]
  rw [Fin.sum_univ_two (fun i => ∑ σ, d (φ i σ))]
  ring

lemma shift_sum {φ : Fin 2 → Fin 2 → E3 → ℂ} (hφ : Admissible φ)
    (e : (E3 → ℂ) → ℝ) (X : ℝ) :
    (∑ i, ∑ σ, (e (φ i σ) - X / 2 * (inner2 (φ i σ) (φ i σ)).re)) =
      (∑ i, ∑ σ, e (φ i σ)) - X := by
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, orbital_mass hφ, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- The scalar test gives a uniform gap multiplied by the squared
    distance of the determinant from the reference line. -/
lemma shell_gap (hs : H2) (Z : ℕ) (hz : 2 ≤ Z) (hZ : Z ≤ 34) (p : E3 → ℂ) :
    let V := OMA.S_helium_hartree_fock_ground_state_unique.H1
    let e := fun f => (1 / 2 : ℝ) * dirichlet f - ∫ x, (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2
    let E := fun f => 2 * e f + ∫ x, ∫ y, ‖f x‖ ^ 2 * ‖f y‖ ^ 2 / dist x y
    V p → inner2 p p = 1 → (∀ u, V u → inner2 u u = 1 → E p ≤ E u) →
    ∃ r : ℝ, 0 < r ∧ ∀ φ : Fin 2 → Fin 2 → E3 → ℂ, Admissible φ →
      let a := fun i σ => inner2 p (φ i σ)
      let z := a 0 0 * a 1 1 - a 1 0 * a 0 1
      E p + r * (1 - ‖z‖ ^ 2) ≤ hfEnergy Z φ := by
  intro V e E hp hu hmin
  obtain ⟨r, hr, q, T, hT, hc⟩ := hs Z hz hZ p hp hu hmin
  refine ⟨r, hr, ?_⟩
  intro φ hφ a z
  let d := fun f => e f - (E p + r) / 2 * (inner2 f f).re
  let u := fun σ => T (φ 0 σ)
  let v := fun σ => T (φ 1 σ)
  let K := fun σ τ => (∫ x, u σ x * v τ x) - ∫ x, v σ x * u τ x
  let C := fun σ τ => ∫ x, ‖(a 1 τ • u σ - a 0 τ • v σ) x‖ ^ 2
  let D := fun σ τ => ∫ x, ∫ y,
    ‖φ 0 σ x * φ 1 τ y - φ 1 σ x * φ 0 τ y‖ ^ 2 / dist x y
  have hu₂ (σ) : MemLp (u σ) 2 := hT _ (hφ.1 0 σ)
  have hv₂ (τ) : MemLp (v τ) 2 := hT _ (hφ.1 1 τ)
  have hx := mix_sum (a 0) (a 1) K C r
    (plucker_bound u v (a 0) (a 1) hu₂ hv₂)
  have hb : -(2 * r * ‖z‖ ^ 2) ≤
      2 * (∑ i, ∑ σ, d (φ i σ)) + ∑ σ, ∑ τ, D σ τ := by
    apply le_trans hx
    apply le_trans _ (le_of_eq (scalar_sum hφ d q D))
    refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => ?_
    exact hc _ _ _ _ (hφ.1 0 σ) (hφ.1 1 τ) (hφ.1 1 σ) (hφ.1 0 τ)
  have he : (∑ i, ∑ σ, d (φ i σ)) = (∑ i, ∑ σ, e (φ i σ)) - (E p + r) :=
    shift_sum hφ e (E p + r)
  rw [he] at hb
  unfold hfEnergy
  rw [spin_integral hφ]
  change E p + r * (1 - ‖z‖ ^ 2) ≤
    (∑ i, ∑ σ, e (φ i σ)) + 1 / 2 * ∑ σ, ∑ τ, D σ τ
  linarith only [hb]

theorem main : H1 → H2 → type_of% @OMA.S_helium_hartree_fock_ground_state_unique.main := by
  intro ha hs Z hz hZ
  obtain ⟨p, hp, hu, hmin⟩ := ha Z hz hZ
  obtain ⟨r, hr, hgap⟩ := shell_gap hs Z hz hZ p hp hu hmin
  let ψ := fun i σ : Fin 2 => if i = σ then p else fun _ => 0
  have hψ : Admissible ψ := shell_admissible hp hu
  have hm : IsMinimiser Z ψ := by
    refine ⟨hψ, fun φ hφ => ?_⟩
    unfold ψ
    rw [shell_energy]
    exact le_trans (le_add_of_nonneg_right (mul_nonneg hr.le
      (sub_nonneg.mpr (shell_rigidity hp.1 hu hφ).1))) (hgap φ hφ)
  refine ⟨⟨ψ, hm⟩, p, fun φ hφ => ?_⟩
  apply (shell_rigidity hp.1 hu hφ.1).2
  have hle := (hgap φ hφ.1).trans (hφ.2 ψ hψ)
  unfold ψ at hle
  rw [shell_energy] at hle
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right
    ((add_le_iff_nonpos_right _).mp hle) hr)

end OMA.R_helium_hartree_fock_ground_state_unique_R1
