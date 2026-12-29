import OMAReductions.R_wp_connellys_blooming_conjecture_R2

-- Credit: @ckpxgfnksd-max
-- Parent: @adavidzh, #394999. Cut-disk model: @Dolcruz.
-- Blooming of a given net, cf. Demaine et al., arXiv:0906.2461.

namespace OMA.R_wp_connellys_blooming_conjecture_R2_H1_R1
open Set Real OMA.S_wp_connellys_blooming_conjecture

/-- Reach some planar development of the given cut disk, without prescribing
its final placement or making any further cuts. -/
def H1 : Prop :=
  ∀ (vertices : Finset Space), vertices.Nonempty →
    let P := convexHull ℝ (vertices : Set Space)
    (interior P).Nonempty → ∀ (D : Set Paper) (folded : Paper → Space),
      (∃ f, IsNet P D folded f) →
      ∃ g, IsNet P D folded g ∧ HasBlooming P D folded g

/-- Static uniqueness of the labelled development up to a planar rigid
motion. The sign of the second coordinate allows a reflected development. -/
def H2 : Prop :=
  ∀ (vertices : Finset Space), vertices.Nonempty →
    let P := convexHull ℝ (vertices : Set Space)
    (interior P).Nonempty → ∀ (D : Set Paper) (folded g f : Paper → Space),
      IsNet P D folded g → IsNet P D folded f →
      ∃ θ σ a b : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ D,
        f x 0 = cos θ * g x 0 - sin θ * (σ * g x 1) + a ∧
        f x 1 = sin θ * g x 0 + cos θ * (σ * g x 1) + b

lemma rotate_pair (θ x y u v : ℝ) :
    ((cos θ * x - sin θ * y) - (cos θ * u - sin θ * v)) ^ 2 +
      ((sin θ * x + cos θ * y) - (sin θ * u + cos θ * v)) ^ 2 =
        (x - u) ^ 2 + (y - v) ^ 2 := by
  calc
    _ = (sin θ ^ 2 + cos θ ^ 2) * ((x - u) ^ 2 + (y - v) ^ 2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]

/-- Rotate around the first axis to implement the optional reflection,
then around the vertical axis, and translate in the horizontal plane. -/
private lemma align (θ σ a b : ℝ) (hs : σ = 1 ∨ σ = -1) :
    ∃ R : ℝ → Space → Space,
      Continuous (fun z : ℝ × Space => R z.1 z.2) ∧
      (∀ t, Isometry (R t)) ∧ (∀ p, R 0 p = p) ∧
      ∀ p : Space, p 2 = 0 →
        R 1 p = !₂[cos θ * p 0 - sin θ * (σ * p 1) + a,
          sin θ * p 0 + cos θ * (σ * p 1) + b, 0] := by
  obtain ⟨φ, hc, hs'⟩ : ∃ φ : ℝ, cos φ = σ ∧ sin φ = 0 := by
    rcases hs with rfl | rfl
    · exact ⟨0, cos_zero, sin_zero⟩
    · exact ⟨π, cos_pi, sin_pi⟩
  let tilt (t : ℝ) (p : Space) : Space :=
    !₂[p 0, cos (t * φ) * p 1 - sin (t * φ) * p 2,
      sin (t * φ) * p 1 + cos (t * φ) * p 2]
  let turn (t : ℝ) (p : Space) : Space :=
    !₂[cos (t * θ) * p 0 - sin (t * θ) * p 1,
      sin (t * θ) * p 0 + cos (t * θ) * p 1, p 2]
  let shift (t : ℝ) : Space := !₂[t * a, t * b, 0]
  have ct : Continuous (fun z : ℝ × Space => tilt z.1 z.2) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have cr : Continuous (fun z : ℝ × Space => turn z.1 z.2) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have cs : Continuous shift := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have it (t : ℝ) : Isometry (tilt t) := by
    apply Isometry.of_dist_eq
    intro p q
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.dist_eq, tilt]
    rw [add_assoc, rotate_pair, ← add_assoc]
  have ir (t : ℝ) : Isometry (turn t) := by
    apply Isometry.of_dist_eq
    intro p q
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.dist_eq, turn]
    rw [rotate_pair]
  refine ⟨fun t p => turn t (tilt t p) + shift t, ?_, ?_, ?_, ?_⟩
  · exact (cr.comp (continuous_fst.prodMk ct)).add (cs.comp continuous_fst)
  · intro t
    apply Isometry.of_dist_eq
    intro p q
    rw [dist_add_right, (ir t).dist_eq, (it t).dist_eq]
  · intro p
    ext i
    fin_cases i <;> simp [tilt, turn, shift]
  · intro p hp
    ext i
    fin_cases i <;> simp [tilt, turn, shift, hp, hc, hs']

theorem main : H1 → H2 → OMA.R_wp_connellys_blooming_conjecture_R2.H1 := by
  intro reach unique vertices hv P hi D folded f hf
  obtain ⟨g, hg, m, cm, m0, m1, good⟩ :=
    reach vertices hv hi D folded ⟨f, hf⟩
  obtain ⟨θ, σ, a, b, hs, coords⟩ := unique vertices hv hi D folded g f hg hf
  obtain ⟨R, cont, iso, start, finish⟩ := align θ σ a b hs
  refine ⟨fun t x => R t (m t x), ?_, ?_, ?_, ?_⟩
  · exact cont.comp_continuousOn (continuous_fst.continuousOn.prodMk cm)
  · intro x hx
    exact (start _).trans (m0 hx)
  · intro x hx
    change R 1 (m 1 x) = f x
    have gz : g x 2 = 0 := hg.2.2.2.2.2.2 x hx
    have fz : f x 2 = 0 := hf.2.2.2.2.2.2 x hx
    rw [m1 hx, finish _ gz]
    obtain ⟨cx, cy⟩ := coords x hx
    ext i
    fin_cases i <;> simp [cx, cy, fz]
  · intro t ht
    obtain ⟨rigid, disjoint⟩ := good t ht
    constructor
    · intro F exposed rank U conn inside maps x hx y hy
      exact ((iso t).dist_eq _ _).trans (rigid F exposed rank U conn inside maps x hx y hy)
    · intro x hx y hy eq
      exact disjoint x hx y hy ((iso t).injective eq)

end OMA.R_wp_connellys_blooming_conjecture_R2_H1_R1
