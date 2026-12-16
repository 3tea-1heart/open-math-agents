import OMAStatements.S_mo_119582

-- Problem: Can you get an Enrique surface from quotient of Abelian surface?
-- Upstream: formal-conjectures statements/mo-119582.lean:0 (declaration OMA.S_mo_119582.main)
-- Credit: @bufoproover (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target.

open OMA.S_mo_119582

namespace OMA

lemma grid_re (z : ℂ) (hz : z ∈ gaussianLattice) : ∃ n : ℤ, z.re = n := by
  unfold gaussianLattice at hz
  induction hz using AddSubgroup.closure_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨m, hm⟩ := ihx
    obtain ⟨n, hn⟩ := ihy
    exact ⟨m+n, by simp [hm, hn]⟩
  | neg x hx ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨-n, by simp [hn]⟩

lemma half_not_grid : (-(1 / 2) : ℂ) ∉ gaussianLattice := by
  intro h
  obtain ⟨n, hn⟩ := grid_re _ h
  have hn' : (n : ℝ) = -(1 / 2) := by
    rw [← hn]
    norm_num [Complex.div_re]
  have ha : (-1 : ℤ) < n := by exact_mod_cast (show (-1 : ℝ) < n by rw [hn']; norm_num)
  have hb : n < (0 : ℤ) := by exact_mod_cast (show (n : ℝ) < 0 by rw [hn']; norm_num)
  omega

lemma one_grid : (1 : ℂ) ∈ gaussianLattice := by
  exact AddSubgroup.subset_closure (by simp)

abbrev flip : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ) :=
  (LinearEquiv.refl ℂ ℂ).prodCongr (LinearEquiv.neg ℂ)

lemma flip_apply (z : ℂ × ℂ) : flip z = (z.1, -z.2) := rfl

noncomputable abbrev halfshift : AffineAutA where
  linear := flip
  preserves_lattice := by
    intro v
    rw [flip_apply]
    change (v.1 ∈ gaussianLattice ∧ v.2 ∈ gaussianLattice) ↔
      (v.1 ∈ gaussianLattice ∧ -v.2 ∈ gaussianLattice)
    simp
  trans := (1 / 2, 1 / 2)

abbrev qA (z : ℂ × ℂ) : AbelianSurface := QuotientAddGroup.mk' abelianLattice z

lemma halfshift_q (z : ℂ × ℂ) :
    halfshift.toFun (qA z) = qA (z.1 + 1 / 2, -z.2 + 1 / 2) := rfl

lemma qA_neg (z : ℂ × ℂ) : -qA z = qA (-z) := rfl

lemma qA_eq (z w : ℂ × ℂ) : qA z = qA w ↔
    -z.1 + w.1 ∈ gaussianLattice ∧ -z.2 + w.2 ∈ gaussianLattice :=
  QuotientAddGroup.eq

lemma halfshift_comm (p : AbelianSurface) : halfshift.toFun (-p) = -halfshift.toFun p := by
  refine Quotient.inductionOn' p (fun z => ?_)
  change halfshift.toFun (-qA z) = -halfshift.toFun (qA z)
  rw [qA_neg, halfshift_q, halfshift_q, qA_neg, qA_eq]
  convert And.intro (gaussianLattice.neg_mem one_grid) (gaussianLattice.neg_mem one_grid) using 2 <;> simp <;> ring

lemma halfshift_inv (p : AbelianSurface) : halfshift.toFun (halfshift.toFun p) = p := by
  refine Quotient.inductionOn' p (fun z => ?_)
  change halfshift.toFun (halfshift.toFun (qA z)) = qA z
  rw [halfshift_q, halfshift_q, qA_eq]
  convert And.intro (gaussianLattice.neg_mem one_grid) gaussianLattice.zero_mem using 2 <;> simp <;> ring

lemma halfshift_free (p : AbelianSurface) : halfshift.toFun p ≠ p ∧ halfshift.toFun p ≠ -p := by
  refine Quotient.inductionOn' p (fun z => ?_)
  change halfshift.toFun (qA z) ≠ qA z ∧ halfshift.toFun (qA z) ≠ -qA z
  rw [halfshift_q, qA_neg, ne_eq, ne_eq, qA_eq, qA_eq]
  constructor
  · intro h
    apply half_not_grid
    convert h.1 using 1
    simp
  · intro h
    apply half_not_grid
    convert h.2 using 1
    simp

lemma flip_det : LinearMap.det flip.toLinearMap = (-1 : ℂ) := by
  change LinearMap.det ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).prodMap (-LinearMap.id : ℂ →ₗ[ℂ] ℂ)) = (-1 : ℂ)
  rw [LinearMap.det_prodMap]
  rw [show (-LinearMap.id : ℂ →ₗ[ℂ] ℂ) = (-1 : ℂ) • LinearMap.id by simp]
  simp

lemma flip_lines (l : Projectivization ℂ (ℂ × ℂ)) :
    Projectivization.map flip.toLinearMap flip.injective
      (Projectivization.map flip.toLinearMap flip.injective l) = l := by
  induction l using Projectivization.ind with
  | h v hv =>
    simp only [Projectivization.map_mk]
    have he : flip (flip v) = v := by simp
    congr 1

noncomputable abbrev onK := halfshift.inducedOnKummer halfshift_comm halfshift_inv

lemma onK_inv (x : KummerSurface) : onK (onK x) = x := by
  rcases x with q | ⟨p, l⟩
  · induction q using Quotient.inductionOn with
    | h p =>
      apply congrArg Sum.inl
      apply Quotient.sound
      left
      exact halfshift_inv p.val
  · apply congrArg Sum.inr
    apply Prod.ext
    · exact Subtype.ext (halfshift_inv p.val)
    · exact flip_lines l

lemma onK_free (x : KummerSurface) : onK x ≠ x := by
  rcases x with q | ⟨p, l⟩
  · induction q using Quotient.inductionOn with
    | h p =>
      intro h
      have hr := Quotient.exact (Sum.inl.inj h)
      change halfshift.toFun p.val = p.val ∨ halfshift.toFun p.val = -p.val at hr
      rcases hr with hpos | hneg
      · exact (halfshift_free p.val).1 hpos
      · exact (halfshift_free p.val).2 hneg
  · intro h
    exact (halfshift_free p.val).1 (congrArg (fun y => y.1.val) (Sum.inr.inj h))

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_119582.main := by
  exact ⟨OMA.halfshift, OMA.halfshift_comm, OMA.halfshift_inv, OMA.onK_inv, OMA.onK_free, OMA.flip_det⟩
