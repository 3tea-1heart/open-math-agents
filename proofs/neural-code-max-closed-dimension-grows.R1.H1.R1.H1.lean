import OMAReductions.R_neural_code_max_closed_dimension_grows_R1_H1_R1
import Mathlib

-- Credit: @PythonProgrammer77
-- Step neural-code-max-closed-dimension-grows.R1.H1.R1.H1
-- The general cap construction is related to Cruz, Giusti, Itskov and
-- Kronholm, arXiv:1609.03502, and the two-maximal-word construction in
-- @Alex-Bouchet's PR #399056. Here only a common full word is needed.

open OMA.S_neural_code_max_closed_dimension_grows

namespace CommonPointCode

/-- The threshold at two neurons is strict. Give both intervals the origin,
with a left extension for the first possible singleton and a right extension
for the second. -/
lemma line (C : Set (Finset (Fin 2))) (he : ∅ ∈ C) (hu : Finset.univ ∈ C) :
    RealizableIn C 1 := by
  classical
  let a : ℝ := if {0} ∈ C then -1 else 0
  let b : ℝ := if {1} ∈ C then 1 else 0
  have ha : a ≤ 0 := by unfold a; split <;> norm_num
  have hb : 0 ≤ b := by unfold b; split <;> norm_num
  let f : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let U : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) :=
    ![f ⁻¹' Set.Icc a 0, f ⁻¹' Set.Icc 0 b]
  have geom (r t : ℝ) : IsClosed (f ⁻¹' Set.Icc r t) ∧ Convex ℝ (f ⁻¹' Set.Icc r t) :=
    ⟨isClosed_Icc.preimage f.continuous, (convex_Icc r t).linear_preimage f.toLinearMap⟩
  refine ⟨U, ?_, fun i => ?_⟩
  · intro s
    have cases : s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = Finset.univ := by
      revert s
      decide
    constructor
    · intro hs
      rcases cases with rfl | rfl | rfl | rfl
      · refine ⟨WithLp.toLp 2 ![2], ?_⟩
        intro i
        fin_cases i
        · change (a ≤ 2 ∧ (2 : ℝ) ≤ 0) ↔ _
          norm_num
        · change ((0 : ℝ) ≤ 2 ∧ 2 ≤ b) ↔ _
          unfold b
          split <;> norm_num
      · refine ⟨WithLp.toLp 2 ![-1], ?_⟩
        intro i
        fin_cases i
        · change (a ≤ -1 ∧ (-1 : ℝ) ≤ 0) ↔ _
          norm_num [a,hs]
        · change ((0 : ℝ) ≤ -1 ∧ -1 ≤ b) ↔ _
          norm_num
      · refine ⟨WithLp.toLp 2 ![1], ?_⟩
        intro i
        fin_cases i
        · change (a ≤ 1 ∧ (1 : ℝ) ≤ 0) ↔ _
          norm_num
        · change ((0 : ℝ) ≤ 1 ∧ 1 ≤ b) ↔ _
          norm_num [b,hs]
      · refine ⟨0, ?_⟩
        intro i
        fin_cases i
        · exact iff_of_true ⟨ha,le_rfl⟩ (Finset.mem_univ _)
        · exact iff_of_true ⟨le_rfl,hb⟩ (Finset.mem_univ _)
    · rintro ⟨x,hx⟩
      have h0 : (a ≤ f x ∧ f x ≤ 0) ↔ 0 ∈ s := hx 0
      have h1 : (0 ≤ f x ∧ f x ≤ b) ↔ 1 ∈ s := hx 1
      rcases cases with rfl | rfl | rfl | rfl
      · exact he
      · by_contra hs
        have hx0 := h0.mpr (by simp)
        have hz : f x = 0 := le_antisymm hx0.2 (by simpa [a,hs] using hx0.1)
        exact (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)))
          (h1.mp (by rw [hz]; exact ⟨le_rfl,hb⟩))
      · by_contra hs
        have hx1 := h1.mpr (by simp)
        have hz : f x = 0 := le_antisymm (by simpa [b,hs] using hx1.2) hx1.1
        exact (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)))
          (h0.mp (by rw [hz]; exact ⟨ha,le_rfl⟩))
      · exact hu
  · fin_cases i
    · exact geom a 0
    · exact geom 0 b

/-- On the common epigraph y ≥ x², a shifted tangent at an integer
t removes points only in |x-t| < 1/2. The cuts are therefore disjoint. -/
lemma plane {n : ℕ} (C : Set (Finset (Fin n))) (he : ∅ ∈ C) (hu : Finset.univ ∈ C) :
    RealizableIn C 2 := by
  classical
  let t (s : C) : ℕ := (Fintype.equivFin C s).val
  have inj : Function.Injective t := fun _ _ h => (Fintype.equivFin C).injective (Fin.ext h)
  let X : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let Y : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let H (u b : ℝ) := {z | 2*u*X z - Y z ≤ u^2 - b}
  have geom (u b : ℝ) : IsClosed (H u b) ∧ Convex ℝ (H u b) := by
    let L := (2*u) • X - Y
    exact ⟨isClosed_le L.continuous continuous_const,
      convex_halfSpace_le L.toLinearMap.isLinear _⟩
  let B := ⋂ u : ℝ, H u 0
  let U := fun i : Fin n => B ∩ ⋂ s : C, ⋂ (_ : i ∉ s.val), H (t s) (1/4)
  have unique (z) (hz : z ∈ B) (s w : C)
      (hs : z ∉ H (t s) (1/4)) (hw : z ∉ H (t w) (1/4)) : s = w := by
    have h : 2 * X z * X z - Y z ≤ X z ^ 2 - 0 := Set.mem_iInter.mp hz (X z)
    have near (v : C) (hv : z ∉ H (t v) (1/4)) :
        (t v : ℝ) - 1/2 < X z ∧ X z < (t v : ℝ) + 1/2 := by
      change ¬ 2 * (t v : ℝ) * X z - Y z ≤ (t v : ℝ)^2 - 1/4 at hv
      have sq : (X z - (t v : ℝ))^2 < 1/4 := by linarith
      constructor <;> by_contra! hh
      · nlinarith [sq_nonneg (X z - (t v : ℝ) + 1/2)]
      · nlinarith [sq_nonneg (X z - (t v : ℝ) - 1/2)]
    have hsw : (t s : ℝ) < (t w : ℝ) + 1 := by linarith [(near s hs).1,(near w hw).2]
    have hws : (t w : ℝ) < (t s : ℝ) + 1 := by linarith [(near w hw).1,(near s hs).2]
    norm_cast at hsw hws
    exact inj (by omega)
  have label (z) (hz : z ∈ B) (s : C) (hs : z ∉ H (t s) (1/4)) (i) :
      z ∈ U i ↔ i ∈ s.val := by
    simp only [U,Set.mem_inter_iff,Set.mem_iInter]
    constructor
    · intro hi
      exact Classical.byContradiction fun bad => hs (hi.2 s bad)
    · intro hi
      refine ⟨hz, fun w hw => ?_⟩
      by_contra bad
      exact hw (unique z hz s w hs bad ▸ hi)
  refine ⟨U, ?_, fun i => ⟨(isClosed_iInter fun u => (geom u 0).1).inter
    (isClosed_iInter fun s => isClosed_iInter fun _ => (geom (t s) (1/4)).1),
    (convex_iInter fun u => (geom u 0).2).inter
    (convex_iInter fun s => convex_iInter fun _ => (geom (t s) (1/4)).2)⟩⟩
  intro a
  constructor
  · intro ha
    let r : ℝ := t ⟨a,ha⟩
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r,r^2]
    refine ⟨z,label z ?_ ⟨a,ha⟩ ?_⟩
    · apply Set.mem_iInter.mpr
      intro u
      change 2*u*r - r^2 ≤ u^2 - 0
      linarith [sq_nonneg (u-r)]
    · change ¬ 2*r*r - r^2 ≤ r^2 - 1/4
      linarith
  · rintro ⟨z,hz⟩
    by_cases hb : z ∈ B
    · by_cases h : ∀ w : C, z ∈ H (t w) (1/4)
      · have eq : a = Finset.univ := Finset.eq_univ_of_forall fun i =>
          (hz i).mp ⟨hb, Set.mem_iInter.mpr fun s => Set.mem_iInter.mpr fun _ => h s⟩
        rwa [eq]
      · obtain ⟨s,hs⟩ := not_forall.mp h
        have eq : a = s.val := Finset.ext fun i => (hz i).symm.trans (label z hb s hs i)
        exact eq.symm ▸ s.property
    · have eq : a = ∅ := Finset.ext fun i => by
        simp only [Finset.notMem_empty,iff_false]
        exact fun hi => hb ((hz i).mpr hi).1
      rwa [eq]
end CommonPointCode

theorem OMA.solution : OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1.H1 := by
  intro n hn C he _ hu _ _ _ _ _
  rcases hn.eq_or_lt with rfl | h
  · exact ⟨1,lt_of_lt_of_le (by decide : 1 < 2) (le_max_left _ _),CommonPointCode.line C he hu⟩
  · exact ⟨2,lt_of_lt_of_le h (le_max_left _ _),CommonPointCode.plane C he hu⟩
