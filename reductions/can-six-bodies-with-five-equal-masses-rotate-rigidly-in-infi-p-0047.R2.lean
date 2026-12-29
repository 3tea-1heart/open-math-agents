import OMAStatements.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
import Mathlib

-- Reduction can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R2
-- Credit: @TheBeems
-- Keep the sixth body fixed. The ten unit-unit pairs and the five
-- unit-sixth pairs each require only one scalar elimination polynomial.
namespace OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R2
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047

private theorem mass_invariant (μ : ℝ) (e : Equiv.Perm (Fin 6)) (he : e 5 = 5) :
    ∀ i, mass μ (e i) = mass μ i := by
  intro i
  by_cases hi : i = 5
  · rw [hi, he]
  have hne : e i ≠ 5 := fun h => hi (e.injective (h.trans he.symm))
  have h1 : i.val < 5 := by omega
  have h2 : (e i).val < 5 := by omega
  simp [mass, h1, h2]

private theorem move_pair (i j : Fin 6) (h : i < j) :
    ∃ e : Equiv.Perm (Fin 6), e 5 = 5 ∧ e 0 = i ∧
      (if j = 5 then e 5 = j else e 1 = j) := by
  let b : Fin 6 := if j = 5 then 5 else 1
  refine ⟨(Equiv.swap b j).trans (Equiv.swap 0 i), ?_⟩
  have hi : (5 : Fin 6) ≠ i := by omega
  have hz : j ≠ 0 := by omega
  have hj : j ≠ i := ne_of_gt h
  by_cases he : j = 5
  · subst j
    simp [b, Equiv.swap_apply_def, hi]
  · have hh : (5 : Fin 6) ≠ j := Ne.symm he
    have h0 : (0 : Fin 6) ≠ j := Ne.symm hz
    simp [b, he, Equiv.swap_apply_def, hi, hh, h0, hz, hj]

private theorem relabel {μ : ℝ} {q : Fin 6 → Vec2} (hq : IsCentralConfig μ q)
    (e : Equiv.Perm (Fin 6)) (hm : ∀ i, mass μ (e i) = mass μ i) :
    IsCentralConfig μ (q ∘ e) := by
  unfold IsCentralConfig at hq ⊢
  rcases hq with ⟨hinj, hcenter, hinertia, ω, hω, hforce⟩
  refine ⟨hinj.comp e.injective, ?_, ?_, ω, hω, ?_⟩
  · simpa only [Function.comp_apply, hm] using
      (Equiv.sum_comp e (fun i => mass μ i • q i)).trans hcenter
  · simpa only [Function.comp_apply, hm] using
      (Equiv.sum_comp e (fun i => mass μ i * ‖q i‖ ^ 2)).trans hinertia
  · intro i
    have hsum :
        (∑ j ∈ Finset.univ.erase i,
          (mass μ j / ‖q (e j) - q (e i)‖ ^ 3) • (q (e j) - q (e i))) =
        ∑ j ∈ Finset.univ.erase (e i),
          (mass μ j / ‖q j - q (e i)‖ ^ 3) • (q j - q (e i)) := by
      refine Finset.sum_equiv e ?_ ?_
      · intro j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h he => h (e.injective he), fun h he => h (congrArg e he)⟩
      · intro j _
        simp only [hm]
    simpa only [Function.comp_apply] using hsum.trans (hforce (e i))

def H1 : Prop :=
  ∀ μ : ℝ, 0 < μ → ∃ P : Polynomial ℝ, P ≠ 0 ∧
    ∀ q : Fin 6 → Vec2, IsCentralConfig μ q → P.eval (‖q 0 - q 1‖ ^ 2) = 0

def H2 : Prop :=
  ∀ μ : ℝ, 0 < μ → ∃ Q : Polynomial ℝ, Q ≠ 0 ∧
    ∀ q : Fin 6 → Vec2, IsCentralConfig μ q → Q.eval (‖q 0 - q 5‖ ^ 2) = 0

theorem main : H1 → H2 → type_of% @OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047.main := by
  classical
  intro units sixth μ hμ
  obtain ⟨P,hP,hp⟩ := units μ hμ
  obtain ⟨Q,hQ,hq⟩ := sixth μ hμ
  let S := P.roots.toFinset ∪ Q.roots.toFinset
  have entry : ∀ d ∈ distanceSet μ, ∀ p : PairIdx, d p ∈ S := by
    rintro d ⟨q, hc, rfl⟩ ⟨⟨i,j⟩,hij⟩
    change ‖q i - q j‖ ^ 2 ∈ S
    obtain ⟨e,he,h0,hb⟩ := move_pair i j hij
    have hr := relabel hc e (mass_invariant μ e he)
    apply Finset.mem_union.mpr
    by_cases hj : j = 5
    · right
      rw [if_pos hj] at hb
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots hQ).mpr
      change Q.eval (‖q i - q j‖ ^ 2) = 0
      simpa only [Function.comp_apply, h0, hb] using hq _ hr
    · left
      rw [if_neg hj] at hb
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots hP).mpr
      change P.eval (‖q i - q j‖ ^ 2) = 0
      simpa only [Function.comp_apply, h0, hb] using hp _ hr
  refine (Set.finite_range (fun f : PairIdx → ↥S => fun p => (f p : ℝ))).subset ?_
  intro d hd
  exact ⟨fun p => ⟨d p, entry d hd p⟩, rfl⟩

end OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R2
