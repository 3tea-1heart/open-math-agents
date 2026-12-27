import OMAReductions.R_mo_194281_R1_H2_R2_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! At each stage take the pointwise maximum of the prescribed function
and an eventual upper bound for the functions at all previous stages. -/

theorem OMA.solution : OMA.R_mo_194281_R1_H2_R2_H2_R1.H1 := by
  classical
  intro I inst wf h e
  choose bound hbound using h
  let F (a : I) (prev : ∀ b : I, b < a → ℕ → ℕ) (n : ℕ) :=
    max (e a n) (bound a (fun b => prev b.val b.property) n)
  let g : I → ℕ → ℕ := wellFounded_lt.fix (C := fun _ : I => ℕ → ℕ) F
  have eq (a : I) (n : ℕ) :
      g a n = max (e a n) (bound a (fun b => g b.val) n) := by
    exact congrFun (wellFounded_lt.fix_eq (C := fun _ : I => ℕ → ℕ) F a) n
  refine ⟨g, ?_, ?_⟩
  · intro a n
    rw [eq a n]
    exact le_max_left _ _
  · intro a b hab
    obtain ⟨N, hN⟩ := hbound b (fun j => g j.val) ⟨a, hab⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [eq b n]
    exact (hN n hn).trans (le_max_right _ _)
