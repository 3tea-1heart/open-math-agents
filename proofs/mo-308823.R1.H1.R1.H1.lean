import OMAReductions.R_mo_308823_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
For each sequence, form the set of sequences dominating it up to an
eventual additive constant. This set is unchanged under an eventual
perturbation of size less than one. Choose from the set itself, then
add a growing margin to absorb the constant.
-/

theorem OMA.solution : OMA.R_mo_308823_R1_H1_R1.H1 := by
  classical
  let S (y : ℕ → ℝ) : Set (ℕ → ℝ) :=
    {x | ∃ N : ℕ, ∀ i ≥ N, |y i| ≤ |x i| + N}
  let pick (s : Set (ℕ → ℝ)) := Classical.epsilon (fun x => x ∈ s)
  have mono (y z : ℕ → ℝ) (h : ∃ N, ∀ i ≥ N, |z i - y i| < 1) :
      S y ⊆ S z := by
    obtain ⟨N,hN⟩ := h
    rintro x ⟨M,hM⟩
    refine ⟨M+N+1, ?_⟩
    intro i hi
    have h1 := hN i (by omega)
    have h2 := hM i (by omega)
    have h3 := abs_sub_abs_le_abs_sub (z i) (y i)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) N]
  refine ⟨fun y i => |pick (S y) i| + (i:ℝ) + 1, ?_, ?_, ?_⟩
  · intro y i
    positivity
  · intro y
    have self : y ∈ S y := ⟨0, by simp⟩
    have h : pick (S y) ∈ S y := Classical.epsilon_spec (show ∃ x, x ∈ S y from ⟨y,self⟩)
    obtain ⟨N,hN⟩ := h
    refine ⟨N, fun i hi => ?_⟩
    have le : (N : ℝ) ≤ i := by exact_mod_cast hi
    linarith [hN i hi]
  · intro y z h
    have heq : S z = S y := by
      refine Set.Subset.antisymm (mono z y ?_) (mono y z h)
      obtain ⟨N,hN⟩ := h
      exact ⟨N, fun i hi => by rw [abs_sub_comm]; exact hN i hi⟩
    exact congrArg (fun s i => |pick s i| + (i:ℝ) + 1) heq
