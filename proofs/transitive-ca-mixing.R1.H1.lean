import OMAReductions.R_transitive_ca_mixing_R1
import Mathlib

-- Credit: @yi908478-oss
-- Source: https://arxiv.org/abs/2605.22762
/-!
This is the known weak-mixing implication for a uniform automaton, as
recalled in Kamilya, Kari and Paturi, arXiv:2605.22762, p. 4.
Place the two requested windows side by side. A transitive hit for the
larger window realizes both requests, since iteration respects translation.
-/

namespace PairedWindows
open OMA.S_transitive_ca_mixing

private theorem shift_iter (A : CA) (x : Int → Fin A.k) (d : Int) (t : Nat) (i : Int) :
    A.iter t (fun z => x (z+d)) i = A.iter t x (i+d) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [CA.iter, CA.step]
    apply congrArg A.f
    funext j
    rw [ih, show i - (A.r : Int) + (j.val : Int) + d = i+d - A.r + j.val by omega]

theorem two : OMA.R_transitive_ca_mixing_R1.H1 := by
  intro A _ _ trans m u₁ v₁ u₂ v₂
  let d : Int := 2 * (m : Int) + 1
  let pack (u v : Int → Fin A.k) (i : Int) :=
    if i ≤ (m : Int) then u i else v (i - d)
  have unpack (u v y : Int → Fin A.k)
      (h : ∀ i : Int, i.natAbs ≤ 3*m+1 → y i = pack u v i) :
      (∀ i : Int, i.natAbs ≤ m → y i = u i) ∧
      (∀ i : Int, i.natAbs ≤ m → y (i+d) = v i) := by
    constructor
    · intro i hi
      rw [h i (by omega)]
      exact if_pos (by omega)
    · intro i hi
      have low : ¬ i+d ≤ (m : Int) := by unfold d; omega
      rw [h (i+d) (by unfold d; omega)]
      dsimp only [pack]
      rw [if_neg low, add_sub_cancel_right]
  obtain ⟨x, t, ht, hu, hv⟩ := trans (3*m+1) (pack u₁ u₂) (pack v₁ v₂)
  obtain ⟨hu₁, hu₂⟩ := unpack u₁ u₂ x hu
  obtain ⟨hv₁, hv₂⟩ := unpack v₁ v₂ (A.iter t x) hv
  refine ⟨t, ht, ⟨x, hu₁, hv₁⟩, (fun z => x (z+d)), hu₂, ?_⟩
  intro i hi
  rw [shift_iter, hv₂ i hi]

end PairedWindows

theorem OMA.solution : OMA.R_transitive_ca_mixing_R1.H1 := PairedWindows.two
