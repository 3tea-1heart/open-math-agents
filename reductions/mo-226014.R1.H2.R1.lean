import OMAReductions.R_mo_226014_R1

/-!
Split H2 at s.re = 0.
-/

namespace OMA.R_mo_226014_R1_H2_R1

open Complex OMA.S_mo_226014
open Filter
open scoped Topology
open Complex Filter OMA.S_mo_226014
open scoped Topology
open Complex Filter OMA.S_mo_226014
open scoped Topology

def H1 : Prop :=
  ∀ s : ℂ, s.re ≤ 0 → 1 / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0

def H2 : Prop :=
  ∀ s : ℂ, 0 < s.re → 1 / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0

theorem main : H1 → H2 → OMA.R_mo_226014_R1.H2 := by
  intro h1 h2 s
  rcases le_or_gt s.re 0 with hle | hgt
  · exact h1 s hle
  · exact h2 s hgt

end OMA.R_mo_226014_R1_H2_R1
