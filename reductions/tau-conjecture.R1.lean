import OMAStatements.S_tau_conjecture

/-!
Reduction of `tau-conjecture` eliminating `sInf` and establishing the exponential degree bound:
- `H1`: (a) For every `f : ℤ[X]`, there exists a valid straight-line program of length exactly
  `tau f` computing `f` (every integer polynomial is computable, so the infimum defining `tau f`
  is attained); (b) every nonzero `f : ℤ[X]` has at most `2 ^ tau f` distinct integer roots.
- `H2`: the equivalent `sInf`-free formulation: there exists `C : ℕ` such that for every valid
  straight-line program `prog` computing a nonzero `f : ℤ[X]`, `f` has at most
  `(1 + prog.length) ^ C` distinct integer roots.
-/

namespace OMA.R_tau_conjecture_R1

open OMA.S_tau_conjecture Polynomial

def H1 : Prop :=
  (∀ f : ℤ[X], ∃ prog : List Instr, prog.length = tau f ∧ Computes prog f) ∧
  (∀ f : ℤ[X], f ≠ 0 → f.roots.toFinset.card ≤ 2 ^ tau f)

def H2 : Prop :=
  ∃ C : ℕ, ∀ (prog : List Instr) (f : ℤ[X]), f ≠ 0 → Computes prog f →
    f.roots.toFinset.card ≤ (1 + prog.length) ^ C

theorem main : H1 → H2 → type_of% @OMA.S_tau_conjecture.main := by
  rintro ⟨hattain, -⟩ ⟨C, h2⟩
  refine ⟨C, fun f hf => ?_⟩
  obtain ⟨prog, hlen, hcomp⟩ := hattain f
  rw [← hlen]
  exact h2 prog f hf hcomp

end OMA.R_tau_conjecture_R1
