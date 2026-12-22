import OMAReductions.R_mo_291250_R1

/-!
# Nonemptiness and Proper-Domain Reduction for mo-291250.R1.H3

Whenever `SmoothDiffeomorphic M N` holds and `N` is not a translate `(· + a) '' M` of `M`, both
`M` and `N` are nonempty and they cannot both equal `Set.univ`.
-/

namespace OMA.R_mo_291250_R1_H3_R1

open OMA.S_mo_291250

/-- Non-translation smooth diffeomorphisms force `M.Nonempty`, `N.Nonempty`, and `¬ (M = univ ∧ N = univ)`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M N : Set (Space n)),
    (∀ a : Space n, N ≠ (fun x : Space n => x + a) '' M) →
    SmoothDiffeomorphic M N →
    M.Nonempty ∧ N.Nonempty ∧ ¬ (M = Set.univ ∧ N = Set.univ)

/-- Non-translation Nash diffeomorphism problem in dimensions `2 ≤ n` on nonempty domains. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M N : Set (Space n)),
    2 ≤ n → M.Nonempty → N.Nonempty → ¬ (M = Set.univ ∧ N = Set.univ) →
    IsOpen M → IsOpen N → IsSemialgebraic M → IsSemialgebraic N →
    (∀ a : Space n, N ≠ (fun x : Space n => x + a) '' M) →
    SmoothDiffeomorphic M N → NashDiffeomorphic M N

theorem main : H1 → H2 → OMA.R_mo_291250_R1.H3 := by
  intro h1 h2 n M N hn hM hN hsM hsN hnt hsm
  obtain ⟨hneM, hneN, hnotU⟩ := h1 n M N hnt hsm
  exact h2 n M N hn hneM hneN hnotU hM hN hsM hsN hnt hsm

end OMA.R_mo_291250_R1_H3_R1
