import OMAReductions.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
The action on the cosets of a Sylow 2-subgroup would give a transitive
action of a perfect group on three points. Its image must be trivial
because the symmetric group on those points has squarefree order.
-/

open Subgroup

theorem OMA.solution : OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro G _ _ hG r hcard
  let P : Sylow 2 G := Classical.arbitrary _
  have hp : Nat.card (P : Subgroup G) = 2 ^ r := by
    rw [P.card_eq_multiplicity, hcard, Nat.factorization_mul (by positivity) (by decide),
      Nat.factorization_pow, Nat.prime_two.factorization, Nat.prime_three.factorization]
    simp
  have hq : Nat.card (G ⧸ (P : Subgroup G)) = 3 := by
    rw [← index_eq_card]
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ r)
    exact (congrArg (· * (P : Subgroup G).index) hp.symm).trans
      ((card_mul_index _).trans hcard)
  let X := G ⧸ (P : Subgroup G)
  have : IsZGroup (Equiv.Perm X) := IsZGroup.of_squarefree (by
    rw [Nat.card_perm, show Nat.card X = 3 from hq]
    exact (by decide +kernel : Squarefree (6 : ℕ)))
  let f := MulAction.toPermHom G X
  have htriv : (⊤ : Subgroup G).map f = ⊥ := by
    by_contra hn
    have hlt := Group.IsSolvable.commutator_lt_of_ne_bot hn
    rw [← map_commutator, show ⁅(⊤ : Subgroup G), ⊤⁆ = ⊤ from hG] at hlt
    exact (lt_irrefl _ hlt)
  have hs : Subsingleton X := by
    constructor
    intro x y
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
    have hfg : f g = 1 := by
      apply mem_bot.mp
      rw [← htriv]
      exact ⟨g, mem_top _, rfl⟩
    change f g x = y at hg
    rw [hfg] at hg
    exact hg
  have h1 : Nat.card X = 1 := Nat.card_eq_one_iff_unique.mpr ⟨hs, inferInstance⟩
  exact (by decide : (3 : ℕ) ≠ 1) (hq.symm.trans h1)
