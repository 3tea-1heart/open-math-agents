import OMAReductions.R_wp_is_the_nim_sequence_of_grundy_s_game_eventually_periodic_R2

/-!
Use the sparse/common distinction described by Achim Flammenkamp at
https://wwwhomes.uni-bielefeld.de/achim/grundy.html .
The empirical rarity of sparse positions does not establish H1.
-/
namespace OMA.R_wp_is_the_nim_sequence_of_grundy_s_game_eventually_periodic_R2_H2_R1
open OMA.S_wp_is_the_nim_sequence_of_grundy_s_game_eventually_periodic (grundy)

/-- Sparse positions eventually disappear. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n ≥ K, Odd ((grundy n / 2).bits.count true)

/-- A single bit above the low bit cannot be the difference of two common values. -/
def H2 : Prop :=
  ∀ x y j : ℕ, Odd ((x / 2).bits.count true) → Odd ((y / 2).bits.count true) →
    x ^^^ y ≠ 2 ^ (j + 1)

theorem main : H1 → H2 → OMA.R_wp_is_the_nim_sequence_of_grundy_s_game_eventually_periodic_R2.H2 := by
  classical
  rintro ⟨K, tail⟩ parity
  refine ⟨2 ^ (K + 1) + 1, fun n => ?_⟩
  let value := fun a => grundy a ^^^ grundy (n - a)
  have missing : ∃ j : Fin (K + 1), ∀ a : ℕ, 0 < a ∧ 2 * a < n →
      2 ^ (j.val + 1) ≠ value a := by
    by_contra h
    have hit (j : Fin (K + 1)) : ∃ a : Fin K, 2 ^ (j.val + 1) = value a.val := by
      by_contra miss
      apply h
      refine ⟨j, fun a ha eq => ?_⟩
      by_cases small : a < K
      · exact miss ⟨⟨a, small⟩, eq⟩
      · exact parity (grundy a) (grundy (n-a)) j.val (tail a (by omega))
          (tail (n-a) (by omega)) eq.symm
    choose f hf using hit
    have inj : Function.Injective f := by
      intro i j hij
      have eq := hf i
      rw [hij, ← hf j] at eq
      exact Fin.ext (Nat.succ.inj (Nat.pow_right_injective (by decide : 2 ≤ 2) eq))
    have bad := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_fin] at bad
    omega
  obtain ⟨j, hj⟩ := missing
  rw [grundy.eq_def n]
  apply Nat.lt_succ_of_le
  refine le_trans (Nat.sInf_le (m := 2 ^ (j.val + 1)) ?_) ?_
  · exact hj
  · exact Nat.pow_le_pow_right (by decide) (by omega)

end OMA.R_wp_is_the_nim_sequence_of_grundy_s_game_eventually_periodic_R2_H2_R1
