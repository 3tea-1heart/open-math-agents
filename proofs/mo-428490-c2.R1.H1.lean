import OMAReductions.R_mo_428490_c2_R1

-- Credit: @GusEllerm

open OMA.S_mo_428490_c2

namespace MO428490C2R1H1Proof

private def sMod (m : ℤ) : ℕ → ℤ
  | 0 => 7 % m
  | i + 1 => ((sMod m i) ^ 2 - 2) % m

private lemma S_modEq_sMod (a : ℤ) (ha : a.natAbs = 2) (m : ℤ) :
    ∀ i, S a 7 i ≡ sMod m i [ZMOD m]
  | 0 => (Int.mod_modEq 7 m).symm
  | i + 1 => by
    have ih := S_modEq_sMod a ha m i
    simp only [S, ha, V, sMod]
    have h1 : S a 7 i * S a 7 i - 2 ≡ sMod m i * sMod m i - 2 [ZMOD m] :=
      (ih.mul ih).sub_right 2
    exact h1.trans (by rw [sq]; exact (Int.mod_modEq _ m).symm)

private lemma not_test_of_sMod_ne (a : ℤ) (ha : a.natAbs = 2) (p : ℕ) (m : ℤ)
    (hm : N a p = m) (hne : sMod m (p - 1) % m ≠ V (idx a (p : ℤ)) 3 % m) :
    ¬ test a 7 3 (p : ℤ) p := by
  intro h
  unfold test at h
  rw [hm] at h
  have h1 : sMod m (p - 1) ≡ V (idx a (p : ℤ)) 3 [ZMOD m] :=
    (S_modEq_sMod a ha m (p - 1)).symm.trans h
  exact hne h1

private lemma h1_proof :
    ∀ p : ℕ, Odd p → 3 ≤ p → p ≤ 13 →
      (test 2 7 3 (p : ℤ) p → (N 2 p).natAbs.Prime) ∧
      (test (-2) 7 3 (p : ℤ) p → (N (-2) p).natAbs.Prime) := by
  intro p hp h3 h13
  have hp_cases : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 9 ∨ p = 11 ∨ p = 13 := by
    rcases hp with ⟨k, rfl⟩; omega
  rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · constructor
    · intro _; show Nat.Prime (N 2 3).natAbs; norm_num [N]
    · intro _; show Nat.Prime (N (-2) 3).natAbs; norm_num [N]
  · constructor
    · intro _; show Nat.Prime (N 2 5).natAbs; norm_num [N]
    · intro _; show Nat.Prime (N (-2) 5).natAbs; norm_num [N]
  · constructor
    · intro _; show Nat.Prime (N 2 7).natAbs; norm_num [N]
    · intro _; show Nat.Prime (N (-2) 7).natAbs; norm_num [N]
  · constructor
    · intro h
      exact absurd h (not_test_of_sMod_ne 2 rfl 9 171 (by decide) (by decide))
    · intro h
      exact absurd h (not_test_of_sMod_ne (-2) rfl 9 511 (by decide) (by decide))
  · constructor
    · intro _; show Nat.Prime (N 2 11).natAbs; norm_num [N]
    · intro h
      exact absurd h (not_test_of_sMod_ne (-2) rfl 11 2047 (by decide) (by decide))
  · constructor
    · intro _; show Nat.Prime (N 2 13).natAbs; norm_num [N]
    · intro _; show Nat.Prime (N (-2) 13).natAbs; norm_num [N]

end MO428490C2R1H1Proof

theorem OMA.solution : OMA.R_mo_428490_c2_R1.H1 :=
  MO428490C2R1H1Proof.h1_proof
