import OMAReductions.R_mse_3897185_R1_H2_R1_H2_R1

-- Step mse-3897185.R1.H2.R1.H2.R1.H1
-- Credit: @Alex-Bouchet
-- Source: https://math.stackexchange.com/questions/3897185
-- Check all n = 7 + 6t, t < 50. The additional sieves are unnecessary.

namespace SnyderCheck

def binaryResidue (m k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ prev e =>
      let y := prev (e / 2)
      (y * y * 2 ^ (e % 2)) % m) k

lemma residue_spec (m k e : ℕ) (he : e < 2 ^ k) :
    binaryResidue m k e ≡ 2 ^ e [MOD m] := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by simp at he; omega
    subst e
    simp [binaryResidue, Nat.ModEq]
  | succ k ih =>
    rw [pow_succ] at he
    have h := ih (e / 2) (by omega)
    change ((binaryResidue m k (e / 2) * binaryResidue m k (e / 2) * 2 ^ (e % 2)) % m) ≡ 2 ^ e [MOD m]
    refine (Nat.mod_modEq _ _).trans ?_
    refine ((h.mul h).mul_right (2 ^ (e % 2))).trans ?_
    rw [← pow_add, ← pow_add, show e / 2 + e / 2 + e % 2 = e by omega] <;> exact Nat.ModEq.refl _

def failsTest (x : ℕ) : Prop :=
  x < 2 ^ 2500 ∧ binaryResidue x 2500 x % x ≠ 2 % x

instance (x : ℕ) : Decidable (failsTest x) := by
  unfold failsTest
  infer_instance

lemma composite {x : ℕ} (h : failsTest x) : ¬ x.Prime := by
  intro hp
  have : Fact x.Prime := ⟨hp⟩
  have hf : 2 ^ x ≡ 2 [MOD x] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow]
    exact ZMod.pow_card _
  exact h.2 ((residue_spec x 2500 x h.1).trans hf)

end SnyderCheck

open SnyderCheck

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mse_3897185_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi h6
  have cert : ∀ t : Fin 50, failsTest ((7 + 6 * t.val - 1) ^ (7 + 6 * t.val) + (7 + 6 * t.val)) := by
    decide +kernel
  let t : Fin 50 := ⟨(n - 7) / 6, by omega⟩
  have ht : 7 + 6 * t.val = n := by dsimp [t]; omega
  have c := cert t
  rw [ht] at c
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact composite c
