import OMAReductions.R_oeis_a030700_R2_H2_R1_H2_R1
import Mathlib

-- Step oeis-a030700.R2.H2.R1.H2.R1.H1
-- Credit: @SultanovIlnur
-- For 30000 < n ≤ 100000 the lowest 200 decimal digits of 3^n already contain a zero (the
-- latest first zero is at position 138). The kernel walks r = 3^n mod 10^200 in 35 chunks of
-- 2000 exponents and scans its digits; 200 ≤ n / 3 gives the index bound.

namespace OMA.AuxA030700

def M : ℕ := 10 ^ 200

def zd : ℕ → ℕ → Bool
  | _, 0 => false
  | r, f + 1 => r % 10 == 0 || zd (r / 10) f

def chk : ℕ → ℕ → Bool
  | _, 0 => true
  | r, c + 1 =>
    match zd r 200 with
    | true => chk (3 * r % M) c
    | false => false

theorem all_chunks : ∀ K < 35, chk (3 ^ (30001 + 2000 * K) % M) 2000 = true := by
  decide +kernel

theorem zd_sound : ∀ f r, zd r f = true → ∃ j < f, r / 10 ^ j % 10 = 0 := by
  intro f
  induction f with
  | zero => intro r h; simp [zd] at h
  | succ f ih =>
    intro r h
    simp only [zd, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, by omega, by simpa using h⟩
    · obtain ⟨j, hj, hj'⟩ := ih (r / 10) h
      refine ⟨j + 1, by omega, ?_⟩
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact hj'

theorem chk_sound : ∀ c r, r < M → chk r c = true → ∀ k < c, zd (3 ^ k * r % M) 200 = true := by
  intro c
  induction c with
  | zero => intro r _ _ k hk; omega
  | succ c ih =>
    intro r hr h k hk
    simp only [chk] at h
    split at h
    · rename_i hz
      rcases k with _ | k
      · rw [pow_zero, one_mul, Nat.mod_eq_of_lt hr]
        exact hz
      · have hM : 0 < M := by unfold M; positivity
        have := ih (3 * r % M) (Nat.mod_lt _ hM) h k (by omega)
        rw [Nat.mul_mod_mod] at this
        rw [show 3 ^ (k + 1) * r = 3 ^ k * (3 * r) by ring]
        exact this
    · exact absurd h (by simp)

end OMA.AuxA030700

open OMA.AuxA030700 in
theorem OMA.solution : OMA.R_oeis_a030700_R2_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  have hM : 0 < M := by unfold M; positivity
  have hK : (n - 30001) / 2000 < 35 := by omega
  have hk : (n - 30001) % 2000 < 2000 := Nat.mod_lt _ (by norm_num)
  have h1 := chk_sound 2000 _ (Nat.mod_lt _ hM) (all_chunks _ hK) _ hk
  rw [Nat.mul_mod_mod, ← pow_add,
    show (n - 30001) % 2000 + (30001 + 2000 * ((n - 30001) / 2000)) = n by omega] at h1
  obtain ⟨j, hj, hj'⟩ := zd_sound 200 _ h1
  refine ⟨⟨j, by omega⟩, ?_⟩
  show 3 ^ n / 10 ^ j % 10 = 0
  have hdvd : 10 ^ j * 10 ∣ M := by
    unfold M
    rw [← pow_succ]
    exact pow_dvd_pow 10 (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mul_right_div_self]
  exact hj'
