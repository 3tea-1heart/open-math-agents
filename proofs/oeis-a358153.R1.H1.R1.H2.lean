import OMAReductions.R_oeis_a358153_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Use a prime for each row parity (2 or 3) and each column parity (5 or 7).
The index is encoded by the exponent, so the construction works even if positions repeat. -/

open OMA.S_oeis_a358153

private def tile (p : ℤ × ℤ) : ℕ :=
  if p.1 % 2 = 0 then (if p.2 % 2 = 0 then 10 else 14)
  else (if p.2 % 2 = 0 then 15 else 21)

private theorem tile_gt (p : ℤ × ℤ) : 1 < tile p := by
  unfold tile
  split_ifs <;> decide

private theorem across {p q : ℤ × ℤ} (h : Orth p q) : 1 < (tile p).gcd (tile q) := by
  unfold Orth at h
  unfold tile
  split_ifs <;> first | decide | omega

private theorem diagonal {p q : ℤ × ℤ} (h : Diag p q) : (tile p).Coprime (tile q) := by
  unfold Diag at h
  unfold tile
  split_ifs <;> first | decide | omega

private def label (i : ℕ) := tile (pos i) ^ (i + 1)

private theorem recover {i j : ℕ} (he : label i = label j) : tile (pos i) = tile (pos j) := by
  have test (d : ℕ) (hd : d.Prime) : d ∣ tile (pos i) ↔ d ∣ tile (pos j) := by
    unfold label at he
    constructor
    · intro h
      apply hd.dvd_of_dvd_pow (n := j + 1)
      rw [← he]
      exact h.trans (dvd_pow_self _ (by omega))
    · intro h
      apply hd.dvd_of_dvd_pow (n := i + 1)
      rw [he]
      exact h.trans (dvd_pow_self _ (by omega))
  have h2 := test 2 (by decide)
  have h5 := test 5 (by decide)
  unfold tile at h2 h5 ⊢
  split_ifs at h2 h5 ⊢ <;>
    first | rfl | exact absurd h2 (by decide) | exact absurd h5 (by decide)

private theorem label_valid : Valid label := by
  have hp (i : ℕ) : 0 < label i := pow_pos (lt_trans zero_lt_one (tile_gt _)) _
  refine ⟨hp, ?_, ?_, ?_⟩
  · intro i j he
    have hb := recover he
    unfold label at he
    rw [← hb] at he
    exact Nat.succ.inj ((pow_right_strictMono₀ (tile_gt _)).injective he)
  · intro i j hij
    apply lt_of_lt_of_le (across hij)
    apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (hp i))
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (dvd_pow_self _ (by omega)))
      ((Nat.gcd_dvd_right _ _).trans (dvd_pow_self _ (by omega)))
  · intro i j hij
    exact ((diagonal hij).pow (i + 1) (j + 1)).gcd_eq_one

theorem OMA.solution : OMA.R_oeis_a358153_R1_H1_R1.H2 := by
  intro a h _ ha
  have hle : a 0 ≤ 10 := by
    rw [ha 0]
    exact Nat.sInf_le ⟨label, label_valid, by simp, by decide⟩
  omega
