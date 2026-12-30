import OMAReductions.R_oeis_a338347_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The comparison sequence is 1, followed by p, p², p³ for each successive prime p. -/

open OMA.S_oeis_a338347

private noncomputable def blocks (i : ℕ) : ℕ :=
  (Nat.nth Nat.Prime ((i - 1) / 3)) ^ (if i = 0 then 0 else (i - 1) % 3 + 1)

private theorem block_dvd {p : ℕ} (hp : p.Prime) (i : ℕ) :
    p ∣ blocks i ↔ 0 < i ∧ p = Nat.nth Nat.Prime ((i - 1) / 3) := by
  by_cases hi : i = 0
  · simp [hi, blocks, hp.not_dvd_one]
  rw [blocks, if_neg hi]
  constructor
  · intro h
    exact ⟨Nat.pos_of_ne_zero hi,
      (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_nth_prime _)).mp (hp.dvd_of_dvd_pow h)⟩
  · rintro ⟨_, rfl⟩
    exact dvd_pow_self _ (by omega)

private theorem blocks_inj : Function.Injective blocks := by
  have same (i j : ℕ) (hi : 0 < i) (he : blocks i = blocks j) : i = j := by
    have hp := Nat.prime_nth_prime ((i - 1) / 3)
    have hd := (block_dvd hp i).mpr ⟨hi, rfl⟩
    rw [he] at hd
    obtain ⟨hj, hq⟩ := (block_dvd hp j).mp hd
    have hdiv := Nat.nth_injective (p := Nat.Prime) Nat.infinite_setOfPred_prime hq
    unfold blocks at he
    rw [if_neg hi.ne', if_neg hj.ne', ← hq] at he
    have hmod := (pow_right_strictMono₀ hp.one_lt).injective he
    omega
  intro i j he
  by_cases hi : 0 < i
  · exact same i j hi he
  by_cases hj : 0 < j
  · exact (same j i hj he.symm).symm
  omega

private theorem blocks_valid : IsValid blocks := by
  refine ⟨fun i => pow_pos (Nat.prime_nth_prime _).pos _, blocks_inj, ?_⟩
  intro p hp i hi
  obtain ⟨hi', he⟩ := (block_dvd hp i).mp hi
  have run (j : ℕ) : p ∣ blocks j ↔ 0 < j ∧ (i - 1) / 3 = (j - 1) / 3 := by
    rw [block_dvd hp, he, (Nat.nth_injective (p := Nat.Prime) Nat.infinite_setOfPred_prime).eq_iff]
  refine ⟨3 * ((i - 1) / 3) + 1, by omega, by omega, ?_, ?_, ?_, Or.inr ?_, ?_⟩ <;>
    rw [run] <;> omega

private theorem initial_one {s : ℕ → ℕ} (hs : IsLexEarliest s) : s 0 = 1 := by
  have hs0 := hs.1.1 0
  have hb : blocks 0 = 1 := by simp [blocks]
  by_contra hn
  have hne : blocks ≠ s := fun h => hn (h ▸ hb)
  obtain ⟨i, hprefix, hlt⟩ := hs.2 blocks blocks_valid hne
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · omega
  · exact hn ((hprefix 0 hi).symm.trans hb)

theorem OMA.solution : OMA.R_oeis_a338347_R1_H2_R1.H2 := by
  intro s h hs
  rw [initial_one hs] at h
  omega
