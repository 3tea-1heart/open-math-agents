import OMAReductions.R_oeis_a354717_R1_H2_R2_H2_R1_H2_R1
import Mathlib

-- Step oeis-a354717.R1.H2.R2.H2.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a354717.R1.H2.R2.H2.R1.H2.R1
-- Credit: @yidakra
-- The step holds vacuously. The sequence b with b i = i / 2 + 1 at the indices divisible by 4 and
-- b i = 2 ^ (i + 1) at the other indices is valid and starts with 1. A lexicographically least
-- sequence a is then at most b at the first difference, so a 0 = 1 or a 0 < 1, against 300 < a 0.

def OMA.b (i : ℕ) : ℕ := if i % 4 = 0 then i / 2 + 1 else 2 ^ (i + 1)

lemma OMA.bO (i : ℕ) (h : i % 4 = 0) : OMA.b i = i / 2 + 1 := if_pos h

lemma OMA.bE (i : ℕ) (h : i % 4 ≠ 0) : OMA.b i = 2 ^ (i + 1) := if_neg h

lemma OMA.cop (i j : ℕ) (hi : i % 4 = 0) (hj : j % 4 ≠ 0) : Nat.Coprime (OMA.b i) (OMA.b j) := by
  rw [OMA.bO i hi, OMA.bE j hj]
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  rw [Nat.prime_two.coprime_iff_not_dvd]
  omega

lemma OMA.ncop (i j : ℕ) (hi : i % 4 ≠ 0) (hj : j % 4 ≠ 0) : ¬ Nat.Coprime (OMA.b i) (OMA.b j) := by
  rw [OMA.bE i hi, OMA.bE j hj]
  exact Nat.not_coprime_of_dvd_of_dvd (by norm_num : 1 < 2) (dvd_pow_self 2 (by omega)) (dvd_pow_self 2 (by omega))

lemma OMA.inj : Function.Injective OMA.b := by
  intro i j h
  by_cases hi : i % 4 = 0
  · by_cases hj : j % 4 = 0
    · rw [OMA.bO i hi, OMA.bO j hj] at h
      omega
    · rw [OMA.bO i hi, OMA.bE j hj] at h
      obtain ⟨c, hc⟩ : 2 ∣ 2 ^ (j + 1) := dvd_pow_self 2 (by omega)
      rw [hc] at h
      omega
  · by_cases hj : j % 4 = 0
    · rw [OMA.bE i hi, OMA.bO j hj] at h
      obtain ⟨c, hc⟩ : 2 ∣ 2 ^ (i + 1) := dvd_pow_self 2 (by omega)
      rw [hc] at h
      omega
    · rw [OMA.bE i hi, OMA.bE j hj] at h
      have := Nat.pow_right_injective (le_refl 2) h
      omega

lemma OMA.valid : OMA.S_oeis_a354717.Valid OMA.b := by
  refine ⟨OMA.inj, ?_, ?_⟩
  · intro n
    unfold OMA.b
    split_ifs <;> positivity
  · intro n
    obtain ⟨i, hi⟩ : ∃ i : Fin 4, (n + i.val) % 4 = 0 := by
      refine ⟨⟨(4 - n % 4) % 4, by omega⟩, ?_⟩
      show (n + (4 - n % 4) % 4) % 4 = 0
      omega
    refine ⟨i, fun j hj => OMA.cop _ _ hi ?_, fun j k hj hk hjk => OMA.ncop _ _ ?_ ?_⟩
    · have := Fin.val_ne_of_ne hj
      have := j.isLt
      have := i.isLt
      omega
    · have := Fin.val_ne_of_ne hj
      have := j.isLt
      have := i.isLt
      omega
    · have := Fin.val_ne_of_ne hk
      have := k.isLt
      have := i.isLt
      omega

theorem OMA.solution : OMA.R_oeis_a354717_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro a h hP
  intros
  exfalso
  have hb0 : OMA.b 0 = 1 := by decide
  have hne : OMA.b ≠ a := by
    intro e
    rw [← e] at h
    omega
  obtain ⟨n, hn1, hn2⟩ := hP.2 OMA.b OMA.valid hne
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    omega
  · have := hn1 0 h0
    omega
