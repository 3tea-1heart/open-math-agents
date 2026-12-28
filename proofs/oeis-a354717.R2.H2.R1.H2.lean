import OMAReductions.R_oeis_a354717_R2_H2_R1
import Mathlib

-- Step oeis-a354717.R2.H2.R1.H2: hypothesis H2 of reduction oeis-a354717.R2.H2.R1
-- Credit: @yidakra
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea75eb2cb000295ab468cf991cd73c6a5a9682c3/proofs/oeis-a354717.R2.H2.R1.H2.lean
-- Adapt the original witness by using 2*i+1 at multiples of four.
-- In each four-term window, only this odd term is coprime to all the others.

private def b (i : ℕ) := if i % 4 = 0 then 2 * i + 1 else 2 ^ (i + 1)

private lemma valid : OMA.S_oeis_a354717.Valid b := by
  have evenPow (i : ℕ) : 2 ∣ 2 ^ (i + 1) := dvd_pow_self 2 (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    have ei := evenPow i
    have ej := evenPow j
    unfold b at h
    split_ifs at h <;> try omega
    exact Nat.add_right_cancel (Nat.pow_right_injective (le_refl 2) h)
  · intro i
    unfold b
    split <;> positivity
  · intro n
    obtain ⟨i, hi⟩ : ∃ i : Fin 4, (n + i.val) % 4 = 0 := by
      refine ⟨⟨(4 - n % 4) % 4, by omega⟩, ?_⟩
      show (n + (4 - n % 4) % 4) % 4 = 0
      omega
    have other (j : Fin 4) (hj : j ≠ i) : (n + j.val) % 4 ≠ 0 := by
      have := Fin.val_ne_of_ne hj
      have := j.isLt
      have := i.isLt
      omega
    refine ⟨i, ?_, ?_⟩
    · intro j hj
      simp only [b, if_pos hi, if_neg (other j hj)]
      apply Nat.Coprime.pow_right
      apply Nat.Coprime.symm
      rw [Nat.prime_two.coprime_iff_not_dvd]
      omega
    · intro j k hj hk _
      simp only [b, if_neg (other j hj), if_neg (other k hk)]
      exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) (evenPow _) (evenPow _)

theorem OMA.solution : OMA.R_oeis_a354717_R2_H2_R1.H2 := by
  intro a h hP
  exfalso
  have hb : b 0 = 1 := by decide
  have hne : b ≠ a := fun e => by rw [← e] at h; omega
  obtain ⟨n, he, hl⟩ := hP.2 b valid hne
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  · have := he 0 hn
    omega
