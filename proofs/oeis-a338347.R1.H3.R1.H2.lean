import OMAReductions.R_oeis_a338347_R1_H3_R1
import Mathlib

-- Step oeis-a338347.R1.H3.R1.H2: hypothesis H2 of reduction oeis-a338347.R1.H3.R1
-- Credit: @yidakra
-- The step holds vacuously. Let P k be the k-th prime. The sequence t i = P (i / 3) ^ (i % 3 + 1)
-- (blocks P k, P k ^ 2, P k ^ 3) is valid and starts with 2. A lexicographically earliest
-- sequence s then has s 0 = 2 or s 0 < 2, against 300 < s 0.

lemma OMA.valid3 (P : ℕ → ℕ) (hp : ∀ k, (P k).Prime) (hinj : Function.Injective P)
    (t : ℕ → ℕ) (ht : ∀ i, t i = P (i / 3) ^ (i % 3 + 1)) : OMA.S_oeis_a338347.IsValid t := by
  have key : ∀ (p k e : ℕ), p.Prime → p ∣ P k ^ e → p = P k := fun p k e hpp hd =>
    (Nat.prime_dvd_prime_iff_eq hpp (hp k)).1 (hpp.dvd_of_dvd_pow hd)
  have ev : ∀ k r : ℕ, r < 3 → t (3 * k + r) = P k ^ (r + 1) := by
    intro k r hr
    rw [ht, show (3 * k + r) / 3 = k by omega, show (3 * k + r) % 3 = r by omega]
  refine ⟨fun i => by rw [ht]; exact pow_pos (hp _).pos _, ?_, ?_⟩
  · intro i j h
    rw [ht i, ht j] at h
    have hd : P (i / 3) ∣ P (j / 3) ^ (j % 3 + 1) := by
      rw [← h]
      exact dvd_pow_self _ (by omega)
    have hk : i / 3 = j / 3 := hinj (key _ _ _ (hp _) hd)
    rw [hk] at h
    have := Nat.pow_right_injective (hp (j / 3)).two_le h
    omega
  · intro p hpp i hd
    rw [ht i] at hd
    have e := key p (i / 3) _ hpp hd
    subst e
    refine ⟨3 * (i / 3), by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · have e0 := ev (i / 3) 0 (by omega)
      rw [Nat.add_zero] at e0
      rw [e0]
      exact dvd_pow_self _ (by omega)
    · rw [ev (i / 3) 1 (by omega)]
      exact dvd_pow_self _ (by omega)
    · rw [ev (i / 3) 2 (by omega)]
      exact dvd_pow_self _ (by omega)
    · by_cases h0 : i / 3 = 0
      · left
        omega
      · right
        intro hdv
        have e1 : 3 * (i / 3) - 1 = 3 * (i / 3 - 1) + 2 := by omega
        rw [e1, ev (i / 3 - 1) 2 (by omega)] at hdv
        have := hinj (key _ _ _ (hp _) hdv)
        omega
    · intro hdv
      have e1 : 3 * (i / 3) + 3 = 3 * (i / 3 + 1) + 0 := by omega
      rw [e1, ev (i / 3 + 1) 0 (by omega)] at hdv
      have := hinj (key _ _ _ (hp _) hdv)
      omega

lemma OMA.ex3 : ∃ t : ℕ → ℕ, OMA.S_oeis_a338347.IsValid t ∧ t 0 = 2 :=
  ⟨fun i => Nat.nth Nat.Prime (i / 3) ^ (i % 3 + 1),
    OMA.valid3 (Nat.nth Nat.Prime) Nat.prime_nth_prime (Nat.nth_injective Nat.infinite_setOfPred_prime) _ (fun _ => rfl),
    by simp [Nat.nth_prime_zero_eq_two]⟩

theorem OMA.solution : OMA.R_oeis_a338347_R1_H3_R1.H2 := by
  intro s h hP
  intros
  exfalso
  obtain ⟨t, hv, h0⟩ := OMA.ex3
  by_cases hne : t = s
  · subst hne
    omega
  · obtain ⟨i, hi1, hi2⟩ := hP.2 t hv hne
    rcases Nat.eq_zero_or_pos i with hz | hz
    · subst hz
      omega
    · have := hi1 0 hz
      omega
