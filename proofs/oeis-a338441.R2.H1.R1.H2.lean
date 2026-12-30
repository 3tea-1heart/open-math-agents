import OMAReductions.R_oeis_a338441_R2_H1_R1
import Mathlib

-- Step oeis-a338441.R2.H1.R1.H2: hypothesis H2 of reduction oeis-a338441.R2.H1.R1
-- Credit: @yidakra
-- The step holds vacuously. Let P k be the k-th prime. The sequence P 0, P 0 * P 1, and then
-- P k * P (k + 1) * P (k + 2) is valid (squarefree, each prime divides exactly three consecutive
-- terms) and starts with 2. It is lexicographically below every f with 300 < f 0, so such an f
-- is not lexicographically minimal.

lemma OMA.validQ (P : ℕ → ℕ) (hp : ∀ k, (P k).Prime) (hinj : Function.Injective P)
    (t : ℕ → ℕ) (ht0 : t 0 = P 0) (ht1 : t 1 = P 0 * P 1)
    (ht2 : ∀ k, t (k + 2) = P k * P (k + 1) * P (k + 2)) :
    OMA.S_oeis_a338441.Valid t := by
  have pe : ∀ p q : ℕ, p.Prime → p ∣ P q → p = P q := fun p q hpp h =>
    (Nat.prime_dvd_prime_iff_eq hpp (hp q)).1 h
  have cop : ∀ a b : ℕ, a ≠ b → Nat.Coprime (P a) (P b) := fun a b hab =>
    (Nat.coprime_primes (hp a) (hp b)).2 (fun e => hab (hinj e))
  have sq : ∀ k, Squarefree (P k) := fun k => (Nat.prime_iff.1 (hp k)).squarefree
  have dvU : ∀ j i : ℕ, j ≤ i → i ≤ j + 2 → P j ∣ t i := by
    intro j i h1 h2
    by_cases c0 : i = 0
    · subst c0
      have hj : j = 0 := by omega
      subst hj
      rw [ht0]
    · by_cases c1 : i = 1
      · subst c1
        rw [ht1]
        have hj : j = 0 ∨ j = 1 := by omega
        rcases hj with rfl | rfl
        · exact Dvd.intro _ rfl
        · exact Dvd.intro_left _ rfl
      · obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
        rw [ht2]
        have hj : j = k ∨ j = k + 1 ∨ j = k + 2 := by omega
        rcases hj with rfl | rfl | rfl
        · exact (Dvd.intro _ rfl).mul_right _
        · exact (Dvd.intro_left _ rfl).mul_right _
        · exact Dvd.intro_left _ rfl
  have memU : ∀ p i : ℕ, p.Prime → p ∣ t i → ∃ j, p = P j ∧ j ≤ i ∧ i ≤ j + 2 := by
    intro p i hpp h
    by_cases c0 : i = 0
    · subst c0
      rw [ht0] at h
      exact ⟨0, pe _ _ hpp h, by omega, by omega⟩
    · by_cases c1 : i = 1
      · subst c1
        rw [ht1] at h
        rcases hpp.dvd_mul.1 h with h1 | h1
        · exact ⟨0, pe _ _ hpp h1, by omega, by omega⟩
        · exact ⟨1, pe _ _ hpp h1, by omega, by omega⟩
      · obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
        rw [ht2] at h
        rcases hpp.dvd_mul.1 h with h1 | h1
        · rcases hpp.dvd_mul.1 h1 with h2 | h2
          · exact ⟨k, pe _ _ hpp h2, by omega, by omega⟩
          · exact ⟨k + 1, pe _ _ hpp h2, by omega, by omega⟩
        · exact ⟨k + 2, pe _ _ hpp h1, by omega, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    have h1 : P i ∣ t j := by
      rw [← h]
      exact dvU i i (le_refl _) (by omega)
    have h2 : P j ∣ t i := by
      rw [h]
      exact dvU j j (le_refl _) (by omega)
    obtain ⟨a, ea, ha1, ha2⟩ := memU _ j (hp i) h1
    obtain ⟨b, eb, hb1, hb2⟩ := memU _ i (hp j) h2
    have := hinj ea
    have := hinj eb
    omega
  · intro i
    by_cases c0 : i = 0
    · subst c0
      rw [ht0]
      exact sq 0
    · by_cases c1 : i = 1
      · subst c1
        rw [ht1]
        exact (Nat.squarefree_mul (cop 0 1 (by omega))).2 ⟨sq 0, sq 1⟩
      · obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
        rw [ht2]
        exact (Nat.squarefree_mul (Nat.Coprime.mul_left (cop k (k + 2) (by omega)) (cop (k + 1) (k + 2) (by omega)))).2
          ⟨(Nat.squarefree_mul (cop k (k + 1) (by omega))).2 ⟨sq k, sq (k + 1)⟩, sq (k + 2)⟩
  · intro p hpp s hd hprev
    obtain ⟨j, rfl, hj1, hj2⟩ := memU p s hpp hd
    have hjs : j = s := by
      by_contra hne
      rcases hprev with h0 | h0
      · omega
      · exact h0 (dvU j (s - 1) (by omega) (by omega))
    subst hjs
    refine ⟨dvU j (j + 1) (by omega) (by omega), dvU j (j + 2) (by omega) (by omega), ?_⟩
    intro hdv
    obtain ⟨a, ea, ha1, ha2⟩ := memU _ (j + 3) (hp j) hdv
    have := hinj ea
    omega

lemma OMA.exQ : ∃ t : ℕ → ℕ, OMA.S_oeis_a338441.Valid t ∧ t 0 = 2 :=
  ⟨fun i => if i = 0 then Nat.nth Nat.Prime 0 else if i = 1 then Nat.nth Nat.Prime 0 * Nat.nth Nat.Prime 1
      else Nat.nth Nat.Prime (i - 2) * Nat.nth Nat.Prime (i - 1) * Nat.nth Nat.Prime i,
    OMA.validQ (Nat.nth Nat.Prime) Nat.prime_nth_prime (Nat.nth_injective Nat.infinite_setOfPred_prime) _ rfl rfl
      (fun k => by simp),
    by simp [Nat.nth_prime_zero_eq_two]⟩

theorem OMA.solution : OMA.R_oeis_a338441_R2_H1_R1.H2 := by
  intro f h hP
  intros
  exfalso
  obtain ⟨t, hv, h0⟩ := OMA.exQ
  exact hP.2 t hv ⟨0, fun j hj => absurd hj (Nat.not_lt_zero j), by
    show t 0 < f 0
    omega⟩
