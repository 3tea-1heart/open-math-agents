import OMAReductions.R_oeis_a397128_R3_H2_R1
import Mathlib

-- Step oeis-a397128.R3.H2.R1.H2: hypothesis H2 of reduction oeis-a397128.R3.H2.R1
-- Credit: @yidakra
-- The step holds vacuously. Let P k be the k-th prime. The sequence with the blocks
-- P(2k)^2 * P(2k+1), P(2k) * P(2k+1)^2 is valid and starts with 12. A lexicographically least
-- sequence a then has a 0 at most 12, against 300 < a 0.

lemma OMA.validB (P : ℕ → ℕ) (hp : ∀ k, (P k).Prime) (hinj : Function.Injective P)
    (t : ℕ → ℕ)
    (ht : ∀ i, t i = if i % 2 = 0 then P (2 * (i / 2)) * P (2 * (i / 2)) * P (2 * (i / 2) + 1)
      else P (2 * (i / 2)) * P (2 * (i / 2) + 1) * P (2 * (i / 2) + 1)) :
    OMA.S_oeis_a397128.Valid t := by
  have tev : ∀ k, t (2 * k) = P (2 * k) * P (2 * k) * P (2 * k + 1) := by
    intro k
    rw [ht, if_pos (by omega), show 2 * (2 * k / 2) = 2 * k by omega]
  have tod : ∀ k, t (2 * k + 1) = P (2 * k) * P (2 * k + 1) * P (2 * k + 1) := by
    intro k
    rw [ht, if_neg (by omega), show 2 * ((2 * k + 1) / 2) = 2 * k by omega]
  have pe : ∀ p q : ℕ, p.Prime → p ∣ P q → p = P q := fun p q hpp h =>
    (Nat.prime_dvd_prime_iff_eq hpp (hp q)).1 h
  have me : ∀ p k : ℕ, p.Prime → p ∣ t (2 * k) → p = P (2 * k) ∨ p = P (2 * k + 1) := by
    intro p k hpp h
    rw [tev] at h
    rcases hpp.dvd_mul.1 h with h1 | h1
    · rcases hpp.dvd_mul.1 h1 with h2 | h2
      · exact Or.inl (pe _ _ hpp h2)
      · exact Or.inl (pe _ _ hpp h2)
    · exact Or.inr (pe _ _ hpp h1)
  have mo : ∀ p k : ℕ, p.Prime → p ∣ t (2 * k + 1) → p = P (2 * k) ∨ p = P (2 * k + 1) := by
    intro p k hpp h
    rw [tod] at h
    rcases hpp.dvd_mul.1 h with h1 | h1
    · rcases hpp.dvd_mul.1 h1 with h2 | h2
      · exact Or.inl (pe _ _ hpp h2)
      · exact Or.inr (pe _ _ hpp h2)
    · exact Or.inr (pe _ _ hpp h1)
  have mm : ∀ p i : ℕ, p.Prime → p ∣ t i → p = P (2 * (i / 2)) ∨ p = P (2 * (i / 2) + 1) := by
    intro p i hpp h
    rcases Nat.mod_two_eq_zero_or_one i with h0 | h0
    · have e : i = 2 * (i / 2) := by omega
      rw [e] at h
      exact me p _ hpp h
    · have e : i = 2 * (i / 2) + 1 := by omega
      rw [e] at h
      exact mo p _ hpp h
  have due : ∀ k, P (2 * k) ∣ t (2 * k) := fun k => by
    rw [tev]
    exact Dvd.intro_left (P (2 * k) * P (2 * k + 1)) (by ring)
  have duo : ∀ k, P (2 * k) ∣ t (2 * k + 1) := fun k => by
    rw [tod]
    exact Dvd.intro_left (P (2 * k + 1) * P (2 * k + 1)) (by ring)
  have dve : ∀ k, P (2 * k + 1) ∣ t (2 * k) := fun k => by
    rw [tev]
    exact Dvd.intro_left (P (2 * k) * P (2 * k)) (by ring)
  have dvo : ∀ k, P (2 * k + 1) ∣ t (2 * k + 1) := fun k => by
    rw [tod]
    exact Dvd.intro_left (P (2 * k) * P (2 * k + 1)) (by ring)
  have ne : ∀ k, P (2 * k) ≠ P (2 * k + 1) := fun k h => by
    have := hinj h
    omega
  have hpos : ∀ k, 0 < P k := fun k => (hp k).pos
  have blk : ∀ i j, t i = t j → i / 2 = j / 2 := by
    intro i j h
    have hd : P (2 * (i / 2)) ∣ t j := by
      rw [← h]
      rcases Nat.mod_two_eq_zero_or_one i with h0 | h0
      · have e : i = 2 * (i / 2) := by omega
        rw [e, show 2 * (2 * (i / 2) / 2) = 2 * (i / 2) by omega]
        exact due _
      · have e : i = 2 * (i / 2) + 1 := by omega
        rw [e, show 2 * ((2 * (i / 2) + 1) / 2) = 2 * (i / 2) by omega]
        exact duo _
    rcases mm _ j (hp _) hd with h1 | h1
    · have := hinj h1
      omega
    · have := hinj h1
      omega
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    have hb := blk i j h
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;> rcases Nat.mod_two_eq_zero_or_one j with hj | hj
    · omega
    · exfalso
      have ei : t i = t (2 * (j / 2)) := congrArg t (by omega)
      have ej : t j = t (2 * (j / 2) + 1) := congrArg t (by omega)
      rw [ei, ej, tev, tod] at h
      have h' : P (2 * (j / 2)) * P (2 * (j / 2) + 1) * P (2 * (j / 2)) = P (2 * (j / 2)) * P (2 * (j / 2) + 1) * P (2 * (j / 2) + 1) := by linarith
      exact ne _ (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (hpos _) (hpos _)) h')
    · exfalso
      have ei : t i = t (2 * (j / 2) + 1) := congrArg t (by omega)
      have ej : t j = t (2 * (j / 2)) := congrArg t (by omega)
      rw [ei, ej, tev, tod] at h
      have h' : P (2 * (j / 2)) * P (2 * (j / 2) + 1) * P (2 * (j / 2)) = P (2 * (j / 2)) * P (2 * (j / 2) + 1) * P (2 * (j / 2) + 1) := by linarith
      exact ne _ (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (hpos _) (hpos _)) h')
    · omega
  · intro n
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h0
    · have e : n = 2 * (n / 2) := by omega
      rw [e, tev]
      refine ⟨Nat.mul_pos (Nat.mul_pos (hpos _) (hpos _)) (hpos _), ?_, ?_⟩
      · intro hsq
        have hu := hsq (P (2 * (n / 2))) (Dvd.intro _ rfl)
        exact (hp _).ne_one (Nat.isUnit_iff.1 hu)
      · intro hall
        have h2 := hall (P (2 * (n / 2) + 1)) (hp _) (Dvd.intro_left _ rfl)
        rw [pow_two] at h2
        have h3 : P (2 * (n / 2) + 1) ∣ P (2 * (n / 2)) * P (2 * (n / 2)) :=
          Nat.dvd_of_mul_dvd_mul_right (hpos _) h2
        rcases (hp _).dvd_mul.1 h3 with h4 | h4
        · exact ne _ (pe _ _ (hp _) h4).symm
        · exact ne _ (pe _ _ (hp _) h4).symm
    · have e : n = 2 * (n / 2) + 1 := by omega
      rw [e, tod]
      refine ⟨Nat.mul_pos (Nat.mul_pos (hpos _) (hpos _)) (hpos _), ?_, ?_⟩
      · intro hsq
        have hu := hsq (P (2 * (n / 2) + 1)) (Dvd.intro_left (P (2 * (n / 2))) (by ring))
        exact (hp _).ne_one (Nat.isUnit_iff.1 hu)
      · intro hall
        have h2 := hall (P (2 * (n / 2))) (hp _) (Dvd.intro (P (2 * (n / 2) + 1) * P (2 * (n / 2) + 1)) (by ring))
        rw [pow_two, show P (2 * (n / 2)) * P (2 * (n / 2) + 1) * P (2 * (n / 2) + 1) = P (2 * (n / 2)) * (P (2 * (n / 2) + 1) * P (2 * (n / 2) + 1)) by ring] at h2
        have h3 : P (2 * (n / 2)) ∣ P (2 * (n / 2) + 1) * P (2 * (n / 2) + 1) :=
          Nat.dvd_of_mul_dvd_mul_left (hpos _) h2
        rcases (hp _).dvd_mul.1 h3 with h4 | h4
        · exact ne _ (pe _ _ (hp _) h4)
        · exact ne _ (pe _ _ (hp _) h4)
  · intro p hpp n hd hprev
    have hm := mm p n hpp hd
    have hev : n % 2 = 0 := by
      by_contra hodd
      rcases hprev with h0 | h0
      · omega
      · apply h0
        have e : n - 1 = 2 * (n / 2) := by omega
        rw [e]
        rcases hm with h1 | h1
        · rw [h1]
          exact due _
        · rw [h1]
          exact dve _
    constructor
    · have e : n + 1 = 2 * (n / 2) + 1 := by omega
      rw [e]
      rcases hm with h1 | h1
      · rw [h1]
        exact duo _
      · rw [h1]
        exact dvo _
    · intro hdv
      have e : n + 2 = 2 * (n / 2 + 1) := by omega
      rw [e] at hdv
      rcases me p _ hpp hdv with h2 | h2 <;> rcases hm with h1 | h1
      · have := hinj (h1.symm.trans h2)
        omega
      · have := hinj (h1.symm.trans h2)
        omega
      · have := hinj (h1.symm.trans h2)
        omega
      · have := hinj (h1.symm.trans h2)
        omega

lemma OMA.exB : ∃ t : ℕ → ℕ, OMA.S_oeis_a397128.Valid t ∧ t 0 ≤ 12 :=
  ⟨fun i => if i % 2 = 0 then Nat.nth Nat.Prime (2 * (i / 2)) * Nat.nth Nat.Prime (2 * (i / 2)) * Nat.nth Nat.Prime (2 * (i / 2) + 1)
      else Nat.nth Nat.Prime (2 * (i / 2)) * Nat.nth Nat.Prime (2 * (i / 2) + 1) * Nat.nth Nat.Prime (2 * (i / 2) + 1),
    OMA.validB (Nat.nth Nat.Prime) Nat.prime_nth_prime (Nat.nth_injective Nat.infinite_setOfPred_prime) _ (fun _ => rfl),
    by simp [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]⟩

theorem OMA.solution : OMA.R_oeis_a397128_R3_H2_R1.H2 := by
  intro a h hP
  intros
  exfalso
  obtain ⟨t, hv, h0⟩ := OMA.exB
  rcases hP.2 t hv with e | ⟨i, hi1, hi2⟩
  · subst e
    omega
  · rcases Nat.eq_zero_or_pos i with hz | hz
    · subst hz
      omega
    · have := hi1 0 hz
      omega
