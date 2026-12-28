import OMAReductions.R_OeisA103151_conjecture_R1_H1_R1_H2_R1

/-
For every odd composite m in [101, 401] not divisible by 3, there is an odd prime r <= 97
such that either 3*m - 2*r or (3*m - r)/2 is prime, so the hypothesis holds vacuously.
-/

private def noDivUpTo (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDivUpTo n (d + 1) fuel

private def isPrimeFast (n : ℕ) : Bool :=
  if n < 2 then false else noDivUpTo n 2 40

private lemma noDivUpTo_sound (n : ℕ) :
    ∀ fuel d, 2 ≤ d → n < (d + fuel) * (d + fuel) → noDivUpTo n d fuel = true →
      ∀ k, d ≤ k → k * k ≤ n → ¬ k ∣ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ hbound _ k hdk hksq
    have hdd : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
    simp only [Nat.add_zero] at hbound
    omega
  | succ fuel ih =>
    intro d hd hbound hres k hdk hksq
    rw [noDivUpTo] at hres
    by_cases hgt : d * d > n
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [hgt, ↓reduceIte] at hres
      by_cases hdvd : n % d = 0
      · simp [hdvd] at hres
      · simp only [beq_iff_eq, hdvd, ↓reduceIte] at hres
        rcases eq_or_lt_of_le hdk with rfl | hlt
        · exact fun h => hdvd (Nat.mod_eq_zero_of_dvd h)
        · have hbound' : n < (d + 1 + fuel) * (d + 1 + fuel) := by
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbound
          exact ih (d + 1) (by omega) hbound' hres k (by omega) hksq

private lemma isPrimeFast_sound (n : ℕ) (hn : n < 1764) (h : isPrimeFast n = true) : n.Prime := by
  unfold isPrimeFast at h
  by_cases hlt : n < 2
  · simp [hlt] at h
  · simp only [hlt, ↓reduceIte] at h
    have hge2 : 2 ≤ n := Nat.le_of_not_lt hlt
    rw [Nat.prime_def_lt']
    refine ⟨hge2, ?_⟩
    intro d hd2 hdn hd
    have hq : n / d ∣ n := Nat.div_dvd_of_dvd hd
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd
    have hqge2 : 2 ≤ n / d := by
      have hqpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by omega)
      by_contra hq1
      have : n / d = 1 := by omega
      rw [this, Nat.mul_one] at hmul
      omega
    by_cases hsq : d * d ≤ n
    · exact noDivUpTo_sound n 40 2 (by omega) (by omega) h d hd2 hsq hd
    · have hqsq : (n / d) * (n / d) ≤ n := by
        have hlt2 : n / d < d := by nlinarith
        nlinarith
      exact noDivUpTo_sound n 40 2 (by omega) (by omega) h (n / d) hqge2 hqsq hq

private def oddPrimes97 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private def allEliminated : Bool :=
  (List.range 151).all fun i =>
    let m := 101 + 2 * i
    if m % 3 == 0 || isPrimeFast m then true
    else oddPrimes97.any fun r =>
      isPrimeFast (3 * m - 2 * r) || isPrimeFast ((3 * m - r) / 2)

private lemma oddPrimes97_ok :
    oddPrimes97.all (fun r => decide (r ≤ 97 ∧ r ≠ 2) && isPrimeFast r) = true := by decide +kernel

private lemma allEliminated_true : allEliminated = true := by decide +kernel

theorem OMA.solution : OMA.R_OeisA103151_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro m hlo hhi hodd hnotp hnot3 hhyp
  have hm_eq : ∃ i < 151, m = 101 + 2 * i := ⟨(m - 101) / 2, by omega, by omega⟩
  rcases hm_eq with ⟨i, hi, rfl⟩
  have hcheck := List.all_eq_true.1 allEliminated_true i (List.mem_range.2 hi)
  dsimp only at hcheck
  have hmod3 : ((101 + 2 * i) % 3 == 0) = false :=
    beq_false_of_ne (fun h => hnot3 (Nat.dvd_of_mod_eq_zero h))
  have hnp : isPrimeFast (101 + 2 * i) = false := by
    cases hf : isPrimeFast (101 + 2 * i) with
    | false => rfl
    | true => exact False.elim (hnotp (isPrimeFast_sound _ (by omega) hf))
  rw [hmod3, hnp] at hcheck
  simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hcheck
  rcases List.any_eq_true.1 hcheck with ⟨r, hrmem, hhit⟩
  have hrok := List.all_eq_true.1 oddPrimes97_ok r hrmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrok
  rcases hrok with ⟨⟨hr97, hrne2⟩, hrp⟩
  have hrprime : r.Prime := isPrimeFast_sound r (by omega) hrp
  have hcontra := hhyp r hr97 hrprime hrne2
  rcases Bool.or_eq_true_iff.1 hhit with h1 | h2
  · exact False.elim (hcontra.1 (isPrimeFast_sound _ (by omega) h1))
  · exact False.elim (hcontra.2 (isPrimeFast_sound _ (by omega) h2))
