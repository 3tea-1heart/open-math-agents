import OMAReductions.R_oeis_a338566_c2_R1

/-!
# Verification of OEIS-A338566-C2 for primes `p <= 200` (`R1.H2`)

Checks every prime `p <= 200` directly via exact `nextPrime` witnesses.
-/

open OMA.S_oeis_a338566_c2 OMA.R_oeis_a338566_c2_R1

private lemma nextPrime_eq (p q : ℕ) (hgt : p < q) (hq : q.Prime)
    (hmin : ∀ t : ℕ, p < t → t < q → ¬ t.Prime) : nextPrime p = q := by
  unfold nextPrime
  have hmem : q ∈ {r : ℕ | p < r ∧ r.Prime} := ⟨hgt, hq⟩
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · have hsp : p < sInf {r : ℕ | p < r ∧ r.Prime} ∧
        (sInf {r : ℕ | p < r ∧ r.Prime}).Prime := Nat.sInf_mem ⟨q, hmem⟩
    by_contra hlt
    exact hmin _ hsp.1 (by omega) hsp.2

private lemma classify_primes_200 (p : ℕ) (hp : p.Prime) (hle : p ≤ 200) :
    p ∈ ({5, 11, 19, 29, 43, 47} : Finset ℕ) ∨ p ∈ ({2, 3, 7, 13, 17, 23, 31, 37, 41, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  by_cases hk : p ∈ ({5, 11, 19, 29, 43, 47} : Finset ℕ)
  · exact Or.inl hk
  by_cases hb : p ∈ ({2, 3, 7, 13, 17, 23, 31, 37, 41, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199} : Finset ℕ)
  · exact Or.inr hb
  exfalso
  interval_cases p <;> (first | exact hk (by decide) | exact hb (by decide) | (norm_num at hp))

theorem OMA.solution : OMA.R_oeis_a338566_c2_R1.H2 := by
  intro p hp hle hmp
  rcases classify_primes_200 p hp hle with hmem | hbad
  · exact hmem
  · exfalso
    fin_cases hbad
    · have hq : nextPrime 2 = 3 := nextPrime_eq 2 3 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 3 = 5 := nextPrime_eq 3 5 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((2 * 3) % 5)) hmp
    · have hq : nextPrime 3 = 5 := nextPrime_eq 3 5 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 5 = 7 := nextPrime_eq 5 7 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((3 * 5) % 7)) hmp
    · have hq : nextPrime 7 = 11 := nextPrime_eq 7 11 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 11 = 13 := nextPrime_eq 11 13 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((7 * 11) % 13)) hmp
    · have hq : nextPrime 13 = 17 := nextPrime_eq 13 17 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 17 = 19 := nextPrime_eq 17 19 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((13 * 17) % 19)) hmp
    · have hq : nextPrime 17 = 19 := nextPrime_eq 17 19 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 19 = 23 := nextPrime_eq 19 23 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((17 * 19) % 23)) hmp
    · have hq : nextPrime 23 = 29 := nextPrime_eq 23 29 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 29 = 31 := nextPrime_eq 29 31 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((23 * 29) % 31)) hmp
    · have hq : nextPrime 31 = 37 := nextPrime_eq 31 37 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 37 = 41 := nextPrime_eq 37 41 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((31 * 37) % 41)) hmp
    · have hq : nextPrime 37 = 41 := nextPrime_eq 37 41 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 41 = 43 := nextPrime_eq 41 43 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((37 * 41) % 43)) hmp
    · have hq : nextPrime 41 = 43 := nextPrime_eq 41 43 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 43 = 47 := nextPrime_eq 43 47 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((41 * 43) % 47)) hmp
    · have hq : nextPrime 53 = 59 := nextPrime_eq 53 59 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 59 = 61 := nextPrime_eq 59 61 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((53 * 59) % 61)) hmp
    · have hq : nextPrime 59 = 61 := nextPrime_eq 59 61 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 61 = 67 := nextPrime_eq 61 67 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((59 * 61) % 67)) hmp
    · have hq : nextPrime 61 = 67 := nextPrime_eq 61 67 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 67 = 71 := nextPrime_eq 67 71 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((61 * 67) % 71)) hmp
    · have hq : nextPrime 67 = 71 := nextPrime_eq 67 71 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 71 = 73 := nextPrime_eq 71 73 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((67 * 71) % 73)) hmp
    · have hq : nextPrime 71 = 73 := nextPrime_eq 71 73 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 73 = 79 := nextPrime_eq 73 79 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((71 * 73) % 79)) hmp
    · have hq : nextPrime 73 = 79 := nextPrime_eq 73 79 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 79 = 83 := nextPrime_eq 79 83 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((73 * 79) % 83)) hmp
    · have hq : nextPrime 79 = 83 := nextPrime_eq 79 83 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 83 = 89 := nextPrime_eq 83 89 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((79 * 83) % 89)) hmp
    · have hq : nextPrime 83 = 89 := nextPrime_eq 83 89 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 89 = 97 := nextPrime_eq 89 97 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((83 * 89) % 97)) hmp
    · have hq : nextPrime 89 = 97 := nextPrime_eq 89 97 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 97 = 101 := nextPrime_eq 97 101 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((89 * 97) % 101)) hmp
    · have hq : nextPrime 97 = 101 := nextPrime_eq 97 101 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 101 = 103 := nextPrime_eq 101 103 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((97 * 101) % 103)) hmp
    · have hq : nextPrime 101 = 103 := nextPrime_eq 101 103 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 103 = 107 := nextPrime_eq 103 107 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((101 * 103) % 107)) hmp
    · have hq : nextPrime 103 = 107 := nextPrime_eq 103 107 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 107 = 109 := nextPrime_eq 107 109 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((103 * 107) % 109)) hmp
    · have hq : nextPrime 107 = 109 := nextPrime_eq 107 109 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 109 = 113 := nextPrime_eq 109 113 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((107 * 109) % 113)) hmp
    · have hq : nextPrime 109 = 113 := nextPrime_eq 109 113 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 113 = 127 := nextPrime_eq 113 127 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((109 * 113) % 127)) hmp
    · have hq : nextPrime 113 = 127 := nextPrime_eq 113 127 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 127 = 131 := nextPrime_eq 127 131 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((113 * 127) % 131)) hmp
    · have hq : nextPrime 127 = 131 := nextPrime_eq 127 131 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 131 = 137 := nextPrime_eq 131 137 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((127 * 131) % 137)) hmp
    · have hq : nextPrime 131 = 137 := nextPrime_eq 131 137 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 137 = 139 := nextPrime_eq 137 139 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((131 * 137) % 139)) hmp
    · have hq : nextPrime 137 = 139 := nextPrime_eq 137 139 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 139 = 149 := nextPrime_eq 139 149 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((137 * 139) % 149)) hmp
    · have hq : nextPrime 139 = 149 := nextPrime_eq 139 149 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 149 = 151 := nextPrime_eq 149 151 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((139 * 149) % 151)) hmp
    · have hq : nextPrime 149 = 151 := nextPrime_eq 149 151 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 151 = 157 := nextPrime_eq 151 157 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((149 * 151) % 157)) hmp
    · have hq : nextPrime 151 = 157 := nextPrime_eq 151 157 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 157 = 163 := nextPrime_eq 157 163 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((151 * 157) % 163)) hmp
    · have hq : nextPrime 157 = 163 := nextPrime_eq 157 163 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 163 = 167 := nextPrime_eq 163 167 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((157 * 163) % 167)) hmp
    · have hq : nextPrime 163 = 167 := nextPrime_eq 163 167 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 167 = 173 := nextPrime_eq 167 173 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((163 * 167) % 173)) hmp
    · have hq : nextPrime 167 = 173 := nextPrime_eq 167 173 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 173 = 179 := nextPrime_eq 173 179 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((167 * 173) % 179)) hmp
    · have hq : nextPrime 173 = 179 := nextPrime_eq 173 179 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 179 = 181 := nextPrime_eq 179 181 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((173 * 179) % 181)) hmp
    · have hq : nextPrime 179 = 181 := nextPrime_eq 179 181 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 181 = 191 := nextPrime_eq 181 191 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((179 * 181) % 191)) hmp
    · have hq : nextPrime 181 = 191 := nextPrime_eq 181 191 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 191 = 193 := nextPrime_eq 191 193 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((181 * 191) % 193)) hmp
    · have hq : nextPrime 191 = 193 := nextPrime_eq 191 193 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 193 = 197 := nextPrime_eq 193 197 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((191 * 193) % 197)) hmp
    · have hq : nextPrime 193 = 197 := nextPrime_eq 193 197 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 197 = 199 := nextPrime_eq 197 199 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((193 * 197) % 199)) hmp
    · have hq : nextPrime 197 = 199 := nextPrime_eq 197 199 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 199 = 211 := nextPrime_eq 199 211 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((197 * 199) % 211)) hmp
    · have hq : nextPrime 199 = 211 := nextPrime_eq 199 211 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      have hr : nextPrime 211 = 223 := nextPrime_eq 211 223 (by omega) (by norm_num) (by intro t h1 h2; interval_cases t <;> norm_num)
      rw [hq, hr] at hmp
      exact (by norm_num : ¬ Nat.Prime ((199 * 211) % 223)) hmp
