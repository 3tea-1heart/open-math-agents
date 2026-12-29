import OMAReductions.R_oeis_a073411_R2_H2_R1_H2_R1
open Nat (odd_iff)

-- A nonzero symmetric offset gives a pair of distinct odd primes.
private abbrev Row (i : ℕ) : Prop :=
  let n := 6 * i + 5
  ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a+b=2*n

set_option maxHeartbeats 2000000 in
section
set_option maxRecDepth 4096 in
section
private theorem cases26 (i : ℕ) (lo : 26 ≤ i) (hi : i ≤ 40) : Row i := by
  interval_cases i
  exacts [⟨149, 173, by norm_num [odd_iff]⟩, ⟨137, 197, by norm_num [odd_iff]⟩, ⟨167, 179, by norm_num [odd_iff]⟩, ⟨167, 191, by norm_num [odd_iff]⟩, ⟨179, 191, by norm_num [odd_iff]⟩, ⟨149, 233, by norm_num [odd_iff]⟩, ⟨167, 227, by norm_num [odd_iff]⟩, ⟨179, 227, by norm_num [odd_iff]⟩, ⟨191, 227, by norm_num [odd_iff]⟩, ⟨197, 233, by norm_num [odd_iff]⟩, ⟨191, 251, by norm_num [odd_iff]⟩, ⟨197, 257, by norm_num [odd_iff]⟩, ⟨227, 239, by norm_num [odd_iff]⟩, ⟨227, 251, by norm_num [odd_iff]⟩, ⟨239, 251, by norm_num [odd_iff]⟩]

private theorem cases41 (i : ℕ) (lo : 41 ≤ i) (hi : i ≤ 55) : Row i := by
  interval_cases i
  exacts [⟨239, 263, by norm_num [odd_iff]⟩, ⟨251, 263, by norm_num [odd_iff]⟩, ⟨257, 269, by norm_num [odd_iff]⟩, ⟨257, 281, by norm_num [odd_iff]⟩, ⟨269, 281, by norm_num [odd_iff]⟩, ⟨269, 293, by norm_num [odd_iff]⟩, ⟨281, 293, by norm_num [odd_iff]⟩, ⟨269, 317, by norm_num [odd_iff]⟩, ⟨281, 317, by norm_num [odd_iff]⟩, ⟨293, 317, by norm_num [odd_iff]⟩, ⟨269, 353, by norm_num [odd_iff]⟩, ⟨281, 353, by norm_num [odd_iff]⟩, ⟨293, 353, by norm_num [odd_iff]⟩, ⟨311, 347, by norm_num [odd_iff]⟩, ⟨317, 353, by norm_num [odd_iff]⟩]

private theorem cases56 (i : ℕ) (lo : 56 ≤ i) (hi : i ≤ 70) : Row i := by
  interval_cases i
  exacts [⟨293, 389, by norm_num [odd_iff]⟩, ⟨311, 383, by norm_num [odd_iff]⟩, ⟨347, 359, by norm_num [odd_iff]⟩, ⟨317, 401, by norm_num [odd_iff]⟩, ⟨347, 383, by norm_num [odd_iff]⟩, ⟨359, 383, by norm_num [odd_iff]⟩, ⟨353, 401, by norm_num [odd_iff]⟩, ⟨347, 419, by norm_num [odd_iff]⟩, ⟨359, 419, by norm_num [odd_iff]⟩, ⟨389, 401, by norm_num [odd_iff]⟩, ⟨383, 419, by norm_num [odd_iff]⟩, ⟨383, 431, by norm_num [odd_iff]⟩, ⟨383, 443, by norm_num [odd_iff]⟩, ⟨389, 449, by norm_num [odd_iff]⟩, ⟨419, 431, by norm_num [odd_iff]⟩]

private theorem cases71 (i : ℕ) (lo : 71 ≤ i) (hi : i ≤ 75) : Row i := by
  interval_cases i
  exacts [⟨419, 443, by norm_num [odd_iff]⟩, ⟨431, 443, by norm_num [odd_iff]⟩, ⟨419, 467, by norm_num [odd_iff]⟩, ⟨431, 467, by norm_num [odd_iff]⟩, ⟨449, 461, by norm_num [odd_iff]⟩]
end
end

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 26 ≤ i) (hi : i ≤ 75) : Row i := by
  by_cases hb26 : i ≤ 40
  · exact cases26 i (by omega) hb26
  by_cases hb41 : i ≤ 55
  · exact cases41 i (by omega) hb41
  by_cases hb56 : i ≤ 70
  · exact cases56 i (by omega) hb56
  exact cases71 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a073411_R2_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hp hm _ _
  obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
  have he : n = 6 * (n / 6) + 5 := by omega
  have h := allCases (n / 6) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h
