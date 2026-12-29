import OMAReductions.R_OeisA234246_conjecture_6_R1_H1_R1_H2_R1_H1_R1

open Nat

private lemma prime_of_lt_169 (p : ℕ) (h2 : 2 ≤ p) (hlt : p < 169)
    (d2 : p = 2 ∨ ¬ 2 ∣ p) (d3 : p = 3 ∨ ¬ 3 ∣ p) (d5 : p = 5 ∨ ¬ 5 ∣ p)
    (d7 : p = 7 ∨ ¬ 7 ∣ p) (d11 : p = 11 ∨ ¬ 11 ∣ p) : p.Prime := by
  by_contra hnp
  have hmin := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
  have hmp : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hmd : p.minFac ∣ p := Nat.minFac_dvd p
  have hle : p.minFac ≤ 12 := by
    by_contra hgt
    have h13 : 13 ≤ p.minFac := by omega
    have hsq : 169 ≤ p.minFac ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul h13 h13
    omega
  have h2m : 2 ≤ p.minFac := hmp.two_le
  have hcase : p.minFac = 2 ∨ p.minFac = 3 ∨ p.minFac = 5 ∨ p.minFac = 7 ∨ p.minFac = 11 := by
    have : p.minFac ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h | h | h | h | h | h | h | h
    · left; exact h
    · right; left; exact h
    · rw [h] at hmp; exact absurd hmp (by decide)
    · right; right; left; exact h
    · rw [h] at hmp; exact absurd hmp (by decide)
    · right; right; right; left; exact h
    · rw [h] at hmp; exact absurd hmp (by decide)
    · rw [h] at hmp; exact absurd hmp (by decide)
    · rw [h] at hmp; exact absurd hmp (by decide)
    · right; right; right; right; exact h
    · rw [h] at hmp; exact absurd hmp (by decide)
  rcases hcase with hm | hm | hm | hm | hm
  · rw [hm] at hmd; rcases d2 with rfl | h <;> [exact hnp (by decide); exact h hmd]
  · rw [hm] at hmd; rcases d3 with rfl | h <;> [exact hnp (by decide); exact h hmd]
  · rw [hm] at hmd; rcases d5 with rfl | h <;> [exact hnp (by decide); exact h hmd]
  · rw [hm] at hmd; rcases d7 with rfl | h <;> [exact hnp (by decide); exact h hmd]
  · rw [hm] at hmd; rcases d11 with rfl | h <;> [exact hnp (by decide); exact h hmd]

private lemma tot_p (p : ℕ) (hp : p.Prime) : p.totient = p - 1 :=
  Nat.totient_prime hp

private lemma tot_pp (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    (p ^ k).totient = p ^ (k - 1) * (p - 1) :=
  Nat.totient_prime_pow hp hk

private lemma tot_pq (a b : ℕ) (h : Nat.Coprime a b) :
    (a * b).totient = a.totient * b.totient :=
  Nat.totient_mul h

private theorem memCheck : ∀ k : ℕ, k < 75 →
    (8 + 2 * k ∈ ([10, 12, 18, 24, 26, 34, 50, 60, 66, 68, 88, 120, 122, 128, 140, 142] : List ℕ)) ∨ (8 + 2 * k ∈ ([8, 14, 16, 20, 22, 28, 30, 32, 36, 38, 40, 42, 44, 46, 48, 52, 54, 56, 58, 62, 64, 70, 72, 74, 76, 78, 80, 82, 84, 86, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 124, 126, 130, 132, 134, 136, 138, 144, 146, 148, 150, 152, 154, 156] : List ℕ)) := by
  have h : (List.range 75).all (fun k =>
      decide (8 + 2 * k ∈ ([10, 12, 18, 24, 26, 34, 50, 60, 66, 68, 88, 120, 122, 128, 140, 142] : List ℕ)) ||
      decide (8 + 2 * k ∈ ([8, 14, 16, 20, 22, 28, 30, 32, 36, 38, 40, 42, 44, 46, 48, 52, 54, 56, 58, 62, 64, 70, 72, 74, 76, 78, 80, 82, 84, 86, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 124, 126, 130, 132, 134, 136, 138, 144, 146, 148, 150, 152, 154, 156] : List ℕ))) = true := by decide +kernel
  intro k hk
  have hk' := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  simpa only [Bool.or_eq_true, decide_eq_true_eq] using hk'

theorem OMA.solution : OMA.R_OeisA234246_conjecture_6_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n hlo hhi heven hexcl
  have hphi3 : (3 : ℕ).totient = 2 := by rw [tot_p 3 (prime_of_lt_169 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
  have hphi5 : (5 : ℕ).totient = 4 := by rw [tot_p 5 (prime_of_lt_169 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
  have hphi9 : (9 : ℕ).totient = 6 := by rw [show (9 : ℕ) = 3 ^ 2 from rfl, tot_pp 3 2 (prime_of_lt_169 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega)]; rfl
  have hphi15 : (15 : ℕ).totient = 8 := by rw [show (15 : ℕ) = 3 * 5 from rfl, tot_pq 3 5 (by decide), tot_p 3 (prime_of_lt_169 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), tot_p 5 (prime_of_lt_169 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
  have hphi21 : (21 : ℕ).totient = 12 := by rw [show (21 : ℕ) = 3 * 7 from rfl, tot_pq 3 7 (by decide), tot_p 3 (prime_of_lt_169 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), tot_p 7 (prime_of_lt_169 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
  have hphi25 : (25 : ℕ).totient = 20 := by rw [show (25 : ℕ) = 5 ^ 2 from rfl, tot_pp 5 2 (prime_of_lt_169 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega)]; rfl
  have hphi27 : (27 : ℕ).totient = 18 := by rw [show (27 : ℕ) = 3 ^ 3 from rfl, tot_pp 3 3 (prime_of_lt_169 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega)]; rfl
  have hphi33 : (33 : ℕ).totient = 20 := by rw [show (33 : ℕ) = 3 * 11 from rfl, tot_pq 3 11 (by decide), tot_p 3 (prime_of_lt_169 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), tot_p 11 (prime_of_lt_169 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
  have hphi35 : (35 : ℕ).totient = 24 := by rw [show (35 : ℕ) = 5 * 7 from rfl, tot_pq 5 7 (by decide), tot_p 5 (prime_of_lt_169 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), tot_p 7 (prime_of_lt_169 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
  have hphi39 : (39 : ℕ).totient = 24 := by rw [show (39 : ℕ) = 3 * 13 from rfl, tot_pq 3 13 (by decide), tot_p 3 (prime_of_lt_169 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), tot_p 13 (prime_of_lt_169 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
  have hphi45 : (45 : ℕ).totient = 24 := by rw [show (45 : ℕ) = 9 * 5 from rfl, tot_pq 9 5 (by decide), show (9 : ℕ) = 3 ^ 2 from rfl, tot_pp 3 2 (prime_of_lt_169 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega), tot_p 5 (prime_of_lt_169 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]; rfl
  have hphi49 : (49 : ℕ).totient = 42 := by rw [show (49 : ℕ) = 7 ^ 2 from rfl, tot_pp 7 2 (prime_of_lt_169 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega)]; rfl
  have hphi51 : (51 : ℕ).totient = 32 := by rw [show (51 : ℕ) = 3 * 17 from rfl, tot_pq 3 17 (by decide), tot_p 3 (prime_of_lt_169 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), tot_p 17 (prime_of_lt_169 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
  have hphi55 : (55 : ℕ).totient = 40 := by rw [show (55 : ℕ) = 5 * 11 from rfl, tot_pq 5 11 (by decide), tot_p 5 (prime_of_lt_169 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), tot_p 11 (prime_of_lt_169 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
  have hphi57 : (57 : ℕ).totient = 36 := by rw [show (57 : ℕ) = 3 * 19 from rfl, tot_pq 3 19 (by decide), tot_p 3 (prime_of_lt_169 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), tot_p 19 (prime_of_lt_169 19 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
  have hphi65 : (65 : ℕ).totient = 48 := by rw [show (65 : ℕ) = 5 * 13 from rfl, tot_pq 5 13 (by decide), tot_p 5 (prime_of_lt_169 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), tot_p 13 (prime_of_lt_169 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
  have hphi69 : (69 : ℕ).totient = 44 := by rw [show (69 : ℕ) = 3 * 23 from rfl, tot_pq 3 23 (by decide), tot_p 3 (prime_of_lt_169 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), tot_p 23 (prime_of_lt_169 23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
  have hphi77 : (77 : ℕ).totient = 60 := by rw [show (77 : ℕ) = 7 * 11 from rfl, tot_pq 7 11 (by decide), tot_p 7 (prime_of_lt_169 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), tot_p 11 (prime_of_lt_169 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
  have hphi81 : (81 : ℕ).totient = 54 := by rw [show (81 : ℕ) = 3 ^ 4 from rfl, tot_pp 3 4 (prime_of_lt_169 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega)]; rfl
  have hphi85 : (85 : ℕ).totient = 64 := by rw [show (85 : ℕ) = 5 * 17 from rfl, tot_pq 5 17 (by decide), tot_p 5 (prime_of_lt_169 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), tot_p 17 (prime_of_lt_169 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
  have hphi93 : (93 : ℕ).totient = 60 := by rw [show (93 : ℕ) = 3 * 31 from rfl, tot_pq 3 31 (by decide), tot_p 3 (prime_of_lt_169 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), tot_p 31 (prime_of_lt_169 31 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
  have hphi95 : (95 : ℕ).totient = 72 := by rw [show (95 : ℕ) = 5 * 19 from rfl, tot_pq 5 19 (by decide), tot_p 5 (prime_of_lt_169 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), tot_p 19 (prime_of_lt_169 19 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
  have hphi121 : (121 : ℕ).totient = 110 := by rw [show (121 : ℕ) = 11 ^ 2 from rfl, tot_pp 11 2 (prime_of_lt_169 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega)]; rfl
  have hmem : n ∈ ([8, 14, 16, 20, 22, 28, 30, 32, 36, 38, 40, 42, 44, 46, 48, 52, 54, 56, 58, 62, 64, 70, 72, 74, 76, 78, 80, 82, 84, 86, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 124, 126, 130, 132, 134, 136, 138, 144, 146, 148, 150, 152, 154, 156] : List ℕ) := by
    rcases heven with ⟨j, rfl⟩
    have hk : j - 4 < 75 := by omega
    have heq : 8 + 2 * (j - 4) = j + j := by omega
    rcases memCheck (j - 4) hk with h | h
    · rw [heq] at h
      exfalso
      apply hexcl
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      tauto
    · rwa [heq] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨3, 2, ⟨1, rfl⟩, by omega, (prime_of_lt_169 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi3]⟩
  · exact ⟨3, 3, ⟨1, rfl⟩, by omega, (prime_of_lt_169 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi3]⟩
  · exact ⟨9, 3, ⟨4, rfl⟩, by omega, (prime_of_lt_169 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi9]⟩
  · exact ⟨15, 3, ⟨7, rfl⟩, by omega, (prime_of_lt_169 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi15]⟩
  · exact ⟨3, 4, ⟨1, rfl⟩, by omega, (prime_of_lt_169 19 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi3]⟩
  · exact ⟨15, 4, ⟨7, rfl⟩, by omega, (prime_of_lt_169 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi15]⟩
  · exact ⟨27, 4, ⟨13, rfl⟩, by omega, (prime_of_lt_169 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi27]⟩
  · exact ⟨3, 5, ⟨1, rfl⟩, by omega, (prime_of_lt_169 29 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi3]⟩
  · exact ⟨25, 5, ⟨12, rfl⟩, by omega, (prime_of_lt_169 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi25]⟩
  · exact ⟨15, 5, ⟨7, rfl⟩, by omega, (prime_of_lt_169 23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi15]⟩
  · exact ⟨27, 5, ⟨13, rfl⟩, by omega, (prime_of_lt_169 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi27]⟩
  · exact ⟨35, 5, ⟨17, rfl⟩, by omega, (prime_of_lt_169 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi35]⟩
  · exact ⟨3, 6, ⟨1, rfl⟩, by omega, (prime_of_lt_169 41 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi3]⟩
  · exact ⟨9, 6, ⟨4, rfl⟩, by omega, (prime_of_lt_169 37 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi9]⟩
  · exact ⟨25, 6, ⟨12, rfl⟩, by omega, (prime_of_lt_169 23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi25]⟩
  · exact ⟨21, 6, ⟨10, rfl⟩, by omega, (prime_of_lt_169 31 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi21]⟩
  · exact ⟨35, 6, ⟨17, rfl⟩, by omega, (prime_of_lt_169 19 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi35]⟩
  · exact ⟨33, 6, ⟨16, rfl⟩, by omega, (prime_of_lt_169 23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi33]⟩
  · exact ⟨5, 7, ⟨2, rfl⟩, by omega, (prime_of_lt_169 53 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi5]⟩
  · exact ⟨25, 7, ⟨12, rfl⟩, by omega, (prime_of_lt_169 37 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi25]⟩
  · exact ⟨45, 6, ⟨22, rfl⟩, by omega, (prime_of_lt_169 19 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi45]⟩
  · exact ⟨33, 7, ⟨16, rfl⟩, by omega, (prime_of_lt_169 37 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi33]⟩
  · exact ⟨55, 7, ⟨27, rfl⟩, by omega, (prime_of_lt_169 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi55]⟩
  · exact ⟨3, 8, ⟨1, rfl⟩, by omega, (prime_of_lt_169 71 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi3]⟩
  · exact ⟨9, 8, ⟨4, rfl⟩, by omega, (prime_of_lt_169 67 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi9]⟩
  · exact ⟨25, 8, ⟨12, rfl⟩, by omega, (prime_of_lt_169 53 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi25]⟩
  · exact ⟨49, 8, ⟨24, rfl⟩, by omega, (prime_of_lt_169 31 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi49]⟩
  · exact ⟨21, 8, ⟨10, rfl⟩, by omega, (prime_of_lt_169 61 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi21]⟩
  · exact ⟨81, 7, ⟨40, rfl⟩, by omega, (prime_of_lt_169 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi81]⟩
  · exact ⟨33, 8, ⟨16, rfl⟩, by omega, (prime_of_lt_169 53 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi33]⟩
  · exact ⟨77, 8, ⟨38, rfl⟩, by omega, (prime_of_lt_169 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi77]⟩
  · exact ⟨3, 9, ⟨1, rfl⟩, by omega, (prime_of_lt_169 89 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi3]⟩
  · exact ⟨57, 8, ⟨28, rfl⟩, by omega, (prime_of_lt_169 37 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi57]⟩
  · exact ⟨25, 9, ⟨12, rfl⟩, by omega, (prime_of_lt_169 71 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi25]⟩
  · exact ⟨15, 9, ⟨7, rfl⟩, by omega, (prime_of_lt_169 83 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi15]⟩
  · exact ⟨27, 9, ⟨13, rfl⟩, by omega, (prime_of_lt_169 73 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi27]⟩
  · exact ⟨35, 9, ⟨17, rfl⟩, by omega, (prime_of_lt_169 67 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi35]⟩
  · exact ⟨33, 9, ⟨16, rfl⟩, by omega, (prime_of_lt_169 71 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi33]⟩
  · exact ⟨39, 9, ⟨19, rfl⟩, by omega, (prime_of_lt_169 67 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi39]⟩
  · exact ⟨65, 9, ⟨32, rfl⟩, by omega, (prime_of_lt_169 43 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi65]⟩
  · exact ⟨51, 9, ⟨25, rfl⟩, by omega, (prime_of_lt_169 59 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi51]⟩
  · exact ⟨3, 10, ⟨1, rfl⟩, by omega, (prime_of_lt_169 109 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi3]⟩
  · exact ⟨95, 9, ⟨47, rfl⟩, by omega, (prime_of_lt_169 19 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi95]⟩
  · exact ⟨69, 9, ⟨34, rfl⟩, by omega, (prime_of_lt_169 47 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi69]⟩
  · exact ⟨81, 9, ⟨40, rfl⟩, by omega, (prime_of_lt_169 37 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi81]⟩
  · exact ⟨93, 9, ⟨46, rfl⟩, by omega, (prime_of_lt_169 31 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi93]⟩
  · exact ⟨55, 10, ⟨27, rfl⟩, by omega, (prime_of_lt_169 71 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi55]⟩
  · exact ⟨51, 10, ⟨25, rfl⟩, by omega, (prime_of_lt_169 79 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi51]⟩
  · exact ⟨85, 10, ⟨42, rfl⟩, by omega, (prime_of_lt_169 47 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi85]⟩
  · exact ⟨3, 11, ⟨1, rfl⟩, by omega, (prime_of_lt_169 131 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi3]⟩
  · exact ⟨9, 11, ⟨4, rfl⟩, by omega, (prime_of_lt_169 127 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi9]⟩
  · exact ⟨25, 11, ⟨12, rfl⟩, by omega, (prime_of_lt_169 113 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi25]⟩
  · exact ⟨121, 11, ⟨60, rfl⟩, by omega, (prime_of_lt_169 23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi121]⟩
  · exact ⟨33, 11, ⟨16, rfl⟩, by omega, (prime_of_lt_169 113 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi33]⟩
  · exact ⟨39, 11, ⟨19, rfl⟩, by omega, (prime_of_lt_169 109 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi39]⟩
  · exact ⟨77, 11, ⟨38, rfl⟩, by omega, (prime_of_lt_169 73 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi77]⟩
  · exact ⟨51, 11, ⟨25, rfl⟩, by omega, (prime_of_lt_169 101 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi51]⟩
  · exact ⟨45, 11, ⟨22, rfl⟩, by omega, (prime_of_lt_169 109 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi45]⟩
  · exact ⟨95, 11, ⟨47, rfl⟩, by omega, (prime_of_lt_169 61 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), by rw [hphi95]⟩

