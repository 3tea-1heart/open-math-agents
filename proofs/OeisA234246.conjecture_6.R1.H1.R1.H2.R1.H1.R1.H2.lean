import OMAReductions.R_OeisA234246_conjecture_6_R1_H1_R1_H2_R1_H1_R1

namespace OeisA234246H2

private lemma wit_pq {n : ℕ} (p q m : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hpq : p < q) (hlt : p * q < n) (hr : (n - p * q).Prime)
    (heq : p + q + m * (m + 1) = n) :
    ∃ v k : ℕ, Odd v ∧ v < n ∧ (n - v).Prime ∧ (v - v.totient) + 1 + k * (k + 1) = n := by
  refine ⟨p * q, m, (hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega)), hlt, hr, ?_⟩
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr (by omega)
  rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
  have h1 : (p - 1) * (q - 1) + p + q = p * q + 1 := by
    zify [hp.one_le, hq.one_le]; ring
  omega

private lemma wit_p2 {n : ℕ} (p m : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hlt : p * p < n) (hr : (n - p * p).Prime) (heq : p + 1 + m * (m + 1) = n) :
    ∃ v k : ℕ, Odd v ∧ v < n ∧ (n - v).Prime ∧ (v - v.totient) + 1 + k * (k + 1) = n := by
  refine ⟨p * p, m, (hp.odd_of_ne_two (by omega)).mul (hp.odd_of_ne_two (by omega)), hlt, hr, ?_⟩
  have ht : (p * p).totient = p * (p - 1) := by
    rw [← sq, Nat.totient_prime_pow hp (by norm_num : 0 < 2)]; simp
  rw [ht]
  have h1 : p * (p - 1) + p = p * p := by zify [hp.one_le]; ring
  omega

private lemma wit_p {n : ℕ} (p m : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hlt : p < n) (hr : (n - p).Prime) (heq : 2 + m * (m + 1) = n) :
    ∃ v k : ℕ, Odd v ∧ v < n ∧ (n - v).Prime ∧ (v - v.totient) + 1 + k * (k + 1) = n := by
  refine ⟨p, m, hp.odd_of_ne_two (by omega), hlt, hr, ?_⟩
  rw [Nat.totient_prime hp]
  have := hp.one_le; omega

private lemma wit_178 : ∃ v k : ℕ, Odd v ∧ v < 178 ∧ (178 - v).Prime ∧ (v - v.totient) + 1 + k * (k + 1) = 178 := by
  refine ⟨117, 11, by decide, by norm_num, by norm_num, ?_⟩
  have ht : Nat.totient 117 = 72 := by
    rw [show (117 : ℕ) = 3 ^ 2 * 13 by norm_num, Nat.totient_mul (by norm_num),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num),
      Nat.totient_prime (by norm_num : Nat.Prime 13)]; norm_num
  rw [ht]

private lemma wit_260 : ∃ v k : ℕ, Odd v ∧ v < 260 ∧ (260 - v).Prime ∧ (v - v.totient) + 1 + k * (k + 1) = 260 := by
  refine ⟨255, 11, by decide, by norm_num, by norm_num, ?_⟩
  have ht : Nat.totient 255 = 128 := by
    rw [show (255 : ℕ) = 3 * (5 * 17) by norm_num, Nat.totient_mul (by norm_num),
      Nat.totient_mul (by norm_num), Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 17)]
  rw [ht]

private lemma wit_262 : ∃ v k : ℕ, Odd v ∧ v < 262 ∧ (262 - v).Prime ∧ (v - v.totient) + 1 + k * (k + 1) = 262 := by
  refine ⟨225, 12, by decide, by norm_num, by norm_num, ?_⟩
  have ht : Nat.totient 225 = 120 := by
    rw [show (225 : ℕ) = 3 ^ 2 * 5 ^ 2 by norm_num, Nat.totient_mul (by norm_num),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by norm_num)]; norm_num
  rw [ht]

private lemma wit_304 : ∃ v k : ℕ, Odd v ∧ v < 304 ∧ (304 - v).Prime ∧ (v - v.totient) + 1 + k * (k + 1) = 304 := by
  refine ⟨147, 15, by decide, by norm_num, by norm_num, ?_⟩
  have ht : Nat.totient 147 = 84 := by
    rw [show (147 : ℕ) = 3 * 7 ^ 2 by norm_num, Nat.totient_mul (by norm_num),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 7) (by norm_num)]; norm_num
  rw [ht]

private def pqList : List (ℕ × ℕ × ℕ × ℕ) := [
  (158, 3, 23, 11), (160, 3, 47, 10), (164, 3, 5, 12), (166, 3, 53, 10), (168, 5, 31, 11), (170, 3, 11, 12), (172, 3, 37, 11), (174, 5, 13, 12), (176, 3, 41, 11), (180, 7, 17, 12), (182, 3, 47, 11), (188, 3, 53, 11), (190, 3, 31, 12), (192, 5, 31, 12), (194, 3, 59, 11), (196, 3, 61, 11), (198, 5, 37, 12), (202, 3, 43, 12), (208, 3, 23, 13), (210, 11, 17, 13), (212, 3, 53, 12), (214, 3, 29, 13), (216, 5, 29, 13), (218, 3, 59, 12), (220, 3, 61, 12), (224, 3, 11, 14), (226, 3, 41, 13), (228, 5, 41, 13), (230, 3, 71, 12), (232, 3, 73, 12), (234, 5, 19, 14), (236, 3, 23, 14), (238, 3, 53, 13), (240, 7, 23, 14), (244, 3, 59, 13), (246, 7, 29, 14), (248, 7, 31, 14), (250, 3, 37, 14), (252, 5, 37, 14), (254, 3, 41, 14), (256, 3, 71, 13), (258, 5, 43, 14), (266, 3, 53, 14), (268, 3, 83, 13), (270, 7, 23, 15), (274, 3, 89, 13), (276, 7, 29, 15), (278, 7, 31, 15), (280, 3, 67, 14), (282, 5, 37, 15), (284, 3, 71, 14), (286, 3, 73, 14), (288, 5, 43, 15), (290, 3, 47, 15), (292, 3, 17, 16), (296, 3, 83, 14), (298, 3, 23, 16), (300, 11, 17, 16), (306, 11, 23, 16)
]
private def p2List : List (ℕ × ℕ × ℕ) := [(162, 5, 12), (222, 11, 14)]
private def pList : List (ℕ × ℕ × ℕ) := [(184, 3, 13), (242, 3, 15)]

private theorem pq_ok : ∀ t ∈ pqList,
    ∃ v k : ℕ, Odd v ∧ v < t.1 ∧ (t.1 - v).Prime ∧ (v - v.totient) + 1 + k * (k + 1) = t.1 := by
  intro t ht
  simp only [pqList, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wit_pq 3 23 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 47 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 5 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 53 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 5 31 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 11 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 37 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 5 13 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 41 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 7 17 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 47 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 53 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 31 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 5 31 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 59 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 61 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 5 37 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 43 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 23 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 11 17 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 53 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 29 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 5 29 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 59 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 61 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 11 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 41 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 5 41 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 71 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 73 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 5 19 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 23 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 53 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 7 23 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 59 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 7 29 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 7 31 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 37 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 5 37 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 41 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 71 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 5 43 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 53 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 83 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 7 23 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 89 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 7 29 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 7 31 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 67 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 5 37 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 71 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 73 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 5 43 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 47 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 17 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 83 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 3 23 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 11 17 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_pq 11 23 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem p2_ok : ∀ t ∈ p2List,
    ∃ v k : ℕ, Odd v ∧ v < t.1 ∧ (t.1 - v).Prime ∧ (v - v.totient) + 1 + k * (k + 1) = t.1 := by
  intro t ht
  simp only [p2List, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact wit_p2 5 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_p2 11 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem p_ok : ∀ t ∈ pList,
    ∃ v k : ℕ, Odd v ∧ v < t.1 ∧ (t.1 - v).Prime ∧ (v - v.totient) + 1 + k * (k + 1) = t.1 := by
  intro t ht
  simp only [pList, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact wit_p 3 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wit_p 3 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private def covered (n : ℕ) : Bool :=
  pqList.any (fun t => decide (t.1 = n)) ||
  p2List.any (fun t => decide (t.1 = n)) ||
  pList.any (fun t => decide (t.1 = n)) ||
  decide (n ∈ ([178, 260, 262, 304] : List ℕ)) ||
  decide (n ∈ ([10, 12, 24, 26, 34, 50, 60, 68, 128, 142, 186, 312] : List ℕ) ++
      [18, 66, 88, 120, 122, 140, 200, 204, 206, 264, 272, 294, 302,
      326, 394, 660, 666, 680, 866, 1062, 1322, 1622, 1748, 2222])

private theorem all_covered : ∀ k ∈ List.range 75, covered (158 + 2 * k) = true := by decide

theorem main : OMA.R_OeisA234246_conjecture_6_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro n hlo hhi hev hnex
  rcases hev with ⟨r, rfl⟩
  have hk : r - 79 ∈ List.range 75 := List.mem_range.mpr (by omega)
  have heq : 158 + 2 * (r - 79) = r + r := by omega
  have hc := all_covered (r - 79) hk
  rw [heq] at hc
  simp only [covered, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hc
  rcases hc with (((⟨t, ht, htn⟩ | ⟨t, ht, htn⟩) | ⟨t, ht, htn⟩) | ho) | hx
  · exact htn ▸ pq_ok t ht
  · exact htn ▸ p2_ok t ht
  · exact htn ▸ p_ok t ht
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with h | h | h | h <;> rw [h]
    · exact wit_178
    · exact wit_260
    · exact wit_262
    · exact wit_304
  · exact (hnex hx).elim

end OeisA234246H2

theorem OMA.solution : OMA.R_OeisA234246_conjecture_6_R1_H1_R1_H2_R1_H1_R1.H2 := OeisA234246H2.main
