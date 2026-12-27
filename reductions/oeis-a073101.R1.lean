import OMAStatements.S_oeis_a073101

-- Reduction oeis-a073101.R1 of A073101 (the Erdos-Straus equation 4xyz = n(xy + yz + zx)).
-- Credit: @djinyus
-- Proved here: every n >= 2 whose least prime factor lies outside Mordell's six classes
-- 1, 121, 169, 289, 361, 529 modulo 840. Left as steps: primes in those classes.

namespace OMA.R_oeis_a073101_R1

def H1 : Prop := ∀ p : ℕ, p.Prime → p % 840 = 1 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = p * (x * y + y * z + z * x)

def H2 : Prop := ∀ p : ℕ, p.Prime →
    (p % 840 = 121 ∨ p % 840 = 169 ∨ p % 840 = 289 ∨ p % 840 = 361 ∨ p % 840 = 529) →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = p * (x * y + y * z + z * x)

/-- If 4t = n + d, a and b divide nt and d divides a + b, then n has a solution with x = t. -/
theorem gen (n t d a b : ℕ) (hn : 0 < n) (h4 : 4 * t = n + d) (ha0 : 0 < a) (hb0 : 0 < b)
    (ha : a ∣ n * t) (hb : b ∣ n * t) (hab : d ∣ a + b) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (x * y + y * z + z * x) := by
  obtain ⟨A, hA⟩ := ha
  obtain ⟨B, hB⟩ := hb
  obtain ⟨s, hs⟩ := hab
  have ht : 0 < t := by omega
  have hN : 0 < n * t := Nat.mul_pos hn ht
  have hA0 : 0 < A := Nat.pos_of_ne_zero (by rintro rfl; rw [Nat.mul_zero] at hA; omega)
  have hB0 : 0 < B := Nat.pos_of_ne_zero (by rintro rfl; rw [Nat.mul_zero] at hB; omega)
  have hs0 : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; rw [Nat.mul_zero] at hs; omega)
  refine ⟨t, A * s, B * s, ht, Nat.mul_pos hA0 hs0, Nat.mul_pos hB0 hs0, ?_⟩
  have e1 : (4 * t : ℤ) = n + d := by exact_mod_cast h4
  have e2 : (n * t : ℤ) = a * A := by exact_mod_cast hA
  have e3 : (n * t : ℤ) = b * B := by exact_mod_cast hB
  have e4 : (a + b : ℤ) = d * s := by exact_mod_cast hs
  have key : (4 * t * (A * s) * (B * s) : ℤ) =
      n * (t * (A * s) + (A * s) * (B * s) + (B * s) * t) := by
    linear_combination (A * B * s ^ 2 : ℤ) * e1 - (s * B : ℤ) * e2 - (s * A : ℤ) * e3 -
      (s * A * B : ℤ) * e4
  exact_mod_cast key

/-- A solution for p gives a solution for every positive multiple of p. -/
theorem scale (p m : ℕ) (hm : 0 < m)
    (h : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = p * (x * y + y * z + z * x)) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      4 * x * y * z = (p * m) * (x * y + y * z + z * x) := by
  obtain ⟨x, y, z, hx, hy, hz, e⟩ := h
  refine ⟨m * x, m * y, m * z, Nat.mul_pos hm hx, Nat.mul_pos hm hy, Nat.mul_pos hm hz, ?_⟩
  calc 4 * (m * x) * (m * y) * (m * z) = m ^ 3 * (4 * x * y * z) := by ring
    _ = m ^ 3 * (p * (x * y + y * z + z * x)) := by rw [e]
    _ = (p * m) * ((m * x) * (m * y) + (m * y) * (m * z) + (m * z) * (m * x)) := by ring

theorem k3mod4 (n : ℕ) (hn : 0 < n) (h : n % 4 = 3) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (x * y + y * z + z * x) := by
  exact gen n ((n + 1) / 4) 1 1 1 hn (by omega) (by norm_num) (by norm_num)
    (one_dvd _) (one_dvd _) (one_dvd _)

theorem k2mod3 (n : ℕ) (hn : 0 < n) (h1 : n % 4 = 1) (h : n % 3 = 2) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (x * y + y * z + z * x) := by
  exact gen n ((n + 3) / 4) 3 1 n hn (by omega) (by norm_num) hn
    (one_dvd _) (Dvd.intro _ rfl) (by omega)

theorem k5mod8 (n : ℕ) (hn : 0 < n) (h : n % 8 = 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (x * y + y * z + z * x) := by
  exact gen n ((n + 3) / 4) 3 1 2 hn (by omega) (by norm_num) (by norm_num)
    (one_dvd _) (Dvd.dvd.mul_left (by omega) n) (by norm_num)

theorem k2mod5 (n : ℕ) (hn : 0 < n) (h1 : n % 4 = 1) (h : n % 5 = 2) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (x * y + y * z + z * x) := by
  exact gen n ((n + 3) / 4) 3 1 5 hn (by omega) (by norm_num) (by norm_num)
    (one_dvd _) (Dvd.dvd.mul_left (by omega) n) (by norm_num)

theorem k3mod5 (n : ℕ) (hn : 0 < n) (h1 : n % 4 = 1) (h : n % 5 = 3) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (x * y + y * z + z * x) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = 20 * j + 13 := ⟨n / 20, by omega⟩
  exact gen (20 * j + 13) (5 * j + 5) 7 (20 * j + 13) (j + 1) hn (by ring) hn (by omega)
    (Dvd.intro _ rfl) (Dvd.dvd.mul_left ⟨5, by ring⟩ _) ⟨3 * j + 2, by ring⟩

theorem k3mod7 (n : ℕ) (hn : 0 < n) (h1 : n % 4 = 1) (h : n % 7 = 3) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (x * y + y * z + z * x) := by
  exact gen n ((n + 7) / 4) 7 1 ((n + 7) / 4) hn (by omega) (by norm_num) (by omega)
    (one_dvd _) (Dvd.intro_left _ rfl) (by omega)

theorem k5mod7 (n : ℕ) (hn : 0 < n) (h1 : n % 8 = 1) (h : n % 7 = 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (x * y + y * z + z * x) := by
  exact gen n ((n + 7) / 4) 7 n 2 hn (by omega) hn (by norm_num)
    (Dvd.intro _ rfl) (Dvd.dvd.mul_left (by omega) n) (by omega)

theorem k6mod7 (n : ℕ) (hn : 0 < n) (h1 : n % 4 = 1) (h : n % 7 = 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (x * y + y * z + z * x) := by
  exact gen n ((n + 7) / 4) 7 1 n hn (by omega) (by norm_num) hn
    (one_dvd _) (Dvd.intro _ rfl) (by omega)

theorem m8 (n : ℕ) (c2 : n % 2 ≠ 0) (a3 : n % 4 ≠ 3) (a5 : n % 8 ≠ 5) : n % 8 = 1 := by omega

theorem m3 (n : ℕ) (c3 : n % 3 ≠ 0) (b2 : n % 3 ≠ 2) : n % 3 = 1 := by omega

theorem m24 (n : ℕ) (h8 : n % 8 = 1) (h3 : n % 3 = 1) : n % 24 = 1 := by omega

theorem m5 (n : ℕ) (c5 : n % 5 ≠ 0) (d2 : n % 5 ≠ 2) (d3 : n % 5 ≠ 3) :
    n % 5 = 1 ∨ n % 5 = 4 := by omega

theorem m7 (n : ℕ) (c7 : n % 7 ≠ 0) (e3 : n % 7 ≠ 3) (e5 : n % 7 ≠ 5) (e6 : n % 7 ≠ 6) :
    n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4 := by omega

theorem crt (r : ℕ) (hr : r < 840) (h24 : r % 24 = 1) (h5 : r % 5 = 1 ∨ r % 5 = 4)
    (h7 : r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 4) :
    r = 1 ∨ r = 121 ∨ r = 169 ∨ r = 289 ∨ r = 361 ∨ r = 529 := by
  obtain ⟨u, rfl⟩ : ∃ u, r = 24 * u + 1 := ⟨r / 24, by omega⟩
  have hu : u < 35 := by omega
  clear hr h24
  interval_cases u <;> omega

/-- The residues left after the easy classes are exactly the six classes modulo 840. -/
theorem residue (n : ℕ) (c2 : n % 2 ≠ 0) (c3 : n % 3 ≠ 0) (c5 : n % 5 ≠ 0) (c7 : n % 7 ≠ 0)
    (a3 : n % 4 ≠ 3) (b2 : n % 3 ≠ 2) (a5 : n % 8 ≠ 5) (d2 : n % 5 ≠ 2) (d3 : n % 5 ≠ 3)
    (e3 : n % 7 ≠ 3) (e5 : n % 7 ≠ 5) (e6 : n % 7 ≠ 6) :
    n % 840 = 1 ∨ n % 840 = 121 ∨ n % 840 = 169 ∨ n % 840 = 289 ∨ n % 840 = 361 ∨
      n % 840 = 529 := by
  have h24 := m24 n (m8 n c2 a3 a5) (m3 n c3 b2)
  have h5 := m5 n c5 d2 d3
  have h7 := m7 n c7 e3 e5 e6
  rw [← Nat.mod_mod_of_dvd n (by norm_num : 24 ∣ 840)] at h24
  rw [← Nat.mod_mod_of_dvd n (by norm_num : 5 ∣ 840)] at h5
  rw [← Nat.mod_mod_of_dvd n (by norm_num : 7 ∣ 840)] at h7
  exact crt (n % 840) (Nat.mod_lt _ (by norm_num)) h24 h5 h7

/-- Every n >= 2 has a solution or lies in one of the six classes modulo 840. -/
theorem good' (n : ℕ) (hn : 2 ≤ n) :
    (∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (x * y + y * z + z * x)) ∨
      (n % 840 = 1 ∨ n % 840 = 121 ∨ n % 840 = 169 ∨ n % 840 = 289 ∨ n % 840 = 361 ∨
      n % 840 = 529) := by
  have hn0 : 0 < n := by omega
  by_cases c2 : n % 2 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    exact Or.inl (scale 2 m (by omega) ⟨1, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩)
  by_cases c3 : n % 3 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m := ⟨n / 3, by omega⟩
    exact Or.inl (scale 3 m (by omega) ⟨1, 6, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩)
  by_cases c5 : n % 5 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, n = 5 * m := ⟨n / 5, by omega⟩
    exact Or.inl (scale 5 m (by omega) ⟨2, 4, 20, by norm_num, by norm_num, by norm_num, by norm_num⟩)
  by_cases c7 : n % 7 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, n = 7 * m := ⟨n / 7, by omega⟩
    exact Or.inl (scale 7 m (by omega) ⟨2, 21, 42, by norm_num, by norm_num, by norm_num, by norm_num⟩)
  by_cases a3 : n % 4 = 3
  · exact Or.inl (k3mod4 n hn0 a3)
  have a1 : n % 4 = 1 := by omega
  by_cases b2 : n % 3 = 2
  · exact Or.inl (k2mod3 n hn0 a1 b2)
  by_cases a5 : n % 8 = 5
  · exact Or.inl (k5mod8 n hn0 a5)
  have a8 : n % 8 = 1 := by omega
  by_cases d2 : n % 5 = 2
  · exact Or.inl (k2mod5 n hn0 a1 d2)
  by_cases d3 : n % 5 = 3
  · exact Or.inl (k3mod5 n hn0 a1 d3)
  by_cases e3 : n % 7 = 3
  · exact Or.inl (k3mod7 n hn0 a1 e3)
  by_cases e5 : n % 7 = 5
  · exact Or.inl (k5mod7 n hn0 a8 e5)
  by_cases e6 : n % 7 = 6
  · exact Or.inl (k6mod7 n hn0 a1 e6)
  exact Or.inr (residue n c2 c3 c5 c7 a3 b2 a5 d2 d3 e3 e5 e6)

/-- Every n >= 2 outside the six classes modulo 840 has a solution. -/
theorem good (n : ℕ) (hn : 2 ≤ n)
    (hbad : ¬ (n % 840 = 1 ∨ n % 840 = 121 ∨ n % 840 = 169 ∨ n % 840 = 289 ∨ n % 840 = 361 ∨
      n % 840 = 529)) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (x * y + y * z + z * x) :=
  (good' n hn).resolve_right hbad

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073101.main := by
  intro h1 h2 n hn
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨m, hm⟩ := Nat.minFac_dvd n
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; rw [Nat.mul_zero] at hm; omega)
  have hsol : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      4 * x * y * z = n.minFac * (x * y + y * z + z * x) := by
    by_cases c1 : n.minFac % 840 = 1
    · exact h1 _ hp c1
    by_cases c2 : n.minFac % 840 = 121 ∨ n.minFac % 840 = 169 ∨ n.minFac % 840 = 289 ∨
        n.minFac % 840 = 361 ∨ n.minFac % 840 = 529
    · exact h2 _ hp c2
    · exact good _ hp.two_le (by
        rintro (h | h | h | h | h | h)
        · exact c1 h
        · exact c2 (Or.inl h)
        · exact c2 (Or.inr (Or.inl h))
        · exact c2 (Or.inr (Or.inr (Or.inl h)))
        · exact c2 (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact c2 (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  have hfin := scale n.minFac m hm0 hsol
  rw [← hm] at hfin
  exact hfin

end OMA.R_oeis_a073101_R1
