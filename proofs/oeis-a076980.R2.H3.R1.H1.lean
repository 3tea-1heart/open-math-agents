import OMAReductions.R_oeis_a076980_R2_H3_R1

-- Step oeis-a076980.R2.H3.R1.H1
-- Credit: @koganei

/-!
The Leyland numbers up to 400 are 3, 8, 17, 32, 54, 57, 100, 145, 177, 320, 368 (x^y + y^x <= 400 forces
x, y < 9). For each u <= 300 among them, a prime just above u (5, 11, 19, 37, 59, 101, 149, 179) lies below
every larger Leyland number, except the excluded pair 54, 57.
-/

open OMA.S_oeis_a076980

def OMA_a076980_L : List ℕ := [3, 8, 17, 32, 54, 57, 100, 145, 177, 320, 368]

theorem OMA_a076980_pairs : ∀ x < 9, ∀ y < 9, 1 < x → 1 < y → x ^ y + y ^ x ≤ 400 →
    OMA_a076980_L.contains (x ^ y + y ^ x) = true := by
  decide +kernel

/-- The Leyland numbers up to 400. -/
theorem OMA_a076980_small {m : ℕ} (h : IsLeyland m) (hm : m ≤ 400) :
    OMA_a076980_L.contains m = true := by
  rcases h with rfl | ⟨x, y, hx, hy, rfl⟩
  · rfl
  · have hx9 : x < 9 := by
      by_contra h9
      have h1 : 2 ^ 9 ≤ y ^ 9 := Nat.pow_le_pow_left hy 9
      have h2 : y ^ 9 ≤ y ^ x := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : (2 : ℕ) ^ 9 = 512 := by norm_num
      linarith [Nat.zero_le (x ^ y)]
    have hy9 : y < 9 := by
      by_contra h9
      have h1 : 2 ^ 9 ≤ x ^ 9 := Nat.pow_le_pow_left hx 9
      have h2 : x ^ 9 ≤ x ^ y := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : (2 : ℕ) ^ 9 = 512 := by norm_num
      linarith [Nat.zero_le (y ^ x)]
    exact OMA_a076980_pairs x hx9 y hy9 hx hy hm

/-- A prime just above each Leyland number up to 300. -/
def OMA_a076980_z (u : ℕ) : ℕ :=
  if u ≤ 3 then 5 else if u ≤ 8 then 11 else if u ≤ 17 then 19 else if u ≤ 32 then 37
  else if u ≤ 57 then 59 else if u ≤ 100 then 101 else if u ≤ 145 then 149 else 179

def OMA_a076980_P : List ℕ := [5, 11, 19, 37, 59, 101, 149, 179]

theorem OMA_a076980_P_prime {p : ℕ} (h : OMA_a076980_P.contains p = true) : p.Prime := by
  have : p = 5 ∨ p = 11 ∨ p = 19 ∨ p = 37 ∨ p = 59 ∨ p = 101 ∨ p = 149 ∨ p = 179 := by
    simpa [OMA_a076980_P] using h
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem OMA_a076980_check1 : ∀ u < 401, OMA_a076980_L.contains u = true → u ≤ 300 →
    u < OMA_a076980_z u ∧ OMA_a076980_z u < 400 ∧ OMA_a076980_P.contains (OMA_a076980_z u) = true := by
  decide +kernel

/-- Every later Leyland number `v ≤ 400` lies above the chosen prime (except the pair 54, 57). -/
def OMA_a076980_ok (u v : ℕ) : Bool :=
  !(OMA_a076980_L.contains u && OMA_a076980_L.contains v && decide (u ≤ 300) && decide (u < v) &&
    !(u == 54 && v == 57)) || decide (OMA_a076980_z u < v)

theorem OMA_a076980_check2 :
    OMA_a076980_L.all (fun u => OMA_a076980_L.all (fun v => OMA_a076980_ok u v)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a076980_R2_H3_R1.H1 := by
  intro u v hu hLu hLv huv hne
  have hu' := OMA_a076980_small hLu (by omega)
  obtain ⟨h1, h3, h2⟩ := OMA_a076980_check1 u (by omega) hu' hu
  refine ⟨OMA_a076980_z u, h1, ?_, OMA_a076980_P_prime h2⟩
  by_cases hv : v ≤ 400
  · have hv' := OMA_a076980_small hLv hv
    have hum : u ∈ OMA_a076980_L := by simpa using hu'
    have hvm : v ∈ OMA_a076980_L := by simpa using hv'
    have hok := List.all_eq_true.mp (List.all_eq_true.mp OMA_a076980_check2 u hum) v hvm
    have hb : (u == 54 && v == 57) = false := by
      cases h54 : u == 54 <;> cases h57 : v == 57 <;> simp_all
    simp only [OMA_a076980_ok, hu', hv', hb, decide_eq_true hu, decide_eq_true huv, Bool.and_self,
      Bool.not_false, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hok
    exact hok
  · omega
