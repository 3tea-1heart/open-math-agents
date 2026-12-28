import OMAReductions.R_mo_209664_R2_H2_R1

/-!
For a tail starting after at most 300 bits, no period up to 2048
survives comparison at positions 301 through 316. Two integer square
roots certify all the bits up to position 2364. The remaining cases
concern odd periods and even periods that cannot be halved.

Source: https://mathoverflow.net/questions/209664
-/

namespace OMA.R_mo_209664_R2_H2_R1_H1_R1

open OMA.S_mo_209664

def H1 : Prop :=
  let b := fun i : ℕ =>
    Nat.sqrt ((2 ^ i) ^ 2 * 2) % 2 = Nat.sqrt ((2 ^ i) ^ 2 * 3) % 2
  ∀ q : ℕ, 2048 < 2 * q + 1 → ¬ ∀ i ≥ 301, b i ↔ b (i + (2 * q + 1))

def H2 : Prop :=
  let b := fun i : ℕ =>
    Nat.sqrt ((2 ^ i) ^ 2 * 2) % 2 = Nat.sqrt ((2 ^ i) ^ 2 * 3) % 2
  ∀ q : ℕ, 2048 < 2 * q → (¬ ∀ i ≥ 301, b i ↔ b (i + q)) →
    ¬ ∀ i ≥ 301, b i ↔ b (i + 2 * q)

theorem scaled_root (a i : ℕ) :
    ⌊(2 : ℝ) ^ i * Real.sqrt a⌋₊ = Nat.sqrt ((2 ^ i) ^ 2 * a) := by
  rw [← Real.nat_floor_real_sqrt_eq_nat_sqrt]
  push_cast
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

theorem extract_bit {m i : ℕ} (a : ℕ) (hi : i ≤ m) :
    digit (Real.sqrt a) i = Nat.sqrt ((2 ^ m) ^ 2 * a) / 2 ^ (m - i) % 2 := by
  rw [digit, ← scaled_root, ← Nat.floor_div_natCast]
  have h : (2 : ℝ) ^ m = 2 ^ i * 2 ^ (m - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  push_cast
  rw [h, mul_right_comm, mul_div_cancel_right₀ _ (by positivity)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem mismatch :
    ∀ p : Fin 2048, ∃ t : Fin 16,
      let bit := fun a i : ℕ => Nat.sqrt ((2 ^ 2364) ^ 2 * a) / 2 ^ (2364 - i) % 2
      let same := fun i => bit 2 i = bit 3 i
      ¬ (same (301 + t.val) ↔ same (301 + t.val + (p.val + 1))) := by
  let root := fun a : ℕ =>
    (fun x : ℕ => (x + (2 ^ 2364) ^ 2 * a / x) / 2)^[13] (2 ^ 2365)
  have h2 : root 2 = Nat.sqrt ((2 ^ 2364) ^ 2 * 2) := by
    apply Nat.eq_sqrt'.mpr
    unfold root
    decide +kernel
  have h3 : root 3 = Nat.sqrt ((2 ^ 2364) ^ 2 * 3) := by
    apply Nat.eq_sqrt'.mpr
    unfold root
    decide +kernel
  dsimp only
  rw [← h2, ← h3]
  unfold root
  decide +kernel

theorem short_period {p : ℕ} (hp : 0 < p) (h : p ≤ 2048)
    (period : ∀ i ≥ 301,
      (digit (Real.sqrt 2) i = digit (Real.sqrt 3) i) ↔
      (digit (Real.sqrt 2) (i + p) = digit (Real.sqrt 3) (i + p))) : False := by
  obtain ⟨t, ht⟩ := mismatch ⟨p - 1, by omega⟩
  dsimp only at ht
  rw [Nat.sub_add_cancel hp] at ht
  have he := period (301 + t.val) (by omega)
  have lo : 301 + t.val ≤ 2364 := by omega
  have hi : 301 + t.val + p ≤ 2364 := by omega
  have e2 := extract_bit 2 lo
  have e3 := extract_bit 3 lo
  have f2 := extract_bit 2 hi
  have f3 := extract_bit 3 hi
  norm_num only [Nat.cast_ofNat] at e2 e3 f2 f3
  rw [e2, e3, f2, f3] at he
  exact ht he

theorem main : H1 → H2 → OMA.R_mo_209664_R2_H2_R1.H1 := by
  intro oddCase evenCase N p hN hp _ _ hper
  let b := fun i : ℕ =>
    Nat.sqrt ((2 ^ i) ^ 2 * 2) % 2 = Nat.sqrt ((2 ^ i) ^ 2 * 3) % 2
  have agree (i : ℕ) : b i ↔ digit (Real.sqrt 2) i = digit (Real.sqrt 3) i := by
    unfold b digit
    rw [← scaled_root, ← scaled_root]
    norm_num only [Nat.cast_ofNat]
  have exists_period : ∃ k : ℕ, 0 < k ∧ ∀ i ≥ 301, b i ↔ b (i + k) := by
    refine ⟨p, hp, fun i hi => ?_⟩
    rw [agree, agree]
    have he := hper (i - 1) (by omega)
    rw [show i - 1 + p + 1 = i + p by omega, show i - 1 + 1 = i by omega] at he
    exact he
  classical
  let k := Nat.find exists_period
  have spec : 0 < k ∧ ∀ i ≥ 301, b i ↔ b (i + k) := Nat.find_spec exists_period
  obtain ⟨hk, per⟩ := spec
  have large : 2048 < k := by
    by_contra! h
    apply short_period hk h
    intro i hi
    rw [← agree, ← agree]
    exact per i hi
  by_cases e : k = 2 * (k / 2)
  · have half : ¬ ∀ i ≥ 301, b i ↔ b (i + k / 2) := by
      intro half
      have hmin : k ≤ k / 2 := Nat.find_min' exists_period ⟨by omega, half⟩
      omega
    apply evenCase (k / 2) (by omega) half
    rw [← e]
    exact per
  · apply oddCase (k / 2) (by omega)
    rw [show 2 * (k / 2) + 1 = k by omega]
    exact per

end OMA.R_mo_209664_R2_H2_R1_H1_R1
