import OMAReductions.R_OeisA53000_conjecture_R1_H2_R1_H2_R1

/-
The single prime 400000301 lies in (x, x + 1854] for every x in (400000000, 400000300].
Primality is certified via Lucas's primality test (Mathlib's lucas_primality).
-/

private def powMod (a : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | e + 1, m =>
    let half := powMod a ((e + 1) / 2) m
    let sq := (half * half) % m
    if (e + 1) % 2 = 0 then sq else (sq * a) % m
termination_by e _ => e

private lemma powMod_eq (a e m : ℕ) : powMod a e m = a ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    cases e with
    | zero => simp [powMod]
    | succ e =>
      rw [powMod]
      have hlt : (e + 1) / 2 < e + 1 := Nat.div_lt_self (Nat.succ_pos e) (by decide)
      rw [ih ((e + 1) / 2) hlt]
      set q := (e + 1) / 2
      have hsq : a ^ q % m * (a ^ q % m) % m = a ^ (2 * q) % m := by
        rw [← Nat.mul_mod, ← pow_add, two_mul]
      by_cases heven : (e + 1) % 2 = 0
      · simp only [heven, ↓reduceIte]
        have heq : 2 * q = e + 1 := by omega
        rw [hsq, heq]
      · simp only [heven, ↓reduceIte]
        have heq : 2 * q + 1 = e + 1 := by omega
        rw [hsq, Nat.mod_mul_mod, ← pow_succ, heq]

private lemma zmod_pow_eq_one_iff (p a e : ℕ) [NeZero p] (hp : 1 < p) :
    ((a : ZMod p) ^ e = 1) ↔ (powMod a e p = 1) := by
  rw [powMod_eq, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff']
  rw [Nat.mod_eq_of_lt hp]


private lemma prime_400000301 : Nat.Prime 400000301 := by
  apply lucas_primality 400000301 ((2 : ℕ) : ZMod 400000301)
  · change ((2 : ℕ) : ZMod 400000301) ^ 400000300 = 1
    rw [zmod_pow_eq_one_iff 400000301 2 400000300 (by decide)]
    decide +kernel
  · intro q hq hqdvd
    change q ∣ 400000300 at hqdvd
    have hmem : q ∈ ([2, 5, 7, 139, 4111] : List ℕ) := by
      have hprod : (400000300 : ℕ) = 2 ^ 2 * 5 ^ 2 * 7 * 139 * 4111 := by norm_num
      rw [hprod] at hqdvd
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hq.dvd_mul.1 hqdvd with h | h
      · rcases hq.dvd_mul.1 h with h | h
        · rcases hq.dvd_mul.1 h with h | h
          · rcases hq.dvd_mul.1 h with h | h
            · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 (hq.dvd_of_dvd_pow h))
            · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 (hq.dvd_of_dvd_pow h)))
          · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h))))
    change ((2 : ℕ) : ZMod 400000301) ^ (400000300 / q) ≠ 1
    intro h
    rw [zmod_pow_eq_one_iff 400000301 2 (400000300 / q) (by decide)] at h
    fin_cases hmem <;> exact absurd h (by decide +kernel)

theorem OMA.solution : OMA.R_OeisA53000_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro x hlo hhi _
  exact ⟨400000301, prime_400000301, by omega, by omega⟩
