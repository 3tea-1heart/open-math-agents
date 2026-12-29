import OMAStatements.S_mo_358583_c2

namespace OMA.P_mo_358583_c2
open OMA.S_mo_358583_c2

lemma general (a b : ℤ) (p n : ℕ) (hp : p.Prime) (hab : ¬ (p : ℤ) ∣ a * b) (hn : 1 ≤ n)
    (hd : a ∣ (p : ℤ) ^ n - 1) : IsSmallestSolution a b p (explicitForm a b p n) := by
  obtain ⟨k, hk⟩ := hd
  have ha : a ≠ 0 := by rintro rfl; simp at hab
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hkQ : (p : ℚ) ^ n - 1 = a * k := by exact_mod_cast hk
  have e1 : (b : ℚ) * (1 - (p : ℚ) ^ n) / a = ((-(b * k) : ℤ) : ℚ) := by
    rw [div_eq_iff haQ]; push_cast; linear_combination (-(b : ℚ)) * hkQ
  have e2 : (b : ℚ) * (1 - (p : ℚ) ^ n) / (a * p) = ((-(b * k) : ℤ) : ℚ) / ((p : ℕ) : ℚ) := by
    rw [← div_div, e1]
  have hsol : a * (-(b * k)) ≡ b [ZMOD p] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    have h1 : (p : ℤ) ∣ (p : ℤ) ^ n := dvd_pow_self _ (by omega)
    have h2 : a * (-(b * k)) - b = (p : ℤ) ^ n * (-b) := by linear_combination b * hk
    rw [h2]; exact h1.mul_right _
  have hx : a * (-(b * k) % (p : ℤ)) ≡ b [ZMOD p] :=
    ((Int.mod_modEq _ _).mul_left a).trans hsol
  have h0 := Int.emod_nonneg (-(b * k)) hp0.ne'
  have h1 := Int.emod_lt_of_pos (-(b * k)) hp0
  refine ⟨-(b * k) % (p : ℤ), ?_, ?_, by omega, hx, ?_⟩
  · unfold explicitForm
    rw [e2, e1, Rat.floor_intCast_div_natCast, Int.emod_def]
    push_cast; ring
  · rcases h0.lt_or_eq with h | h
    · omega
    · exfalso
      rw [← h, mul_zero] at hx
      have := (Int.modEq_iff_dvd.mp hx)
      rw [sub_zero] at this
      exact hab (this.mul_left a)
  · intro y hy hy'
    have h3 := Int.modEq_iff_dvd.mp (hx.trans hy'.symm)
    rw [← mul_sub] at h3
    rcases hpp.dvd_or_dvd h3 with h | h
    · exact absurd (h.mul_right b) hab
    · have h4 : y % p = (-(b * k) % (p : ℤ)) % p := (Int.modEq_iff_dvd.mpr h).symm
      rw [Int.emod_emod_of_dvd _ dvd_rfl] at h4
      rw [← h4]
      have h5 := Int.emod_add_mul_ediv y p
      have h6 : 0 ≤ (p : ℤ) * (y / p) := mul_nonneg hp0.le (Int.ediv_nonneg (by omega) hp0.le)
      omega

lemma tot (a : ℤ) (p : ℕ) (hp : p.Prime) (h : ¬ (p : ℤ) ∣ a) :
    a ∣ (p : ℤ) ^ (Nat.totient a.natAbs) - 1 := by
  have hc : Nat.Coprime p a.natAbs := by
    rw [hp.coprime_iff_not_dvd]
    exact fun h' => h (Int.natCast_dvd.mpr h')
  have h1 := (Nat.ModEq.pow_totient hc).symm
  have h2 := (Nat.modEq_iff_dvd.mp h1)
  push_cast at h2
  simpa using h2

end OMA.P_mo_358583_c2

open OMA.S_mo_358583_c2 OMA.P_mo_358583_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_358583_c2.main := by
  refine ⟨?_, general, ?_⟩
  · intro a b p hp hab
    have ha : a ≠ 0 := by rintro rfl; simp at hab
    exact general a b p _ hp hab (Nat.totient_pos.mpr (Int.natAbs_pos.mpr ha))
      (tot a p hp fun h => hab (h.mul_right b))
  · intro p hp h5
    have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
    have h2 : ¬ 2 ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega
    have h3 : ¬ 3 ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
    constructor
    · have hr : p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11 ∨ p % 24 = 13 ∨ p % 24 = 17 ∨
          p % 24 = 19 ∨ p % 24 = 23 := by omega
      have hq : p = 24 * (p / 24) + p % 24 := by omega
      generalize p / 24 = q at hq
      have key : ∀ r : ℕ, p = 24 * q + r → (24 : ℤ) ∣ (r : ℤ) ^ 2 - 1 →
          (24 : ℤ) ∣ (p : ℤ) ^ 2 - 1 := by
        rintro r h ⟨c, hc⟩
        refine ⟨24 * q ^ 2 + 2 * q * r + c, ?_⟩
        rw [h]; push_cast; linear_combination hc
      apply key _ hq
      rcases hr with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
    · unfold explicitForm
      have hf : ⌊((-1 : ℤ) : ℚ) * (1 - (p : ℚ) ^ 2) / (((24 : ℤ) : ℚ) * p)⌋ = ⌊(p : ℚ) / 24⌋ := by
        have e : ⌊(p : ℚ) / 24⌋ = ((p / 24 : ℕ) : ℤ) := by
          have := Rat.floor_intCast_div_natCast (p : ℤ) 24
          push_cast at this ⊢
          exact this
        rw [e, Int.floor_eq_iff]
        have hq : p = 24 * (p / 24) + p % 24 := by omega
        have hr1 : 1 ≤ p % 24 := by omega
        have hr2 : p % 24 < 24 := by omega
        generalize p / 24 = q at hq ⊢
        generalize p % 24 = r at hq hr1 hr2
        have hqQ : (p : ℚ) = 24 * q + r := by exact_mod_cast hq
        have r1 : (1 : ℚ) ≤ r := by exact_mod_cast hr1
        have r2 : (r : ℚ) < 24 := by exact_mod_cast hr2
        have p1 : (1 : ℚ) ≤ p := by exact_mod_cast hp.one_lt.le
        push_cast
        constructor
        · rw [le_div_iff₀ (by positivity)]; nlinarith
        · rw [div_lt_iff₀ (by positivity)]; nlinarith
      rw [hf]; push_cast; ring
