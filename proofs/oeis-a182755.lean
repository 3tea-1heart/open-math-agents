import OMAStatements.S_oeis_a182755

-- Problem: A182755: Expansion of (1+35*x)/(1-90*x^2).
-- Upstream: formal-conjectures statements/oeis-a182755.lean:0 (declaration OMA.S_oeis_a182755.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)

open OMA.S_oeis_a182755

private lemma a_eq (k : ℕ) : a (2 * k + 1) = 90 ^ k ∧ a (2 * k + 2) = 35 * 90 ^ k := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    exact ⟨by change 90 * a (2 * k + 1) = _; rw [ih.1]; ring,
      by change 90 * a (2 * k + 2) = _; rw [ih.2]; ring⟩

private lemma step_case {A B D R F U c : ℕ}
    (hAB : A * B = D * F) (hSum : A + B = R * F)
    (h130 : (A + B) * (A + U) * (B + U) = 130 * (A * B * U))
    (hBU : B < U) (hF : 0 < F) (hR : R ≠ 0) (hRAB : R * A * B ≠ 0) (hc : 0 < c)
    (hcert : ∀ q ∈ Nat.divisors R, ∀ p ∈ Nat.divisors (R * A * B),
      B * q < p → p < U * q → ¬ D * q * p ∣ R * (A * q + p) * (B * q + p)) :
    IsLeast {h : ℕ | B * c < h ∧
        A * c * (B * c) * h ∣ (A * c + B * c) * (A * c + h) * (B * c + h)} (U * c) ∧
    (A * c + B * c) * (A * c + U * c) * (B * c + U * c) =
      130 * (A * c * (B * c) * (U * c)) := by
  have heq : (A * c + B * c) * (A * c + U * c) * (B * c + U * c) =
      130 * (A * c * (B * c) * (U * c)) := by
    calc _ = (A + B) * (A + U) * (B + U) * c ^ 3 := by ring
      _ = 130 * (A * B * U) * c ^ 3 := by rw [h130]
      _ = _ := by ring
  refine ⟨⟨⟨Nat.mul_lt_mul_of_pos_right hBU hc, 130, by linarith⟩, fun h ⟨hlt, hd⟩ => ?_⟩, heq⟩
  by_contra hcon
  set g := Nat.gcd h c
  set p := h / g
  set q := c / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right h hc
  have hcop : Nat.Coprime p q := Nat.coprime_div_gcd_div_gcd hg
  have hp : p * g = h := Nat.div_mul_cancel (Nat.gcd_dvd_left h c)
  have hq : q * g = c := Nat.div_mul_cancel (Nat.gcd_dvd_right h c)
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun e => by simp [e] at hq; omega
  have hred : D * q * p ∣ R * (A * q + p) * (B * q + p) := by
    apply Nat.dvd_of_mul_dvd_mul_right (Nat.mul_pos (Nat.mul_pos hF hq0) (pow_pos hg 3))
    rw [show D * q * p * (F * q * g ^ 3) = A * c * (B * c) * h by
          calc _ = (D * F) * (q * g) ^ 2 * (p * g) := by ring
            _ = A * B * c ^ 2 * h := by rw [← hAB, hq, hp]
            _ = _ := by ring,
      show R * (A * q + p) * (B * q + p) * (F * q * g ^ 3) =
          (A * c + B * c) * (A * c + h) * (B * c + h) by
          calc _ = (R * F) * (q * g) * (A * (q * g) + p * g) * (B * (q * g) + p * g) := by ring
            _ = _ := by rw [← hSum, hq, hp]; ring]
    exact hd
  have hq' : q ∣ R * p ^ 2 := by
    have h1 := dvd_trans (show q ∣ D * q * p from ⟨D * p, by ring⟩) hred
    rw [show R * (A * q + p) * (B * q + p) = q * (R * A * B * q + R * (A + B) * p) + R * p ^ 2 by ring] at h1
    exact (Nat.dvd_add_right (dvd_mul_right q _)).mp h1
  have hp' : p ∣ R * A * B * q ^ 2 := by
    have h1 := dvd_trans (dvd_mul_left p (D * q)) hred
    rw [show R * (A * q + p) * (B * q + p) = p * (R * (A + B) * q + R * p) + R * A * B * q ^ 2 by ring] at h1
    exact (Nat.dvd_add_right (dvd_mul_right p _)).mp h1
  exact hcert q
    (Nat.mem_divisors.mpr ⟨(Nat.Coprime.pow_right 2 hcop.symm).dvd_of_dvd_mul_right hq', hR⟩)
    p (Nat.mem_divisors.mpr ⟨(Nat.Coprime.pow_right 2 hcop).dvd_of_dvd_mul_right hp', hRAB⟩)
    (Nat.lt_of_mul_lt_mul_right (show B * q * g < p * g by rw [mul_assoc, hq, hp]; exact hlt))
    (Nat.lt_of_mul_lt_mul_right (show p * g < U * q * g by rw [mul_assoc, hq, hp]; exact not_le.mp hcon))
    hred

theorem OMA.solution : type_of% @OMA.S_oeis_a182755.main := by
  intro n hn
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k + 3 ∨ n = 2 * k + 4 := ⟨(n - 3) / 2, by omega⟩
  · have ⟨h1, h2⟩ := a_eq k
    have h3 : a (2 * k + 3) = 90 * 90 ^ k := by change 90 * a (2 * k + 1) = _; rw [h1]
    rw [show 2 * k + 3 - 1 = 2 * k + 2 by omega, show 2 * k + 3 - 2 = 2 * k + 1 by omega, h1, h2, h3]
    simpa only [one_mul] using step_case (A := 1) (B := 35) (D := 35) (R := 36) (F := 1) (U := 90)
      (c := 90 ^ k) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      (pow_pos (by decide) k) (by decide +kernel)
  · have ⟨h1, h2⟩ := a_eq k
    have h3 : a (2 * k + 3) = 90 * 90 ^ k := by change 90 * a (2 * k + 1) = _; rw [h1]
    have h4 : a (2 * k + 4) = 3150 * 90 ^ k := by change 90 * a (2 * k + 2) = _; rw [h2]; ring
    rw [show 2 * k + 4 - 1 = 2 * k + 3 by omega, show 2 * k + 4 - 2 = 2 * k + 2 by omega, h2, h3, h4]
    exact step_case (A := 35) (B := 90) (D := 126) (R := 5) (F := 25) (U := 3150)
      (c := 90 ^ k) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      (pow_pos (by decide) k) (by decide +kernel)
