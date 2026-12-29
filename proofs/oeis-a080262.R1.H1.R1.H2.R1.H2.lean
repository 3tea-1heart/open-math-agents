import OMAReductions.R_oeis_a080262_R1_H1_R1_H2_R1

/-!
Proof of `H2` (Euler 1738, even base), written from scratch.

If `a ^ 3 + 1 = c ^ 2` with `a = 2 w`, then `c = ±(4 v + 1)` and `v (2 v + 1) = w ^ 3`. The two
coprime factors are cubes, and Euler's theorem on `x ^ 3 + y ^ 3 = 2 z ^ 3` gives `2 v + 1 = -1`,
hence `w = 1` and `a = 2`, `a ^ 3 = 2 ^ 3`.

Euler's theorem is proved by descent. With `x = a + b`, `y = a - b` (both odd and coprime) one gets
`a (a ^ 2 + 3 b ^ 2) = z ^ 3`. The cube lemma (if `a ^ 2 + 3 b ^ 2` is a cube, `a, b` coprime of
opposite parity and `3 ∤ a`, then `a + b √-3 = (s + t √-3) ^ 3`) is proved in `𝓞 ℚ(ζ₃)`: Mathlib's
`IsCyclotomicExtension.Rat.three_pid` and `Units.mem` (six units), with `a + b √-3` and its
conjugate coprime; the units `±η, ±η²` are excluded by parity. In both cases of the descent one
finds coprime `u, v` of opposite parity with `u (u - v) (u + v)` a cube, so that the three factors
are cubes and give a solution with smaller `|z|`.
-/

namespace OMA.P_oeis_a080262_R1_H1_R1_H2_R1_H2

/-- From `γ ^ 3 = α` in coordinates (`γ = p + q η`, `α = (a + b) + 2 b η`), choose the
associate of `γ` with even `η`-coordinate and read off `a + b √-3 = (s + t √-3) ^ 3`. -/
theorem param (a b p q : ℤ) (h1 : a + b = p ^ 3 + q ^ 3 - 3 * p * q ^ 2)
    (h2 : 2 * b = 3 * p ^ 2 * q - 3 * p * q ^ 2) :
    ∃ s t : ℤ, a = s * ((s - 3 * t) * (s + 3 * t)) ∧ b = 3 * (t * ((s - t) * (s + t))) := by
  rcases Int.even_or_odd q with ⟨k, rfl⟩ | ⟨l, rfl⟩
  · refine ⟨p - k, k, ?_, ?_⟩ <;> linarith
  rcases Int.even_or_odd p with ⟨j, rfl⟩ | ⟨i, rfl⟩
  · refine ⟨2 * l + 1 - j, -j, ?_, ?_⟩ <;> linarith
  · refine ⟨-(i + l + 1), i - l, ?_, ?_⟩ <;> linarith

open NumberField IsCyclotomicExtension.Rat.Three in
/-- The cube lemma (Euler): if `a² + 3b²` is a cube, `a, b` coprime of opposite parity and
`3 ∤ a`, then `a + b √-3 = (s + t √-3) ^ 3`. Proved in `𝓞 ℚ(ζ₃)`, a PID with six units. -/
theorem CL (a b m : ℤ) (hab : IsCoprime a b) (hodd : Odd (a + b)) (h3 : IsCoprime 3 a)
    (hm : a ^ 2 + 3 * b ^ 2 = m ^ 3) :
    ∃ s t : ℤ, a = s * ((s - 3 * t) * (s + 3 * t)) ∧ b = 3 * (t * ((s - t) * (s + t))) ∧
      IsCoprime s t ∧ Odd (s + t) := by
  suffices ∃ s t : ℤ, a = s * ((s - 3 * t) * (s + 3 * t)) ∧ b = 3 * (t * ((s - t) * (s + t))) by
    obtain ⟨s, t, rfl, rfl⟩ := this
    refine ⟨s, t, rfl, rfl, hab.of_mul_left_left.of_mul_right_right.of_mul_right_left, ?_⟩
    simp [← Int.not_even_iff_odd, parity_simps] at hodd ⊢
    tauto
  let K := CyclotomicField 3 ℚ
  have : IsCyclotomicExtension {3} ℚ K := CyclotomicField.isCyclotomicExtension 3 ℚ
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  have : IsPrincipalIdealRing (𝓞 K) := IsCyclotomicExtension.Rat.three_pid K
  obtain ⟨η, hη⟩ : ∃ η, η = hζ.toInteger := ⟨_, rfl⟩
  have hη2 : η ^ 2 + η + 1 = 0 := hη ▸ eta_sq_add_eta_add_one hζ
  have hw : (1 + 2 * η) ^ 2 = -3 := by linear_combination 4 * hη2
  have hprod : (a + b * (1 + 2 * η)) * (a - b * (1 + 2 * η)) = m ^ 3 := by
    rw [← Int.cast_pow, ← hm]
    push_cast
    linear_combination -b ^ 2 * hw
  have hcop : IsCoprime (a + b * (1 + 2 * η)) (a - b * (1 + 2 * η)) := by
    have c1 : IsCoprime (a : 𝓞 K) (1 + 2 * η) := by
      rw [← IsCoprime.pow_right_iff two_pos, hw]
      simpa using (h3.symm.map (Int.castRingHom (𝓞 K))).neg_right
    have c2 : IsCoprime (a + b * (1 + 2 * η)) 2 := by
      have h2 : IsCoprime (m ^ 3) 2 := by
        have := congrArg Even hm
        rw [Int.isCoprime_two_right]
        simp [← Int.not_even_iff_odd, parity_simps, show ¬Even (3 : ℤ) by decide] at this hodd ⊢
        tauto
      have := h2.map (Int.castRingHom (𝓞 K))
      rw [map_pow, eq_intCast, ← hprod] at this
      simpa using this.of_mul_left_left
    have c3 : IsCoprime (a + b * (1 + 2 * η)) a := by
      simpa [add_comm] using (((hab.map (Int.castRingHom (𝓞 K))).mul_right c1).add_mul_left_right 1).symm
    convert (c2.mul_right c3).add_mul_left_right (-1) using 1
    ring
  obtain ⟨d, μ, hμ⟩ := exists_associated_pow_of_mul_eq_pow' hcop hprod
  obtain ⟨f, hf, rfl⟩ := hζ.integralPowerBasis.exists_eq_aeval d
  simp [Nat.totient_prime Nat.prime_three] at hf
  obtain ⟨q, p, rfl⟩ :=
    Polynomial.exists_eq_X_add_C_of_natDegree_le_one (show f.natDegree ≤ 1 by omega)
  simp [← hη] at hμ
  obtain ⟨x, y, hu, hxy⟩ : ∃ x y : ℤ, (μ : 𝓞 K) = x + y * η ∧ (y = 0 ∧ (x = 1 ∨ x = -1) ∨ Odd y) := by
    have h := Units.mem hζ μ
    simp at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨1, 0, by simp, by decide⟩, ⟨-1, 0, by simp, by decide⟩, ⟨0, 1, by simp [hη], by decide⟩,
      ⟨0, -1, by simp [hη], by decide⟩, ⟨-1, -1, by simp [← hη]; linear_combination hη2, by decide⟩,
      ⟨1, 1, by simp [← hη]; linear_combination -hη2, by decide⟩]
  have uniq : ∀ A B : ℤ, A + B * η = 0 → A = 0 ∧ B = 0 := fun A B h => by
    have h2 : A ^ 2 - A * B + B ^ 2 = 0 := (Int.cast_eq_zero (α := 𝓞 K)).mp (by
      push_cast
      linear_combination (A + B * η ^ 2) * h - (A * B + B ^ 2 * (η - 1)) * hη2)
    have : A ^ 2 = 0 ∧ B ^ 2 = 0 := by
      constructor <;> nlinarith [sq_nonneg (2 * B - A), sq_nonneg (2 * A - B), sq_nonneg A, sq_nonneg B]
    simpa using this
  obtain ⟨h1, h2⟩ := uniq ((p ^ 3 + q ^ 3 - 3 * p * q ^ 2) * x - (3 * p ^ 2 * q - 3 * p * q ^ 2) * y - (a + b))
    ((p ^ 3 + q ^ 3 - 3 * p * q ^ 2) * y + (3 * p ^ 2 * q - 3 * p * q ^ 2) * (x - y) - 2 * b) (by
      rw [hu] at hμ
      push_cast
      linear_combination hμ - ((3 * p ^ 2 * q - 3 * p * q ^ 2) * y +
        (3 * p * q ^ 2 + q ^ 3 * (η - 1)) * (x + y * η)) * hη2)
  rcases hxy with ⟨rfl, rfl | rfl⟩ | hy
  · exact param a b p q (by linarith) (by linarith)
  · exact param a b (-p) (-q) (by linarith) (by linarith)
  have e1 := congrArg Even h1
  have e2 := congrArg Even h2
  simp [← Int.not_even_iff_odd, parity_simps] at e1 e2 hy hodd
  tauto

/-- Euler: `x ^ 3 + y ^ 3 = 2 z ^ 3` with `z ≠ 0` and `x, y` coprime forces `x = y`. By descent:
with `x = a + b`, `y = a - b` one has `a (a ^ 2 + 3 b ^ 2) = z ^ 3`; the cube lemma applied to
`a ^ 2 + 3 b ^ 2` (or to `b ^ 2 + 3 c ^ 2` when `a = 3 c`) gives three pairwise coprime cubes,
which form a smaller solution. -/
theorem euler (x y z : ℤ) (hz : z ≠ 0) (hc : IsCoprime x y) (h : x ^ 3 + y ^ 3 = 2 * z ^ 3) :
    x = y := by
  by_contra hxy
  have hE : Even (x ^ 3 + y ^ 3) := h ▸ even_two_mul _
  simp [Int.even_add, parity_simps] at hE
  have hx : ¬ Even x := fun hx =>
    Int.prime_two.not_isUnit (hc.isUnit_of_dvd' hx.two_dvd (hE.mp hx).two_dvd)
  obtain ⟨a, ha⟩ : Even (x + y) := Int.even_add.mpr hE
  obtain ⟨b, rfl⟩ : ∃ b, x = a + b := ⟨x - a, by ring⟩
  obtain rfl : y = a - b := by linarith
  have hoddx : Odd (a + b) := Int.not_even_iff_odd.mp hx
  have hab : IsCoprime a b := let ⟨u, v, e⟩ := hc; ⟨u + v, u - v, by linear_combination e⟩
  have hb0 : b ≠ 0 := by rintro rfl; simp at hxy
  have hkey : a * (a ^ 2 + 3 * b ^ 2) = z ^ 3 := by linarith
  have ha0 : a ≠ 0 := by rintro rfl; exact hz (by simpa using hkey.symm)
  obtain ⟨u, v, r, huv, hodd, h0, hr, hlt⟩ : ∃ u v r : ℤ, IsCoprime u v ∧ Odd (u + v) ∧ u * v ≠ 0 ∧
      u * ((u - v) * (u + v)) = r ^ 3 ∧ u.natAbs < (z ^ 3).natAbs := by
    by_cases h3 : (3 : ℤ) ∣ a
    · obtain ⟨c, rfl⟩ := h3
      have h3b : IsCoprime 3 b := hab.of_mul_left_left
      obtain ⟨w, rfl⟩ : (3 : ℤ) ∣ z :=
        Int.prime_three.dvd_of_dvd_pow (n := 3) ⟨c * (9 * c ^ 2 + 3 * b ^ 2), by linarith⟩
      have hk2 : c * (b ^ 2 + 3 * c ^ 2) = 3 * w ^ 3 := by linarith
      obtain ⟨d, rfl⟩ : (3 : ℤ) ∣ c :=
        ((h3b.pow_right (n := 2)).add_mul_left_right (c ^ 2)).dvd_of_dvd_mul_right ⟨_, hk2⟩
      have hk3 : d * (b ^ 2 + 3 * (3 * d) ^ 2) = w ^ 3 := by linarith
      have hdb : IsCoprime d b := hab.of_mul_left_right.of_mul_left_right
      obtain ⟨⟨r, hr⟩, m, hm⟩ := Int.eq_pow_of_mul_eq_pow_odd
        (show IsCoprime d (b ^ 2 + 3 * (3 * d) ^ 2) by
          convert (hdb.pow_right (n := 2)).add_mul_left_right (27 * d) using 1; exacts [rfl, by ring])
        (by decide : Odd 3) hk3
      obtain ⟨s, t, hbs, hdt, hst, hodd⟩ := CL b (3 * d) m hab.of_mul_left_right.symm
        (by rw [Int.odd_iff] at *; omega) h3b hm
      have hd : d = t * ((s - t) * (s + t)) := by linarith
      refine ⟨t, s, -r, hst.symm, by rwa [add_comm],
        mul_ne_zero (left_ne_zero_of_mul (hd.symm.trans_ne (by omega : d ≠ 0)))
          (left_ne_zero_of_mul (hbs.symm.trans_ne hb0)), by linear_combination hd - hr, ?_⟩
      have hw0 : w ^ 3 ≠ 0 := pow_ne_zero 3 (by omega)
      have := Int.natAbs_le_of_dvd_ne_zero ((Dvd.intro _ hd.symm).trans (Dvd.intro _ hk3)) hw0
      have : ((3 * w) ^ 3).natAbs = 27 * (w ^ 3).natAbs := by rw [mul_pow, Int.natAbs_mul]; rfl
      omega
    · have h3a : IsCoprime 3 a := Int.prime_three.coprime_iff_not_dvd.mpr h3
      obtain ⟨⟨r, hr⟩, m, hm⟩ := Int.eq_pow_of_mul_eq_pow_odd
        (show IsCoprime a (a ^ 2 + 3 * b ^ 2) by
          convert (h3a.symm.mul_right (hab.pow_right (n := 2))).add_mul_left_right a using 1; exacts [rfl, by ring])
        (by decide : Odd 3) hkey
      obtain ⟨s, t, has, hbt, hst, hodd⟩ := CL a b m hab hoddx h3a hm
      rw [has] at h3a
      refine ⟨s, 3 * t, r, h3a.of_mul_right_left.symm.mul_right hst, by rw [Int.odd_iff] at *; omega,
        mul_ne_zero (left_ne_zero_of_mul (has.symm.trans_ne ha0)) (mul_ne_zero three_ne_zero
          (left_ne_zero_of_mul (right_ne_zero_of_mul (hbt.symm.trans_ne hb0)))),
        has.symm.trans hr, ?_⟩
      rw [← hkey, Int.natAbs_mul]
      exact (Int.natAbs_le_of_dvd_ne_zero (Dvd.intro _ has.symm) ha0).trans_lt
        (lt_mul_of_one_lt_right (Int.natAbs_pos.mpr ha0)
          (by have := sq_pos_of_ne_zero hb0; have := sq_nonneg a; omega))
  have c1 : IsCoprime u (u - v) := by simpa [neg_add_eq_sub] using huv.neg_right.add_mul_left_right 1
  have c2 : IsCoprime u (u + v) := by simpa [add_comm] using huv.add_mul_left_right 1
  have c3 : IsCoprime (u - v) (u + v) := by
    have h2 : IsCoprime (u - v) 2 := Int.isCoprime_two_right.mpr (by rw [Int.odd_iff] at *; omega)
    convert (h2.mul_right c1.symm).add_mul_left_right (-1) using 1
    exacts [rfl, by ring]
  obtain ⟨⟨C, hC⟩, D, hD⟩ :=
    Int.eq_pow_of_mul_eq_pow_odd (c1.mul_right c2) (by decide : Odd 3) hr
  obtain ⟨⟨A, hA⟩, B, hB⟩ := Int.eq_pow_of_mul_eq_pow_odd c3 (by decide : Odd 3) hD
  have : C.natAbs < z.natAbs := lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _)
    (by rwa [← Int.natAbs_pow, ← Int.natAbs_pow, ← hC])
  have e := euler A B C (by rintro rfl; apply left_ne_zero_of_mul h0; simpa using hC)
    ((IsCoprime.pow_iff three_pos three_pos).mp (by rwa [← hA, ← hB])) (by linarith)
  exact right_ne_zero_of_mul h0 (by rw [e] at hA; linarith)
termination_by z.natAbs

end OMA.P_oeis_a080262_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a080262_R1_H1_R1_H2_R1.H2 :=
by
  rintro a c ha ⟨w, rfl⟩ hnp hac
  apply hnp
  zify at hac
  obtain ⟨v, hv⟩ : ∃ v : ℤ, (4 * v + 1) ^ 2 = (c : ℤ) ^ 2 := by
    obtain ⟨k, hk⟩ : Odd (c : ℤ) :=
      (Int.odd_pow.mp ⟨4 * w ^ 3, by linarith⟩).resolve_right two_ne_zero
    rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
    exacts [⟨j, by rw [hk]; ring⟩, ⟨-j - 1, by rw [hk]; ring⟩]
  have hvw : v * (2 * v + 1) = (w : ℤ) ^ 3 := by linarith
  obtain ⟨⟨R, hR⟩, S, hS⟩ := Int.eq_pow_of_mul_eq_pow_odd
    (⟨-2, 1, by ring⟩ : IsCoprime v (2 * v + 1)) (by decide : Odd 3) hvw
  have hR0 : R ≠ 0 := by
    rintro rfl
    have : (0 : ℤ) < w ^ 3 := pow_pos (by omega) 3
    simp [← hvw, hR] at this
  have e := OMA.P_oeis_a080262_R1_H1_R1_H2_R1_H2.euler S (-1) R hR0 isCoprime_one_right.neg_right
    (by linarith)
  have hv' : v = -1 := by rw [e] at hS; linarith
  have : w ^ 3 = 1 := by zify; rw [← hvw, hv']; norm_num
  obtain rfl : w = 1 := (Nat.pow_eq_one.mp this).resolve_right three_ne_zero
  exact ⟨3, rfl⟩
