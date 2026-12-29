import FormalConjectures.OEIS.«103662»
import Mathlib

-- Reduction OeisA103662.conjecture.variants.a_40.R3 of Smallest power with base>1 and exponent $n$ without digit 0 — a 40
-- Credit: @dchaplinsky
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_OeisA103662_conjecture_variants_a_40_R3

/-!
Two simultaneous estimates for a search for a zeroless 40th power.
The exponent estimate below uses a rectangle of width 5^r and height 3^(r+2).
Group exponents by their residue modulo 5^r. The low r+2 digits stay fixed.
The next r+2 digits follow arithmetic progressions with distinct slopes.
Use the Fourier expansion on these high digits only. A complete period is
bounded by a weighted count of words, and the error uses a harmonic sum.

The earlier work of @Antamansid on weights for the last digits and Fourier
estimates for bases inspired this argument. Odd bases and multiples of ten
are excluded as in @subham-n's first reduction, with sources marked below.
-/
open Finset

/-- A bound for the number of bases left after testing two blocks of s decimal digits.
The proposed route splits by the exact power of two dividing the base and linearizes
the high block. Compare the estimate for exponents proved below. -/
def H1 : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∀ A : Finset ℕ,
    (∀ b ∈ A, b < 29^s) → (∀ b ∈ A, ¬ 5 ∣ b) →
    (∀ b ∈ A, ∀ j < 2*s, b^40 / 10^j % 10 ≠ 0) →
    (A.card:ℝ) ≤ 1000000000000 * (2368/100:ℝ)^s

/-- Test the higher digits only for survivors of the suffix test. The complete finite list
in each shell has a power saving in total size and on every fixed-odd-part slice. -/
def H2 : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∀ A : Finset ℕ,
    (∀ b : ℕ, b ∈ A ↔ 1 < b ∧ 29^(s-1) ≤ b ∧ b < 29^s ∧ 2 ∣ b ∧ ¬ 5 ∣ b ∧
      ∀ j < 2*(s+2), b^40 / 10^j % 10 ≠ 0) →
    (A.card:ℝ) ≤ 1000000000000 * (2368/100:ℝ)^s →
    (∀ m : ℕ, ¬ 2 ∣ m → ¬ 5 ∣ m → ∀ d : ℕ, ∀ J : Finset ℕ,
      (∀ k ∈ J, 15^d ≤ k ∧ k < 15^(d+1) ∧ 2^k*m ∈ A) →
      (J.card:ℝ) ≤ 12000 * (1221/100:ℝ)^(d+3)) →
    ∀ b ∈ A, ∃ j : ℕ, 2*(s+2) ≤ j ∧ 10^j ≤ b^40 ∧ b^40 / 10^j % 10 = 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/reductions/OeisA103662.conjecture.variants.a_40.R1.lean#L44-L62 (via LTS Wiki)
lemma zero_mem_digits_of_div_mod_zero {n k : ℕ}
    (hpos : 0 < n / 10 ^ k) (hdig : (n / 10 ^ k) % 10 = 0) :
    0 ∈ Nat.digits 10 n := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero, Nat.div_one] at hpos hdig
    rw [Nat.digits_def' (by decide) hpos]
    simp [hdig]
  | succ k ih =>
    have hdiv : n / 10 ^ (k + 1) = (n / 10) / 10 ^ k := by
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
    rw [hdiv] at hpos hdig
    have hn_pos : 0 < n := by
      by_contra h
      have hn0 : n = 0 := by omega
      subst hn0
      simp at hpos
    rw [Nat.digits_def' (by decide) hn_pos]
    exact List.mem_cons_of_mem _ (ih hpos hdig)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/reductions/OeisA103662.conjecture.variants.a_40.R1.lean#L64-L78 (via LTS Wiki)
lemma pow_40_mod_16_of_odd {b : ℕ} (h2 : ¬ (2 ∣ b)) : b ^ 40 % 16 = 1 := by
  have hcop : Nat.Coprime b 16 := by
    have h2cop : Nat.Coprime b 2 :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2 |>.symm
    have hpow : Nat.Coprime b (2 ^ 4) := h2cop.pow_right 4
    simpa using hpow
  have heuler : b ^ 8 ≡ 1 [MOD 16] := by
    have h := Nat.ModEq.pow_totient hcop
    have htot : Nat.totient 16 = 8 := by decide
    rwa [htot] at h
  have h40 : b ^ 40 ≡ 1 [MOD 16] := by
    have hpow := heuler.pow 5
    rw [← pow_mul, one_pow] at hpow
    exact hpow
  simpa [Nat.ModEq] using h40

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/reductions/OeisA103662.conjecture.variants.a_40.R1.lean#L80-L94 (via LTS Wiki)
lemma pow_40_mod_25_of_not_dvd_five {b : ℕ} (h5 : ¬ (5 ∣ b)) : b ^ 40 % 25 = 1 := by
  have hcop : Nat.Coprime b 25 := by
    have h5cop : Nat.Coprime b 5 :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 h5 |>.symm
    have hpow : Nat.Coprime b (5 ^ 2) := h5cop.pow_right 2
    simpa using hpow
  have heuler : b ^ 20 ≡ 1 [MOD 25] := by
    have h := Nat.ModEq.pow_totient hcop
    have htot : Nat.totient 25 = 20 := by decide
    rwa [htot] at h
  have h40 : b ^ 40 ≡ 1 [MOD 25] := by
    have hpow := heuler.pow 2
    rw [← pow_mul, one_pow] at hpow
    exact hpow
  simpa [Nat.ModEq] using h40

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/reductions/OeisA103662.conjecture.variants.a_40.R1.lean#L96-L103 (via LTS Wiki)
lemma zero_mem_digits_of_dvd_two_and_five {b : ℕ} (hb : 1 < b)
    (h2 : 2 ∣ b) (h5 : 5 ∣ b) : 0 ∈ Nat.digits 10 (b ^ 40) := by
  have h10 : 10 ∣ b := by omega
  have h10pow : 10 ∣ b ^ 40 := dvd_pow h10 (by decide)
  have hpos : 0 < b ^ 40 := by positivity
  refine zero_mem_digits_of_div_mod_zero (k := 0) ?_ ?_
  · simpa using hpos
  · simpa using Nat.mod_eq_zero_of_dvd h10pow

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/reductions/OeisA103662.conjecture.variants.a_40.R1.lean#L105-L116 (via LTS Wiki)
lemma zero_mem_digits_of_odd_not_dvd_five {b : ℕ} (hb : 1 < b)
    (h2 : ¬ (2 ∣ b)) (h5 : ¬ (5 ∣ b)) : 0 ∈ Nat.digits 10 (b ^ 40) := by
  have h16 : b ^ 40 % 16 = 1 := pow_40_mod_16_of_odd h2
  have h25 : b ^ 40 % 25 = 1 := pow_40_mod_25_of_not_dvd_five h5
  have h100 : b ^ 40 % 100 = 1 := by omega
  have hge : 100 ≤ b ^ 40 := by
    calc
      100 ≤ 2 ^ 40 := by decide
      _ ≤ b ^ 40 := Nat.pow_le_pow_left (by omega) 40
  refine zero_mem_digits_of_div_mod_zero (k := 1) ?_ ?_
  · omega
  · omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/reductions/OeisA103662.conjecture.variants.a_40.R1.lean#L118-L133 (via LTS Wiki)
lemma zero_mem_digits_of_odd_dvd_five {b : ℕ} (hb : 1 < b)
    (h2 : ¬ (2 ∣ b)) (h5 : 5 ∣ b) : 0 ∈ Nat.digits 10 (b ^ 40) := by
  have h16 : b ^ 40 % 16 = 1 := pow_40_mod_16_of_odd h2
  have h625_dvd : 625 ∣ b ^ 40 := by
    have h4 : 5 ^ 4 ∣ b ^ 4 := pow_dvd_pow_of_dvd h5 4
    have h40 : b ^ 4 ∣ b ^ 40 := pow_dvd_pow b (by decide)
    exact dvd_trans h4 h40
  have h625 : b ^ 40 % 625 = 0 := Nat.mod_eq_zero_of_dvd h625_dvd
  have h10000 : b ^ 40 % 10000 = 625 := by omega
  have hge : 10000 ≤ b ^ 40 := by
    calc
      10000 ≤ 2 ^ 40 := by decide
      _ ≤ b ^ 40 := Nat.pow_le_pow_left (by omega) 40
  refine zero_mem_digits_of_div_mod_zero (k := 3) ?_ ?_
  · omega
  · omega

open scoped ComplexConjugate BigOperators Real
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem rectangle (s m k : ℕ) (hm : ¬5 ∣ m) (hk : 2*(s+2) ≤ 40*k)
    (A : Finset ℕ) (inside : ∀ j ∈ A, j < 5^s * 3^(s+2))
    (ok : ∀ j ∈ A, ∀ i < 2*(s+2), ((2^(k+j)*m)^40 / 10^i % 10 ≠ 0)) :
    (A.card:ℝ) ≤ 12000 * (1221/100:ℝ)^(s+2) := by
  classical
  let ph160 (x : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * x) * Complex.I)
  let dig160 (x : ℝ) : ℂ := ∑ d ∈ Finset.range 9, ph160 ((d+1:ℝ) * x)
  let coef160 (s h : ℕ) : ℂ := ∏ j ∈ Finset.range s, dig160 (h / (10:ℝ)^(j+1))
  let free160 (s n : ℕ) : Prop := ∀ j < s, n / 10^j % 10 ≠ 0

  have dnOrth160 (x : ℝ) (k : ℕ) (hk : 0 < k) (lt : k < 10) :
      ∑ i ∈ range 10, ((ph160 ((x+i)/10))^k).re = 0 := by
    let ω := Complex.exp (2 * π * Complex.I / (↑(10:ℕ) : ℂ))
    have prim : IsPrimitiveRoot ω 10 := Complex.isPrimitiveRoot_exp 10 (by decide)
    have geom : (∑ i ∈ range 10, (ω^k)^i) = 0 := by
      rw [geom_sum_eq (prim.pow_ne_one_of_pos_of_lt hk.ne' lt), ← pow_mul,
        mul_comm k 10, pow_mul, prim.pow_eq_one, one_pow, sub_self, zero_div]
    have term (i : ℕ) : ph160 ((x+i)/10) ^ k = ph160 (x/10) ^ k * (ω^k)^i := by
      rw [← pow_mul, mul_comm k i, pow_mul, ← mul_pow]
      unfold ph160 ω
      rw [← Complex.exp_nat_mul _ i, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [← Complex.re_sum]
    simp_rw [term, ← mul_sum, geom, mul_zero, Complex.zero_re]

  have dnNorm160 (t : ℝ) : ‖ph160 t‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _

  have dnDigit160 (t : ℝ) : ‖dig160 t‖ = ‖∑ j ∈ range 9, ph160 t ^ j‖ := by
    have eq : dig160 t = ph160 t * ∑ j ∈ range 9, ph160 t ^ j := by
      unfold dig160
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← pow_succ']
      unfold ph160
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [eq, norm_mul, dnNorm160, one_mul]

  have dnStep160 (z : ℂ) (hz : ‖z‖ = 1) (m : ℕ) :
      ‖∑ j ∈ range (m+1), z^j‖^2 =
        ‖∑ j ∈ range m, z^j‖^2 + 1 + 2 * ∑ j ∈ range m, (z^(j+1)).re := by
    have sh : (∑ j ∈ range m, z^(j+1)) = z * ∑ j ∈ range m, z^j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => pow_succ' z j
    rw [sum_range_succ', pow_zero, Complex.sq_norm, Complex.normSq_add, Complex.normSq_one,
      map_one, mul_one, Complex.normSq_eq_norm_sq, ← Complex.re_sum, sh,
      norm_mul, hz, one_mul]

  have dnEnergy160 (x : ℝ) (m : ℕ) (hm : m < 10) :
      ∑ i ∈ range 10, ‖∑ j ∈ range m, ph160 ((x+i)/10) ^ j‖^2 = 10*(m:ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have zero : ∑ i ∈ range 10, ∑ j ∈ range m, (ph160 ((x+i)/10) ^ (j+1)).re = 0 := by
        rw [sum_comm]
        apply sum_eq_zero
        intro j hj
        have := mem_range.mp hj
        exact dnOrth160 _ _ (by omega) (by omega)
      simp_rw [dnStep160 _ (dnNorm160 _) m, sum_add_distrib, ← mul_sum]
      rw [zero, ih (by omega)]
      simp
      ring

  have dnScalar160 (c D : ℝ) (hc : c^2 ≤ 1) :
      36*D ≤ 3*(4-3*c)*D^2 + (4+3*c)*(7+9*c^2) := by
    have pos : 0 < 4-3*c := by nlinarith [sq_nonneg (c-1)]
    apply le_of_mul_le_mul_left _ pos
    nlinarith only [sq_nonneg ((4-3*c)*D-6), mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hc)]

  have dnWeight160 (z : ℂ) (hz : ‖z‖ = 1) :
      (1-z.re)*‖∑ j ∈ range 9, z^j‖^2 = 1-(z^9).re := by
    have id := congrArg Complex.normSq (geom_sum_mul z 9)
    have unit : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
    rw [Complex.normSq_mul, Complex.normSq_sub, Complex.normSq_sub, unit, map_pow,
      unit, one_pow, Complex.normSq_one, map_one, mul_one, mul_one,
      Complex.normSq_eq_norm_sq] at id
    linarith only [id]

  have dnPoint160 (z : ℂ) (hz : ‖z‖ = 1) :
      144*‖∑ j ∈ range 9, z^j‖ ≤ 12*‖∑ j ∈ range 9, z^j‖^2 + 220 +
        165*z.re + 72*(z^2).re + 27*(z^3).re - 36*(z^9).re := by
    have unit : z.re*z.re + z.im*z.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
    have le : z.re^2 ≤ 1 := by nlinarith [sq_nonneg z.im]
    have sq : (z^2).re = 2*z.re^2-1 := by
      rw [pow_two, Complex.mul_re]
      linarith only [unit]
    have cube : (z^3).re = 4*z.re^3-3*z.re := by
      rw [show z^3 = z*z*z by ring, Complex.mul_re, Complex.mul_re, Complex.mul_im]
      linarith only [congrArg (fun t => z.re*t) unit]
    linarith only [dnScalar160 _ ‖∑ j ∈ range 9, z^j‖ le, dnWeight160 z hz, sq, cube]

  have digitNorm160 (x : ℝ) :
      ∑ i ∈ Finset.range 10, ‖dig160 ((x+i)/10)‖ ≤ (23:ℝ) := by
    have point (i : ℕ) := dnPoint160 (ph160 ((x+i)/10)) (dnNorm160 _)
    have total := sum_le_sum (s := range 10) (fun i _ => point i)
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at total
    have first : ∑ i ∈ range 10, (ph160 ((x+i)/10)).re = 0 := by
      simpa using dnOrth160 x 1 (by decide) (by decide)
    rw [first, dnOrth160 x 2 (by decide) (by decide), dnOrth160 x 3 (by decide) (by decide),
      dnOrth160 x 9 (by decide) (by decide), dnEnergy160 x 9 (by decide),
      sum_const, card_range, nsmul_eq_mul] at total
    simp_rw [dnDigit160]
    linarith only [total]

  have dfAdd160 (x y : ℝ) : ph160 (x + y) = ph160 x * ph160 y := by
    unfold ph160
    rw [← Complex.exp_add]
    push_cast
    ring_nf

  have dfPow160 (x : ℝ) (i : ℕ) : ph160 x ^ i = ph160 (x * i) := by
    unfold ph160
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf

  have dfOne160 (x : ℝ) : ph160 x = 1 ↔ ∃ z : ℤ, x = z := by
    have hn : (2:ℂ) * π * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have eq : ph160 x = Complex.exp (x * (2 * (π:ℂ) * Complex.I)) := by
      unfold ph160
      push_cast
      ring_nf
    rw [eq, Complex.exp_eq_one_iff]
    simp only [mul_left_inj' hn, ← Complex.ofReal_intCast, Complex.ofReal_inj]

  -- The first s digit factors depend only on the frequency modulo 10^s.
  have dfCoef160 (s u i : ℕ) : coef160 s (u + 10^s*i) = coef160 s u := by
    unfold coef160
    refine prod_congr rfl fun j hj => ?_
    obtain ⟨k, hk⟩ : 10^(j+1) ∣ 10^s * i :=
      dvd_mul_of_dvd_left (pow_dvd_pow _ (mem_range.mp hj)) _
    rw [hk]
    push_cast
    rw [add_div, mul_div_cancel_left₀ _ (by positivity)]
    unfold dig160
    refine sum_congr rfl fun d _ => ?_
    rw [mul_add, dfAdd160, (dfOne160 (((d:ℝ)+1)*k)).mpr ⟨(d+1:ℤ)*k, by push_cast; rfl⟩, mul_one]

  have dfRange160 (g : ℕ → ℂ) (D b : ℕ) :
      (∑ h ∈ range (D*b), g h) = ∑ u ∈ range D, ∑ i ∈ range b, g (u + D*i) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.mul_succ, sum_range_add, ih, ← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_range_succ, add_comm u (D*b)]

  -- Orthogonality in the last frequency digit isolates the units digit of n.
  have dfGeo160 (d n : ℕ) (hd : d ∈ range 9) :
      (∑ i ∈ range 10, ph160 (((d:ℝ)+1-n)/10)^i) =
        if d+1 = n%10 then (10:ℂ) else 0 := by
    have eq : ph160 (((d:ℝ)+1-n)/10) = 1 ↔ d+1 = n%10 := by
      rw [dfOne160]
      constructor
      · rintro ⟨z, hz⟩
        have hh : (d:ℤ)+1-n = z*10 := by exact_mod_cast (div_eq_iff (by norm_num : (10:ℝ) ≠ 0)).mp hz
        have := mem_range.mp hd
        omega
      · intro he
        refine ⟨-((n/10:ℕ):ℤ), ?_⟩
        rw [div_eq_iff (by norm_num : (10:ℝ) ≠ 0)]
        exact_mod_cast (show (d:ℤ)+1-n = -((n/10:ℕ):ℤ)*10 by omega)
    split
    next h => simp [eq.mpr h]
    next h =>
      have pow : ph160 (((d:ℝ)+1-n)/10)^10 = 1 := by
        rw [dfPow160, dfOne160]
        refine ⟨(d:ℤ)+1-n, ?_⟩
        push_cast
        ring
      rw [geom_sum_eq (mt eq.mp h), pow, sub_self, zero_div]

  -- Split h = u + 10^s i. For a matching digit, the remaining phase uses n / 10.
  have dfTerm160 (s u n d : ℕ) (hd : d ∈ range 9) :
      (∑ i ∈ range 10,
        ph160 (((d:ℝ)+1)*((↑(u+10^s*i:ℕ):ℝ)/10^(s+1))) *
          ph160 (-(↑(u+10^s*i:ℕ):ℝ)*n/10^(s+1))) =
      if d+1 = n%10 then ph160 (-(u:ℝ)*(↑(n/10:ℕ):ℝ)/10^s) * 10 else 0 := by
    calc
      _ = ph160 (((d:ℝ)+1-n)*u/10^(s+1)) *
          ∑ i ∈ range 10, ph160 (((d:ℝ)+1-n)/10)^i := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [dfPow160, ← dfAdd160, ← dfAdd160]
        congr 1
        push_cast
        rw [pow_succ]
        field_simp
        ring
      _ = _ := by
        rw [dfGeo160 d n hd]
        split
        next h =>
          have eq : (d:ℝ)+1-n = -((n/10:ℕ):ℝ)*10 := by
            exact_mod_cast (show (d:ℤ)+1-n = -((n/10:ℕ):ℤ)*10 by omega)
          rw [eq, pow_succ]
          congr 2
          field_simp
        next => rw [mul_zero]

  have dfDigit160 (s u n : ℕ) :
      (∑ i ∈ range 10,
        dig160 ((↑(u+10^s*i:ℕ):ℝ)/10^(s+1)) *
          ph160 (-(↑(u+10^s*i:ℕ):ℝ)*n/10^(s+1))) =
      if n%10 = 0 then 0 else ph160 (-(u:ℝ)*(↑(n/10:ℕ):ℝ)/10^s) * 10 := by
    simp only [dig160, sum_mul]
    rw [sum_comm]
    trans ∑ d ∈ range 9,
      if d+1 = n%10 then ph160 (-(u:ℝ)*(↑(n/10:ℕ):ℝ)/10^s) * 10 else 0
    · exact sum_congr rfl (fun d hd => dfTerm160 s u n d hd)
    · split
      next h =>
        exact sum_eq_zero fun d _ => if_neg (by omega)
      next h =>
        rw [sum_eq_single_of_mem (n%10-1) (mem_range.mpr (by omega))]
        · rw [if_pos (by omega)]
        · intro d _ hd
          rw [if_neg (by omega)]

  have dfFree160 (s n : ℕ) :
      free160 (s+1) n ↔ n%10 ≠ 0 ∧ free160 s (n/10) := by
    constructor
    · intro h
      refine ⟨by simpa using h 0 (Nat.succ_pos s), ?_⟩
      intro j hj
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact h (j+1) (Nat.succ_lt_succ hj)
    · rintro ⟨h,hh⟩ (_|j) hj
      · simpa using h
      · rw [pow_succ', ← Nat.div_div_eq_div_mul]
        exact hh j (Nat.lt_of_succ_lt_succ hj)

  have digitFourier160 (s n : ℕ) [Decidable (free160 s n)] :
      (∑ h ∈ Finset.range (10^s), coef160 s h * ph160 (-(h:ℝ)*n/10^s)) =
        if free160 s n then (10:ℂ)^s else 0 := by
    classical
    induction s generalizing n with
    | zero => simp [free160, coef160, ph160]
    | succ s ih =>
      rw [pow_succ (10:ℕ), dfRange160]
      calc
        _ = ∑ u ∈ range (10^s), coef160 s u *
            (if n%10 = 0 then 0 else ph160 (-(u:ℝ)*(↑(n/10:ℕ):ℝ)/10^s) * 10) := by
          refine sum_congr rfl fun u _ => ?_
          rw [← dfDigit160 s u n, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          have eq : coef160 (s+1) (u+10^s*i) = coef160 s u *
              dig160 ((↑(u+10^s*i:ℕ):ℝ)/10^(s+1)) := by
            rw [← dfCoef160 s u i]
            exact prod_range_succ _ _
          rw [eq, mul_assoc]
        _ = _ := by
          by_cases hz : n%10 = 0
          · simp [dfFree160, hz]
          · simp only [if_neg hz, ← mul_assoc, ← sum_mul]
            rw [ih (n/10)]
            by_cases h : free160 s (n/10)
            · rw [if_pos h, if_pos ((dfFree160 s n).2 ⟨hz,h⟩), pow_succ]
            · rw [if_neg h, if_neg (fun hf => h ((dfFree160 s n).1 hf).2), zero_mul]

  have splitRange160 {M : Type} [AddCommMonoid M] (g : ℕ → M) (D b : ℕ) :
      (∑ h ∈ range (D*b), g h) = ∑ u ∈ range D, ∑ i ∈ range b, g (u + D*i) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.mul_succ, sum_range_add, ih, ← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_range_succ, add_comm u (D*b)]

  have digitAvg160 (s : ℕ) : ∑ h ∈ range (10^s), ‖coef160 s h‖ ≤ (23:ℝ)^s := by
    induction s with
    | zero => simp [coef160]
    | succ s ih =>
      rw [pow_succ,splitRange160,pow_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 23))
      rw [sum_mul]
      refine sum_le_sum fun h _ => ?_
      have eq (i : ℕ) : coef160 (s+1) (h+10^s*i) =
          coef160 s h * dig160 (((h:ℝ)/10^s+i)/10) := by
        rw [← dfCoef160 s h i]
        unfold coef160
        rw [prod_range_succ]
        congr 2
        push_cast
        rw [pow_succ]
        field_simp
      simp_rw [eq,norm_mul,← mul_sum]
      exact mul_le_mul_of_nonneg_left (digitNorm160 _) (norm_nonneg _)

  have pgPower160 (x : ℝ) (t : ℕ) :
      ph160 (x*t) = ph160 x ^ t := by
    unfold ph160
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring

  have pgShift160 (x : ℝ) (v : ℕ) :
      ph160 (x+v) = ph160 x := by
    unfold ph160
    rw [show (↑(2*π*(x+v)) : ℂ) * Complex.I =
      ↑(2*π*x) * Complex.I + v * (2 * π * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

  have pgReduce160 (k d : ℕ) (hd : 0 < d) :
      ph160 ((k:ℝ)/d) = ph160 (((k%d : ℕ) : ℝ)/d) := by
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have val : (k : ℝ) = ((k%d : ℕ) : ℝ) + d * ((k/d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div k d).symm
    have eq : (k:ℝ)/d = ((k%d : ℕ) : ℝ)/d + ((k/d : ℕ) : ℝ) := by
      apply (div_eq_iff hd'.ne').mpr
      rw [add_mul, div_mul_cancel₀ _ hd'.ne', mul_comm _ (d:ℝ)]
      exact val
    rw [eq, pgShift160]

  have pgGeo160 (L : ℕ) (x y : ℝ) (hy : 0 < y) (small : 2*y ≤ 1)
      (same : Real.sin (π*x) = Real.sin (π*y)) :
      ‖∑ t ∈ range L, ph160 x ^ t‖ ≤ 1/y := by
    have sin := Real.le_sin_mul (by positivity) small
    rw [show π/2 * (2*y) = π*y by ring] at sin
    have den : 2*y ≤ ‖ph160 x - 1‖ := by
      unfold ph160
      rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
        Real.norm_eq_abs, show 2*π*x/2 = π*x by ring, same]
      exact (by linarith : 2*y ≤ 2*Real.sin (π*y)).trans (le_abs_self _)
    have bd : ‖∑ t ∈ range L, ph160 x ^ t‖ * ‖ph160 x - 1‖ ≤ 2 := by
      rw [← norm_mul, geom_sum_mul]
      refine (norm_sub_le _ _).trans ?_
      unfold ph160
      rw [norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, norm_one]
      norm_num
    rw [le_div_iff₀ hy]
    linarith only [(mul_le_mul_of_nonneg_left den (norm_nonneg _)).trans bd]

  have pgRatio160 (L d b : ℕ) (hb : 0 < b) (bd : b < d) :
      ‖∑ t ∈ range L, ph160 ((b:ℝ)/d) ^ t‖ ≤
        d * ((b:ℝ)⁻¹ + ((d-b:ℕ):ℝ)⁻¹) := by
    have br : (0:ℝ) < b := by exact_mod_cast hb
    have dr : (b:ℝ) < d := by exact_mod_cast bd
    have dp : 0 < (d:ℝ) := br.trans dr
    have sub : (0:ℝ) < ((d-b:ℕ):ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt bd)
    rw [mul_add]
    by_cases h : 2 * (b:ℝ) ≤ d
    · have hs : 2 * ((b:ℝ)/d) ≤ 1 := by
        rw [← mul_div_assoc, div_le_one dp]
        exact h
      have H := pgGeo160 L _ _ (div_pos br dp) hs rfl
      rw [one_div, inv_div, div_eq_mul_inv] at H
      exact H.trans (le_add_of_nonneg_right (by positivity))
    · have hs : 2 * (((d-b:ℕ):ℝ)/d) ≤ 1 := by
        rw [← mul_div_assoc, div_le_one dp, Nat.cast_sub bd.le]
        linarith
      have same : Real.sin (π*((b:ℝ)/d)) = Real.sin (π*(((d-b:ℕ):ℝ)/d)) := by
        rw [Nat.cast_sub bd.le, show π*(((d:ℝ)-b)/d) = π - π*((b:ℝ)/d) by field_simp,
            Real.sin_pi_sub]
      have H := pgGeo160 L _ _ (div_pos sub dp) hs same
      rw [one_div, inv_div, div_eq_mul_inv] at H
      exact H.trans (le_add_of_nonneg_left (by positivity))

  have pgHarmonic160 (S : Finset ℕ) (g Q : ℕ) (a b : ℕ → ℕ)
      (ha : ∀ i ∈ S, a i ∈ Icc 1 Q) (hb : ∀ i ∈ S, b i < g)
      (inj : ∀ i ∈ S, ∀ j ∈ S, a i = a j → b i = b j → i = j) :
      (∑ i ∈ S, (a i : ℝ)⁻¹) ≤ g*(1+Real.log Q) := by
    let f := fun i => (b i,a i)
    have incl : S.image f ⊆ (range g) ×ˢ (Icc 1 Q) := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_product.mpr ⟨mem_range.mpr (hb _ hi),ha _ hi⟩
    have one : Set.InjOn f S := by
      intro i hi j hj eq
      exact inj i hi j hj (congrArg Prod.snd eq) (congrArg Prod.fst eq)
    have hsum : (∑ k ∈ Icc 1 Q, (k : ℝ)⁻¹) ≤ 1 + Real.log Q := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        using harmonic_le_one_add_log Q
    calc
      _ = ∑ z ∈ S.image f, (z.2 : ℝ)⁻¹ := by rw [sum_image one]
      _ ≤ ∑ z ∈ range g ×ˢ Icc 1 Q, (z.2 : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg incl fun _ _ _ => by positivity
      _ = g * ∑ k ∈ Icc 1 Q, (k : ℝ)⁻¹ := by rw [sum_product]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

  have pgClear160 (q h L d k g v : ℕ) (dg : g*d = q) (kg : g*k = h)
      (gp : 0 < g) (dp : 0 < d) :
      (∑ t ∈ range L, ph160 ((h:ℝ)*v*t/q)) =
      ∑ t ∈ range L, ph160 ((((k*v)%d:ℕ):ℝ)/d) ^ t := by
    rw [← pgReduce160 _ _ dp, ← dg, ← kg]
    apply sum_congr rfl
    intro t _
    rw [← pgPower160]
    congr 1
    push_cast
    field_simp

  have pgDistinct160 (q d k g : ℕ) (dg : g*d = q)
      (cop : d.Coprime k)
      (S : Finset ℕ) (w : ℕ → ℕ)
      (inj : ∀ i ∈ S, ∀ j ∈ S, w i % q = w j % q → i = j)
      (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S)
      (h1 : k * w i % d = k * w j % d)
      (h2 : w i % q / d = w j % q / d) : i = j := by
    have dv : d ∣ q := ⟨g,by rw [← dg, mul_comm]⟩
    have h3 : w i % d = w j % d := Nat.ModEq.cancel_left_of_coprime cop h1
    apply inj i hi j hj
    calc
      _ = (w i % q) % d + d * (w i % q / d) := (Nat.mod_add_div _ _).symm
      _ = (w j % q) % d + d * (w j % q / d) := by
        rw [Nat.mod_mod_of_dvd _ dv, Nat.mod_mod_of_dvd _ dv, h3, h2]
      _ = _ := Nat.mod_add_div _ _

  have progression160 (q h L : ℕ) (hq : 0 < q) (hh : ¬ q ∣ h)
      (S : Finset ℕ) (w : ℕ → ℕ) (unit : ∀ i ∈ S, Nat.Coprime (w i) q)
      (inj : ∀ i ∈ S, ∀ j ∈ S, w i % q = w j % q → i = j) :
      (∑ i ∈ S, ‖∑ t ∈ Finset.range L, ph160 ((h:ℝ)*w i*t/q)‖) ≤
        4*q*(1+Real.log q) := by
    let g := q.gcd h
    let d := q / g
    let k := h / g
    have gp : 0 < g := Nat.gcd_pos_of_pos_left h hq
    have dg : g*d = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q h)
    have kg : g*k = h := Nat.mul_div_cancel' (Nat.gcd_dvd_right q h)
    have dp : 0 < d := Nat.pos_of_ne_zero (fun hz => by rw [hz,mul_zero] at dg; omega)
    have dq : d ≤ q := Nat.div_le_self _ _
    have cop : d.Coprime k := Nat.coprime_div_gcd_div_gcd gp
    let a := fun i => k*w i % d
    let b := fun i => w i % q / d
    have low (i : ℕ) (hi : i ∈ S) : 0 < a i := by
      refine Nat.pos_of_ne_zero fun eq => hh ((unit i hi).symm.dvd_of_dvd_mul_right ?_)
      rw [← kg, mul_assoc, ← dg]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero eq)
    have high (i : ℕ) : a i < d := Nat.mod_lt _ dp
    have hb (i : ℕ) (_ : i ∈ S) : b i < g := by
      change w i % q / d < g
      rw [Nat.div_lt_iff_lt_mul dp, dg]
      exact Nat.mod_lt _ hq
    have key := pgDistinct160 q d k g dg cop S w inj
    have left : (∑ i ∈ S, (a i:ℝ)⁻¹) ≤ g*(1+Real.log q) :=
      pgHarmonic160 S g q a b
        (fun i hi => mem_Icc.mpr ⟨low i hi, (high i).le.trans dq⟩) hb key
    have right : (∑ i ∈ S, ((d-a i:ℕ):ℝ)⁻¹) ≤ g*(1+Real.log q) := by
      refine pgHarmonic160 S g q (fun i => d-a i) b ?_ hb ?_
      · intro i hi
        exact mem_Icc.mpr ⟨Nat.sub_pos_of_lt (high i),(Nat.sub_le _ _).trans dq⟩
      · intro i hi j hj eq
        apply key i hi j hj
        change a i = a j
        have := high i
        have := high j
        omega
    calc
      _ ≤ ∑ i ∈ S, d * ((a i:ℝ)⁻¹ + ((d-a i:ℕ):ℝ)⁻¹) := by
        apply sum_le_sum
        intro i hi
        rw [pgClear160 q h L d k g (w i) dg kg gp dp]
        exact pgRatio160 L d (a i) (low i hi) (high i)
      _ ≤ d * (g*(1+Real.log q) + g*(1+Real.log q)) := by
        rw [← mul_sum, sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (add_le_add left right) (by positivity)
      _ = 2*q*(1+Real.log q) := by rw [← dg]; push_cast; ring
      _ ≤ _ := by
        have log := Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast hq)
        gcongr
        norm_num

  let moment160 (s h : ℕ) (S : Finset ℕ) (u w : ℕ → ℕ) (L : ℕ) : ℂ :=
    ∑ i ∈ S, ph160 ((h:ℝ)*u i/10^s) * ∑ t ∈ range L, ph160 ((h:ℝ)*w i*t/5^s)

  let score160 (s : ℕ) (S : Finset ℕ) (u w : ℕ → ℕ) (L : ℕ) : ℕ :=
    ∑ i ∈ S, ((range L).filter fun t => free160 s (u i + 2^s*w i*t)).card

  have fft160 (s n : ℕ) [Decidable (free160 s n)] :
      (∑ h ∈ range (10^s), conj (coef160 s h) * ph160 ((h:ℝ)*n/10^s)) =
        if free160 s n then (10:ℂ)^s else 0 := by
    have e := congrArg (conj : ℂ → ℂ) (digitFourier160 s n)
    have f (x : ℝ) : conj (ph160 (-x)) = ph160 x := by
      simp [ph160,← Complex.exp_conj,map_ofNat]
    rw [map_sum] at e
    simp only [map_mul,neg_mul,neg_div,f] at e
    rw [e]
    split <;> simp [map_ofNat]

  have transform160 (s : ℕ) (S : Finset ℕ) (u w : ℕ → ℕ) (L : ℕ) :
      (∑ h ∈ range (10^s), conj (coef160 s h) * moment160 s h S u w L) =
        (10:ℂ)^s * score160 s S u w L := by
    classical
    unfold moment160 score160
    simp_rw [mul_sum]
    rw [sum_comm]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    rw [← sum_boole]
    simp_rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    have split (h : ℕ) :
        ph160 ((h:ℝ)*u i/10^s) * ph160 ((h:ℝ)*w i*t/5^s) =
          ph160 ((h:ℝ)*(↑(u i + 2^s*w i*t : ℕ):ℝ)/10^s) := by
      rw [← dfAdd160]
      congr 1
      push_cast
      rw [show (10:ℝ)^s = 2^s * 5^s by rw [← mul_pow];norm_num]
      field_simp
    simp_rw [split]
    rw [fft160]
    split <;> simp

  have momentBound160 (s h L : ℕ) (hh : ¬5^s ∣ h)
      (S : Finset ℕ) (u w : ℕ → ℕ) (unit : ∀ i ∈ S, Nat.Coprime (w i) (5^s))
      (inj : ∀ i ∈ S, ∀ j ∈ S, w i % 5^s = w j % 5^s → i = j) :
      ‖moment160 s h S u w L‖ ≤ 4*(5:ℝ)^s*(1+Real.log ((5:ℝ)^s)) := by
    refine (norm_sum_le _ _).trans ?_
    simp_rw [norm_mul,dnNorm160,one_mul]
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      progression160 (5^s) h L (by positivity) hh S w unit inj

  have momentExact160 (s h L : ℕ) (hh : 5^s ∣ h)
      (S : Finset ℕ) (u w : ℕ → ℕ) :
      moment160 s h S u w L = ((L:ℂ)/5^s) * moment160 s h S u w (5^s) := by
    obtain ⟨k,rfl⟩ := hh
    have one (i t : ℕ) : ph160 ((↑(5^s*k : ℕ):ℝ)*w i*t/5^s) = 1 := by
      refine (dfOne160 _).mpr ⟨(k:ℤ)*w i*t,?_⟩
      push_cast
      field_simp
    unfold moment160
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [one,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp

  have deviation160 (s h L : ℕ) (len : L ≤ 5^s) (S : Finset ℕ) (u w : ℕ → ℕ)
      (unit : ∀ i ∈ S, Nat.Coprime (w i) (5^s))
      (inj : ∀ i ∈ S, ∀ j ∈ S, w i % 5^s = w j % 5^s → i = j) :
      ‖moment160 s h S u w L - ((L:ℂ)/5^s) * moment160 s h S u w (5^s)‖ ≤
        8*(5:ℝ)^s*(1+Real.log ((5:ℝ)^s)) := by
    have lg : 0 ≤ Real.log ((5:ℝ)^s) := Real.log_nonneg (one_le_pow₀ (by norm_num))
    by_cases hh : 5^s ∣ h
    · rw [momentExact160 s h L hh S u w,sub_self,norm_zero]
      positivity
    have ratio : ‖(L:ℂ)/5^s‖ ≤ 1 := by
      rw [norm_div,norm_pow,Complex.norm_natCast,Complex.norm_ofNat,
          div_le_one (by positivity)]
      exact_mod_cast len
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have x := momentBound160 s h L hh S u w unit inj
    have y := momentBound160 s h (5^s) hh S u w unit inj
    have z := mul_le_of_le_one_left (norm_nonneg (moment160 s h S u w (5^s))) ratio
    linarith

  have error160 (s L : ℕ) (len : L ≤ 5^s) (S : Finset ℕ) (u w : ℕ → ℕ)
      (unit : ∀ i ∈ S, Nat.Coprime (w i) (5^s))
      (inj : ∀ i ∈ S, ∀ j ∈ S, w i % 5^s = w j % 5^s → i = j) :
      (score160 s S u w L:ℝ) ≤ L/(5:ℝ)^s * score160 s S u w (5^s) +
        8*(23/2:ℝ)^s*(1+Real.log ((5:ℝ)^s)) := by
    let a := (score160 s S u w L:ℝ) - L/(5:ℝ)^s * score160 s S u w (5^s)
    let R := 8*(5:ℝ)^s*(1+Real.log ((5:ℝ)^s))
    have pos : 0 ≤ R := by
      have := Real.log_nonneg (one_le_pow₀ (n := s) (by norm_num : (1:ℝ) ≤ 5))
      unfold R
      positivity
    have main : ‖(10:ℂ)^s * (a:ℂ)‖ ≤ (23:ℝ)^s * R := by
      dsimp only [a]
      push_cast
      rw [mul_sub,← transform160, mul_left_comm ((10:ℂ)^s) ((L:ℂ)/5^s), ← transform160,
        mul_sum,← sum_sub_distrib]
      refine (norm_sum_le _ _).trans (le_trans ?_
        (mul_le_mul_of_nonneg_right (digitAvg160 s) pos))
      rw [sum_mul]
      refine sum_le_sum fun h _ => ?_
      rw [mul_left_comm ((L:ℂ)/5^s), ← mul_sub,norm_mul,Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (deviation160 s h L len S u w unit inj) (norm_nonneg _)
    rw [norm_mul,norm_pow,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs] at main
    have bound : a ≤ 8*(23/2:ℝ)^s*(1+Real.log ((5:ℝ)^s)) := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < 10^s by positivity)
      refine (mul_le_mul_of_nonneg_left (le_abs_self a) (by positivity)).trans (main.trans_eq ?_)
      dsimp only [R]
      rw [show (10:ℝ)^s = 2^s * 5^s by rw [← mul_pow];norm_num,div_pow]
      field_simp
    exact sub_le_iff_le_add'.mp bound

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/reductions/OeisA103662.conjecture.variants.a_40.R1.H1.R1.lean#L35-L54 (via LTS Wiki)
  have exponent_lift (r : ℕ) :
      ∃ q : ℕ, ((2 : ℕ) ^ 40) ^ (5 ^ r) = 1 + 5 ^ (r + 2) * q ∧ q % 5 = 1 := by
    induction r with
    | zero => exact ⟨43980465111, by decide, by decide⟩
    | succ r ih =>
      obtain ⟨q, hq, hq5⟩ := ih
      let t := 5 ^ (r + 1) * q
      let u := 1 + 10 * t + 50 * t ^ 2 + 125 * t ^ 3 + 125 * t ^ 4
      refine ⟨q * u, ?_, ?_⟩
      · calc
          _ = (((2 : ℕ) ^ 40) ^ (5 ^ r)) ^ 5 := by rw [pow_succ (5 : ℕ) r, pow_mul]
          _ = (1 + 5 * t) ^ 5 := by
            rw [hq, pow_succ' (5 : ℕ) (r + 1)]
            simp only [t, Nat.mul_assoc]
          _ = 1 + 25 * t * u := by dsimp only [u]; ring
          _ = _ := by
            simp only [t, pow_add (5 : ℕ) (r + 1) 2, show (5 : ℕ) ^ 2 = 25 by decide]
            ac_rfl
      · have hu : u % 5 = 1 := by dsimp only [u]; omega
        rw [Nat.mul_mod, hq5, hu]

  have distinct160 (s u v : ℕ) (hu : u < 5^s) (hv : v < 5^s)
      (eq : ((2 : ℕ)^40)^u ≡ ((2 : ℕ)^40)^v [MOD 5^(s+2)]) : u = v := by
    cases s with
    | zero =>
      rw [pow_zero] at hu hv
      omega
    | succ s =>
      let z : ZMod (5^(s+1+2)) := ↑((2:ℕ)^40)
      have one (j : ℕ) : z^j = 1 ↔ ((2:ℕ)^40)^j ≡ 1 [MOD 5^(s+1+2)] := by
        rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one]
      have ord : orderOf z = 5^(s+1) := by
        let : Fact (Nat.Prime 5) := ⟨by decide⟩
        apply orderOf_eq_prime_pow
        · intro same
          have h := (one _).mp same
          obtain ⟨q,hq,res⟩ := exponent_lift s
          rw [hq] at h
          have d := h.symm.dvd'
          rw [Nat.add_sub_cancel_left, show 5^(s+1+2) = 5^(s+2)*5 by rw [pow_succ 5 (s+2)]] at d
          have := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 5^(s+2)) d
          omega
        · rw [one]
          obtain ⟨q,hq,_⟩ := exponent_lift (s+1)
          rw [hq, Nat.add_modulus_mul_modEq_iff]
      have same : z^u = z^v := by
        rw [← ZMod.natCast_eq_natCast_iff] at eq
        simpa only [z, Nat.cast_pow] using eq
      exact pow_injOn_Iio_orderOf (x := z) (show u < orderOf z by rwa [ord])
        (show v < orderOf z by rwa [ord]) same

  let weight160 (r : ℕ) : ℕ :=
    [81,99,81,103,81,99,81,104][r%8]?.getD 0

  let step160 (r j : ℕ) : ℕ :=
    if r%2 = (j+1)%2 then weight160 (5 * ((r % 16 + 16 - (j+1))/2)) else 0

  have budget160 (r : ℕ) :
      (∑ j ∈ range 9, (step160 r j : ℝ)) ≤ weight160 r * (451/100:ℝ) := by
    have check : ∀ i : Fin 16,
        (∑ j ∈ range 9, step160 i.val j) * 100 ≤ weight160 i.val * 451 := by unfold step160 weight160; decide +kernel
    have fix : ∀ j, step160 (r%16) j = step160 r j := by
      intro j
      simp only [step160, Nat.mod_mod,show r%16%2 = r%2 by omega]
    have w : weight160 (r%16) = weight160 r := by
      simp only [weight160,show r%16%8 = r%8 by omega]
    have h := check ⟨r%16,by omega⟩
    simp only [w,fix] at h
    rw [← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ) < 100)]
    exact_mod_cast h

  have applyStep160 (q r j : ℕ) (hj : j < 9)
      (eq : (10*q+(j+1))%16 = r%16) : weight160 q = step160 r j := by
    have check : ∀ a : Fin 8, ∀ b : Fin 9,
        weight160 a.val = step160 ((10*a.val+(b.val+1))%16) b.val := by unfold step160 weight160; decide +kernel
    have h := check ⟨q%8,by omega⟩ ⟨j,hj⟩
    have wk : weight160 (q%8) = weight160 q := by simp [weight160]
    have eq2 : (10*(q%8)+(j+1))%16 = r%16 := by omega
    have sk : step160 (r%16) j = step160 r j := by
      simp only [step160, Nat.mod_mod,show r%16%2 = r%2 by omega]
    simpa only [wk,eq2,sk] using h

  have words160 (s : ℕ) (S : Finset ℕ) (r : ℕ)
      (bound : ∀ x ∈ S, x < 10^s)
      (word : ∀ x ∈ S, free160 s x)
      (res : ∀ x ∈ S, x % 2^s = r % 2^s) :
      (S.card : ℝ) ≤ weight160 r * (451/100:ℝ)^s := by
    induction s using Nat.strong_induction_on generalizing S r with
    | h s ih =>
      by_cases small : s ≤ 3
      · have lo : 81 ≤ weight160 r := by
          have h : ∀ a : Fin 8, 81 ≤ weight160 a.val := by decide
          simpa [weight160] using h ⟨r%8,by omega⟩
        have lim : (S.card : ℝ) ≤ (10:ℝ)^s := by
          exact_mod_cast (card_le_card (show S ⊆ range (10^s) from fun x hx =>
            mem_range.mpr (bound x hx))).trans_eq (card_range _)
        have lo' : (81:ℝ) ≤ weight160 r := by exact_mod_cast lo
        exact lim.trans (by interval_cases s <;> norm_num <;> linarith)
      obtain _|k := s
      · omega
      let idx (x : ℕ) := (x%10)-1
      let A (j : ℕ) := S.filter fun x => idx x = j
      have low (x) (hx : x ∈ S) : x%10 = idx x + 1 := by
        have h := word x hx 0 (Nat.zero_lt_succ _)
        simp only [Nat.pow_zero,Nat.div_one] at h
        unfold idx
        omega
      have mass : (S.card : ℝ) = ∑ j ∈ range 9, ((A j).card : ℝ) := by
        have sub : ∀ x ∈ S, idx x ∈ range 9 := by
          intro x hx
          have := low x hx
          rw [mem_range]
          omega
        exact_mod_cast (card_eq_sum_card_fiberwise sub)
      rw [mass]
      have estimate (j) (hj : j ∈ range 9) :
          ((A j).card : ℝ) ≤ step160 r j * (451/100:ℝ)^k := by
        have data (x) (hx : x ∈ A j) : x ∈ S ∧ x%10 = j+1 := by
          obtain ⟨hs,hi⟩ := mem_filter.mp hx
          exact ⟨hs,(low x hs).trans (congrArg (· + 1) hi)⟩
        by_cases empty : A j = ∅
        · rw [empty,card_empty,Nat.cast_zero];positivity
        obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr empty
        obtain ⟨us,ju⟩ := data u hu
        have ur := res u us
        have link : weight160 (u/10) = step160 r j := by
          apply applyStep160 _ _ _ (mem_range.mp hj)
          rw [show 10*(u/10)+(j+1)=u by omega]
          exact Nat.ModEq.of_dvd (show 16 ∣ 2^(k+1) from pow_dvd_pow 2 (show 4 ≤ k+1 by omega)) ur
        let g := fun x : ℕ => x/10
        have inj : Set.InjOn g (A j) := by
          intro x hx y hy he
          have xu := (data x hx).2
          have yu := (data y hy).2
          unfold g at he
          omega
        rw [← link,← card_image_of_injOn inj]
        apply ih k (Nat.lt_succ_self _)
        · intro y hy
          obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
          have lt := bound x (data x hx).1
          exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by rwa [← pow_succ])
        · intro y hy i hi
          obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
          unfold g
          rw [Nat.div_div_eq_div_mul,← pow_succ']
          exact word x (data x hx).1 (i+1) (by omega)
        · intro y hy
          obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
          obtain ⟨xs,jx⟩ := data x hx
          have h10 : 10 * (x/10) ≡ 10 * (u/10) [MOD 2^(k+1)] := by
            have eq := Nat.ModEq.trans (res x xs) (Nat.ModEq.symm ur)
            apply Nat.ModEq.add_right_cancel' (j+1)
            rwa [show 10*(x/10)+(j+1)=x by omega,show 10*(u/10)+(j+1)=u by omega]
          rw [pow_succ',show 10 * (x/10) = 2 * (5 * (x/10)) by ring,
            show 10 * (u/10) = 2 * (5 * (u/10)) by ring] at h10
          have h5 := Nat.ModEq.mul_left_cancel' (by norm_num : 2 ≠ 0) h10
          exact Nat.ModEq.cancel_left_of_coprime (by
            exact (show Nat.Coprime 2 5 by decide).pow_left k) h5
      refine (sum_le_sum estimate).trans ?_
      rw [← sum_mul,pow_succ',← mul_assoc]
      exact mul_le_mul_of_nonneg_right (budget160 r) (by positivity)

  have freeMod160 (s n : ℕ) : free160 s (n % 10^s) ↔ free160 s n := by
    have digit (j : ℕ) (hj : j < s) : n % 10^s / 10^j % 10 = n / 10^j % 10 := by
      have d : 10^j * 10 ∣ 10^s := by
        rw [← pow_succ]
        exact pow_dvd_pow _ hj
      rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ d, Nat.mod_mul_right_div_self]
    constructor
    · intro h j hj
      rw [← digit j hj]
      exact h j hj
    · intro h j hj
      rw [digit j hj]
      exact h j hj

  have cycle160 (s u w : ℕ) (unit : Nat.Coprime w (5^s)) (A : Finset ℕ)
      (sub : A ⊆ range (5^s)) (ok : ∀ t ∈ A, free160 s (u+2^s*w*t)) :
      (A.card : ℝ) ≤ 104 * (451/100:ℝ)^s := by
    have ten : (10:ℕ)^s = 2^s * 5^s := mul_pow 2 5 s
    let g (t : ℕ) := (u+2^s*w*t) % 10^s
    have inj : Set.InjOn g A := by
      intro x hx y hy he
      change u+2^s*w*x ≡ u+2^s*w*y [MOD 10^s] at he
      rw [ten, mul_assoc (2^s) w x, mul_assoc (2^s) w y] at he
      have h : x ≡ y [MOD 5^s] :=
        Nat.ModEq.cancel_left_of_coprime unit.symm
          (Nat.ModEq.mul_left_cancel' (by positivity) (Nat.ModEq.add_left_cancel' u he))
      rwa [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp (sub hx)),
        Nat.mod_eq_of_lt (mem_range.mp (sub hy))] at h
    have high : weight160 u ≤ 104 := by
      have check : ∀ a : Fin 8, weight160 a.val ≤ 104 := by decide
      simpa [weight160] using check ⟨u%8, by omega⟩
    rw [← card_image_of_injOn inj]
    refine (words160 s (A.image g) u ?_ ?_ ?_).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast high) (by positivity))
    · intro y hy
      obtain ⟨t, _, rfl⟩ := mem_image.mp hy
      exact Nat.mod_lt _ (by positivity)
    · intro y hy
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
      exact (freeMod160 s _).mpr (ok t ht)
    · intro y hy
      obtain ⟨t, _, rfl⟩ := mem_image.mp hy
      have d : 2^s ∣ 10^s := ⟨5^s, ten⟩
      unfold g
      rw [Nat.mod_mod_of_dvd _ d, mul_assoc, Nat.add_mul_mod_self_left]

  have blocks160 (d q a t : ℕ) (large : 2^(2*d) ∣ a) :
      let u := a / 10^d
      let w := a / 2^(2*d) * q
      let N := a * (1 + 5^d*q)^t
      N % 10^d = a % 10^d ∧ (N / 10^d) % 10^d = (u + 2^d*w*t) % 10^d := by
    intro u w N
    let s := 5^d * q
    have expansion (j : ℕ) : ∃ k : ℕ, (1+s)^j = 1+s*j+s^2*k := by
      induction j with
      | zero => exact ⟨0, by simp⟩
      | succ j ih =>
        obtain ⟨k,hk⟩ := ih
        refine ⟨j+k*(1+s), ?_⟩
        rw [pow_succ, hk]
        ring
    obtain ⟨k,hk⟩ := expansion t
    let b := a / 2^(2*d)
    have ab : a = (2^d)^2 * b := by
      rw [← pow_mul, Nat.mul_comm d 2]
      exact (Nat.mul_div_cancel' large).symm
    have ten : 10^d = 2^d * 5^d := by rw [← mul_pow]; norm_num
    have val : N = a + 10^d * (2^d*w*t + 10^d * (b*q^2*k)) := by
      change a * (1+s)^t = a + 10^d * (2^d*(b*q)*t + 10^d * (b*q^2*k))
      rw [hk, ab, ten]
      unfold s
      ring
    rw [val, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by positivity)]
    rw [← Nat.add_assoc, Nat.add_mul_mod_self_left]
    exact ⟨rfl,rfl⟩

  have blockUnit160 (s m k : ℕ) (hm : ¬5 ∣ m) :
      Nat.Coprime (5^(s+2)) ((2^k*m)^40) := by
    have cm := (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr hm
    exact ((((show Nat.Coprime 5 2 by decide).pow_right k).mul_right cm).pow_right 40).pow_left _

  have blockDiv160 (s m k i : ℕ) (hk : 2*(s+2) ≤ 40*k) :
      2^(2*(s+2)) ∣ (2^(k+i)*m)^40 := by
    rw [mul_pow, ← pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

  have blockInj160 (s m k i j : ℕ) (hm : ¬5 ∣ m) (hi : i < 5^s) (hj : j < 5^s)
      (eq : (2^(k+i)*m)^40 ≡ (2^(k+j)*m)^40 [MOD 5^(s+2)]) : i = j := by
    have factor (a : ℕ) : (2^(k+a)*m)^40 = (2^k*m)^40 * ((2:ℕ)^40)^a := by
      rw [pow_add, mul_right_comm, mul_pow, ← pow_mul 2 a 40, mul_comm a 40, pow_mul]
    rw [factor i, factor j] at eq
    exact distinct160 s i j hi hj (Nat.ModEq.cancel_left_of_coprime (blockUnit160 s m k hm) eq)

  have lowCount160 (s m k : ℕ) (hm : ¬5 ∣ m) (hk : 2*(s+2) ≤ 40*k)
      (S : Finset ℕ) (sub : S ⊆ range (5^s))
      (ok : ∀ i ∈ S, free160 (s+2) ((2^(k+i)*m)^40)) :
      (S.card:ℝ) ≤ 104*(451/100:ℝ)^(s+2) := by
    let g (i : ℕ) := (2^(k+i)*m)^40 % 10^(s+2)
    have inj : Set.InjOn g S := by
      intro i hi j hj he
      apply blockInj160 s m k i j hm (mem_range.mp (sub hi)) (mem_range.mp (sub hj))
      exact Nat.ModEq.of_dvd (pow_dvd_pow_of_dvd (by decide : 5 ∣ (10:ℕ)) (s+2)) he
    have high : weight160 0 ≤ 104 := by decide
    rw [← card_image_of_injOn inj]
    refine (words160 (s+2) (S.image g) 0 ?_ ?_ ?_).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast high) (by positivity))
    · intro y hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      exact Nat.mod_lt _ (by positivity)
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      exact (freeMod160 (s+2) _).mpr (ok i hi)
    · intro y hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      have d : 2^(s+2) ∣ (2^(k+i)*m)^40 :=
        (pow_dvd_pow 2 (show s+2 ≤ 2*(s+2) by omega)).trans (blockDiv160 s m k i hk)
      unfold g
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow_of_dvd (by decide : 2 ∣ (10:ℕ)) (s+2)),
        Nat.mod_eq_zero_of_dvd d, Nat.zero_mod]

  have slopes160 (s m k q : ℕ) (hm : ¬5 ∣ m) (hq : q % 5 = 1) (hk : 2*(s+2) ≤ 40*k) :
      let w := fun i : ℕ => (2^(k+i)*m)^40 / 2^(2*(s+2)) * q
      (∀ i, Nat.Coprime (w i) (5^(s+2))) ∧
      ∀ i < 5^s, ∀ j < 5^s, w i % 5^(s+2) = w j % 5^(s+2) → i = j := by
    have cq : Nat.Coprime (5^(s+2)) q :=
      ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr
        (show ¬5 ∣ q by omega)).pow_left _
    constructor
    · intro i
      exact (Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd (blockDiv160 s m k i hk))
        (blockUnit160 s m (k+i) hm).symm).mul_left cq.symm
    · intro i hi j hj he
      apply blockInj160 s m k i j hm hi hj
      have h := (Nat.ModEq.cancel_right_of_coprime cq he).mul_left (2^(2*(s+2)))
      rwa [Nat.mul_div_cancel' (blockDiv160 s m k i hk),
        Nat.mul_div_cancel' (blockDiv160 s m k j hk)] at h

  have fit160 (s m k q : ℕ) (hk : 2*(s+2) ≤ 40*k)
      (lift : ((2 : ℕ) ^ 40) ^ (5 ^ s) = 1 + 5 ^ (s + 2) * q)
      (S : Finset ℕ) (sub : ∀ i < 5^s, free160 (s+2) ((2^(k+i)*m)^40) → i ∈ S)
      (A : Finset ℕ) (inside : ∀ j ∈ A, j < 5^s * 3^(s+2))
      (ok : ∀ j ∈ A, free160 (2*(s+2)) ((2^(k+j)*m)^40)) :
      let u := fun i : ℕ => (2^(k+i)*m)^40 / 10^(s+2)
      let w := fun i : ℕ => (2^(k+i)*m)^40 / 2^(2*(s+2)) * q
      A.card ≤ score160 (s+2) S u w (3^(s+2)) := by
    intro u w
    have five : 0 < (5:ℕ)^s := by positivity
    have test (j : ℕ) (hj : j ∈ A) :
        j % 5^s ∈ S ∧ free160 (s+2) (u (j%5^s) + 2^(s+2)*w (j%5^s)*(j/5^s)) := by
      let i := j % 5^s
      let t := j / 5^s
      let a := (2^(k+i)*m)^40
      have large : 2^(2*(s+2)) ∣ a := by
        unfold a
        rw [mul_pow, ← pow_mul]
        exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
      have eq : (2^(k+j)*m)^40 = a * (1+5^(s+2)*q)^t := by
        have split : j = i + 5^s*t := (Nat.mod_add_div j _).symm
        rw [split, ← add_assoc, pow_add, mul_right_comm (2^(k+i)), mul_pow, ← lift]
        change a * (2^(5^s*t))^40 = _
        congr 1
        rw [← pow_mul, ← pow_mul, ← pow_mul]
        congr 1
        ring
      have good := ok _ hj
      rw [eq] at good
      obtain ⟨low,high⟩ := blocks160 (s+2) q a t large
      constructor
      · apply sub i (Nat.mod_lt j five)
        change free160 (s+2) a
        rw [← freeMod160, ← low]
        exact (freeMod160 _ _).mpr fun l hl => good l (by omega)
      · change free160 (s+2) (a / 10^(s+2) + 2^(s+2)*(a / 2^(2*(s+2)) * q)*t)
        rw [← freeMod160, ← high]
        apply (freeMod160 _ _).mpr
        intro l hl
        rw [Nat.div_div_eq_div_mul, ← pow_add]
        exact good (s+2+l) (by omega)
    have covers : ∀ j ∈ A, j % 5^s ∈ S := fun j hj => (test j hj).1
    rw [card_eq_sum_card_fiberwise covers]
    unfold score160
    apply sum_le_sum
    intro i _
    refine card_le_card_of_injOn (fun j => j / 5^s) ?_ ?_
    · intro j hj
      obtain ⟨ha,eq⟩ := mem_filter.mp hj
      refine mem_filter.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul five).mpr ?_),?_⟩
      · rw [mul_comm]
        exact inside j ha
      · rw [← eq]
        exact (test j ha).2
    · intro x hx y hy he
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      change x / 5^s = y / 5^s at he
      calc
        x = x % 5^s + 5^s*(x / 5^s) := (Nat.mod_add_div _ _).symm
        _ = y % 5^s + 5^s*(y / 5^s) := by rw [he,hx',hy']
        _ = y := Nat.mod_add_div _ _

  have rate160 (s : ℕ) (X : ℝ)
      (bound : X ≤ (3:ℝ)^s / 5^s * (104*(451/100:ℝ)^s)^2 +
        8*(23/2:ℝ)^s*(1+Real.log ((5:ℝ)^s))) :
      X ≤ 12000 * (1221/100:ℝ)^s := by
    have main : (3:ℝ)^s / 5^s * (104*(451/100:ℝ)^s)^2 ≤
        10816 * (1221/100:ℝ)^s := by
      calc
        _ = 10816 * ((3/5:ℝ) * (451/100:ℝ)^2)^s := by
          rw [mul_pow, mul_pow, div_pow (3:ℝ) 5 s, pow_right_comm (451/100:ℝ) s 2]
          ring
        _ ≤ _ := by
          gcongr
          norm_num
    have aux : 1 + Real.log ((5:ℝ)^s) ≤ 100 * (1221/1150:ℝ)^s := by
      rw [Real.log_pow]
      have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)
      have hs : 0 ≤ (s:ℝ) := by positivity
      have h := one_add_mul_sub_le_pow (by norm_num : (-1:ℝ) ≤ 1221/1150) s
      linarith [mul_le_mul_of_nonneg_left hlog hs]
    have err : 8*(23/2:ℝ)^s*(1+Real.log ((5:ℝ)^s)) ≤ 800 * (1221/100:ℝ)^s := by
      calc
        _ ≤ 8*(23/2:ℝ)^s*(100 * (1221/1150:ℝ)^s) :=
          mul_le_mul_of_nonneg_left aux (by positivity)
        _ = 800 * ((23/2:ℝ) * (1221/1150:ℝ))^s := by rw [mul_pow]; ring
        _ = _ := by rw [show (23/2:ℝ) * (1221/1150:ℝ) = 1221/100 by norm_num]
    linarith [show 0 ≤ (1221/100:ℝ)^s by positivity]

  have cap160 (s m k : ℕ) (hm : ¬5 ∣ m) (hk : 2*(s+2) ≤ 40*k)
      (A : Finset ℕ) (inside : ∀ j ∈ A, j < 5^s * 3^(s+2))
      (ok : ∀ j ∈ A, free160 (2*(s+2)) ((2^(k+j)*m)^40)) :
      (A.card:ℝ) ≤ 12000 * (1221/100:ℝ)^(s+2) := by
    classical
    obtain ⟨q,lift,hq⟩ := exponent_lift s
    let S := (range (5^s)).filter fun i => free160 (s+2) ((2^(k+i)*m)^40)
    let u := fun i : ℕ => (2^(k+i)*m)^40 / 10^(s+2)
    let w := fun i : ℕ => (2^(k+i)*m)^40 / 2^(2*(s+2)) * q
    have fit : A.card ≤ score160 (s+2) S u w (3^(s+2)) :=
      fit160 s m k q hk lift S (fun _ hi h => mem_filter.mpr ⟨mem_range.mpr hi,h⟩) A inside ok
    have low := lowCount160 s m k hm hk S (filter_subset _ _) (fun _ hi => (mem_filter.mp hi).2)
    obtain ⟨unit, inj⟩ := slopes160 s m k q hm hq hk
    have freq : (score160 (s+2) S u w (5^(s+2)):ℝ) ≤ (104*(451/100:ℝ)^(s+2))^2 := by
      unfold score160
      rw [Nat.cast_sum]
      refine le_trans (sum_le_sum (g:=fun _ => 104*(451/100:ℝ)^(s+2))
        (fun i _ => cycle160 (s+2) (u i) (w i) (unit i) _ (filter_subset _ _)
          (fun _ ht => (mem_filter.mp ht).2))) ?_
      rw [sum_const,nsmul_eq_mul,sq]
      exact mul_le_mul_of_nonneg_right low (by positivity)
    have bd := error160 (s+2) (3^(s+2)) (Nat.pow_le_pow_left (by decide) _) S u w
      (fun i _ => unit i) (fun i hi j hj => inj i (mem_range.mp (mem_filter.mp hi).1)
        j (mem_range.mp (mem_filter.mp hj).1))
    push_cast at bd
    apply rate160
    refine (Nat.cast_le.mpr fit).trans (bd.trans ?_)
    gcongr

  exact cap160 s m k hm hk A inside ok
lemma grows (s : ℕ) : 5*s+1 ≤ 15^s := by
  induction s with
  | zero => norm_num
  | succ s ih => rw [pow_succ]; omega

lemma census (s : ℕ) (A : Finset ℕ)
    (test : ∀ b ∈ A, b < 29^s ∧ ∀ j < 2*(s+2), b^40/10^j%10 ≠ 0)
    (m : ℕ) (_odd : ¬2 ∣ m) (hm : ¬5 ∣ m) (d : ℕ) (J : Finset ℕ)
    (ok : ∀ k ∈ J, 15^d ≤ k ∧ k < 15^(d+1) ∧ 2^k*m ∈ A) :
    (J.card:ℝ) ≤ 12000 * (1221/100:ℝ)^(d+3) := by
  let f (k : ℕ) := k - 15^d
  have inv (k) (hk : k ∈ J) : 15^d + f k = k := Nat.add_sub_of_le (ok k hk).1
  have inj : Set.InjOn f J := fun i hi j hj eq =>
    (inv i hi).symm.trans ((congrArg (15^d + ·) eq).trans (inv j hj))
  rw [← card_image_of_injOn inj]
  refine rectangle (d+1) m (15^d) hm (by have := grows d; omega) (J.image f) ?_ ?_
  · intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    refine (Nat.sub_le _ _).trans_lt ((ok k hk).2.1.trans_le ?_)
    rw [pow_add (3:ℕ), ← mul_assoc, ← mul_pow]
    exact Nat.le_mul_of_pos_right _ (by decide)
  · intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    have e := ok k hk
    have t := test _ e.2.2
    have mp : 0 < m := Nat.pos_of_ne_zero (fun h => hm (h ▸ dvd_zero 5))
    have small : 2^k < (2:ℕ)^(5*s) :=
      (Nat.le_mul_of_pos_right _ mp).trans_lt (t.1.trans_le (by
        rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _))
    have ks := (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp small
    have ds : d < s := by
      by_contra! h
      have := grows d
      omega
    rw [inv _ hk]
    exact fun i hi => t.2 i (by omega)

lemma sufficient_length (r b : ℕ) (hb : 1 < b) (lo : 29^r ≤ b) :
    10^(2*(r+1+2)) ≤ b^40 := by
  by_cases h : r = 0
  · subst r
    exact (by decide : 10^(2*(0+1+2)) ≤ (2:ℕ)^40).trans (Nat.pow_le_pow_left hb 40)
  calc
    _ ≤ 10^(r*40) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (10^r)^40 := pow_mul _ _ _
    _ ≤ b^40 := Nat.pow_le_pow_left ((Nat.pow_le_pow_left (by decide) _).trans lo) _

theorem main : H1 → H2 → type_of% @OeisA103662.conjecture.variants.a_40 := by
  classical
  intro h1 h2
  rintro ⟨b,hb,hno⟩
  apply hno
  by_cases h2b : 2 ∣ b
  · by_cases h5b : 5 ∣ b
    · exact zero_mem_digits_of_dvd_two_and_five hb h2b h5b
    obtain ⟨r,lo,hi⟩ := exists_nat_pow_near (by omega : 1 ≤ b) (by decide : 1 < (29:ℕ))
    let s := r+1
    let A := (range (29^s)).filter fun n =>
      1 < n ∧ 29^(s-1) ≤ n ∧ 2 ∣ n ∧ ¬ 5 ∣ n ∧ ∀ j < 2*(s+2), n^40 / 10^j % 10 ≠ 0
    have desc (n : ℕ) : n ∈ A ↔ 1 < n ∧ 29^(s-1) ≤ n ∧ n < 29^s ∧ 2 ∣ n ∧ ¬ 5 ∣ n ∧
        ∀ j < 2*(s+2), n^40 / 10^j % 10 ≠ 0 := by
      simp only [A,mem_filter,mem_range]
      tauto
    have test (n) (hn : n ∈ A) : n < 29^s ∧ ∀ j < 2*(s+2), n^40/10^j%10 ≠ 0 := by
      obtain ⟨_,_,u,_,_,f⟩ := (desc _).mp hn
      exact ⟨u,f⟩
    have mass := h1 s (Nat.succ_pos r) A (fun n hn => (test n hn).1)
      (fun n hn => ((desc n).mp hn).2.2.2.2.1)
      (fun n hn j hj => (test n hn).2 j (by omega))
    have mem : b ∈ A := by
      refine (desc _).mpr ⟨hb,lo,hi,h2b,h5b,?_⟩
      intro j hj eq
      apply hno
      refine zero_mem_digits_of_div_mod_zero (k:=j) (Nat.div_pos ?_ (by positivity)) eq
      exact (Nat.pow_le_pow_right (by decide) hj.le).trans (sufficient_length r b hb lo)
    obtain ⟨j,_,le,eq⟩ := h2 s (Nat.succ_pos r) A desc mass (census s A test) b mem
    exact zero_mem_digits_of_div_mod_zero (k:=j) (Nat.div_pos le (by positivity)) eq
  · by_cases h5b : 5 ∣ b
    · exact zero_mem_digits_of_odd_dvd_five hb h2b h5b
    · exact zero_mem_digits_of_odd_not_dvd_five hb h2b h5b

end OMA.R_OeisA103662_conjecture_variants_a_40_R3
