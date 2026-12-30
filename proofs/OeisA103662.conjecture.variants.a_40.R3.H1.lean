import OMAReductions.R_OeisA103662_conjecture_variants_a_40_R3

-- Step OeisA103662.conjecture.variants.a_40.R3.H1: hypothesis H1 of reduction OeisA103662.conjecture.variants.a_40.R3
-- Credit: @dchaplinsky
-- H1 := ∀ s : ℕ, 1 ≤ s → ∀ A : Finset ℕ,     (∀ b ∈ A, b < 29^s) → (∀ b ∈ A, ¬ 5 ∣ b) →     (∀ b ∈ A, ∀ j < 2*s, b^40 / 10^j % 10 ≠ 0) →     (A.card:ℝ) ≤ 1000000000000 * (2368/100:ℝ)^s

/-!
This is the count of bases from our reduction in PR #395167, now proved for
arbitrary intervals of the prescribed length. Split by the exact power of
two dividing the base. For each odd cofactor class the low block is fixed
and the high block moves linearly. Apply the Fourier estimate only to the
high block, controlling the multiplicity of each slope.

The earlier work of @Antamansid on the Fourier and weight bounds for
zeroless powers inspired this approach. For the earlier density result see
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/reductions/OeisA103662.conjecture.variants.a_40.R1.H2.R2.lean#L138-L175 (via LTS Wiki)
-/
namespace BasePowerBlocks
open Finset
open scoped ComplexConjugate BigOperators Real
noncomputable def ph160 (x : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * x) * Complex.I)
noncomputable def dig160 (x : ℝ) : ℂ := ∑ d ∈ Finset.range 9, ph160 ((d+1:ℝ) * x)
noncomputable def coef160 (s h : ℕ) : ℂ := ∏ j ∈ Finset.range s, dig160 (h / (10:ℝ)^(j+1))
def free160 (s n : ℕ) : Prop := ∀ j < s, n / 10^j % 10 ≠ 0

lemma dnOrth160 (x : ℝ) (k : ℕ) (hk : 0 < k) (lt : k < 10) :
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

lemma dnNorm160 (t : ℝ) : ‖ph160 t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma dnDigit160 (t : ℝ) : ‖dig160 t‖ = ‖∑ j ∈ range 9, ph160 t ^ j‖ := by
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

lemma dnStep160 (z : ℂ) (hz : ‖z‖ = 1) (m : ℕ) :
    ‖∑ j ∈ range (m+1), z^j‖^2 =
      ‖∑ j ∈ range m, z^j‖^2 + 1 + 2 * ∑ j ∈ range m, (z^(j+1)).re := by
  have sh : (∑ j ∈ range m, z^(j+1)) = z * ∑ j ∈ range m, z^j := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => pow_succ' z j
  rw [sum_range_succ', pow_zero, Complex.sq_norm, Complex.normSq_add, Complex.normSq_one,
    map_one, mul_one, Complex.normSq_eq_norm_sq, ← Complex.re_sum, sh,
    norm_mul, hz, one_mul]

lemma dnEnergy160 (x : ℝ) (m : ℕ) (hm : m < 10) :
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

lemma dnScalar160 (c D : ℝ) (hc : c^2 ≤ 1) :
    36*D ≤ 3*(4-3*c)*D^2 + (4+3*c)*(7+9*c^2) := by
  have pos : 0 < 4-3*c := by nlinarith [sq_nonneg (c-1)]
  apply le_of_mul_le_mul_left _ pos
  nlinarith only [sq_nonneg ((4-3*c)*D-6), mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hc)]

lemma dnWeight160 (z : ℂ) (hz : ‖z‖ = 1) :
    (1-z.re)*‖∑ j ∈ range 9, z^j‖^2 = 1-(z^9).re := by
  have id := congrArg Complex.normSq (geom_sum_mul z 9)
  have unit : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  rw [Complex.normSq_mul, Complex.normSq_sub, Complex.normSq_sub, unit, map_pow,
    unit, one_pow, Complex.normSq_one, map_one, mul_one, mul_one,
    Complex.normSq_eq_norm_sq] at id
  linarith only [id]

lemma dnPoint160 (z : ℂ) (hz : ‖z‖ = 1) :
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

theorem digitNorm160 (x : ℝ) :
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


lemma dfAdd160 (x y : ℝ) : ph160 (x + y) = ph160 x * ph160 y := by
  unfold ph160
  rw [← Complex.exp_add]
  push_cast
  ring_nf

lemma dfPow160 (x : ℝ) (i : ℕ) : ph160 x ^ i = ph160 (x * i) := by
  unfold ph160
  rw [← Complex.exp_nat_mul]
  push_cast
  ring_nf

lemma dfOne160 (x : ℝ) : ph160 x = 1 ↔ ∃ z : ℤ, x = z := by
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
lemma dfCoef160 (s u i : ℕ) : coef160 s (u + 10^s*i) = coef160 s u := by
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

lemma dfRange160 (g : ℕ → ℂ) (D b : ℕ) :
    (∑ h ∈ range (D*b), g h) = ∑ u ∈ range D, ∑ i ∈ range b, g (u + D*i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_range_add, ih, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_range_succ, add_comm u (D*b)]

-- Orthogonality in the last frequency digit isolates the units digit of n.
lemma dfGeo160 (d n : ℕ) (hd : d ∈ range 9) :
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
lemma dfTerm160 (s u n d : ℕ) (hd : d ∈ range 9) :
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

lemma dfDigit160 (s u n : ℕ) :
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

lemma dfFree160 (s n : ℕ) :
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

theorem digitFourier160 (s n : ℕ) [Decidable (free160 s n)] :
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

lemma splitRange160 {M : Type*} [AddCommMonoid M] (g : ℕ → M) (D b : ℕ) :
    (∑ h ∈ range (D*b), g h) = ∑ u ∈ range D, ∑ i ∈ range b, g (u + D*i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_range_add, ih, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_range_succ, add_comm u (D*b)]

theorem digitAvg160 (s : ℕ) : ∑ h ∈ range (10^s), ‖coef160 s h‖ ≤ (23:ℝ)^s := by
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

lemma pgPower160 (x : ℝ) (t : ℕ) :
    ph160 (x*t) = ph160 x ^ t := by
  rw [ph160, ph160, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma pgShift160 (x : ℝ) (v : ℕ) :
    ph160 (x+v) = ph160 x := by
  unfold ph160
  rw [show (↑(2*π*(x+v)) : ℂ) * Complex.I =
    ↑(2*π*x) * Complex.I + v * (2 * π * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma pgReduce160 (k d : ℕ) (hd : 0 < d) :
    ph160 ((k:ℝ)/d) = ph160 (((k%d : ℕ) : ℝ)/d) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have val : (k : ℝ) = ((k%d : ℕ) : ℝ) + d * ((k/d : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div k d).symm
  have eq : (k:ℝ)/d = ((k%d : ℕ) : ℝ)/d + ((k/d : ℕ) : ℝ) := by
    apply (div_eq_iff hd'.ne').mpr
    rw [add_mul, div_mul_cancel₀ _ hd'.ne', mul_comm _ (d:ℝ)]
    exact val
  rw [eq, pgShift160]

lemma pgGeo160 (L : ℕ) (x y : ℝ) (hy : 0 < y) (small : 2*y ≤ 1)
    (same : Real.sin (π*x) = Real.sin (π*y)) :
    ‖∑ t ∈ range L, ph160 x ^ t‖ ≤ 1/y := by
  have sin := Real.le_sin_mul (by positivity) small
  rw [show π/2 * (2*y) = π*y by ring] at sin
  have den : 2*y ≤ ‖ph160 x - 1‖ := by
    rw [ph160, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
      Real.norm_eq_abs, show 2*π*x/2 = π*x by ring, same]
    exact (by linarith : 2*y ≤ 2*Real.sin (π*y)).trans (le_abs_self _)
  have bd : ‖∑ t ∈ range L, ph160 x ^ t‖ * ‖ph160 x - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, ph160, Complex.norm_exp_ofReal_mul_I, one_pow, norm_one]
    norm_num
  rw [le_div_iff₀ hy]
  linarith only [(mul_le_mul_of_nonneg_left den (norm_nonneg _)).trans bd]

lemma pgRatio160 (L d b : ℕ) (hb : 0 < b) (bd : b < d) :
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

lemma pgHarmonic160 (S : Finset ℕ) (g Q : ℕ) (a b : ℕ → ℕ)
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

lemma pgClear160 (q h L d k g v : ℕ) (dg : g*d = q) (kg : g*k = h)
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

lemma pgDistinct160 (q d k g : ℕ) (dg : g*d = q)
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

theorem progression160 (q h L : ℕ) (hq : 0 < q) (hh : ¬ q ∣ h)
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

theorem fft160 (s n : ℕ) [Decidable (free160 s n)] :
    (∑ h ∈ range (10^s), conj (coef160 s h) * ph160 ((h:ℝ)*n/10^s)) =
      if free160 s n then (10:ℂ)^s else 0 := by
  have e := congrArg (conj : ℂ → ℂ) (digitFourier160 s n)
  have f (x : ℝ) : conj (ph160 (-x)) = ph160 x := by
    simp [ph160,← Complex.exp_conj,map_ofNat]
  rw [map_sum] at e
  simp only [map_mul,neg_mul,neg_div,f] at e
  rw [e]
  split <;> simp [map_ofNat]


noncomputable def wiggle160 (s q h : ℕ) (S : Finset ℕ) (u w : ℕ → ℕ) (L : ℕ) : ℂ :=
  ∑ i ∈ S, ph160 ((h:ℝ)*u i/10^s) * ∑ t ∈ range L, ph160 ((h:ℝ)*w i*t/q)

open scoped Classical in
noncomputable def hits160 (s B : ℕ) (S : Finset ℕ) (u w : ℕ → ℕ) (L : ℕ) : ℕ :=
  ∑ i ∈ S, ((range L).filter fun t => free160 s (u i + B*w i*t)).card

theorem flexTransform160 (s B q : ℕ) (qpos : 0 < q) (shape : B*q = 10^s) (S : Finset ℕ) (u w : ℕ → ℕ) (L : ℕ) :
    (∑ h ∈ range (10^s), conj (coef160 s h) * wiggle160 s q h S u w L) =
      (10:ℂ)^s * hits160 s B S u w L := by
  classical
  unfold wiggle160 hits160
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
      ph160 ((h:ℝ)*u i/10^s) * ph160 ((h:ℝ)*w i*t/q) =
        ph160 ((h:ℝ)*(↑(u i + B*w i*t : ℕ):ℝ)/10^s) := by
    rw [← dfAdd160]
    congr 1
    push_cast
    have bpos : 0 < B := Nat.pos_of_ne_zero (by intro h;rw [h,zero_mul] at shape;exact (by positivity : 0 < (10:ℕ)^s).ne shape)
    rw [show (10:ℝ)^s = B * (q:ℝ) by exact_mod_cast shape.symm]
    field_simp
  simp_rw [split]
  rw [fft160]
  split <;> simp

theorem flexBound160 (s q h L : ℕ) (hq : 0 < q) (hh : ¬q ∣ h)
    (S : Finset ℕ) (u w : ℕ → ℕ) (unit : ∀ i ∈ S, Nat.Coprime (w i) (q))
    (inj : ∀ i ∈ S, ∀ j ∈ S, w i % q = w j % q → i = j) :
    ‖wiggle160 s q h S u w L‖ ≤ 4*(q:ℝ)*(1+Real.log ((q:ℝ))) := by
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_mul,dnNorm160,one_mul]
  exact
    progression160 (q) h L (by positivity) hh S w unit inj

theorem flexExact160 (s q h L : ℕ) (hq : 0 < q) (hh : q ∣ h)
    (S : Finset ℕ) (u w : ℕ → ℕ) :
    wiggle160 s q h S u w L = ((L:ℂ)/q) * wiggle160 s q h S u w (q) := by
  obtain ⟨k,rfl⟩ := hh
  have one (i t : ℕ) : ph160 ((↑(q*k : ℕ):ℝ)*w i*t/q) = 1 := by
    refine (dfOne160 _).mpr ⟨(k:ℤ)*w i*t,?_⟩
    push_cast
    field_simp
  unfold wiggle160
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [one,sum_const,card_range,nsmul_eq_mul]
  have hqc : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  field_simp


theorem flexZero160 (s q h : ℕ) (hq : 0 < q) (hh : ¬q ∣ h)
    (S : Finset ℕ) (u w : ℕ → ℕ) (unit : ∀ i ∈ S, Nat.Coprime (w i) q) :
    wiggle160 s q h S u w q = 0 := by
  unfold wiggle160
  refine sum_eq_zero fun i hi => ?_
  have hne : ph160 ((h:ℝ)*w i/q) ≠ 1 := by
    intro he
    obtain ⟨z,hz⟩ := (dfOne160 _).mp he
    have e : (h:ℤ)*w i = z*q := by
      exact_mod_cast (div_eq_iff (by positivity : (q:ℝ) ≠ 0)).mp hz
    have dvd : (q:ℤ) ∣ (h:ℤ)*w i := ⟨z,by rw [e,mul_comm]⟩
    exact hh ((unit i hi).symm.dvd_of_dvd_mul_right (by exact_mod_cast dvd))
  have pow : ph160 ((h:ℝ)*w i/q) ^ q = 1 := by
    rw [dfPow160]
    exact (dfOne160 _).mpr ⟨(h:ℤ)*w i,by push_cast; field_simp⟩
  have eq (t : ℕ) : ph160 ((h:ℝ)*w i*t/q) = ph160 ((h:ℝ)*w i/q) ^ t := by
    rw [dfPow160]
    congr 1
    ring
  simp_rw [eq]
  rw [geom_sum_eq hne, pow,sub_self,zero_div,mul_zero]

theorem flexDeviation160 (s q h L : ℕ) (hq : 0 < q) (S : Finset ℕ) (u w : ℕ → ℕ)
    (unit : ∀ i ∈ S, Nat.Coprime (w i) q)
    (inj : ∀ i ∈ S, ∀ j ∈ S, w i % q = w j % q → i = j) :
    ‖wiggle160 s q h S u w L - ((L:ℂ)/q) * wiggle160 s q h S u w q‖ ≤
      4*q*(1+Real.log q) := by
  by_cases hh : q ∣ h
  · have lg := Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast hq)
    rw [flexExact160 s q h L hq hh S u w,sub_self,norm_zero]
    positivity
  rw [flexZero160 s q h hq hh S u w unit,mul_zero,sub_zero]
  exact flexBound160 s q h L hq hh S u w unit inj

theorem flexError160 (s B q L : ℕ) (hq : 0 < q) (shape : B*q = 10^s) (S : Finset ℕ) (u w : ℕ → ℕ)
    (unit : ∀ i ∈ S, Nat.Coprime (w i) (q))
    (inj : ∀ i ∈ S, ∀ j ∈ S, w i % q = w j % q → i = j) :
    (hits160 s B S u w L:ℝ) ≤ L/(q:ℝ) * hits160 s B S u w (q) +
      4*(23/10:ℝ)^s*q*(1+Real.log ((q:ℝ))) := by
  let a := (hits160 s B S u w L:ℝ) - L/(q:ℝ) * hits160 s B S u w (q)
  let R := 4*(q:ℝ)*(1+Real.log ((q:ℝ)))
  have pos : 0 ≤ R := by
    have := Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast hq)
    unfold R
    positivity
  have main : ‖(10:ℂ)^s * (a:ℂ)‖ ≤ (23:ℝ)^s * R := by
    dsimp only [a]
    push_cast
    rw [mul_sub,← flexTransform160 s B q hq shape, mul_left_comm ((10:ℂ)^s) ((L:ℂ)/q), ← flexTransform160 s B q hq shape,
      mul_sum,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (digitAvg160 s) pos))
    rw [sum_mul]
    refine sum_le_sum fun h _ => ?_
    rw [mul_left_comm ((L:ℂ)/q), ← mul_sub,norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (flexDeviation160 s q h L hq S u w unit inj) (norm_nonneg _)
  rw [norm_mul,norm_pow,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs] at main
  have bound : a ≤ 4*(23/10:ℝ)^s*q*(1+Real.log ((q:ℝ))) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 10^s by positivity)
    refine (mul_le_mul_of_nonneg_left (le_abs_self a) (by positivity)).trans (main.trans_eq ?_)
    dsimp only [R]
    rw [div_pow]
    field_simp
  exact sub_le_iff_le_add'.mp bound

theorem grouped160 (s B q L : ℕ) (hq : 0 < q) (shape : B*q = 10^s)
    (S : Finset ℕ) (u w g : ℕ → ℕ) (unit : ∀ i ∈ S, Nat.Coprime (w i) q)
    (maps : ∀ i ∈ S, g i ∈ range (20*B))
    (inj : ∀ i ∈ S, ∀ j ∈ S, g i = g j → w i % q = w j % q → i = j) :
    (hits160 s B S u w L:ℝ) ≤ L/(q:ℝ) * hits160 s B S u w q +
      20*B * (4*(23/10:ℝ)^s*q*(1+Real.log q)) := by
  let V := fun j => S.filter (fun i => g i = j)
  have f (n : ℕ) : (hits160 s B S u w n:ℝ) =
      ∑ j ∈ range (20*B), (hits160 s B (V j) u w n:ℝ) := by
    unfold hits160 V
    rw [← Nat.cast_sum,sum_fiberwise_of_maps_to maps]
  rw [f L, f q, mul_sum]
  have h := sum_le_sum (s:=range (20*B)) (fun j _ =>
    flexError160 s B q L hq shape (V j) u w
      (fun i hi => unit i (mem_filter.mp hi).1)
      (fun i hi i' hi' => inj i (mem_filter.mp hi).1 i' (mem_filter.mp hi').1
        ((mem_filter.mp hi).2.trans (mem_filter.mp hi').2.symm)))
  rw [sum_add_distrib, sum_const,card_range,nsmul_eq_mul] at h
  push_cast at h
  exact h

def weight160 (r : ℕ) : ℕ :=
  [81,99,81,103,81,99,81,104][r%8]?.getD 0

def step160 (r j : ℕ) : ℕ :=
  if r%2 = (j+1)%2 then weight160 (5 * ((r % 16 + 16 - (j+1))/2)) else 0

theorem budget160 (r : ℕ) :
    (∑ j ∈ range 9, (step160 r j : ℝ)) ≤ weight160 r * (451/100:ℝ) := by
  have check : ∀ i : Fin 16,
      (∑ j ∈ range 9, step160 i.val j) * 100 ≤ weight160 i.val * 451 := by decide +kernel
  have fix : ∀ j, step160 (r%16) j = step160 r j := by
    intro j
    simp only [step160, Nat.mod_mod,show r%16%2 = r%2 by omega]
  have w : weight160 (r%16) = weight160 r := by
    simp only [weight160,show r%16%8 = r%8 by omega]
  have h := check ⟨r%16,by omega⟩
  simp only [w,fix] at h
  rw [← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ) < 100)]
  exact_mod_cast h

theorem applyStep160 (q r j : ℕ) (hj : j < 9)
    (eq : (10*q+(j+1))%16 = r%16) : weight160 q = step160 r j := by
  have check : ∀ a : Fin 8, ∀ b : Fin 9,
      weight160 a.val = step160 ((10*a.val+(b.val+1))%16) b.val := by decide +kernel
  have h := check ⟨q%8,by omega⟩ ⟨j,hj⟩
  have wk : weight160 (q%8) = weight160 q := by simp [weight160]
  have eq2 : (10*(q%8)+(j+1))%16 = r%16 := by omega
  have sk : step160 (r%16) j = step160 r j := by
    simp only [step160, Nat.mod_mod,show r%16%2 = r%2 by omega]
  simpa only [wk,eq2,sk] using h

theorem words160 (s : ℕ) (S : Finset ℕ) (r : ℕ)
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

theorem freeMod160 (s n : ℕ) : free160 s (n % 10^s) ↔ free160 s n := by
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

theorem cycle160 (s u w : ℕ) (unit : Nat.Coprime w (5^s)) (A : Finset ℕ)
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

theorem density160 (s a : ℕ) (ha : a ≤ s) (S : Finset ℕ) (r : ℕ)
    (bound : ∀ x ∈ S, x < 10^s) (word : ∀ x ∈ S, free160 s x)
    (res : ∀ x ∈ S, x % 2^a = r % 2^a) :
    (2:ℝ)^a * S.card ≤ 104 * (902/100:ℝ)^s := by
  induction s, ha using Nat.le_induction generalizing S with
  | base =>
    have high : weight160 r ≤ 104 := by
      have check : ∀ i : Fin 8, weight160 i.val ≤ 104 := by decide
      simpa [weight160] using check ⟨r%8, by omega⟩
    calc
      _ ≤ (2:ℝ)^a * (104 * (451/100:ℝ)^a) :=
        mul_le_mul_of_nonneg_left ((words160 a S r bound word res).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast high) (by positivity))) (by positivity)
      _ = _ := by
        rw [← mul_assoc, mul_comm ((2:ℝ)^a) 104, mul_assoc, ← mul_pow]
        norm_num
  | succ k hak ih =>
    let top (x : ℕ) := x / 10^k
    let low (x : ℕ) := x % 10^k
    let A (j : ℕ) := S.filter fun x => top x = j
    have mass : (S.card:ℝ) = ∑ j ∈ Icc 1 9, ((A j).card:ℝ) := by
      have sub : ∀ x ∈ S, top x ∈ Icc 1 9 := by
        intro x hx
        have lt : x / 10^k < 10 :=
          (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10^k)).mpr
            (by rw [← pow_succ']; exact bound x hx)
        have nz := word x hx k (Nat.lt_succ_self _)
        rw [Nat.mod_eq_of_lt lt] at nz
        exact mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr nz, Nat.le_of_lt_succ lt⟩
      exact_mod_cast (card_eq_sum_card_fiberwise sub)
    have estimate (j : ℕ) (_hj : j ∈ Icc 1 9) :
        (2:ℝ)^a * (A j).card ≤ 104 * (902/100:ℝ)^k := by
      have inj : Set.InjOn low (A j) := by
        intro x hx y hy he
        have same : x / 10^k = y / 10^k :=
          (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
        unfold low at he
        calc
          x = x % 10^k + 10^k * (x / 10^k) := (Nat.mod_add_div x _).symm
          _ = y := by rw [he, same, Nat.mod_add_div]
      rw [← card_image_of_injOn inj]
      apply ih
      · intro y hy
        obtain ⟨x, _, rfl⟩ := mem_image.mp hy
        exact Nat.mod_lt _ (by positivity)
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        exact (freeMod160 k x).mpr fun i hi =>
          word x (mem_filter.mp hx).1 i (Nat.lt_succ_of_lt hi)
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        have d : 2^a ∣ 10^k := (pow_dvd_pow 2 hak).trans
          (pow_dvd_pow_of_dvd (by decide : 2 ∣ (10:ℕ)) k)
        unfold low
        rw [Nat.mod_mod_of_dvd _ d]
        exact res x (mem_filter.mp hx).1
    rw [mass, mul_sum]
    refine (sum_le_sum estimate).trans ?_
    rw [sum_const, nsmul_eq_mul, show (Icc 1 9 : Finset ℕ).card = 9 by decide, pow_succ]
    push_cast
    linarith [show 0 ≤ (902/100:ℝ)^k by positivity]

theorem flexibleCycle160 (s q B u w : ℕ) (hs : 1 ≤ s) (eq : B*q = 10^s)
    (shape : ∃ a : ℕ, a ≤ s ∧ B = 2^a * 5) (unit : Nat.Coprime w q)
    (A : Finset ℕ) (sub : A ⊆ range q) (ok : ∀ t ∈ A, free160 s (u+B*w*t)) :
    (B:ℝ) * A.card ≤ 520 * (902/100:ℝ)^s := by
  obtain ⟨a, ha, hB⟩ := shape
  have large : 10 ≤ 10^s := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hs
  have bp : B ≠ 0 := by rw [hB]; positivity
  let g (t : ℕ) := (u+B*w*t) % 10^s
  have inj : Set.InjOn g A := by
    intro x hx y hy he
    change u+B*w*x ≡ u+B*w*y [MOD 10^s] at he
    rw [← eq, mul_assoc B w x, mul_assoc B w y] at he
    have h : x ≡ y [MOD q] :=
      Nat.ModEq.cancel_left_of_coprime unit.symm
        (Nat.ModEq.mul_left_cancel' bp (Nat.ModEq.add_left_cancel' u he))
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp (sub hx)),
      Nat.mod_eq_of_lt (mem_range.mp (sub hy))] at h
  have bound : ∀ y ∈ A.image g, y < 10^s := by
    intro y hy
    obtain ⟨t, _, rfl⟩ := mem_image.mp hy
    exact Nat.mod_lt _ (by omega)
  have word : ∀ y ∈ A.image g, free160 s y := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
    exact (freeMod160 s _).mpr (ok t ht)
  have res : ∀ y ∈ A.image g, y % 2^a = u % 2^a := by
    intro y hy
    obtain ⟨t, _, rfl⟩ := mem_image.mp hy
    have d : 2^a ∣ 10^s := (show 2^a ∣ B from ⟨5, hB⟩).trans ⟨q, eq.symm⟩
    unfold g
    rw [Nat.mod_mod_of_dvd _ d, hB, mul_assoc (2^a) 5 w, mul_assoc (2^a) (5*w) t,
      Nat.add_mul_mod_self_left]
  have estimate := density160 s a ha (A.image g) u bound word res
  rw [card_image_of_injOn inj] at estimate
  rw [hB]
  push_cast
  linarith


lemma utTrim160 {s a : ℕ} {u : ENat} (h : (s : ENat) ≤ u + a) :
    ((s-a : ℕ) : ENat) ≤ u := by
  by_cases ha : a ≤ s
  · apply (ENat.add_le_add_iff_right (ENat.natCast_ne_top a)).mp
    rw [← Nat.cast_add, Nat.sub_add_cancel ha]
    exact h
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge ha)]

lemma utSplit160 (i j n r s a b c : ℕ) (hj : Nat.Coprime j 10)
    (cls : i ≡ j [MOD 20]) (va : emultiplicity (2:ℤ) (n:ℤ) = a)
    (vb : emultiplicity (5:ℕ) n = b)
    (eq : 2^c*i^n ≡ 2^c*j^n [MOD 2^r*5^s]) :
    i ≡ j [MOD 2^(r-c-a)*5^(s-b)] := by
  have two : i^n ≡ j^n [MOD 2^(r-c)] := by
    by_cases h : c ≤ r
    · have h2 := eq.of_mul_right (5^s)
      rw [show (2:ℕ)^r = 2^c * 2^(r-c) from by rw [← pow_add, Nat.add_sub_of_le h]] at h2
      exact Nat.ModEq.mul_left_cancel' (by positivity) h2
    · simp [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.ModEq, Nat.mod_one]
  have five : i^n ≡ j^n [MOD 5^s] :=
    Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 5 2))
      (eq.of_mul_left (2^r))
  apply (Nat.modEq_and_modEq_iff_modEq_mul
      (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 5))).mp
  constructor
  · have cl : (4 : ℤ) ∣ (j:ℤ)-i := by
      exact_mod_cast (cls.of_dvd (by decide : 4 ∣ 20)).dvd
    have nd : ¬ (2 : ℤ) ∣ (j:ℤ) := by
      exact_mod_cast Nat.prime_two.coprime_iff_not_dvd.mp
        (hj.symm.of_dvd_left (by decide : 2 ∣ 10))
    rw [Nat.modEq_iff_dvd, Nat.cast_pow, Nat.cast_ofNat, pow_dvd_iff_le_emultiplicity]
    rw [Nat.modEq_iff_dvd, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_pow,
      pow_dvd_iff_le_emultiplicity, Int.two_pow_sub_pow' n cl nd, va] at two
    exact utTrim160 two
  · have cl : (↑(5 : ℕ) : ℤ) ∣ (j:ℤ)-i :=
      (cls.of_dvd (by decide : 5 ∣ 20)).dvd
    have nd : ¬ (↑(5 : ℕ) : ℤ) ∣ (j:ℤ) := by
      rw [Int.natCast_dvd_natCast]
      exact (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mp
        (hj.symm.of_dvd_left (by decide : 5 ∣ 10))
    rw [Nat.modEq_iff_dvd, Nat.cast_pow, pow_dvd_iff_le_emultiplicity]
    rw [Nat.modEq_iff_dvd, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
      pow_dvd_iff_le_emultiplicity,
      Int.emultiplicity_pow_sub_pow (by decide : Nat.Prime 5) (by decide) cl nd n, vb] at five
    exact utTrim160 five

theorem unitsLow160 (s k i j : ℕ) (hs : 1 ≤ s) (hi : Nat.Coprime i 10)
    (hj : Nat.Coprime j 10) (cls : i % 20 = j % 20)
    (eq : (2^k*i)^40 % 10^s = (2^k*j)^40 % 10^s) :
    i % (2^(s-(40*k+3))*5^(s-1)) = j % (2^(s-(40*k+3))*5^(s-1)) := by
  -- The cancellation also holds for s = 0 and only needs the second unit.
  have _ := And.intro hs hi
  rw [← Nat.sub_sub]
  apply utSplit160 i j 40 s s 3 1 (40*k) hj cls
  · exact emultiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  · exact emultiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  · rwa [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm k, show (10:ℕ)^s = 2^s*5^s from
      mul_pow 2 5 s] at eq

theorem unitsHigh160 (s k i j : ℕ) (hs : 1 ≤ s) (hi : Nat.Coprime i 10)
    (hj : Nat.Coprime j 10) (cls : i % 20 = j % 20)
    (eq : 2^(40*k+3-s)*i^39 % (2^(s-(40*k+3))*5^(s-1)) =
      2^(40*k+3-s)*j^39 % (2^(s-(40*k+3))*5^(s-1))) :
    i % (2^(s-(40*k+3))*5^(s-1)) = j % (2^(s-(40*k+3))*5^(s-1)) := by
  -- The cancellation also holds for s = 0 and only needs the second unit.
  have _ := And.intro hs hi
  have out := utSplit160 i j 39 (s-(40*k+3)) (s-1) 0 0 (40*k+3-s) hj cls
    (emultiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide))
    (emultiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)) eq
  rwa [Nat.sub_zero, Nat.sub_zero, show s-(40*k+3)-(40*k+3-s) = s-(40*k+3) by omega] at out

theorem linear160 (s k i t : ℕ) (hs : 1 ≤ s)
    (ok : free160 (2*s) ((2^k*(i+10^s*t))^40)) :
    free160 s ((2^k*i)^40) ∧
    free160 s ((2^k*i)^40 / 10^s + (2^(min s (40*k+3))*5)*(2^(40*k+3-s)*i^39)*t) := by
  -- Keep the quadratic remainder explicit, since it vanishes in both blocks.
  have expansion (a b j : ℕ) :
      ∃ r : ℕ, (a+b)^(j+1) = a^(j+1) + (j+1)*a^j*b + b^2*r := by
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨r, hr⟩ := ih
      refine ⟨(j+1)*a^j + r*(a+b), ?_⟩
      rw [pow_succ (a+b), hr, pow_succ a (j+1), pow_succ a j]
      ring
  obtain ⟨r, hr⟩ := expansion i (10^s*t) 39
  have coeff : (2^(min s (40*k+3))*5)*(2^(40*k+3-s)*i^39) =
      (2^k)^40 * 40 * i^39 := by
    rw [mul_mul_mul_comm, ← pow_add, show min s (40*k+3)+(40*k+3-s) = 40*k+3 by omega,
      pow_add, ← pow_mul 2 k 40, mul_comm k 40]
    ring
  have val : (2^k*(i+10^s*t))^40 =
      (2^k*i)^40 + 10^s * ((2^(min s (40*k+3))*5)*(2^(40*k+3-s)*i^39)*t +
        10^s * ((2^k)^40*t^2*r)) := by
    rw [mul_pow, hr, mul_pow (2^k) i, coeff]
    ring
  have low : (2^k*(i+10^s*t))^40 % 10^s = (2^k*i)^40 % 10^s := by
    rw [val, Nat.add_mul_mod_self_left]
  have high : (2^k*(i+10^s*t))^40 / 10^s % 10^s =
      ((2^k*i)^40 / 10^s + (2^(min s (40*k+3))*5)*(2^(40*k+3-s)*i^39)*t) % 10^s := by
    rw [val, Nat.add_mul_div_left _ _ (by positivity), ← add_assoc, Nat.add_mul_mod_self_left]
  constructor
  · rw [← freeMod160, ← low]
    exact (freeMod160 _ _).mpr fun j hj => ok j (by omega)
  · rw [← freeMod160, ← high]
    apply (freeMod160 _ _).mpr
    intro j hj
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    exact ok (s+j) (by omega)

theorem factor160 (s k : ℕ) (hs : 1 ≤ s) :
    (2^(min s (40*k+3))*5)*(2^(s-(40*k+3))*5^(s-1)) = 10^s := by
  rw [mul_mul_mul_comm, ← pow_add, show min s (40*k+3)+(s-(40*k+3)) = s by omega,
    ← pow_succ' 5, Nat.sub_add_cancel hs, ← mul_pow]
  rfl

theorem slopeUnit160 (s k i : ℕ) (hi : Nat.Coprime i 10) :
    Nat.Coprime (2^(40*k+3-s)*i^39) (2^(s-(40*k+3))*5^(s-1)) := by
  have sep : Nat.Coprime (2^(40*k+3-s)) (2^(s-(40*k+3))) := by
    rcases le_total s (40*k+3) with h|h
    · simp [Nat.sub_eq_zero_of_le h]
    · simp [Nat.sub_eq_zero_of_le h]
  have h2 := Nat.Coprime.of_dvd_right (by decide : 2 ∣ 10) hi
  have h5 := Nat.Coprime.of_dvd_right (by decide : 5 ∣ 10) hi
  exact (sep.mul_right (((show Nat.Coprime 2 5 by decide).pow_left _).pow_right _)).mul_left
    (((h2.pow_right _).mul_right (h5.pow_right _)).pow_left _)

theorem class160 (s k K : ℕ) (hs : 1 ≤ s) (S : Finset ℕ)
    (inside : ∀ i ∈ S, K ≤ i ∧ i < K + 10^s)
    (unit : ∀ i ∈ S, Nat.Coprime i 10)
    (ok : ∀ i ∈ S, free160 s ((2^k*i)^40)) :
    (S.card:ℝ) ≤ 83200 * (902/100:ℝ)^s := by
  let a := min s (40*k)
  let x (i : ℕ) := (2^k*i)^40 % 10^s
  have mass : (2:ℝ)^a * (S.image x).card ≤ 104 * (902/100:ℝ)^s := by
    refine density160 s a (min_le_left _ _) (S.image x) 0 ?_ ?_ ?_
    · intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact Nat.mod_lt _ (by positivity)
    · intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact (freeMod160 s _).mpr (ok _ hi)
    · intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      have dv : 2^a ∣ 10^s := (pow_dvd_pow _ (min_le_left _ _)).trans
        (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) s)
      unfold x
      rw [Nat.mod_mod_of_dvd _ dv, Nat.zero_mod, mul_pow, ← pow_mul, Nat.mul_comm k]
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right _ _)) _)
  let q := 2^(s-(40*k+3))*5^(s-1)
  let B := 2^(min s (40*k+3))*5
  have qp : 0 < q := by unfold q; positivity
  have bound : B ≤ 40 * 2^a := by
    have le : min s (40*k+3) ≤ a + 3 := by unfold a; omega
    calc
      B ≤ 2^(a+3)*5 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le)
      _ = _ := by rw [pow_add]; ring
  let f (i : ℕ) := (x i, i%20, (i-K)/q)
  have size : S.card ≤ (S.image x).card * (20 * B) := by
    rw [← card_range 20, ← card_range B, ← card_product, ← card_product]
    refine card_le_card_of_injOn f ?_ ?_
    · intro i hi
      refine mem_product.mpr ⟨mem_image_of_mem x hi,
        mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), mem_range.mpr ?_⟩⟩
      change (i-K)/q < B
      rw [Nat.div_lt_iff_lt_mul qp, show B*q = 10^s from factor160 s k hs]
      have := inside i hi
      omega
    · intro i hi j hj he
      simp only [f, Prod.mk.injEq] at he
      have eq : i ≡ j [MOD q] :=
        unitsLow160 s k i j hs (unit _ hi) (unit _ hj) he.2.1 he.1
      have hki := (inside i hi).1
      have hkj := (inside j hj).1
      have low : (i-K)%q = (j-K)%q := eq.sub_right hki hkj
      have same : i-K = j-K := by
        calc
          _ = (i-K)%q + q*((i-K)/q) := (Nat.mod_add_div _ _).symm
          _ = (j-K)%q + q*((j-K)/q) := by rw [low, he.2.2]
          _ = _ := Nat.mod_add_div _ _
      omega
  calc
    (S.card:ℝ) ≤ (S.image x).card * (20 * (40 * (2:ℝ)^a)) := by
      exact_mod_cast size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 20 bound))
    _ = 800 * ((2:ℝ)^a * (S.image x).card) := by ring
    _ ≤ 800 * (104 * (902/100:ℝ)^s) := mul_le_mul_of_nonneg_left mass (by norm_num)
    _ = _ := by ring

open scoped Classical in
theorem fitbase160 (s k K : ℕ) (hs : 1 ≤ s) (A : Finset ℕ)
    (inside : ∀ i ∈ A, K ≤ i ∧ i < K + 29^s)
    (unit : ∀ i ∈ A, Nat.Coprime i 10)
    (ok : ∀ i ∈ A, free160 (2*s) ((2^k*i)^40))
    (S : Finset ℕ)
    (sub : ∀ i, K ≤ i → i < K + 10^s → Nat.Coprime i 10 → free160 s ((2^k*i)^40) → i ∈ S) :
    A.card ≤ hits160 s (2^(min s (40*k+3))*5) S (fun i => (2^k*i)^40 / 10^s)
      (fun i => 2^(40*k+3-s)*i^39) (29^s / 10^s + 1) := by
  let r (i : ℕ) := K + (i-K)%10^s
  let t (i : ℕ) := (i-K)/10^s
  have split (i : ℕ) (hi : i ∈ A) : r i + 10^s*t i = i := by
    unfold r t
    rw [add_assoc, Nat.mod_add_div, Nat.add_sub_of_le (inside i hi).1]
  have test (i : ℕ) (hi : i ∈ A) :=
    linear160 s k (r i) (t i) hs (by rw [split i hi]; exact ok i hi)
  have covers (i : ℕ) (hi : i ∈ A) : r i ∈ S := by
    refine sub _ (Nat.le_add_right _ _)
      (Nat.add_lt_add_left (Nat.mod_lt _ (by positivity)) _) ?_ (test i hi).1
    have eq : r i ≡ i [MOD 10^s] := by
      change r i % 10^s = i % 10^s
      exact (Nat.add_mul_mod_self_left (r i) (10^s) (t i)).symm.trans
        (congrArg (fun z => z % 10^s) (split i hi))
    have div : 10 ∣ 10^s := by simpa using pow_dvd_pow (10:ℕ) hs
    exact (eq.of_dvd div).gcd_eq.trans (unit _ hi)
  rw [card_eq_sum_card_fiberwise covers, hits160]
  refine sum_le_sum fun j _ => card_le_card_of_injOn t ?_ ?_
  · intro i hi
    obtain ⟨ha,eq⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),?_⟩
    · have h := inside i ha
      exact Nat.div_le_div_right (show i-K ≤ 29^s by omega)
    · rw [← eq]
      exact (test i ha).2
  · intro x hx y hy he
    obtain ⟨ax,hx'⟩ := mem_filter.mp hx
    obtain ⟨ay,hy'⟩ := mem_filter.mp hy
    calc
      x = r x + 10^s*t x := (split x ax).symm
      _ = r y + 10^s*t y := by rw [he,hx',hy']
      _ = y := split y ay

theorem ratebase160 (s q B L : ℕ) (hs : 1 ≤ s) (hq : 0 < q) (hb : B*q = 10^s)
    (hl : (L:ℝ) ≤ 2*(29/10:ℝ)^s) (X Y : ℝ)
    (hy : (B:ℝ)*Y ≤ 83200 * (902/100:ℝ)^s * (520 * (902/100:ℝ)^s))
    (bound : X ≤ L/(q:ℝ)*Y + 20*B * (4*(23/10:ℝ)^s*q*(1+Real.log q))) :
    X ≤ 100000000 * (236/10:ℝ)^s := by
  have eb : (B:ℝ)*q = (10:ℝ)^s := by exact_mod_cast hb
  have qp : (0:ℝ) < q := by positivity
  have bp : (0:ℝ) < B := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h qp.le
    rw [eb] at this
    exact (by positivity : (0:ℝ) < 10^s).not_ge this
  have main : L/(q:ℝ)*Y ≤ 86528000 * (236/10:ℝ)^s := by
    calc
      _ = (L:ℝ)/(10:ℝ)^s * (B*Y) := by
        rw [← eb]
        field_simp
      _ ≤ (2*(29/10:ℝ)^s)/(10:ℝ)^s *
          (83200 * (902/100:ℝ)^s * (520 * (902/100:ℝ)^s)) := by
        exact (mul_le_mul_of_nonneg_left hy (by positivity)).trans
          (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hl (by positivity)) (by positivity))
      _ = 86528000 * ((29/10:ℝ)/10 * (902/100) * (902/100))^s := by
        rw [mul_pow, mul_pow, div_pow (29/10:ℝ) 10 s]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
        (by norm_num) s) (by norm_num)
  have qle : (q:ℝ) ≤ (10:ℝ)^s := by
    have d : q ∣ 10^s := by rw [← hb]; exact dvd_mul_left _ _
    exact_mod_cast Nat.le_of_dvd (by positivity : 0 < 10^s) d
  have lg : Real.log q ≤ s * (9:ℝ) := by
    calc
      _ ≤ Real.log ((10:ℝ)^s) := Real.log_le_log qp qle
      _ = s * Real.log (10:ℝ) := Real.log_pow _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]) (by positivity)
  have bern : 1 + Real.log q ≤ 1000 * (1+(3/115:ℝ))^s := by
    have step := one_add_mul_le_pow (show (-2:ℝ) ≤ 3/115 by norm_num) s
    have sp : (1:ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have err : 20*B * (4*(23/10:ℝ)^s*q*(1+Real.log q)) ≤
      80000 * (236/10:ℝ)^s := by
    calc
      _ = 80 * ((B:ℝ)*q) * (23/10:ℝ)^s * (1+Real.log q) := by ring
      _ ≤ 80 * ((B:ℝ)*q) * (23/10:ℝ)^s * (1000 * (1+3/115:ℝ)^s) :=
        mul_le_mul_of_nonneg_left bern (by positivity)
      _ = 80000 * (236/10:ℝ)^s := by
        rw [eb, show (236/10:ℝ) = 10 * (23/10) * (1+3/115) by norm_num, mul_pow, mul_pow]
        ring
  linarith [show 0 ≤ (236/10:ℝ)^s by positivity]


theorem cofactor160 (s k K : ℕ) (hs : 1 ≤ s) (A : Finset ℕ)
    (inside : ∀ i ∈ A, K ≤ i ∧ i < K + 29^s) (unit : ∀ i ∈ A, Nat.Coprime i 10)
    (ok : ∀ i ∈ A, free160 (2*s) ((2^k*i)^40)) :
    (A.card:ℝ) ≤ 100000000 * (236/10:ℝ)^s := by
  classical
  let S := (Ico K (K+10^s)).filter fun i => Nat.Coprime i 10 ∧ free160 s ((2^k*i)^40)
  let u := fun i : ℕ => (2^k*i)^40 / 10^s
  let w := fun i : ℕ => 2^(40*k+3-s)*i^39
  let B := 2^(min s (40*k+3))*5
  let q := 2^(s-(40*k+3))*5^(s-1)
  let L := 29^s / 10^s + 1
  have shape : B*q = 10^s := factor160 s k hs
  have hq : 0 < q := by unfold q; positivity
  have fit : A.card ≤ hits160 s B S u w L := fitbase160 s k K hs A inside unit ok S
    (fun _ lo hi h hf => mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,hi⟩,h,hf⟩)
  have interval (i) (hi : i ∈ S) := mem_Ico.mp (mem_filter.mp hi).1
  have cop (i) (hi : i ∈ S) := (mem_filter.mp hi).2.1
  have slope (i) (hi : i ∈ S) : Nat.Coprime (w i) q := slopeUnit160 s k i (cop i hi)
  have low := class160 s k K hs S interval cop (fun _ hi => (mem_filter.mp hi).2.2)
  have freq : (B:ℝ)*hits160 s B S u w q ≤ 83200 * (902/100:ℝ)^s * (520 * (902/100:ℝ)^s) := by
    unfold hits160
    rw [Nat.cast_sum,mul_sum]
    refine le_trans (sum_le_sum (g:=fun _ => 520 * (902/100:ℝ)^s)
      (fun i hi => flexibleCycle160 s q B (u i) (w i) hs shape
        ⟨_,min_le_left _ _,rfl⟩ (slope i hi) _ (filter_subset _ _) (fun _ ht => (mem_filter.mp ht).2))) ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right low (by positivity)
  let g := fun i => i%20 + 20*((i-K)/q)
  have maps (i) (hi : i ∈ S) : g i ∈ range (20*B) := by
    have small : (i-K)/q < B := by rw [Nat.div_lt_iff_lt_mul hq, shape];have := interval i hi; omega
    apply mem_range.mpr
    unfold g
    omega
  have inj (i) (hi : i ∈ S) (j) (hj : j ∈ S) (hg : g i = g j) (hw : w i % q = w j % q) : i = j := by
    unfold g at hg
    have e : i ≡ j [MOD q] := unitsHigh160 s k i j hs (cop i hi) (cop j hj) (by omega) hw
    have e' : (i-K)%q = (j-K)%q := e.sub_right (interval i hi).1 (interval j hj).1
    have same : (i-K)/q = (j-K)/q := by omega
    have calc1 := Nat.mod_add_div (i-K) q
    rw [e',same,Nat.mod_add_div] at calc1
    have := (interval i hi).1
    have := (interval j hj).1
    omega
  have hl : (L:ℝ) ≤ 2*(29/10:ℝ)^s := by
    have bd : ((29^s / 10^s : ℕ):ℝ) ≤ (29/10:ℝ)^s := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (29^s) (10^s)
    unfold L
    rw [Nat.cast_add,Nat.cast_one]
    linarith [one_le_pow₀ (n:=s) (by norm_num : (1:ℝ) ≤ 29/10)]
  exact (Nat.cast_le.mpr fit).trans (ratebase160 s q B L hs hq shape hl _ _ freq
    (grouped160 s B q L hq shape S u w g slope maps inj))

theorem allbase160 (s K : ℕ) (hs : 1 ≤ s) (A : Finset ℕ)
    (inside : ∀ i ∈ A, K ≤ i ∧ i < K + 29^s) (unit : ∀ i ∈ A, ¬ 5 ∣ i)
    (ok : ∀ i ∈ A, free160 (2*s) (i^40)) :
    (A.card:ℝ) ≤ 1000000000000 * (2368/100:ℝ)^s := by
  let v (i : ℕ) := i.factorization 2
  have slice (k : ℕ) : ((A.filter (fun i => v i = k)).card:ℝ) ≤
      100000000 * (236/10:ℝ)^s := by
    let B := A.filter (fun i => v i = k)
    let g (i : ℕ) := i / 2^k
    have data (i) (hi : i ∈ B) : i ∈ A ∧ 2^k * g i = i ∧ Nat.Coprime (g i) 10 := by
      obtain ⟨ia, iv⟩ := mem_filter.mp hi
      have nz : i ≠ 0 := fun h => unit i ia (h ▸ dvd_zero 5)
      have hd : 2^k ∣ i := iv ▸ Nat.ordProj_dvd i 2
      have c2 : Nat.Coprime (g i) 2 := by
        unfold g
        rw [← iv]
        exact (Nat.coprime_ordCompl Nat.prime_two nz).symm
      have c5 : Nat.Coprime (g i) 5 :=
        Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd hd)
          ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr (unit i ia)).symm
      exact ⟨ia, Nat.mul_div_cancel' hd, c2.mul_right c5⟩
    have inj : Set.InjOn g B := by
      intro i hi j hj he
      exact (data i hi).2.1.symm.trans ((congrArg (2^k * ·) he).trans (data j hj).2.1)
    rw [← card_image_of_injOn inj]
    apply cofactor160 s k (K/2^k) hs
    · intro m hm
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
      obtain ⟨lo, up⟩ := inside i (data i hi).1
      refine ⟨Nat.div_le_div_right lo, ?_⟩
      have h : i ≤ K + 2^k * (29^s - 1) :=
        (show i ≤ K + (29^s - 1) by omega).trans
          (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by positivity)) _)
      have w : 0 < 29^s := by positivity
      have hd := Nat.div_le_div_right (c := 2^k) h
      rw [Nat.add_mul_div_left _ _ (by positivity)] at hd
      unfold g
      omega
    · intro m hm
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
      exact (data i hi).2.2
    · intro m hm
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
      rw [(data i hi).2.1]
      exact ok i (data i hi).1
  -- The remaining multiples lie at distance at least 32^s.
  let E := A.filter fun i => v i ∉ range (5*s)
  have rare (i) (hi : i ∈ E) : K ≤ i ∧ i < K + 29^s ∧ i ≡ 0 [MOD 2^(5*s)] := by
    obtain ⟨ia, iv⟩ := mem_filter.mp hi
    have le : 5*s ≤ v i := le_of_not_gt (fun h => iv (mem_range.mpr h))
    exact ⟨(inside i ia).1, (inside i ia).2,
      Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow _ le).trans (Nat.ordProj_dvd i 2))⟩
  have tail : E.card ≤ 1 := by
    refine card_le_one.mpr fun i hi j hj => ?_
    obtain ⟨il, iu, im⟩ := rare i hi
    obtain ⟨jl, ju, jm⟩ := rare j hj
    have le : 29^s ≤ 2^(5*s) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    exact le_antisymm ((im.trans jm.symm).le_of_lt_add (by omega))
      ((jm.trans im.symm).le_of_lt_add (by omega))
  have total : (A.card:ℝ) ≤ 5*(s:ℝ)*(100000000 * (236/10:ℝ)^s) + 1 := by
    rw [← card_filter_add_card_filter_not (s := A) (fun i => v i ∈ range (5*s)),
      ← sum_card_fiberwise_eq_card_filter, Nat.cast_add, Nat.cast_sum]
    refine add_le_add ?_ (by exact_mod_cast tail)
    refine (sum_le_sum (g := fun _ => 100000000 * (236/10:ℝ)^s)
      (fun k _ => slice k)).trans ?_
    rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_mul, Nat.cast_ofNat]
  have bonus : 5*(s:ℝ)*100000000 + 1 ≤ 1000000000000 * (296/295:ℝ)^s := by
    have h := one_add_mul_sub_le_pow (by norm_num : (-1:ℝ) ≤ 296/295) s
    linarith [show 0 ≤ (s:ℝ) by positivity]
  refine total.trans ?_
  calc
    _ ≤ (5*(s:ℝ)*100000000 + 1) * (236/10:ℝ)^s := by
      rw [add_mul, one_mul, mul_assoc (5*(s:ℝ)) 100000000]
      exact add_le_add le_rfl (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 236/10))
    _ ≤ (1000000000000 * (296/295:ℝ)^s) * (236/10:ℝ)^s :=
      mul_le_mul_of_nonneg_right bonus (by positivity)
    _ = _ := by
      rw [mul_assoc, ← mul_pow, show (296/295:ℝ) * (236/10) = 2368/100 by norm_num]

theorem uniform160 (K H : ℕ) (hh : 1 ≤ H) (A : Finset ℕ)
    (inside : ∀ i ∈ A, K ≤ i ∧ i < K + H) (unit : ∀ i ∈ A, ¬5 ∣ i)
    (ok : ∀ i ∈ A, 0 ∉ Nat.digits 10 (i^40)) :
    A.card^50 ≤ (100000000000000:ℕ)^50 * H^47 := by
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near hh (by decide : 1 < (29:ℕ))
  let s := k+1
  have hs : (29:ℝ)^s ≤ 29 * H := by
    have hn : (29:ℕ)^s ≤ 29 * H := by
      unfold s
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ hk
    exact_mod_cast hn
  have small : (A.filter (fun i => i < 10^s)).card ≤ 10^s := by
    refine (card_le_card (t := range (10^s)) ?_).trans_eq (card_range _)
    exact fun i hi => mem_range.mpr (mem_filter.mp hi).2
  let B := A.filter fun i => ¬ i < 10^s
  have high : (B.card:ℝ) ≤ 1000000000000 * (2368/100:ℝ)^s := by
    apply allbase160 s K (Nat.succ_pos k)
    · intro i hi
      obtain ⟨lo, up⟩ := inside i (mem_filter.mp hi).1
      exact ⟨lo, up.trans (Nat.add_lt_add_left hk' _)⟩
    · exact fun i hi => unit i (mem_filter.mp hi).1
    · intro i hi j hj
      obtain ⟨ia, big⟩ := mem_filter.mp hi
      have large : 10^(2*s) ≤ i^40 := by
        calc
          _ ≤ 10^(s*40) := Nat.pow_le_pow_right (by decide) (by omega)
          _ = (10^s)^40 := pow_mul _ _ _
          _ ≤ i^40 := Nat.pow_le_pow_left (le_of_not_gt big) _
      have len : 2*s < (Nat.digits 10 (i^40)).length :=
        (pow_lt_pow_iff_right₀ (by decide : 1 < (10:ℕ))).mp
          (large.trans_lt (Nat.lt_base_pow_length_digits (by decide)))
      rw [← Nat.getD_digits _ _ (by decide : 2 ≤ 10), List.getD_eq_getElem _ _ (hj.trans len)]
      intro hz
      exact ok i ia (hz ▸ List.getElem_mem (hj.trans len))
  have card : (A.card:ℝ) ≤ 1000000000001 * (2368/100:ℝ)^s := by
    rw [← card_filter_add_card_filter_not (s := A) (fun i => i < 10^s), Nat.cast_add]
    refine (add_le_add (show ((A.filter (fun i => i < 10^s)).card:ℝ) ≤ (10:ℝ)^s by
      exact_mod_cast small) high).trans ?_
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) (by norm_num : (10:ℝ) ≤ 2368/100) s
    linarith
  have base : (2368/100:ℝ)^50 ≤ (29:ℝ)^47 := by norm_num
  have factor : (1000000000001:ℝ)^50 * 29^47 ≤ (100000000000000:ℝ)^50 := by norm_num
  suffices (A.card:ℝ)^50 ≤ (100000000000000:ℝ)^50 * (H:ℝ)^47 by exact_mod_cast this
  calc
    _ ≤ (1000000000001 * (2368/100:ℝ)^s)^50 := pow_le_pow_left₀ (by positivity) card _
    _ = (1000000000001:ℝ)^50 * ((2368/100:ℝ)^50)^s := by rw [mul_pow, pow_right_comm (2368/100:ℝ)]
    _ ≤ (1000000000001:ℝ)^50 * ((29:ℝ)^47)^s := by gcongr
    _ = (1000000000001:ℝ)^50 * ((29:ℝ)^s)^47 := by rw [pow_right_comm (29:ℝ)]
    _ ≤ (1000000000001:ℝ)^50 * (29*(H:ℝ))^47 := by gcongr
    _ = (1000000000001:ℝ)^50 * 29^47 * (H:ℝ)^47 := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right factor (by positivity)

theorem first160 :
  ∀ s : ℕ, 1 ≤ s → ∀ A : Finset ℕ,
    (∀ b ∈ A, b < 29^s) → (∀ b ∈ A, ¬ 5 ∣ b) →
    (∀ b ∈ A, ∀ j < 2*s, b^40 / 10^j % 10 ≠ 0) →
    (A.card:ℝ) ≤ 1000000000000 * (2368/100:ℝ)^s := by
  intro s hs A inside unit ok
  exact allbase160 s 0 hs A (fun i hi => ⟨Nat.zero_le _, by simpa using inside i hi⟩) unit ok

end BasePowerBlocks

theorem OMA.solution : OMA.R_OeisA103662_conjecture_variants_a_40_R3.H1 := by
  exact BasePowerBlocks.first160
