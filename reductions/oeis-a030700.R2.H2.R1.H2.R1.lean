import OMAReductions.R_oeis_a030700_R2_H2_R1

-- Reduction oeis-a030700.R2.H2.R1.H2.R1 of step oeis-a030700.R2.H2.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a030700_R2_H2_R1_H2_R1

/-!
Separate a finite interval from the remaining higher-digit question.
On every progression with step coprime to ten the suffix candidates obey
the same H^(15/16) bound on every interval of H indices, with no dependence
on its location or on the step.

The earlier work on A030700 established density zero. Here we use two
decimal blocks, an exact period and a Fourier discrepancy estimate.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/proofs/oeis-a030700.R2.H2.R1.H1.lean#L339-L341 (via LTS Wiki)
The Fourier estimates adapt our work on 40th powers and powers of two,
building on @Antamansid's digit estimates. See also Bogdan Dumitru on
powers of two, https://hexagonmath.org/pdf/2612.03272v1.
-/
open Finset

/-- Look only in the lowest third of the exponent in this initial range. -/
def H1 : Prop :=
  ∀ n : ℕ, 30000 < n → n ≤ 100000 →
    ∃ i : Fin (n / 3), 3 ^ n / 10 ^ i.val % 10 = 0

/-- Find a higher displayed zero for each member of the sparse candidate list.
The bound also applies to every subinterval of every indicated progression. -/
def H2 : Prop :=
  ∀ X : ℕ, 100000 < X → ∀ A : Finset ℕ,
    (∀ n : ℕ, n ∈ A ↔ X ≤ n ∧ n < X+X ∧
      ∀ i : Fin (n / 3), 3 ^ n / 10 ^ i.val % 10 ≠ 0) →
    (∀ K H a d : ℕ, 1 ≤ H → Nat.Coprime d 10 →
      ((Ico K (K+H)).filter (fun i => a+d*i ∈ A)).card^16 ≤ (10^11:ℕ)^16 * H^15) →
    ∀ n ∈ A, ∃ j : ℕ, n/3 ≤ j ∧ 10^j ≤ 3^n ∧ 3^n / 10^j % 10 = 0

lemma fourthTwo165 (a n : ℕ) :
    3^(4*n) ≡ 1 [MOD 2^(4+a)] ↔ 2^a ∣ n := by
  have v : emultiplicity (2:ℤ) (81-1) = ((4:ℕ):ENat) :=
    emultiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have e := Int.two_pow_sub_pow' (x := 81) (y := 1) n (by decide) (by decide)
  rw [one_pow, v] at e
  rw [pow_mul, Nat.ModEq.comm, Nat.modEq_iff_dvd, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_pow, Nat.cast_one, show ((↑(3^4:ℕ)):ℤ) = 81 by decide,
    pow_dvd_iff_le_emultiplicity, e, Nat.cast_add,
    ENat.add_le_add_iff_left (ENat.natCast_ne_top 4)]
  rw [← Int.natCast_dvd_natCast, Nat.cast_pow, Nat.cast_ofNat, pow_dvd_iff_le_emultiplicity]

lemma fourthFive165 (a n : ℕ) :
    3^(4*n) ≡ 1 [MOD 5^(1+a)] ↔ 5^a ∣ n := by
  have v : emultiplicity (5:ℕ) (81-1) = ((1:ℕ):ENat) :=
    emultiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have e := Nat.emultiplicity_pow_sub_pow (x := 81) (y := 1) (by decide : Nat.Prime 5)
    (by decide) (by decide) (by decide) n
  rw [one_pow,v] at e
  rw [pow_mul, show (3:ℕ)^4 = 81 by decide, Nat.ModEq.comm,
    Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.mpr (by positivity : 81^n ≠ 0)),
    pow_dvd_iff_le_emultiplicity, e, Nat.cast_add,
    ENat.add_le_add_iff_left (ENat.natCast_ne_top 1), pow_dvd_iff_le_emultiplicity]

lemma fourth165 (a b n : ℕ) :
    3^(4*n) ≡ 1 [MOD 2^(4+a)*5^(1+b)] ↔ 2^a*5^b ∣ n := by
  rw [← Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 5)),
    fourthTwo165, fourthFive165]
  exact ⟨fun h => (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 5)).mul_dvd_of_dvd_of_dvd
    h.1 h.2, fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩⟩

lemma liftPeriod165 (a b : ℕ) :
    ∃ c : ℕ, 3^(4*(2^a*5^b)) = 1 + (2^(4+a)*5^(1+b))*c ∧ Nat.Coprime c 10 := by
  let N := 2^a*5^b
  let M := 2^(4+a)*5^(1+b)
  have hn : 0 < N := by unfold N; positivity
  have top : 1 ≤ 3^(4*N) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hit : 3^(4*N) ≡ 1 [MOD M] := (fourth165 a b N).mpr dvd_rfl
  obtain ⟨c,hc⟩ := (Nat.modEq_iff_exists_eq_add top).mp hit.symm
  have extend (d : ℕ) (hd : d ∣ c) : 3^(4*N) ≡ 1 [MOD M*d] := by
    obtain ⟨j,hj⟩ := hd
    rw [hc, hj, ← mul_assoc, Nat.add_modulus_mul_modEq_iff]
  have no2 : ¬2 ∣ c := by
    intro h
    have eq := extend 2 h
    have m2 : M*2 = 2^(4+(a+1))*5^(1+b) := by
      unfold M
      rw [← add_assoc, pow_succ 2, mul_right_comm]
    rw [m2, fourth165, pow_succ' 2, mul_assoc] at eq
    have : 2*N ≤ N := Nat.le_of_dvd hn eq
    omega
  have no5 : ¬5 ∣ c := by
    intro h
    have eq := extend 5 h
    have m5 : M*5 = 2^(4+a)*5^(1+(b+1)) := by
      unfold M
      rw [← add_assoc, pow_succ 5, mul_assoc]
    rw [m5, fourth165, pow_succ 5, ← mul_assoc] at eq
    have : N*5 ≤ N := Nat.le_of_dvd hn eq
    omega
  exact ⟨c,hc,((Nat.prime_two.coprime_iff_not_dvd.mpr no2).mul_left
    ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr no5)).symm⟩

lemma decimal165 (a : ℕ) :
    10^(4+a) = 2^(4+a)*5^(1+(3+a)) ∧ 10^(4+a)/20 = 4*(2^a*5^(3+a)) := by
  constructor
  · rw [← add_assoc, ← mul_pow]
    rfl
  · have eq : (10:ℕ)^(4+a) = 20 * (4*(2^a*5^(3+a))) := by
      rw [pow_add, show (10:ℕ)^a = 2^a*5^a from mul_pow 2 5 a, pow_add 5]
      ring
    rw [eq, Nat.mul_div_cancel_left _ (by decide)]

theorem period165 (s : ℕ) (hs : 4 ≤ s) :
    ∃ c : ℕ, 3^(10^s/20) = 1 + 10^s*c ∧ Nat.Coprime c 10 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [(decimal165 a).2, (decimal165 a).1]
  exact liftPeriod165 a (3+a)

lemma multFour165 (n : ℕ) (h : 3^n ≡ 1 [MOD 5]) : 4 ∣ n := by
  have e : 3^n ≡ 3^(n%4) [MOD 5] := calc
    _ = 3^(n%4) * (3^4)^(n/4) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 3^(n%4) * 1^(n/4) [MOD 5] :=
      ((by decide : 3^4 ≡ 1 [MOD 5]).pow _).mul_left _
    _ = _ := by rw [one_pow, mul_one]
  have check : ∀ i : Fin 4, 3^i.val ≡ 1 [MOD 5] → i.val = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero (check ⟨n%4, Nat.mod_lt _ (by decide)⟩ (e.symm.trans h))

theorem order165 (s i j : ℕ) (hs : 4 ≤ s) (h : 3^i ≡ 3^j [MOD 10^s]) :
    i ≡ j [MOD 10^s/20] := by
  have step (x y : ℕ) (le : x ≤ y) (eq : 3^x ≡ 3^y [MOD 10^s]) :
      x ≡ y [MOD 10^s/20] := by
    have cop : Nat.Coprime (10^s) (3^x) :=
      Nat.Coprime.pow _ _ (by decide : Nat.Coprime 10 3)
    have one : 3^(y-x) ≡ 1 [MOD 10^s] := by
      apply Nat.ModEq.cancel_left_of_coprime cop
      rw [mul_one, ← pow_add, Nat.add_sub_of_le le]
      exact eq.symm
    have d : 5 ∣ 10^s := (by decide : 5 ∣ 10).trans (dvd_pow_self _ (by omega))
    obtain ⟨n,hn⟩ := multFour165 _ (one.of_dvd d)
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hs
    rw [hn, (decimal165 a).1, fourth165] at one
    rw [Nat.modEq_iff_dvd' le, hn, (decimal165 a).2]
    exact Nat.mul_dvd_mul_left _ one
  rcases le_total i j with le | le
  · exact step i j le h
  · exact (step j i le h.symm).symm

theorem rate165 (s L : ℕ) (hs : 4 ≤ s) (hl : (L:ℝ) ≤ 21*(29/10:ℝ)^s)
    (X Y : ℝ) (hy : Y ≤ (9:ℝ)^s * 9^s)
    (bound : X ≤ L/(10:ℝ)^s*Y + 4*(23/10:ℝ)^s*10^s*(1+Real.log ((10:ℝ)^s))) :
    X ≤ 5000 * (2349/100:ℝ)^s := by
  have main : L/(10:ℝ)^s*Y ≤ 21 * (2349/100:ℝ)^s := by
    calc
      _ ≤ (21*(29/10:ℝ)^s)/(10:ℝ)^s * (9^s * 9^s) :=
        (mul_le_mul_of_nonneg_left hy (by positivity)).trans
          (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hl (by positivity)) (by positivity))
      _ = _ := by
        rw [show (2349/100:ℝ) = (29/10)/10 * (9*9) by norm_num,
          mul_pow, mul_pow, div_pow (29/10:ℝ) 10 s]
        ring
  have lg : Real.log ((10:ℝ)^s) ≤ s * (9:ℝ) := by
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_left
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]) (by positivity)
  have bern : 1 + Real.log ((10:ℝ)^s) ≤ 1000 * (1+(49/2300:ℝ))^s := by
    have step := one_add_mul_le_pow (show (-2:ℝ) ≤ 49/2300 by norm_num) s
    have sp : (4:ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have err : 4*(23/10:ℝ)^s*10^s*(1+Real.log ((10:ℝ)^s)) ≤
      4000 * (2349/100:ℝ)^s := by
    calc
      _ ≤ 4*(23/10:ℝ)^s*10^s*(1000*(1+49/2300:ℝ)^s) :=
        mul_le_mul_of_nonneg_left bern (by positivity)
      _ = _ := by
        rw [show (2349/100:ℝ) = (23/10) * 10 * (1+49/2300) by norm_num, mul_pow, mul_pow]
        ring
  linarith [show 0 ≤ (2349/100:ℝ)^s by positivity]

theorem scale165 (H : ℕ) (hh : 1 ≤ H) :
    ∃ s : ℕ, 4 ≤ s ∧ H ≤ 29^s ∧ ∀ x : ℕ, (x:ℝ) ≤ 5000 * (2349/100:ℝ)^s →
      x^16 ≤ (10^10:ℕ)^16 * H^15 := by
  let r := Nat.log 29 H
  let s := max 4 (r+1)
  have lo : r+1 ≤ s := le_max_right _ _
  have hi : s ≤ 4+r := by unfold s; omega
  have hr : H < 29^(r+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 29) H
  refine ⟨s, le_max_left _ _, hr.le.trans (Nat.pow_le_pow_right (by decide) lo), ?_⟩
  intro x hx
  have small : (x:ℝ) ≤ 10^10 * (2349/100:ℝ)^r := by
    calc
      _ ≤ 5000 * (2349/100:ℝ)^s := hx
      _ ≤ 5000 * (2349/100:ℝ)^(4+r) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi) (by norm_num)
      _ ≤ _ := by
        rw [pow_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have low : (29:ℝ)^r ≤ H := by
    exact_mod_cast Nat.pow_log_le_self 29 (show H ≠ 0 by omega)
  have powers : ((2349/100:ℝ)^r)^16 ≤ (H:ℝ)^15 := by
    calc
      _ = ((2349/100:ℝ)^16)^r := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ ((29:ℝ)^15)^r := pow_le_pow_left₀ (by positivity) (by norm_num) _
      _ = ((29:ℝ)^r)^15 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) low _
  have result : (x:ℝ)^16 ≤ (10^10:ℝ)^16 * (H:ℝ)^15 := by
    refine (pow_le_pow_left₀ (by positivity) small 16).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left powers (by positivity)
  exact_mod_cast result

open scoped ComplexConjugate BigOperators Real
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem rectangle165 (s K P b m c : ℕ) (hs : 4 ≤ s) (hP : 10^s ≤ 20 * P)
    (lift : b^P = 1+10^s*c) (uc : Nat.Coprime c 10) (ub : Nat.Coprime b 10)
    (um : Nat.Coprime m 10)
    (order : ∀ i j : ℕ, b^i ≡ b^j [MOD 10^s] → i ≡ j [MOD P])
    (A : Finset ℕ) (inside : ∀ i ∈ A, K ≤ i ∧ i < K + 29^s)
    (ok : ∀ i ∈ A, ∀ j < 2*s, m*b^i/10^j%10 ≠ 0) :
    (A.card:ℝ) ≤ 5000 * (2349/100:ℝ)^s := by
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

  let wiggle160 (s q h : ℕ) (S : Finset ℕ) (u w : ℕ → ℕ) (L : ℕ) : ℂ :=
    ∑ i ∈ S, ph160 ((h:ℝ)*u i/10^s) * ∑ t ∈ range L, ph160 ((h:ℝ)*w i*t/q)

  let hits160 (s B : ℕ) (S : Finset ℕ) (u w : ℕ → ℕ) (L : ℕ) : ℕ :=
    ∑ i ∈ S, ((range L).filter fun t => free160 s (u i + B*w i*t)).card

  have flexTransform160 (s B q : ℕ) (qpos : 0 < q) (shape : B*q = 10^s) (S : Finset ℕ) (u w : ℕ → ℕ) (L : ℕ) :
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

  have flexBound160 (s q h L : ℕ) (hq : 0 < q) (hh : ¬q ∣ h)
      (S : Finset ℕ) (u w : ℕ → ℕ) (unit : ∀ i ∈ S, Nat.Coprime (w i) (q))
      (inj : ∀ i ∈ S, ∀ j ∈ S, w i % q = w j % q → i = j) :
      ‖wiggle160 s q h S u w L‖ ≤ 4*(q:ℝ)*(1+Real.log ((q:ℝ))) := by
    refine (norm_sum_le _ _).trans ?_
    simp_rw [norm_mul,dnNorm160,one_mul]
    exact
      progression160 (q) h L (by positivity) hh S w unit inj

  have flexExact160 (s q h L : ℕ) (hq : 0 < q) (hh : q ∣ h)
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

  have flexZero160 (s q h : ℕ) (hq : 0 < q) (hh : ¬q ∣ h)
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

  have flexDeviation160 (s q h L : ℕ) (hq : 0 < q) (S : Finset ℕ) (u w : ℕ → ℕ)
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

  have flexError160 (s B q L : ℕ) (hq : 0 < q) (shape : B*q = 10^s) (S : Finset ℕ) (u w : ℕ → ℕ)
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

  have words165 (s : ℕ) (A : Finset ℕ) (f : ℕ → ℕ)
      (inj : ∀ i ∈ A, ∀ j ∈ A, f i % 10^s = f j % 10^s → i = j)
      (ok : ∀ i ∈ A, free160 s (f i)) : A.card ≤ 9^s := by
    induction s generalizing A f with
    | zero =>
      rw [pow_zero]
      exact card_le_one.mpr fun i hi j hj => inj i hi j hj (by simp [Nat.mod_one])
    | succ s ih =>
      let j (i : ℕ) := f i % 10 - 1
      have low (i) (hi : i ∈ A) : f i % 10 ≠ 0 := by
        simpa using ok i hi 0 (Nat.zero_lt_succ _)
      have sub : ∀ i ∈ A, j i ∈ range 9 := by
        intro i hi
        have := low i hi
        rw [mem_range]
        unfold j
        omega
      rw [card_eq_sum_card_fiberwise sub]
      refine (sum_le_sum (g := fun _ => 9^s) ?_).trans_eq (by simp [pow_succ'])
      intro d _
      apply ih _ (fun i => f i / 10)
      · intro a ha b hb he
        obtain ⟨aa,ax⟩ := mem_filter.mp ha
        obtain ⟨ba,bx⟩ := mem_filter.mp hb
        have h : f a % 10 = f b % 10 := by
          have := low a aa
          have := low b ba
          unfold j at ax bx
          omega
        apply inj a aa b ba
        rw [pow_succ',Nat.mod_mul, Nat.mod_mul,h,he]
      · intro a ha l hl
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
        exact ok a (mem_filter.mp ha).1 _ (Nat.succ_lt_succ hl)

  have linear165 (s P b m c i t : ℕ) (lift : b^P = 1+10^s*c)
      (ok : free160 (2*s) (m*b^(i+P*t))) :
      free160 s (m*b^i) ∧ free160 s (m*b^i/10^s + 1*(m*b^i*c)*t) := by
    have expansion (j : ℕ) : ∃ k : ℕ, (1+10^s*c)^j = 1+10^s*c*j+(10^s*c)^2*k := by
      induction j with
      | zero => exact ⟨0, by simp⟩
      | succ j ih =>
        obtain ⟨k,hk⟩ := ih
        refine ⟨j+k*(1+10^s*c), ?_⟩
        rw [pow_succ (1+10^s*c), hk]
        ring
    obtain ⟨k,hk⟩ := expansion t
    have val : m*b^(i+P*t) = m*b^i + 10^s * (1*(m*b^i*c)*t + 10^s * (m*b^i*c^2*k)) := by
      rw [pow_add, pow_mul, lift, hk]
      ring
    have low : (m*b^(i+P*t)) % 10^s = (m*b^i) % 10^s := by
      rw [val, Nat.add_mul_mod_self_left]
    have high : m*b^(i+P*t) / 10^s % 10^s = (m*b^i/10^s + 1*(m*b^i*c)*t) % 10^s := by
      rw [val, Nat.add_mul_div_left _ _ (by positivity), ← add_assoc, Nat.add_mul_mod_self_left]
    constructor
    · rw [← freeMod160, ← low]
      exact (freeMod160 _ _).mpr fun j hj => ok j (by omega)
    · rw [← freeMod160, ← high]
      apply (freeMod160 _ _).mpr
      intro j hj
      rw [Nat.div_div_eq_div_mul, ← pow_add]
      exact ok (s+j) (by omega)

  have fit165 (s K P b m c : ℕ) (hp : 0 < P) (lift : b^P = 1+10^s*c)
      (A : Finset ℕ) (inside : ∀ i ∈ A, K ≤ i ∧ i < K + 29^s)
      (ok : ∀ i ∈ A, free160 (2*s) (m*b^i))
      (S : Finset ℕ) (sub : ∀ i, K ≤ i → i < K + P → free160 s (m*b^i) → i ∈ S) :
      A.card ≤ hits160 s 1 S (fun i => m*b^i / 10^s) (fun i => m*b^i*c) (29^s / P + 1) := by
    let r (i : ℕ) := K + (i-K)%P
    let t (i : ℕ) := (i-K)/P
    have split (i : ℕ) (hi : i ∈ A) : r i + P*t i = i := by
      unfold r t
      rw [add_assoc, Nat.mod_add_div, Nat.add_sub_of_le (inside i hi).1]
    have test (i : ℕ) (hi : i ∈ A) :=
      linear165 s P b m c (r i) (t i) lift (by rw [split i hi]; exact ok i hi)
    have covers (i : ℕ) (hi : i ∈ A) : r i ∈ S := by
      exact sub _ (Nat.le_add_right _ _)
        (Nat.add_lt_add_left (Nat.mod_lt _ hp) _) (test i hi).1
    rw [card_eq_sum_card_fiberwise covers]
    unfold hits160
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
        x = r x + P*t x := (split x ax).symm
        _ = r y + P*t y := by rw [he,hx',hy']
        _ = y := split y ay

  have cap165 (s K P b m c : ℕ) (hs : 4 ≤ s) (hP : 10^s ≤ 20 * P)
      (lift : b^P = 1+10^s*c) (uc : Nat.Coprime c 10) (ub : Nat.Coprime b 10)
      (um : Nat.Coprime m 10)
      (order : ∀ i j : ℕ, b^i ≡ b^j [MOD 10^s] → i ≡ j [MOD P])
      (A : Finset ℕ) (inside : ∀ i ∈ A, K ≤ i ∧ i < K + 29^s)
      (ok : ∀ i ∈ A, free160 (2*s) (m*b^i)) :
      (A.card:ℝ) ≤ 5000 * (2349/100:ℝ)^s := by
    classical
    have hp : 0 < P := by
      have : 0 < 10^s := by positivity
      omega
    let S := (Ico K (K+P)).filter fun i => free160 s (m*b^i)
    let u (i : ℕ) := m*b^i / 10^s
    let w (i : ℕ) := m*b^i*c
    let L := 29^s / P + 1
    have inj (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S)
        (e : m*b^i % 10^s = m*b^j % 10^s) : i = j := by
      have same := order i j (Nat.ModEq.cancel_left_of_coprime (um.pow_right _).symm e)
      have a := mem_Ico.mp (mem_filter.mp hi).1
      have z := mem_Ico.mp (mem_filter.mp hj).1
      exact le_antisymm (same.le_of_lt_add (by omega)) (same.symm.le_of_lt_add (by omega))
    have small := words165 s S (fun i => m*b^i) inj (fun i h => (mem_filter.mp h).2)
    have unit (i : ℕ) (_ : i ∈ S) : Nat.Coprime (w i) (10^s) :=
      ((um.mul_left (ub.pow_left i)).mul_left uc).pow_right s
    have slopes (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S)
        (e : w i % 10^s = w j % 10^s) : i = j :=
      inj i hi j hj (Nat.ModEq.cancel_right_of_coprime (uc.pow_right _).symm e)
    have high : hits160 s 1 S u w (10^s) ≤ 9^s * 9^s := by
      unfold hits160
      refine (sum_le_sum (g:=fun _ => 9^s) ?_).trans ?_
      · intro i hi
        apply words165 _ _ (fun t => u i + 1*w i*t) _ (fun t h => (mem_filter.mp h).2)
        intro a ha z hz eq
        have e : a ≡ z [MOD 10^s] := Nat.ModEq.cancel_left_of_coprime
          (show Nat.Coprime (10^s) (1*w i) by simpa using (unit i hi).symm)
          (Nat.ModEq.add_left_cancel' (u i) eq)
        rwa [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha).1),
          Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hz).1)] at e
      · rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ small
    have trunc : A.card ≤ hits160 s 1 S u w L := by
      apply fit165 s K P b m c hp lift A inside ok
      exact fun i a h f => mem_filter.mpr ⟨mem_Ico.mpr ⟨a,h⟩,f⟩
    have hl : (L:ℝ) ≤ 21*(29/10:ℝ)^s := by
      have q : (29^s/P:ℕ)*10^s ≤ 20*29^s := by
        calc
          _ ≤ (29^s/P)*(20*P) := Nat.mul_le_mul_left _ hP
          _ = 20*((29^s/P)*P) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      have lt : L*10^s ≤ 21*29^s := by
        unfold L
        rw [add_mul,one_mul]
        have := Nat.pow_le_pow_left (by decide : 10 ≤ 29) s
        omega
      rw [div_pow, ← mul_div_assoc,le_div_iff₀ (by positivity)]
      exact_mod_cast lt
    refine rate165 s L hs hl _ (hits160 s 1 S u w (10^s)) (by exact_mod_cast high) ?_
    refine (Nat.cast_le.mpr trunc).trans ?_
    have h := flexError160 s 1 (10^s) L (by positivity) (one_mul _) S u w unit slopes
    push_cast at h
    exact h

  exact cap165 s K P b m c hs hP lift uc ub um order A inside ok

theorem prog165 (s K d m : ℕ) (hs : 4 ≤ s) (hd : Nat.Coprime d 10)
    (hm : Nat.Coprime m 10)
    (A : Finset ℕ) (inside : ∀ i ∈ A, K ≤ i ∧ i < K + 29^s)
    (ok : ∀ i ∈ A, ∀ j < 2*s, (m*(3^d)^i) / 10^j % 10 ≠ 0) :
    (A.card:ℝ) ≤ 5000 * (2349/100:ℝ)^s := by
  let P := 10^s/20
  have p : 10^s = 20 * P := by
    have div : 20 ∣ 10^s := (by decide : 20 ∣ 10^2).trans (pow_dvd_pow _ (by omega))
    exact (Nat.mul_div_cancel' div).symm
  have order (i j) (eq : (3^d)^i ≡ (3^d)^j [MOD 10^s]) : i ≡ j [MOD P] := by
    rw [← pow_mul, ← pow_mul] at eq
    have div : P ∣ 10^s := ⟨20,p.trans (Nat.mul_comm _ _)⟩
    exact Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.of_dvd_left div (hd.symm.pow_left s))
      (order165 s _ _ hs eq)
  obtain ⟨c,lift,uc⟩ := period165 s hs
  have expand (u : ℕ) : ∃ k : ℕ, (1+10^s*c)^u = 1+10^s*(c*u+10^s*k) := by
    induction u with
    | zero => exact ⟨0, by simp⟩
    | succ u ih =>
      obtain ⟨k,hk⟩ := ih
      refine ⟨c^2*u + k*(1+10^s*c), ?_⟩
      rw [pow_succ (1+10^s*c), hk]
      ring
  obtain ⟨k,hk⟩ := expand d
  have eq : (3^d)^P = 1 + 10^s*(c*d+10^s*k) := by
    rw [pow_right_comm, show 3^P = 1+10^s*c from lift, hk]
  have u : Nat.Coprime (c*d+10^s*k) 10 := by
    have em : c*d+10^s*k ≡ c*d [MOD 10^s] := Nat.add_mul_mod_self_left _ _ _
    have div : 10 ∣ 10^s := dvd_pow_self _ (by omega)
    exact (em.of_dvd div).gcd_eq.trans (uc.mul_left hd)
  exact rectangle165 s K P (3^d) m _ hs p.le eq u
    ((show Nat.Coprime 3 10 by decide).pow_left d) hm order A inside ok

theorem count165 (K H a d : ℕ) (hh : 1 ≤ H) (hd : Nat.Coprime d 10)
    (A : Finset ℕ) (inside : ∀ i ∈ A, K ≤ i ∧ i < K+H)
    (ok : ∀ i ∈ A, ∀ j < (a+d*i)/3, 3^(a+d*i) / 10^j % 10 ≠ 0) :
    A.card^16 ≤ (10^11:ℕ)^16 * H^15 := by
  obtain ⟨s,hs,width,rate⟩ := scale165 H hh
  have dp : 0 < d := by
    by_contra! h
    rw [show d = 0 by omega] at hd
    exact (by decide : ¬ Nat.Coprime 0 10) hd
  let B := A.filter fun i => ¬ i < 6*s
  have high : (B.card:ℝ) ≤ 5000 * (2349/100:ℝ)^s := by
    apply prog165 s K d (3^a) hs hd ((show Nat.Coprime 3 10 by decide).pow_left _)
    · intro i hi
      have := inside i (mem_filter.mp hi).1
      omega
    · intro i hi j hj
      obtain ⟨ha,hb⟩ := mem_filter.mp hi
      rw [← pow_mul, ← pow_add]
      have := Nat.le_mul_of_pos_left i dp
      exact ok i ha j (by omega)
  have low : (A.filter fun i => i < 6*s).card ≤ 6*s :=
    (card_le_card (t := range (6*s)) (fun _ h => mem_range.mpr (mem_filter.mp h).2)).trans_eq
      (card_range _)
  have extra : ((6*s:ℕ):ℝ) ≤ 5000 * (2349/100:ℝ)^s := by
    push_cast
    have h := one_add_mul_sub_le_pow (by norm_num : (-1:ℝ) ≤ 2349/100) s
    linarith [show (0:ℝ) ≤ s by positivity]
  have p := rate B.card high
  have q := rate (6*s) extra
  have bd : (max B.card (6*s))^16 ≤ (10^10:ℕ)^16 * H^15 := by
    rcases max_choice B.card (6*s) with h|h
    · rwa [h]
    · rwa [h]
  have mass : A.card ≤ 2 * max B.card (6*s) := by
    have split : (A.filter fun i => i < 6*s).card + B.card = A.card :=
      card_filter_add_card_filter_not (s := A) (fun i => i < 6*s)
    omega
  calc
    _ ≤ (2 * max B.card (6*s))^16 := Nat.pow_le_pow_left mass _
    _ = 2^16 * (max B.card (6*s))^16 := mul_pow _ _ _
    _ ≤ 2^16 * ((10^10)^16 * H^15) := Nat.mul_le_mul_left _ bd
    _ = (2 * 10^10)^16 * H^15 := by rw [← mul_assoc, ← mul_pow]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
theorem main : H1 → H2 → OMA.R_oeis_a030700_R2_H2_R1.H2 := by
  intro first tail n hn ok
  by_cases small : n ≤ 100000
  · obtain ⟨i,hi⟩ := first n hn small
    exact False.elim (ok i hi)
  classical
  let A := (Ico n (n+n)).filter fun k =>
    ∀ i : Fin (k / 3), 3 ^ k / 10 ^ i.val % 10 ≠ 0
  have test (k : ℕ) : k ∈ A ↔ n ≤ k ∧ k < n+n ∧
      ∀ i : Fin (k / 3), 3 ^ k / 10 ^ i.val % 10 ≠ 0 := by
    simp only [A,mem_filter,mem_Ico,and_assoc]
  have sparse (K H a d : ℕ) (hh : 1 ≤ H) (hd : Nat.Coprime d 10) :
      ((Ico K (K+H)).filter (fun i => a+d*i ∈ A)).card^16 ≤ (10^11:ℕ)^16 * H^15 := by
    apply count165 K H a d hh hd
    · exact fun i hi => mem_Ico.mp (mem_filter.mp hi).1
    · exact fun i hi j hj => ((test _).mp (mem_filter.mp hi).2).2.2 ⟨j,hj⟩
  obtain ⟨j,_,size,z⟩ := tail n (by omega) A test sparse n
    ((test n).mpr ⟨le_rfl,by omega,ok⟩)
  have ix := (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr size
  rw [← Nat.getD_digits _ _ (by decide : 2 ≤ 10), List.getD_eq_getElem _ _ ix] at z
  exact z ▸ List.getElem_mem ix

end OMA.R_oeis_a030700_R2_H2_R1_H2_R1
