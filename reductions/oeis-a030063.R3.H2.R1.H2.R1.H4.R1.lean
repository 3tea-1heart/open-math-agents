import OMAReductions.R_oeis_a030063_R3_H2_R1_H2_R1

-- Reduction oeis-a030063.R3.H2.R1.H2.R1.H4.R1 of step oeis-a030063.R3.H2.R1.H2.R1.H4
-- Credit: @czm111111

-- Source: https://oeis.org/A030063
-- Source: https://lefttosolve.com/r/94144#reductions/oeis-a030063.R3.H2.R1.H2.R1.lean
-- Source: https://arxiv.org/abs/1610.04020 (He, Togbé and Ziegler)
-- The parent Pell recursions are due to @dzako. The use of linear
-- forms in logarithms is inspired by the paper, especially p. 32.

/-!
# A simultaneous archimedean and congruence test for the minus branch

Write P = (√(ad+1) + √(ad))² and A = d / √(ad), with Q and B
defined using b. Then 4 d f(m) - 2 equals
(A-1) P^m - (A+1) P^(-m). At a meeting, P^m < Q^n but the
leading term X = (A-1) P^m exceeds Y = (B-1) Q^n. In fact
0 < log(X/Y) Y² < A² - B².

H1 is a one-variable real inequality. It gives (a+1)m² < (b+1)n².
This is useful even without a quantitative separation of logarithms.
Indeed put T = b n² - a m² and D = n v - m u. Then
D (n v + m u) = d T - (m² - n²), with 0 < m² - n² < T.
The recurrences give T = D modulo 4d. The displayed identity
excludes T = D, and D² < d T rules out every negative lift.
Consequently T > 4d. In particular d < b n² / 4, strengthening
the previous condition d < 16 b m² and using the smaller index.

H2 asks for separation only on these filtered indices. Neither
hypothesis involves the recursively defined sequences. The separation
bound is a remaining problem, not a result quoted from the paper.
-/

namespace OMA.R_oeis_a030063_R3_H2_R1_H2_R1_H4_R1

open Real

/-- Monotonicity of the normalized logarithmic growth rate. -/
def H1 : Prop :=
  ∀ d x y : ℝ, 16 ≤ d → 1 ≤ x → x < y →
    let L := fun t : ℝ => Real.log ((√(t*d+1) + √(t*d))^2)
    L y * √(x+1) < L x * √(y+1)

/-- Lower bound for a positive linear form on arithmetically admissible pairs. -/
def H2 : Prop :=
  ∀ a b d r u v : ℤ, 0 < a → a < b → 4*a*b < d →
    0 < r → 0 < u → 0 < v → r*r = a*b+1 → u*u = a*d+1 → v*v = b*d+1 →
    ∀ m n : ℕ, 2 ≤ n → n < m →
      let T := b*(n:ℤ)^2 - a*(m:ℤ)^2
      (m:ℤ)^2 - (n:ℤ)^2 < T → 4*d < T → 4*d ∣ T - ((n:ℤ)*v - (m:ℤ)*u) →
      let P := (√((a:ℝ)*d+1) + √((a:ℝ)*d))^2
      let Q := (√((b:ℝ)*d+1) + √((b:ℝ)*d))^2
      let A := (d:ℝ) / √((a:ℝ)*d)
      let B := (d:ℝ) / √((b:ℝ)*d)
      let L := Real.log ((A-1)/(B-1)) + m * Real.log P - n * Real.log Q
      0 < L → A^2 - B^2 ≤ L * ((B-1)*Q^n)^2

set_option maxHeartbeats 500000 in
lemma irregular_gap {a b d r u v : ℤ} (ha : 0 < a) (hab : a < b) (hbd : b < d)
    (hr : 0 < r) (hu : 0 < u) (hv : 0 < v)
    (er : r*r = a*b+1) (eu : u*u = a*d+1) (ev : v*v = b*d+1)
    (irr : d ≠ a+b+2*r) : 4*a*b < d ∧ 16 ≤ d := by
  have hb : 0 < b := by omega
  have hd : 0 < d := by omega
  let S := a+b+d+2*a*b*d
  let P := 2*r*u*v
  have e : S^2-P^2 = (d-a-b)^2-4*a*b-4 := by
    have id : P^2 = 4*(r*r)*(u*u)*(v*v) := by unfold P; ring
    rw [id,er,eu,ev]
    unfold S
    ring
  have ps : 0 < P := by unfold P; positivity
  have ab : a*b ≤ a*b*d := le_mul_of_one_le_right (by positivity) (by omega)
  have ss : 4*a*b+4 < 2*S+1 := by unfold S; linarith
  have lt : P < S := by
    rcases lt_trichotomy P S with h | h | h
    · exact h
    · rw [h] at e
      have ar : a < r := by nlinarith [mul_lt_mul_of_pos_left hab ha]
      have h1 : 0 < d-a-b+2*r := by omega
      have h0 : (d-a-b-2*r)*(d-a-b+2*r) = 0 := by nlinarith only [er,e]
      have := (mul_eq_zero.mp h0).resolve_right h1.ne'
      omega
    · have sq := pow_le_pow_left₀ (show 0 ≤ S+1 by unfold S; positivity) (show S+1 ≤ P by omega) 2
      nlinarith only [sq,ss,e,sq_nonneg (d-a-b)]
  have sq := pow_le_pow_left₀ (le_of_lt ps) (show P ≤ S-1 by omega) 2
  have hsq : (d-a-b)^2 < d^2 := by
    nlinarith only [mul_pos (show 0 < a+b by omega) (show 0 < 2*d-a-b by omega)]
  have gap : 4*a*b < d := by
    have l : 4*a*b*d < d*d := by
      unfold S at e sq
      nlinarith only [e,sq,hsq,ha,hb,hd,mul_pos ha hb]
    exact lt_of_mul_lt_mul_right l hd.le
  refine ⟨gap,?_⟩
  by_contra! hd'
  have a1 : a = 1 := by
    by_contra ne
    have := mul_le_mul (show 2 ≤ a by omega) (show 3 ≤ b by omega) (by decide) ha.le
    linarith only [this,gap,hd']
  subst a
  have r2 : 2 ≤ r := by nlinarith only [hr,hab,er]
  have b3 : b = 3 := by nlinarith only [r2,er,gap,hd']
  subst b
  rcases le_or_gt v 6 with h|h <;> nlinarith only [h,hv,ev,gap,hd']

/-- The recurrence becomes a quadratic in the index modulo 4d. -/
lemma residue {a d u : ℤ} (f : ℕ → ℤ) (h0 : f 0 = 0) (h1 : f 1 = u-a)
    (step : ∀ k, f (k+2) = (4*a*d+2)*f (k+1) - f k - 2*a) (m : ℕ) :
    4*d ∣ f m - ((m:ℤ)*u - a*(m:ℤ)^2) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _|(_|k)
    · simp [h0]
    · simp [h1]
    obtain ⟨x,hx⟩ := ih k (by omega)
    obtain ⟨y,hy⟩ := ih (k+1) (by omega)
    refine ⟨a*f (k+1) + 2*y - x,?_⟩
    rw [step]
    push_cast at hy ⊢
    linear_combination 2*hy - hx

/-- An integral lift of the congruence. -/
lemma lift_gap {T D S h d : ℤ} (hd : 0 < d) (hh : 0 < h)
    (ht : h < T) (hs : 0 < S) (hds : D < S)
    (eq : D*S = d*T-h) (dv : 4*d ∣ T-D) : 4*d < T := by
  have pos : 0 < D := by
    by_contra! le
    nlinarith only [eq,ht,hh,mul_nonpos_of_nonpos_of_nonneg le hs.le,
      le_mul_of_one_le_left (show 0 ≤ T by omega) (show 1 ≤ d by omega)]
  have far : -(4*d) < T-D := by
    by_contra! bad
    have dD : d ≤ D := by omega
    have ts : T ≤ S := by omega
    have := mul_le_mul dD ts (by omega) pos.le
    linarith
  have ne : T ≠ D := by
    rintro rfl
    rcases le_or_gt d S with l|l
    · nlinarith only [eq,hh,mul_le_mul_of_nonneg_left l pos.le]
    · nlinarith only [eq,ht,mul_le_mul_of_nonneg_left (show S+1 ≤ d by omega) pos.le]
  obtain ⟨k,hk⟩ := dv
  have hk' : 1 ≤ k := by
    by_contra! h
    by_cases z : k = 0
    · rw [z,mul_zero] at hk
      omega
    nlinarith [mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hd.le]
  nlinarith only [hk,pos,mul_le_mul_of_nonneg_left hk' hd.le]

lemma index_gap {a b d u v m n : ℤ}
    (hd : 0 < d) (hu : 0 < u) (hv : 0 < v) (hn : 0 < n) (hm : n < m)
    (eu : u*u = a*d+1) (ev : v*v = b*d+1)
    (size : m^2-n^2 < b*n^2-a*m^2)
    (dv : 4*d ∣ (b*n^2-a*m^2)-(n*v-m*u)) : 4*d < b*n^2-a*m^2 := by
  have hmp : 0 < m := by omega
  apply lift_gap (S := n*v+m*u) hd (show 0 < m^2-n^2 by nlinarith) size
    (by positivity) (by linarith [mul_pos hmp hu]) _ dv
  linear_combination n^2 * ev - m^2 * eu

private lemma geom {z c : ℝ} (e : z^2 = c*z-1) (k : ℕ) :
    z^(k+2) = c*z^(k+1) - z^k := by
  rw [pow_add,e,pow_succ z k]
  ring

private lemma closed {a d u : ℝ} (ha : 0 < a) (hd : 0 < d) (hu : 0 < u)
    (eu : u*u = a*d+1) (f : ℕ → ℝ)
    (h0 : f 0 = 0) (h1 : f 1 = u-a)
    (step : ∀ k, f (k+2) = (4*a*d+2)*f (k+1) - f k - 2*a) (m : ℕ) :
    let P := (√(a*d+1) + √(a*d))^2
    let A := d / √(a*d)
    4*d*f m-2 = (A-1)*P^m - (A+1)*(P⁻¹)^m := by
  intro P A
  let t := √(a*d)
  have ht : 0 < t := by unfold t; positivity
  have sq : t^2 = a*d := Real.sq_sqrt (by positivity)
  have unit : u^2-t^2 = 1 := by nlinarith only [eu,sq]
  have pe : P = (u+t)^2 := by
    unfold P t
    rw [← eu,← pow_two,Real.sqrt_sq hu.le]
  have ie : P⁻¹ = (u-t)^2 := by
    apply inv_eq_of_mul_eq_one_right
    rw [pe,← mul_pow,show (u+t)*(u-t) = 1 by nlinarith only [unit]]
    norm_num
  have sum : P+P⁻¹ = 4*a*d+2 := by rw [ie,pe]; nlinarith only [sq,eu]
  have diff : A*(P-P⁻¹) = 4*d*u := by
    have e : A*t = d := div_mul_cancel₀ d ht.ne'
    rw [ie,pe]
    linear_combination 4*u*e
  have hp : P ≠ 0 := by rw [pe]; positivity
  have pp : P^2 = (4*a*d+2)*P-1 := by
    rw [← sum,add_mul,inv_mul_cancel₀ hp]
    ring
  have ii : (P⁻¹)^2 = (4*a*d+2)*P⁻¹-1 := by
    rw [← sum,add_mul,mul_inv_cancel₀ hp]
    ring
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _|(_|k)
    · rw [h0,pow_zero,pow_zero]
      ring
    · rw [h1,pow_one,pow_one]
      linear_combination sum - diff
    rw [step,geom pp,geom ii]
    linear_combination (4*a*d+2)*(ih (k+1) (by omega)) - ih k (by omega)

lemma formula {a d u : ℤ} (ha : 0 < a) (hd : 0 < d) (hu : 0 < u)
    (eu : u*u = a*d+1) (f : ℕ → ℤ)
    (h0 : f 0 = 0) (h1 : f 1 = u-a)
    (step : ∀ k, f (k+2) = (4*a*d+2)*f (k+1) - f k - 2*a) (m : ℕ) :
    let P := (√((a:ℝ)*d+1) + √((a:ℝ)*d))^2
    let A := (d:ℝ) / √((a:ℝ)*d)
    4*(d:ℝ)*f m-2 = (A-1)*P^m - (A+1)/(P^m) := by
  have h := closed (a := a) (d := d) (u := u) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast eu) (fun i => (f i:ℝ))
    (by exact_mod_cast h0) (by exact_mod_cast h1)
    (fun k => by exact_mod_cast step k) m
  simpa only [inv_pow, div_eq_mul_inv] using h

/-- If the full expressions agree, the powers and the leading terms
are strictly ordered in opposite directions. -/
lemma compare_roots {A B p q : ℝ} (hB : 1 < B) (hA : B < A)
    (hp : 1 < p) (hq : 1 < q)
    (meet : (A-1)*p - (A+1)/p = (B-1)*q - (B+1)/q) :
    p < q ∧
      let X := (A-1)*p
      let Y := (B-1)*q
      0 < Real.log (X/Y) ∧ Real.log (X/Y)*Y^2 < A^2 - B^2 := by
  have p0 : 0 < p := by linarith
  have q0 : 0 < q := by linarith
  have pq : p < q := by
    by_contra! l
    have h1 : (A-B)/p < A-B := (div_lt_iff₀ p0).mpr (by nlinarith)
    have h2 := div_le_div_of_nonneg_left (show 0 ≤ B+1 by linarith) q0 l
    have h3 := mul_le_mul_of_nonneg_left l (show 0 ≤ B-1 by linarith)
    have h4 := mul_pos (sub_pos.mpr hA) (sub_pos.mpr hp)
    rw [show A-B = (A+1)-(B+1) by ring,sub_div] at h1
    linarith
  let X := (A-1)*p
  let Y := (B-1)*q
  have eq : X-Y = (A+1)/p - (B+1)/q := by unfold X Y; linarith
  have hxy : Y < X := by
    have t : (B+1)/q < (A+1)/p :=
      lt_of_le_of_lt (div_le_div_of_nonneg_left (by linarith : 0 ≤ B+1) p0 pq.le)
        (div_lt_div_of_pos_right (by linarith) p0)
    linarith
  have y0 : 0 < Y := mul_pos (by linarith) q0
  have h : 1 < X/Y := (one_lt_div y0).mpr hxy
  refine ⟨pq, Real.log_pos h,?_⟩
  calc
    Real.log (X/Y)*Y^2 ≤ (X/Y-1)*Y^2 :=
      mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (by linarith)) (sq_nonneg _)
    _ = (X-Y)*Y := by field_simp
    _ = (A+1)/p * Y - (B+1)/q * Y := by rw [eq,sub_mul]
    _ < (A+1)/p * X - (B+1)/q * Y := by
      have := mul_lt_mul_of_pos_left hxy (div_pos (show 0 < A+1 by linarith) p0)
      linarith
    _ = A^2 - B^2 := by
      unfold X Y
      rw [← mul_assoc,← mul_assoc, mul_right_comm ((A+1)/p),mul_right_comm ((B+1)/q),
        div_mul_cancel₀ _ p0.ne',div_mul_cancel₀ _ q0.ne']
      ring

private lemma root_bounds {a b d : ℝ} (ha : 0 < a) (hab : a < b) (hbd : b < d) :
    let P := (√(a*d+1) + √(a*d))^2
    let Q := (√(b*d+1) + √(b*d))^2
    let A := d / √(a*d)
    let B := d / √(b*d)
    1 < P ∧ 1 < Q ∧ 1 < B ∧ B < A := by
  have hb := lt_trans ha hab
  have hd := lt_trans hb hbd
  have big (x : ℝ) (hx : 0 < x) : 1 < (√(x*d+1) + √(x*d))^2 := by
    have e := Real.sq_sqrt (show 0 ≤ x*d+1 by positivity)
    nlinarith only [e, mul_pos hx hd, Real.sqrt_nonneg (x*d),
      mul_nonneg (Real.sqrt_nonneg (x*d+1)) (Real.sqrt_nonneg (x*d))]
  refine ⟨big a ha,big b hb, (one_lt_div (by positivity)).mpr ?_,?_⟩
  · nlinarith only [Real.sq_sqrt (show 0 ≤ b*d by positivity), Real.sqrt_nonneg (b*d),
      hd,mul_lt_mul_of_pos_right hbd hd]
  · exact div_lt_div_of_pos_left hd (by positivity)
      (Real.sqrt_lt_sqrt (by positivity) (mul_lt_mul_of_pos_right hab hd))

lemma index_order {x y P Q : ℝ} {m n : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hp : 1 < P) (hq : 1 < Q) (hn : 0 < n)
    (compare : P^m < Q^n) (growth : Real.log Q * √(x+1) < Real.log P * √(y+1)) :
    (m:ℝ)^2-(n:ℝ)^2 < y*(n:ℝ)^2-x*(m:ℝ)^2 := by
  have pp : 0 < P := by linarith
  have qq : 0 < Q := by linarith
  have h := Real.log_lt_log (by positivity) compare
  rw [Real.log_pow, Real.log_pow] at h
  have s : (m:ℝ)*√(x+1) < (n:ℝ)*√(y+1) := by
    apply lt_of_mul_lt_mul_left _ (Real.log_pos hp).le
    linarith only [mul_lt_mul_of_pos_right h (show 0 < √(x+1) by positivity),
      mul_lt_mul_of_pos_left growth (show 0 < (n:ℝ) by positivity)]
  have e := pow_lt_pow_left₀ s (by positivity) (by decide : 2 ≠ 0)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)] at e
  linarith only [e]

lemma log_terms {A B P Q : ℝ} (ha : 1 < A) (hb : 1 < B) (hp : 0 < P) (hq : 0 < Q)
    (m n : ℕ) :
    Real.log (((A-1)*P^m)/((B-1)*Q^n)) =
      Real.log ((A-1)/(B-1)) + m*Real.log P - n*Real.log Q := by
  have a := sub_pos.mpr ha
  have b := sub_pos.mpr hb
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_div a.ne' b.ne',
    Real.log_pow, Real.log_pow]
  ring

set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → OMA.R_oeis_a030063_R3_H2_R1_H2_R1.H4 := by
  intro growth sep a b d r u v ha hab hbd hr hu hv er eu ev
    f g f0 f1 fs g0 g1 gs irr m n hn hm _ meet
  obtain ⟨gap,hd16⟩ := irregular_gap ha hab hbd hr hu hv er eu ev irr
  have hb : 0 < b := by omega
  have hd : 0 < d := by omega
  let P := (√((a:ℝ)*d+1) + √((a:ℝ)*d))^2
  let Q := (√((b:ℝ)*d+1) + √((b:ℝ)*d))^2
  let A := (d:ℝ) / √((a:ℝ)*d)
  let B := (d:ℝ) / √((b:ℝ)*d)
  have ar : 0 < (a:ℝ) := by positivity
  have br : 0 < (b:ℝ) := by positivity
  obtain ⟨hp,hq,hB,hA⟩ := root_bounds ar (show (a:ℝ) < b by exact_mod_cast hab)
    (show (b:ℝ) < d by exact_mod_cast hbd)
  have eq : (A-1)*P^m - (A+1)/(P^m) = (B-1)*Q^n - (B+1)/(Q^n) := by
    calc
      _ = 4*(d:ℝ)*f m-2 := (formula ha hd hu eu f f0 f1 fs m).symm
      _ = 4*(d:ℝ)*g n-2 := by rw [meet]
      _ = _ := formula hb hd hv ev g g0 g1 gs n
  have hp1 : 1 < P^m := one_lt_pow₀ hp (by omega)
  have hq1 : 1 < Q^n := one_lt_pow₀ hq (by omega)
  obtain ⟨pq,pos,upper⟩ := compare_roots hB hA hp1 hq1 eq
  have order := index_order ar br hp hq (by omega : 0 < n) pq
    (growth d a b (by exact_mod_cast hd16) (by exact_mod_cast (show 1 ≤ a by omega))
      (by exact_mod_cast hab))
  have size : (m:ℤ)^2 - (n:ℤ)^2 < b*(n:ℤ)^2 - a*(m:ℤ)^2 := by
    exact_mod_cast order
  have dv : 4*d ∣ (b*(n:ℤ)^2 - a*(m:ℤ)^2) - ((n:ℤ)*v - (m:ℤ)*u) := by
    have left := residue f f0 f1 fs m
    have right := residue g g0 g1 gs n
    rw [meet] at left
    rw [show b*(n:ℤ)^2 - a*(m:ℤ)^2 - ((n:ℤ)*v - (m:ℤ)*u) =
      (g n - ((n:ℤ)*v - b*(n:ℤ)^2)) - (g n - ((m:ℤ)*u - a*(m:ℤ)^2)) by ring]
    exact dvd_sub right left
  have big := index_gap hd hu hv (by omega) (by omega) eu ev size dv
  have logs := log_terms (lt_trans hB hA) hB (lt_trans zero_lt_one hp)
    (lt_trans zero_lt_one hq) m n
  rw [logs] at pos upper
  exact (not_le_of_gt upper) (sep a b d r u v ha hab gap hr hu hv er eu ev m n hn hm
    size big dv pos)

end OMA.R_oeis_a030063_R3_H2_R1_H2_R1_H4_R1
