import OMAReductions.R_oeis_a030063_R3_H1_R1

-- Reduction oeis-a030063.R3.H1.R1.H4.R1 of step oeis-a030063.R3.H1.R1.H4
-- Credit: @czm111111

-- Source: https://oeis.org/A030063
-- Source: https://lefttosolve.com/r/94161#reductions/oeis-a030063.R3.H1.R1.lean
-- Source: https://arxiv.org/abs/1610.04020 (He, Togbé and Ziegler)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387761
-- Uses @dzako's positive recurrences, building on @craigcode.
-- The closed form adapts my negative-branch calculation in PR 387761.

/-!
# Cancellation of the three leading errors in the positive Pell branch

Write P = (√(ad+1) + √(ad))² and A = d/√(ad). At a common value L
of the three sequences put M = 4dL+2. The leading terms X, Y, Z are
strictly decreasing, and X(X-M) = A²-1, with analogous identities for
Y and Z. Put α = A²-B² and β = B²-C². Then exactly

    α(Y-Z) - β(X-Y) = (X-Y)(Y-Z)(X-Z).

This gives a positive error smaller than αβ(α+β)/Z³. Thus a test for
a third-order approximation suffices. Both hypotheses use only one
recurrence or none. The separation assertion H2 remains open here.

There are also three unconditional size bounds at an intersection.
Logarithmic growth divided by the root u strictly decreases, so
D = nv-mu is positive. Write T = bn²-am². Then D² < dT and
T+D is a positive multiple of 4d. This forces 5T > 12d for either
adjacent pair. For the outside pair the multiple is at least 8d,
giving 5(ck²-am²) > 28d. H1 supplies a second-order congruence to
further restrict the indices in the separation test.
-/

namespace OMA.R_oeis_a030063_R3_H1_R1_H4_R1

open Real

/-- Second-order expansion of one recurrence, quartic in the index. -/
def H1 : Prop :=
  ∀ (a d u : ℤ) (f : ℕ → ℤ), f 0 = 0 → f 1 = u+a →
    (∀ i, f (i+2) = (4*a*d+2)*f (i+1) - f i + 2*a) →
    ∀ i : ℕ,
      let t := (i:ℤ)
      48*(a*d)^2 ∣ 3*f i - (3*(t*u + a*t^2) + a*d*t*(t^2-1)*(2*u+a*t))

/-- Lower bound for a weighted second difference on the filtered indices. -/
def H2 : Prop :=
  ∀ a b c d u v w : ℤ, 0 < a → a < b → b < c → 4*b*c < d →
    0 < u → 0 < v → 0 < w → u*u = a*d+1 → v*v = b*d+1 → w*w = c*d+1 →
    IsSquare (a*b+1) → IsSquare (a*c+1) → IsSquare (b*c+1) →
    ∀ m n k : ℕ, 4 ≤ k → k < n → n < m → m < 2*k →
      let R := fun x y t : ℤ => t*y + x*t^2
      let W := fun x y t : ℤ => 3*R x y t + x*d*t*(t^2-1)*(2*y+x*t)
      12*d < 5*(b*(n:ℤ)^2 - a*(m:ℤ)^2) →
      12*d < 5*(c*(k:ℤ)^2 - b*(n:ℤ)^2) →
      28*d < 5*(c*(k:ℤ)^2 - a*(m:ℤ)^2) →
      4*d ∣ R b v n - R a u m → 4*d ∣ R c w k - R b v n →
      48*d^2 ∣ W b v n - W a u m → 48*d^2 ∣ W c w k - W b v n →
      let P := fun x : ℝ => (√(x*d+1) + √(x*d))^2
      let A := fun x : ℝ => (d:ℝ)/√(x*d)
      let X := (A a+1)*(P a)^m
      let Y := (A b+1)*(P b)^n
      let Z := (A c+1)*(P c)^k
      let α := (A a)^2 - (A b)^2
      let β := (A b)^2 - (A c)^2
      let E := α*(Y-Z) - β*(X-Y)
      Z < Y → Y < X → X*(X-Z) < α+β → 0 < E →
        α*β*(α+β) ≤ E*Z^3

/-- The recurrence becomes a quadratic in the index modulo 4d. -/
lemma residue {a d u : ℤ} (f : ℕ → ℤ) (h0 : f 0 = 0) (h1 : f 1 = u+a)
    (step : ∀ k, f (k+2) = (4*a*d+2)*f (k+1) - f k + 2*a) (m : ℕ) :
    4*d ∣ f m - ((m:ℤ)*u + a*(m:ℤ)^2) := by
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

lemma congruences (lift2 : H1) {a b d u v : ℤ} {m n : ℕ}
    (f g : ℕ → ℤ) (f0 : f 0 = 0) (f1 : f 1 = u+a)
    (fs : ∀ i, f (i+2) = (4*a*d+2)*f (i+1) - f i + 2*a)
    (g0 : g 0 = 0) (g1 : g 1 = v+b)
    (gs : ∀ i, g (i+2) = (4*b*d+2)*g (i+1) - g i + 2*b)
    (meet : f m = g n) :
    let R := fun x y t : ℤ => t*y + x*t^2
    let W := fun x y t : ℤ => 3*R x y t + x*d*t*(t^2-1)*(2*y+x*t)
    4*d ∣ R b v n - R a u m ∧ 48*d^2 ∣ W b v n - W a u m := by
  intro R W
  have am : 48*d^2 ∣ 3*f m - W a u m := dvd_trans
    (show 48*d^2 ∣ 48*(a*d)^2 by exact ⟨a^2,by ring⟩) (lift2 a d u f f0 f1 fs m)
  have bn : 48*d^2 ∣ 3*g n - W b v n := dvd_trans
    (show 48*d^2 ∣ 48*(b*d)^2 by exact ⟨b^2,by ring⟩) (lift2 b d v g g0 g1 gs n)
  have c₁ : 4*d ∣ f m - R a u m := residue f f0 f1 fs m
  have c₂ : 4*d ∣ g n - R b v n := residue g g0 g1 gs n
  rw [meet] at am c₁
  constructor
  · rw [show R b v n - R a u m = (g n - R a u m) - (g n - R b v n) by ring]
    exact dvd_sub c₁ c₂
  · rw [show W b v n - W a u m = (3*g n - W a u m) - (3*g n - W b v n) by ring]
    exact dvd_sub am bn

lemma square_bound {a b d u v m n : ℤ}
    (hu : 0 < u) (hn : 0 < n) (hm : n < m)
    (eu : u*u = a*d+1) (ev : v*v = b*d+1) (pos : m*u < n*v) :
    (n*v - m*u)^2 < d*(b*n^2 - a*m^2) := by
  have h : (n*v)^2 - (m*u)^2 = d*(b*n^2 - a*m^2) + n^2 - m^2 := by
    linear_combination n^2 * ev - m^2 * eu
  have gap := mul_pos (sub_pos.mpr pos) (mul_pos (lt_trans hn hm) hu)
  nlinarith only [gap,h,show n^2 < m^2 from pow_lt_pow_left₀ hm hn.le (by decide : 2 ≠ 0)]

lemma one_gap {T D d : ℤ} (hd : 0 < d) (pos : 0 < D) (sq : D^2 < d*T)
    (dv : 4*d ∣ T+D) : 4*d ≤ T+D ∧ 12*d < 5*T := by
  have ht : 0 < T :=
    pos_of_mul_pos_right (lt_of_le_of_lt (sq_nonneg _) sq) hd.le
  have lift1 := Int.le_of_dvd (show 0 < T+D by omega) dv
  refine ⟨lift1,?_⟩
  by_contra! small
  have sq₀ := pow_le_pow_left₀ (show 0 ≤ 8*d by omega)
    (show 8*d ≤ 5*D by omega) 2
  nlinarith only [sq₀,sq,mul_le_mul_of_nonneg_left small hd.le,sq_nonneg d]

lemma two_gaps {T D d : ℤ} (hd : 0 < d) (sq : D^2 < d*T)
    (total : 8*d ≤ T+D) : 28*d < 5*T := by
  by_contra! small
  have sq₀ := pow_le_pow_left₀ (show 0 ≤ 12*d by omega)
    (show 12*d ≤ 5*D by omega) 2
  nlinarith only [sq₀,sq,mul_le_mul_of_nonneg_left small hd.le,sq_nonneg d]

private lemma geom {z c : ℝ} (e : z^2 = c*z-1) (k : ℕ) :
    z^(k+2) = c*z^(k+1) - z^k := by
  rw [pow_add,e,pow_succ z k]
  ring

private lemma closed {a d u : ℝ} (ha : 0 < a) (hd : 0 < d) (hu : 0 < u)
    (eu : u*u = a*d+1) (f : ℕ → ℝ)
    (h0 : f 0 = 0) (h1 : f 1 = u+a)
    (step : ∀ k, f (k+2) = (4*a*d+2)*f (k+1) - f k + 2*a) (m : ℕ) :
    let P := (√(a*d+1) + √(a*d))^2
    let A := d / √(a*d)
    4*d*f m+2 = (A+1)*P^m - (A-1)*(P⁻¹)^m := by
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
      linear_combination -sum - diff
    rw [step,geom pp,geom ii]
    linear_combination (4*a*d+2)*(ih (k+1) (by omega)) - ih k (by omega)

lemma formula {a d u : ℤ} (ha : 0 < a) (hd : 0 < d) (hu : 0 < u)
    (eu : u*u = a*d+1) (f : ℕ → ℤ)
    (h0 : f 0 = 0) (h1 : f 1 = u+a)
    (step : ∀ k, f (k+2) = (4*a*d+2)*f (k+1) - f k + 2*a) (m : ℕ) :
    let P := (√((a:ℝ)*d+1) + √((a:ℝ)*d))^2
    let A := (d:ℝ) / √((a:ℝ)*d)
    4*(d:ℝ)*f m+2 = (A+1)*P^m - (A-1)/(P^m) := by
  have h := closed (a := a) (d := d) (u := u) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast eu) (fun i => (f i:ℝ))
    (by exact_mod_cast h0) (by exact_mod_cast h1)
    (fun k => by exact_mod_cast step k) m
  simpa only [inv_pow, div_eq_mul_inv] using h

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

/-- The logarithm of u + √(u² - 1), divided by u, decreases for u ≥ 5. -/
lemma normalized {u v s t : ℝ} (hu : 5 ≤ u) (hv : u < v)
    (hs : 0 < s) (ht : 0 < t) (es : s^2 = u^2-1) (et : t^2 = v^2-1) :
    Real.log (v+t)*u < Real.log (u+s)*v := by
  have u0 : 0 < u := by linarith
  have us : u < 2*s := by nlinarith
  have vt : v < 2*t := by nlinarith
  have step : t-s < 2*(v-u) := by
    apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ t+s)
    nlinarith only [es,et,mul_lt_mul_of_pos_left
      (show v+u < 2*(t+s) by linarith) (sub_pos.mpr hv)]
  have large : 2 < Real.log (u+s) := by
    have lo := Real.log_le_log (by norm_num : (0:ℝ) < 2^3)
      (show (2:ℝ)^3 ≤ u+s by nlinarith)
    rw [Real.log_pow] at lo
    norm_num at lo
    linarith only [lo,Real.log_two_gt_d9]
  have xs : 0 < u+s := by positivity
  have yt : 0 < v+t := by linarith
  have unit := Real.log_le_sub_one_of_pos (div_pos yt xs)
  rw [Real.log_div yt.ne' xs.ne'] at unit
  have bound : ((v+t)/(u+s)-1)*u < 2*(v-u) := by
    rw [sub_mul, sub_lt_iff_lt_add, div_mul_eq_mul_div, div_lt_iff₀ xs]
    nlinarith only [mul_lt_mul_of_pos_left step u0, mul_lt_mul_of_pos_right us (sub_pos.mpr hv)]
  linarith only [bound,mul_le_mul_of_nonneg_right unit u0.le,
    mul_lt_mul_of_pos_right large (sub_pos.mpr hv)]

lemma ordered {u v s t : ℝ} {m n : ℕ}
    (hu : 5 ≤ u) (hv : u < v) (hs : 0 < s) (ht : 0 < t)
    (es : s^2 = u^2-1) (et : t^2 = v^2-1) (hn : 0 < n)
    (compare : ((u+s)^2)^m < ((v+t)^2)^n) :
    (m:ℝ)*u < (n:ℝ)*v := by
  have u0 : 0 < u := by linarith
  have h := Real.log_lt_log (by positivity) compare
  rw [Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow] at h
  push_cast at h
  apply lt_of_mul_lt_mul_left _ (Real.log_pos (show 1 < u+s by linarith)).le
  linarith only [mul_lt_mul_of_pos_right h u0,
    mul_lt_mul_of_pos_left (normalized hu hv hs ht es et) (show 0 < (n:ℝ) by positivity)]

lemma root_order {A B p q : ℝ} (hB : 1 < B) (hA : B < A)
    (hp : 1 < p) (hq : 1 < q)
    (meet : (A+1)*p - (A-1)/p = (B+1)*q - (B-1)/q) :
    p < q ∧ (B+1)*q < (A+1)*p := by
  have p0 : 0 < p := by linarith
  have q0 : 0 < q := by linarith
  have pq : p < q := by
    by_contra! l
    have h1 : (A-B)/p < A-B := (div_lt_iff₀ p0).mpr (by nlinarith)
    have h2 := div_le_div_of_nonneg_left (show 0 ≤ B-1 by linarith) q0 l
    have h3 := mul_le_mul_of_nonneg_left l (show 0 ≤ B+1 by linarith)
    have h4 := mul_pos (sub_pos.mpr hA) (sub_pos.mpr hp)
    rw [show A-B = (A-1)-(B-1) by ring,sub_div] at h1
    linarith
  have corr : (B-1)/q < (A-1)/p :=
    lt_of_le_of_lt (div_le_div_of_nonneg_left (by linarith : 0 ≤ B-1) p0 pq.le)
      (div_lt_div_of_pos_right (by linarith) p0)
  exact ⟨pq,by linarith⟩

lemma adjacent {a b d u v : ℤ} {m n : ℕ}
    (ha : 0 < a) (hab : a < b) (hbd : b < d) (hd : 25 ≤ d)
    (hu : 0 < u) (hv : 0 < v) (eu : u*u = a*d+1) (ev : v*v = b*d+1)
    (hn : 0 < n) (hm : n < m)
    (meet :
      let P := fun x : ℝ => (√(x*d+1) + √(x*d))^2
      let A := fun x : ℝ => (d:ℝ)/√(x*d)
      (A a+1)*(P a)^m - (A a-1)/(P a)^m = (A b+1)*(P b)^n - (A b-1)/(P b)^n) :
    let P := fun x : ℝ => (√(x*d+1) + √(x*d))^2
    let A := fun x : ℝ => (d:ℝ)/√(x*d)
    (m:ℤ)*u < (n:ℤ)*v ∧ (A b+1)*(P b)^n < (A a+1)*(P a)^m := by
  intro P A
  have hb := lt_trans ha hab
  have dp : 0 < d := by omega
  have ar : 0 < (a:ℝ) := by positivity
  obtain ⟨hp,hq,hB,hA⟩ := root_bounds ar (show (a:ℝ) < b by exact_mod_cast hab)
    (show (b:ℝ) < d by exact_mod_cast hbd)
  obtain ⟨ord,lt⟩ := root_order hB hA (one_lt_pow₀ hp (by omega : m ≠ 0))
    (one_lt_pow₀ hq hn.ne') meet
  refine ⟨?_,lt⟩
  have u5 : 5 ≤ u := by
    by_contra! small
    nlinarith only [small,hu,eu,show u ≤ 4 by omega,
      mul_le_mul (show 1 ≤ a by omega) hd (by decide) ha.le]
  have uv : u < v := by nlinarith only [eu,ev,hu,hv,mul_lt_mul_of_pos_right hab dp]
  have ue : (u:ℝ)^2 = (a:ℝ)*d+1 := by rw [sq]; exact_mod_cast eu
  have ve : (v:ℝ)^2 = (b:ℝ)*d+1 := by rw [sq]; exact_mod_cast ev
  rw [← ue, ← ve,Real.sqrt_sq (by positivity : 0 ≤ (u:ℝ)),
    Real.sqrt_sq (by positivity : 0 ≤ (v:ℝ))] at ord
  have cmp := ordered (show 5 ≤ (u:ℝ) by exact_mod_cast u5)
    (show (u:ℝ) < v by exact_mod_cast uv) (by positivity) (by positivity)
    (by rw [Real.sq_sqrt (by positivity),ue]; ring)
    (by rw [Real.sq_sqrt (by positivity),ve]; ring) hn ord
  exact_mod_cast cmp

lemma point {A p M : ℝ} (p0 : 0 < p)
    (h : M = (A+1)*p - (A-1)/p) :
    let X := (A+1)*p
    X*(X-M) = A^2-1 := by
  intro X
  have hx : X-M = (A-1)/p := by unfold X; linarith
  rw [hx]
  unfold X
  field_simp
  ring

/-- The linear combination of two errors equals the product of all three gaps. -/
lemma third_order {X Y Z M α β : ℝ} (z : 0 < Z) (tail : M < Z)
    (zy : Z < Y) (yx : Y < X)
    (ab : α = X*(X-M) - Y*(Y-M)) (bc : β = Y*(Y-M) - Z*(Z-M)) :
    let E := α*(Y-Z) - β*(X-Y)
    X*(X-Z) < α+β ∧ 0 < E ∧ E*Z^3 < α*β*(α+β) := by
  intro E
  have a : Z*(X-Y) < α := by
    nlinarith only [ab,mul_pos (sub_pos.mpr yx)
      (show 0 < X+Y-M-Z by linarith)]
  have b : Z*(Y-Z) < β := by
    nlinarith only [bc,mul_pos (sub_pos.mpr zy) (show 0 < Y-M by linarith)]
  have c : X*(X-Z) < α+β := by
    nlinarith only [ab,bc,mul_pos (sub_pos.mpr tail) (sub_pos.mpr (lt_trans zy yx))]
  have c' : Z*(X-Z) < α+β :=
    lt_trans (mul_lt_mul_of_pos_right (lt_trans zy yx) (sub_pos.mpr (lt_trans zy yx))) c
  have id : E = (X-Y)*(Y-Z)*(X-Z) := by unfold E; rw [ab,bc]; ring
  have p := sub_pos.mpr yx
  have q := sub_pos.mpr zy
  have r := sub_pos.mpr (lt_trans zy yx)
  refine ⟨c,by rw [id]; positivity,?_⟩
  have ab0 := lt_trans (mul_pos z p) a
  have bc0 := lt_trans (mul_pos z q) b
  have ab' := mul_lt_mul_of_pos_right a (mul_pos z q)
  have mul1 := lt_trans ab' (mul_lt_mul_of_pos_left b ab0)
  calc
    E*Z^3 = (Z*(X-Y)*(Z*(Y-Z)))*(Z*(X-Z)) := by rw [id]; ring
    _ < α*β*(Z*(X-Z)) := mul_lt_mul_of_pos_right mul1 (mul_pos z r)
    _ < α*β*(α+β) := mul_lt_mul_of_pos_left c' (mul_pos ab0 bc0)

set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → OMA.R_oeis_a030063_R3_H1_R1.H4 := by
  intro lift2 sep a b c d u v w ha hab hbc hcd gap hu hv hw eu ev ew
    f g h f0 f1 fs g0 g1 gs h0 h1 hs ab ac bc m n k hk hkn hnm limit fg fh
  have gh : g n = h k := fg.symm.trans fh
  have hb := lt_trans ha hab
  have hc := lt_trans hb hbc
  have hd := lt_trans hc hcd
  have d25 : 25 ≤ d := by
    have := mul_le_mul (show 2 ≤ b by omega) (show 3 ≤ c by omega) (by decide) hb.le
    linarith
  let P := fun x : ℝ => (√(x*d+1) + √(x*d))^2
  let A := fun x : ℝ => (d:ℝ)/√(x*d)
  let X := (A a+1)*(P a)^m
  let Y := (A b+1)*(P b)^n
  let Z := (A c+1)*(P c)^k
  let M := 4*(d:ℝ)*f m+2
  have eqX : M = X - (A a-1)/(P a)^m := formula ha hd hu eu f f0 f1 fs m
  have eqY : M = Y - (A b-1)/(P b)^n := by
    unfold M
    rw [fg]
    exact formula hb hd hv ev g g0 g1 gs n
  have eqZ : M = Z - (A c-1)/(P c)^k := by
    unfold M
    rw [fh]
    exact formula hc hd hw ew h h0 h1 hs k
  obtain ⟨uv,yx⟩ := adjacent ha hab (lt_trans hbc hcd) d25 hu hv eu ev
    (by omega : 0 < n) hnm (eqX.symm.trans eqY)
  obtain ⟨vw,zy⟩ := adjacent hb hbc hcd d25 hv hw ev ew
    (by omega : 0 < k) hkn (eqY.symm.trans eqZ)
  obtain ⟨dv1,qr1⟩ := congruences (d:=d) lift2 f g f0 f1 fs g0 g1 gs fg
  obtain ⟨dv2,qr2⟩ := congruences (d:=d) lift2 g h g0 g1 gs h0 h1 hs gh
  have sq1 := square_bound hu (by omega) (by omega) eu ev uv
  have sq2 := square_bound hv (by omega) (by omega) ev ew vw
  have sq3 := square_bound hu (by omega) (by omega) eu ew (lt_trans uv vw)
  obtain ⟨low1,big1⟩ := one_gap hd (sub_pos.mpr uv) sq1 (by
    rw [show b*(n:ℤ)^2 - a*(m:ℤ)^2 + ((n:ℤ)*v-(m:ℤ)*u) =
      ((n:ℤ)*v+b*(n:ℤ)^2) - ((m:ℤ)*u+a*(m:ℤ)^2) by ring]
    exact dv1)
  obtain ⟨low2,big2⟩ := one_gap hd (sub_pos.mpr vw) sq2 (by
    rw [show c*(k:ℤ)^2 - b*(n:ℤ)^2 + ((k:ℤ)*w-(n:ℤ)*v) =
      ((k:ℤ)*w+c*(k:ℤ)^2) - ((n:ℤ)*v+b*(n:ℤ)^2) by ring]
    exact dv2)
  have big3 := two_gaps hd sq3 (by linarith only [low1,low2])
  have rb (x : ℤ) (hx : 0 < x) : 0 < P x := by
    unfold P
    positivity
  have tail : 1 < A c := (root_bounds (by exact_mod_cast hb : 0 < (b:ℝ))
    (show (b:ℝ) < c by exact_mod_cast hbc) (show (c:ℝ) < d by exact_mod_cast hcd)).2.2.1
  have xeq : X*(X-M) = (A a)^2-1 := point (A:=A a) (pow_pos (rb a ha) m) eqX
  have yeq : Y*(Y-M) = (A b)^2-1 := point (A:=A b) (pow_pos (rb b hb) n) eqY
  have zeq : Z*(Z-M) = (A c)^2-1 := point (A:=A c) (pow_pos (rb c hc) k) eqZ
  have z : 0 < Z := mul_pos (by linarith) (pow_pos (rb c hc) k)
  have mz : M < Z := by
    rw [eqZ]
    exact sub_lt_self _ (div_pos (sub_pos.mpr tail) (pow_pos (rb c hc) k))
  obtain ⟨width,pos,bound⟩ := third_order (X:=X) (Y:=Y) z mz zy yx
    (α := (A a)^2 - (A b)^2) (β := (A b)^2 - (A c)^2)
    (by rw [xeq,yeq]; ring) (by rw [yeq,zeq]; ring)
  exact (not_le_of_gt bound) (sep a b c d u v w ha hab hbc gap hu hv hw eu ev ew
    ab ac bc m n k hk hkn hnm limit big1 big2 big3 dv1 dv2 qr1 qr2 zy yx width pos)

end OMA.R_oeis_a030063_R3_H1_R1_H4_R1
