import OMAReductions.R_mo_281938_R1_H3_R2
import Mathlib

-- Credit: @kumagi
/-!
A quadratic rounding condition for a common threshold at 2 and q.
Writing R(x) = 12x(x+1)+1, the scaled square R(x) J(x)^2 of the
logarithmic jump has no term of order x^(-2). An explicit fourth-order
error gives two distinct two-parameter reconstructions.
-/

namespace OMA.R_mo_281938_R1_H3_R2_H1_R2

open Real Set

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-281938.R1.H3.R2.H1.R1.lean
-- Credit: @AlAntonov (derivL, compare_deriv and the rational separator helpers)
-- The power comparison follows @er3s56 in #161693.
private theorem derivL {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z < 1) :
    HasDerivAt (fun z : ℝ => Real.log (1+z) - Real.log (1-z)) (2/(1-z^2)) z := by
  have ha := ((hasDerivAt_const z (1 : ℝ)).add (hasDerivAt_id z)).log
    (by change 1 + z ≠ 0; linarith)
  have hb := ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).log
    (by change 1 - z ≠ 0; linarith)
  have hh : HasDerivAt (fun z : ℝ => Real.log (1+z) - Real.log (1-z)) (1/(1+z) - (-1)/(1-z)) z := by
    simpa [Pi.add_def, Pi.sub_def, id] using ha.sub hb
  convert hh using 1
  have h₀ : 1+z ≠ 0 := by linarith
  have h₁ : 1-z ≠ 0 := by linarith
  have he : 1-z^2 ≠ 0 := by nlinarith
  field_simp [h₀,h₁,he]
  ring

private theorem compare_deriv {f g : ℝ → ℝ} {f' g' : ℝ → ℝ} {z : ℝ}
    (hz : 0 < z) (h₀ : f 0 = g 0)
    (hf : ∀ x ∈ Icc 0 z, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ Icc 0 z, HasDerivAt g (g' x) x)
    (hfg : ∀ x ∈ Ioo 0 z, f' x < g' x) : f z < g z := by
  have hmono : StrictMonoOn (g-f) (Icc 0 z) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 z)
      (f' := fun x => g' x - f' x)
    · exact fun x hx => ((hg x hx).sub (hf x hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact ((hg x (Ioo_subset_Icc_self hx)).sub (hf x (Ioo_subset_Icc_self hx))).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact sub_pos.mpr (hfg x hx)
  have h := hmono ⟨le_rfl, hz.le⟩ ⟨hz.le, le_rfl⟩ hz
  change g 0 - f 0 < g z - f z at h
  linarith


private theorem fifth (z : ℝ) (hz : 0 < z) (hs : z ≤ 1/3) :
    2*z + (2/3)*z^3 + (2/5)*z^5 < log (1+z) - log (1-z) ∧
    log (1+z) - log (1-z) < 2*z + (2/3)*z^3 + (2/5)*z^5 + (1/3)*z^7 := by
  have lo (x : ℝ) : HasDerivAt (fun t : ℝ => 2*t + (2/3)*t^3 + (2/5)*t^5)
      (2 + 2*x^2 + 2*x^4) x := by
    have h := (((hasDerivAt_id x).const_mul 2).add
      (((hasDerivAt_id x).pow 3).const_mul (2/3))).add
      (((hasDerivAt_id x).pow 5).const_mul (2/5))
    simp only [Pi.add_def,Pi.pow_def,id] at h
    convert h using 1
    all_goals first | rfl | ring
  have hi (x : ℝ) : HasDerivAt (fun t : ℝ => 2*t + (2/3)*t^3 + (2/5)*t^5 + (1/3)*t^7)
      (2 + 2*x^2 + 2*x^4 + (7/3)*x^6) x := by
    have h := (lo x).add (((hasDerivAt_id x).pow 7).const_mul (1/3))
    simp only [Pi.add_def,Pi.pow_def,id] at h
    convert h using 1
    all_goals first | rfl | ring
  have der := fun x (hx : x ∈ Icc 0 z) => derivL hx.1 (by linarith [hx.2])
  constructor
  · apply compare_deriv hz (by norm_num) (fun x _ => lo x) der
    intro x hx
    have h0 := hx.1
    have h1 := hx.2
    apply (lt_div_iff₀ (by nlinarith : 0 < 1-x^2)).mpr
    nlinarith only [pow_pos h0 6]
  · apply compare_deriv hz (by norm_num) der (fun x _ => hi x)
    intro x hx
    have h0 := hx.1
    have h1 := hx.2
    apply (div_lt_iff₀ (by nlinarith : 0 < 1-x^2)).mpr
    nlinarith only [mul_pos (pow_pos h0 6) (show 0 < 1-7*x^2 by nlinarith)]

private theorem polynomials {t : ℝ} (ht : 0 < t) (hs : t ≤ 1/9) :
    3 + t^2/10 < (3-2*t) * (1+t/3+t^2/5)^2 ∧
    (3-2*t) * (1+t/3+t^2/5+t^3/6)^2 < 3 + t^2/3 := by
  have t2 : t^2 ≤ t := by nlinarith
  have t3 : t^3 ≤ t^2 := by nlinarith [mul_le_mul_of_nonneg_right t2 ht.le]
  constructor
  · have h : 0 < 45/2 - 18*t^3 - 33*t^2 - 140*t := by linarith
    nlinarith only [mul_pos (pow_pos ht 2) h]
  · have h : 0 < 2/15 - 17*t/45 + 12*t^2/25 + 23*t^3/225 + t^4/20 + t^5/18 := by
      have : 0 < 2/15 - 17*t/45 := by linarith
      positivity
    nlinarith only [mul_pos (pow_pos ht 2) h]

private theorem scaled {x : ℝ} (hx : 1 ≤ x) :
    let t := (1/(2*x+1))^2
    let R := 12*x*(x+1)+1
    let J := log (x+1) - log x
    3 + t^2/10 < R * J^2 / 4 ∧ R * J^2 / 4 < 3 + t^2/3 := by
  let z := 1/(2*x+1)
  have xp : 0 < x := by linarith
  have zp : 0 < z := by unfold z; positivity
  have zs : z ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have id : log (1+z) - log (1-z) = log (x+1) - log x := by
    rw [← log_div (by linarith) (by linarith),← log_div (by linarith) xp.ne']
    congr 1
    unfold z
    field_simp
    ring
  have r : (12*x*(x+1)+1)*z^2 = 3 - 2*z^2 := by
    unfold z
    field_simp
    ring
  have rpos : 0 < 12*x*(x+1)+1 := by positivity
  obtain ⟨lo,hi⟩ := fifth z zp zs
  rw [id] at lo hi
  obtain ⟨hl,hh⟩ := polynomials (pow_pos zp 2) (by nlinarith)
  dsimp only
  constructor
  · apply hl.trans
    rw [← r]
    have h := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ lo (by positivity) (by decide : 2 ≠ 0)) rpos
    linarith only [h]
  · apply lt_trans _ hh
    rw [← r]
    have h := mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hi ((by positivity : 0 < 2*z + (2/3)*z^3 + (2/5)*z^5).trans lo).le
        (by decide : 2 ≠ 0)) rpos
    linarith only [h]


/-- A failure of separation puts the squared ratio in a one-sided
interval of width 1/R(b), independent of the size of the prime. -/
private theorem narrow {q a b : ℕ} (hq : 2 < q) (hb : 0 < b) (hpow : q^b < 2^a)
    (eq : (log ((a:ℝ)+1)-log a) / log 2 = (log ((b:ℝ)+1)-log b) / log q) :
    let U := 12*(b:ℝ)*(b+1)+1
    let V := 12*(a:ℝ)*(a+1)+1
    0 < U - V * (log 2 / log q)^2 ∧ (U - V * (log 2 / log q)^2)*U < 1 := by
  have gap : 3*b < 2*a := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul, mul_comm 2 a, pow_mul]
    have hq2 : 2^3 ≤ q^2 := by nlinarith
    exact lt_of_le_of_lt (Nat.pow_le_pow_left hq2 b)
      (by rw [← pow_mul, mul_comm 2 b, pow_mul]; exact Nat.pow_lt_pow_left hpow (by decide))
  have hbr : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have har : 1 ≤ (a:ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
  have hg : 3*(b:ℝ)+1 ≤ 2*a := by exact_mod_cast gap
  let s := (1 / (2*(a:ℝ)+1))^2
  let t := (1 / (2*(b:ℝ)+1))^2
  have hs : 0 < s := by unfold s; positivity
  have ht : 0 < t := by unfold t; positivity
  have hst : 2*s ≤ t := by
    unfold s t
    field_simp
    nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ 3*(b:ℝ)+2)
      (show 3*(b:ℝ)+2 ≤ 2*a+1 by linarith)]
  have corr : s^2/3 < t^2/10 := by nlinarith
  let U := 12*(b:ℝ)*(b+1)+1
  let V := 12*(a:ℝ)*(a+1)+1
  let Y := V * (log 2 / log q)^2
  let W := (log ((b:ℝ)+1)-log b)^2 / 4
  have hu : 0 < U := by unfold U; positivity
  have hw : 0 < W := by
    unfold W
    have h : log (b:ℝ) < log (b+1) := Real.log_lt_log (by linarith) (by linarith)
    exact div_pos (pow_pos (sub_pos.mpr h) _) (by norm_num)
  have lp : 0 < log 2 := Real.log_pos (by norm_num)
  have lq : 0 < log (q:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have e : log ((a:ℝ)+1)-log a = (log 2/log q)*(log ((b:ℝ)+1)-log b) := by
    rw [div_mul_eq_mul_div,eq_div_iff lq.ne']
    exact ((div_eq_div_iff lp.ne' lq.ne').mp eq).trans (mul_comm _ _)
  have hA : 3 + s^2/10 < Y * W ∧ Y * W < 3 + s^2/3 := by
    have h := scaled har
    dsimp only at h
    rw [e,mul_pow] at h
    unfold Y V W s
    constructor <;> linarith only [h.1,h.2]
  have hB : 3 + t^2/10 < U * W ∧ U * W < 3 + t^2/3 := by
    unfold U W t
    rw [← mul_div_assoc]
    exact scaled hbr
  have d : 0 < U - Y := sub_pos.mpr (lt_of_mul_lt_mul_right
    (hA.2.trans (by linarith only [corr,hB.1])) hw.le)
  have ut : U*t < 3 := by
    unfold U t
    field_simp
    linarith
  have bound : (U - Y)*W < t^2/3 := by nlinarith only [hA.1,hB.2,sq_nonneg s]
  have d3 : (U-Y)*3 < (U-Y)*(U*W) :=
    mul_lt_mul_of_pos_left (by nlinarith only [hB.1,sq_nonneg t]) d
  have d4 : (U-Y)*3 < U*(t^2/3) := by
    linarith only [d3,mul_lt_mul_of_pos_left bound hu]
  refine ⟨d,?_⟩
  change (U-Y)*U < 1
  nlinarith only [mul_lt_mul_of_pos_right d4 hu,
    pow_lt_pow_left₀ ut (mul_pos hu ht).le (by decide : 2 ≠ 0)]


private theorem recover_index {b : ℕ} {Y : ℝ} (hy : 0 ≤ Y)
    (gap : 0 < 12*(b:ℝ)*(b+1)+1-Y)
    (small : (12*(b:ℝ)*(b+1)+1-Y)*(12*(b:ℝ)*(b+1)+1) < 1) :
    ⌊Y⌋₊ = 12*b*(b+1) ∧ Nat.sqrt (⌊Y⌋₊ / 12) = b := by
  have low := le_mul_of_one_le_right gap.le
    (show 1 ≤ 12*(b:ℝ)*(b+1)+1 by nlinarith)
  have hf : ⌊Y⌋₊ = 12*b*(b+1) := by
    apply (Nat.floor_eq_iff hy).mpr
    push_cast
    constructor <;> linarith
  refine ⟨hf,?_⟩
  rw [hf,mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
  exact le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by nlinarith)))
    (Nat.le_sqrt.mpr (by nlinarith))

private theorem small_budget {q b : ℕ} (hq : 2 < q) (hb : 0 < b) (h : q ≤ b^3) :
    (q:ℝ)*log q ≤ (12*(b:ℝ)*(b+1)+1)^2 := by
  have qb : (q:ℝ) ≤ (b:ℝ)^3 := by exact_mod_cast h
  have hp : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have lq := log_le_log hp qb
  rw [log_pow] at lq
  have lb := log_le_sub_one_of_pos (by positivity : 0 < (b:ℝ))
  have le : log q ≤ 3*(b:ℝ) := by norm_num at lq; linarith
  calc
    _ ≤ (b:ℝ)^3 * (3*b) := mul_le_mul qb le
      (Real.log_pos (by exact_mod_cast (by omega : 1 < q))).le (by positivity)
    _ ≤ (2*(b:ℝ)^2)^2 := by nlinarith [pow_nonneg (by positivity : 0 ≤ (b:ℝ)) 4]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by nlinarith) _

/-- Recover a prime from an integer pair in the range where the error
in exponentiating the lower endpoint is less than one. -/
private theorem recover_prime {q : ℕ} {U V : ℝ} (hq : 2 < q) (hu : 0 < U) (hv : 0 < V)
    (gap : 0 < U - V * (log 2 / log q)^2)
    (small : (U - V * (log 2 / log q)^2)*U < 1)
    (budget : (q:ℝ)*log q ≤ U^2) :
    ⌊exp (log 2 * √(V/U))⌋₊ + 1 = q := by
  let Q := log (q:ℝ)
  let E := log 2 * √(V/U)
  have qp : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have Qp : 0 < Q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have Ep : 0 < E := mul_pos (Real.log_pos (by norm_num)) (by positivity)
  have eq : (U - V * (log 2 / log q)^2)*Q^2 = U*(Q^2-E^2) := by
    unfold E
    rw [mul_pow,Real.sq_sqrt (by positivity),div_pow]
    change (U - V * (log 2 ^ 2 / Q ^ 2))*Q^2 = _
    field_simp
  have lt : E < Q := by
    have h := mul_pos gap (pow_pos Qp 2)
    rw [eq] at h
    have l := pos_of_mul_pos_right h hu.le
    nlinarith
  have near : U^2 * (Q-E) < Q := by
    have h := mul_lt_mul_of_pos_right small (pow_pos Qp 2)
    have t := mul_pos (pow_pos hu 2) (mul_pos Ep (sub_pos.mpr lt))
    have s : U^2*(Q-E)*Q < Q*Q := by
      linarith only [h,congrArg (fun x : ℝ => x * U) eq,t]
    exact lt_of_mul_lt_mul_right s Qp.le
  have unit : (q:ℝ)*(Q-E) < 1 := by
    apply lt_of_mul_lt_mul_right _ Qp.le
    have h := (mul_le_mul_of_nonneg_right budget (sub_pos.mpr lt).le).trans_lt near
    change (q:ℝ)*Q*(Q-E) < Q at h
    linarith only [h]
  have ee : exp Q = (q:ℝ) := Real.exp_log qp
  have hi : exp E < (q:ℝ) := (Real.exp_lt_exp.mpr lt).trans_eq ee
  have low : (q:ℝ) - 1 < exp E := by
    have h := Real.add_one_le_exp (E-Q)
    rw [Real.exp_sub,ee,le_div_iff₀ qp] at h
    linarith
  have f : ⌊exp E⌋₊ = q-1 := by
    apply (Nat.floor_eq_iff (Real.exp_pos E).le).mpr
    rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one]
    exact ⟨low.le,by linarith⟩
  change ⌊exp E⌋₊ + 1 = _
  omega

private theorem cut_pos {p a : ℕ} (hp : 1 < p) (ha : 0 < a) :
    0 < ((fun a : ℕ => Real.log ((a:ℝ)+1) - Real.log a) : ℕ → ℝ) a / Real.log p := by
  have hpR : (1:ℝ) < p := by exact_mod_cast hp
  have haR : (0:ℝ) < a := by exact_mod_cast ha
  exact div_pos (sub_pos.mpr (Real.log_lt_log haR (by linarith))) (Real.log_pos hpR)

private theorem nat_rat_between {l r : ℝ} (hl : 0 < l) (h : l < r) :
    ∃ u v : ℕ, 0 < v ∧ l < (u:ℝ)/v ∧ (u:ℝ)/v < r := by
  obtain ⟨t, hlt, htr⟩ := exists_rat_btwn h
  have htR : (0:ℝ) ≤ t := (hl.trans hlt).le
  have ht : (0:ℚ) ≤ t := by exact_mod_cast htR
  have hn := Rat.num_nonneg.mpr ht
  have hnum : (t.num:ℝ) = (t.num.toNat:ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hn).symm
  have he : (t:ℝ) = (t.num.toNat:ℝ)/t.den := by
    rw [Rat.cast_def, hnum]
  exact ⟨t.num.toNat, t.den, t.den_pos, he ▸ hlt, he ▸ htr⟩

private theorem threshold_test {p a u v : ℕ} (hp : 1 < p) (ha : 0 < a) (hv : 0 < v) :
    ((u:ℝ)/v < ((fun a : ℕ => Real.log ((a:ℝ)+1) - Real.log a) : ℕ → ℝ) a / Real.log p ↔ p^u * a^v < (a+1)^v) ∧
    (((fun a : ℕ => Real.log ((a:ℝ)+1) - Real.log a) : ℕ → ℝ) a / Real.log p < (u:ℝ)/v ↔ (a+1)^v < p^u * a^v) := by
  have hpR : (1:ℝ) < p := by exact_mod_cast hp
  have hvR : (0:ℝ) < v := by exact_mod_cast hv
  have haR : (0:ℝ) < a := by exact_mod_cast ha
  have hpa : (p:ℝ) ^ (((fun a : ℕ => Real.log ((a:ℝ)+1) - Real.log a) : ℕ → ℝ) a / Real.log p) = ((a:ℝ)+1)/a := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hpR)]
    rw [mul_comm (Real.log (p:ℝ)), div_mul_cancel₀ _ (Real.log_pos hpR).ne']
    dsimp only
    rw [← Real.log_div (by positivity) haR.ne',
      Real.exp_log (by positivity)]
  have hs : (p:ℝ) ^ ((((fun a : ℕ => Real.log ((a:ℝ)+1) - Real.log a) : ℕ → ℝ) a / Real.log p) * (v:ℝ)) = ((a:ℝ)+1)^v / (a:ℝ)^v := by
    rw [Real.rpow_mul (by positivity), Real.rpow_natCast, hpa, div_pow]
  constructor
  · rw [div_lt_iff₀ hvR, ← Real.rpow_lt_rpow_left_iff hpR, hs,
      Real.rpow_natCast, lt_div_iff₀ (pow_pos haR v)]
    norm_cast
  · rw [lt_div_iff₀ hvR, ← Real.rpow_lt_rpow_left_iff hpR, hs,
      Real.rpow_natCast, div_lt_iff₀ (pow_pos haR v)]
    norm_cast



/-- On the small side, a and b determine the only possible prime. -/
def H1 : Prop := ∀ a b : ℕ, 0 < b → b < a →
  let U := 12*(b:ℝ)*(b+1)+1
  let V := 12*(a:ℝ)*(a+1)+1
  let q := ⌊exp (log 2 * √(V/U))⌋₊ + 1
  let D := U - V * (log 2/log q)^2
  q.Prime → 2 < q → q^b < 2^a → 2^(2*a+1) < q^(2*b+1) →
  (19 < q ∨ 16 < a) → (q:ℝ)*log q ≤ U^2 → 0 < D → D*U < 1 →
  (log ((a:ℝ)+1) - log a)/log 2 ≠ (log ((b:ℝ)+1) - log b)/log q

/-- On the large side, recover b from the floor of a scaled square.
The floor must have the indicated special form. -/
def H2 : Prop := ∀ q a : ℕ, q.Prime → 2 < q →
  let V := 12*(a:ℝ)*(a+1)+1
  let Y := V * (log 2/log q)^2
  let b := Nat.sqrt (⌊Y⌋₊ / 12)
  let U := 12*(b:ℝ)*(b+1)+1
  0 < b → b < a → q^b < 2^a → 2^(2*a+1) < q^(2*b+1) →
  (19 < q ∨ 16 < a) → U^2 < (q:ℝ)*log q → b^3 < q →
  ⌊Y⌋₊ = 12*b*(b+1) → 0 < U-Y → (U-Y)*U < 1 →
  (log ((a:ℝ)+1) - log a)/log 2 ≠ (log ((b:ℝ)+1) - log b)/log q

theorem main : H1 → H2 → OMA.R_mo_281938_R1_H3_R2.H1 := by
  intro left right q a b hprime hq hb hba hw hw' grid
  have hp : 1 < (2:ℕ) := by decide
  have hq' : 1 < q := by omega
  have ha := hb.trans hba
  have hne : (log ((a:ℝ)+1)-log a)/log 2 ≠ (log ((b:ℝ)+1)-log b)/log q := by
    intro eq
    let U := 12*(b:ℝ)*(b+1)+1
    let V := 12*(a:ℝ)*(a+1)+1
    let Y := V * (log 2/log q)^2
    have hu : 0 < U := by unfold U; positivity
    have hv : 0 < V := by unfold V; positivity
    have hy : 0 ≤ Y := mul_nonneg hv.le (sq_nonneg _)
    obtain ⟨gap,small⟩ := narrow hq hb hw eq
    rcases le_or_gt ((q:ℝ)*log q) (U^2) with h | h
    · have primeEq := recover_prime hq hu hv gap small h
      have l := left a b hb hba
      unfold U V at primeEq
      dsimp only at l
      rw [primeEq] at l
      exact l hprime hq hw hw' grid h gap small eq
    · have big : b^3 < q := lt_of_not_ge fun le => h.not_ge (small_budget hq hb le)
      obtain ⟨floorEq,indexEq⟩ := recover_index (b:=b) hy gap small
      have r := right q a hprime hq
      dsimp only at r
      change Nat.sqrt (⌊(12*(a:ℝ)*(a+1)+1) * (log 2/log q)^2⌋₊ / 12) = b at indexEq
      rw [indexEq] at r
      exact r hb hba hw hw' grid h big floorEq gap small eq
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨u,v,hv,hlo,hhi⟩ := nat_rat_between (cut_pos hp ha) (show
      ((log ((a:ℝ)+1)-log a) / log (↑(2:ℕ):ℝ)) < (log ((b:ℝ)+1)-log b) / log q from by simpa using h)
    obtain ⟨_,hP⟩ := threshold_test (u:=u) hp ha hv
    obtain ⟨hQ,_⟩ := threshold_test (u:=u) hq' hb hv
    exact ⟨u,v,hv,Or.inr ⟨hP.mp hlo,hQ.mp hhi⟩⟩
  · obtain ⟨u,v,hv,hlo,hhi⟩ := nat_rat_between (cut_pos hq' hb) (show
      (log ((b:ℝ)+1)-log b)/log q < (log ((a:ℝ)+1)-log a) / log (↑(2:ℕ):ℝ) from by simpa using h)
    obtain ⟨hP,_⟩ := threshold_test (u:=u) hp ha hv
    obtain ⟨_,hQ⟩ := threshold_test (u:=u) hq' hb hv
    exact ⟨u,v,hv,Or.inl ⟨hP.mp hhi,hQ.mp hlo⟩⟩

end OMA.R_mo_281938_R1_H3_R2_H1_R2
