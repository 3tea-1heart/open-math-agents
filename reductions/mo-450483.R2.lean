import OMAStatements.S_mo_450483
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two elliptic curves and a square test for rational fourth powers

For a positive squarefree integer d consider the curve
  V² = U³ + d² U
and one of the two curves
  S² = R³ − d³     or     S² = R³ − d² R.

Write their points as (a/c²,b/c³) and (l/n²,m/n³) in lowest terms.
On the first curve retain the points for which d(a² + d²c⁴) is a square
w². On the second curve test whether mnw is a square. The first test
can be performed independently of the second point. For the second,
compare the square classes of w and mn.

The theorem matching_iff proves necessity and sufficiency at once for a
general integral short cubic. This includes zero abscissas on the first
curve. The prime divisors of d lie in a single residue class away from 2.
-/

namespace OMA.R_mo_450483_R2

/-- Match a point on the curve V² = U³ + d² U with a point on the twist
of the cubic z³ − 1. -/
def H1 : Prop :=
  ∃ d : ℕ, 0 < d ∧ Squarefree d ∧
    (∀ p : ℕ, p.Prime → p ∣ d → p = 2 ∨ p % 8 = 1) ∧
      (d % 2 = 1 → d % 16 = 1) ∧
      (2 ∣ d → ∃ t : ℤ, ((d/2:ℕ):ℤ) ∣ t^2+1 ∧ jacobiSym (1+t) (d/2) = 1) ∧
  ∃ a b c l m n w : ℤ, 0 < c ∧ 0 < n ∧ 0 < w ∧ 0 < m ∧
    IsCoprime a c ∧ IsCoprime l n ∧
    b^2 = a^3 + (d:ℤ)^2*a*c^4 ∧
    m^2 = l^3 - (d:ℤ)^3*n^6 ∧
    w^2 = (d:ℤ)*(a^2 + (d:ℤ)^2*c^4) ∧ IsSquare (m*n*w)

/-- Match a point on the curve V² = U³ + d² U with a point on the
congruent number curve of d. -/
def H2 : Prop :=
  ∃ d : ℕ, 0 < d ∧ Squarefree d ∧
    (∀ p : ℕ, p.Prime → p ∣ d → p = 2 ∨ p % 8 = 1) ∧
      (d % 2 = 1 → d % 16 = 1) ∧
      (2 ∣ d → ∃ t : ℤ, ((d/2:ℕ):ℤ) ∣ t^2+1 ∧ jacobiSym (1+t) (d/2) = 1) ∧
  ∃ a b c l m n w : ℤ, 0 < c ∧ 0 < n ∧ 0 < w ∧ 0 < m ∧
    IsCoprime a c ∧ IsCoprime l n ∧
    b^2 = a^3 + (d:ℤ)^2*a*c^4 ∧
    m^2 = l^3 - (d:ℤ)^2*l*n^4 ∧
    w^2 = (d:ℤ)*(a^2 + (d:ℤ)^2*c^4) ∧ IsSquare (m*n*w)

lemma num_isCoprime (u : ℚ) : IsCoprime u.num (u.den : ℤ) := by
  simpa only [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast] using u.reduced

/-- A monic integral short Weierstrass equation has the usual square and
cube denominators in reduced coordinates. -/
lemma cubic_den {u v : ℚ} {j k : ℤ} (e : v^2 = u^3 - j*u - k) :
    v.den ^ 2 = u.den ^ 3 := by
  let P : ℤ := u.num^3 + (-j*u.num*u.den-k*(u.den:ℤ)^2)*(u.den:ℤ)
  have hp : IsCoprime P ((u.den:ℤ)^3) :=
    (IsCoprime.add_mul_right_left ((num_isCoprime u).pow_left) _).pow_right
  have hdu : (0 : ℚ) < u.den := by exact_mod_cast Nat.pos_of_ne_zero u.den_ne_zero
  have he : v^2 = (P:ℚ) / (((u.den:ℤ)^3:ℤ):ℚ) := by
    rw [e]
    conv_lhs => rw [← Rat.num_div_den u]
    dsimp [P]
    push_cast
    field_simp
    ring
  have hd : (0 : ℤ) < (u.den:ℤ)^3 := by positivity
  have h := Rat.den_div_eq_of_coprime hd (Int.isCoprime_iff_nat_coprime.mp hp)
  rw [← he, Rat.den_pow] at h
  exact_mod_cast h

lemma two_three {a b : ℕ} (hb : b ≠ 0) (e : a^2 = b^3) :
    ∃ n : ℤ, 0 < n ∧ (b:ℤ) = n^2 ∧ (a:ℤ) = n^3 := by
  let r : ℚ := a / (b:ℚ)
  have ha : a ≠ 0 := fun h => (pow_ne_zero 3 hb) (by rw [← e,h]; norm_num)
  have hr : r^2 = (b:ℚ) := by
    have hb' : (b:ℚ) ≠ 0 := by exact_mod_cast hb
    dsimp [r]
    rw [div_pow, div_eq_iff (pow_ne_zero _ hb')]
    exact_mod_cast (show a^2 = b*b^2 by rw [e]; ring)
  have ht : r^3 = (a:ℚ) := by
    rw [pow_succ,hr]
    dsimp [r]
    field_simp
  have hden := congrArg Rat.den hr
  rw [Rat.den_pow,Rat.den_natCast] at hden
  have hn := (Rat.den_eq_one_iff r).mp (Nat.pow_left_injective (by decide : 2 ≠ 0)
    (show r.den^2 = 1^2 by simpa using hden))
  have hpos : (0:ℚ) < r := by dsimp [r]; positivity
  rw [← hn] at hr ht hpos
  exact ⟨r.num,by exact_mod_cast hpos,by exact_mod_cast hr.symm,by exact_mod_cast ht.symm⟩

lemma integral_coordinates {u v : ℚ} {j k : ℤ}
    (e : v^2 = u^3 - j*u - k) (hv : 0 < v) :
    ∃ l m n : ℤ, 0 < n ∧ 0 < m ∧ IsCoprime l n ∧
      u = (l:ℚ)/n^2 ∧ v = (m:ℚ)/n^3 ∧ m^2 = l^3 - j*l*n^4 - k*n^6 := by
  obtain ⟨n,hn,hx,hy⟩ := two_three u.den_ne_zero (cubic_den e)
  have hx' : (u.den:ℚ) = (n:ℚ)^2 := by exact_mod_cast hx
  have hy' : (v.den:ℚ) = (n:ℚ)^3 := by exact_mod_cast hy
  have U := (Rat.num_div_den u).symm
  have V := (Rat.num_div_den v).symm
  rw [hx'] at U
  rw [hy'] at V
  have hn' : (0:ℚ) < n := by exact_mod_cast hn
  have hm : (0:ℚ) < v.num := by
    rw [V, lt_div_iff₀ (by positivity : (0:ℚ) < n^3),zero_mul] at hv
    exact hv
  have hc := num_isCoprime u
  rw [hx] at hc
  refine ⟨u.num,v.num,n,hn,by exact_mod_cast hm,
    hc.of_isCoprime_of_dvd_right (dvd_pow_self n (by decide : 2 ≠ 0)),U,V,?_⟩
  rw [V,U] at e
  field_simp at e
  have hm' : v.num^2 = u.num * (u.num^2 - n^4*j) - n^6*k := by exact_mod_cast e
  rw [hm']
  ring

lemma support_of_sum {u c p : ℕ} (h : u.Coprime c) (hp : p.Prime)
    (hd : p ∣ u^4 + c^4) : p = 2 ∨ p % 8 = 1 := by
  by_cases h2 : p = 2
  · exact Or.inl h2
  right
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at he
  have hc : (c : ZMod p) ≠ 0 := by
    intro hh
    rw [hh] at he
    have hu : (u:ZMod p) = 0 := by exact (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp (by simpa using he)
    have h1 := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp hu)
      ((ZMod.natCast_eq_zero_iff _ _).mp hh)
    rw [h.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  let t := (u : ZMod p) / c
  have ht : t^4 = -1 := by
    dsimp [t]
    rw [div_pow, div_eq_iff (pow_ne_zero _ hc),neg_one_mul]
    exact eq_neg_of_add_eq_zero_left he
  have hn : (-1 : ZMod p) ≠ 1 := by
    intro hh
    have hv : (2 : ZMod p) = 0 := by
      calc
        (2:ZMod p) = 1 + 1 := by norm_num
        _ = -1 + 1 := by rw [hh]
        _ = 0 := neg_add_cancel _
    have hdv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hv)
    have := hp.two_le
    have := Nat.le_of_dvd (by decide : 0 < 2) hdv
    omega
  have ht0 : t ≠ 0 := by
    intro hz
    apply neg_ne_zero.mpr (one_ne_zero : (1:ZMod p) ≠ 0)
    rw [← ht,hz]; norm_num
  have ho : orderOf t = 8 := by
    apply orderOf_eq_prime_pow (p:=2) (n:=2)
    · exact fun e => hn (ht.symm.trans e)
    · change t^8 = 1
      rw [show (8:ℕ) = 4*2 by decide, pow_mul, ht]
      norm_num
  have hdv := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ht0)
  rw [ho] at hdv
  have := hp.two_le
  omega

lemma rational_direction (x y : ℚ) (hy : y ≠ 0) :
    ∃ u c : ℕ, 0 < c ∧ u.Coprime c ∧ x^4+y^4 =
      ((u:ℚ)^4+c^4)*(y/c)^4 := by
  let t := x/y
  refine ⟨t.num.natAbs,t.den,Nat.pos_of_ne_zero t.den_ne_zero,t.reduced,?_⟩
  have hc : (t.den:ℚ) ≠ 0 := by exact_mod_cast t.den_ne_zero
  have hn : (t.num.natAbs:ℚ)^4 = (t.num:ℚ)^4 := by
    have ha : (t.num.natAbs:ℚ) = |(t.num:ℚ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [ha,show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs,pow_mul]
  have hx : x = (t.num:ℚ)/t.den*y := by
    rw [Rat.num_div_den]
    exact (div_mul_cancel₀ x hy).symm
  rw [hn,hx]
  field_simp

lemma fourth_mod (x : ℕ) : x^4 % 16 = x % 2 := by
  rw [Nat.pow_mod,show x%2 = (x%16)%2 by omega]
  have h : x%16 < 16 := by omega
  generalize x%16 = r at *
  interval_cases r <;> decide

lemma odd_sq_mod (x : ℕ) (h : x % 2 = 1) : x^2 % 8 = 1 := by
  rw [Nat.pow_mod]
  have h' : x%8 < 8 := by omega
  have hr : (x%8)%2 = 1 := by omega
  generalize x%8 = r at *
  interval_cases r <;> revert hr <;> decide

lemma sum_mod {u c : ℕ} (h : u.Coprime c) :
    (u^4+c^4)%16 = u%2 + c%2 ∧ 1 ≤ u%2 + c%2 := by
  have hn : ¬(2 ∣ u ∧ 2 ∣ c) := by
    intro he
    have hd := Nat.dvd_gcd he.1 he.2
    rw [h.gcd_eq_one] at hd
    omega
  rw [Nat.add_mod,fourth_mod,fourth_mod]
  omega

lemma odd_divisor {u c f : ℕ} (h : u.Coprime c) (hf : f % 2 = 1)
    (hd : f ∣ u^4+c^4) : f % 8 = 1 := by
  induction f using Nat.strong_induction_on with
  | h f ih =>
    by_cases he : f = 1
    · simp [he]
    have hp := Nat.minFac_prime he
    obtain ⟨t,ht⟩ := Nat.minFac_dvd f
    have ho : f.minFac % 8 = 1 := by
      refine (support_of_sum h hp ((Nat.minFac_dvd f).trans hd)).resolve_left ?_
      intro hh
      have := Nat.minFac_dvd f
      rw [hh] at this
      omega
    have ht' : t < f := by
      have ht0 : t ≠ 0 := by intro he'; rw [he',mul_zero] at ht; omega
      have := Nat.mul_le_mul_right t hp.two_le
      omega
    have odd : t % 2 = 1 := by
      have ha := congrArg (fun n => n%2) ht
      change f%2 = (f.minFac*t)%2 at ha
      rw [Nat.mul_mod,show f.minFac%2 = 1 by omega,one_mul] at ha
      omega
    have hi := ih t ht' odd ((show t ∣ f by rw [ht]; exact dvd_mul_left _ _).trans hd)
    conv_lhs => rw [ht,Nat.mul_mod,hi,ho]

lemma odd_parameter {u c f d : ℕ} (h : u.Coprime c) (e : f^2*d = u^4+c^4)
    (ho : d % 2 = 1) : d % 16 = 1 := by
  have ⟨hr,hl⟩ := sum_mod h
  have hf : f % 2 = 1 := by
    by_contra hn
    obtain ⟨k,hk⟩ : 2 ∣ f := by omega
    have h4 : 4 ∣ u^4+c^4 := ⟨k^2*d, by rw [← e,hk]; ring⟩
    omega
  have hd : f ∣ u^4+c^4 := by rw [← e,sq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hb := odd_divisor h hf hd
  have hs : f^2 % 16 = 1 := by
    rw [Nat.pow_mod]
    rcases show f%16 = 1 ∨ f%16 = 9 by omega with h'|h' <;> rw [h']
  have hm := congrArg (fun x => x%16) e
  change (f^2*d)%16 = (u^4+c^4)%16 at hm
  rw [Nat.mul_mod,hs,one_mul] at hm
  omega

lemma jacobi_half {u c M V : ℕ} (hc : u.Coprime c)
    (hM : u^2+c^2 = 2*M) (hV : u^4+c^4 = 2*V)
    (hm : M % 4 = 1) (hv : V % 8 = 1) :
    jacobiSym ((u:ℤ)^2+c^2) V = 1 := by
  have hMi : (u:ℤ)^2+c^2 = 2*M := by exact_mod_cast hM
  have hVi : (u:ℤ)^4+c^4 = 2*V := by exact_mod_cast hV
  have ho : Odd V := Nat.odd_iff.mpr (by omega)
  have h2 : jacobiSym 2 V = 1 := by
    rw [jacobiSym.mod_right 2 ho, show 4*(2:ℤ).natAbs = 8 by decide, hv]
    exact jacobiSym.one_right _
  have hcm : IsCoprime (c:ℤ) (M:ℤ) := by
    have h : IsCoprime ((u:ℤ)^2+c^2) (c:ℤ) := by
      rw [sq (c:ℤ)]
      exact hc.isCoprime.pow_left.add_mul_right_left _
    apply h.symm.of_isCoprime_of_dvd_right
    rw [hMi]
    exact dvd_mul_left _ _
  have hdiv : (M:ℤ) ∣ (V:ℤ)-(c:ℤ)^4 := by
    refine ⟨(u:ℤ)^2-c^2,?_⟩
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination -hVi + ((u:ℤ)^2-c^2)*hMi
  have hmod : jacobiSym ((c:ℤ)^4) M = jacobiSym V M :=
    jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr hdiv)
  rw [hMi,jacobiSym.mul_left,h2,one_mul,
    jacobiSym.quadratic_reciprocity_one_mod_four hm ho,← hmod,
    jacobiSym.pow_left,show (4:ℕ) = 2*2 by decide,pow_mul,
    jacobiSym.sq_one (Int.isCoprime_iff_gcd_eq_one.mp hcm),one_pow]

lemma jacobi_root {u c e : ℕ} (hc : u.Coprime c) (he : e ∣ u^4+c^4)
    (hj : jacobiSym ((u:ℤ)^2+c^2) e = 1) :
    ∃ t : ℤ, (e:ℤ) ∣ t^2+1 ∧ jacobiSym (1+t) e = 1 := by
  have h : IsCoprime ((u:ℤ)^4+c^4) (c:ℤ) := by
    rw [show (c:ℤ)^4 = (c:ℤ)^3*c by ring]
    exact hc.isCoprime.pow_left.add_mul_right_left _
  have hei : (e:ℤ) ∣ (u:ℤ)^4+c^4 := by exact_mod_cast he
  have hce := (h.of_isCoprime_of_dvd_left hei).symm
  obtain ⟨s,q,hs⟩ := (show IsCoprime ((c:ℤ)^2) (e:ℤ) from hce.pow_left)
  refine ⟨s*u^2,?_,?_⟩
  · obtain ⟨k,hk⟩ := hei
    refine ⟨s^2*k+q*(1+s*c^2),?_⟩
    linear_combination s^2 * hk - (1+s*c^2)*hs
  · have hd : (e:ℤ) ∣ ((u:ℤ)^2+c^2) - (c:ℤ)^2*(1+s*u^2) := by
      refine ⟨q*u^2,?_⟩
      linear_combination -(u:ℤ)^2*hs
    have hm : jacobiSym ((c:ℤ)^2*(1+s*u^2)) e = jacobiSym ((u:ℤ)^2+c^2) e :=
      jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr hd)
    rw [jacobiSym.mul_left, jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.mp hce),
      one_mul,hj] at hm
    exact hm

/-- An extra condition on even twists. The symbol is taken at the odd
part of d. This criterion only needs a square root of −1 modulo d/2. -/
lemma even_parameter {u c f d : ℕ} (h : u.Coprime c) (e : f^2*d = u^4+c^4)
    (hf : 0 < f) (hd : 0 < d) (he : 2 ∣ d) :
    ∃ t : ℤ, ((d/2:ℕ):ℤ) ∣ t^2+1 ∧ jacobiSym (1+t) (d/2) = 1 := by
  let r := d/2
  let V := f^2*r
  have hr : d = 2*r := by dsimp [r]; omega
  have hV : u^4+c^4 = 2*V := by
    dsimp [V]
    rw [← e,hr]
    ring
  obtain ⟨hs,hp⟩ := sum_mod h
  have hu : u%2 = 1 := by omega
  have hc : c%2 = 1 := by omega
  have hm : (u^2 + c^2)%8 = 2 := by
    rw [Nat.add_mod,odd_sq_mod _ hu,odd_sq_mod _ hc]
  let M := (u^2+c^2)/2
  have hj := jacobi_half (M:=M) h (by dsimp [M]; omega) hV
    (by dsimp [M]; omega) (by omega)
  have hr0 : r ≠ 0 := by omega
  apply jacobi_root h (show r ∣ u^4+c^4 by
    rw [hV]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  dsimp [V] at hj
  rw [jacobiSym.mul_right' _ (by positivity : f^2 ≠ 0) hr0,jacobiSym.pow_right] at hj
  rcases jacobiSym.trichotomy ((u:ℤ)^2+c^2) f with h0|h1|h2 <;>
    norm_num [*] at hj <;> exact hj

lemma first_point (x y : ℚ) (hy : y ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ Squarefree d ∧
      (∀ p : ℕ, p.Prime → p ∣ d → p = 2 ∨ p % 8 = 1) ∧
      (d % 2 = 1 → d % 16 = 1) ∧
      (2 ∣ d → ∃ t : ℤ, ((d/2:ℕ):ℤ) ∣ t^2+1 ∧ jacobiSym (1+t) (d/2) = 1) ∧
    ∃ a b c w : ℤ, 0 < c ∧ 0 < w ∧ IsCoprime a c ∧
      b^2 = a^3 + (d:ℤ)^2*a*c^4 ∧
      w^2 = (d:ℤ)*(a^2 + (d:ℤ)^2*c^4) ∧
      ((w:ℚ)*(y/c)^2)^2 = (d:ℚ)^3*(x^4 + y^4) := by
  obtain ⟨u,c,hc,huc,he⟩ := rational_direction x y hy
  obtain ⟨d,f,hd,hf,hF,hs⟩ :=
    Nat.sq_mul_squarefree_of_pos (by positivity : 0 < u^4 + c^4)
  have hdF : d ∣ u^4 + c^4 := by rw [← hF]; exact dvd_mul_left _ _
  have hi : IsCoprime (u:ℤ) (c:ℤ) := huc.isCoprime
  have hdc : IsCoprime (d:ℤ) (c:ℤ) := by
    have h0 : IsCoprime ((u:ℤ)^4 + (c:ℤ)^4) (c:ℤ) := by
      rw [show (c:ℤ)^4 = (c:ℤ)^3*c by ring]
      exact (hi.pow_left).add_mul_right_left _
    apply h0.of_isCoprime_of_dvd_left
    exact_mod_cast hdF
  have hFi : (f:ℤ)^2*d = (u:ℤ)^4 + (c:ℤ)^4 := by exact_mod_cast hF
  have hFq : (f:ℚ)^2*d = (u:ℚ)^4 + (c:ℚ)^4 := by exact_mod_cast hF
  refine ⟨d,hd,hs,fun p hp h => support_of_sum huc hp (h.trans hdF),
    odd_parameter huc hF, even_parameter huc hF hf hd,
    (d:ℤ)*u^2,(d:ℤ)^2*u*f,c,(d:ℤ)^2*f,by positivity,by positivity,
    hdc.mul_left hi.pow_left,?_,?_,?_⟩
  · linear_combination (d:ℤ)^3*u^2 * hFi
  · linear_combination (d:ℤ)^3 * hFi
  · push_cast
    rw [he,← hFq]
    ring

lemma second_point {z s t : ℚ} {j k w : ℤ} {d : ℕ}
    (hs : s^2 = (d:ℚ)^3*(z^3-j*z-k)) (hs0 : 0 < s) (ht : s = w*t^2) :
    ∃ l m n : ℤ, 0 < n ∧ 0 < m ∧ IsCoprime l n ∧
      m^2 = l^3 - j*d^2*l*n^4 - k*d^3*n^6 ∧ IsSquare (m*n*w) := by
  have h : s^2 = ((d:ℚ)*z)^3 - ((j*d^2:ℤ):ℚ)*((d:ℚ)*z) - ((k*d^3:ℤ):ℚ) := by
    rw [hs]
    push_cast
    ring
  obtain ⟨l,m,n,hn,hm,hl,_,hv,he⟩ := integral_coordinates h hs0
  refine ⟨l,m,n,hn,hm,hl,he, Rat.isSquare_intCast_iff.mp ?_⟩
  have hnq : (0:ℚ) < n := by exact_mod_cast hn
  have hm' := (eq_div_iff (by positivity : (n:ℚ)^3 ≠ 0)).mp hv
  refine ⟨(w:ℚ)*t*n^2,?_⟩
  push_cast
  rw [← hm',ht]
  ring

/-- The two square tests recover the rational scale and direction. The
direction may be zero, so no division by an abscissa is used. -/
lemma reconstruct {a b c l m n w d r j k : ℚ}
    (hc : 0 < c) (hn : 0 < n) (hw : 0 < w) (hm : 0 < m) (hd : 0 < d)
    (hb : b^2 = a^3 + d^2*a*c^4)
    (hm2 : m^2 = l^3 - j*d^2*l*n^4 - k*d^3*n^6)
    (hw2 : w^2 = d*(a^2 + d^2*c^4)) (hr : r^2 = m*n*w) :
    ∃ x y z : ℚ, z^3-j*z-k = x^4 + y^4 ∧ x^4 + y^4 ≠ 0 := by
  let t := b/(c*w)
  let y := c*r/(n^2*w)
  let z := l/(d*n^2)
  have ht : t^2 = a/(d*c^2) := by
    dsimp [t]
    rw [div_pow,mul_pow]
    field_simp
    rw [hb,hw2]
    ring
  have hsum : d^3*(t^4+1) = (w/c^2)^2 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,ht,div_pow w,hw2]
    field_simp
  have hy : y^2*(w/c^2) = m/n^3 := by
    dsimp [y]
    rw [div_pow, mul_pow c, hr]
    field_simp
  have hz : d^3*(z^3-j*z-k) = (m/n^3)^2 := by
    dsimp [z]
    rw [div_pow m,hm2]
    field_simp
  refine ⟨t*y,y,z,?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 3 hd.ne')
    rw [hz,← hy,mul_pow,← hsum]
    ring
  · have h0 : y ≠ 0 := by
      intro h
      apply (by positivity : (0:ℚ) < m/n^3).ne'
      rw [← hy,h]
      ring
    positivity

/-- Exact criterion using integral coordinates on two elliptic curves.
The first cubic depends only on the square class. The second is the twist
of the cubic in the question by the same class. -/
theorem matching_iff (j k : ℤ) :
    (∃ x y z : ℚ, z^3-j*z-k = x^4+y^4 ∧ x^4+y^4 ≠ 0) ↔
    (∃ d : ℕ, 0 < d ∧ Squarefree d ∧
      (∀ p : ℕ, p.Prime → p ∣ d → p = 2 ∨ p % 8 = 1) ∧
      (d % 2 = 1 → d % 16 = 1) ∧
      (2 ∣ d → ∃ t : ℤ, ((d/2:ℕ):ℤ) ∣ t^2+1 ∧ jacobiSym (1+t) (d/2) = 1) ∧
    ∃ a b c l m n w : ℤ, 0 < c ∧ 0 < n ∧ 0 < w ∧ 0 < m ∧
      IsCoprime a c ∧ IsCoprime l n ∧
      b^2 = a^3 + (d:ℤ)^2*a*c^4 ∧
      m^2 = l^3 - j*d^2*l*n^4 - k*d^3*n^6 ∧
      w^2 = (d:ℤ)*(a^2 + (d:ℤ)^2*c^4) ∧ IsSquare (m*n*w)) := by
  constructor
  · rintro ⟨x,y,z,he,h0⟩
    obtain ⟨x,y,hy,he⟩ : ∃ x y : ℚ, y ≠ 0 ∧ z^3-j*z-k = x^4+y^4 := by
      by_cases hy : y = 0
      · have hx : x ≠ 0 := by intro hx; simp [hx,hy] at h0
        exact ⟨y,x,hx,he.trans (add_comm _ _)⟩
      · exact ⟨x,y,hy,he⟩
    obtain ⟨d,hd,hs,hp,ho,hev,a,b,c,w,hc,hw,hac,hb,hw2,ht⟩ := first_point x y hy
    rw [← he] at ht
    obtain ⟨l,m,n,hn,hm,hln,hm2,hr⟩ :=
      second_point (w:=w) (t:=y/c) ht (by positivity) rfl
    exact ⟨d,hd,hs,hp,ho,hev,a,b,c,l,m,n,w,hc,hn,hw,hm,hac,hln,hb,hm2,hw2,hr⟩
  · rintro ⟨d,hd,_,_,_,_,a,b,c,l,m,n,w,hc,hn,hw,hm,_,_,hb,hm2,hw2,r,hr⟩
    apply reconstruct (a:=a) (b:=b) (c:=c) (l:=l) (m:=m) (n:=n)
      (w:=w) (r:=r) (d:=d)
    · exact_mod_cast hc
    · exact_mod_cast hn
    · exact_mod_cast hw
    · exact_mod_cast hm
    · exact_mod_cast hd
    · exact_mod_cast hb
    · exact_mod_cast hm2
    · exact_mod_cast hw2
    · exact_mod_cast (show r^2 = m*n*w by rw [pow_two,hr])

theorem first_iff :
    (∃ x y z : ℚ, z^3-1 = x^4+y^4 ∧ x^4+y^4 ≠ 0) ↔ H1 := by
  simpa only [H1, Int.cast_zero, Int.cast_one, zero_mul, sub_zero, one_mul] using
    matching_iff 0 1

theorem second_iff :
    (∃ x y z : ℚ, z^3-z = x^4+y^4 ∧ x^4+y^4 ≠ 0) ↔ H2 := by
  simpa only [H2, Int.cast_zero, Int.cast_one, zero_mul, sub_zero, one_mul] using
    matching_iff 1 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_450483.main :=
  fun h₁ h₂ => ⟨first_iff.mpr h₁, second_iff.mpr h₂⟩

end OMA.R_mo_450483_R2
