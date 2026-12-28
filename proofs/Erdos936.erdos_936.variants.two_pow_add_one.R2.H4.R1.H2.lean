import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H4_R1
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Pell
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-
A bound on the squarefree part in H2 of the reduction by Alewawa.
https://lefttosolve.com/r/12447

The largest prime of d cannot exceed C, by an alternating-sum
Jacobi symbol descent. For each of the finitely many remaining d,
there is at most one positive exponent by the negative Pell equation.
-/
namespace PowerPellBound

/- For odd i use the alternating sum Qᵢ = (X^i + 1)/(X + 1).
   Keeping it in quotient form makes the identities independent of subtraction. -/
private def Q (X i : ℕ) := (X^i + 1) / (X+1)

private theorem factor (X : ℕ) {i : ℕ} (hi : Odd i) :
    (X+1) * Q X i = X^i + 1 := by
  unfold Q
  exact Nat.mul_div_cancel' (by simpa only [one_pow] using hi.nat_add_dvd_pow_add_pow X 1)

private theorem qpos (X : ℕ) {i : ℕ} (hi : Odd i) : 0 < Q X i := by
  by_contra! h
  have e := factor X hi
  rw [show Q X i = 0 by omega, mul_zero] at e
  omega

private theorem qone (X : ℕ) : Q X 1 = 1 := by
  simp only [Q,pow_one,Nat.div_self (Nat.succ_pos X)]

private theorem modQ (X : ℕ) {i : ℕ} (hi : Odd i) :
    Nat.ModEq (X+1) (Q X i) i := by
  have sq : Nat.ModEq (X+1) (X ^ 2) 1 := by
    change X ^ 2 % (X+1) = 1 % (X+1)
    calc
      _ = (X ^ 2 + (X+1)) % (X+1) := by simp
      _ = (1 + X * (X+1)) % (X+1) := by congr 1; ring
      _ = _ := by simp
  have step (n : ℕ) (hn : Odd n) :
      Q X (n+2) + (X+1) = X^2 * Q X n + 2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < X+1 by omega)
    rw [Nat.mul_add, factor X (hn.add_even (by decide : Even 2)),
        Nat.mul_add (X+1) (X^2 * Q X n) 2, mul_left_comm (X+1) (X^2), factor X hn]
    ring
  rcases hi with ⟨n,rfl⟩
  induction n with
  | zero => simpa only [mul_zero, zero_add, qone] using Nat.ModEq.refl (n := X+1) 1
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+2 by omega]
    have hm : Nat.ModEq (X+1) (X^2 * Q X (2*n+1) + 2) (1*(2*n+1)+2) :=
      (sq.mul ih).add_right 2
    rw [← step _ ⟨n,rfl⟩,one_mul] at hm
    simpa only [Nat.ModEq,Nat.add_mod_right] using hm

private theorem qfour {X i : ℕ} (hx : 4 ∣ X) (hi : Odd i) : Q X i % 4 = 1 := by
  have h := congrArg (· % 4) (factor X hi)
  have e : X % 4 = 0 := Nat.mod_eq_zero_of_dvd hx
  have v : X ^ i % 4 = 0 := Nat.mod_eq_zero_of_dvd (hx.trans (dvd_pow_self X hi.pos.ne'))
  rw [Nat.mul_mod, Nat.add_mod X 1, e, Nat.add_mod (X^i) 1, v] at h
  simpa using h

private theorem qcop (X : ℕ) {i : ℕ} (hi : Odd i) : Nat.Coprime X (Q X i) := by
  have h : Nat.Coprime (X^i) (X^i+1) := by simp
  exact (h.of_dvd_left (dvd_pow_self X hi.pos.ne')).of_dvd_right
    ⟨X+1, by rw [mul_comm,factor X hi]⟩

private theorem qadd (X : ℕ) {i j : ℕ} (hi : Odd i) (hj : Odd j) :
    Nat.ModEq (Q X j) (Q X (i + (j+j))) (Q X i) := by
  have h : Q X (i+(j+j)) + X^i * Q X j = Q X i + X^(i+j) * Q X j := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos X)
    rw [Nat.mul_add, Nat.mul_add (X+1) (Q X i),
      factor X (hi.add_even (show Even (j+j) from ⟨j,rfl⟩)), factor X hi,
      mul_left_comm (X+1) (X^i), mul_left_comm (X+1) (X^(i+j)), factor X hj]
    simp only [pow_add]
    ring
  have w := congrArg (· % Q X j) h
  simpa [Nat.ModEq] using w

private theorem qreflect (X : ℕ) {i j k : ℕ} (hi : Odd i) (hj : Odd j)
    (hk : Odd k) (h : i+k = j+j) :
    Nat.ModEq (Q X j) (Q X i) (X^i * Q X k) := by
  have eq : Q X i + X^j * Q X j = X^i * Q X k + Q X j := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos X)
    rw [Nat.mul_add, Nat.mul_add (X+1) (X^i * Q X k), factor X hi,
      mul_left_comm (X+1) (X^j), mul_left_comm (X+1) (X^i), factor X hj, factor X hk]
    have e : X^i * X^k = X^j * X^j := by rw [← pow_add, ← pow_add,h]
    rw [Nat.mul_add, Nat.mul_add (X^i), e]
    ring
  have w := congrArg (· % Q X j) eq
  simpa [Nat.ModEq] using w

private def J (a b : ℕ) : ℤ := jacobiSym a b

private theorem jcongr {a b n : ℕ} (h : Nat.ModEq n a b) : J a n = J b n := by
  apply jacobiSym.mod_left'
  change a % n = b % n at h
  exact_mod_cast h

private theorem jmul (a b n : ℕ) : J (a*b) n = J a n * J b n := by
  simp only [J, Nat.cast_mul, jacobiSym.mul_left]

private theorem flip {a b : ℕ} (h : a % 4 = 1) (hb : Odd b) : J a b = J b a :=
  jacobiSym.quadratic_reciprocity_one_mod_four h hb

private theorem jpow {X i j : ℕ} (hs : IsSquare X) (hj : Odd j) :
    J (X^i) (Q X j) = 1 := by
  obtain ⟨a,ha⟩ := hs
  have h : Nat.Coprime a (Q X j) := (qcop X hj).of_dvd_left ⟨a,ha⟩
  have e : (X^i : ℕ) = (a^i)^2 := by rw [ha,mul_pow,pow_two]
  unfold J
  rw [e, Nat.cast_pow]
  apply jacobiSym.sq_one'
  simpa [Int.gcd] using (h.pow_left i).gcd_eq_one



-- Euclidean descent with even multiples. Reflection costs a square factor.
private theorem reduceJ {X i j : ℕ} (hs : IsSquare X)
    (hi : Odd i) (hj : Odd j) (hc : Nat.Coprime i j) (hji : j ≤ i)
    (ih : ∀ a b, a+b < i+j → Odd a → Odd b → Nat.Coprime a b →
      J (Q X a) (Q X b) = 1) : J (Q X i) (Q X j) = 1 := by
  have hi' := Nat.odd_iff.mp hi
  have hj' := Nat.odd_iff.mp hj
  by_cases eq : i = j
  · have h1 : i = 1 := hc.eq_one_of_dvd (by rw [eq])
    subst j
    rw [h1,qone]
    simp [J]
  by_cases hle : j+j ≤ i
  · let a := i-(j+j)
    have e : i = a + (j+j) := by dsimp [a]; omega
    have ha : Odd a := Nat.odd_iff.mpr (by omega)
    have g : Nat.Coprime a j :=
      (Nat.coprime_add_mul_right_left a j 2).mp (by rw [two_mul, ← e]; exact hc)
    rw [show Q X i = Q X (a+(j+j)) by rw [← e], jcongr (qadd X ha hj)]
    exact ih a j (by omega) ha hj g
  · let a := j+j-i
    have e : i+a = j+j := by dsimp [a]; omega
    have ha : Odd a := Nat.odd_iff.mpr (by omega)
    have g : Nat.Coprime a j := by
      have d1 := Nat.gcd_dvd_left a j
      have d2 := Nat.gcd_dvd_right a j
      have d : a.gcd j ∣ i := (Nat.dvd_add_iff_left d1).mpr (e ▸ dvd_add d2 d2)
      exact Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd d d2)
    rw [jcongr (qreflect X hi hj ha e), jmul, jpow hs hj, one_mul]
    exact ih a j (by omega) ha hj g

private theorem pairJ {X : ℕ} (hx : 4 ∣ X) (hs : IsSquare X) :
    ∀ i j : ℕ, Odd i → Odd j → Nat.Coprime i j → J (Q X i) (Q X j) = 1 := by
  suffices h : ∀ n i j : ℕ, i+j = n → Odd i → Odd j → Nat.Coprime i j →
      J (Q X i) (Q X j) = 1 from fun i j => h (i+j) i j rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i j h hi hj hc
    rcases le_total j i with le | le
    · exact reduceJ hs hi hj hc le (fun a b lt => ih (a+b) (by omega) a b rfl)
    · have hj0 : Odd (Q X j) := Nat.odd_iff.mpr (by have := qfour hx hj; omega)
      rw [flip (qfour hx hi) hj0]
      exact reduceJ hs hj hi hc.symm le (fun a b lt => ih (a+b) (by omega) a b rfl)

private theorem oddTest {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    ∃ j : ℕ, Odd j ∧ Nat.Coprime p j ∧ J j p = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
    rw [ZMod.ringChar_zmod_n]
    have := Nat.odd_iff.mp ho
    omega)
  obtain ⟨j,hj,e⟩ : ∃ j : ℕ, Odd j ∧ (j : ZMod p) = a := by
    by_cases h : Odd a.val
    · exact ⟨a.val,h,ZMod.natCast_zmod_val a⟩
    · have := Nat.odd_iff.mp ho
      rw [Nat.odd_iff] at h
      exact ⟨a.val+p, Nat.odd_iff.mpr (by omega), by simp⟩
  have g : Nat.Coprime p j := hp.coprime_iff_not_dvd.mpr (by
    intro h
    apply ha
    rw [← e, (ZMod.natCast_eq_zero_iff _ _).mpr h]
    exact ⟨0,by simp⟩)
  refine ⟨j,hj,g,ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr ?_⟩
  simpa only [Int.cast_natCast,e] using ha

private theorem not_p_times_square {p X : ℕ} (hp : p.Prime) (ho : Odd p)
    (hx : 4 ∣ X) (hs : IsSquare X) (hd : p ∣ X+1) (g : ℕ) :
    g^2 ≠ Q X p * p := by
  obtain ⟨j,hj,hpj,hneg⟩ := oddTest hp ho
  have hm : J p (Q X j) = -1 := by
    rw [← flip (qfour hx hj) ho, jcongr ((modQ X hj).of_dvd hd), hneg]
  intro he
  have bad := congrArg (fun n => J n (Q X j)) he
  change J (g^2) (Q X j) = J (Q X p * p) (Q X j) at bad
  rw [jmul, pairJ hx hs p j ho hj hpj, hm, one_mul, pow_two, jmul] at bad
  have hn := mul_self_nonneg (J g (Q X j))
  omega



private theorem gcd_sq (a b : ℕ) (hb : 0 < b) :
    (a.gcd b)^2 = (a^2).gcd (b^2) := by
  have h := Nat.gcd_pos_of_pos_right a hb
  have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have h2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hc := Nat.coprime_div_gcd_div_gcd h
  let A := a / a.gcd b
  let B := b / a.gcd b
  have h3 : (A^2).gcd (B^2) = 1 := ((hc.pow_left 2).pow_right 2).gcd_eq_one
  calc
    _ = ((a.gcd b * A)^2).gcd ((a.gcd b * B)^2) := by
      rw [mul_pow,mul_pow,Nat.gcd_mul_left,h3,mul_one]
    _ = _ := by unfold A B; rw [h1,h2]

private theorem not_square {p X : ℕ} (hp : p.Prime) (ho : Odd p)
    (hd : p ∣ X+1) (g : ℕ) : g^2 ≠ Q X p := by
  let : Fact p.Prime := ⟨hp⟩
  intro e
  have hnd : ¬ p ∣ X := by
    intro h
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hd)
  have h := padicValNat.pow_add_pow ho hd hnd ho
  rw [one_pow, ← factor X ho, padicValNat.mul (Nat.succ_ne_zero _) (qpos X ho).ne',
      padicValNat.self hp.one_lt, ← e] at h
  have hg : g ≠ 0 := by
    intro hz
    have h0 := qpos X ho
    rw [← e, hz] at h0
    simp at h0
  have h1 : padicValNat p (g^2) = 1 := Nat.add_left_cancel h
  rw [pow_two,padicValNat.mul hg hg] at h1
  omega

-- If the largest prime in the squarefree part divides the exponent, it also
-- divides X+1. Every other prime in that part divides X+1 for the same reason.
private theorem factor_prime {X p r : ℕ} (hr : r.Prime) (hp : p.Prime)
    (ho : Odd p) (hle : r ≤ p) (hd : r ∣ X^p+1) : r ∣ X+1 := by
  let : Fact r.Prime := ⟨hr⟩
  have hx : (X : ZMod r)^p + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hz : (-(X : ZMod r)) ^ p = 1 := by
    rw [ho.neg_pow]
    linear_combination -hx
  have h0 : -(X : ZMod r) ≠ 0 := by
    intro e
    rw [e,zero_pow hp.pos.ne'] at hz
    exact zero_ne_one hz
  have he : -(X : ZMod r) = 1 := by
    apply orderOf_eq_one_iff.mp
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hz) with e|e
    · exact e
    · have d := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0)
      rw [e] at d
      have hlt := hr.one_lt
      have := Nat.le_of_dvd (by omega : 0 < r-1) d
      omega
  apply (ZMod.natCast_eq_zero_iff _ r).mp
  rw [Nat.cast_add,Nat.cast_one, ← he,add_neg_cancel]

-- Isolate Qₚ in the product y². Its overlap with L divides p. If this
-- overlap is 1 we contradict lifting the exponent, and if it is p we
-- contradict the Jacobi symbol at a suitably chosen odd index.
private theorem impossible {X p d y : ℕ} (hx : 4 ∣ X) (hs : IsSquare X)
    (hp : p.Prime) (ho : Odd p) (hd : Squarefree d) (hdp : p ∣ d)
    (maximal : ∀ r : ℕ, r.Prime → r ∣ d → r ≤ p)
    (eq : X^p + 1 = d*y^2) : False := by
  have del : d ∣ X+1 := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd]
    apply (Nat.prod_primeFactors_dvd_iff (Nat.succ_ne_zero _)).mpr
    intro r hr
    obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp hr
    exact Nat.mem_primeFactors.mpr ⟨prime, factor_prime prime hp ho (maximal r prime dvd)
      (dvd.trans ⟨y^2,eq⟩), Nat.succ_ne_zero _⟩
  have hp1 := hdp.trans del
  obtain ⟨L,hL⟩ := del
  have he : L * Q X p = y^2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd.ne_zero)
    rw [← mul_assoc,← hL,factor X ho,eq]
  have dvd : L.gcd (Q X p) ∣ p := by
    have dm : L.gcd (Q X p) ∣ X+1 := (Nat.gcd_dvd_left L _).trans
      ⟨d,by rw [mul_comm,hL]⟩
    have h := (modQ X ho).of_dvd dm
    apply Nat.dvd_of_mod_eq_zero
    change Q X p % L.gcd (Q X p) = p % L.gcd (Q X p) at h
    exact h.symm.trans (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right L (Q X p)))
  have sq : (y.gcd (Q X p))^2 = Q X p * L.gcd (Q X p) := by
    rw [gcd_sq y (Q X p) (qpos X ho), ← he, pow_two (Q X p), Nat.gcd_mul_right, mul_comm]
  rcases (Nat.dvd_prime hp).mp dvd with h | h
  · rw [h,mul_one] at sq
    exact not_square hp ho hp1 _ sq
  · rw [h] at sq
    exact not_p_times_square hp ho hx hs hp1 _ sq



private theorem bounded {C m d y : ℕ} (hc : 0 < C) (hm : 0 < m)
    (hd : Squarefree d) (div : d ∣ C * (8 * m))
    (eq : (2 ^ (4*m))^2 + 1 = d*y^2) : d ≤ C.factorial := by
  suffices h : ∀ r ∈ d.primeFactors, r ≤ C by
    apply Nat.le_of_dvd (Nat.factorial_pos C)
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd]
    apply (Nat.prod_primeFactors_dvd_iff (Nat.factorial_pos C).ne').mpr
    intro r hr
    have pr := Nat.prime_of_mem_primeFactors hr
    exact Nat.mem_primeFactors.mpr
      ⟨pr, Nat.dvd_factorial pr.pos (h r hr), (Nat.factorial_pos C).ne'⟩
  intro r hr
  by_contra! lt
  obtain ⟨p,mem,top⟩ := Finset.exists_max_image d.primeFactors id ⟨r,hr⟩
  have mx : ∀ q : ℕ, q.Prime → q ∣ d → q ≤ p :=
    fun q prime dvd => top q (Nat.mem_primeFactors.mpr ⟨prime,dvd,hd.ne_zero⟩)
  have hcp : C < p := lt.trans_le (top r hr)
  obtain ⟨hp,pd,_⟩ := Nat.mem_primeFactors.mp mem
  have htwo : 2 ∣ 2 ^ (4*m) := dvd_pow_self _ (by omega)
  have ne : p ≠ 2 := by
    intro he
    have h0 : 2 ∣ (2^(4*m))^2 := htwo.trans (dvd_pow_self _ (by decide : 2 ≠ 0))
    rw [he] at pd
    have h1 : 2 ∣ (2^(4*m))^2+1 := pd.trans ⟨y^2,eq⟩
    omega
  have hpo := hp.odd_of_ne_two ne
  have pm : p ∣ m := by
    rcases hp.dvd_mul.mp (pd.trans div) with a | b
    · exact absurd (Nat.le_of_dvd hc a) (Nat.not_le.mpr hcp)
    rcases hp.dvd_mul.mp b with e | h
    · have : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2^3 by exact e)
      exact absurd (((Nat.dvd_prime Nat.prime_two).mp this).resolve_left hp.ne_one) ne
    · exact h
  obtain ⟨n,rfl⟩ := pm
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hm; omega)
  let A : ℕ := 2^(4*n)
  have evenA : 2 ∣ A := dvd_pow_self _ (by omega)
  have h4 : 4 ∣ A^2 := pow_dvd_pow_of_dvd evenA 2
  have e : (A^2)^p + 1 = d*y^2 := by
    unfold A
    rw [← pow_mul, ← pow_mul, show 4*n*(2*p) = 4*(p*n)*2 by ring,pow_mul 2 (4*(p*n)) 2]
    exact eq
  exact impossible h4 ⟨A,pow_two A⟩ hp hpo hd pd mx e



/- The finite set of possible d is enough. For fixed d the negative
   Pell equation has at most one solution whose x is a positive
   power of 2. Squaring gives an odd power of a fundamental unit and
   hence fixes the exact power of 2 in its second coordinate. -/
open Pell Pell.Solution₁

private theorem gap {x : ℤ} (hx : 0 < x) (t : ℤ) : t^2 ≠ x^2+1 := by
  intro h
  rcases le_or_gt |t| x with e | e
  · have h0 := mul_nonneg (sub_nonneg.mpr e) (add_nonneg hx.le (abs_nonneg t))
    nlinarith [sq_abs t]
  · have ge : x+1 ≤ |t| := by omega
    have h0 := mul_nonneg (sub_nonneg.mpr ge)
      (add_nonneg (show 0 ≤ x+1 by omega) (abs_nonneg t))
    nlinarith [sq_abs t]

private theorem odd_y {d : ℤ} (u : Solution₁ d) (n : ℕ) :
    ∃ b : ℤ, Odd b ∧ (u^(2*n+1)).y = u.y*b := by
  induction n with
  | zero => exact ⟨1,⟨0,by decide⟩,by simp⟩
  | succ n ih =>
    obtain ⟨b,hb,e⟩ := ih
    let B := u.x*u.x + d*(u.y*u.y)
    have hB : Odd B := by
      refine ⟨d*u.y*u.y, ?_⟩
      unfold B
      linear_combination u.prop
    let v := u^(2*n+1)
    refine ⟨2*(v.x*u.x)+b*B, ?_, ?_⟩
    · obtain ⟨z,hz⟩ := hb.mul hB
      exact ⟨v.x*u.x+z,by rw [hz];ring⟩
    · rw [show 2*(n+1)+1 = 2*n+1+2 by omega,pow_add,pow_two,y_mul,y_mul,x_mul,e]
      unfold v B
      ring

private theorem unit_y {d x y : ℤ} (hx : 0 < x) (hy : 0 ≤ y)
    (he : x^2+1 = d*y^2) {u : Solution₁ d} (hu : IsFundamental u) :
    ∃ b : ℤ, Odd b ∧ 2*x*y = u.y*b := by
  have norm : (2*x^2+1)^2 - d*(2*x*y)^2 = 1 := by
    linear_combination 4*x^2*he
  let w := Solution₁.mk (2*x^2+1) (2*x*y) norm
  obtain ⟨k,hk⟩ := hu.eq_pow_of_nonneg (a := w)
    (show (0:ℤ) < 2*x^2+1 by nlinarith [sq_nonneg x])
    (show (0:ℤ) ≤ 2*x*y by exact mul_nonneg (by omega) hy)
  have ho : Odd k := by
    by_contra h
    obtain ⟨n,hkn⟩ : ∃ n : ℕ, k = 2*n := by
      rw [Nat.odd_iff] at h
      exact ⟨k/2,by omega⟩
    have heq : 2*x^2+1 = (u^k).x := congrArg Solution₁.x hk
    rw [hkn, two_mul n, pow_add, x_mul] at heq
    apply gap hx (u^n).x
    have hu' := (u^n).prop
    nlinarith
  obtain ⟨n,rfl⟩ := ho
  obtain ⟨b,hb,e⟩ := odd_y u n
  exact ⟨b,hb,(congrArg Solution₁.y hk).trans e⟩

private theorem odd_rhs {d x y : ℤ} (hx : 2 ∣ x) (he : x^2+1 = d*y^2) :
    Odd y := by
  have hd : 2 ∣ x^2 := hx.trans (dvd_pow_self _ (by decide : 2 ≠ 0))
  have hn : ¬ 2 ∣ y := by
    intro h
    have h' : 2 ∣ d*y^2 :=
      (h.trans (dvd_pow_self _ (by decide : 2 ≠ 0))).trans (dvd_mul_left _ d)
    omega
  exact ⟨y/2,by omega⟩

private theorem unique {d a b y z : ℕ} (ha : 0 < a) (hab : a < b)
    (ea : (2 ^ a)^2 + 1 = d*y^2) (eb : (2 ^ b)^2 + 1 = d*z^2) : False := by
  have ha' : ((2:ℤ)^a)^2+1 = (d:ℤ)*y^2 := by exact_mod_cast ea
  have hb' : ((2:ℤ)^b)^2+1 = (d:ℤ)*z^2 := by exact_mod_cast eb
  have pos : 0 < (2:ℤ)^a := pow_pos (by decide) a
  have pd : 0 < (d:ℤ) := by
    by_contra! h
    have f := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (y:ℤ))
    nlinarith [sq_nonneg ((2:ℤ)^a)]
  have ns : ¬ IsSquare (d:ℤ) := by
    rintro ⟨v,hv⟩
    apply gap pos (v*y)
    rw [ha', hv]
    ring
  obtain ⟨u,hu⟩ := IsFundamental.exists_of_not_isSquare pd ns
  obtain ⟨s,hs,es⟩ := unit_y pos (Int.natCast_nonneg y) ha' hu
  obtain ⟨t,ht,et⟩ := unit_y (pow_pos (by decide) b) (Int.natCast_nonneg z) hb' hu
  have e : (y:ℤ)*t = 2^(b-a)*z*s := by
    have prod : 0 < 2*(2:ℤ)^a := by omega
    apply mul_left_cancel₀ prod.ne'
    calc
      2*2^a*((y:ℤ)*t) = 2*2^a*y*t := by ring
      _ = u.y*t*s := by rw [es]; ring
      _ = 2*2^b*z*s := by rw [et]
      _ = 2*2^a*(2^(b-a)*z*s) := by
        have f : (2:ℤ)^b = 2^a*2^(b-a) := by rw [← pow_add, Nat.add_sub_of_le hab.le]
        rw [f]
        ring
  have hodd : Odd ((y:ℤ)*t) := (odd_rhs (dvd_pow_self _ ha.ne') ha').mul ht
  have hd : (2:ℤ) ∣ (y:ℤ)*t := by
    rw [e]
    exact ((dvd_pow_self (2:ℤ) (by omega : b-a ≠ 0)).trans (dvd_mul_right _ (z:ℤ))).trans
      (dvd_mul_right _ s)
  obtain ⟨w,hw⟩ := hodd
  omega

private theorem eventually (d : ℕ) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ y : ℕ, (2^(4*m))^2 + 1 ≠ d*y^2 := by
  by_cases h : ∃ n : ℕ, 0 < n ∧ ∃ z : ℕ, (2^(4*n))^2+1 = d*z^2
  · obtain ⟨n,hn,z,eq⟩ := h
    exact ⟨n+1,fun m hm y pe => unique (by omega : 0 < 4*n) (by omega : 4*n < 4*m) eq pe⟩
  · exact ⟨1,fun m hm y e => h ⟨m,hm,y,e⟩⟩

private theorem finish (C : ℕ) (hc : 0 < C) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ d y : ℕ,
      Squarefree d → d ∣ C * (8*m) → (2^(4*m))^2+1 ≠ d*y^2 := by
  let b := fun d => Classical.choose (eventually d)
  have hb := fun d => Classical.choose_spec (eventually d)
  let N := (Finset.range (C.factorial + 1)).sup b
  refine ⟨N+1, ?_⟩
  intro m hm d y hd div e
  have bd := bounded hc (by omega : 0 < m) hd div e
  have hb' : b d ≤ N := Finset.le_sup (f := b) (Finset.mem_range.mpr (Nat.lt_succ_of_le bd))
  exact hb d m (hb'.trans ((Nat.le_succ N).trans hm)) y e


end PowerPellBound

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H4_R1.H2 := by
  unfold OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H4_R1.H2
  exact PowerPellBound.finish
