import OMAReductions.R_OeisA115257_conjecture_R1_H2_R3_H3_R1
import Mathlib

-- Reduction OeisA115257.conjecture.R1.H2.R3.H3.R1.H2.R1 of step OeisA115257.conjecture.R1.H2.R3.H3.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_OeisA115257_conjecture_R1_H2_R3_H3_R1_H2_R1

open Polynomial OeisA115257 Finset OMA.R_OeisA115257_conjecture_R1
open OMA.R_OeisA115257_conjecture_R1_H2_R3_H3_R1
open scoped Classical

-- Source: https://oeis.org/A115257 (Zhi-Wei Sun)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/17075
-- Credit: @LDJAI for A115257Lift, BinomialPowerTwo, A115257Power and A115257Valuation.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386889
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387131
-- Credit: @dchaplinsky for the Catalan congruences and the two-bit argument for P.
-- Here the coefficient at N-1 has valuation only j. Isolate that term
-- and show that the two adjacent coefficient corrections cancel mod 8N.
-- For dyadic offsets, degree s/2 is excluded at coefficient s/2-1.

private lemma pattern_shift (r k : ℕ) (hk : k < 2^r) :
    (Nat.digits 2 (2^r+k)).sum = (Nat.digits 2 k).sum + 1 := by
  have hd (x : ℕ) :
      (Nat.digits 2 x).sum = x % 2 + (Nat.digits 2 (x/2)).sum := by
    by_cases hz : x = 0
    · simp [hz]
    rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hz), List.sum_cons]
  induction r generalizing k with
  | zero =>
    have : k = 0 := by simp at hk; omega
    rw [this, add_zero, (A115257Valuation.digit_sum_eq_one_iff _).mpr ⟨0,rfl⟩]
    simp
  | succ r ih =>
    rw [pow_succ] at hk ⊢
    have h := ih (k/2) (by omega)
    rw [hd (2^r*2+k), hd k, show (2^r*2+k)/2 = 2^r+k/2 by omega, h]
    omega


open A115257Valuation A115257Power in
private lemma catalan_bulk (r h k : ℕ) (hr : 3 ≤ r) (eh : h = 2^r)
    (lo : 2 ≤ k) (hi : k < h) :
    16 ∣ (h+k).centralBinom^2 / (h+k+1) := by
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (aN_pos true (h+k)).ne' (k:=4)).mpr
  rw [aN_val]
  simp only [↓reduceIte]
  by_cases hv : (h+k+1).factorization 2 ≤ r
  · have hd : 2^((h+k+1).factorization 2) ∣ h := by
      exact dvd_trans (pow_dvd_pow 2 hv) (dvd_of_eq eh.symm)
    have hd' : 2^((h+k+1).factorization 2) ∣ h+k+1 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : h+k+1 ≠ 0)).mpr le_rfl
    rw [add_assoc] at hd'
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : k+1 ≠ 0)).mp
      ((Nat.dvd_add_right hd).mp hd')
    have hs : (h+k).centralBinom.factorization 2 = k.centralBinom.factorization 2 + 1 := by
      rw [central_val, central_val, eh, pattern_shift r k (by omega)]
    have hk := (Nat.prime_two.pow_dvd_iff_le_factorization
      (aN_pos true k).ne' (k:=2)).mp (aN_four_dvd_Q k lo)
    rw [aN_val] at hk
    simp only [↓reduceIte] at hk
    omega
  · have hle := (Nat.factorization_le_iff_dvd (by omega : h+k+1 ≠ 0)
      (Nat.centralBinom_ne_zero (h+k))).mpr (Nat.succ_dvd_centralBinom (h+k)) 2
    omega


open A115257Valuation A115257Power in
private lemma qres_val (k : ℕ) :
    (k.centralBinom^2 / (k+1)).factorization 2 =
      2 * (Nat.digits 2 k).sum - (k+1).factorization 2 := by
  simpa only [↓reduceIte, central_val] using aN_val true k

open A115257Valuation A115257Power in
private lemma qres_odd (m : ℕ) :
    ((2*m+1).centralBinom^2 / (2*m+1+1)).factorization 2 =
      (m.centralBinom^2 / (m+1)).factorization 2 + 1 := by
  have den : (2*m+1+1).factorization 2 = 1 + (m+1).factorization 2 := by
    rw [show 2*m+1+1 = 2*(m+1) by omega, Nat.factorization_mul (by decide)
      (by omega : m+1 ≠ 0), Finsupp.add_apply, Nat.prime_two.factorization_self]
  have hle := (Nat.factorization_le_iff_dvd (by omega : m+1 ≠ 0)
    (Nat.centralBinom_ne_zero m)).mpr (Nat.succ_dvd_centralBinom m) 2
  rw [central_val] at hle
  rw [qres_val, qres_val, den, Nat.digits_def' (by decide) (by omega : 0 < 2*m+1),
      List.sum_cons, show (2*m+1)/2 = m by omega]
  omega


-- Odd squares are one modulo eight. Keep the valuation in the exponent
-- so the same estimate works for every possible denominator.
private lemma sh109_square (x b : ℕ) (nx : x ≠ 0) (v : x.factorization 2 = b) :
    (2:ℤ)^(2*b+3) ∣ (x:ℤ)^2 - (2:ℤ)^(2*b) := by
  have div := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=b) nx).mpr v.ge
  obtain ⟨a,ha⟩ := div
  have odd : ¬2 ∣ a := by
    intro he
    have d : 2^(b+1) ∣ x := by rw [ha,pow_succ]; exact mul_dvd_mul dvd_rfl he
    have := (Nat.prime_two.pow_dvd_iff_le_factorization nx).mp d
    omega
  have o : (8:ℤ) ∣ (a:ℤ)^2-1 := by
    let j := (a:ℤ)/2
    have e : (a:ℤ)=2*j+1 := by dsimp [j];omega
    have t : (2:ℤ) ∣ j*(j+1) := by
      rcases (show (2:ℤ) ∣ j ∨ 2 ∣ j+1 by omega) with z|z
      · exact dvd_mul_of_dvd_left z _
      · exact dvd_mul_of_dvd_right z _
    rw [e,show (2*j+1)^2-1 = 4*(j*(j+1)) by ring]
    exact mul_dvd_mul (dvd_refl (4:ℤ)) t
  rw [ha,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,← pow_mul,
    mul_comm b 2,pow_add,← mul_sub_one]
  exact mul_dvd_mul dvd_rfl o

private lemma sh109_cancel (b k w : ℕ) (v : (k+1).factorization 2 ≤ b) (x : ℤ)
    (div : (2:ℤ)^(b+w) ∣ x*((k+1:ℕ):ℤ)) : (2:ℤ)^w ∣ x := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast] at div
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow]
  by_cases z : x.natAbs = 0
  · rw [z]; exact dvd_zero _
  change 2^(b+w) ∣ x.natAbs*(k+1) at div
  change 2^w ∣ x.natAbs
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero z (Nat.succ_ne_zero k)),
      Nat.factorization_mul z (Nat.succ_ne_zero k),Finsupp.add_apply] at div
  change k.succ.factorization 2 ≤ b at v
  exact (Nat.prime_two.pow_dvd_iff_le_factorization z).mpr (by omega)

open A115257Power A115257Valuation in
private lemma sh109_shift (r k w : ℕ) (hk : k < 2^r) (hw : w ≤ r)
    (bound : w ≤ (Nat.digits 2 k).sum+5) :
    (2:ℤ)^w ∣ ((((2^r+k).centralBinom^2 / (2^r+k+1) : ℕ) : ℤ)) -
      4*(((k.centralBinom^2 / (k+1) : ℕ) : ℤ)) := by
  let b := (Nat.digits 2 k).sum
  let n := 2^r+k
  let A (j : ℕ) := ((j.centralBinom^2 / (j+1) : ℕ) : ℤ)
  have prod (j : ℕ) : A j * ((j+1:ℕ):ℤ) = (j.centralBinom:ℤ)^2 := by
    dsimp only [A]
    rw [← Nat.cast_mul,Nat.div_mul_cancel (div_dvd_sq j),Nat.cast_pow]
  have v : k.centralBinom.factorization 2 = b := central_val k
  have v' : n.centralBinom.factorization 2 = b+1 :=
    (central_val n).trans (pattern_shift r k hk)
  have vd := (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero k) (Nat.centralBinom_ne_zero k)).mpr
    (Nat.succ_dvd_centralBinom k) 2
  rw [v] at vd
  have dv : (2:ℤ)^b ∣ A n := by
    have cm : n.centralBinom ∣ n.centralBinom^2 / (n+1) := by
      refine ⟨n.centralBinom / (n+1), ?_⟩
      rw [pow_two,Nat.mul_div_assoc _ (Nat.succ_dvd_centralBinom n)]
    have cb : 2^b ∣ n.centralBinom :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mpr (by omega)
    dsimp only [A]
    exact_mod_cast cb.trans cm
  have low : (2:ℤ)^(b+w) ∣ A n*2^r := by
    rw [pow_add]
    exact mul_dvd_mul dv (pow_dvd_pow _ hw)
  have diff : (2:ℤ)^(b+w) ∣ (n.centralBinom:ℤ)^2 - 4*(k.centralBinom:ℤ)^2 := by
    have a := sh109_square _ _ (Nat.centralBinom_ne_zero n) v'
    have d := sh109_square _ _ (Nat.centralBinom_ne_zero k) v
    rw [show 2*(b+1)+3=2+(2*b+3) by omega,show 2*(b+1)=2+2*b by omega,
      pow_add (2:ℤ) 2, pow_add (2:ℤ) 2,show (2:ℤ)^2=4 by decide] at a
    have e := dvd_sub a (mul_dvd_mul (dvd_refl (4:ℤ)) d)
    rw [show (n.centralBinom:ℤ)^2 - 4*2^(2*b) - 4*((k.centralBinom:ℤ)^2-2^(2*b)) =
        (n.centralBinom:ℤ)^2-4*(k.centralBinom:ℤ)^2 by ring] at e
    rw [show (4:ℤ)=2^2 by decide, ← pow_add] at e
    exact dvd_trans (pow_dvd_pow _ (by dsimp only [b];omega)) e
  apply sh109_cancel b k w vd
  change (2:ℤ)^(b+w) ∣ (A n-4*A k)*((k+1:ℕ):ℤ)
  rw [← prod, ← prod] at diff
  have id : (A n-4*A k)*((k+1:ℕ):ℤ) =
      (A n*((n+1:ℕ):ℤ)-4*(A k*((k+1:ℕ):ℤ)))-A n*2^r := by
    dsimp only [n]
    push_cast
    ring
  rw [id]
  exact dvd_sub diff low

theorem cat_shift (r k : ℕ) (hr : 6 ≤ r) (hk : k < 2^r) (kp : 0 < k) :
    (64:ℤ) ∣ ((((2^r+k).centralBinom^2 / (2^r+k+1) : ℕ) : ℤ)) -
      4*(((k.centralBinom^2 / (k+1) : ℕ) : ℤ)) := by
  exact sh109_shift r k 6 hk hr (by have := A115257Valuation.digit_sum_pos kp;omega)

theorem cat_zero (r : ℕ) (hr : 6 ≤ r) :
    (32:ℤ) ∣ ((((2^r:ℕ).centralBinom^2 / (2^r+1) : ℕ) : ℤ)) - 4 := by
  have h := sh109_shift r 0 5 (by positivity) (by omega) (by omega)
  simpa using h

theorem q_tail_bound (j a d N : ℕ) (eN : N = 2^j) (pos : 4 ≤ d) (bd : d ≤ 2^a)
    (hj : 2*a+4 ≤ j) :
    ∀ k : ℕ, 2 ≤ k → k ≤ N →
      (2:ℤ)^(j+3) ∣ 2^(2*(k-2)/d) * (((N-k).centralBinom^2 / (N-k+1) : ℕ) : ℤ) := by
  have digit (x : ℕ) : (Nat.digits 2 x).sum = x%2 + (Nat.digits 2 (x/2)).sum := by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    rw [Nat.digits_def' (by decide) hx,List.sum_cons]
  have complement (t x y : ℕ) (xy : x + y + 1 = 2^t) :
      (Nat.digits 2 x).sum + (Nat.digits 2 y).sum = t := by
    induction t generalizing x y with
    | zero =>
      rw [pow_zero] at xy
      simp [show x = 0 by omega,show y = 0 by omega]
    | succ t ih =>
      rw [pow_succ] at xy
      have step := ih (x/2) (y/2) (by omega)
      rw [digit x,digit y]
      omega
  intro k hk hk'
  let q := (k-1)/d
  have limit : k-1 < 2^(a+q) := by
    calc
      _ < d*(q+1) := by
        rw [Nat.mul_succ]
        have e : d*q+(k-1)%d = k-1 := Nat.div_add_mod (k-1) d
        have := Nat.mod_lt (k-1) (show 0 < d by omega)
        omega
      _ ≤ 2^a*2^q := Nat.mul_le_mul bd (Nat.lt_two_pow_self (n := q))
      _ = _ := (pow_add _ _ _).symm
  have short := complement (a+q) (k-1) (2^(a+q)-k) (by omega)
  have both := complement j (k-1) (N-k) (by omega)
  have weight : 2*q ≤ 2*(k-2)/d+1 := by
    by_contra! h
    have low := Nat.mul_le_mul_left d (show 2*(k-2)/d+2 ≤ 2*q by omega)
    rw [Nat.mul_add,mul_left_comm d 2 q] at low
    have le : d*q ≤ k-1 := Nat.mul_div_le (k-1) d
    have e := Nat.div_add_mod (2*(k-2)) d
    have rem := Nat.mod_lt (2*(k-2)) (show 0 < d by omega)
    omega
  -- Legendre's formula at successive indices counts the bits lost to the divisor.
  have bits (x : ℕ) :
      (x+1).factorization 2 + (Nat.digits 2 (x+1)).sum = (Nat.digits 2 x).sum + 1 := by
    have f := Nat.sub_one_mul_factorization_factorial (n := x) Nat.prime_two
    have g := Nat.sub_one_mul_factorization_factorial (n := x+1) Nat.prime_two
    rw [Nat.factorial_succ,Nat.factorization_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),
      Finsupp.add_apply] at g
    rw [show (2:ℕ)-1 = 1 by decide,one_mul] at f g
    rw [f] at g
    have h : (x+1).factorization 2 + (x - (Nat.digits 2 x).sum) +
        (Nat.digits 2 (x+1)).sum = x + 1 := by rw [g,Nat.sub_add_cancel (Nat.digit_sum_le 2 _)]
    rw [add_right_comm] at h
    exact Nat.add_right_cancel (h.trans (show x+1 = (Nat.digits 2 x).sum + 1 +
      (x - (Nat.digits 2 x).sum) by rw [add_right_comm,Nat.add_sub_of_le (Nat.digit_sum_le 2 _)]))
  let Q := (N-k).centralBinom^2 / (N-k+1)
  have val : Q.factorization 2 =
      2 * (Nat.digits 2 (N-k)).sum - (N-k+1).factorization 2 := by
    simpa only [↓reduceIte,A115257Valuation.central_val] using
      A115257Power.aN_val true (N-k)
  have budget : j+3 ≤ 2*(k-2)/d + Q.factorization 2 := by
    have short' := complement (a+q) (k-2) (2^(a+q)-(k-1)) (by omega)
    have both' := complement j (k-2) (N-k+1) (by omega)
    have extra := A115257Valuation.digit_sum_pos (show 0 < 2^(a+q)-(k-1) by omega)
    have denom := bits (N-k)
    omega
  have dv : (2:ℕ)^(Q.factorization 2) ∣ Q :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (show Q ≠ 0 from
      (A115257Power.aN_pos true (N-k)).ne')).mpr le_rfl
  refine dvd_trans (pow_dvd_pow (2:ℤ) budget) ?_
  rw [pow_add]
  exact mul_dvd_mul (dvd_refl _) (by exact_mod_cast dv : (2:ℤ)^(Q.factorization 2) ∣ (Q:ℤ))

-- In degree d+k the penultimate coefficient of f supplies one factor
-- of two. Earlier coefficients supply two factors of two.
private lemma pull110_step (d k : ℕ) (pd : 4 ≤ d) (hk : 2 ≤ k) (M : ℤ)
    (f g : ℤ[X]) (hf : f.Monic) (df : f.natDegree = d)
    (even : ∀ i < d, (2:ℤ) ∣ f.coeff i)
    (early : ∀ i : ℕ, i+1 < d → (4:ℤ) ∣ f.coeff i)
    (next : ∀ j, k < j → M ∣ 2^(2*(j-2)/d) * g.coeff j) :
    M ∣ 2^(2*(k-2)/d) * ((f*g).coeff (d+k) - g.coeff k) := by
  have top : f.coeff d = 1 := by rw [← df,hf.coeff_natDegree]
  have pos : 0 < d := by omega
  have mem : (d,k) ∈ Finset.HasAntidiagonal.antidiagonal (d+k) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  rw [coeff_mul,← Finset.sum_erase_add _ _ mem]
  simp only [top,one_mul,add_sub_cancel_right]
  rw [Finset.mul_sum]
  apply Finset.dvd_sum
  rintro ⟨i,j⟩ h
  obtain ⟨hne,eq⟩ := Finset.mem_erase.mp h
  have ij : i+j = d+k := Finset.HasAntidiagonal.mem_antidiagonal.mp eq
  by_cases high : d < i
  · rw [coeff_eq_zero_of_natDegree_lt (show f.natDegree < i by omega),zero_mul,mul_zero]
    exact dvd_zero _
  have lt : i < d := by
    by_contra bad
    exact hne (Prod.ext (by dsimp;omega) (by dsimp;omega))
  have lift (a : ℕ) (size : 2*(j-2)/d ≤ 2*(k-2)/d + a) (ha : (2:ℤ)^a ∣ f.coeff i) :
      M ∣ 2^(2*(k-2)/d) * (f.coeff i * g.coeff j) := by
    obtain ⟨b,hb⟩ := ha
    rw [hb,show (2:ℤ)^(2*(k-2)/d)*(2^a*b*g.coeff j) =
      2^(2*(k-2)/d+a)*g.coeff j*b by rw [pow_add];ring]
    exact dvd_mul_of_dvd_left ((next j (by omega)).trans (mul_dvd_mul
      (pow_dvd_pow _ size) dvd_rfl)) _
  by_cases small : i+1 < d
  · refine lift 2 ?_ (early i small)
    rw [show 2*(k-2)/d+2 = 2*(k-2)/d+1+1 by omega,← Nat.add_div_right _ pos,
      ← Nat.add_div_right _ pos]
    exact Nat.div_le_div_right (by omega)
  · refine lift 1 ?_ (even i lt)
    rw [← Nat.add_div_right _ pos]
    exact Nat.div_le_div_right (by omega)

theorem q_pullback (d N : ℕ) (pd : 4 ≤ d) (M : ℤ) (F f g : ℤ[X]) (hf : f.Monic)
    (df : f.natDegree = d) (even : ∀ i < d, (2:ℤ) ∣ f.coeff i)
    (early : ∀ i : ℕ, i+1 < d → (4:ℤ) ∣ f.coeff i)
    (dg : g.natDegree ≤ N) (prod : F = f*g)
    (tail : ∀ k : ℕ, 2 ≤ k → k ≤ N → M ∣ 2^(2*(k-2)/d) * F.coeff (d+k)) :
    (M ∣ F.coeff (d+1)-g.coeff 1) ∧ (∀ i : ℕ, 1 ≤ i → i ≤ d →
      M ∣ F.coeff i - f.coeff i*g.coeff 0 - f.coeff (i-1)*g.coeff 1) := by
  subst F
  have drop (k : ℕ) (hk : N < k) : M ∣ 2^(2*(k-2)/d) * g.coeff k := by
    rw [coeff_eq_zero_of_natDegree_lt (dg.trans_lt hk),mul_zero]
    exact dvd_zero _
  have run (r k : ℕ) (h : N < r+k) (hk : 2 ≤ k) :
      M ∣ 2^(2*(k-2)/d) * g.coeff k := by
    induction r generalizing k with
    | zero => exact drop k (by omega)
    | succ r ih =>
      by_cases endp : N < k
      · exact drop k endp
      have step := pull110_step d k pd hk M f g hf df even early
        (fun j hj => ih j (by omega) (by omega))
      rw [mul_sub] at step
      exact (dvd_sub_right (tail k hk (by omega))).mp step
  have near (j : ℕ) (hj : 2 ≤ j) (le : j ≤ d+1) : M ∣ 2*g.coeff j := by
    have size : 2*(j-2)/d < 2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr (by omega)
    have pow : (2:ℤ)^(2*(j-2)/d) ∣ 2^1 := pow_dvd_pow _ (by omega)
    rw [pow_one] at pow
    exact (run N j (by omega) hj).trans (mul_dvd_mul pow dvd_rfl)
  have low (i : ℕ) (hi : 1 ≤ i) (le : i ≤ d+1) :
      M ∣ (f*g).coeff i - f.coeff i*g.coeff 0 - f.coeff (i-1)*g.coeff 1 := by
    have mem : (i,0) ∈ Finset.HasAntidiagonal.antidiagonal i :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
    have mem' : (i-1,1) ∈ (Finset.HasAntidiagonal.antidiagonal i).erase (i,0) := by
      exact Finset.mem_erase.mpr ⟨by simp,Finset.HasAntidiagonal.mem_antidiagonal.mpr
        (by dsimp;omega)⟩
    rw [coeff_mul,← Finset.sum_erase_add _ _ mem,← Finset.sum_erase_add _ _ mem']
    simp only [add_sub_cancel_right]
    apply Finset.dvd_sum
    rintro ⟨a,b⟩ h
    obtain ⟨ne1,h'⟩ := Finset.mem_erase.mp h
    obtain ⟨ne0,eq⟩ := Finset.mem_erase.mp h'
    have ab : a+b = i := Finset.HasAntidiagonal.mem_antidiagonal.mp eq
    simp only [ne_eq,Prod.mk.injEq] at ne0 ne1
    have hb : 2 ≤ b := by omega
    obtain ⟨c,hc⟩ := even a (by omega)
    rw [hc,show (2:ℤ)*c*g.coeff b = 2*g.coeff b*c by ring]
    exact dvd_mul_of_dvd_left (near b hb (by omega)) _
  refine ⟨?_,fun i hi le => low i hi (by omega)⟩
  have v := low (d+1) (by omega) le_rfl
  have top : f.coeff d = 1 := by rw [← df,hf.coeff_natDegree]
  simpa only [coeff_eq_zero_of_natDegree_lt (show f.natDegree < d+1 by omega),
    Nat.add_sub_cancel,top,zero_mul,sub_zero,one_mul] using v

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/17075
-- Credit: @LDJAI for A115257Power.div_dvd_sq.
-- Clearing the odd part of the denominator pins down the trace modulo 2*N.
private lemma q110_trace (j d N : ℕ) (eN : N = 2^j) (hj : 6 ≤ j) (size : 16*d+2 < N)
    (α : ℤ) (bound : α.natAbs < 16*d)
    (cong : 8*(N:ℤ) ∣ (((N+1).centralBinom^2 / (N+1+1) : ℕ) : ℤ) -
      α*((N.centralBinom^2 / (N+1) : ℕ) : ℤ)) : False := by
  let A (k : ℕ) := ((k.centralBinom^2 / (k+1) : ℕ) : ℤ)
  change 8*(N:ℤ) ∣ A (N+1) - α*A N at cong
  have prod (k : ℕ) : A k * ((k:ℤ)+1) = (k.centralBinom:ℤ)^2 := by
    dsimp only [A]
    rw [← Nat.cast_one (R:=ℤ),← Nat.cast_add,← Nat.cast_mul,
      Nat.div_mul_cancel (A115257Power.div_dvd_sq k),Nat.cast_pow]
  have next : ((N:ℤ)+1)*((N:ℤ)+2)*A (N+1) = 4*(2*(N:ℤ)+1)^2*A N := by
    have rec' : ((N:ℤ)+1)*((N+1).centralBinom:ℤ) =
        2*(2*(N:ℤ)+1)*(N.centralBinom:ℤ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ N
    have h := prod (N+1)
    rw [Nat.cast_add,Nat.cast_one] at h
    apply mul_left_cancel₀ (by positivity : ((N:ℤ)+1) ≠ 0)
    linear_combination ((N:ℤ)+1)^2 * h + congrArg (fun z : ℤ => z^2) rec' -
      4*(2*(N:ℤ)+1)^2 * prod N
  have d4 : (4:ℤ) ∣ (N:ℤ) := by
    have d : 4 ∣ N := by rw [eN]; exact pow_dvd_pow 2 (show 2 ≤ j by omega)
    exact_mod_cast d
  obtain ⟨l,hl⟩ := d4
  let U := ((N:ℤ)+1)*(2*l+1)
  have twice : 2*U = ((N:ℤ)+1)*((N:ℤ)+2) := by dsimp [U];rw [hl];ring
  have core : U*A (N+1) = 2*(2*(N:ℤ)+1)^2*A N := by
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    rw [← mul_assoc,twice,next]
    ring
  have cq : (32:ℤ) ∣ A N - 4 := by rw [eN]; exact cat_zero j hj
  obtain ⟨z,hz⟩ := cq
  have norm : A N = 4*(1+8*z) := by omega
  have power : 2*(N:ℤ) = 2^(j+1) := by rw [eN,pow_succ'];push_cast;rfl
  have red : 2*(N:ℤ) ∣ 2*(2*(N:ℤ)+1)^2 - α*U := by
    have odd : IsCoprime (2:ℤ) (1+8*z) := ⟨-4*z,1,by ring⟩
    have cop : IsCoprime (2*(N:ℤ)) (1+8*z) := by rw [power];exact odd.pow_left
    apply cop.dvd_of_dvd_mul_left
    obtain ⟨q,hq⟩ := cong
    refine ⟨U*q,?_⟩
    apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    rw [norm] at core hq
    linear_combination U*hq-core
  have correction : 2*(N:ℤ) ∣ U*((N:ℤ)+2)-2*(2*(N:ℤ)+1)^2 := by
    refine ⟨4*l^2-11*l-2,?_⟩
    dsimp only [U]
    rw [hl]
    ring
  have forced : 2*(N:ℤ) ∣ (N:ℤ)+2-α := by
    have odd : IsCoprime (2:ℤ) U := by
      refine ⟨-(4*l^2+3*l),1,?_⟩
      dsimp only [U]
      rw [hl]
      ring
    have cop : IsCoprime (2*(N:ℤ)) U := by rw [power]; exact odd.pow_left
    apply cop.dvd_of_dvd_mul_left
    rw [show U*((N:ℤ)+2-α) = (U*((N:ℤ)+2)-2*(2*(N:ℤ)+1)^2) +
      (2*(2*(N:ℤ)+1)^2-α*U) by ring]
    exact dvd_add correction red
  have := Int.le_of_dvd (by omega : 0 < (N:ℤ)+2-α) forced
  omega

-- Two adjacent coefficients determine the same residue modulo eight
-- after removing their common factor of four.
private lemma q110_adj_residue (a b g y x z : ℤ)
    (gy : (32:ℤ) ∣ g-4) (dy : (32:ℤ) ∣ y)
    (ha : (32:ℤ) ∣ a-4*b) (rel : (32:ℤ) ∣ a-x*g-z*y) : (8:ℤ) ∣ x-b := by
  have zy := dvd_mul_of_dvd_right dy z
  have xg := dvd_mul_of_dvd_right gy x
  rw [mul_sub] at xg
  omega

private lemma q110_cancel (j N : ℕ) (eN : N = 2^j) (hj : 6 ≤ j)
    (α β γ g y : ℤ)
    (p : 8*(N:ℤ) ∣ (((N-1).centralBinom^2/(N-1+1) : ℕ) : ℤ)-y)
    (q : 8*(N:ℤ) ∣ ((N.centralBinom^2/(N+1) : ℕ) : ℤ)-g-α*y)
    (r : 8*(N:ℤ) ∣ (((N+1).centralBinom^2/(N+1+1) : ℕ) : ℤ)-α*g-β*y)
    (t : 8*(N:ℤ) ∣ (((N+2).centralBinom^2/(N+2+1) : ℕ) : ℤ)-β*g-γ*y) :
    8*(N:ℤ) ∣ (((N+1).centralBinom^2/(N+1+1) : ℕ) : ℤ) -
      α*((N.centralBinom^2/(N+1) : ℕ) : ℤ) := by
  let A (k : ℕ) := ((k.centralBinom^2 / (k+1) : ℕ) : ℤ)
  change 8*(N:ℤ) ∣ A (N-1)-y at p
  change 8*(N:ℤ) ∣ A N-g-α*y at q
  change 8*(N:ℤ) ∣ A (N+1)-α*g-β*y at r
  change 8*(N:ℤ) ∣ A (N+2)-β*g-γ*y at t
  change 8*(N:ℤ) ∣ A (N+1)-α*A N
  have large : 64 ≤ N := by rw [eN]; exact Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have prev (k : ℕ) : ((k+1:ℕ):ℤ) ∣ A k := by
    have d := Nat.succ_dvd_centralBinom k
    have h : k+1 ∣ k.centralBinom^2 / (k+1) := by
      rw [pow_two,Nat.mul_div_assoc _ d]
      exact dvd_mul_of_dvd_left d _
    exact Int.natCast_dvd_natCast.mpr h
  have ny : (N:ℤ) ∣ y := by
    have d := prev (N-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at d
    exact (dvd_sub_right d).mp (dvd_trans (dvd_mul_left _ _) p)
  have dn : (32:ℤ) ∣ (N:ℤ) := by
    apply Int.natCast_dvd_natCast.mpr
    rw [eN]
    exact pow_dvd_pow 2 (show 5 ≤ j by omega)
  have dm : (32:ℤ) ∣ 8*(N:ℤ) := dvd_mul_of_dvd_right dn _
  have dy := dn.trans ny
  have zero : (32:ℤ) ∣ A N-4 := by rw [eN]; exact cat_zero j hj
  have one : (64:ℤ) ∣ A (N+1)-4*2 := by
    rw [eN]
    exact cat_shift j 1 hj (by omega) (by decide)
  have two : (64:ℤ) ∣ A (N+2)-4*12 := by
    rw [eN]
    exact cat_shift j 2 hj (by omega) (by decide)
  have dg : (32:ℤ) ∣ g-4 := by
    have := dm.trans q
    have := dvd_mul_of_dvd_right dy α
    omega
  have da := q110_adj_residue (A (N+1)) 2 g y α β dg dy (by omega) (dm.trans r)
  have db := q110_adj_residue (A (N+2)) 4 g y β γ dg dy (by omega) (dm.trans t)
  have gap : (8:ℤ) ∣ β-α^2 := by
    rw [show β-α^2 = (β-4)-(α-2)*(α+2) by ring]
    exact dvd_sub db (dvd_mul_of_dvd_left da _)
  rw [show A (N+1)-α*A N = (A (N+1)-α*g-β*y) - α*(A N-g-α*y) + (β-α^2)*y by ring]
  exact dvd_add (dvd_sub r (dvd_mul_of_dvd_right q _)) (mul_dvd_mul gap ny)

theorem q_exclude_full_offset (j a d N : ℕ) (eN : N = 2^j) (pos : 4 ≤ d)
    (bd : d ≤ 2^a) (hj : 2*a+4 ≤ j) (size : 16*d+2 < N)
    (f : ℤ[X]) (hf : f.Monic) (df : f.natDegree = d)
    (even : ∀ i < d, (2:ℤ) ∣ f.coeff i)
    (early : ∀ i : ℕ, i+1 < d → (4:ℤ) ∣ f.coeff i)
    (bound : (f.coeff (d-1)).natAbs < 16*d) :
    ¬ f ∣ ∑ i ∈ range (N+d+1), C ((((N+d-i).centralBinom^2/(N+d-i+1) : ℕ) : ℤ)) * X^i := by
  let F := ∑ i ∈ range (N+d+1), C ((((N+d-i).centralBinom^2/(N+d-i+1) : ℕ) : ℤ)) * X^i
  have cf (i : ℕ) (hi : i ≤ N+d) : F.coeff i = (((N+d-i).centralBinom^2/(N+d-i+1) : ℕ) : ℤ) := by
    exact (A115257Lift.coeff_revInt (fun j => ((j.centralBinom^2/(j+1) : ℕ) : ℤ)) _ _).trans (if_pos hi)
  have degree : F.natDegree = N+d :=
    A115257Lift.natDegree_revInt (fun j => ((j.centralBinom^2/(j+1) : ℕ) : ℤ)) _ (by decide)
  rintro ⟨g,fg⟩
  change F = f*g at fg
  have dg : g.natDegree ≤ N := by
    have ng : g ≠ 0 := by
      intro e
      rw [fg,e,mul_zero,natDegree_zero] at degree
      omega
    rw [fg,natDegree_mul hf.ne_zero ng] at degree
    omega
  have tail (k : ℕ) (pk : 2 ≤ k) (kn : k ≤ N) :
      (2:ℤ)^(j+3) ∣ 2^(2*(k-2)/d) * F.coeff (d+k) := by
    rw [cf _ (by omega),show N+d-(d+k)=N-k by omega]
    exact q_tail_bound j a d N eN pos bd hj k pk kn
  obtain ⟨p,h⟩ := q_pullback d N pos _ F f g hf df even early dg fg tail
  have q := h d (by omega) le_rfl
  have r := h (d-1) (by omega) (by omega)
  have t := h (d-2) (by omega) (by omega)
  have m : (2:ℤ)^(j+3) = 8*N := by rw [eN,pow_add];push_cast;ring
  rw [m,cf _ (by omega),show N+d-(d+1) = N-1 by omega] at p
  rw [m,cf _ (by omega),Nat.add_sub_cancel,← df,hf.coeff_natDegree,one_mul,df] at q
  rw [m,cf _ (by omega),show N+d-(d-1) = N+1 by omega, Nat.sub_sub] at r
  rw [m,cf _ (by omega),show N+d-(d-2) = N+2 by omega] at t
  have aa : 2 ≤ a := by
    by_contra! h
    interval_cases a <;> norm_num at bd <;> omega
  exact q110_trace j d N eN (by omega) size _ bound
    (q110_cancel j N eN (by omega) _ _ _ _ _ p q r t)
lemma box_trace (d : ℕ) (pd : 0 < d) (f : ℤ[X])
    (box : ∀ i < d, (f.coeff i).natAbs < d.choose i * 16^(d-i)) :
    (f.coeff (d-1)).natAbs < 16*d := by
  have h := box (d-1) (by omega)
  rw [Nat.choose_symm (by omega : 1 ≤ d),Nat.choose_one_right,show d-(d-1)=1 by omega,
    pow_one,mul_comm d] at h
  exact h

lemma trace_size_Q (j a d : ℕ) (pd : 4 ≤ d) (bd : d ≤ 2^a)
    (hj : 2*a+4 ≤ j) : 16*d+2 < 2^j := by
  have aa : 2 ≤ a := by
    by_contra! h
    interval_cases a <;> norm_num at bd <;> omega
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show a+5 ≤ j by omega)
  rw [pow_add] at h
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/17075
-- Credit: @LDJAI for BinomialPowerTwo.square_coeff_odd.
-- Multiplying by the conjugate removes the mixed term modulo four.
-- The extra coefficient 2 at index 2d-1 then forces a nonzero residue
-- modulo eight at index d-1.
theorem q_half_impossible (d N : ℕ) (hd : 4 ≤ d) (he : Even d) (hn : 4*d < N)
    (W A D : ℤ[X]) (eq : W = X^d*D-X^(N-1)*(X+2)*A^2+2*A*D)
    (early : ∀ i < 4*d, (4:ℤ) ∣ (W-X^(2*d)-2*X^(2*d-1)).coeff i)
    (odd : ¬ (2:ℤ) ∣ A.coeff 0) (low : (8:ℤ) ∣ W.coeff (d-1)) : False := by
  let B := D-X^d+2*A-2*X^(d-1)
  have idn : X^(2*d)*B =
      (X^d-2*A)*(W-X^(2*d)-2*X^(2*d-1)) +
      4*(A^2*D-X^(2*d-1)*A) + X^(N-1)*((X^d-2*A)*(X+2)*A^2) := by
    dsimp only [B]
    rw [eq,show (X:ℤ[X])^(2*d-1) = X^d*X^(d-1) by rw [←pow_add];congr 1;omega,
      two_mul d,pow_add X d d]
    ring
  have b (i : ℕ) (hi : i < d) : 4 ∣ B.coeff i := by
    have e := congrArg (fun P : ℤ[X] => P.coeff (i+2*d)) idn
    rw [coeff_add,coeff_add,coeff_ofNat_mul,coeff_X_pow_mul,coeff_X_pow_mul',
      if_neg (by omega : ¬ N-1 ≤ i+2*d),add_zero] at e
    rw [e]
    apply dvd_add _ (dvd_mul_right ..)
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.dvd_sum
    intro j _
    exact dvd_mul_of_dvd_right (early _ (by omega)) _
  have ab : 4 ∣ (A*B).coeff (d-1) := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.dvd_sum
    intro j _
    exact dvd_mul_of_dvd_right (b _ (by omega)) _
  have sq : (2:ℤ) ∣ (A^2).coeff (d-1) := by
    rw [even_iff_two_dvd] at he
    have z := BinomialPowerTwo.square_coeff_odd (A.map (Int.castRingHom (ZMod 2)))
      (d-1) (by omega)
    rw [← Polynomial.map_pow,coeff_map] at z
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z
  rw [eq,mul_assoc (X^(N-1)) (X+2),mul_assoc 2 A D,coeff_add,coeff_sub,
    coeff_X_pow_mul',coeff_X_pow_mul',if_neg (by omega : ¬ d ≤ d-1),
    if_neg (by omega : ¬ N-1 ≤ d-1),coeff_ofNat_mul] at low
  have prod : A*B = A*D-X^d*A+2*A^2-2*(X^(d-1)*A) := by dsimp only [B]; ring
  rw [prod,coeff_sub,coeff_add,coeff_sub,coeff_X_pow_mul',if_neg (by omega : ¬ d ≤ d-1),
    coeff_ofNat_mul,coeff_ofNat_mul,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self] at ab
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/17075
-- Credit: @LDJAI for A115257Power and the central binomial valuation.
open A115257Power

-- From index s onward use the gap below the leading binary digit.
-- Before index s the low coefficients reproduce a shorter Q polynomial.
private lemma sm110_pattern (j N s : ℕ) (eN : N = 2^j) (hj : 6 ≤ j) (hs : 4 ≤ s)
    (sz : 4*s < N) (W : ℤ[X]) (w : ∀ i, i < N+s-1 →
      4*W.coeff i = (((N+s-i).centralBinom^2 / (N+s-i+1) : ℕ) : ℤ)) :
    (∀ i < s, (16:ℤ) ∣ W.coeff i - (((s-i).centralBinom^2 / (s-i+1) : ℕ) : ℤ)) ∧
    (∀ i < 2*s, (4:ℤ) ∣ (W-X^s-2*X^(s-1)).coeff i) := by
  have shift (i : ℕ) (hi : i < s) :
      (16:ℤ) ∣ W.coeff i - (((s-i).centralBinom^2 / (s-i+1) : ℕ) : ℤ) := by
    have wi := w i (by omega)
    rw [show N+s-i = N+(s-i) by omega] at wi
    have e := cat_shift j (s-i) hj (by omega) (by omega)
    rw [← eN,← wi] at e
    omega
  refine ⟨shift,?_⟩
  intro i hi
  rw [coeff_sub,coeff_sub,coeff_ofNat_mul,coeff_X_pow,coeff_X_pow]
  by_cases a : i = s
  · subst i
    rw [if_pos rfl,if_neg (by omega)]
    have wi := w s (by omega)
    rw [Nat.add_sub_cancel] at wi
    have e := cat_zero j hj
    rw [← eN,← wi] at e
    omega
  rw [if_neg a]
  by_cases b : i = s-1
  · rw [if_pos b]
    have e := shift i (by omega)
    rw [show s-i=1 by omega,show (1:ℕ).centralBinom^2/(1+1) = 2 by decide] at e
    omega
  rw [if_neg b]
  by_cases l : i < s
  · have e := shift i l
    have h : 4 ∣ (s-i).centralBinom^2/(s-i+1) := aN_four_dvd_Q _ (by omega)
    omega
  let H := 2^(j-1)
  have he : N = H*2 := by rw [eN,show H*2 = 2^j by
    dsimp [H]; rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ j)]]
  have wi := w i (by omega)
  rw [show N+s-i = H+(H+s-i) by omega] at wi
  have e := catalan_bulk (j-1) H (H+s-i) (by omega) rfl (by omega) (by omega)
  omega

-- The two constant factors force d=s/2. Only the coefficient s-1
-- of the initial segment can be even without being divisible by four.
private lemma sm110_half (s N d : ℕ) (hn : 4*s < N) (hd : 2 ≤ d) (hs : d < s)
    (W A D : ℤ[X]) (early : ∀ i < 2*s, (4:ℤ) ∣ (W-X^s-2*X^(s-1)).coeff i)
    (z : W.coeff 0 % 8 = 4)
    (eq : W = X^d*D-X^(N+s-1-2*d)*(X+2)*A^2+2*A*D) :
    2*d = s ∧ ¬ (2:ℤ) ∣ A.coeff 0 := by
  have below (i : ℕ) (hi : i ≤ s) := early i (by omega)
  simp only [coeff_sub,coeff_ofNat_mul,coeff_X_pow] at below
  have low (i : ℕ) (hi : i < s-1) : (4:ℤ) ∣ W.coeff i := by
    have h := below i (by omega)
    rw [if_neg (by omega),if_neg hi.ne] at h
    omega
  have ev (i : ℕ) (hi : i < s) : (2:ℤ) ∣ W.coeff i := by
    have h := below i hi.le
    rw [if_neg hi.ne] at h
    omega
  have odd : ¬ (2:ℤ) ∣ W.coeff s := by
    have h := below s le_rfl
    rw [if_pos rfl] at h
    omega
  have coeff (i : ℕ) (hi : i ≤ s) :
      W.coeff i = (if d ≤ i then D.coeff (i-d) else 0) + 2*(A*D).coeff i := by
    rw [eq,mul_assoc (X^(N+s-1-2*d)) (X+2),mul_assoc 2 A D,coeff_add,coeff_sub,coeff_X_pow_mul',coeff_X_pow_mul',
      if_neg (by omega : ¬ N+s-1-2*d ≤ i),sub_zero,coeff_ofNat_mul]
  -- The first odd coefficient of D is at s-d.
  have evenD (i : ℕ) (hi : i < s-d) : 2 ∣ D.coeff i := by
    have e := coeff (d+i) (by omega)
    rw [if_pos (by omega),Nat.add_sub_cancel_left] at e
    have := ev (d+i) (by omega)
    omega
  have oddD : ¬ 2 ∣ D.coeff (s-d) := by
    have e := coeff s le_rfl
    rw [if_pos hs.le] at e
    omega
  have constant := coeff 0 (by omega)
  rw [if_neg (by omega),zero_add,coeff_zero_eq_eval_zero (A*D),eval_mul,
    ← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero] at constant
  have d0 := evenD 0 (by omega)
  have no4 : ¬ 4 ∣ D.coeff 0 := by
    intro h
    have := dvd_mul_of_dvd_right h (A.coeff 0)
    omega
  have oddA : ¬ 2 ∣ A.coeff 0 := by
    intro h
    have prod : 4 ∣ A.coeff 0 * D.coeff 0 := mul_dvd_mul h d0
    omega
  -- In this range the constant coefficient of A controls the product modulo two.
  have ad (i : ℕ) (hi : i ≤ s-d) :
      2 ∣ (A*D).coeff i - A.coeff 0*D.coeff i := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ',Nat.sub_zero,add_sub_cancel_right]
    apply Finset.dvd_sum
    intro j hj
    have := Finset.mem_range.mp hj
    exact dvd_mul_of_dvd_right (evenD _ (by omega)) _
  refine ⟨?_,oddA⟩
  rcases lt_trichotomy (2*d) s with lt | same | gt
  · have e := coeff d hs.le
    rw [if_pos le_rfl,Nat.sub_self] at e
    have := ad d (by omega)
    have := dvd_mul_of_dvd_right (evenD d (by omega)) (A.coeff 0)
    have := low d (by omega)
    omega
  · exact same
  · have e := coeff (s-d) (by omega)
    rw [if_neg (by omega),zero_add] at e
    have := ad (s-d) le_rfl
    have := low (s-d) (by omega)
    have prod : 2 ∣ A.coeff 0 * D.coeff (s-d) := by omega
    exact (oddD ((Int.prime_two.dvd_or_dvd prod).resolve_left oddA)).elim

-- The valuation of Q_(d+1) exceeds that of Q_(d/2) by exactly one.
private lemma sm110_side (d : ℕ) (hd : 4 ≤ d) (he : Even d) :
    8 ∣ (d+1).centralBinom^2 / (d+1+1) := by
  have hv := (Nat.prime_two.pow_dvd_iff_le_factorization
    (aN_pos true (d/2)).ne' (k:=2)).mp (aN_four_dvd_Q (d/2) (by omega))
  change 2 ≤ ((d/2).centralBinom^2/(d/2+1)).factorization 2 at hv
  have e := qres_odd (d/2)
  rw [even_iff_two_dvd] at he
  rw [show 2*(d/2)=d by omega] at e
  apply (Nat.prime_two.pow_dvd_iff_le_factorization
    (aN_pos true (d+1)).ne' (k:=3)).mpr
  change 3 ≤ ((d+1).centralBinom^2/(d+1+1)).factorization 2
  omega

theorem q_dyadic_smaller (j k N s d : ℕ) (eN : N = 2^j) (es : s = 2^k)
    (hj : 6 ≤ j) (pos : 2 ≤ d) (lt : d < s) (sz : 4*s < N)
    (f : ℤ[X]) (hf : f.Monic) (df : f.natDegree = d)
    (div : f ∣ ∑ i ∈ range (N+s+1), C (((N+s-i).centralBinom^2 / (N+s-i+1) : ℕ) : ℤ) * X^i) :
    d = 2 ∧ s = 4 := by
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> norm_num at es <;> omega
  have ds : 4 ∣ s := by rw [es]; exact pow_dvd_pow 2 hk
  have hs : 4 ≤ s := by omega
  obtain ⟨A,D,W,_,_,_,eq,w⟩ := q_decompose (N+s) d (by omega) (by omega) f hf df div
  obtain ⟨shift,early⟩ := sm110_pattern j N s eN hj hs sz W w
  have z : W.coeff 0 % 8 = 4 := by
    have e := shift 0 (by omega)
    rw [Nat.sub_zero] at e
    have h4 : 4 ∣ s.centralBinom^2/(s+1) := aN_four_dvd_Q _ (by omega)
    have h8 : ¬8 ∣ s.centralBinom^2/(s+1) := by
      rw [es]
      intro h
      have hh := (Nat.prime_two.pow_dvd_iff_le_factorization
        (aN_pos true (2^k)).ne' (k:=3)).mp h
      rw [pow2_aN_val true k (by omega)] at hh
      omega
    omega
  obtain ⟨half,odd⟩ := sm110_half s N d sz pos lt W A D early z eq
  by_cases small : d = 2
  · exact ⟨small,by omega⟩
  have he : Even d := even_iff_two_dvd.mpr (by omega)
  have hd : 4 ≤ d := by omega
  have e := shift (d-1) (by omega)
  rw [show s-(d-1)=d+1 by omega] at e
  have side := sm110_side d hd he
  have low : (8:ℤ) ∣ W.coeff (d-1) := by omega
  rw [show N+s-1-2*d=N-1 by omega] at eq
  rw [← half,show 2*(2*d)=4*d by omega] at early
  exact (q_half_impossible d N hd he (by omega) W A D eq early odd low).elim

/-- Equal degree, below the trace threshold. -/
def H1 : Prop :=
  ∀ n d r s : ℕ, 1024 ≤ n → n = 2^(r+1)+s → 4 ≤ s → s < 2^(r+1) →
    4 ≤ d → d ≤ n/2 → (Even n → Even d) → d < 2^r → d = s → r+1 < 2*Nat.clog 2 s+4 →
    ∀ f : ℤ[X], f.Monic → f.natDegree = d →
    (∀ i : ℕ, i+s+1 < 2*d → 4 ∣ f.coeff i) →
    n < 10*d^2*16^d →
    (∀ i < d, 2 ∣ f.coeff i ∧
      (f.coeff i).natAbs < d.choose i * 16^(d-i)) →
    0 < f.coeff 0 → (f.coeff 0).natAbs + 2 ≤ 16^d →
    (16^d)^n ≤ (4096*(n+1)^2)^d * (f.coeff 0).natAbs^n →
    f.coeff 0 ∣ ((n.centralBinom^2 / (n+1) : ℕ) : ℤ) →
    f.eval 16 ∣ (2*(n:ℤ)+1)^2 * ((n.centralBinom^2 / (n+1) : ℕ) : ℤ) →
    ∃ p : ℕ, p.Prime ∧ ¬ f.map (Int.castRingHom (ZMod p)) ∣
      (∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) * X^i).map
        (Int.castRingHom (ZMod p))

/-- Smaller degree, with the dyadic range excluded. -/
def H2 : Prop :=
  ∀ n d r s : ℕ, 1024 ≤ n → n = 2^(r+1)+s → 4 ≤ s → s < 2^(r+1) →
    4 ≤ d → d ≤ n/2 → (Even n → Even d) → d < 2^r → d < s →
    (4*s < 2^(r+1) → ¬ ∃ k : ℕ, s = 2^k) →
    ∀ f : ℤ[X], f.Monic → f.natDegree = d →
    (∀ i : ℕ, i+s+1 < 2*d → 4 ∣ f.coeff i) →
    n < 10*d^2*16^d →
    (∀ i < d, 2 ∣ f.coeff i ∧
      (f.coeff i).natAbs < d.choose i * 16^(d-i)) →
    0 < f.coeff 0 → (f.coeff 0).natAbs + 2 ≤ 16^d →
    (16^d)^n ≤ (4096*(n+1)^2)^d * (f.coeff 0).natAbs^n →
    f.coeff 0 ∣ ((n.centralBinom^2 / (n+1) : ℕ) : ℤ) →
    f.eval 16 ∣ (2*(n:ℤ)+1)^2 * ((n.centralBinom^2 / (n+1) : ℕ) : ℤ) →
    ∃ p : ℕ, p.Prime ∧ ¬ f.map (Int.castRingHom (ZMod p)) ∣
      (∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) * X^i).map
        (Int.castRingHom (ZMod p))


theorem main : H1 → H2 → OMA.R_OeisA115257_conjecture_R1_H2_R3_H3_R1.H2 := by
  intro same smaller n d r s hn en pos cap hd size parity lt ds f hf df low lim box pc c prod dc de
  let F := ∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) * X^i
  by_cases div : f ∣ F
  case neg => exact missing_prime f F hf div
  dsimp only [F] at div
  rw [en] at div
  rcases ds.eq_or_lt with e|less
  · have cut : r+1 < 2*Nat.clog 2 s + 4 := by
      by_contra! h
      have trace := box_trace d (by omega) f (fun i hi => (box i hi).2)
      have bound := Nat.le_pow_clog (by decide : 1 < 2) s
      rw [← e] at div h bound
      exact q_exclude_full_offset (r+1) _ d _ rfl hd bound h (trace_size_Q _ _ _ hd bound h)
        f hf df (fun i hi => (box i hi).1) (fun i hi => low i (by omega)) trace div
    exact same n d r s hn en pos cap hd size parity lt e cut f hf df low lim box pc c prod dc de
  · have nd : 4*s < 2^(r+1) → ¬ ∃ k : ℕ, s = 2^k := by
      rintro small ⟨k,ek⟩
      have hj : 6 ≤ r+1 := by
        by_contra! h
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show r+1 ≤ 6 by omega)
        omega
      have pair := q_dyadic_smaller (r+1) k _ s d rfl ek hj (by omega) less small f hf df div
      omega
    exact smaller n d r s hn en pos cap hd size parity lt less nd f hf df low lim box pc c prod dc de

end OMA.R_OeisA115257_conjecture_R1_H2_R3_H3_R1_H2_R1
