import OMAReductions.R_OeisA115257_conjecture_R1_H1_R1_H2_R2_H2_R1
import Mathlib

-- Reduction OeisA115257.conjecture.R1.H1.R1.H2.R2.H2.R1.H1.R1 of step OeisA115257.conjecture.R1.H1.R1.H2.R2.H2.R1.H1
-- Credit: @dchaplinsky

namespace OMA.R_OeisA115257_conjecture_R1_H1_R1_H2_R2_H2_R1_H1_R1

open Polynomial OeisA115257 Finset OMA.R_OeisA115257_conjecture_R1
open OMA.R_OeisA115257_conjecture_R1_H1_R1_H2_R2
open OMA.R_OeisA115257_conjecture_R1_H1_R1_H2_R2_H2_R1
open scoped Classical

-- Source: https://oeis.org/A115257 (Zhi-Wei Sun)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/17075
-- Credit: @LDJAI for A115257Lift, BinomialPowerTwo and A115257Valuation.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386068
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386555
-- Credit: @dchaplinsky for the lift and binary coefficient pattern.
-- For an offset s from N=2^j the trace of a degree s reciprocal factor
-- would require an integer congruent to 4+8N modulo 16N.
-- For dyadic s, smaller degrees fail by a separate local obstruction.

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

private lemma pattern_residue (n : ℕ) (z : ℤ) (hn : 0 < n)
    (w : 4*z = (n.centralBinom:ℤ)^2) :
    z % 8 = if (Nat.digits 2 n).sum = 1 then 1 else
        if (Nat.digits 2 n).sum = 2 then 4 else 0 := by
  have dv (e : ℕ) : 2^e ∣ n.centralBinom ↔ e ≤ (Nat.digits 2 n).sum := by
    rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _),
      A115257Valuation.central_val]
  have h₁ := dv 1
  have h₂ := dv 2
  have h₃ := dv 3
  norm_num at h₁ h₂ h₃
  have hn' := A115257Valuation.digit_sum_pos hn
  let b := (n.centralBinom:ℤ)/8
  split_ifs with h h'
  · have hb : (n.centralBinom:ℤ) = 8*b + 2 ∨ (n.centralBinom:ℤ) = 8*b + 6 := by
      dsimp [b]; omega
    rcases hb with ha | ha <;> rw [ha] at w
    · have : z = 8*(2*b^2 + b) + 1 := by linarith
      omega
    · have : z = 8*(2*b^2 + 3*b + 1) + 1 := by linarith
      omega
  · have hb : (n.centralBinom:ℤ) = 8*b + 4 := by dsimp [b]; omega
    rw [hb] at w
    have : z = 8*(2*b^2 + 2*b) + 4 := by linarith
    omega
  · have hb : (n.centralBinom:ℤ) = 8*b := by dsimp [b]; omega
    rw [hb] at w
    have : z = 16*b^2 := by linarith
    omega

private lemma pattern_shifted (r k : ℕ) (z : ℤ) (hk : k < 2^r) (hp : 0 < k)
    (w : 4*z = ((2^r+k).centralBinom:ℤ)^2) :
    z % 8 = if (∃ t : ℕ, k = 2^t) then 4 else 0 := by
  have h := pattern_residue (2^r+k) z (by omega) w
  rw [pattern_shift r k hk] at h
  have hd := A115257Valuation.digit_sum_pos hp
  rw [← A115257Valuation.digit_sum_eq_one_iff]
  split_ifs at h ⊢ <;> omega

private lemma pattern_high (m i : ℕ) (z : ℤ)
    (w : 4*z = if i < m then ((m-i).centralBinom:ℤ)^2 else 0) :
    z % 4 = if (∃ t : ℕ, m-i = 2^t) then 1 else 0 := by
  by_cases hi : i < m
  · rw [if_pos hi] at w
    have h := pattern_residue (m-i) z (by omega) w
    simp only [A115257Valuation.digit_sum_eq_one_iff] at h
    split_ifs at h ⊢ <;> omega
  · rw [if_neg hi] at w
    have hn : ¬ ∃ t : ℕ, m-i = 2^t := by
      rintro ⟨t, ht⟩
      have : 0 < 2^t := by positivity
      omega
    rw [if_neg hn]
    omega

private lemma first_binary (r s : ℕ) (bound : s < 2^(r+1)) (W : ℤ[X])
    (w : ∀ i, 4*W.coeff i =
      if i < 2^(r+1)+s then ((2^(r+1)+s-i).centralBinom:ℤ)^2 else 0) :
    (∀ i < s, 4 ∣ W.coeff i) ∧ ¬ 2 ∣ W.coeff s := by
  have hp : 0 < 2^(r+1) := by positivity
  constructor
  · intro i hi
    have wi := w i
    rw [if_pos (by omega : i < 2^(r+1)+s),
       show 2^(r+1)+s-i = 2^(r+1)+(s-i) by omega] at wi
    have h := pattern_shifted (r+1) (s-i) _ (by omega) (by omega) wi
    split at h <;> omega
  · have wi := w s
    rw [if_pos (by omega : s < 2^(r+1)+s),Nat.add_sub_cancel] at wi
    have h := pattern_residue _ _ hp wi
    rw [(A115257Valuation.digit_sum_eq_one_iff _).mpr ⟨r+1,rfl⟩, if_pos rfl] at h
    omega
theorem tail_bound (j a d N : ℕ) (eN : N = 2^j) (pos : 0 < d) (bd : d ≤ 2^a)
    (hj : 2*a+4 ≤ j) :
    ∀ k : ℕ, 1 ≤ k → k ≤ N →
      (2:ℤ)^(j+6) ∣ 4^((k-1)/d+1) * ((N-k).centralBinom:ℤ)^2 := by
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
        have := Nat.mod_lt (k-1) pos
        omega
      _ ≤ 2^a*2^q := Nat.mul_le_mul bd (Nat.lt_two_pow_self (n := q))
      _ = _ := (pow_add _ _ _).symm
  have short := complement (a+q) (k-1) (2^(a+q)-k) (by omega)
  have both := complement j (k-1) (N-k) (by omega)
  let t := (Nat.digits 2 (N-k)).sum
  have digits : t = (N-k).centralBinom.factorization 2 :=
    (A115257Valuation.central_val (N-k)).symm
  have dvd : (2:ℕ)^t ∣ (N-k).centralBinom :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mpr digits.le
  have lift : (2:ℤ)^t ∣ ((N-k).centralBinom:ℤ) := by exact_mod_cast dvd
  have budget : j+6 ≤ 2*(q+1) + t*2 := by dsimp [t]; omega
  refine dvd_trans (pow_dvd_pow (2:ℤ) budget) ?_
  rw [pow_add,pow_mul,pow_mul,show (2:ℤ)^2 = 4 by decide]
  exact mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd lift 2)

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/17075
-- Credit: @LDJAI for A115257Valuation.central_val_pow.
-- The central binomial recurrence determines the trace modulo 16*N.
theorem trace_bound (j d N : ℕ) (eN : N = 2^j) (hj : 4 ≤ j) (size : 2*d < N)
    (α : ℤ) (bound : α.natAbs < 16*d)
    (cong : (2:ℤ)^(j+6) ∣ ((N+1).centralBinom:ℤ)^2 - α*(N.centralBinom:ℤ)^2) :
    False := by
  have d4 : (4:ℤ) ∣ (N:ℤ) := by
    have d : 4 ∣ N := by rw [eN]; exact pow_dvd_pow 2 (show 2 ≤ j by omega)
    exact_mod_cast d
  obtain ⟨l,hl⟩ := d4
  have copN : IsCoprime (2:ℤ) ((N:ℤ)+1) := ⟨-2*l,1,by linarith⟩
  have hv : N.centralBinom.factorization 2 = 1 := by
    rw [eN,A115257Valuation.central_val_pow]
  have dvd (k : ℕ) : (2:ℤ)^k ∣ (N.centralBinom:ℤ) ↔ k ≤ 1 := by
    rw [← hv,← Nat.prime_two.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero N)]
    exact_mod_cast Iff.rfl
  have h2 := dvd 1
  have h4 := dvd 2
  norm_num at h2 h4
  obtain ⟨b,hb⟩ := h2
  have copB : IsCoprime (2:ℤ) b := ⟨-(b/2),1,by omega⟩
  have rec' : ((N:ℤ)+1)*((N+1).centralBinom:ℤ) =
      2*(2*(N:ℤ)+1)*(N.centralBinom:ℤ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ N
  have hs := congrArg (fun z : ℤ => z^2) rec'
  have red : (2:ℤ)^(j+4) ∣ 4*(2*(N:ℤ)+1)^2-α*((N:ℤ)+1)^2 := by
    have cb : IsCoprime ((2:ℤ)^(j+4)) (b^2) := copB.pow_left.pow_right
    apply cb.dvd_of_dvd_mul_left
    obtain ⟨q,hq⟩ := cong
    refine ⟨((N:ℤ)+1)^2*q,?_⟩
    apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    rw [hb,show j+6 = (j+4)+2 by omega,pow_add] at hq
    rw [hb] at hs
    linear_combination ((N:ℤ)+1)^2*hq - hs
  have modulus : (2:ℤ)^(j+4) = 16*(N:ℤ) := by
    rw [eN,pow_add]
    push_cast
    ring
  have exactTrace : (2:ℤ)^(j+4) ∣ 4+8*(N:ℤ)-α := by
    have cn : IsCoprime ((2:ℤ)^(j+4)) (((N:ℤ)+1)^2) := copN.pow_left.pow_right
    apply cn.dvd_of_dvd_mul_left
    have correction : (2:ℤ)^(j+4) ∣ 4*(N:ℤ)^2*(2*(N:ℤ)+1) := by
      rw [modulus,hl]
      exact ⟨l*(2*(4*l)+1),by ring⟩
    rw [show ((N:ℤ)+1)^2*(4+8*N-α) =
      (4*(2*N+1)^2-α*((N:ℤ)+1)^2) + 4*(N:ℤ)^2*(2*N+1) by ring]
    exact dvd_add red correction
  rw [modulus] at exactTrace
  have := Int.le_of_dvd (by omega : 0 < 4+8*(N:ℤ)-α) exactTrace
  omega

-- In degree i+k, isolate the term with indices (i,k). All earlier
-- coefficients of f supply one more factor of four.
private lemma pull106_coeff (M : ℤ) (f g : ℤ[X]) (i k w : ℕ)
    (early : ∀ j < i, (4:ℤ) ∣ f.coeff j)
    (above : ∀ j, i < j → j ≤ i+k → f.coeff j = 0)
    (next : ∀ j, k < j → j ≤ i+k → M ∣ 4^(w+1) * g.coeff j) :
    M ∣ 4^w * ((f*g).coeff (i+k) - f.coeff i * g.coeff k) := by
  have mem : (i,k) ∈ Finset.HasAntidiagonal.antidiagonal (i+k) := Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  rw [coeff_mul,← Finset.sum_erase_add _ _ mem]
  simp only [add_sub_cancel_right]
  rw [Finset.mul_sum]
  apply Finset.dvd_sum
  rintro ⟨j,l⟩ h
  obtain ⟨hne,eq⟩ := Finset.mem_erase.mp h
  have jl : j+l = i+k := Finset.HasAntidiagonal.mem_antidiagonal.mp eq
  rcases lt_or_ge j i with lt|ge
  · obtain ⟨a,ha⟩ := early j lt
    rw [ha,show (4:ℤ)^w*(4*a*g.coeff l) = 4^(w+1)*g.coeff l*a by ring]
    exact dvd_mul_of_dvd_left (next l (by omega) (by omega)) _
  · have gt : i < j := by
      by_contra bad
      exact hne (Prod.ext (by dsimp;omega) (by dsimp;omega))
    rw [above j gt (by omega),zero_mul,mul_zero]
    exact dvd_zero _

theorem pullback (d N : ℕ) (pd : 0 < d) (M : ℤ)
    (F f g : ℤ[X]) (hf : f.Monic) (df : f.natDegree = d)
    (early : ∀ i < d, (4:ℤ) ∣ f.coeff i) (dg : g.natDegree ≤ N) (prod : F = f*g)
    (tail : ∀ k : ℕ, 1 ≤ k → k ≤ N → M ∣ 4^((k-1)/d+1) * F.coeff (d+k)) :
    M ∣ F.coeff (d-1) - f.coeff (d-1)*F.coeff d := by
  subst F
  have top : f.coeff d = 1 := by rw [← df,hf.coeff_natDegree]
  have drop (k : ℕ) (hk : N < k) : M ∣ 4^((k-1)/d+1) * g.coeff k := by
    rw [coeff_eq_zero_of_natDegree_lt (dg.trans_lt hk),mul_zero]
    exact dvd_zero _
  -- At stage r, divisibility is known at every positive index above N-r.
  have run (r k : ℕ) (h : N < r+k) (hk : 1 ≤ k) :
      M ∣ 4^((k-1)/d+1) * g.coeff k := by
    induction r generalizing k with
    | zero => exact drop k (by omega)
    | succ r ih =>
      by_cases endp : N < k
      · exact drop k endp
      have step := pull106_coeff M f g d k ((k-1)/d+1) early
        (fun j hj _ => coeff_eq_zero_of_natDegree_lt (by omega)) (by
          intro j gt le
          have size : (j-1)/d ≤ (k-1)/d+1 := by
            rw [← Nat.add_div_right _ pd]
            exact Nat.div_le_div_right (by omega)
          exact dvd_trans (ih j (by omega) (by omega))
            (mul_dvd_mul (pow_dvd_pow _ (by omega)) dvd_rfl))
      rw [top,one_mul,mul_sub] at step
      exact (dvd_sub_right (tail k hk (by omega))).mp step
  have low (i : ℕ) (hi : i ≤ d) : M ∣ (f*g).coeff i - f.coeff i*g.coeff 0 := by
    have e := pull106_coeff M f g i 0 0
      (fun j hj => early j (by omega)) (fun j hj le => by omega) (by
        intro j gt le
        have h := run N j (by omega) gt
        rwa [Nat.div_eq_of_lt (by omega : j-1 < d)] at h)
    simpa only [add_zero, pow_zero,one_mul] using e
  have a := low (d-1) (by omega)
  have b := low d le_rfl
  rw [top,one_mul] at b
  rw [show (f*g).coeff (d-1)-f.coeff (d-1)*(f*g).coeff d =
    ((f*g).coeff (d-1)-f.coeff (d-1)*g.coeff 0) -
    f.coeff (d-1)*((f*g).coeff d-g.coeff 0) by ring]
  exact dvd_sub a (dvd_mul_of_dvd_right b _)

theorem exclude_full_offset (j a d N : ℕ) (eN : N = 2^j) (pos : 0 < d)
    (bd : d ≤ 2^a) (hj : 2*a+4 ≤ j) (size : 2*d < N)
    (f : ℤ[X]) (hf : f.Monic) (df : f.natDegree = d)
    (early : ∀ i < d, (4:ℤ) ∣ f.coeff i)
    (bound : (f.coeff (d-1)).natAbs < 16*d) :
    ¬ f ∣ ∑ i ∈ range (N+d+1), C (((N+d-i).centralBinom:ℤ)^2) * X^i := by
  let F := ∑ i ∈ range (N+d+1), C (((N+d-i).centralBinom:ℤ)^2) * X^i
  have cf (i : ℕ) (hi : i ≤ N+d) : F.coeff i = ((N+d-i).centralBinom:ℤ)^2 := by
    exact (A115257Lift.coeff_revInt (fun j => (j.centralBinom:ℤ)^2) _ _).trans (if_pos hi)
  have degree : F.natDegree = N+d :=
    A115257Lift.natDegree_revInt (fun j => (j.centralBinom:ℤ)^2) _ (by decide)
  rintro ⟨g,fg⟩
  change F = f*g at fg
  have dg : g.natDegree ≤ N := by
    have ng : g ≠ 0 := by
      intro e
      rw [fg,e,mul_zero,natDegree_zero] at degree
      omega
    rw [fg,natDegree_mul hf.ne_zero ng] at degree
    omega
  have tail (k : ℕ) (pk : 1 ≤ k) (kn : k ≤ N) :
      (2:ℤ)^(j+6) ∣ 4^((k-1)/d+1) * F.coeff (d+k) := by
    rw [cf _ (by omega),show N+d-(d+k)=N-k by omega]
    exact tail_bound j a d N eN pos bd hj k pk kn
  have e := pullback d N pos _ F f g hf df early dg fg tail
  rw [cf _ (by omega),cf _ (by omega),show N+d-(d-1) = N+1 by omega,
    Nat.add_sub_cancel] at e
  exact trace_bound j d N eN (by omega) size _ bound e

lemma box_trace (d : ℕ) (pd : 0 < d) (f : ℤ[X])
    (box : ∀ i < d, (f.coeff i).natAbs < d.choose i * 16^(d-i)) :
    (f.coeff (d-1)).natAbs < 16*d := by
  have h := box (d-1) (by omega)
  rw [Nat.choose_symm (by omega : 1 ≤ d),Nat.choose_one_right,show d-(d-1)=1 by omega,
    pow_one,mul_comm d] at h
  exact h

theorem only_half (s N d : ℕ) (hn : 2*d < N) (hd : 0 < d) (hs : d < s)
    (W A D : ℤ[X]) (low : ∀ i < s, (4:ℤ) ∣ W.coeff i)
    (odd : ¬ (2:ℤ) ∣ W.coeff s) (z : W.coeff 0 % 8 = 4)
    (eq : W = X^d*D-X^(N+s-2*d)*A^2+2*A*D) : 2*d = s := by
  have coeff (i : ℕ) (hi : i ≤ s) :
      W.coeff i = (if d ≤ i then D.coeff (i-d) else 0) + 2*(A*D).coeff i := by
    rw [eq,mul_assoc 2 A D,coeff_add,coeff_sub,coeff_X_pow_mul',coeff_X_pow_mul',
      if_neg (by omega : ¬ N+s-2*d ≤ i),sub_zero,coeff_ofNat_mul]
  -- The first odd coefficient of D is at s-d.
  have evenD (i : ℕ) (hi : i < s-d) : 2 ∣ D.coeff i := by
    have e := coeff (d+i) (by omega)
    rw [if_pos (by omega),Nat.add_sub_cancel_left] at e
    have := low (d+i) (by omega)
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
  rcases lt_trichotomy (2*d) s with lt | same | gt
  · have e := coeff d hs.le
    rw [if_pos le_rfl,Nat.sub_self] at e
    have := ad d (by omega)
    have := dvd_mul_of_dvd_right (evenD d (by omega)) (A.coeff 0)
    have := low d hs
    omega
  · exact same
  · have e := coeff (s-d) (by omega)
    rw [if_neg (by omega),zero_add] at e
    have := ad (s-d) le_rfl
    have := low (s-d) (by omega)
    have prod : 2 ∣ A.coeff 0 * D.coeff (s-d) := by omega
    exact (oddD ((Int.prime_two.dvd_or_dvd prod).resolve_left oddA)).elim

theorem dyadic_pattern (j k N s : ℕ) (eN : N = 2^j) (es : s = 2^k)
    (kp : 2 ≤ k) (lt : 2*s < N) (W : ℤ[X])
    (wc : ∀ i, 4*W.coeff i = if i < N+s then ((N+s-i).centralBinom:ℤ)^2 else 0) :
    (∀ i < 2*s, (4:ℤ) ∣ (W-X^s).coeff i) ∧
    W.coeff 0 % 16 = 4 ∧
    (∀ i, 0 < i → i < s/2 → (16:ℤ) ∣ W.coeff i) ∧
    W.coeff (s-1) % 8 = 4 := by
  have unique (r x : ℕ) (lower : 2^r < 2*x) (upper : x < 2*2^r) :
      (∃ t : ℕ, x = 2^t) ↔ x = 2^r := by
    refine ⟨?_, fun h => ⟨r,h⟩⟩
    rintro ⟨t,rfl⟩
    rcases lt_trichotomy t r with lt'|eq|gt
    · have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show t+1 ≤ r by omega)
      rw [pow_succ'] at h
      omega
    · rw [eq]
    · have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show r+1 ≤ t by omega)
      rw [pow_succ'] at h
      omega
  have large : 4 ≤ s := es.symm ▸ (Nat.pow_le_pow_right (by decide : 0 < 2) kp)
  have shifted (i : ℕ) (hi : i < s) :
      W.coeff i % 16 = if (∃ t : ℕ, s-i = 2^t) then 4 else 0 := by
    let x := N+s-i
    have w : 4*W.coeff i = (x.centralBinom:ℤ)^2 := (wc i).trans (if_pos (by omega))
    have dw : (Nat.digits 2 x).sum = (Nat.digits 2 (s-i)).sum + 1 := by
      rw [show x = 2^j+(s-i) by dsimp [x]; omega]
      exact pattern_shift j (s-i) (by omega)
    have dv (e : ℕ) : 2^e ∣ x.centralBinom ↔ e ≤ (Nat.digits 2 (s-i)).sum + 1 := by
      rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _),
        A115257Valuation.central_val, dw]
    have h₂ := dv 2
    have h₃ := dv 3
    norm_num at h₂ h₃
    have hs := A115257Valuation.digit_sum_pos (show 0 < s-i by omega)
    let b := (x.centralBinom:ℤ)/8
    rw [← A115257Valuation.digit_sum_eq_one_iff]
    split_ifs with h
    · have hb : (x.centralBinom:ℤ) = 8*b + 4 := by dsimp [b]; omega
      rw [hb] at w
      have : W.coeff i = 16*(b^2+b) + 4 := by linarith
      omega
    · have hb : (x.centralBinom:ℤ) = 8*b := by dsimp [b]; omega
      rw [hb] at w
      have : W.coeff i = 16*b^2 := by linarith
      omega
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    have e := pattern_high (N+s) i _ (wc i)
    rw [unique j _ (by omega) (by omega), show N+s-i = 2^j ↔ i = s by omega] at e
    rw [coeff_sub,coeff_X_pow]
    split_ifs at e ⊢ <;> omega
  · have e := shifted 0 (by omega)
    rwa [if_pos (show ∃ t : ℕ, s-0 = 2^t from ⟨k,es⟩)] at e
  · intro i hi ub
    have e := shifted i (by omega)
    rw [unique k _ (by omega) (by omega),if_neg (show s-i ≠ 2^k by omega)] at e
    omega
  · have e := shifted (s-1) (by omega)
    rw [if_pos (show ∃ t : ℕ, s-(s-1) = 2^t from ⟨0,by norm_num; omega⟩)] at e
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/17075
-- Credit: @LDJAI for BinomialPowerTwo.criterion and the square coefficient
-- lemmas. Here the same obstruction is applied to a truncated product.
open BinomialPowerTwo

private lemma quarter_split (d : ℕ) (F : ℤ[X]) (low : ∀ i < d, (4:ℤ) ∣ F.coeff i) :
    ∃ Q R : ℤ[X], F = 4*Q + X^d*R := by
  let Q := ∑ i ∈ range d, C (F.coeff i / 4) * X^i
  have div : X^d ∣ F-4*Q := by
    rw [X_pow_dvd_iff]
    intro i hi
    have cq : Q.coeff i = F.coeff i / 4 := by
      simp only [Q,finsetSum_coeff,coeff_C_mul_X_pow,Finset.sum_ite_eq,mem_range,if_pos hi]
    rw [coeff_sub,coeff_ofNat_mul,cq]
    exact sub_eq_zero.mpr (Int.mul_ediv_cancel' (low i hi)).symm
  obtain ⟨R,hr⟩ := div
  exact ⟨Q,R,by linear_combination hr⟩

-- The conjugate multiplier eliminates the mixed term modulo four.
private lemma quarter_transfer (d N : ℕ) (hn : 4*d ≤ N)
    (W A D : ℤ[X]) (eq : W = X^d*D-X^N*A^2+2*A*D)
    (early : ∀ i < 4*d, (4:ℤ) ∣ (W-X^(2*d)).coeff i) :
    ∃ Q R : ℤ[X], D = X^d-2*A+4*Q+X^(2*d)*R := by
  have idn : X^(2*d)*(D-X^d+2*A) = (X^d-2*A)*(W-X^(2*d)) +
      4*(A^2*D) + X^N*((X^d-2*A)*A^2) := by
    rw [eq,two_mul d,pow_add X d d]
    ring
  have low (i : ℕ) (hi : i < 2*d) : 4 ∣ (D-X^d+2*A).coeff i := by
    have e := congrArg (fun P : ℤ[X] => P.coeff (i+2*d)) idn
    rw [coeff_add,coeff_add,coeff_ofNat_mul,coeff_X_pow_mul,coeff_X_pow_mul',
      if_neg (by omega : ¬ N ≤ i+2*d),add_zero] at e
    rw [e]
    apply dvd_add _ (dvd_mul_right ..)
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.dvd_sum
    intro j _
    exact dvd_mul_of_dvd_right (early _ (by omega)) _
  obtain ⟨Q,R,e⟩ := quarter_split (2*d) _ low
  exact ⟨Q,R,by linear_combination e⟩

private lemma quarter_obstruction (d : ℕ) (hd : 2 ≤ d) (he : Even d)
    (A Q J : ℤ[X]) (form : J = X^d*Q-A^2+2*A*Q)
    (low : ∀ i < d, (4:ℤ) ∣ (J-1).coeff i)
    (last : ¬ (2:ℤ) ∣ J.coeff (2*d-1)) : False := by
  let ρ := Polynomial.mapRingHom (Int.castRingHom (ZMod 2))
  have x : ρ X = X := Polynomial.map_X _
  have ker (p : ℤ[X]) : ρ p = 0 ↔ (2:ℤ[X]) ∣ p := by
    rw [← C_ofNat (R := ℤ) 2]
    exact mod2_zero_iff p
  have surj : Function.Surjective ρ :=
    Polynomial.map_surjective (Int.castRingHom (ZMod 2)) (ZMod.ringHom_surjective _)
  have ch : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have four : (4 : (ZMod 2)[X]) = 0 := by
    rw [show (4 : (ZMod 2)[X]) = 2*2 by norm_num,ch,zero_mul]
  obtain ⟨K,R,h⟩ := quarter_split d _ low
  have eq : (A-1)^2 + X^d*(R-Q) + 4*K = 2*(A*(Q-1)) := by
    linear_combination form - h
  have half : X^(d/2) ∣ ρ (A-1) := by
    have e := congrArg ρ eq
    simp only [_root_.map_add,_root_.map_mul,_root_.map_pow,map_ofNat,x,ch,four,
      zero_mul,add_zero] at e
    rw [X_pow_dvd_iff]
    intro i hi
    have z := congrArg (fun p : (ZMod 2)[X] => p.coeff (2*i)) e
    rwa [coeff_add,coeff_X_pow_mul',if_neg (by omega : ¬ d ≤ 2*i),
      add_zero,coeff_zero,square_coeff_even] at z
  -- Since d is even, the square now vanishes below d modulo four.
  obtain ⟨U',eU'⟩ := half
  obtain ⟨U,rfl⟩ := surj U'
  have lift : (2:ℤ[X]) ∣ A-1-X^(d/2)*U := by
    rw [← ker,map_sub,_root_.map_mul,_root_.map_pow,x,eU',sub_self]
  obtain ⟨V,eV⟩ := lift
  have a : A-1 = X^(d/2)*U+2*V := by linear_combination eV
  have sq : (A-1)^2 = X^d*U^2+4*(X^(d/2)*U*V+V^2) := by
    rw [even_iff_two_dvd] at he
    rw [a,show (X:ℤ[X])^d = (X^(d/2))^2 by rw [← pow_mul];congr 1;omega]
    ring
  rw [sq] at eq
  have div : X^d ∣ A*(Q-1)-2*(X^(d/2)*U*V+V^2+K) := by
    have dv : X^d ∣ 2*(A*(Q-1)-2*(X^(d/2)*U*V+V^2+K)) :=
      ⟨U^2+(R-Q),by linear_combination -eq⟩
    rw [X_pow_dvd_iff] at dv ⊢
    intro i hi
    have t := dv i hi
    rw [coeff_ofNat_mul] at t
    omega
  have dq : X^d ∣ ρ Q-1 := by
    have xa : X ∣ ρ A-1 := by
      rw [← _root_.map_one ρ, ← _root_.map_sub]
      exact dvd_trans (dvd_pow_self _ (by omega : d/2 ≠ 0)) ⟨_,eU'⟩
    have cp : IsCoprime X (ρ A) :=
      prime_X.irreducible.coprime_iff_not_dvd.mpr fun bad =>
        prime_X.not_isUnit (isUnit_of_dvd_one ((dvd_sub_right bad).mp xa))
    obtain ⟨Z,hZ⟩ := div
    have z := congrArg ρ hZ
    simp only [_root_.map_sub,_root_.map_mul,_root_.map_pow,_root_.map_one,
      map_ofNat,x,ch,zero_mul,sub_zero] at z
    exact cp.pow_left.dvd_of_dvd_mul_left ⟨_,z⟩
  have top := X_pow_dvd_iff.mp dq (d-1) (by omega)
  rw [coeff_sub,coeff_one,if_neg (by omega : d-1 ≠ 0),sub_zero] at top
  have e := congrArg ρ form
  simp only [_root_.map_add,_root_.map_sub,_root_.map_mul,_root_.map_pow,map_ofNat,
    x,ch,zero_mul,add_zero] at e
  have z : (ρ J).coeff (2*d-1) = 0 := by
    rw [e,coeff_sub,coeff_X_pow_mul',if_pos (by omega),show 2*d-1-d = d-1 by omega,
      top,square_coeff_odd _ _ (by omega),sub_zero]
  change (J.map (Int.castRingHom (ZMod 2))).coeff (2*d-1) = 0 at z
  rw [coeff_map] at z
  exact last ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z)

theorem offset_half_impossible (d N : ℕ) (hd : 2 ≤ d) (he : Even d) (hn : 4*d ≤ N)
    (W A D : ℤ[X]) (eq : W = X^d*D-X^N*A^2+2*A*D)
    (early : ∀ i < 4*d, (4:ℤ) ∣ (W-X^(2*d)).coeff i)
    (zero : W.coeff 0 % 16 = 4) (low : ∀ i, 0 < i → i < d → (16:ℤ) ∣ W.coeff i)
    (last : W.coeff (2*d-1) % 8 = 4) : False := by
  obtain ⟨Q,R,hD⟩ := quarter_transfer d N hn W A D eq early
  let J := X^d*Q-A^2+2*A*Q
  have eW : W = X^(2*d)+4*J+X^(2*d)*((X^d+2*A)*R)-X^N*A^2 := by
    dsimp only [J]
    rw [eq,hD,two_mul d,pow_add X d d]
    ring
  have below (i : ℕ) (hi : i < 2*d) : W.coeff i = 4*J.coeff i := by
    rw [eW,coeff_sub,coeff_add,coeff_add,coeff_X_pow,if_neg hi.ne,coeff_ofNat_mul,
      coeff_X_pow_mul',coeff_X_pow_mul',if_neg hi.not_ge,if_neg (by omega : ¬ N ≤ i),
      zero_add,add_zero,sub_zero]
  apply quarter_obstruction d hd he A Q J rfl
  · intro i hi
    rw [coeff_sub,coeff_one]
    by_cases hz : i = 0
    · subst i
      rw [if_pos rfl]
      have := below 0 (by omega)
      omega
    · rw [if_neg hz,sub_zero]
      have := below i (by omega)
      have := low i (by omega) hi
      omega
  · have := below (2*d-1) (by omega)
    omega

theorem exclude_proper_offset (j k N s d : ℕ) (eN : N = 2^j) (es : s = 2^k)
    (kp : 2 ≤ k) (lt : 2*s < N) (pd : 0 < d) (ds : d < s)
    (f : ℤ[X]) (hf : f.Monic) (df : f.natDegree = d) :
    ¬ f ∣ ∑ i ∈ range (N+s+1), C (((N+s-i).centralBinom:ℤ)^2) * X^i := by
  intro div
  obtain ⟨A,W,D,_,_,wc,eq,_⟩ := lift_mod64 (N+s) d pd (by omega) f hf df div
  obtain ⟨early,z,low,last⟩ := dyadic_pattern j k N s eN es kp lt W wc
  have ps : 0 < s := by omega
  have up : ∀ i < s, (4:ℤ) ∣ W.coeff i := by
    intro i hi
    have e := early i (by omega)
    rw [coeff_sub,coeff_X_pow,if_neg hi.ne,sub_zero] at e
    exact e
  have odd : ¬ (2:ℤ) ∣ W.coeff s := by
    have e := early s (by omega)
    rw [coeff_sub,coeff_X_pow,if_pos rfl] at e
    omega
  have half := only_half s N d (by omega) pd ds W A D up odd (by omega) eq
  have dv : 4 ∣ s := by rw [es];exact pow_dvd_pow 2 kp
  have he : Even d := even_iff_two_dvd.mpr (by omega)
  rw [show N+s-2*d = N by omega] at eq
  rw [← half] at early low last
  rw [show 2*d/2=d by omega] at low
  exact offset_half_impossible d N (by omega) he (by omega) W A D eq
    (by rw [show 4*d=2*(2*d) by omega];exact early) z low last

theorem same_degree_exclusion (r a s : ℕ) (hs : 0 < s) (bd : s ≤ 2^a)
    (hj : 2*a+4 ≤ r+1) (lt : s < 2^r)
    (f : ℤ[X]) (hf : f.Monic) (df : f.natDegree = s)
    (bound : (f.coeff (s-1)).natAbs < 16*s) :
    ¬ f ∣ ∑ i ∈ range (2^(r+1)+s+1), C (((2^(r+1)+s-i).centralBinom:ℤ)^2) * X^i := by
  intro div
  have size : 2*s < 2^(r+1) := by rw [pow_succ'];omega
  obtain ⟨A,W,D,hA,_,wc,eq,_⟩ := lift_mod64 (2^(r+1)+s) s hs (by omega) f hf df div
  obtain ⟨early,odd⟩ := first_binary r s (by omega) W wc
  rw [pow_succ'] at eq
  have low := small_factor_two (2^r) s s lt le_rfl W A D early odd eq
  have four : ∀ i < s, (4:ℤ) ∣ f.coeff i := by
    intro i hi
    rw [hA,coeff_add,coeff_X_pow,if_neg hi.ne,zero_add,coeff_ofNat_mul]
    have := low i (by omega)
    omega
  exact exclude_full_offset (r+1) a s _ rfl hs bd hj size f hf df four bound div

/-- Degree equals the offset. Only the range above the trace bound remains. -/
def H1 : Prop :=
  ∀ n d r s : ℕ, 1024 ≤ n → n = 2^(r+1)+s → 3 ≤ s → s < 2^(r+1) →
    Even d → 4 ≤ d → d ≤ n/2 → d < 2^r → d = s → r+1 < 2*Nat.clog 2 s + 4 →
    ∀ A : ℤ[X], A.natDegree < d →
    (∀ i : ℕ, i+s < 2*d → 2 ∣ A.coeff i) →
    let f := X^d + 2*A
    (∀ i < d, (f.coeff i).natAbs < d.choose i * 16^(d-i)) →
    0 < f.coeff 0 → f.coeff 0 ∣ (n.centralBinom:ℤ)^2 →
    ∀ D : (ZMod 16)[X], D.natDegree < n-d →
    (∀ i < n, (((n-i).centralBinom^2 / 4 : ℕ) : ZMod 16) =
      (X^d*D-X^(n-2*d)*(A.map (Int.castRingHom (ZMod 16)))^2 +
        2*(A.map (Int.castRingHom (ZMod 16)))*D).coeff i) →
    ∃ p : ℕ, p.Prime ∧ ¬ f.map (Int.castRingHom (ZMod p)) ∣
      ∑ i ∈ range (n+1), C (((n-i).centralBinom:ZMod p)^2) * X^i

/-- A strictly smaller degree. Small dyadic offsets have been removed. -/
def H2 : Prop :=
  ∀ n d r s : ℕ, 1024 ≤ n → n = 2^(r+1)+s → 3 ≤ s → s < 2^(r+1) →
    Even d → 4 ≤ d → d ≤ n/2 → d < 2^r → d < s →
    (s < 2^r → ¬ ∃ k : ℕ, s = 2^k) →
    ∀ A : ℤ[X], A.natDegree < d →
    (∀ i : ℕ, i+s < 2*d → 2 ∣ A.coeff i) →
    let f := X^d + 2*A
    (∀ i < d, (f.coeff i).natAbs < d.choose i * 16^(d-i)) →
    0 < f.coeff 0 → f.coeff 0 ∣ (n.centralBinom:ℤ)^2 →
    ∀ D : (ZMod 16)[X], D.natDegree < n-d →
    (∀ i < n, (((n-i).centralBinom^2 / 4 : ℕ) : ZMod 16) =
      (X^d*D-X^(n-2*d)*(A.map (Int.castRingHom (ZMod 16)))^2 +
        2*(A.map (Int.castRingHom (ZMod 16)))*D).coeff i) →
    ∃ p : ℕ, p.Prime ∧ ¬ f.map (Int.castRingHom (ZMod p)) ∣
      ∑ i ∈ range (n+1), C (((n-i).centralBinom:ZMod p)^2) * X^i


theorem main : H1 → H2 → OMA.R_OeisA115257_conjecture_R1_H1_R1_H2_R2_H2_R1.H1 := by
  intro same smaller n d r s hn en pos cap even hd size lt ds A da low f box pc c D dD red
  let F := ∑ i ∈ range (n+1), C (((n-i).centralBinom:ℤ)^2) * X^i
  obtain ⟨hf,df⟩ := degree_candidate d A da
  change f.Monic at hf
  change f.natDegree = d at df
  by_cases div : f ∣ F
  case neg =>
    obtain ⟨p,hp,no⟩ := missing_prime f F hf div
    refine ⟨p,hp,?_⟩
    simpa [F,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow] using no
  dsimp only [F] at div
  rw [en] at div
  rcases ds.eq_or_lt with e|less
  · have cut : r+1 < 2*Nat.clog 2 s + 4 := by
      by_contra! h
      have trace := box_trace d (by omega) f box
      rw [e] at trace
      exact same_degree_exclusion r _ s (by omega) (Nat.le_pow_clog (by decide) s)
        h (by omega) f hf (df.trans e) trace div
    exact same n d r s hn en pos cap even hd size lt e cut A da low box pc c D dD red
  · have nd : s < 2^r → ¬ ∃ k : ℕ, s = 2^k := by
      rintro small ⟨k,ek⟩
      have kp : 2 ≤ k := by
        by_contra! h
        interval_cases k <;> norm_num at ek <;> omega
      exact exclude_proper_offset (r+1) k _ s d rfl ek kp (by rw [pow_succ'];omega)
        (by omega) less f hf df div
    exact smaller n d r s hn en pos cap even hd size lt less nd A da low box pc c D dD red

end OMA.R_OeisA115257_conjecture_R1_H1_R1_H2_R2_H2_R1_H1_R1
