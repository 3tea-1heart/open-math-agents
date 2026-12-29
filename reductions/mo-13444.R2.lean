import OMAStatements.S_mo_13444
import Mathlib

/-!
Source: https://mathoverflow.net/questions/13444
Statement by @shc261392. The elementary correction lemmas below are adapted
from @KoaOkano's R1, PR #115229, under the repository's Apache 2.0 license.
Credit: Justin Dehorty (@jdehorty), with OpenAI Codex assistance.
Number Rosette (https://doi.org/10.5281/zenodo.24490947) separates visiting
-3 in the orbit of 2 from the increase in period when lifting to p².
Compare the two populations on a common logarithmic weight. The required
overlap follows without assuming independence or finitely many obstructions.
H1 is the orbit-density input suggested by Moree and Stevenhagen
(arXiv:math/9912250). H2 is a weighted estimate motivated by Ogarko
(arXiv:2612.36233v2, Theorem 1.2). Both are left as explicit hypotheses.
-/

namespace OMA.R_mo_13444_R2
open Filter Finset
open scoped Classical

private theorem divides_iff (p n : ℕ) :
    p ∣ 2^n+3 ↔ (2 : ZMod p)^n = -3 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact add_eq_zero_iff_eq_neg

private theorem cast_small_ne {p a : ℕ} (ha : 0 < a) (hap : a < p) :
    (a : ZMod p) ≠ 0 :=
  fun h => (Nat.not_dvd_of_pos_of_lt ha hap) ((ZMod.natCast_eq_zero_iff a p).mp h)

private theorem fermat (p : ℕ) [hp : Fact p.Prime] {a : ZMod p} (h : a ≠ 0) :
    a^(p-1) = 1 := by
  apply mul_right_cancel₀ h
  rw [← pow_succ, one_mul, Nat.sub_add_cancel hp.out.one_le, ZMod.pow_card]

private theorem integer_witness {p : ℕ} {a b : ℤ}
    (h : (a : ZMod p) = (b : ZMod p)) : ∃ t : ℤ, a = b + (p : ℤ)*t := by
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub b a p).mp h.symm
  exact ⟨t, by linarith only [ht]⟩

private theorem square_characteristic (p : ℕ) : (p : ZMod (p^2)) ^ 2 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

private theorem cast_square_zero (p : ℕ) (t : ℤ) :
    ((p : ZMod (p^2)) * (t : ZMod (p^2))) ^ 2 = 0 := by
  rw [mul_pow, square_characteristic, zero_mul]

private theorem pow_linear_one_more {R : Type*} [CommRing R] (x u : R)
    (hu : u*u = 0) (k : ℕ) :
    (x+u)^(k+1) = x^(k+1) + (↑(k+1) : R)*x^k*u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (x+u) (k+1), ih, pow_succ x (k+1), pow_succ x k]
    push_cast
    linear_combination (norm := ring) ((k : R)+1)*x^k*hu

private theorem pow_linear {R : Type*} [CommRing R] (x u : R) (hu : u^2 = 0) (k : ℕ) :
    (x+u)^k = x^k + (k : R)*x^(k-1)*u := by
  cases k with
  | zero => simp
  | succ k => exact pow_linear_one_more x u (by simpa only [pow_two] using hu) k

private theorem two_ne {p : ℕ} (pgt : 3 < p) : (2 : ZMod p) ≠ 0 := by
  simpa only [Nat.cast_two] using cast_small_ne (a := 2) (by decide) (by omega : 2 < p)

private theorem neg_three_ne {p : ℕ} (pgt : 3 < p) : (-3 : ZMod p) ≠ 0 := by
  have h : (3 : ZMod p) ≠ 0 := by
    simpa using cast_small_ne (a := 3) (by decide) pgt
  exact neg_ne_zero.mpr h

private theorem lift_by_correction {p : ℕ} (pgt : 3 < p) [Fact p.Prime] {n : ℕ}
    (hn : (2 : ZMod p)^n = -3) (hnw : ((2 : ℤ) : ZMod (p^2)) ^ (p-1) ≠ 1) :
    ∃ m, (2 : ZMod (p^2))^m = -3 := by
  obtain ⟨r, hr⟩ := integer_witness (p := p) (a := (2:ℤ)^n) (b := -3) (by simpa using hn)
  have ff := fermat p (two_ne pgt)
  obtain ⟨t, ht⟩ := integer_witness (p := p) (a := (2:ℤ)^(p-1)) (b := 1) (by simpa using ff)
  have tne : (t : ZMod p) ≠ 0 := by
    intro tzero
    obtain ⟨j, hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd t p).mp tzero
    have eq : (2:ℤ)^(p-1) = 1 + (p : ℤ)^2*j := by rw [ht, hj]; ring
    apply hnw
    have ce := congrArg (Int.castRingHom (ZMod (p^2))) eq
    simpa [square_characteristic p] using ce
  let z : ZMod p := -(r : ZMod p)/((-3 : ZMod p) * (t : ZMod p))
  let k : ℕ := z.val
  have hk : (k : ZMod p) = z := ZMod.natCast_zmod_val z
  have coefficient : ((r + (k : ℤ)*(-3)*t : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hk]
    have nz := mul_ne_zero (neg_three_ne pgt) tne
    have hz : z * ((-3 : ZMod p) * (t : ZMod p)) = -(r : ZMod p) :=
      div_mul_cancel₀ _ nz
    rw [mul_assoc, hz, add_neg_cancel]
  obtain ⟨j, hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp coefficient
  let R := ZMod (p^2)
  have Hn : (2 : R)^n = -3 + (p : R)*(r : R) := by
    simpa using congrArg (Int.castRingHom R) hr
  have Ht : (2 : R)^(p-1) = 1 + (p : R)*(t : R) := by
    simpa using congrArg (Int.castRingHom R) ht
  have Hj : (r : R) + (k : R)*(-3)*(t : R) = (p : R)*(j : R) := by
    have hc : (r : R) + -((k : R)*3*(t : R)) = (p : R)*(j : R) := by
      simpa using congrArg (Int.castRingHom R) hj
    linear_combination (norm := ring) hc
  refine ⟨n+(p-1)*k, ?_⟩
  change (2 : R)^(n+(p-1)*k) = -3
  rw [pow_add, pow_mul, Hn, Ht, pow_linear 1 _ (cast_square_zero p t), one_pow, one_pow, mul_one]
  calc
    (-3 + (p : R)*(r : R)) * (1+(k : R)*((p:R)*(t:R))) =
      -3 + (p:R)*((r:R)+(k:R)*(-3)*(t:R)) := by
        linear_combination (norm := ring) ((r:R)*(k:R)*(t:R)) * square_characteristic p
    _ = -3 := by rw [Hj, ← mul_assoc, ← pow_two, square_characteristic, zero_mul, add_zero]

def H1 : Prop :=
  let ind (P : ℕ → Prop) (i : ℕ) : ℝ := if P i then 1 else 0
  ∀ᶠ n : ℕ in atTop, (55015/100000 : ℝ) *
    (∑ p ∈ range (n+1), ind Nat.Prime p) ≤
    ∑ p ∈ range (n+1), ind (fun r => 3 < r ∧ r.Prime ∧ ∃ k : ℕ, r ∣ 2^k+3) p

def H2 : Prop :=
  let ind (P : ℕ → Prop) (i : ℕ) : ℝ := if P i then 1 else 0
  ∀ᶠ n : ℕ in atTop, (47458/100000 : ℝ) * Real.log n ≤
    ∑ p ∈ range (n+1), ind (fun r => r.Prime ∧ 2 < r ∧
      ((2 : ℤ) : ZMod (r^2))^(r-1) ≠ 1) p * (Real.log p / p)

theorem main : H1 → H2 → type_of% @OMA.S_mo_13444.main := by
  intro orbitCount goodWeight
  classical
  let w (n : ℕ) : ℝ := Real.log n / n

  have w_nonneg (n : ℕ) : 0 ≤ w n := by
    rcases n.eq_zero_or_pos with h|h
    · simp [h,w]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))) (by positivity)

  have w_anti {n : ℕ} (hn : 3 ≤ n) : w (n+1) ≤ w n := by
    have hx : Real.exp 1 ≤ (n : ℝ) := by
      have h : (3:ℝ) ≤ n := by exact_mod_cast hn
      linarith [Real.exp_one_lt_d9]
    have hs : (n:ℝ) ≤ ((n+1:ℕ) : ℝ) := by norm_cast; omega
    exact Real.log_div_self_antitoneOn hx (hx.trans hs) hs

  let total (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n+1), f i
  let wt (f : ℕ → ℝ) (n : ℕ) := total (fun i => f i * w i) n


  let ind (P : ℕ → Prop) (i : ℕ) : ℝ := if P i then 1 else 0

  have weight_prime (n : ℕ) (hn : 1 ≤ n) :
      wt (ind Nat.Prime) n ≤ Real.log n + Real.log 4 := by
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have fac : n.factorial.primeFactors = Nat.primesLE n := by
      ext q
      rw [Nat.mem_primeFactors, Nat.mem_primesLE]
      exact ⟨fun h => ⟨h.1.dvd_factorial.mp h.2.1, h.1⟩,
        fun h => ⟨h.2, h.2.dvd_factorial.mpr h.1, Nat.factorial_ne_zero _⟩⟩
    have he : (∏ p ∈ Nat.primesLE n, (p:ℝ)^(n.factorial.factorization p)) =
        (n.factorial:ℝ) := by
      rw [← fac]
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero n)).symm
    have hlog : (∑ p ∈ Nat.primesLE n, (n.factorial.factorization p:ℝ) * Real.log p)
          ≤ (n:ℝ)*Real.log n := by
      have hne : ∀ p ∈ Nat.primesLE n, (p:ℝ)^(n.factorial.factorization p) ≠ 0 := by
        intro p hp
        exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).ne_zero)
      have h := Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos n))
        (show (n.factorial : ℝ) ≤ (n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n)
      rw [← he,Real.log_prod hne, Real.log_pow] at h
      simp only [Real.log_pow] at h
      exact h
    have hθ : (∑ p ∈ Nat.primesLE n, Real.log p) ≤ Real.log 4 * (n:ℝ) := by
      rw [← Chebyshev.theta_eq_sum_primesLE_log]
      exact Chebyshev.theta_le_log4_mul_x hn'.le
    have hi (p : ℕ) (hp : p ∈ Nat.primesLE n) :
        (n:ℝ)*w p ≤ (n.factorial.factorization p:ℝ) * Real.log p + Real.log p := by
      have pp := Nat.prime_of_mem_primesLE hp
      have hp' : (0:ℝ) < p := by exact_mod_cast pp.pos
      have he1 : n / p ≤ n.factorial.factorization p := by
        rw [Nat.factorization_factorial pp (b:=Nat.log p n+2) (by omega)]
        simpa using (Finset.single_le_sum (f:=fun j => n / p^j)
          (fun i _ => Nat.zero_le _) (show 1 ∈ Ico 1 (Nat.log p n+2) by simp))
      have hfloor : n < (n/p+1)*p := by
        have h₁ := Nat.mod_add_div n p
        have h₂ := Nat.mod_lt n pp.pos
        rw [add_mul,one_mul,mul_comm]
        omega
      have hd : (n:ℝ)/p ≤ (n.factorial.factorization p:ℝ) + 1 := by
        rw [div_le_iff₀ hp']
        exact_mod_cast (hfloor.le.trans (Nat.mul_le_mul_right p (Nat.succ_le_succ he1)))
      have hx := mul_le_mul_of_nonneg_right hd
        (Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast pp.one_lt.le))
      unfold w
      rw [show (n:ℝ)*(Real.log p / p) = (n:ℝ)/p * Real.log p by ring]
      simpa only [add_mul,one_mul] using hx
    have hsum : wt (ind Nat.Prime) n = ∑ p ∈ Nat.primesLE n, w p := by
      rw [Nat.primesLE_eq_filter_range, sum_filter]
      simp [wt,total,ind,ite_mul]
    rw [hsum,← mul_le_mul_iff_right₀ hn',mul_sum]
    have h := sum_le_sum hi
    rw [Finset.sum_add_distrib] at h
    linarith


  have transfer (f : ℕ → ℝ) (h : ∀ᶠ n in atTop, total f n ≤ 0) :
      ∃ C : ℝ, ∀ᶠ n in atTop, wt f n ≤ C := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 h
    let a := max N 3
    let t (n : ℕ) := wt f n - w n * total f n
    have bound (n : ℕ) (ha : a ≤ n) : t n ≤ t a := by
      induction n, ha using Nat.le_induction with
      | base => exact le_rfl
      | succ n hna ih =>
        have hf := hN n ((le_max_left _ _).trans hna)
        have hw := w_anti ((le_max_right _ _).trans hna)
        have move : t (n+1) = t n + (w n - w (n+1)) * total f n := by
          unfold t wt total
          rw [sum_range_succ (n:=n+1),sum_range_succ (n:=n+1)]
          ring
        rw [move]
        exact (add_le_of_nonpos_right
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw) hf)).trans ih
    refine ⟨t a, ?_⟩
    filter_upwards [eventually_ge_atTop a] with n hn
    have hf := hN n ((le_max_left _ _).trans hn)
    apply le_trans _ (bound n hn)
    unfold t
    linarith [mul_nonpos_of_nonneg_of_nonpos (w_nonneg n) hf]

  let orbit (p : ℕ) : Prop := 3 < p ∧ p.Prime ∧ ∃ n : ℕ, p ∣ 2^n+3
  let good (p : ℕ) : Prop :=
    p.Prime ∧ 2 < p ∧ ((2 : ℤ) : ZMod (p^2)) ^ (p-1) ≠ 1
  let hit (p : ℕ) : Prop := p.Prime ∧ ∃ n : ℕ, p^2 ∣ 2^n+3


  have lift {p : ℕ} (ho : orbit p) (hg : good p) : hit p := by
    obtain ⟨hp,prime,n,hn⟩ := ho
    let _ : Fact p.Prime := ⟨prime⟩
    obtain ⟨m,hm⟩ := lift_by_correction hp ((divides_iff p n).mp hn) hg.2.2
    exact ⟨prime,m,(divides_iff (p^2) m).mpr hm⟩

  have hit_lower (n : ℕ) :
      wt (ind orbit) n + wt (ind good) n - wt (ind Nat.Prime) n ≤ wt (ind hit) n := by
    unfold wt total
    rw [← sum_add_distrib,← sum_sub_distrib]
    refine sum_le_sum fun p _ => ?_
    have ha : orbit p → p.Prime := fun h => h.2.1
    have hb : good p → p.Prime := fun h => h.1
    have hc : orbit p → good p → hit p := fun h k => lift h k
    rw [← add_mul,← sub_mul]
    apply mul_le_mul_of_nonneg_right _ (w_nonneg p)
    unfold ind
    split_ifs <;> norm_num <;> tauto

  have ha : ∀ᶠ n in atTop, (55015/100000 : ℝ) * total (ind Nat.Prime) n ≤ total (ind orbit) n := by
    simpa only [H1, total, ind, orbit] using orbitCount
  have hb : ∀ᶠ n : ℕ in atTop, (47458/100000 : ℝ) * Real.log n ≤ wt (ind good) n := by
    simpa only [H2, wt, total, ind, good, w] using goodWeight
  have weighted :
      ∀ᶠ n : ℕ in atTop, (2471/100000 : ℝ) * Real.log n ≤ wt (ind hit) n := by
    let D := (55015/100000 : ℝ)
    let f (p : ℕ) := D * ind Nat.Prime p - ind orbit p
    have hf : ∀ᶠ n in atTop, total f n ≤ 0 := by
      filter_upwards [ha] with n hn
      unfold total
      simp only [f,sum_sub_distrib,← mul_sum]
      exact sub_nonpos.mpr hn
    obtain ⟨C,hC⟩ := transfer f hf
    have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hC,hb,eventually_ge_atTop 1,
      hl.eventually (eventually_ge_atTop (100000*(C+Real.log 4)))] with n hu hv hn hx
    have e : wt f n = D * wt (ind Nat.Prime) n - wt (ind orbit) n := by
      simp only [wt,total,f,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]
    rw [e] at hu
    change 100000*(C+Real.log 4) ≤ Real.log n at hx
    have hc := weight_prime n hn
    have hn0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    unfold D at hu
    apply le_trans _ (hit_lower n)
    linarith

  intro h
  change {p : ℕ | hit p}.Finite at h
  obtain ⟨B,hB⟩ := h.bddAbove
  let C := wt (ind hit) B
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n,hlo,hge,hgt⟩ := ((weighted).and
    ((eventually_ge_atTop B).and
      (hl.eventually (eventually_gt_atTop (100000 * C / 2471))))).exists
  have he : C = wt (ind hit) n := by
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hge))
    intro p _ hp
    have hx : ¬hit p := by
      intro hy
      exact hp (mem_range.mpr (Nat.lt_succ_of_le (hB (show p ∈ {x : ℕ | hit x} from hy))))
    simp [ind,hx]
  rw [← he] at hlo
  change 100000 * C / 2471 < Real.log n at hgt
  linarith

end OMA.R_mo_13444_R2
