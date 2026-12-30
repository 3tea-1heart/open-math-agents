import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1

-- Reduction OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1 of step OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1
-- Credit: @a458312

/-!
Normalize the odd fourth-power branch to an integer product problem.
For any fixed support size, every variable on the support is effectively
bounded. In particular the five-prime leaves require only finite search.
The threshold estimate often gives substantially smaller boxes than the
uniform height bound. It applies at every intermediate threshold.

For support size five we prove that either 5 or 7 is present. The case
where both occur has only four patterns for the first exponents. The other
two leaves separate the two possible small divisors. The fourth leaf has
larger support. The residue restrictions and bounds hold in all four cases.
-/

namespace OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

open Finset
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop := ∀ (s : Finset ℕ) (e : ℕ → ℕ),
  s.card = 5 → 3 ∈ s → 5 ∈ s → 7 ∈ s →
  (e 3 = 4 ∨ e 3 = 8 ∧ e 5 = 8 ∧ (e 7 = 12 ∨ e 7 = 24 ∨ e 7 = 36)) →
  (∀ p ∈ s, p.Prime ∧ Odd p ∧ 0 < e p ∧ 4 ∣ e p) →
  (∀ p ∈ s, p ≠ 3 → e p % 12 = 0 ∨ (e p % 12 = 8 ∧ p % 9 ≠ 7)) →
  Odd (s.filter fun p => e p % 12 = 8 ∧
    (p % 9 = 1 ∨ p % 9 = 2 ∨ p % 9 = 5 ∨ p % 9 = 8)).card →
  (∏ p ∈ s, (e p/2+1))%8 = 1 →
  let d := s.card*(6^s.card-1)
  let r := ∏ p ∈ s, p
  let f := ∏ p ∈ s, (p-1)
  let n := ∏ p ∈ s, p^e p
  let k := 3*s.card*(∏ p ∈ s, (e p+1))*f^2
  let c := 5^(s.card-1)
  2*f < r →
  n < 3^(2*(Nat.log 3 (3*d)+1)*d) →
  n ≤ k^(2^s.card-1) →
  (∃ p ∈ s, p^e p ≤ k) →
  (∀ p ∈ s, r*(c-(p-1)) ≤ c*(r-2*f)*p*(e p+1)) →
  (∀ t : ℕ, (∃ p ∈ s, t ≤ p^e p) →
    t ≤ 3*s.card*(∏ p ∈ s, if t ≤ p then e p+1
        else if t ≤ p^e p then (e p+1)*(p-1)^2 else (e p+1)*p^e p)) →
  (∏ p ∈ s, ∑ i ∈ range (e p+1), p^i*(i+1)) +
  (∏ p ∈ s, ∑ i ∈ range (e p+1), p^i) ≠ 2*(∏ p ∈ s, (e p+1)*p^e p)

def H2 : Prop := ∀ (s : Finset ℕ) (e : ℕ → ℕ),
  s.card = 5 → 3 ∈ s → 5 ∈ s → 7 ∉ s →
  (∀ p ∈ s, p.Prime ∧ Odd p ∧ 0 < e p ∧ 4 ∣ e p) →
  (∀ p ∈ s, p ≠ 3 → e p % 12 = 0 ∨ (e p % 12 = 8 ∧ p % 9 ≠ 7)) →
  Odd (s.filter fun p => e p % 12 = 8 ∧
    (p % 9 = 1 ∨ p % 9 = 2 ∨ p % 9 = 5 ∨ p % 9 = 8)).card →
  (∏ p ∈ s, (e p/2+1))%8 = 1 →
  let d := s.card*(6^s.card-1)
  let r := ∏ p ∈ s, p
  let f := ∏ p ∈ s, (p-1)
  let n := ∏ p ∈ s, p^e p
  let k := 3*s.card*(∏ p ∈ s, (e p+1))*f^2
  let c := 5^(s.card-1)
  2*f < r →
  n < 3^(2*(Nat.log 3 (3*d)+1)*d) →
  n ≤ k^(2^s.card-1) →
  (∃ p ∈ s, p^e p ≤ k) →
  (∀ p ∈ s, r*(c-(p-1)) ≤ c*(r-2*f)*p*(e p+1)) →
  (∀ t : ℕ, (∃ p ∈ s, t ≤ p^e p) →
    t ≤ 3*s.card*(∏ p ∈ s, if t ≤ p then e p+1
        else if t ≤ p^e p then (e p+1)*(p-1)^2 else (e p+1)*p^e p)) →
  (∏ p ∈ s, ∑ i ∈ range (e p+1), p^i*(i+1)) +
  (∏ p ∈ s, ∑ i ∈ range (e p+1), p^i) ≠ 2*(∏ p ∈ s, (e p+1)*p^e p)

def H3 : Prop := ∀ (s : Finset ℕ) (e : ℕ → ℕ),
  s.card = 5 → 3 ∈ s → 7 ∈ s → 5 ∉ s →
  s ≠ {3,7,19,23,29} → s ≠ {3,7,17,19,53} →
  (∀ p ∈ s, p.Prime ∧ Odd p ∧ 0 < e p ∧ 4 ∣ e p) →
  (∀ p ∈ s, p ≠ 3 → e p % 12 = 0 ∨ (e p % 12 = 8 ∧ p % 9 ≠ 7)) →
  Odd (s.filter fun p => e p % 12 = 8 ∧
    (p % 9 = 1 ∨ p % 9 = 2 ∨ p % 9 = 5 ∨ p % 9 = 8)).card →
  (∏ p ∈ s, (e p/2+1))%8 = 1 →
  let d := s.card*(6^s.card-1)
  let r := ∏ p ∈ s, p
  let f := ∏ p ∈ s, (p-1)
  let n := ∏ p ∈ s, p^e p
  let k := 3*s.card*(∏ p ∈ s, (e p+1))*f^2
  let c := 5^(s.card-1)
  2*f < r →
  n < 3^(2*(Nat.log 3 (3*d)+1)*d) →
  n ≤ k^(2^s.card-1) →
  (∃ p ∈ s, p^e p ≤ k) →
  (∀ p ∈ s, r*(c-(p-1)) ≤ c*(r-2*f)*p*(e p+1)) →
  (∀ t : ℕ, (∃ p ∈ s, t ≤ p^e p) →
    t ≤ 3*s.card*(∏ p ∈ s, if t ≤ p then e p+1
        else if t ≤ p^e p then (e p+1)*(p-1)^2 else (e p+1)*p^e p)) →
  (∏ p ∈ s, ∑ i ∈ range (e p+1), p^i*(i+1)) +
  (∏ p ∈ s, ∑ i ∈ range (e p+1), p^i) ≠ 2*(∏ p ∈ s, (e p+1)*p^e p)

def H4 : Prop := ∀ (s : Finset ℕ) (e : ℕ → ℕ),
  6 ≤ s.card → 3 ∈ s →
  (5 ∈ s → 7 ∈ s →
    e 3 = 4 ∨ e 3 = 8 ∧ e 5 = 8 ∧ (e 7 = 12 ∨ e 7 = 24 ∨ e 7 = 36)) →
  (∀ p ∈ s, p.Prime ∧ Odd p ∧ 0 < e p ∧ 4 ∣ e p) →
  (∀ p ∈ s, p ≠ 3 → e p % 12 = 0 ∨ (e p % 12 = 8 ∧ p % 9 ≠ 7)) →
  Odd (s.filter fun p => e p % 12 = 8 ∧
    (p % 9 = 1 ∨ p % 9 = 2 ∨ p % 9 = 5 ∨ p % 9 = 8)).card →
  (∏ p ∈ s, (e p/2+1))%8 = 1 →
  let d := s.card*(6^s.card-1)
  let r := ∏ p ∈ s, p
  let f := ∏ p ∈ s, (p-1)
  let n := ∏ p ∈ s, p^e p
  let k := 3*s.card*(∏ p ∈ s, (e p+1))*f^2
  let c := 5^(s.card-1)
  2*f < r →
  n < 3^(2*(Nat.log 3 (3*d)+1)*d) →
  n ≤ k^(2^s.card-1) →
  (∃ p ∈ s, p^e p ≤ k) →
  (∀ p ∈ s, r*(c-(p-1)) ≤ c*(r-2*f)*p*(e p+1)) →
  (∀ t : ℕ, (∃ p ∈ s, t ≤ p^e p) →
    t ≤ 3*s.card*(∏ p ∈ s, if t ≤ p then e p+1
        else if t ≤ p^e p then (e p+1)*(p-1)^2 else (e p+1)*p^e p)) →
  (∏ p ∈ s, ∑ i ∈ range (e p+1), p^i*(i+1)) +
  (∏ p ∈ s, ∑ i ∈ range (e p+1), p^i) ≠ 2*(∏ p ∈ s, (e p+1)*p^e p)

lemma tau_product {n : ℕ} (hn : n ≠ 0) :
    σ 0 n = ∏ p ∈ n.primeFactors, (n.factorization p+1) := by
  simp [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]

lemma multiples {n : ℕ} (hf : ∃ k : ℕ, k^4 = n) (p : ℕ) : 4 ∣ n.factorization p := by
  obtain ⟨k,rfl⟩ := hf
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  exact dvd_mul_right _ _

lemma append_sums (p h k : ℕ) :
    (∑ i ∈ range (h+k), p^i) = (∑ i ∈ range h, p^i) + p^h*(∑ i ∈ range k, p^i) ∧
    (∑ i ∈ range (h+k), p^i*(i+1)) = (∑ i ∈ range h, p^i*(i+1)) +
      p^h*((∑ i ∈ range k, p^i*(i+1))+h*(∑ i ∈ range k, p^i)) := by
  rw [sum_range_add,sum_range_add]
  constructor
  · rw [mul_sum]
    simp_rw [pow_add]
  · rw [mul_sum,← sum_add_distrib,mul_sum]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [pow_add]
    ring

lemma sum_identity {n : ℕ} (hn : n ≠ 0) (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
    (∏ p ∈ n.primeFactors, ∑ i ∈ range (n.factorization p+1), p^i*(i+1)) +
      (∏ p ∈ n.primeFactors, ∑ i ∈ range (n.factorization p+1), p^i) =
      2*n*(∏ p ∈ n.primeFactors, (n.factorization p+1)) := by
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)

  let geom (p h : ℕ) := ∑ i ∈ range h, p^i

  have moment_product {n : ℕ} (hn : n ≠ 0) :
      (∑ d ∈ n.divisors, d * σ 0 d) =
        ∏ p ∈ n.primeFactors, moment p (n.factorization p+1) := by
    let f := ArithmeticFunction.zeta * (ArithmeticFunction.id.pmul (σ 0))
    have hm : IsMultiplicative f :=
      isMultiplicative_zeta.mul (isMultiplicative_id.pmul isMultiplicative_sigma)
    have he (m : ℕ) : f m = ∑ d ∈ m.divisors, d * σ 0 d := by
      simp only [f,zeta_mul_apply,pmul_apply,id_apply]
    rw [← he,hm.multiplicative_factorization _ hn]
    refine prod_congr n.support_factorization ?_
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    change f (p ^ n.factorization p) = ∑ i ∈ range (n.factorization p+1), p^i*(i+1)
    rw [he,Nat.divisors_prime_pow pp,Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i _
    simp [sigma_zero_apply,Nat.divisors_prime_pow pp]

  have sigma_product {n : ℕ} (hn : n ≠ 0) :
      σ 1 n = ∏ p ∈ n.primeFactors, geom p (n.factorization p+1) := by
    simp only [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn,
      mul_one,geom]

  -- The proper divisor split is also used in the parent reduction, a_eq_sigma_iff.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/eb74912043ce2329f3881289b7e88fd0ea7bb917/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.lean
  have identity {n : ℕ} (hn : n ≠ 0) (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
      (∏ p ∈ n.primeFactors, moment p (n.factorization p+1)) +
        (∏ p ∈ n.primeFactors, geom p (n.factorization p+1)) =
        2*n*(∏ p ∈ n.primeFactors, (n.factorization p+1)) := by
    rw [← moment_product hn,← sigma_product hn,← tau_product hn,
      ← Nat.cons_self_properDivisors hn,Finset.sum_cons]
    unfold OeisA245212.a at ha
    have e (d : ℕ) : d.divisors.card = σ 0 d := by simp [sigma_zero_apply]
    simp_rw [e] at ha
    zify
    rw [mul_assoc]
    omega
  exact identity hn ha

lemma z3 (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = -1 := by
  revert a
  decide

lemma cast_three : ((3:ℕ) : ZMod 3) = 0 := by decide

lemma three_zero : (3:ZMod 3) = 0 := by decide

lemma two_squared : (2:ZMod 3)*2 = 1 := by decide

lemma slope {p : ℕ} (hp : (p : ZMod 3) = 1) (t : ℕ) :
    ∃ z : ℕ, p^t = 3*z+1 ∧ (z : ZMod 3) = t*((p/3 : ℕ) : ZMod 3) := by
  have pm : p % 3 = 1 := by
    have := congrArg ZMod.val hp
    simpa [ZMod.val_natCast,show (1 : ZMod 3).val = 1 by decide] using this
  have u : p = 3*(p/3)+1 := by omega
  induction t with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ t ih =>
    obtain ⟨z,hz,hz'⟩ := ih
    refine ⟨3*z*(p/3)+z+p/3,?_,?_⟩
    · rw [pow_succ,hz]
      conv_lhs => rhs; rw [u]
      ring
    · push_cast
      rw [three_zero,hz']
      ring

-- Divide both sums by a suitable common divisor of the length before reducing.
set_option maxHeartbeats 3200000 in
lemma mod_three {n : ℕ} (hn : n ≠ 0) (h3 : 3 ∣ n) (hf : ∃ k : ℕ, k^4 = n)
    (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
    (∀ p ∈ n.primeFactors, p ≠ 3 →
      n.factorization p % 12 = 0 ∨ (n.factorization p % 12 = 8 ∧ p % 9 ≠ 7)) ∧
    Odd (n.primeFactors.filter fun p => n.factorization p % 12 = 8 ∧
      (p % 9 = 1 ∨ p % 9 = 2 ∨ p % 9 = 5 ∨ p % 9 = 8)).card := by
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)

  let geom (p h : ℕ) := ∑ i ∈ range h, p^i

  let phase (p h : ℕ) : ZMod 3 :=
    if (p : ZMod 3) = 0 then 1
    else if (p : ZMod 3) = 1 ∧ (h : ZMod 3) = 0 then 2 - ((p/3 : ℕ) : ZMod 3)
    else 2*((h : ZMod 3)+1)

  let Regular (a b m : ℕ) (u : ZMod 3) : Prop :=
    ∃ d x y : ℕ, d ∣ m ∧ a = d*x ∧ b = d*y ∧ (y : ZMod 3) ≠ 0 ∧
      (x : ZMod 3) = u*(y : ZMod 3)

  have regular_of_unit {a b m : ℕ} {u : ZMod 3} (hb : (b : ZMod 3) ≠ 0)
      (h : (a : ZMod 3) = u*(b : ZMod 3)) : Regular a b m u :=
    ⟨1,a,b,one_dvd m,(one_mul a).symm,(one_mul b).symm,hb,h⟩

  have regular_mul {a b m c d n : ℕ} {u v : ZMod 3}
      (h : Regular a b m u) (g : Regular c d n v) :
      Regular (a*c) (b*d) (m*n) (u*v) := by
    obtain ⟨t,x,y,ht,rfl,rfl,hy,hx⟩ := h
    obtain ⟨r,z,w,hr,rfl,rfl,hw,hz⟩ := g
    refine ⟨t*r,x*z,y*w,mul_dvd_mul ht hr,by ring,by ring,?_,?_⟩
    · rw [Nat.cast_mul]
      exact mul_ne_zero hy hw
    · rw [Nat.cast_mul,Nat.cast_mul,hx,hz]
      ring

  have append (p h k : ℕ) :
      geom p (h+k) = geom p h + p^h*geom p k ∧
      moment p (h+k) = moment p h + p^h*(moment p k+h*geom p k) := append_sums p h k

  have triple (p h : ℕ) :
      geom p (3*h) = (1+p^h+(p^h)^2)*geom p h ∧
      moment p (3*h) = (1+p^h+(p^h)^2)*moment p h + h*(p^h+2*(p^h)^2)*geom p h := by
    rw [show 3*h=h+h+h by omega,(append p (h+h) h).1,(append p (h+h) h).2,
      (append p h h).1,(append p h h).2,pow_add]
    constructor <;> ring

  have zero_sum {p : ℕ} (hp : (p : ZMod 3) = 0) (t : ℕ) :
      (geom p (t+1) : ZMod 3) = 1 ∧ (moment p (t+1) : ZMod 3) = 1 := by
    rw [Nat.add_comm t 1,(append p 1 t).1,(append p 1 t).2]
    simp [geom,moment,hp]

  have one_sum {p : ℕ} (hp : (p : ZMod 3) = 1) (t : ℕ) :
      (geom p t : ZMod 3) = (t : ZMod 3) ∧
      2*(moment p t : ZMod 3) = (t : ZMod 3)*(t+1) := by
    induction t with
    | zero => simp [geom,moment]
    | succ t ih =>
      unfold geom moment at *
      rw [sum_range_succ,sum_range_succ]
      simp only [Nat.cast_add,Nat.cast_succ,Nat.cast_mul,Nat.cast_pow]
      rw [hp,one_pow]
      constructor
      · rw [ih.1]
      · rw [mul_add,ih.2]
        ring

  have neg_sum {p : ℕ} (hp : (p : ZMod 3) = -1) (t : ℕ) :
      (geom p (2*t+1) : ZMod 3) = 1 ∧
      (moment p (2*t+1) : ZMod 3) = t+1 := by
    induction t with
    | zero => simp [geom,moment]
    | succ t ih =>
      have step : 2*(t+1)+1 = (2*t+1)+2 := by omega
      rw [step,(append p (2*t+1) 2).1,(append p (2*t+1) 2).2]
      have gp : (geom p 2 : ZMod 3) = 0 := by
        simp [geom,sum_range_succ,hp]
      have mp : (moment p 2 : ZMod 3) = -1 := by
        simp [moment,sum_range_succ,hp]
        decide
      push_cast
      rw [gp,mp,hp,pow_succ,pow_mul,neg_one_sq,one_pow,ih.1,ih.2]
      constructor <;> ring

  have plain {p h : ℕ} (hp : (p : ZMod 3) ≠ 1) (odd : Odd h) :
      Regular (moment p h) (geom p h) h (phase p h) := by
    obtain ⟨t,rfl⟩ := odd
    rcases z3 p with z|z|z
    · have w := zero_sum z (2*t)
      apply regular_of_unit
      · rw [w.1]; exact one_ne_zero
      · simp [phase,z,w.1,w.2]
    · contradiction
    · have w := neg_sum z t
      apply regular_of_unit
      · rw [w.1]; exact one_ne_zero
      · rw [w.1,w.2,mul_one]
        unfold phase
        rw [if_neg (show (p : ZMod 3) ≠ 0 from z ▸ (by decide : (-1:ZMod 3) ≠ 0)),
          if_neg (fun k => hp k.1)]
        push_cast
        have hh : ∀ s : ZMod 3, s+1 = 2*(2*s+1+1) := by decide
        exact hh _

  have phase_step {p b z : ℕ} (hp : (p : ZMod 3) = 1)
      (hz : (z : ZMod 3) = b*((p/3 : ℕ) : ZMod 3)) :
      phase p b + b*(1+5*(z : ZMod 3)) = phase p (3*b) := by
    have check : ∀ a t : ZMod 3,
        (if t = 0 then 2-a else 2*(t+1)) + t*(1+5*(t*a)) = 2-a := by decide
    unfold phase
    rw [hp,hz,Nat.cast_mul,cast_three,zero_mul]
    simpa only [one_ne_zero, if_false, true_and, and_self, if_true] using
      check ((p/3 : ℕ) : ZMod 3) b

  have inflate {p b : ℕ} (hp : (p : ZMod 3) = 1)
      (h : Regular (moment p b) (geom p b) b (phase p b)) :
      Regular (moment p (3*b)) (geom p (3*b)) (3*b) (phase p (3*b)) := by
    obtain ⟨z,e,hz⟩ := slope hp b
    let c := 1+3*(z+z^2)
    let a := 1+5*z+6*z^2
    have vc : 1+p^b+(p^b)^2 = 3*c := by rw [e]; unfold c; ring
    have va : p^b+2*(p^b)^2 = 3*a := by rw [e]; unfold a; ring
    have cc : (c : ZMod 3) = 1 := by unfold c; push_cast; rw [three_zero]; ring
    have ca : (a : ZMod 3) = 1+5*(z : ZMod 3) := by
      unfold a
      push_cast
      rw [show (6:ZMod 3)=0 by decide]
      ring
    obtain ⟨d,x,y,hd,hx,hy,ny,eq⟩ := h
    refine ⟨3*d,c*x+b*a*y,c*y,mul_dvd_mul_left _ hd,?_,?_,?_,?_⟩
    · rw [(triple p b).2,vc,va,hx,hy]; ring
    · rw [(triple p b).1,vc,hy]; ring
    · rw [Nat.cast_mul,cc,one_mul]; exact ny
    · push_cast
      rw [cc,ca,eq,← phase_step hp hz]
      ring

  have normal {p h : ℕ} (hp : (p : ZMod 3) = 1) (hh : 0 < h) :
      Regular (moment p h) (geom p h) h (phase p h) := by
    induction h using Nat.strong_induction_on with
    | h h ih =>
      by_cases v : (h : ZMod 3) = 0
      · obtain ⟨b,rfl⟩ := (ZMod.natCast_eq_zero_iff h 3).mp v
        exact inflate hp (ih b (by omega) (by omega))
      · have a := one_sum hp h
        apply regular_of_unit
        · rwa [a.1]
        · simp only [phase,hp,one_ne_zero,if_false,true_and,v,a.1]
          calc
            _ = 2*(2*(moment p h : ZMod 3)) := by rw [← mul_assoc,two_squared,one_mul]
            _ = _ := by rw [a.2]; ring

  have local_control {h : ℕ} (p : ℕ) (odd : Odd h) :
      Regular (moment p h) (geom p h) h (phase p h) := by
    by_cases hp : (p : ZMod 3) = 1
    · exact normal hp odd.pos
    exact plain hp odd

  have multiply (s : Finset ℕ) (h : ℕ → ℕ) (ho : ∀ p ∈ s, Odd (h p)) :
      Regular (∏ p ∈ s, moment p (h p)) (∏ p ∈ s, geom p (h p))
        (∏ p ∈ s, h p) (∏ p ∈ s, phase p (h p)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [prod_empty]
      exact regular_of_unit (by simp) (by simp)
    | @insert p s hp ih =>
      simp only [prod_insert hp]
      exact regular_mul (local_control p (ho p (mem_insert_self _ _)))
        (ih fun q hq => ho q (mem_insert_of_mem hq))

  have regular_minus {a b m n : ℕ} {u : ZMod 3}
      (h : Regular a b m u) (hm : 0 < m) (hn : 3 ∣ n)
      (e : a+b = 2*n*m) : u = -1 := by
    obtain ⟨d,x,y,hd,rfl,rfl,hy,hx⟩ := h
    have pos := Nat.pos_of_dvd_of_pos hd hm
    obtain ⟨z,rfl⟩ := hd
    have eq : x+y = 2*n*z := by
      apply Nat.eq_of_mul_eq_mul_left pos
      rw [mul_add,e]
      ring
    have e3 := congrArg (fun t : ℕ => (t : ZMod 3)) eq
    have h3 := (ZMod.natCast_eq_zero_iff n 3).mpr hn
    change ((↑(x+y : ℕ) : ZMod 3)) = ↑(2*n*z : ℕ) at e3
    push_cast at e3
    rw [hx,h3,mul_zero,zero_mul] at e3
    apply mul_right_cancel₀ hy
    rw [neg_one_mul]
    exact eq_neg_of_add_eq_zero_left e3

  have global_control (s : Finset ℕ) (h : ℕ → ℕ) (n : ℕ) (hn : 3 ∣ n)
      (ho : ∀ p ∈ s, Odd (h p))
      (e : (∏ p ∈ s, moment p (h p)) + (∏ p ∈ s, geom p (h p)) = 2*n*(∏ p ∈ s, h p)) :
      (∏ p ∈ s, phase p (h p)) = -1 :=
    regular_minus (multiply s h ho) (Finset.prod_pos fun p hp => (ho p hp).pos) hn e

  have all_nonzero {s : Finset ℕ} {h : ℕ → ℕ}
      (e : (∏ p ∈ s, phase p (h p)) = -1) (p : ℕ) (hp : p ∈ s) :
      phase p (h p) ≠ 0 := by
    intro z
    have ez := Finset.prod_eq_zero (f := fun q => phase q (h q)) hp z
    rw [e] at ez
    exact neg_ne_zero.mpr one_ne_zero ez

  let allowed (p e : ℕ) : Prop :=
    p % 3 = 0 ∨ e % 12 = 0 ∨ (e % 12 = 8 ∧ p % 9 ≠ 7)

  let changes (p e : ℕ) : Prop :=
    e % 12 = 8 ∧ (p % 9 = 1 ∨ p % 9 = 2 ∨ p % 9 = 5 ∨ p % 9 = 8)

  let (p e : ℕ) : Decidable (changes p e) := by unfold changes; infer_instance

  have classify (p e : ℕ) (he : 4 ∣ e)
      (hu : phase p (e+1) ≠ 0) : allowed p e ∧
      phase p (e+1) = if changes p e then -1 else 1 := by
    have tab : ∀ a : Fin 9, ∀ b : Fin 12, 4 ∣ b.val →
        phase a.val (b.val+1) ≠ 0 →
        (a.val % 3 = 0 ∨ b.val = 0 ∨ (b.val = 8 ∧ a.val ≠ 7)) ∧
        phase a.val (b.val+1) = if b.val = 8 ∧
          (a.val = 1 ∨ a.val = 2 ∨ a.val = 5 ∨ a.val = 8) then -1 else 1 := by decide
    have ha : p % 9 % 3 = p % 3 := by omega
    have hb : (p % 9 / 3) % 3 = (p/3) % 3 := by omega
    have hc : (e % 12 + 1) % 3 = (e+1) % 3 := by omega
    have cc (x y : ℕ) (h : x % 3 = y % 3) : (x : ZMod 3) = (y : ZMod 3) := by
      rw [← ZMod.natCast_mod x 3,h,ZMod.natCast_mod]
    have hu' : phase (p % 9) (e % 12 + 1) = phase p (e+1) := by
      unfold phase
      rw [cc _ _ ha,cc _ _ hb,cc _ _ hc]
    have ht := tab ⟨p % 9,by omega⟩ ⟨e % 12,by omega⟩ (show 4 ∣ e % 12 by omega)
      (hu' ▸ hu)
    simp only [ha,hu'] at ht
    exact ht

  have parity {s : Finset ℕ} {e : ℕ → ℕ} (he : ∀ p ∈ s, 4 ∣ e p)
      (hu : (∏ p ∈ s, phase p (e p+1)) = -1) :
      (∀ p ∈ s, allowed p (e p)) ∧ Odd (s.filter fun p => changes p (e p)).card := by
    have each (p : ℕ) (hp : p ∈ s) :=
      classify p (e p) (he p hp) (all_nonzero (h := fun p => e p+1) hu p hp)
    refine ⟨fun p hp => (each p hp).1,?_⟩
    have hn : (-1:ZMod 3) ^ (s.filter fun p => changes p (e p)).card = -1 := by
      rw [← Finset.prod_const, Finset.prod_filter]
      apply Eq.trans _ hu
      exact Finset.prod_congr rfl fun p hp => (each p hp).2.symm
    by_contra heven
    have ev := Nat.not_odd_iff_even.mp heven
    rw [ev.neg_one_pow] at hn
    exact (by decide : (1:ZMod 3) ≠ -1) hn

  have identity {n : ℕ} (hn : n ≠ 0) (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
      (∏ p ∈ n.primeFactors, moment p (n.factorization p+1)) +
        (∏ p ∈ n.primeFactors, geom p (n.factorization p+1)) =
        2*n*(∏ p ∈ n.primeFactors, (n.factorization p+1)) := sum_identity hn ha

  have mod_three {n : ℕ} (hn : n ≠ 0) (h3 : 3 ∣ n) (hf : ∃ k : ℕ, k^4 = n)
      (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
      (∀ p ∈ n.primeFactors, p ≠ 3 →
        n.factorization p % 12 = 0 ∨ (n.factorization p % 12 = 8 ∧ p % 9 ≠ 7)) ∧
      Odd (n.primeFactors.filter fun p => changes p (n.factorization p)).card := by
    have ho (p : ℕ) (_ : p ∈ n.primeFactors) : Odd (n.factorization p+1) := by
      obtain ⟨k,hk⟩ := multiples hf p
      exact ⟨2*k,by omega⟩
    have h := global_control _ _ n h3 ho (identity hn ha)
    have hh := parity (e := n.factorization) (fun p _ => multiples hf p) h
    refine ⟨?_,hh.2⟩
    intro p hp hp3
    rcases hh.1 p hp with h0|h1
    · have hh := (Nat.dvd_prime (Nat.prime_of_mem_primeFactors hp)).mp (Nat.dvd_of_mod_eq_zero h0)
      omega
    · exact h1
  exact mod_three hn h3 hf ha

/- Sort implicit bounds without choosing any order among equal values. -/
lemma sorted_bound {ι : Type} (s : Finset ι) (v w : ι → ℕ) (k : ℕ)
    (hp : ∀ i ∈ s, 0 < v i)
    (h : ∀ i ∈ s, v i ≤ k * ∏ j ∈ s.filter (fun j => v j < v i), v j ^ w j) :
    k * (∏ j ∈ s, v j ^ w j) ≤ k ^ (∏ j ∈ s, (w j + 1)) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h0|hne
    · simp [h0]
    obtain ⟨i,hi,hmax⟩ := s.exists_max_image v hne
    have mem (j : ι) (hj : j ∈ s.erase i) := (mem_erase.mp hj).2
    have sub (j : ι) (hj : j ∈ s) :
        s.filter (fun a => v a < v j) = (s.erase i).filter (fun a => v a < v j) := by
      ext l
      simp only [mem_filter,mem_erase]
      refine ⟨fun z => ⟨⟨?_,z.1⟩,z.2⟩, fun z => ⟨z.1.2,z.2⟩⟩
      intro he
      exact (not_lt.mpr (hmax j hj)) (he ▸ z.2)
    have small := ih (s.erase i) (erase_ssubset hi) (fun j hj => hp j (mem j hj))
      (fun j hj => (sub j (mem j hj)) ▸ h j (mem j hj))
    have top : v i ≤ k * ∏ j ∈ s.erase i, v j ^ w j := by
      refine (h i hi).trans (Nat.mul_le_mul_left k ?_)
      rw [sub i hi]
      exact prod_le_prod_of_subset_of_one_le (filter_subset _ _) (fun _ _ => Nat.zero_le _)
        fun j hj _ => Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (hp j (mem j hj)).ne')
    rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase s (fun j => w j+1) hi]
    calc
      _ = v i^w i * (k * ∏ j ∈ s.erase i, v j ^ w j) := by ring
      _ ≤ (k ^ (∏ j ∈ s.erase i, (w j+1)))^w i *
          (k ^ (∏ j ∈ s.erase i, (w j+1))) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (top.trans small) _) small
      _ = _ := by rw [← pow_succ,← pow_mul,Nat.mul_comm _ (w i+1)]

/- Clear all denominators before propagating the local errors. -/
lemma sum_error {ι : Type} (s : Finset ι) (u v c : ι → ℕ) (t : ℕ)
    (h : ∀ i ∈ s, u i ≤ c i ∧ v i ≤ c i ∧ t*u i ≤ t*v i+c i) :
    t*(∏ i ∈ s, u i) ≤ t*(∏ i ∈ s, v i) + s.card*(∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h' (j : ι) (hj : j ∈ s) := h j (mem_insert_of_mem hj)
    have h₁ := h i (mem_insert_self _ _)
    have h₂ := ih h'
    have h₃ : (∏ j ∈ s, u j) ≤ (∏ j ∈ s, c j) :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun j hj => (h' j hj).1
    rw [prod_insert hi,prod_insert hi,prod_insert hi,card_insert_of_notMem hi]
    have a := Nat.mul_le_mul_right (∏ j ∈ s, u j) h₁.2.2
    have b := Nat.mul_le_mul_left (v i) h₂
    have d := Nat.mul_le_mul_left (c i) h₃
    have e := Nat.mul_le_mul_right (s.card*(∏ j ∈ s, c j)) h₁.2.1
    linarith only [a,b,d,e]

lemma two_errors {ι : Type} (s : Finset ι) (u v c : ι → ℕ) (t : ℕ)
    (h : ∀ i ∈ s, u i ≤ c i ∧ v i ≤ c i ∧
      t*u i ≤ t*v i+c i ∧ t*v i ≤ t*u i+c i) :
    t*(∏ i ∈ s, u i) ≤ t*(∏ i ∈ s, v i) + s.card*(∏ i ∈ s, c i) ∧
    t*(∏ i ∈ s, v i) ≤ t*(∏ i ∈ s, u i) + s.card*(∏ i ∈ s, c i) :=
  ⟨sum_error s u v c t fun i hi => by obtain ⟨a,b,d,_⟩ := h i hi; exact ⟨a,b,d⟩,
   sum_error s v u c t fun i hi => by obtain ⟨a,b,_,e⟩ := h i hi; exact ⟨b,a,e⟩⟩

lemma discrete_gap {a b p x y d s t : ℕ} (hp : 0 < p) (e : a+b = 2*p)
    (hn : x+y ≠ 2*d)
    (ha : t*(a*d) ≤ t*(x*p) + s*(a*d))
    (ha' : t*(x*p) ≤ t*(a*d) + s*(a*d))
    (hb : t*(b*d) ≤ t*(y*p) + s*(p*d))
    (hb' : t*(y*p) ≤ t*(b*d) + s*(p*d)) :
    t ≤ 3*s*d := by
  apply Nat.le_of_mul_le_mul_right _ hp
  have ea := Nat.mul_le_mul_right (s*d) (show a ≤ 2*p by omega)
  have he := congrArg (fun z : ℕ => t*(z*d)) e
  change t*((a+b)*d) = t*(2*p*d) at he
  rcases Nat.lt_or_gt_of_ne hn with h|h
  · have hh := Nat.mul_le_mul_right (t*p) (show x+y+1 ≤ 2*d from h)
    linarith only [ha,hb,hh,he,ea]
  · have hh := Nat.mul_le_mul_right (t*p) (show 2*d+1 ≤ x+y from h)
    linarith only [ha',hb',hh,he,ea]

lemma strict (s : Finset ℕ) (p a b x y d : ℕ → ℕ)
    (hp : ∀ i ∈ s, 0 < x i * p i)
    (ha : ∀ i ∈ s, x i * p i ≤ a i * d i)
    (hb : ∀ i ∈ s, y i * p i ≤ b i * d i)
    (h : ∃ i ∈ s, x i * p i < a i * d i)
    (e : (∏ i ∈ s, a i) + (∏ i ∈ s, b i) = 2 * ∏ i ∈ s, p i) :
    (∏ i ∈ s, x i) + (∏ i ∈ s, y i) ≠ 2 * ∏ i ∈ s, d i := by
  intro eq
  have a' := prod_lt_prod hp ha h
  have b' := prod_le_prod (fun _ _ => Nat.zero_le _) hb
  have z := Nat.add_lt_add_of_lt_of_le a' b'
  simp only [prod_mul_distrib,← add_mul,eq,e] at z
  linarith only [z]

lemma log_cut {u d : ℕ} (hd : 0 < d) (hu : 3^u ≤ (3*(u+1))^d) :
    u+1 ≤ 2*(Nat.log 3 (3*d)+1)*d := by
  let q := u/d
  have qle : q*d ≤ u := Nat.div_mul_le_self u d
  have ult : u < (q+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have cut : 3^q ≤ 3*(u+1) := by
    apply (Nat.pow_le_pow_iff_left hd.ne').mp
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 3) qle).trans hu
  have half : q+1 ≤ 3^((q+1)/2) := by
    by_cases h : q = 0
    · simp [h]
    exact le_trans (show q+1 ≤ 3*((q+1)/2) by omega)
      (Nat.mul_le_pow (by decide : 3 ≠ 1) _)
  have pow : 3^(q/2) ≤ 3*d := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 3^((q+1)/2) by positivity)
    rw [← pow_add,show q/2+(q+1)/2=q by omega]
    calc
      _ ≤ 3*(u+1) := cut
      _ ≤ 3*((q+1)*d) := Nat.mul_le_mul_left _ ult
      _ ≤ 3*(3^((q+1)/2)*d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ half)
      _ = _ := by ring
  have level := Nat.le_log_of_pow_le (by decide : 1 < 3) pow
  exact le_trans ult (Nat.mul_le_mul_right d (by omega))

lemma unscale {k a n b : ℕ} (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (h : k*(a*n) ≤ k^b) : n ≤ k^(b-1) := by
  apply Nat.le_of_mul_le_mul_left _ hk
  rw [← pow_succ',Nat.sub_add_cancel hb]
  exact (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ ha)).trans h

lemma explicit_bound {n s τ : ℕ} (hn : 0 < n) (hs : 0 < s)
    (ht : τ ≤ (Nat.log 3 n+1)^s)
    (hk : n ≤ (3*s*τ)^(6^s-1)) :
    let d := s*(6^s-1)
    n < 3^(2*(Nat.log 3 (3*d)+1)*d) := by
  let d := s*(6^s-1)
  have hd : 0 < d := Nat.mul_pos hs (by
    have := Nat.pow_le_pow_right (by decide : 0 < 6) (show 1 ≤ s from hs)
    rw [pow_one] at this
    omega)
  have h : 3 ^ Nat.log 3 n ≤ (3*(Nat.log 3 n+1))^d := by
    unfold d
    rw [pow_mul,mul_pow]
    exact (Nat.pow_log_le_self _ hn.ne').trans (hk.trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_pow (by decide : 3 ≠ 1) _) ht) _))
  have hl := log_cut hd h
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 3) n).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 3) hl)

lemma support {n : ℕ} (ho : Odd n) {p : ℕ} (hp : p ∈ n.primeFactors) :
    Odd p ∧ 3 ≤ p ∧ 0 < n.factorization p := by
  have op := Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors hp)
  refine ⟨op,?_,?_⟩
  · have := (Nat.prime_of_mem_primeFactors hp).two_le
    rw [Nat.odd_iff] at op
    omega
  · exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
      (show p ∈ n.factorization.support from by simpa only [Nat.support_factorization] using hp))

lemma bounded_tau {n : ℕ} (ho : Odd n) :
    σ 0 n ≤ (Nat.log 3 n+1)^n.primeFactors.card := by
  rw [tau_product ho.pos.ne',← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p hp
  have z : p^n.factorization p ≤ n := Nat.le_of_dvd ho.pos (Nat.ordProj_dvd n p)
  apply Nat.add_le_add_right
  exact Nat.le_log_of_pow_le (by decide : 1 < 3)
    ((Nat.pow_le_pow_left (support ho hp).2.1 _).trans z)

lemma product_omit (s : Finset ℕ) {p : ℕ} (hp : p ∈ s)
    (u v : ℕ → ℕ) (c : ℕ) (h : ∀ i ∈ s, c*u i ≤ v i) :
    c^(s.card-1)*(∏ i ∈ s, u i)*v p ≤ u p*(∏ i ∈ s, v i) := by
  have b : (∏ i ∈ s.erase p, c*u i) ≤ (∏ i ∈ s.erase p, v i) :=
    prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => h i (mem_of_mem_erase hi)
  rw [prod_mul_distrib,prod_const,card_erase_of_mem hp] at b
  rw [← mul_prod_erase s u hp,← mul_prod_erase s v hp]
  linarith only [Nat.mul_le_mul_left (u p*v p) b]

lemma deficit_core {A B P r f c p z a b : ℕ} (hz : 0 < P)
    (h : A+B=2*P) (he : a+b=p*z) (h₁ : f*A*(p*z) ≤ a*(r*P))
    (h₂ : c*(f*B)*(p*z) ≤ (p-1)*b*(r*P)) :
    r*(c-(p-1))*b ≤ c*(r-2*f)*p*z := by
  by_cases hc : c ≤ p-1
  · rw [Nat.sub_eq_zero_of_le hc,mul_zero,zero_mul]
    exact Nat.zero_le _
  have g : c*(2*f)*p*z + r*(c-(p-1))*b ≤ c*r*p*z := by
    apply Nat.le_of_mul_le_mul_right _ hz
    have q := Nat.sub_add_cancel (le_of_not_ge hc)
    linarith only [Nat.mul_le_mul_left c h₁,h₂,congrArg (fun x : ℕ => c*f*(p*z)*x) h,
      congrArg (fun x : ℕ => c*(r*P)*x) he,congrArg (fun x : ℕ => (r*P)*x*b) q]
  have u := Nat.mul_le_mul_left c (show r ≤ r-2*f+2*f by omega)
  linarith only [g,Nat.mul_le_mul_right (p*z) u]

lemma deficit (s : Finset ℕ) {p : ℕ} (hp : p ∈ s) (a b z : ℕ → ℕ)
    (h : ∀ i ∈ s, 0 < z i ∧ (i-1)*a i+b i=i*z i ∧ 5*((i-1)*b i) ≤ i*z i)
    (e : (∏ i ∈ s, a i)+(∏ i ∈ s, b i)=2*(∏ i ∈ s, z i)) :
    (∏ i ∈ s, i)*(5^(s.card-1)-(p-1))*b p ≤
      5^(s.card-1)*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1)))*p*z p := by
  have left := product_omit s hp (fun i => (i-1)*a i) (fun i => i*z i) 1
    fun i hi => by rw [one_mul]; have u := (h i hi).2.1; omega
  have right := product_omit s hp (fun i => (i-1)*b i) (fun i => i*z i) 5
    fun i hi => (h i hi).2.2
  simp only [one_pow,one_mul,prod_mul_distrib] at left right
  exact deficit_core (prod_pos fun i hi => (h i hi).1) e
    (h p hp).2.1 left right

lemma factors105 {n : ℕ} (ho : Odd n) (h : 105 ∣ n) :
    3 ∈ n.primeFactors ∧ 5 ∈ n.primeFactors ∧ 7 ∈ n.primeFactors := by
  refine ⟨?_,?_,?_⟩ <;> exact Nat.mem_primeFactors.mpr
    ⟨by decide,dvd_trans (by decide) h,ho.pos.ne'⟩

lemma odd_sq {p : ℕ} (po : Odd p) : (p : ZMod 8)^2 = 1 := by
  obtain ⟨k,rfl⟩ := po
  push_cast
  exact (by decide : ∀ t : ZMod 8, (2*t+1)^2=1) k

lemma product8 {s : Finset ℕ} (a : ℕ → ℕ)
    (h : ∀ i ∈ s, 2*(a i : ZMod 8)=2) : 2*((∏ i ∈ s, a i : ℕ) : ZMod 8)=2 := by
  rw [Nat.cast_prod]
  exact prod_induction _ (fun b : ZMod 8 => 2*b=2)
    (fun x y hx hy => by rw [← mul_assoc,hx]; exact hy) (mul_one _) h

-- Uniform size, support-specific size, threshold cuts, and the 3,5,7 restriction.
set_option maxHeartbeats 9800000 in
set_option maxRecDepth 3000 in
lemma constraints : ∀ {n : ℕ}, 1 < n → Odd n → (∃ k : ℕ, k^4 = n) →
    OeisA245212.a n = (σ 1 n : ℤ) →
    (let s := n.primeFactors.card
    let d := s*(6^s-1)
    n < 3^(2*(Nat.log 3 (3*d)+1)*d)) ∧
    (let s := n.primeFactors
    let r := ∏ p ∈ s, p
    let f := ∏ p ∈ s, (p-1)
    let k := 3*s.card*σ 0 n*f^2
    n ≤ k^(2^s.card-1) ∧ (∃ p ∈ s, p^n.factorization p ≤ k) ∧
    ∀ p ∈ s, r*(5^(s.card-1)-(p-1)) ≤ 5^(s.card-1)*(r-2*f)*p*(n.factorization p+1)) ∧
    (105 ∣ n → n.factorization 3 = 4 ∨ n.factorization 3 = 8 ∧ n.factorization 5 = 8 ∧
      (n.factorization 7 = 12 ∨ n.factorization 7 = 24 ∨ n.factorization 7 = 36)) ∧
    (∀ t : ℕ, (∃ p ∈ n.primeFactors, t ≤ p^n.factorization p) →
      t ≤ 3*n.primeFactors.card*(∏ p ∈ n.primeFactors,
        if t ≤ p then n.factorization p+1
        else if t ≤ p^n.factorization p then (n.factorization p+1)*(p-1)^2
        else (n.factorization p+1)*p^n.factorization p)) ∧
    (∏ p ∈ n.primeFactors, (n.factorization p/2+1))%8 = 1 ∧
    (∏ p ∈ n.primeFactors, ∑ i ∈ range (n.factorization p+1), p^i*(i+1)) +
    (∏ p ∈ n.primeFactors, ∑ i ∈ range (n.factorization p+1), p^i) =
      2*(∏ p ∈ n.primeFactors, (n.factorization p+1)*p^n.factorization p) := by
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)

  let geom (p h : ℕ) := ∑ i ∈ range h, p^i

  have append (p h k : ℕ) :
      geom p (h+k) = geom p h + p^h*geom p k ∧
      moment p (h+k) = moment p h + p^h*(moment p k+h*geom p k) := append_sums p h k

  have identity {n : ℕ} (hn : n ≠ 0) (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
      (∏ p ∈ n.primeFactors, moment p (n.factorization p+1)) +
        (∏ p ∈ n.primeFactors, geom p (n.factorization p+1)) =
        2*n*(∏ p ∈ n.primeFactors, (n.factorization p+1)) := sum_identity hn ha

  let scale (p e : ℕ) := (e+1)*p^e

  have product_scale {n : ℕ} (hn : n ≠ 0) :
      (∏ p ∈ n.primeFactors, scale p (n.factorization p)) = n*σ 0 n := by
    have hn' : (∏ p ∈ n.primeFactors, p^n.factorization p) = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
    simp only [scale,prod_mul_distrib,hn',← tau_product hn,mul_comm]

  have eq_factors {n : ℕ} (ho : Odd n) (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
      (∏ i ∈ n.primeFactors, moment i (n.factorization i+1)) +
      (∏ i ∈ n.primeFactors, geom i (n.factorization i+1)) =
        2*(∏ i ∈ n.primeFactors, scale i (n.factorization i)) := by
    have hn := ho.pos.ne'
    rw [identity hn ha,product_scale hn,tau_product hn,mul_assoc]

  let numer (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then p*((e+1)*(p-1)-1)
    else moment p (e+1)

  let numerG (p e t : ℕ) :=
    if t ≤ p then 1
    else if t ≤ p^e then p*(p-1)
    else geom p (e+1)

  let denom (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then (e+1)*(p-1)^2
    else scale p e

  -- The two telescoping identities also underlie LastDivisor.identities.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/cbad75bd9108519e917624c8a24d87c542f54638/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.lean
  have telescoping {p : ℕ} (hp : 3 ≤ p) (e : ℕ) :
      (p-1)*geom p (e+1) + 1 = p*p^e ∧
      (p-1)*moment p (e+1) + geom p (e+1) = p*scale p e := by
    obtain ⟨q,hq⟩ : ∃ q, p = q+1 := ⟨p-1,by omega⟩
    subst p
    simp only [Nat.add_sub_cancel,geom,moment,scale]
    induction e with
    | zero => simp
    | succ e ih =>
      rw [sum_range_succ,sum_range_succ (fun i => (q+1)^i*(i+1)),pow_succ]
      constructor
      · linarith only [ih.1]
      · linarith only [ih.2]

  have scale_pos {p : ℕ} (hp : 3 ≤ p) (e : ℕ) : 0 < scale p e := by
    unfold scale
    positivity

  have coarse {p e : ℕ} (hp : 3 ≤ p) (he : 0 < e) :
      scale p e < moment p (e+1) ∧ p^e < geom p (e+1) ∧ geom p (e+1) ≤ scale p e := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    have qa : 0 < moment p (j+1) := by
      unfold moment
      rw [sum_range_succ]
      positivity
    have qb : 0 < geom p (j+1) := by
      unfold geom
      rw [sum_range_succ]
      positivity
    have qb' : geom p (j+1+1) ≤ scale p (j+1) := by
      obtain ⟨b,_⟩ := telescoping hp (j+1)
      have h := Nat.mul_le_mul_right (p^(j+1)) (show p ≤ (p-1)*(j+1+1) by
        have := Nat.mul_le_mul_left (p-1) (show 2 ≤ j+1+1 by omega)
        omega)
      apply Nat.le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
      unfold scale
      linarith only [h,b]
    refine ⟨?_,?_,qb'⟩
    · unfold moment at *
      rw [sum_range_succ,mul_comm _ (j+1+1)]
      exact Nat.lt_add_of_pos_left qa
    · unfold geom at *
      rw [sum_range_succ]
      exact Nat.lt_add_of_pos_left qb

  have closed {p : ℕ} (hp : 3 ≤ p) (e : ℕ) :
      (p-1)^2*moment p (e+1) = p*((e+1)*(p-1)-1)*p^e + 1 ∧
      (p-1)^2*geom p (e+1) + (p-1) = p*(p-1)*p^e := by
    obtain ⟨b,a⟩ := telescoping hp e
    have h : 1 ≤ (e+1)*(p-1) := Nat.mul_pos (Nat.succ_pos _) (show 0 < p-1 by omega)
    have he := congrArg (fun z : ℕ => p*z*p^e) (Nat.sub_add_cancel h)
    change p*((e+1)*(p-1)-1+1)*p^e = p*((e+1)*(p-1))*p^e at he
    unfold scale at a
    constructor
    · linarith only [congrArg (fun z : ℕ => (p-1)*z) a,b,he]
    · linarith only [congrArg (fun z : ℕ => (p-1)*z) b]

  let close (u v c t : ℕ) : Prop :=
    u ≤ c ∧ v ≤ c ∧ t*u ≤ t*v + c ∧ t*v ≤ t*u + c

  have close_self {u c t : ℕ} (h : u ≤ c) : close u u c t :=
    ⟨h,h,by omega,by omega⟩

  have close_direct {u v c t : ℕ} (h : v ≤ u) (b : u ≤ c)
      (a : t*u ≤ t*v+c) : close u v c t :=
    ⟨b,h.trans b,a,by have := Nat.mul_le_mul_left t h; omega⟩

  have close_flip {u v c t : ℕ} (a : close u v c t) : close v u c t :=
    ⟨a.2.1,a.1,a.2.2.2,a.2.2.1⟩

  have tail {p t a b d c : ℕ} (hp : 3 ≤ p) (ht : t ≤ p)
      (h : (p-1)*a ≤ p*b) (ha : b ≤ a) (hc : a ≤ c) :
      close (a*d) (b*d) (c*d) t := by
    apply close_direct (Nat.mul_le_mul_right d ha) (Nat.mul_le_mul_right d hc)
    have hc' : (p-1)*a+a = p*a := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ p by omega)]
    have he : t*a ≤ t*b+c := by
      have m := Nat.mul_le_mul_right (a-b) ht
      have eq := Nat.sub_add_cancel ha
      linarith only [m,h,hc,hc',congrArg (fun z : ℕ => t*z) eq,congrArg (fun z : ℕ => p*z) eq]
    linarith only [Nat.mul_le_mul_right d he]

  have approx_big {p e t : ℕ} (hp : 3 ≤ p) (he : 0 < e) (ht : t ≤ p) :
      close (moment p (e+1)*(e+1)) ((e+1)*scale p e) (moment p (e+1)*(e+1)) t ∧
      close (geom p (e+1)*(e+1)) (scale p e) (scale p e*(e+1)) t := by
    obtain ⟨ga,gb⟩ := telescoping hp e
    obtain ⟨a,b,c⟩ := coarse hp he
    constructor
    · rw [mul_comm (e+1) (scale p e)]
      exact tail hp ht (by omega) a.le le_rfl
    · have eq : scale p e = p^e*(e+1) := by unfold scale; ring
      exact (show close (geom p (e+1)*(e+1)) (p^e*(e+1)) (scale p e*(e+1)) t from
        tail hp ht (by omega) b.le c) |> fun z => by rwa [← eq] at z

  have approx_small {p e t : ℕ} (hp : 3 ≤ p) (he : 0 < e) (ht : t ≤ p^e) :
      close (moment p (e+1)*((e+1)*(p-1)^2)) (p*((e+1)*(p-1)-1)*scale p e)
        (moment p (e+1)*((e+1)*(p-1)^2)) t ∧
      close (geom p (e+1)*((e+1)*(p-1)^2)) (p*(p-1)*scale p e)
        (scale p e*((e+1)*(p-1)^2)) t := by
    obtain ⟨ca,cb⟩ := closed hp e
    have a := (coarse hp he).1
    have pp : 1 ≤ p-1 := by omega
    have one : 1 ≤ (e+1)*(p-1)^2 :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow _ _ pp)
    have bound : p ≤ (e+1)*(p-1) := by
      have := Nat.mul_le_mul_right (p-1) (show 2 ≤ e+1 by omega)
      omega
    have bound' : p*(p-1) ≤ (e+1)*(p-1)^2 := by
      rw [pow_two,← mul_assoc]
      exact Nat.mul_le_mul_right _ bound
    constructor
    · have eq : moment p (e+1)*((e+1)*(p-1)^2) =
          p*((e+1)*(p-1)-1)*scale p e + (e+1) := by
        unfold scale
        linarith only [congrArg (fun z : ℕ => z*(e+1)) ca]
      apply close_direct (by omega) le_rfl
      have h : t*(e+1) ≤ scale p e := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ ht
      have b := Nat.mul_le_mul_left (moment p (e+1)) one
      linarith only [a,h,b,congrArg (fun z : ℕ => t*z) eq]
    · have eq : p*(p-1)*scale p e =
          geom p (e+1)*((e+1)*(p-1)^2) + (p-1)*(e+1) := by
        unfold scale
        linarith only [congrArg (fun z : ℕ => z*(e+1)) cb]
      apply close_flip
      apply close_direct (by omega)
      · rw [mul_comm (p*(p-1))]
        exact Nat.mul_le_mul_left _ bound'
      · have h := Nat.mul_le_mul_right ((p-1)*(e+1)) ht
        have g := Nat.mul_le_mul_left (scale p e) ((show p-1 ≤ p*(p-1) from
          Nat.le_mul_of_pos_left _ (by omega)).trans bound')
        unfold scale at eq g ⊢
        linarith only [h,g,congrArg (fun z : ℕ => t*z) eq]

  have local_estimate {p e : ℕ} (hp : 3 ≤ p) (he : 0 < e) (t : ℕ) :
      close (moment p (e+1)*denom p e t) (numer p e t*scale p e)
        (moment p (e+1)*denom p e t) t ∧
      close (geom p (e+1)*denom p e t) (numerG p e t*scale p e)
        (scale p e*denom p e t) t := by
    unfold denom numer numerG
    by_cases ht : t ≤ p
    · simpa only [if_pos ht,one_mul] using approx_big hp he ht
    simp only [if_neg ht]
    by_cases ht' : t ≤ p^e
    · simpa only [if_pos ht'] using approx_small hp he ht'
    simp only [if_neg ht']
    exact ⟨close_self le_rfl, close_self (Nat.mul_le_mul_right _ (coarse hp he).2.2)⟩

  have product_estimate (s : Finset ℕ) (a b p x y d : ℕ → ℕ) (t : ℕ)
      (hp : ∀ i ∈ s, 0 < p i)
      (h : ∀ i ∈ s, close (a i*d i) (x i*p i) (a i*d i) t ∧
        close (b i*d i) (y i*p i) (p i*d i) t)
      (he : (∏ i ∈ s, a i)+(∏ i ∈ s, b i) = 2*(∏ i ∈ s, p i))
      (hne : (∏ i ∈ s, x i)+(∏ i ∈ s, y i) ≠ 2*(∏ i ∈ s, d i)) :
      t ≤ 3*s.card*(∏ i ∈ s, d i) := by
    have ea := two_errors s (fun i => a i*d i) (fun i => x i*p i) (fun i => a i*d i) t
      fun i hi => (h i hi).1
    have eb := two_errors s (fun i => b i*d i) (fun i => y i*p i) (fun i => p i*d i) t
      fun i hi => (h i hi).2
    simp only [prod_mul_distrib] at ea eb
    exact discrete_gap (prod_pos hp) he hne ea.1 ea.2 eb.1 eb.2

  have upper_denom {p : ℕ} (hp : 3 ≤ p) (e t : ℕ) :
      denom p e t ≤ (e+1)*((if p < t then p^2 else 1)*(if p^e < t then p^e else 1)) := by
    have h (z : ℕ) (hz : 1 ≤ z) : 1 ≤ if z < t then z else 1 := by split <;> omega
    have p1 : 1 ≤ p^e := Nat.one_le_pow _ _ (by omega)
    unfold denom
    by_cases ht : t ≤ p
    · rw [if_pos ht,if_neg (not_lt.mpr ht),one_mul]
      exact Nat.le_mul_of_pos_right _ (h _ p1)
    rw [if_neg ht,if_pos (lt_of_not_ge ht)]
    split
    · exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.sub_le p 1) _).trans
        (Nat.le_mul_of_pos_right _ (h _ p1)))
    · rename_i h'
      rw [if_pos (lt_of_not_ge h')]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))

  have odd_moment {p e : ℕ} (po : Odd p) (h : 4 ∣ e) : Odd (moment p (e+1)) := by
    have g : Even (geom p 4) := by
      simp only [geom,sum_range_succ,sum_range_zero,zero_add]
      exact (((show Odd (p^0) from po.pow).add_odd (show Odd (p^1) from po.pow)).add_odd (show Odd (p^2) from po.pow)).add_odd (show Odd (p^3) from po.pow)
    have a : Even (moment p 4) := by
      simp only [moment,sum_range_succ,sum_range_zero,zero_add]
      have o₁ : Odd (p^0*(0+1)) := (show Odd (p^0) from po.pow).mul odd_one
      have e₂ := (show Even (1+1:ℕ) by decide).mul_left (p^1)
      have o₃ := (show Odd (p^2) from po.pow).mul (show Odd (2+1:ℕ) by decide)
      have e₄ := (show Even (3+1:ℕ) by decide).mul_left (p^3)
      exact ((o₁.add_even e₂).add_odd o₃).add e₄
    obtain ⟨k,rfl⟩ := h
    induction k with
    | zero => simp [moment]
    | succ k ih =>
      rw [show 4*(k+1)+1 = (4*k+1)+4 by omega, (append p (4*k+1) 4).2]
      exact ih.add_even ((a.add (g.mul_left _)).mul_left _)

  have odd_numer {p e : ℕ} (hp : 3 ≤ p) (po : Odd p) (h : 4 ∣ e) (t : ℕ) :
      Odd (numer p e t) := by
    unfold numer
    have ev : Even (p-1) := by rw [Nat.even_iff]; rw [Nat.odd_iff] at po; omega
    split
    · rw [Nat.odd_iff]; omega
    split
    · have u : 1 ≤ (e+1)*(p-1) := Nat.mul_pos (Nat.succ_pos _) (show 0 < p-1 by omega)
      exact po.mul (Nat.Even.sub_odd u (ev.mul_left _) odd_one)
    exact odd_moment po h

  have obstruction (s : Finset ℕ) (e : ℕ → ℕ) (t : ℕ)
      (hp : ∀ i ∈ s, 3 ≤ i) (po : ∀ i ∈ s, Odd i) (hf : ∀ i ∈ s, 4 ∣ e i)
      (hm : ∃ i ∈ s, i < t ∧ t ≤ i^(e i)) :
      (∏ i ∈ s, numer i (e i) t) + (∏ i ∈ s, numerG i (e i) t) ≠
        2*(∏ i ∈ s, denom i (e i) t) := by
    have ox : Odd (∏ i ∈ s, numer i (e i) t) :=
      prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one
        (fun i hi => odd_numer (hp i hi) (po i hi) (hf i hi) t)
    obtain ⟨i,hi,lt,le⟩ := hm
    have ev : Even (i-1) := by
      have := Nat.odd_iff.mp (po i hi)
      have := hp i hi
      rw [Nat.even_iff]
      omega
    have ey : Even (numerG i (e i) t) := by
      unfold numerG
      rw [if_neg (not_le.mpr lt),if_pos le]
      exact ev.mul_left _
    have ny : Even (∏ j ∈ s, numerG j (e j) t) :=
      even_iff_two_dvd.mpr <| dvd_trans (even_iff_two_dvd.mp ey) (dvd_prod_of_mem _ hi)
    have odd := ox.add_even ny
    intro eq
    rw [eq,Nat.odd_iff] at odd
    omega

  have top_strict {p e t : ℕ} (hp : 3 ≤ p) (he : 0 < e) (ht : t ≤ p) :
      numer p e t*scale p e < moment p (e+1)*denom p e t ∧
      numerG p e t*scale p e < geom p (e+1)*denom p e t := by
    simp only [numer,numerG,denom,if_pos ht,one_mul]
    have z := coarse hp he
    constructor
    · rw [mul_comm (e+1)]
      exact Nat.mul_lt_mul_of_pos_right z.1 (Nat.succ_pos _)
    · unfold scale
      rw [mul_comm (e+1)]
      exact Nat.mul_lt_mul_of_pos_right z.2.1 (Nat.succ_pos _)

  have no_middle {p e t : ℕ} (hp : 3 ≤ p) (he : 0 < e)
      (hn : ¬ (p < t ∧ t ≤ p^e)) :
      numer p e t * scale p e ≤ moment p (e+1)*denom p e t ∧
      numerG p e t * scale p e ≤ geom p (e+1)*denom p e t := by
    by_cases ht : t ≤ p
    · have a := top_strict hp he ht
      exact ⟨a.1.le,a.2.le⟩
    have ng : ¬ t ≤ p^e := fun h => hn ⟨lt_of_not_ge ht,h⟩
    simp [numer,numerG,denom,ht,ng]

  have threshold (s : Finset ℕ) (e : ℕ → ℕ) (t : ℕ)
      (hp : ∀ i ∈ s, 3 ≤ i) (po : ∀ i ∈ s, Odd i)
      (he : ∀ i ∈ s, 0 < e i) (hf : ∀ i ∈ s, 4 ∣ e i)
      (ht : ∃ i ∈ s, t ≤ i^(e i))
      (eq : (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
        2*(∏ i ∈ s, scale i (e i))) :
      t ≤ 3*s.card*(∏ i ∈ s, denom i (e i) t) := by
    apply product_estimate s (fun i => moment i (e i+1)) (fun i => geom i (e i+1))
      (fun i => scale i (e i)) (fun i => numer i (e i) t) (fun i => numerG i (e i) t) _
      t (fun i hi => scale_pos (hp i hi) _) (fun i hi => local_estimate (hp i hi) (he i hi) _) eq
    by_cases mid : ∃ i ∈ s, i < t ∧ t ≤ i^(e i)
    · exact obstruction s e t hp po hf mid
    have aux (i : ℕ) (hi : i ∈ s) :=
      no_middle (t := t) (hp i hi) (he i hi) (fun w => mid ⟨i,hi,w⟩)
    apply strict s (fun i => scale i (e i)) (fun i => moment i (e i+1))
      (fun i => geom i (e i+1)) _ _ _ _ (fun i hi => (aux i hi).1) (fun i hi => (aux i hi).2) _ eq
    · intro i hi
      exact Nat.mul_pos (odd_numer (hp i hi) (po i hi) (hf i hi) t).pos (scale_pos (hp i hi) _)
    · obtain ⟨i,hi,lt⟩ := ht
      have le : t ≤ i := le_of_not_gt (fun z => mid ⟨i,hi,z,lt⟩)
      exact ⟨i,hi,(top_strict (hp i hi) (he i hi) le).1⟩

  have weighted (s : Finset ℕ) (e : ℕ → ℕ)
      (hp : ∀ i ∈ s, 3 ≤ i) (po : ∀ i ∈ s, Odd i)
      (he : ∀ i ∈ s, 0 < e i) (hf : ∀ i ∈ s, 4 ∣ e i)
      (eq : (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
        2*(∏ i ∈ s, scale i (e i))) :
      let k := 3*s.card*(∏ i ∈ s, (e i+1))
      k*((∏ i ∈ s, i)^2 * (∏ i ∈ s, i^(e i))) ≤ k^(6^s.card) := by
    let k := 3*s.card*(∏ i ∈ s, (e i+1))
    let r := s ×ˢ ({false,true} : Finset Bool)
    let v : ℕ × Bool → ℕ := fun i => if i.2 then i.1 ^ (e i.1) else i.1
    let w : ℕ × Bool → ℕ := fun i => if i.2 then 1 else 2
    have pos (i : ℕ × Bool) (hi : i ∈ r) : 0 < v i := by
      have := hp i.1 (mem_product.mp hi).1
      unfold v
      split <;> positivity
    have cut (i : ℕ × Bool) (hi : i ∈ r) :
        v i ≤ k * ∏ j ∈ r.filter (fun j => v j < v i), v j ^ w j := by
      have h := (mem_product.mp hi).1
      have one : 1 ≤ i.1 := le_trans (by decide : 1 ≤ 3) (hp i.1 h)
      have ht : v i ≤ i.1 ^ (e i.1) := by
        unfold v
        split
        · exact le_rfl
        · simpa only [pow_one] using Nat.pow_le_pow_right one (show 1 ≤ e i.1 from he i.1 h)
      have haux := threshold s e (v i) hp po he hf ⟨i.1,h,ht⟩ eq
      unfold k r
      rw [prod_filter,prod_product,mul_assoc,← prod_mul_distrib]
      apply haux.trans
      apply Nat.mul_le_mul_left
      exact prod_le_prod (fun _ _ => Nat.zero_le _) fun j hj => by
        simpa [v,w] using upper_denom (hp j hj) (e j) (v i)
    have bound := sorted_bound r v w k pos cut
    have left : (∏ j ∈ r, v j ^ w j) = (∏ i ∈ s, i)^2 * (∏ i ∈ s, i^(e i)) := by
      unfold r
      rw [prod_product]
      simp [v,w,prod_mul_distrib,prod_pow]
    have right : (∏ j ∈ r, (w j+1)) = 6^s.card := by
      unfold r
      rw [prod_product]
      simp [w]
    rw [left,right] at bound
    exact bound

  have weighted_height {n : ℕ} (ho : Odd n) (hf : ∃ k : ℕ, k^4 = n)
      (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
      let s := n.primeFactors.card
      let k := 3*s*σ 0 n
      k*((∏ p ∈ n.primeFactors, p)^2*n) ≤ k^(6^s) := by
    have hn := ho.pos.ne'
    have eq := identity hn ha
    rw [← tau_product hn,mul_assoc,← product_scale hn] at eq
    have b := weighted n.primeFactors n.factorization (fun _ h => (support ho h).2.1)
      (fun _ h => (support ho h).1) (fun _ h => (support ho h).2.2)
      (fun p _ => multiples hf p) eq
    have hn' : (∏ p ∈ n.primeFactors, p^n.factorization p) = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
    dsimp only at b ⊢
    rwa [← tau_product hn,hn'] at b

  have finite_height {n : ℕ} (hn : 1 < n) (ho : Odd n) (hf : ∃ k : ℕ, k^4 = n)
      (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
      let s := n.primeFactors.card
      let d := s*(6^s-1)
      n < 3^(2*(Nat.log 3 (3*d)+1)*d) := by
    have hs := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn)
    have ht : 0 < σ 0 n := by
      rw [tau_product ho.pos.ne']
      exact Finset.prod_pos fun _ _ => Nat.succ_pos _
    have hr : 0 < ∏ p ∈ n.primeFactors, p :=
      Finset.prod_pos fun p h => (Nat.prime_of_mem_primeFactors h).pos
    apply explicit_bound ho.pos hs (bounded_tau ho)
    exact unscale (by positivity) (pow_pos hr _) (by positivity) (weighted_height ho hf ha)

  have at_prime (s : Finset ℕ) (e : ℕ → ℕ)
      (hp : ∀ i ∈ s, 3 ≤ i) (he : ∀ i ∈ s, 4 ≤ e i)
      (eq : (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
        2*(∏ i ∈ s, scale i (e i))) {p : ℕ} (hm : p ∈ s) :
      (∏ i ∈ s, i)*(5^(s.card-1)-(p-1)) ≤
        5^(s.card-1)*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1)))*p*(e p+1) := by
    have h (i : ℕ) (hi : i ∈ s) :
        0 < scale i (e i) ∧ (i-1)*moment i (e i+1)+geom i (e i+1)=i*scale i (e i) ∧
          5*((i-1)*geom i (e i+1)) ≤ i*scale i (e i) := by
      obtain ⟨b,a⟩ := telescoping (hp i hi) (e i)
      refine ⟨scale_pos (hp i hi) _,a,?_⟩
      have m := Nat.mul_le_mul_right (i*i^(e i)) (show 5 ≤ e i+1 by have := he i hi; omega)
      unfold scale
      linarith only [m,b]
    have u := deficit s hm (fun i => moment i (e i+1)) (fun i => geom i (e i+1))
      (fun i => scale i (e i)) h eq
    have tmp := hp p hm
    have gt := (coarse tmp (show 0 < e p by have := he p hm; omega)).2.1
    apply Nat.le_of_mul_le_mul_right _ (show 0 < p^e p by positivity)
    rw [mul_assoc _ (e p+1)]
    exact (Nat.mul_le_mul_left _ gt.le).trans u

  have smaller {p t e : ℕ} (h : 3 ≤ p) :
      denom p e t ≤ ((e+1)*(p-1)^2)*(if p^e < t then p^e else 1) := by
    have one : 1 ≤ (p-1)^2 := Nat.one_le_pow _ _ (by omega)
    have he : 1 ≤ if p^e < t then p^e else 1 := by
      split
      · exact Nat.one_le_pow _ _ (by omega)
      exact le_rfl
    unfold denom
    split
    · exact (Nat.le_mul_of_pos_right _ one).trans (Nat.le_mul_of_pos_right _ he)
    split
    · exact Nat.le_mul_of_pos_right _ he
    rename_i h'
    rw [if_pos (lt_of_not_ge h')]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ one)

  have support_bound (s : Finset ℕ) (e : ℕ → ℕ) (hs : s.Nonempty)
      (hp : ∀ i ∈ s, 3 ≤ i) (po : ∀ i ∈ s, Odd i)
      (he : ∀ i ∈ s, 0 < e i) (hf : ∀ i ∈ s, 4 ∣ e i)
      (eq : (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
        2*(∏ i ∈ s, scale i (e i))) :
      let k := 3*s.card*(∏ i ∈ s, (e i+1))*(∏ i ∈ s, (i-1))^2
      k*(∏ i ∈ s, i^(e i)) ≤ k^(2^s.card) ∧ (∃ i ∈ s, i^(e i) ≤ k) := by
    let k := 3*s.card*(∏ i ∈ s, (e i+1))*(∏ i ∈ s, (i-1))^2
    have h (i : ℕ) (hi : i ∈ s) :
        i^e i ≤ k * ∏ j ∈ s.filter (fun j => j^e j < i^e i), j^e j := by
      apply (threshold s e (i^e i) hp po he hf ⟨i,hi,le_rfl⟩ eq).trans
      have q := Finset.prod_le_prod (s := s) (f := fun j => denom j (e j) (i^e i))
        (fun _ _ => Nat.zero_le _) fun j hj => smaller (hp j hj)
      rw [prod_mul_distrib,prod_mul_distrib,prod_pow,← prod_filter] at q
      unfold k
      rw [mul_assoc (3*s.card) (∏ i ∈ s, (e i+1)),mul_assoc (3*s.card)]
      exact Nat.mul_le_mul_left _ q
    have pos (i : ℕ) (hi : i ∈ s) : 0 < i^e i := pow_pos (by have := hp i hi; omega) _
    constructor
    · have u := sorted_bound s (fun i => i^e i) (fun _ => 1) k pos
        (fun i hi => by simpa only [pow_one] using h i hi)
      simpa only [pow_one,prod_const] using u
    · obtain ⟨i,hi,hmin⟩ := s.exists_min_image (fun j => j^e j) hs
      have empty : s.filter (fun j => j^e j < i^e i) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun j hj => not_lt_of_ge (hmin j hj)
      exact ⟨i,hi,by simpa only [empty,prod_empty,mul_one] using h i hi⟩

  have support_data {n : ℕ} (hn : 1 < n) (ho : Odd n) (hf : ∃ k : ℕ, k^4 = n)
      (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
      let s := n.primeFactors
      let r := ∏ p ∈ s, p
      let f := ∏ p ∈ s, (p-1)
      let k := 3*s.card*σ 0 n*f^2
      n ≤ k^(2^s.card-1) ∧ (∃ p ∈ s, p^n.factorization p ≤ k) ∧
      ∀ p ∈ s, r*(5^(s.card-1)-(p-1)) ≤ 5^(s.card-1)*(r-2*f)*p*(n.factorization p+1) := by
    have nz := ho.pos.ne'
    have eq := identity nz ha
    rw [← tau_product nz,mul_assoc,← product_scale nz] at eq
    have hs := Nat.nonempty_primeFactors.mpr hn
    have h := support_bound n.primeFactors n.factorization hs (fun _ z => (support ho z).2.1)
      (fun _ z => (support ho z).1) (fun _ z => (support ho z).2.2)
      (fun p _ => multiples hf p) eq
    have hn' : (∏ p ∈ n.primeFactors, p^n.factorization p) = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self nz
    dsimp only at h ⊢
    rw [← tau_product nz,hn'] at h
    have h₁ := Finset.card_pos.mpr hs
    have h₂ : 0 < σ 0 n := by
      rw [tau_product nz]
      exact Finset.prod_pos fun _ _ => Nat.succ_pos _
    have h₃ : 0 < ∏ p ∈ n.primeFactors, (p-1) :=
      Finset.prod_pos fun p hp => by have := (support ho hp).2.1; omega
    refine ⟨?_,h.2,?_⟩
    · have H := h.1
      conv_lhs at H => rhs; rw [← one_mul n]
      exact unscale (by positivity) (by decide : 0 < 1) (by positivity) H
    · intro p hp
      exact at_prime _ _ (fun i hi => (support ho hi).2.1)
        (fun i hi => Nat.le_of_dvd (support ho hi).2.2 (multiples hf i)) eq hp

  have elementary_floor {p e j : ℕ} (hp : 3 ≤ p) (le : j ≤ e) :
      p*((j+1)*(p-1)-1)*scale p e ≤ ((j+1)*(p-1)^2)*moment p (e+1) := by
    have b (v : ℕ) : (v+1)*(p-1)-1+1 = (v+1)*(p-1) :=
      Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (show 0 < p-1 by omega))
    have h : ((j+1)*(p-1)-1)*(e+1) ≤ ((e+1)*(p-1)-1)*(j+1) := by
      linarith only [le,congrArg (fun t : ℕ => t*(e+1)) (b j),
        congrArg (fun t : ℕ => t*(j+1)) (b e)]
    unfold scale
    linarith only [Nat.mul_le_mul_right (p*p^e) h,
      congrArg (fun t : ℕ => (j+1)*t) (closed hp e).1,Nat.zero_le j]

  have proper {s t : Finset ℕ} (sub : t ⊆ s) (e : ℕ → ℕ)
      (hp : ∀ i ∈ s, 3 ≤ i) (he : ∀ i ∈ s, 0 < e i)
      (eq : (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
        2*(∏ i ∈ s, scale i (e i))) :
      (∏ i ∈ t, moment i (e i+1)) < 2*(∏ i ∈ t, scale i (e i)) := by
    have gb : 0 < ∏ i ∈ s, geom i (e i+1) :=
      prod_pos fun i hi => (Nat.zero_le _).trans_lt (coarse (hp i hi) (he i hi)).2.1
    have lt : (∏ i ∈ s, moment i (e i+1)) < 2*(∏ i ∈ s, scale i (e i)) := by omega
    have a : (∏ i ∈ s \ t, scale i (e i)) ≤ ∏ i ∈ s \ t, moment i (e i+1) :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi =>
        (coarse (hp i (mem_sdiff.mp hi).1) (he i (mem_sdiff.mp hi).1)).1.le
    rw [← prod_sdiff sub,← prod_sdiff sub] at lt
    apply Nat.lt_of_mul_lt_mul_left (a := ∏ i ∈ s \ t, scale i (e i))
    linarith only [lt,Nat.mul_le_mul_right (∏ i ∈ t, moment i (e i+1)) a]

  have cap_three {i j k a b c : ℕ} (ha : a ≤ i) (hb : b ≤ j) (hc : c ≤ k)
      (gap : moment 3 (i+1)*(moment 5 (j+1)*moment 7 (k+1)) <
        2*(scale 3 i*(scale 5 j*scale 7 k))) :
      (3*((a+1)*2-1))*(5*((b+1)*4-1))*(7*((c+1)*6-1)) <
        2*((a+1)*2^2)*((b+1)*4^2)*((c+1)*6^2) := by
    have lower := Nat.mul_le_mul (elementary_floor (by decide : 3 ≤ 3) ha)
      (Nat.mul_le_mul (elementary_floor (by decide : 3 ≤ 5) hb)
        (elementary_floor (by decide : 3 ≤ 7) hc))
    norm_num only [Nat.reduceSub] at lower
    have h := Nat.mul_lt_mul_of_pos_left gap (show
      0 < (a+1)*2^2*((b+1)*4^2*((c+1)*6^2)) by positivity)
    apply Nat.lt_of_mul_lt_mul_right (a := scale 3 i*(scale 5 j*scale 7 k))
    linarith only [lower,h]

  have alternatives {i j k : ℕ} (hi : 4 ∣ i) (hp : 0 < i)
      (hj : j%12 = 0 ∨ j%12 = 8) (hq : 0 < j) (hk : k%12 = 0) (hr : 0 < k)
      (gap : moment 3 (i+1)*(moment 5 (j+1)*moment 7 (k+1)) <
        2*(scale 3 i*(scale 5 j*scale 7 k))) :
      i = 4 ∨ (i = 8 ∧ j = 8 ∧ (k = 12 ∨ k = 24 ∨ k = 36)) := by
    by_cases h : i = 4
    · exact Or.inl h
    have le : 8 ≤ i := by omega
    have le' : 8 ≤ j := by omega
    have ge : 12 ≤ k := by omega
    have i8 : i < 12 := by
      by_contra! h'
      have r := cap_three h' le' ge gap
      norm_num at r
    have j8 : j < 12 := by
      by_contra! h'
      have r := cap_three le h' ge gap
      norm_num at r
    have k36 : k < 48 := by
      by_contra! h'
      have r := cap_three le le' h' gap
      norm_num at r
    omega

  have three_primes {n : ℕ} (ho : Odd n) (hf : ∃ k : ℕ, k^4 = n)
      (ht : 105 ∣ n) (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
      n.factorization 3 = 4 ∨ n.factorization 3 = 8 ∧ n.factorization 5 = 8 ∧
        (n.factorization 7 = 12 ∨ n.factorization 7 = 24 ∨ n.factorization 7 = 36) := by
    obtain ⟨a,b,c⟩ := factors105 ho ht
    have sub : ({3,5,7} : Finset ℕ) ⊆ n.primeFactors := by
      intro i hi
      simp at hi
      rcases hi with rfl|rfl|rfl <;> assumption
    have le := proper sub n.factorization (fun i hi => (support ho hi).2.1)
      (fun i hi => (support ho hi).2.2) (eq_factors ho ha)
    simp only [prod_insert (by decide : (3:ℕ) ∉ ({5,7} : Finset ℕ)),
      prod_insert (by decide : (5:ℕ) ∉ ({7} : Finset ℕ)),prod_singleton] at le
    have mods := (mod_three ho.pos.ne' (Nat.dvd_of_mem_primeFactors a) hf ha).1
    have j := mods 5 b (by decide)
    have k := mods 7 c (by decide)
    exact alternatives (multiples hf 3) (support ho a).2.2 (by omega)
      (support ho b).2.2 (by omega) (support ho c).2.2 le

  have block8 {p : ℕ} (po : Odd p) :
      2*(geom p 4 : ZMod 8) = 0 ∧ (p : ZMod 8)*(moment p 4 : ZMod 8) = 2 := by
    simp only [geom,moment,sum_range_succ,sum_range_zero]
    push_cast
    exact (by decide : ∀ x : ZMod 8, x^2 = 1 →
      2*(0+x^0+x^(0+1)+x^(1+1)+x^(2+1)) = 0 ∧
      x*(0+x^0*(0+1)+x^(0+1)*(1+1)+x^(1+1)*(2+1)+x^(2+1)*(3+1)) = 2) p (odd_sq po)

  have local8 {p : ℕ} (po : Odd p) (u : ℕ) :
      2*(geom p (4*u+1) : ZMod 8) = 2 ∧
      (moment p (4*u+1) : ZMod 8) = (2*u+1)*(geom p (4*u+1) : ZMod 8) ∧
      2*(scale p (4*u) : ZMod 8) = 2 := by
    have pow (i : ℕ) : (p : ZMod 8)^(4*i) = 1 := by
      rw [show 4*i = 2*(2*i) by omega,pow_mul,odd_sq po,one_pow]
    have z (i : ℕ) : 2*(scale p (4*i) : ZMod 8) = 2 := by
      unfold scale
      rw [Nat.cast_mul,Nat.cast_pow,pow,mul_one]
      push_cast
      exact (by decide : ∀ x : ZMod 8, 2*(4*x+1)=2) i
    induction u with
    | zero => simp [geom,moment,scale]
    | succ u ih =>
      refine ⟨?_,?_,z _⟩
      · rw [show 4*(u+1)+1 = (4*u+1)+4 by omega, (append p (4*u+1) 4).1]
        push_cast
        rw [mul_add,ih.1,mul_left_comm (2:ZMod 8) _ (↑(geom p 4)),(block8 po).1,mul_zero,add_zero]
      · rw [show 4*(u+1)+1 = (4*u+1)+4 by omega,
          (append p (4*u+1) 4).1,(append p (4*u+1) 4).2]
        push_cast
        rw [pow_succ,pow,one_mul,ih.2.1]
        have h := (block8 po).1
        have g := (block8 po).2
        have b := ih.1
        linear_combination g - b + (p:ZMod 8)*(u-1)*h

  have phase8 (s : Finset ℕ) (e : ℕ → ℕ) (ho : ∀ p ∈ s, Odd p)
      (hf : ∀ p ∈ s, 4 ∣ e p)
      (eq : (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
        2*(∏ i ∈ s, scale i (e i))) :
      (∏ p ∈ s, (e p/2+1))%8 = 1 := by
    have a (p : ℕ) (hp : p ∈ s) :
        2*(geom p (e p+1) : ZMod 8) = 2 ∧
        (moment p (e p+1) : ZMod 8) = ((↑(e p/2 : ℕ) : ZMod 8)+1)*(geom p (e p+1) : ZMod 8) ∧
        2*(scale p (e p) : ZMod 8) = 2 := by
      obtain ⟨u,h⟩ := hf p hp
      rw [h,show 4*u/2=2*u by omega,Nat.cast_mul,Nat.cast_ofNat]
      exact local8 (ho p hp) u
    have b := product8 (fun p => geom p (e p+1)) (s:=s) fun i hi => (a i hi).1
    have c := product8 (fun p => scale p (e p)) (s:=s) fun i hi => (a i hi).2.2
    have m : ((∏ p ∈ s, moment p (e p+1) : ℕ) : ZMod 8) =
        ((∏ p ∈ s, (e p/2+1) : ℕ) : ZMod 8)*((∏ p ∈ s, geom p (e p+1) : ℕ) : ZMod 8) := by
      rw [Nat.cast_prod,Nat.cast_prod,Nat.cast_prod,← prod_mul_distrib]
      apply prod_congr rfl
      intro i hi
      rw [Nat.cast_add,Nat.cast_one]
      exact (a i hi).2.1
    have top := congrArg (fun z : ℕ => (z : ZMod 8)) eq
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,c,m] at top
    have check : ∀ x y : ZMod 8, 2*y=2 → x*y+y=2 → x=1 := by decide
    have val := congrArg ZMod.val (check _ _ b top)
    simpa only [ZMod.val_natCast,show (1:ZMod 8).val = 1 by decide] using val
  intro n hn ho hf ha
  have eq := eq_factors ho ha
  refine ⟨finite_height hn ho hf ha, support_data hn ho hf ha,
    fun ht => three_primes ho hf ht ha, ?_, ?_, eq⟩
  · intro t h
    exact threshold n.primeFactors n.factorization t (fun p hp => (support ho hp).2.1)
      (fun p hp => (support ho hp).1) (fun p hp => (support ho hp).2.2)
      (fun p _ => multiples hf p) h eq
  · exact phase8 _ _ (fun p hp => (support ho hp).1) (fun p _ => multiples hf p) eq

lemma five_bound {n f t u : ℕ} (hn : n ≠ 0) (hf : f ≤ 2^40)
    (h₁ : n < 3^u) (hu : u ≤ 855250)
    (h₂ : n ≤ (3*5*t*f^2)^(2^5-1))
    (h₃ : t ≤ (Nat.log 3 n+1)^5) :
    n < 3^4096 ∧ t ≤ 4096^5 := by
  have t0 := h₃.trans (Nat.pow_le_pow_left (show Nat.log 3 n+1 ≤ 855250 from
    (show Nat.log 3 n+1 ≤ u from Nat.log_lt_of_lt_pow hn h₁).trans hu) _)
  have cut : n < 3^4096 := by
    apply lt_of_le_of_lt (h₂.trans (Nat.pow_le_pow_left
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ t0) (Nat.pow_le_pow_left hf _)) _))
    decide +kernel
  have shrink (k : ℕ) (h : n < 3^k) : t ≤ k^5 :=
    h₃.trans (Nat.pow_le_pow_left (show Nat.log 3 n+1 ≤ k from Nat.log_lt_of_lt_pow hn h) _)
  exact ⟨cut,shrink 4096 cut⟩

lemma grid_lower {a b e : ℕ} (he : 4 ∣ e) (h : a ≤ b*(e+1)) :
    4*((a+3*b-1)/(4*b)) ≤ e := by
  obtain ⟨j,rfl⟩ := he
  by_cases hb : b = 0
  · simp [hb]
  apply Nat.mul_le_mul_left
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  have bg : 0 < b := Nat.pos_of_ne_zero hb
  have q : a+3*b ≤ j.succ*(4*b) := by linarith only [h]
  omega

lemma five_sieve {n : ℕ} (ho : Odd n) (hf : ∃ k : ℕ, k^4 = n)
    (ha : OeisA245212.a n = (σ 1 n : ℤ))
    (hc : n.primeFactors.card = 5) (hf' : (∏ p ∈ n.primeFactors, (p-1)) ≤ 2^40) :
    let r := ∏ p ∈ n.primeFactors, p
    let f := ∏ p ∈ n.primeFactors, (p-1)
    ∃ p ∈ n.primeFactors, let a := r*(625-(p-1))
                         let b := 625*(r-2*f)*p
                         p ^ (min 256 (4*((a+3*b-1)/(4*b)))) ≤ 15*4096^5*f^2 := by
  have hn : 1 < n := Nat.nonempty_primeFactors.mp (card_pos.mp (by omega))
  have box := (constraints hn ho hf ha).1
  dsimp only at box
  rw [hc] at box
  have info := (constraints hn ho hf ha).2.1
  dsimp only at info
  rw [hc] at info
  have ht := bounded_tau ho
  rw [hc] at ht
  have height : n < 3^855250 := by
    have d : 2*(Nat.log 3 (3*(5*(6^5-1)))+1)*(5*(6^5-1)) = 855250 := by decide
    rwa [d] at box
  have hτ := (five_bound ho.pos.ne' hf' (u := 855250) height le_rfl info.1 ht).2
  obtain ⟨p,hp,le⟩ := info.2.1
  refine ⟨p,hp,?_⟩
  have lo := grid_lower (multiples hf p) (info.2.2 p hp)
  have pos := (Nat.prime_of_mem_primeFactors hp).pos
  exact (Nat.pow_le_pow_right pos ((min_le_right 256 _).trans lo)).trans
    (le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 15 hτ)))

lemma pop {s : Finset ℕ} {k : ℕ} (h : s.card = k+1) :
    ∃ (p : ℕ) (u : Finset ℕ), p ∉ u ∧ s = insert p u ∧ u.card = k ∧ ∀ q ∈ u, p < q := by
  obtain ⟨p,hp,hm⟩ := s.exists_min_image (fun x => x) (card_pos.mp (by omega))
  refine ⟨p,s.erase p,notMem_erase _ _,(insert_erase hp).symm,?_,?_⟩
  · rw [card_erase_of_mem hp,h,Nat.add_sub_cancel]
  intro q hq
  obtain ⟨ne,mem⟩ := mem_erase.mp hq
  exact lt_of_le_of_ne (hm q mem) ne.symm

lemma ordered {s : Finset ℕ} (h : s.card = 5) :
    ∃ a b c d t : ℕ, a < b ∧ b < c ∧ c < d ∧ d < t ∧
      s = {a,b,c,d,t} ∧ (∏ i ∈ s, i) = a*(b*(c*(d*t))) ∧
      (∏ i ∈ s, (i-1)) = (a-1)*((b-1)*((c-1)*((d-1)*(t-1)))) := by
  obtain ⟨a,u,ha,rfl,hu,am⟩ := pop (k:=4) h
  obtain ⟨b,v,hb,rfl,hv,bm⟩ := pop (k:=3) hu
  obtain ⟨c,w,hc,rfl,hw,cm⟩ := pop (k:=2) hv
  obtain ⟨d,y,hd,rfl,hy,dm⟩ := pop (k:=1) hw
  obtain ⟨t,rfl⟩ := Finset.card_eq_one.mp hy
  refine ⟨a,b,c,d,t,am _ (mem_insert_self _ _),bm _ (mem_insert_self _ _),
    cm _ (mem_insert_self _ _),dm _ (mem_singleton_self _),rfl,?_,?_⟩ <;>
    rw [prod_insert ha,prod_insert hb,prod_insert hc,prod_insert hd,prod_singleton]

lemma ratio_step {p q : ℕ} (h : 1 ≤ p) (e : p ≤ q) :
    (p-1)*q ≤ (q-1)*p := by
  have hh : 1 ≤ q := h.trans e
  have eq := Nat.sub_add_cancel h
  have eq' := Nat.sub_add_cancel hh
  linarith only [e,congrArg (fun z : ℕ => z*q) eq,congrArg (fun z : ℕ => z*p) eq']

lemma cannot {a b c d t : ℕ} (ha : 3 ≤ a) (hb : 11 ≤ b) (hc : 13 ≤ c)
    (hd : 17 ≤ d) (ht : 23 ≤ t) :
    a*(b*(c*(d*t))) ≤ 2*((a-1)*((b-1)*((c-1)*((d-1)*(t-1))))) := by
  have h := Nat.mul_le_mul (ratio_step (by decide) ha) (Nat.mul_le_mul (ratio_step (by decide) hb)
    (Nat.mul_le_mul (ratio_step (by decide) hc)
      (Nat.mul_le_mul (ratio_step (by decide) hd) (ratio_step (by decide) ht))))
  norm_num only [Nat.reduceSub] at h
  have h0 := Nat.zero_le ((a-1)*((b-1)*((c-1)*((d-1)*(t-1)))))
  linarith only [h,h0]

lemma restricted {s : Finset ℕ} (h : s.card = 5)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p) (h5 : 5 ∉ s) (h7 : 7 ∉ s)
    (hf : 2*(∏ p ∈ s, (p-1)) < (∏ p ∈ s, p)) :
    s = {3,11,13,17,19} := by
  obtain ⟨a,b,c,d,t,ab,bc,cd,dt,eq,f,g⟩ := ordered h
  rw [f,g] at hf
  have small : ∀ q : Fin 23, Nat.Prime q.val → 3 ≤ q.val → q.val ≠ 5 → q.val ≠ 7 →
      q.val = 3 ∨ q.val = 11 ∨ q.val = 13 ∨ q.val = 17 ∨ q.val = 19 := by decide
  have list (q : ℕ) (mem : q ∈ s) :
      q = 3 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ 23 ≤ q := by
    by_cases hq : 23 ≤ q
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq))))
    have l := small ⟨q,by omega⟩ (hs q mem).1 (hs q mem).2 (fun z => h5 (z ▸ mem))
      (fun z => h7 (z ▸ mem))
    dsimp only at l
    omega
  have va := list a (by rw [eq];simp)
  have vb := list b (by rw [eq];simp)
  have vc := list c (by rw [eq];simp)
  have vd := list d (by rw [eq];simp)
  have vt := list t (by rw [eq];simp)
  have a3 := (hs a (by rw [eq];simp)).2
  have ub : 11 ≤ b := by omega
  have uc : 13 ≤ c := by omega
  have ud : 17 ≤ d := by omega
  have endt : t < 23 := lt_of_not_ge (fun z => (not_lt_of_ge (cannot a3 ub uc ud z)) hf)
  rw [eq,show a = 3 by omega,show b = 11 by omega,show c = 13 by omega,
    show d = 17 by omega,show t = 19 by omega]

lemma sieve_fail {n : ℕ} (ho : Odd n) (hf : ∃ k : ℕ, k^4 = n)
    (ha : OeisA245212.a n = (σ 1 n : ℤ)) (s : Finset ℕ) (he : n.primeFactors = s)
    (cert : let r := ∏ p ∈ s, p
            let f := ∏ p ∈ s, (p-1)
            s.card = 5 ∧ f ≤ 2^40 ∧
            ¬ (∃ p ∈ s, let a := r*(625-(p-1))
                        let b := 625*(r-2*f)*p
                        p ^ (min 256 (4*((a+3*b-1)/(4*b)))) ≤ 15*4096^5*f^2)) : False := by
  dsimp only at cert
  have c := five_sieve ho hf ha (by rw [he];exact cert.1) (by rw [he];exact cert.2.1)
  rw [he] at c
  exact cert.2.2 c

lemma five_requires_small_prime {n : ℕ} (ho : Odd n) (hf : ∃ k : ℕ, k^4 = n)
    (h3 : 3 ∣ n) (hc : n.primeFactors.card = 5)
    (ha : OeisA245212.a n = (σ 1 n : ℤ)) : 5 ∣ n ∨ 7 ∣ n := by
  by_contra h
  have hn : 1 < n := Nat.nonempty_primeFactors.mp (card_pos.mp (by omega))
  have hm := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3,ho.pos.ne'⟩
  have gap := ((constraints hn ho hf ha).2.1).2.2 3 hm
  rw [hc] at gap
  have phi : 2*(∏ p ∈ n.primeFactors, (p-1)) < (∏ p ∈ n.primeFactors, p) := by
    by_contra! hle
    rw [Nat.sub_eq_zero_of_le hle,mul_zero,zero_mul,zero_mul] at gap
    have rpos : 0 < ∏ p ∈ n.primeFactors, p :=
      prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    exact (Nat.not_le_of_lt (Nat.mul_pos rpos (by decide : 0 < 5^(5-1)-(3-1)))) gap
  have hs := restricted hc
    (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp,(support ho hp).2.1⟩)
    (fun h5 => h (Or.inl (Nat.dvd_of_mem_primeFactors h5)))
    (fun h7 => h (Or.inr (Nat.dvd_of_mem_primeFactors h7))) phi
  exact sieve_fail ho hf ha {3,11,13,17,19} hs (by decide +kernel)

lemma five_extra {n : ℕ} (ho : Odd n) (hf : ∃ k : ℕ, k^4 = n)
    (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
    n.primeFactors ≠ {3,7,19,23,29} ∧ n.primeFactors ≠ {3,7,17,19,53} :=
  ⟨fun h => sieve_fail ho hf ha {3,7,19,23,29} h (by decide +kernel),
   fun h => sieve_fail ho hf ha {3,7,17,19,53} h (by decide +kernel)⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1.H1 := by
  -- Apply all tests to the factorization of a hypothetical solution.
  intro h₁ h₂ h₃ h₄ n ho h3 hs _ _ hf _ ha
  have hn : 1 < n := Nat.nonempty_primeFactors.mp (card_pos.mp (by omega))
  have a3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3,ho.pos.ne'⟩
  have values (p : ℕ) (hp : p ∈ n.primeFactors) :
      p.Prime ∧ Odd p ∧ 0 < n.factorization p ∧ 4 ∣ n.factorization p :=
    ⟨Nat.prime_of_mem_primeFactors hp,(support ho hp).1,(support ho hp).2.2,multiples hf p⟩
  obtain ⟨bound,data,pattern,cut,eight,eq⟩ := constraints hn ho hf ha
  have pat (a : 5 ∈ n.primeFactors) (b : 7 ∈ n.primeFactors) :
      n.factorization 3 = 4 ∨ n.factorization 3 = 8 ∧ n.factorization 5 = 8 ∧
        (n.factorization 7 = 12 ∨ n.factorization 7 = 24 ∨ n.factorization 7 = 36) := by
    have d := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 3 5)
      h3 (Nat.dvd_of_mem_primeFactors a)
    exact pattern (Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide : Nat.Coprime 15 7) d (Nat.dvd_of_mem_primeFactors b))
  have res := mod_three ho.pos.ne' h3 hf ha
  dsimp only at data bound
  have phi : 2*(∏ p ∈ n.primeFactors, (p-1)) < (∏ p ∈ n.primeFactors, p) := by
    by_contra! hle
    have gap := data.2.2 3 a3
    rw [Nat.sub_eq_zero_of_le hle,mul_zero,zero_mul,zero_mul] at gap
    have rpos : 0 < ∏ p ∈ n.primeFactors, p :=
      prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    have pow : 5^1 ≤ 5^(n.primeFactors.card-1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.not_le_of_lt (Nat.mul_pos rpos (by omega))) gap
  have pr : (∏ p ∈ n.primeFactors, p^n.factorization p) = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self ho.pos.ne'
  rw [tau_product ho.pos.ne'] at data
  have bn := pr.trans_lt bound
  have zn := pr.trans_le data.1
  have finish : ((∀ p ∈ n.primeFactors, p.Prime ∧ Odd p ∧ 0 < n.factorization p ∧ 4 ∣ n.factorization p) →
      (∀ p ∈ n.primeFactors, p ≠ 3 → n.factorization p % 12 = 0 ∨ (n.factorization p % 12 = 8 ∧ p % 9 ≠ 7)) →
      Odd (n.primeFactors.filter fun p => n.factorization p % 12 = 8 ∧
        (p % 9 = 1 ∨ p % 9 = 2 ∨ p % 9 = 5 ∨ p % 9 = 8)).card →
      (∏ p ∈ n.primeFactors, (n.factorization p/2+1))%8 = 1 →
      let d := n.primeFactors.card*(6^n.primeFactors.card-1)
      let r := ∏ p ∈ n.primeFactors, p
      let f := ∏ p ∈ n.primeFactors, (p-1)
      let number := ∏ p ∈ n.primeFactors, p^n.factorization p
      let k := 3*n.primeFactors.card*(∏ p ∈ n.primeFactors, (n.factorization p+1))*f^2
      let c := 5^(n.primeFactors.card-1)
      2*f < r →
      number < 3^(2*(Nat.log 3 (3*d)+1)*d) →
      number ≤ k^(2^n.primeFactors.card-1) →
      (∃ p ∈ n.primeFactors, p^n.factorization p ≤ k) →
      (∀ p ∈ n.primeFactors, r*(c-(p-1)) ≤ c*(r-2*f)*p*(n.factorization p+1)) →
      (∀ t : ℕ, (∃ p ∈ n.primeFactors, t ≤ p^n.factorization p) →
        t ≤ 3*n.primeFactors.card*(∏ p ∈ n.primeFactors, if t ≤ p then n.factorization p+1
            else if t ≤ p^n.factorization p then (n.factorization p+1)*(p-1)^2 else (n.factorization p+1)*p^n.factorization p)) →
      (∏ p ∈ n.primeFactors, ∑ i ∈ range (n.factorization p+1), p^i*(i+1)) +
      (∏ p ∈ n.primeFactors, ∑ i ∈ range (n.factorization p+1), p^i) ≠ 2*(∏ p ∈ n.primeFactors, (n.factorization p+1)*p^n.factorization p)) → False := by
    intro term
    exact term values res.1 res.2 eight phi bn zn data.2.1 data.2.2
      cut eq
  apply finish
  by_cases h : n.primeFactors.card = 5
  · have one := five_requires_small_prime ho hf h3 h ha
    by_cases a : 5 ∈ n.primeFactors
    · by_cases b : 7 ∈ n.primeFactors
      · exact h₁ _ n.factorization h a3 a b (pat a b)
      exact h₂ _ n.factorization h a3 a b
    have b : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨by decide,one.resolve_left (fun f => a (Nat.mem_primeFactors.mpr
        ⟨by decide,f,ho.pos.ne'⟩)),ho.pos.ne'⟩
    exact h₃ _ n.factorization h a3 b a (five_extra ho hf ha).1 (five_extra ho hf ha).2
  exact h₄ _ n.factorization (by omega) a3 pat

end OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1
