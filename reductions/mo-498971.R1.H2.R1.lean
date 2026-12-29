import OMAReductions.R_mo_498971_R1

-- Reduction mo-498971.R1.H2.R1 of step mo-498971.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_498971_R1_H2_R1

/- The trace recurrence and the nonsplit prime case come from the parent
   reduction mo-498971.R1 by @ellisjr. Write W = 4N - 1 and C(u) = T_u(3).
   The lemmas below handle p ≤ 47 and reduce every larger possible composite
   case to indices u dividing N with 6pu² ≤ N. -/

/-- Exclude a simultaneous zero at one short index in the indicated size range. -/
def H1 : Prop :=
  ∀ p N q b u : ℕ, p.Prime → 47 < p → p % 4 = 3 → 2^(p-2)+1 = 3*N →
    q.Prime → q%8 = 3 → p ∣ q-1 → 1 < b → 8*p ∣ b-1 → q*b+1 = 4*N →
    u ∣ N → 5*p < 13*u → 6*p*u*u ≤ N →
    ¬ ((q*b:ℕ):ℤ) ∣ (Polynomial.Chebyshev.T ℤ u).eval 3

/-- Compare two small common divisors when their lcm index leaves the range.
    The cofactor b is composite, since two primes give a single small zero. -/
def H2 : Prop :=
  ∀ p N q b u v : ℕ, p.Prime → 47 < p → p % 4 = 3 → 2^(p-2)+1 = 3*N →
    q.Prime → q%8 = 3 → p ∣ q-1 → 1 < b → ¬b.Prime → 8*p ∣ b-1 → q*b+1 = 4*N →
    u ∣ N → v ∣ N → 9 ≤ u → 9 ≤ v → (p < u ∨ p < v) →
    6*p*u*u ≤ N → 6*p*v*v ≤ N → 9*(u.lcm v) ≤ N → N < 6*p*(u.lcm v)*(u.lcm v) →
    let x := Nat.gcd (q*b) ((Polynomial.Chebyshev.T ℤ u).eval 3).natAbs
    let y := Nat.gcd (q*b) ((Polynomial.Chebyshev.T ℤ v).eval 3).natAbs
    x ∣ y ∨ y ∣ x

open Polynomial.Chebyshev
open OMA.R_mo_498971_R1 (arith cheb nec)

/- A zero at n gives an antiperiod 2n. Only use this for divisibility. -/
lemma shift_by_two {n : ℤ} {m : ℤ} (h : m ∣ (T ℤ n).eval 3) (a : ℤ) :
    m ∣ (T ℤ (a+2*n)).eval 3 ↔ m ∣ (T ℤ a).eval 3 := by
  have e := congrArg (Polynomial.eval (3:ℤ)) (T_mul_T ℤ (a+n) n)
  rw [Polynomial.eval_mul,Polynomial.eval_add,show a+n+n=a+2*n by ring,
    add_sub_cancel_right] at e
  have hh : m ∣ (T ℤ (a+2*n)).eval 3 + (T ℤ a).eval 3 := by
    rw [← e]
    exact dvd_mul_of_dvd_right h _
  exact ⟨fun h₁ => (dvd_add_right h₁).mp hh, fun h₂ => (dvd_add_left h₂).mp hh⟩

lemma shift_by_mult {n : ℤ} {m : ℤ} (h : m ∣ (T ℤ n).eval 3) (a k : ℤ)
    (ha : m ∣ (T ℤ a).eval 3) : m ∣ (T ℤ (a + 2*k*n)).eval 3 := by
  induction k using Int.induction_on with
  | zero => simpa using ha
  | succ k ih =>
    rw [show a + 2*((k:ℤ)+1)*n=a+2*k*n+2*n by ring]
    exact (shift_by_two h _).mpr ih
  | pred k ih =>
    apply (shift_by_two h _).mp
    convert ih using 3
    ring

/- Write a = (2r+1)g and use Bezout to express g = a - 2rg by two shifts. -/
lemma zero_gcd {m : ℤ} {a b : ℕ} (ha : Odd a)
    (za : m ∣ (T ℤ a).eval 3) (zb : m ∣ (T ℤ b).eval 3) :
    m ∣ (T ℤ (a.gcd b)).eval 3 := by
  obtain ⟨k,hk⟩ := Nat.gcd_dvd_left a b
  have ok : Odd k := by
    rw [hk, Nat.odd_iff, Nat.mul_mod] at ha
    rcases Nat.mod_two_eq_zero_or_one k with e | e
    · simp [e] at ha
    · exact Nat.odd_iff.mpr e
  obtain ⟨r, hr⟩ := ok
  have he : (a:ℤ) = (a.gcd b:ℤ) * (2*r+1) := by exact_mod_cast hk.trans (by rw [hr])
  have hd := Nat.gcd_eq_gcd_ab a b
  have eq : (a.gcd b:ℤ) = a + 2*(-(r:ℤ)*a.gcdA b)*a + 2*(-(r:ℤ)*a.gcdB b)*b := by
    linear_combination -he - 2*(r:ℤ) * hd
  rw [eq]
  exact shift_by_mult zb _ _ (shift_by_mult za _ _ za)

/- Every prime divisor sees a square root of -2. Their product has class 3 mod 8. -/
lemma wag_eq {p : ℕ} (hp : Odd p) :
    2^p + 1 = 3 * ((2^p + 1) / 3) := by
  obtain ⟨k,rfl⟩ := hp
  rw [pow_succ, pow_mul]
  have hm : ((2:ℕ)^2)^k % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  omega

lemma prime_class {p W q : ℕ} (hp : Odd p) (hw : 2^p + 1 = 3*W)
    (hq : q.Prime) (h : q ∣ W) :
    q%8 = 1 ∨ q%8 = 3 := by
  have : Fact q.Prime := ⟨hq⟩
  have hm : ((2:ZMod q)^p + 1) = 0 := by
    have hd : q ∣ 2^p + 1 := hw.symm ▸ dvd_mul_of_dvd_right h 3
    have e := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at e
    exact e
  have hn : q ≠ 2 := by
    intro h2
    subst q
    have he : 2^p % 2 = 0 := by
      rw [Nat.pow_mod, Nat.mod_self, zero_pow (show p ≠ 0 by rw [Nat.odd_iff] at hp; omega), Nat.zero_mod]
    omega
  apply (ZMod.exists_sq_eq_neg_two_iff hn).mp
  refine ⟨(2:ZMod q)^((p+1)/2), ?_⟩
  rw [← pow_add,show (p+1)/2 + (p+1)/2=p+1 by rw [Nat.odd_iff] at hp; omega,pow_succ]
  linear_combination -2 * hm

lemma get_prime {p W : ℕ} (hp : Odd p) (hw : 2^p + 1 = 3*W)
    (n : ℕ) (hn : n ∣ W) (h8 : n%8=3) :
    ∃ q, Nat.Prime q ∧ q ∣ W ∧ q%8 = 3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd (show n≠1 by omega)
    have hd := dvd_trans dq hn
    rcases prime_class hp hw hq hd with e | e
    · obtain ⟨b,rfl⟩ := dq
      have hpos : 0 < b := Nat.pos_of_ne_zero (by intro he; simp [he] at h8)
      have hb : b < q*b := by nlinarith [hq.two_le]
      rw [Nat.mul_mod,e,one_mul,Nat.mod_mod] at h8
      exact ih b hb (dvd_trans (dvd_mul_left _ _) hn) h8
    · exact ⟨q,hq,hd,e⟩

/- For the split primes use the two roots 3 ± 2s of the trace recurrence. -/
lemma trace_formula {R : Type} [CommRing R] {x y : R}
    (hs : x+y=6) (hm : x*y=1) (n : ℕ) :
    x^n + y^n = 2 * (((T ℤ n).eval 3 : ℤ) : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp; ring
  | one => simp; rw [hs]; norm_num
  | more n ih₀ ih₁ =>
    rw [cheb]
    push_cast
    calc
      _ = (x+y)*(x^(n+1)+y^(n+1)) - x*y*(x^n+y^n) := by ring
      _ = _ := by rw [hs,hm,ih₀,ih₁]; push_cast; ring

lemma split_period {q : ℕ} (hq : q.Prime) (hq8 : q%8 = 1) (N : ℕ)
    (hz : (q:ℤ) ∣ (T ℤ N).eval 3) :
    (q:ℤ) ∣ (T ℤ ((N+(q-1):ℕ):ℤ)).eval 3 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨s,hs⟩ := (ZMod.exists_sq_eq_two_iff (show q ≠ 2 by omega)).mpr (Or.inl hq8)
  let x : ZMod q := 3 + 2*s
  let y : ZMod q := 3 - 2*s
  have hadd : x+y=6 := by dsimp [x,y]; ring
  have hmul : x*y=1 := by dsimp [x,y]; linear_combination 4*hs
  have hx : x ≠ 0 := left_ne_zero_of_mul (hmul ▸ one_ne_zero : x*y ≠ 0)
  have hy : y ≠ 0 := right_ne_zero_of_mul (hmul ▸ one_ne_zero : x*y ≠ 0)
  have ht : (2:ZMod q) ≠ 0 := by
    intro h
    have h₀ : ((2:ℕ):ZMod q) = 0 := by exact_mod_cast h
    have := hq.two_le
    have hq2 := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp h₀)
    omega
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hz ⊢
  apply (mul_eq_zero.mp (show (2:ZMod q) * ↑((T ℤ ((N+(q-1):ℕ):ℤ)).eval 3) = 0 from ?_)).resolve_left ht
  rw [← trace_formula hadd hmul, pow_add,pow_add,
    ZMod.pow_card_sub_one_eq_one hx, ZMod.pow_card_sub_one_eq_one hy, mul_one,mul_one,
    trace_formula hadd hmul,hz,mul_zero]

/- For primes in class 3 the parent lemma nec provides the second zero. -/
lemma odd_dvd {N d : ℕ} (ho : Odd N) (hd : d ∣ N) : Odd d := by
  obtain ⟨k,rfl⟩ := hd
  exact (Nat.odd_mul.mp ho).1

lemma prime_short {q N : ℕ} (hq : q.Prime) (hcl : q%8=1 ∨ q%8=3) (ho : Odd N)
    (hz : (q:ℤ) ∣ (T ℤ N).eval 3) :
    ∃ d : ℕ, d ∣ N ∧ 4*d ≤ q+1 ∧ (q:ℤ) ∣ (T ℤ d).eval 3 := by
  rcases hcl with h8|h8
  · have h := zero_gcd ho hz (split_period hq h8 N hz)
    rw [Nat.add_comm N (q-1),Nat.gcd_add_self_right] at h
    let d := Nat.gcd N (q-1)
    have hd : d ∣ N := Nat.gcd_dvd_left _ _
    have hco : Nat.Coprime 8 d := (Nat.coprime_two_left.mpr (odd_dvd ho hd)).pow_left 3
    have h8d := hco.mul_dvd_of_dvd_of_dvd (show 8 ∣ q-1 by omega) (Nat.gcd_dvd_right N (q-1))
    have hl : 8*d ≤ q-1 := Nat.le_of_dvd (by have := hq.two_le; omega) h8d
    exact ⟨d,hd,by omega,h⟩
  · let m := (q+1)/4
    have hm : q+1=4*m := by dsimp [m]; omega
    have h := zero_gcd ho hz (nec q m hq h8 hm)
    have hl := Nat.le_of_dvd (show 0 < m by omega) (Nat.gcd_dvd_right N m)
    exact ⟨_,Nat.gcd_dvd_left _ _,by omega,h⟩

lemma zero_odd_mul {d k : ℕ} {m : ℤ} (hk : Odd k)
    (h : m ∣ (T ℤ d).eval 3) : m ∣ (T ℤ ((d*k:ℕ):ℤ)).eval 3 := by
  obtain ⟨j,hj⟩ := hk
  rw [hj]
  push_cast
  rw [show (d:ℤ)*(2*j+1) = d+2*(j:ℤ)*d by ring]
  exact shift_by_mult h _ _ h

/- If the square of a term vanishes, the odd multiples of its index are linear
   up to sign. This handles a repeated prime even over a ring with zero divisors. -/
lemma nil_formula {R : Type} [CommRing R] (F : ℕ → R) (hzero : F 0 = 1)
    (hrec : ∀ n, F (n+2) + F n = 2 * F (n+1) * F 1)
    (h : F 1 * F 1 = 0) (k : ℕ) :
    F (2*k) = (-1)^k ∧ F (2*k+1) = (-1)^k * (2*k+1) * F 1 := by
  induction k with
  | zero => simp [hzero]
  | succ k ih =>
    have h₁ := hrec (2*k)
    rw [ih.1,ih.2] at h₁
    have he : F (2*k+2) = (-1)^(k+1) := by
      rw [pow_succ]
      linear_combination h₁ + 2 * (-1:R)^k * (2*k+1) * h
    rw [Nat.mul_succ]
    refine ⟨he,?_⟩
    have h₂ := hrec (2*k+1)
    rw [ih.2,show 2*k+1+1 = 2*k+2 by omega,he,
        show 2*k+1+2 = 2*k+2+1 by omega] at h₂
    rw [pow_succ] at h₂ ⊢
    push_cast
    linear_combination h₂

lemma zero_lift {d b q : ℕ} (ho : Odd q) (h : q ∣ b)
    (hz : (b:ℤ) ∣ (T ℤ d).eval 3) :
    ((q*b:ℕ):ℤ) ∣ (T ℤ ((d*q:ℕ):ℤ)).eval 3 := by
  let F := fun k : ℕ => (((T ℤ ((d*k:ℕ):ℤ)).eval 3 : ℤ) : ZMod (q*b))
  have h0 : F 0 = 1 := by simp [F]
  have hr (k : ℕ) : F (k+2) + F k = 2 * F (k+1) * F 1 := by
    have e := congrArg (Polynomial.eval (3:ℤ)) (T_mul_T ℤ ((d:ℤ)*(k+1)) d)
    rw [Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_add,
      show (d:ℤ)*(k+1)+d=d*(k+2) by ring,show (d:ℤ)*(k+1)-d=d*k by ring] at e
    simp only [Polynomial.eval_ofNat] at e
    have h' := congrArg (fun z : ℤ => (z:ZMod (q*b))) e.symm
    simp only [F,mul_one,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    push_cast at h'
    exact h'
  have h1 : F 1 * F 1 = 0 := by
    dsimp [F]
    rw [mul_one,← Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_mul]
    exact mul_dvd_mul (dvd_trans (Int.natCast_dvd_natCast.mpr h) hz) hz
  obtain ⟨j,hj⟩ := ho
  have hq : (q:ZMod (q*b)) * F 1 = 0 := by
    dsimp [F]
    rw [mul_one, ← Int.cast_natCast,← Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_mul]
    exact mul_dvd_mul (dvd_refl _) hz
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change F q = 0
  have he := congrArg (fun n : ℕ => (n:ZMod (q*b))) hj
  push_cast at he
  rw [congrArg F hj,(nil_formula F h0 hr h1 j).2,mul_assoc,← he,hq,mul_zero]

lemma combine_zero {q b u v : ℕ} (hco : q.Coprime b) (hu : Odd u) (hv : Odd v)
    (h₁ : (q:ℤ) ∣ (T ℤ u).eval 3) (h₂ : (b:ℤ) ∣ (T ℤ v).eval 3) :
    ((q*b:ℕ):ℤ) ∣ (T ℤ ((u*v:ℕ):ℤ)).eval 3 := by
  have z₁ := zero_odd_mul hv h₁
  have z₂ := zero_odd_mul hu h₂
  rw [Nat.mul_comm v u] at z₂
  rw [← Int.dvd_natAbs,Int.natCast_dvd_natCast] at z₁ z₂ ⊢
  exact hco.mul_dvd_of_dvd_of_dvd z₁ z₂

lemma recover_power {q b N v : ℕ} (hqb : q ∣ b) (hqn : q.Coprime N) (hq : Odd q)
    (ho : Odd N) (hv : v ∣ N) (h : (b:ℤ) ∣ (T ℤ v).eval 3)
    (hz : ((q*b:ℕ):ℤ) ∣ (T ℤ N).eval 3) :
    ((q*b:ℕ):ℤ) ∣ (T ℤ v).eval 3 := by
  have z := zero_gcd ho hz (zero_lift hq hqb h)
  rw [Nat.gcd_comm,Nat.mul_comm v q,Nat.gcd_mul_of_coprime_of_dvd hqn hv] at z
  exact z

/- Combine prime periods by multiplication and a gcd. Repetitions use that
   no prime divisor of W divides the original index. -/
lemma descent {N W : ℕ} (ho : Odd N) (hn : W+1=4*N)
    (hall : ∀ q : ℕ, q.Prime → q ∣ W → 11 ≤ q ∧ (q%8=1 ∨ q%8=3))
    (hz : (W:ℤ) ∣ (T ℤ N).eval 3) (n : ℕ) (h1 : 1 < n) (hdn : n ∣ W) :
    ∃ d : ℕ, d ∣ N ∧ (n:ℤ) ∣ (T ℤ d).eval 3 ∧ 4*d ≤ n+1 ∧ (n.Prime ∨ 12*d < n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have z : (n:ℤ) ∣ (T ℤ N).eval 3 := dvd_trans (Int.natCast_dvd_natCast.mpr hdn) hz
    by_cases hnp : n.Prime
    · obtain ⟨e,he,hsize,heT⟩ := prime_short hnp (hall n hnp hdn).2 ho z
      exact ⟨e,he,heT,hsize,Or.inl hnp⟩
    obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd (ne_of_gt h1)
    have hqw := dvd_trans dq hdn
    obtain ⟨hq11,hcl⟩ := hall q hq hqw
    obtain ⟨b,rfl⟩ := dq
    have hb : 1 < b := by
      by_contra! h
      interval_cases b
      · simp at h1
      · simp [hq] at hnp
    have hbw := dvd_trans (dvd_mul_left b q) hdn
    have hb11 : 11 ≤ b := by
      obtain ⟨r,hr,hdr⟩ := Nat.exists_prime_and_dvd (ne_of_gt hb)
      exact (hall r hr (dvd_trans hdr hbw)).1.trans (Nat.le_of_dvd (by omega) hdr)
    have hlt : b < q*b := by nlinarith
    obtain ⟨v,hv,hbT,hvb,_⟩ := ih b hlt hb hbw
    by_cases hqb : q ∣ b
    · have hqn : q.Coprime N := by
        rw [hq.coprime_iff_not_dvd]
        intro bad
        have hw1 : q ∣ W+1 := by rw [hn]; exact dvd_mul_of_dvd_right bad _
        exact hq.not_dvd_one ((Nat.dvd_add_right hqw).mp hw1)
      have hqo : Odd q := by rw [Nat.odd_iff]; omega
      have e := recover_power hqb hqn hqo ho hv hbT z
      have hbd : 12*v < q*b+1 := by nlinarith
      exact ⟨v,hv,e,by omega,Or.inr hbd⟩
    · have hqT := dvd_trans (Int.natCast_dvd_natCast.mpr hqw) hz
      obtain ⟨u,hu,huq,hT⟩ := prime_short hq hcl ho hqT
      have e := combine_zero (hq.coprime_iff_not_dvd.mpr hqb)
        (odd_dvd ho hu) (odd_dvd ho hv) hT hbT
      have f := zero_gcd ho z e
      have hup : 0 < u := by have := odd_dvd ho hu; rw [Nat.odd_iff] at this; omega
      have hvp : 0 < v := by have := odd_dvd ho hv; rw [Nat.odd_iff] at this; omega
      have le := Nat.le_of_dvd (show 0 < u*v by positivity) (Nat.gcd_dvd_right N (u*v))
      have bd : 12*(u*v) < q*b + 1 := by
        have t := Nat.mul_le_mul huq hvb
        nlinarith
      exact ⟨_,Nat.gcd_dvd_left _ _,f,by omega,Or.inr (by omega)⟩

lemma three_not_dvd {p W : ℕ} (hp : p.Prime) (h3 : 3 < p) (ho : Odd p)
    (hw : 2^p + 1 = 3*W) : ¬3 ∣ W := by
  have hn : ¬3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with e|e <;> omega
  have hm : (2^6)^(p/6) % 9 = 1 := by rw [Nat.pow_mod]; norm_num
  have he : 2^p % 9 = 2^(p%6) % 9 := by
    rw [show 2^p=2^(p%6)*(2^6)^(p/6) by rw [←pow_mul,←pow_add, Nat.mod_add_div],
      Nat.mul_mod,hm,mul_one,Nat.mod_mod]
  rw [Nat.odd_iff] at ho
  rcases (show p%6 = 1 ∨ p%6 = 5 by omega) with h|h <;>
    rw [h] at he <;> norm_num at he <;> omega

lemma wag_one {p W : ℕ} (hp : p.Prime) (h3 : 3 < p) (hw : 2^p + 1 = 3*W) :
    (W:ZMod p) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : (3:ZMod p) ≠ 0 := by
    intro h
    have h' : ((3:ℕ):ZMod p) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by decide : 0 < 3) ((ZMod.natCast_eq_zero_iff _ _).mp h')
    omega
  have hm := congrArg (fun x : ℕ => (x:ZMod p)) hw
  push_cast at hm
  rw [ZMod.pow_card] at hm
  apply mul_left_cancel₀ hn
  linear_combination -hm

lemma prime_one {p q W : ℕ} (hp : p.Prime) (h3 : 3 < p) (ho : Odd p)
    (hw : 2^p + 1 = 3*W) (hq : q.Prime) (h : q ∣ W) : (q:ZMod p)=1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hm : (-2:ZMod q)^p = 1 := by
    have hd : q ∣ 2^p + 1 := hw.symm ▸ dvd_mul_of_dvd_right h 3
    have e := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at e
    rw [ho.neg_pow]
    linear_combination -e
  have hne : (-2:ZMod q) ≠ 1 := by
    intro he
    have h₀ : ((3:ℕ):ZMod q) = 0 := by push_cast; linear_combination -he
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp h₀
    rcases (Nat.dvd_prime Nat.prime_three).mp hd with e|e
    · exact hq.ne_one e
    · exact three_not_dvd hp h3 ho hw (e ▸ h)
  have hn : (-2:ZMod q) ≠ 0 := by
    intro he
    rw [he,zero_pow hp.ne_zero] at hm
    exact zero_ne_one hm
  have ho' := (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hm)
  have hd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)
  rw [ho'.resolve_left (mt orderOf_eq_one_iff.mp hne)] at hd
  have e := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_sub hq.one_le,Nat.cast_one,sub_eq_zero] at e
  exact e

/- For d odd, 3 also divides the term at d. Use 6^5 < 2^13. -/
lemma growth (n : ℕ) :
    0 < (T ℤ n).eval 3 ∧ (T ℤ n).eval 3 < (T ℤ ((n+1:ℕ):ℤ)).eval 3 ∧
    (T ℤ ((n+1:ℕ):ℤ)).eval 3 < 6^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cheb,pow_succ _ (n+1)]
    exact ⟨by omega,by omega,by omega⟩

lemma index_lower {p W d : ℕ} (hw : 2^p+1 = 3*W) (h3 : ¬3 ∣ W) (ho : Odd d)
    (hz : (W:ℤ) ∣ (T ℤ d).eval 3) : 5*p < 13*d := by
  have hcop : Nat.Coprime 3 W := Nat.prime_three.coprime_iff_not_dvd.mpr h3
  have hz3 : ((3:ℕ):ℤ) ∣ (T ℤ d).eval 3 := by
    have h : (3:ℤ) ∣ (T ℤ ((1:ℕ):ℤ)).eval 3 := by simp
    simpa using zero_odd_mul ho h
  have hd : ((3*W:ℕ):ℤ) ∣ (T ℤ d).eval 3 := by
    rw [← Int.dvd_natAbs,Int.natCast_dvd_natCast] at hz hz3 ⊢
    exact hcop.mul_dvd_of_dvd_of_dvd hz3 hz
  have hl : ((3*W:ℕ):ℤ) ≤ (T ℤ d).eval 3 := Int.le_of_dvd (growth d).1 hd
  have hu : (T ℤ d).eval 3 < 6^d := by
    cases d with
    | zero => rw [Nat.odd_iff] at ho; omega
    | succ n => exact (growth n).2.2
  rw [← hw] at hl
  push_cast at hl
  have e : (2:ℤ)^p < 6^d := by omega
  have he : (2:ℤ)^(5*p) < (2:ℤ)^(13*d) := by
    calc
      (2:ℤ)^(5*p) = ((2:ℤ)^p)^5 := by rw [mul_comm 5 p,pow_mul]
      _ < ((6:ℤ)^d)^5 := pow_lt_pow_left₀ e (by positivity) (by decide)
      _ = ((6:ℤ)^5)^d := by rw [← pow_mul,mul_comm d 5,pow_mul]
      _ ≤ ((2:ℤ)^13)^d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
      _ = _ := (pow_mul _ _ _).symm
  by_contra! h
  exact (not_lt_of_ge (pow_le_pow_right₀ (by norm_num : (1:ℤ)≤2) h)) he

lemma divisor_class {s M : ℕ} (hs : Odd s) (hw : 2^s+1=3*M)
    (n : ℕ) (h : n ∣ M) (hn : 0 < n) : n%8=1 ∨ n%8=3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · norm_num [h1]
    obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd h1
    have h8 := prime_class hs hw hq (dvd_trans dq h)
    obtain ⟨b,rfl⟩ := dq
    have hb : 0 < b := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hn)
    have hb8 := ih b (by nlinarith [hq.two_le]) (dvd_trans (dvd_mul_left _ _) h) hb
    rw [Nat.mul_mod]
    rcases h8 with e|e <;> rcases hb8 with f|f <;> norm_num [e,f]

lemma short_index {p W N : ℕ} (hp : p.Prime) (h3 : 3 < p) (ho : Odd p)
    (hw : 2^p+1 = 3*W) (hw8 : W%8=3) (hn : W+1=4*N) (hn' : 2^(p-2)+1=3*N)
    (hz : (W:ℤ) ∣ (T ℤ N).eval 3) (hc : ¬W.Prime) :
    ∃ d h : ℕ, N=d*h ∧ 5*p < 13*d ∧ 9 ≤ h ∧ (d%8=1 ∨ d%8=3) ∧ (h%8=1 ∨ h%8=3) ∧
      (W:ℤ) ∣ (T ℤ d).eval 3 := by
  have hthree := three_not_dvd hp h3 ho hw
  have hall (q : ℕ) (hq : q.Prime) (hd : q ∣ W) : 11 ≤ q ∧ (q%8=1 ∨ q%8=3) := by
    have h8 := prime_class ho hw hq hd
    have hne : q ≠ 3 := by intro he; subst q; exact hthree hd
    have h9 : q ≠ 9 := by intro he; subst q; norm_num at hq
    have := hq.two_le
    exact ⟨by omega,h8⟩
  have hN : Odd N := by rw [Nat.odd_iff]; omega
  obtain ⟨d,hd,z,_,hb⟩ := descent hN hn hall hz W (by omega) (dvd_refl _)
  have hbd := hb.resolve_left hc
  have hl := index_lower hw hthree (odd_dvd hN hd) z
  have hs : Odd (p-2) := by rw [Nat.odd_iff] at ho ⊢; omega
  have hd8 := divisor_class hs hn' d hd (by omega)
  obtain ⟨h,he⟩ := hd
  have hh : 3 < h := by
    apply Nat.lt_of_mul_lt_mul_left (a:=d)
    rw [← he]
    omega
  have hh8 := divisor_class hs hn' h (dvd_of_mul_left_eq d he.symm) (by omega)
  exact ⟨d,h,he,hl,by omega,hd8,hh8,z⟩

/- Write W = xy with x in class 3 and y in class 1 modulo 8.
   Since p is prime to 4d, the congruences for y combine modulo 8pd. -/
lemma period_bound {p W q N d b : ℕ} (hp : p.Prime) (h3 : 3 < p) (ho : Odd p)
    (hw : 2^p + 1 = 3*W) (hw8 : W%8 = 3) (hn : W+1 = 4*N)
    (bw : (b:ZMod p) = 1) (hq8 : q%8 = 3) (hb : W = q * b)
    (hd : d ∣ N) (hdq : 4*d ∣ q+1) : ∃ k, b = 8*p*d*k + 1 := by
  have hb8 : b%8 = 1 := by
    rw [hb,Nat.mul_mod,hq8] at hw8
    omega
  obtain ⟨u,hu⟩ : ∃ u, b = u+1 := ⟨b-1, by omega⟩
  rw [hu, Nat.cast_add,Nat.cast_one,add_eq_right] at bw
  have pu : p ∣ u := (ZMod.natCast_eq_zero_iff _ _).mp bw
  have h4 : 4*d ∣ 4*N := Nat.mul_dvd_mul_left _ hd
  have hu4 : 4*d ∣ u := by
    have h := dvd_mul_of_dvd_left hdq b
    rw [show (q+1)*b=4*N+u by rw [← hn,hb]; nlinarith] at h
    exact (Nat.dvd_add_right h4).mp h
  have cod : p.Coprime (4*d) := by
    rw [hp.coprime_iff_not_dvd]
    intro bad
    have h := dvd_trans bad h4
    rw [← hn] at h
    have he := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [Nat.cast_add,Nat.cast_one,wag_one hp h3 hw] at he
    have ht : ((2:ℕ):ZMod p)=0 := by push_cast; linear_combination he
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp ht)
    omega
  obtain ⟨k,hk⟩ := cod.mul_dvd_of_dvd_of_dvd pu hu4
  have od : d%2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one d with e|e
    · have h : 2 ∣ N := dvd_trans (Nat.dvd_of_mod_eq_zero e) hd
      omega
    · exact e
  have he : 2 ∣ p*d*k := by
    rw [show u=4*(p*d*k) by rw [hk]; ring] at hu
    omega
  rw [Nat.prime_two.dvd_mul,Nat.prime_two.dvd_mul] at he
  rw [Nat.odd_iff] at ho
  obtain ⟨j,hj⟩ : 2 ∣ k := by omega
  exact ⟨j, by rw [hu,hk,hj]; ring⟩

lemma small_bound {p W N x y u : ℕ} (hp : p.Prime) (h3 : 3 < p) (ho : Odd p)
    (hw : 2^p + 1 = 3*W) (hw8 : W%8 = 3) (hn : W+1 = 4*N)
    (hy : 1 < y) (hw' : W = x*y) (hy1 : (y:ZMod p) = 1) (hx8 : x%8 = 3)
    (hu : u ∣ N) (hx : 4*u ∣ x+1) : 6*p*u*u ≤ N ∧ 8*p*u ∣ y-1 := by
  obtain ⟨k,hk⟩ := period_bound hp h3 ho hw hw8 hn hy1 hx8 hw' hu hx
  have hk0 : k ≠ 0 := by intro h; simp [h] at hk; omega
  have hx1 := Nat.le_of_dvd (show 0 < x+1 by omega) hx
  have hu0 := odd_dvd (show Odd N by rw [Nat.odd_iff]; omega) hu
  rw [Nat.odd_iff] at hu0
  have hxl : 3*u ≤ x := by omega
  have hyl : 8*p*u ≤ y := by nlinarith [Nat.le_mul_of_pos_right (8*p*u) (Nat.pos_of_ne_zero hk0)]
  have hi := Nat.mul_le_mul hxl hyl
  exact ⟨by nlinarith, k, by omega⟩

/- The two prime classes exchange the roles of x and y.
   Thus every prime of a composite W has a zero at u with 6pu² ≤ N. -/
lemma local_small {p W N q : ℕ} (hp : p.Prime) (h3 : 3 < p) (ho : Odd p)
    (hw : 2^p + 1 = 3*W) (hw8 : W%8 = 3) (hn : W+1 = 4*N)
    (hz : (W:ℤ) ∣ (T ℤ N).eval 3) (hc : ¬W.Prime) (hq : q.Prime) (hd : q ∣ W) :
    ∃ u : ℕ, u ∣ N ∧ 6*p*u*u ≤ N ∧ (q:ℤ) ∣ (T ℤ u).eval 3 := by
  have hql := hq.two_le
  have hq1 := prime_one hp h3 ho hw hq hd
  have hcl := prime_class ho hw hq hd
  have hN : Odd N := by rw [Nat.odd_iff]; omega
  have z := dvd_trans (Int.natCast_dvd_natCast.mpr hd) hz
  obtain ⟨b,hb⟩ := hd
  rcases hcl with h8|h8
  · have h := zero_gcd hN z (split_period hq h8 N z)
    rw [Nat.add_comm N (q-1),Nat.gcd_add_self_right] at h
    let u := Nat.gcd N (q-1)
    have hu : u ∣ N := Nat.gcd_dvd_left _ _
    have hco : Nat.Coprime 4 u := (Nat.coprime_two_left.mpr (odd_dvd hN hu)).pow_left 2
    have h4 := hco.mul_dvd_of_dvd_of_dvd (show 4 ∣ q-1 by omega) (Nat.gcd_dvd_right N (q-1))
    have hb8 : b%8=3 := by
      rw [hb,Nat.mul_mod,h8,one_mul,Nat.mod_mod] at hw8
      exact hw8
    have hbu : 4*u ∣ b+1 := by
      have h₁ := dvd_mul_of_dvd_right h4 b
      have h₂ : 4*u ∣ 4*N := Nat.mul_dvd_mul_left 4 hu
      rw [show 4*N = b*(q-1)+(b+1) by
        calc
          4*N = b*(q-1+1)+1 := by rw [Nat.sub_add_cancel hq.one_le,← hn,hb,mul_comm b q]
          _ = _ := by ring] at h₂
      exact (Nat.dvd_add_right h₁).mp h₂
    have bound := small_bound hp h3 ho hw hw8 hn hql (hb.trans (Nat.mul_comm q b)) hq1 hb8 hu hbu
    exact ⟨u,hu,bound.1,h⟩
  · have hb1 : 1 < b := by
      by_contra! e
      interval_cases b
      · simp [hb] at hw8
      · simp at hb
        exact hc (hb.symm ▸ hq)
    have hbq : (b:ZMod p) = 1 := by
      have h := wag_one hp h3 hw
      rw [hb,Nat.cast_mul,hq1,one_mul] at h
      exact h
    let m := (q+1)/4
    have hm : q+1=4*m := by dsimp [m]; omega
    have h := zero_gcd hN z (nec q m hq h8 hm)
    have hu : N.gcd m ∣ N := Nat.gcd_dvd_left _ _
    have hqu : 4*(N.gcd m) ∣ q+1 := hm.symm ▸ Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _)
    have bound := small_bound hp h3 ho hw hw8 hn hb1 hb hbq h8 hu hqu
    exact ⟨_,hu,bound.1,h⟩

lemma lift_powers {q u N W : ℕ} (ho : Odd q) (hN : Odd N)
    (hqn : q.Coprime N) (hu : u ∣ N)
    (hz : (W:ℤ) ∣ (T ℤ N).eval 3) (h : (q:ℤ) ∣ (T ℤ u).eval 3)
    (k : ℕ) (hd : q^k ∣ W) : ((q^k:ℕ):ℤ) ∣ (T ℤ u).eval 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simpa using h
    | succ k =>
      rw [pow_succ' q (k+1)] at hd ⊢
      have hd' := dvd_trans (dvd_mul_left (q^(k+1)) q) hd
      exact recover_power (dvd_pow_self q (by omega : k+1 ≠ 0)) hqn ho hN hu (ih hd')
        (dvd_trans (Int.natCast_dvd_natCast.mpr hd) hz)

/- Each prime power dividing W occurs in one of the small common divisors,
   even when only indices dividing an auxiliary zero index D are allowed. -/
lemma all_cover {p W N D : ℕ} (hp : p.Prime) (h3 : 3 < p) (ho : Odd p)
    (hw : 2^p + 1 = 3*W) (hw8 : W%8 = 3) (hn : W+1 = 4*N)
    (hz : (W:ℤ) ∣ (T ℤ N).eval 3) (hc : ¬W.Prime)
    (zD : (W:ℤ) ∣ (T ℤ D).eval 3) (B : ℕ)
    (cov : ∀ u : ℕ, u ∣ D → 6*p*u*u ≤ N → W.gcd ((T ℤ u).eval 3).natAbs ∣ B) :
    W ∣ B := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro q k hq hqk
  by_cases hk : k = 0
  · simp [hk]
  have hd := dvd_trans (dvd_pow_self q hk) hqk
  obtain ⟨u,hu,hbd,zu⟩ := local_small hp h3 ho hw hw8 hn hz hc hq hd
  have hqn : q.Coprime N := by
    rw [hq.coprime_iff_not_dvd]
    intro bad
    have hw1 : q ∣ W+1 := by rw [hn]; exact dvd_mul_of_dvd_right bad _
    exact hq.not_dvd_one ((Nat.dvd_add_right hd).mp hw1)
  have hN : Odd N := by rw [Nat.odd_iff]; omega
  have hqo : Odd q := odd_dvd (show Odd W by rw [Nat.odd_iff]; omega) hd
  have hpow := lift_powers hqo hN hqn hu hz zu k hqk
  have z := zero_gcd (odd_dvd hN hu) hpow (dvd_trans (Int.natCast_dvd_natCast.mpr hqk) zD)
  have hu0 : 0 < u := by have := odd_dvd hN hu; rw [Nat.odd_iff] at this; omega
  have ule := Nat.le_of_dvd hu0 (Nat.gcd_dvd_left u D)
  have le := (Nat.mul_le_mul (Nat.mul_le_mul_left (6*p) ule) ule).trans hbd
  rw [← Int.dvd_natAbs,Int.natCast_dvd_natCast] at z
  exact dvd_trans (Nat.dvd_gcd hqk z) (cov _ (Nat.gcd_dvd_right u D) le)

lemma zero_extension {u v : ℕ} (hu : u ∣ v) (hv : Odd v) :
    (T ℤ u).eval 3 ∣ (T ℤ v).eval 3 := by
  obtain ⟨k,rfl⟩ := hu
  exact zero_odd_mul (Nat.odd_mul.mp hv).2 (dvd_refl _)

lemma gcd_extension {u v W : ℕ} (hu : u ∣ v) (hv : Odd v) :
    W.gcd ((T ℤ u).eval 3).natAbs ∣ W.gcd ((T ℤ v).eval 3).natAbs :=
  Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    (dvd_trans (Nat.gcd_dvd_right _ _) (Int.natAbs_dvd_natAbs.mpr (zero_extension hu hv)))

/- Maximize the common divisor. If another one fails to divide the maximum,
   their lcm index cannot still be small, since it would dominate both. -/
lemma compare_parts {p W N D : ℕ} (hW : 1 < W) (hN : Odd N)
    (hD : D ∣ N) (h9 : 9*D ≤ N)
    (cov : ∀ B : ℕ, (∀ u : ℕ, u ∣ D → 6*p*u*u ≤ N →
      W.gcd ((T ℤ u).eval 3).natAbs ∣ B) → W ∣ B) :
    (∃ u : ℕ, u ∣ N ∧ 6*p*u*u ≤ N ∧ (W:ℤ) ∣ (T ℤ u).eval 3) ∨
    (∃ u v : ℕ, u ∣ N ∧ v ∣ N ∧ 6*p*u*u ≤ N ∧ 6*p*v*v ≤ N ∧
      9*(u.lcm v) ≤ N ∧ N < 6*p*(u.lcm v)*(u.lcm v) ∧
      ¬W.gcd ((T ℤ u).eval 3).natAbs ∣ W.gcd ((T ℤ v).eval 3).natAbs ∧
      ¬W.gcd ((T ℤ v).eval 3).natAbs ∣ W.gcd ((T ℤ u).eval 3).natAbs) := by
  let S := D.divisors.filter (fun u => 6*p*u*u ≤ N)
  let g := fun u : ℕ => W.gcd ((T ℤ u).eval 3).natAbs
  have hd0 : D ≠ 0 := by have := odd_dvd hN hD; rw [Nat.odd_iff] at this; omega
  have mem (u : ℕ) : u ∈ S ↔ u ∣ D ∧ 6*p*u*u ≤ N := by
    simp only [S,Finset.mem_filter,Nat.mem_divisors,hd0,ne_eq,not_false_eq_true,and_true]
  have ne : S.Nonempty := by
    by_contra bad
    have e := cov 1 (fun u hu h => (bad ⟨u,(mem u).mpr ⟨hu,h⟩⟩).elim)
    have := Nat.le_of_dvd (by decide : 0 < 1) e
    omega
  obtain ⟨u,mu,hu⟩ := Finset.exists_max_image S g ne
  obtain ⟨ud,ub⟩ := (mem u).mp mu
  have gu : 0 < g u := Nat.gcd_pos_of_pos_left _ (by omega)
  have un := dvd_trans ud hD
  by_cases h : W ∣ g u
  · left
    refine ⟨u,un,ub,?_⟩
    rw [← Int.dvd_natAbs,Int.natCast_dvd_natCast]
    exact dvd_trans h (Nat.gcd_dvd_right _ _)
  right
  have ex : ∃ v ∈ S, ¬g v ∣ g u := by
    by_contra! hn
    exact h (cov (g u) (fun v hv hv' => hn v ((mem v).mpr ⟨hv,hv'⟩)))
  obtain ⟨v,mv,bad⟩ := ex
  obtain ⟨vd,vb⟩ := (mem v).mp mv
  have md := Nat.lcm_dvd ud vd
  have ml := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) md
  have gm : ∀ w ∈ S, g u ∣ g w → g w = g u := by
    intro w mw hw
    have gw : 0 < g w := Nat.gcd_pos_of_pos_left _ (by omega)
    exact le_antisymm (hu w mw) (Nat.le_of_dvd gw hw)
  refine ⟨u,v,un,dvd_trans vd hD,ub,vb,by omega,?_,?_,bad⟩
  · by_contra! e
    have ms := (mem (u.lcm v)).mpr ⟨md,e⟩
    have mo := odd_dvd hN (dvd_trans md hD)
    have eq := gm _ ms (gcd_extension (Nat.dvd_lcm_left _ _) mo)
    have e' : g v ∣ g (u.lcm v) := gcd_extension (Nat.dvd_lcm_right _ _) mo
    exact bad (eq ▸ e')
  · intro e
    have eq := gm v mv e
    exact bad (dvd_of_eq eq)

/- For two primes, the zero indices obtained on the two sides are compatible. -/
lemma two_primes {p W N q b : ℕ} (hp : p.Prime) (h3 : 3 < p) (ho : Odd p)
    (hw : 2^p + 1 = 3*W) (hw8 : W%8 = 3) (hn : W+1 = 4*N)
    (hz : (W:ℤ) ∣ (T ℤ N).eval 3)
    (hq : q.Prime) (hq8 : q%8 = 3) (hb : b.Prime) (he : W = q*b) :
    ∃ d : ℕ, d ∣ N ∧ 6*p*d*d ≤ N ∧ (W:ℤ) ∣ (T ℤ d).eval 3 := by
  have hN : Odd N := by rw [Nat.odd_iff]; omega
  have hb8 : b%8 = 1 := by rw [he,Nat.mul_mod,hq8] at hw8; omega
  have db : b ∣ W := dvd_of_mul_left_eq q he.symm
  have dq : q ∣ W := dvd_of_mul_right_eq b he.symm
  have hb1 := prime_one hp h3 ho hw hb db
  let m := (q+1)/4
  have hm : q+1=4*m := by dsimp [m]; omega
  let u := N.gcd m
  have hu : u ∣ N := Nat.gcd_dvd_left _ _
  have hx : 4*u ∣ q+1 := hm.symm ▸ Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right N m)
  have hu' := small_bound hp h3 ho hw hw8 hn hb.one_lt he hb1 hq8 hu hx
  have du := dvd_trans (dvd_mul_left u (8*p)) hu'.2
  let d := N.gcd (b-1)
  have hd : d ∣ N := Nat.gcd_dvd_left _ _
  have hco : Nat.Coprime 4 d := (Nat.coprime_two_left.mpr (odd_dvd hN hd)).pow_left 2
  have h4 := hco.mul_dvd_of_dvd_of_dvd (show 4 ∣ b-1 by omega) (Nat.gcd_dvd_right N (b-1))
  have hqd : 4*d ∣ q+1 := by
    have h₁ := dvd_mul_of_dvd_right h4 q
    have h₂ : 4*d ∣ 4*N := Nat.mul_dvd_mul_left 4 hd
    rw [show 4*N = q*(b-1)+(q+1) by
      calc
        4*N = q*(b-1+1)+1 := by rw [Nat.sub_add_cancel hb.one_le,← hn,he]
        _ = _ := by ring] at h₂
    exact (Nat.dvd_add_right h₁).mp h₂
  have ud : u ∣ d := Nat.dvd_gcd hu du
  have hqz := dvd_trans (Int.natCast_dvd_natCast.mpr dq) hz
  have hbz := dvd_trans (Int.natCast_dvd_natCast.mpr db) hz
  have zq0 := zero_gcd hN hqz (nec q m hq hq8 hm)
  have zq := dvd_trans zq0 (zero_extension ud (odd_dvd hN hd))
  have zb := zero_gcd hN hbz (split_period hb hb8 N hbz)
  rw [Nat.add_comm N (b-1),Nat.gcd_add_self_right] at zb
  have co := (Nat.coprime_primes hq hb).mpr (by omega)
  refine ⟨d,hd,(small_bound hp h3 ho hw hw8 hn hb.one_lt he hb1 hq8 hd hqd).1,?_⟩
  rw [he]
  rw [← Int.dvd_natAbs,Int.natCast_dvd_natCast] at zq zb ⊢
  exact co.mul_dvd_of_dvd_of_dvd zq zb

lemma exp_bound (p : ℕ) (h : 47 ≤ p) : 18*p^5 < 2^(p-2) := by
  induction p, h using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    have e : (p+1)^5 < 2*p^5 := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hp
      rw [hj]
      ring_nf
      omega
    rw [show p+1-2 = p-2+1 by omega,pow_succ 2 (p-2)]
    omega

lemma large_one {p N u v : ℕ} (hp : 47 < p) (he : 2^(p-2)+1=3*N)
    (hu : 0 < u) (hv : 0 < v) (hm : N < 6*p*(u.lcm v)*(u.lcm v)) :
    p < u ∨ p < v := by
  by_contra! h
  have hd := Nat.lcm_dvd (dvd_mul_right u v) (dvd_mul_left v u)
  have le := (Nat.le_of_dvd (show 0 < u*v by positivity) hd).trans (Nat.mul_le_mul h.1 h.2)
  have h' := hm.trans_le (Nat.mul_le_mul (Nat.mul_le_mul_left (6*p) le) le)
  have h'' : N < 6*p^5 := by
    rw [show 6*p^5 = 6*p*(p*p)*(p*p) by ring]
    exact h'
  have := exp_bound p (by omega)
  omega

lemma small_trivial {p W N u : ℕ} (hp : p.Prime) (h47 : 47 < p) (ho : Odd p)
    (hw : 2^p+1=3*W) (hn : 2^(p-2)+1=3*N) (hu : u ∣ N) (hu0 : 0 < u)
    (hlt : u < 9) : W.gcd ((T ℤ u).eval 3).natAbs = 1 := by
  have hs : Odd (p-2) := by rw [Nat.odd_iff] at ho ⊢; omega
  have hc := divisor_class hs hn u hu hu0
  have he : (T ℤ u).eval 3 ∣ (99:ℤ) := by
    have h₀ := cheb 0
    have h₁ := cheb 1
    norm_num at h₀ h₁
    rcases (show u=1 ∨ u=3 by omega) with e|e
    · norm_num [e]
    · rw [e]
      norm_num
      rw [h₁,h₀]
      norm_num
  by_contra bad
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd bad
  have dq := dvd_trans hd (Nat.gcd_dvd_left _ _)
  have d99 : q ∣ 99 := by
    have h := dvd_trans (dvd_trans hd (Nat.gcd_dvd_right _ _)) (Int.natAbs_dvd_natAbs.mpr he)
    exact h
  have hh := prime_one hp (by omega) ho hw hq dq
  have e : p ∣ q-1 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub hq.one_le,hh,Nat.cast_one,sub_self]
  have hl := Nat.le_of_dvd (show 0 < q-1 by have := hq.two_le; omega) e
  rw [show 99=9*11 by decide,hq.dvd_mul] at d99
  rcases d99 with h|h
  · have := Nat.le_of_dvd (by decide : 0 < 9) h; omega
  · have := Nat.le_of_dvd (by decide : 0 < 11) h; omega

/- For p through 43, check the possible prime divisors 1 + 2pj up to the
   square root in finite blocks. At 47 the divisor 283 forces a zero at 1. -/
lemma bounded_prime {p W k : ℕ} (hp : p.Prime) (h3 : 3 < p) (ho : Odd p)
    (hw : 2^p+1 = 3*W) (hW : 1 < W)
    (hb : W < (2*p*2^k+1)^2) :
    let f := Nat.rec (motive := fun _ => ℕ → Bool)
      (fun n => W % (2*p*(n+1)+1) != 0)
      (fun k prev n => prev n && prev (n+2^k))
    f k 0 = true → W.Prime := by
  intro f hs
  have f0 (n : ℕ) : f 0 n = (W % (2*p*(n+1)+1) != 0) := rfl
  have f1 (k n : ℕ) : f (k+1) n = (f k n && f k (n+2^k)) := rfl
  have sieve_ok {k n : ℕ} (h : f k n = true) (j : ℕ)
      (lo : n ≤ j) (hi : j < n+2^k) : ¬ (2*p*(j+1)+1) ∣ W := by
    induction k generalizing n with
    | zero =>
      have e : j=n := by simp at hi; omega
      subst j
      simpa [f0,Nat.dvd_iff_mod_eq_zero] using h
    | succ k ih =>
      rw [f1,Bool.and_eq_true] at h
      rw [pow_succ] at hi
      by_cases h' : j < n+2^k
      · exact ih h.1 lo h'
      · exact ih h.2 (by omega) (by omega)
  by_contra hc
  let q := W.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hd : q ∣ W := Nat.minFac_dvd W
  have hsq : q^2 ≤ W := Nat.minFac_sq_le_self (by omega) hc
  have he := prime_one hp h3 ho hw hq hd
  have hpq : p ∣ q-1 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub hq.one_le,he,Nat.cast_one,sub_self]
  have h2 : 2 ∣ q-1 := by
    have h8 := prime_class ho hw hq hd
    omega
  obtain ⟨n,hen⟩ := (Nat.coprime_two_left.mpr ho).mul_dvd_of_dvd_of_dvd h2 hpq
  have hq2 := hq.two_le
  cases n with
  | zero => simp at hen; omega
  | succ j =>
    have eq : q=2*p*(j+1)+1 := by omega
    have hj : j < 0+2^k := by
      by_contra! he'
      have le := Nat.mul_le_mul_left (2*p) (show 2^k ≤ j+1 by omega)
      have le' : 2*p*2^k+1 ≤ q := by omega
      have hu := Nat.pow_le_pow_left le' 2
      omega
    exact sieve_ok hs j (by omega) hj (eq ▸ hd)

lemma boundary_47 (h : (((2^47+1)/3:ℕ):ℤ) ∣
    (T ℤ (((2^(47-2)+1)/3:ℕ):ℤ)).eval 3) : False := by
  have hd : 283 ∣ (2^47+1)/3 := by decide
  have h₁ := dvd_trans (Int.natCast_dvd_natCast.mpr hd) h
  have h₂ := nec 283 71 (by norm_num) (by decide) (by decide)
  have h₃ := zero_gcd (by decide : Odd ((2^(47-2)+1)/3)) h₁ h₂
  rw [show Nat.gcd ((2^(47-2)+1)/3) 71 = 1 by decide] at h₃
  norm_num at h₃

set_option maxHeartbeats 1000000 in
lemma first_cases (p : ℕ) (hp : p.Prime) (h4 : p%4=3) (hle : p≤47)
    (hz : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) :
    ((2^p+1)/3).Prime := by
  have he : p=3 ∨ p=7 ∨ p=11 ∨ p=19 ∨ p=23 ∨ p=31 ∨ p=43 ∨ p=47 := by
    have h15 : p ≠ 15 := by intro e; rw [e] at hp; norm_num at hp
    have h27 : p ≠ 27 := by intro e; rw [e] at hp; norm_num at hp
    have h35 : p ≠ 35 := by intro e; rw [e] at hp; norm_num at hp
    have h39 : p ≠ 39 := by intro e; rw [e] at hp; norm_num at hp
    omega
  have ho : Odd p := by rw [Nat.odd_iff]; omega
  have hw := wag_eq ho
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · exact bounded_prime (k:=0) hp (by decide) ho hw (by decide) (by decide) (by decide +kernel)
  · exact bounded_prime (k:=1) hp (by decide) ho hw (by decide) (by decide) (by decide +kernel)
  · exact bounded_prime (k:=4) hp (by decide) ho hw (by decide) (by decide) (by decide +kernel)
  · exact bounded_prime (k:=6) hp (by decide) ho hw (by decide) (by decide) (by decide +kernel)
  · exact bounded_prime (k:=9) hp (by decide) ho hw (by decide) (by decide) (by decide +kernel)
  · exact bounded_prime (k:=15) hp (by decide) ho hw (by decide) (by decide) (by decide +kernel)
  · exact (boundary_47 hz).elim

theorem main : H1 → H2 → OMA.R_mo_498971_R1.H2 := by
  intro first second p hp h4 hz
  by_cases h47 : p ≤ 47
  · exact first_cases p hp h4 h47 hz
  have hlarge : 47 < p := by omega
  have h3 : 3 < p := by omega
  have ho : Odd p := by rw [Nat.odd_iff]; omega
  have hs : Odd (p-2) := by rw [Nat.odd_iff]; omega
  let W := (2^p+1)/3
  let N := (2^(p-2)+1)/3
  change (W:ℤ) ∣ (T ℤ N).eval 3 at hz
  change W.Prime
  have hw : 2^p+1=3*W := wag_eq ho
  have he : 2^(p-2)+1=3*N := wag_eq hs
  obtain ⟨hw8,hn⟩ : W%8=3 ∧ W+1=4*N := arith p hp ho
  have hN : Odd N := by rw [Nat.odd_iff]; omega
  by_contra hc
  obtain ⟨q,hq,dq,hq8⟩ := get_prime ho hw W (dvd_refl _) hw8
  have hq1 := prime_one hp h3 ho hw hq dq
  have hpq : p ∣ q-1 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub hq.one_le,hq1,Nat.cast_one,sub_self]
  obtain ⟨b,hb⟩ := dq
  have hb1 : 1 < b := by
    by_contra! h
    interval_cases b
    · simp [hb] at hw8
    · simp at hb
      exact hc (hb.symm ▸ hq)
  have hbq : (b:ZMod p) = 1 := by
    have e := wag_one hp h3 hw
    rw [hb,Nat.cast_mul,hq1,one_mul] at e
    exact e
  have hpb : 8*p ∣ b-1 := by
    have r := (small_bound hp h3 ho hw hw8 hn hb1 hb hbq hq8
      (one_dvd N) (show 4*1 ∣ q+1 by omega)).2
    simpa using r
  have hbn : q*b+1=4*N := by rw [← hb,hn]
  have no_single : ¬∃ u : ℕ, u ∣ N ∧ 6*p*u*u ≤ N ∧ (W:ℤ) ∣ (T ℤ u).eval 3 := by
    rintro ⟨u,hu,ub,hz'⟩
    have ul := index_lower hw (three_not_dvd hp h3 ho hw) (odd_dvd hN hu) hz'
    apply first p N q b u hp hlarge h4 he hq hq8 hpq hb1 hpb hbn hu ul ub
    rw [← hb]
    exact hz'
  have hbc : ¬b.Prime := fun h => no_single (two_primes hp h3 ho hw hw8 hn hz hq hq8 h hb)
  obtain ⟨D,t,ht,_,ht9,_,_,hDz⟩ := short_index hp h3 ho hw hw8 hn he hz hc
  have hD : D ∣ N := ⟨t,ht⟩
  have h9 : 9*D ≤ N := by rw [ht,mul_comm]; exact Nat.mul_le_mul_left D ht9
  have cov := all_cover hp h3 ho hw hw8 hn hz hc hDz
  have parts := compare_parts (by omega : 1 < W) hN hD h9 cov
  obtain ⟨u,v,hu,hv,ub,vb,ml,mh,nuv,nvu⟩ := parts.resolve_left no_single
  have u0 : 0 < u := by have := odd_dvd hN hu; rw [Nat.odd_iff] at this; omega
  have v0 : 0 < v := by have := odd_dvd hN hv; rw [Nat.odd_iff] at this; omega
  have u9 : 9 ≤ u := by
    by_contra! h
    rw [small_trivial hp hlarge ho hw he hu u0 h] at nuv
    exact nuv (one_dvd _)
  have v9 : 9 ≤ v := by
    by_contra! h
    rw [small_trivial hp hlarge ho hw he hv v0 h] at nvu
    exact nvu (one_dvd _)
  have hit := large_one hlarge he u0 v0 mh
  have cmp := second p N q b u v hp hlarge h4 he hq hq8 hpq hb1 hbc hpb hbn hu hv u9 v9
    hit ub vb ml mh
  rw [← hb] at cmp
  exact cmp.elim nuv nvu

end OMA.R_mo_498971_R1_H2_R1
