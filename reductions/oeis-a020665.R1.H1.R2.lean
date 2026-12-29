import OMAReductions.R_oeis_a020665_R1

-- Reduction oeis-a020665.R1.H1.R2 of step oeis-a020665.R1.H1
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a020665_R1_H1_R2

/-!
## A sharp finite test for fixed decimal suffixes in OEIS A020665

The parent by @Value-DD excludes bases congruent to 1 modulo 100.
The earlier reduction by @pankajarm tests all suffix lengths.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/reductions/oeis-a020665.R1.H1.R1.lean#L40-L64 (via LTS Wiki)

Here b > 1 is coprime to ten. Write m for the greatest integer such
that b^4 = 1 modulo 10^m. A suffix includes all specified positions,
including zero padding. The ordinary decimal expansion never does.

* adic167 and fourTests167 reduce every suffix test to four words
  of length min(m,32). Each passing class lifts to arbitrarily long
  zero-free endings at unbounded exponents. The lift changes the
  next digit without disturbing the lower ones.
* sharpCutoff167 shows 31 does not suffice. The CRT computation at
  length 34 forces a fourth root with a good 32-place suffix to end
  in 99. Such a root has no zero throughout the full m positions.
  The length-33 boundary uses a separate computation.
* classified167 gives all 46 disjoint residue classes of failing
  bases. terminal167 rules out every exponent at least two there,
  even when the displayed power has fewer than 32 digits.
  Among these bases exactly eight have a zero-free first power.
* avoid167 forces at least one zero in any arithmetic progression
  of 294 exponents. For steps divisible by four, 75 terms suffice.

The two remaining questions concern the digits above surviving
suffixes. Arbitrarily long zero-free endings do not imply infinitely
many zero-free powers.
-/
open Finset

/-- For bases away from ±1 modulo 100, only a bounded initial word
    needs to be considered, even for arbitrarily large bases. -/
def H1 : Prop :=
  ∀ b : ℕ, 1 < b → Nat.Coprime b 10 → b%100 ≠ 1 → b%100 ≠ 99 →
  ∀ m : ℕ, 1 ≤ m → m ≤ 33 → b^4 ≡ 1 [MOD 10^m] → ¬ b^4 ≡ 1 [MOD 10^(m+1)] →
  ∀ r < 4, (∀ i < min m 32, b^r/10^i%10 ≠ 0) →
  (∀ D K : ℕ, ∃ t ≥ K, ∀ i < D, b^(r+4*t)/10^i%10 ≠ 0) →
  (∀ a d : ℕ, 0 < d → ∃ i < 75, 0 ∈ Nat.digits 10 (b^(r+4*(a+d*i)))) →
  ∃ T : ℕ, ∀ t ≥ T, 0 ∈ Nat.digits 10 (b^(r+4*t))

/-- The enduring root near minus one. Only the two odd classes remain. -/
def H2 : Prop :=
  ∀ b : ℕ, 1 < b → Nat.Coprime b 10 → b%100 = 99 →
  ∀ r < 4, r%2 = 1 →
  (∀ D K : ℕ, ∃ t ≥ K, ∀ i < D, b^(r+4*t)/10^i%10 ≠ 0) →
  (∀ a d : ℕ, 0 < d → ∃ i < 75, 0 ∈ Nat.digits 10 (b^(r+4*(a+d*i)))) →
  ∃ T : ℕ, ∀ t ≥ T, 0 ∈ Nat.digits 10 (b^(r+4*t))

lemma genericTwo165 (r x a n : ℕ) (hr : 1 < r) (odd : ¬2 ∣ r)
    (cls : 16 ∣ r-1) (vx : emultiplicity 2 (r-1) = x) :
    r^n ≡ 1 [MOD 2^(x+a)] ↔ 2^a ∣ n := by
  have v : emultiplicity (2:ℤ) ((r:ℤ)-1) = x := by
    rw [← Int.natCast_emultiplicity] at vx
    simpa only [Int.ofNat_sub hr.le, Nat.cast_one, Nat.cast_ofNat] using vx
  have cl : (4:ℤ) ∣ (r:ℤ)-1 := by
    have d := (by decide : 4 ∣ 16).trans cls
    rw [← Int.natCast_dvd_natCast, Int.ofNat_sub hr.le] at d
    exact d
  have nd : ¬(2:ℤ) ∣ (r:ℤ) := by exact_mod_cast odd
  have e := Int.two_pow_sub_pow' n cl nd
  rw [one_pow, v] at e
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_pow, Nat.cast_one, pow_dvd_iff_le_emultiplicity, e, Nat.cast_add,
    ENat.add_le_add_iff_left (ENat.natCast_ne_top x)]
  rw [← Int.natCast_dvd_natCast, Nat.cast_pow, Nat.cast_ofNat, pow_dvd_iff_le_emultiplicity]

lemma genericFive165 (r y a n : ℕ) (hr : 1 < r) (unit : ¬5 ∣ r)
    (cls : 5 ∣ r-1) (vy : emultiplicity 5 (r-1) = y) :
    r^n ≡ 1 [MOD 5^(y+a)] ↔ 5^a ∣ n := by
  have e := Nat.emultiplicity_pow_sub_pow (by decide : Nat.Prime 5)
    (by decide) cls unit n
  rw [one_pow,vy] at e
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.mpr
      (pow_ne_zero n (Nat.zero_lt_of_lt hr).ne')), pow_dvd_iff_le_emultiplicity,
    e, Nat.cast_add, ENat.add_le_add_iff_left (ENat.natCast_ne_top y),
    pow_dvd_iff_le_emultiplicity]


lemma shiftFactors165 (x y : ℕ) :
    ∃ m z p : ℕ, (p = 2 ∨ p = 5) ∧ 2^x*5^y = 10^m*p^z ∧
      ∀ s : ℕ, 10^s = p^(min z s)*(2^(m+s-x)*5^(m+s-y)) := by
  rcases le_total y x with h | h
  · refine ⟨y,x-y,2,Or.inl rfl,?_,?_⟩
    · rw [show (10:ℕ)^y = 2^y*5^y from mul_pow 2 5 y, mul_right_comm (2^y), ← pow_add,
        Nat.add_sub_of_le h]
    intro s
    rw [← mul_assoc, ← pow_add, show min (x-y) s+(y+s-x) = s by omega,
      Nat.add_sub_cancel_left, ← mul_pow]
    rfl
  · refine ⟨x,y-x,5,Or.inr rfl,?_,?_⟩
    · rw [show (10:ℕ)^x = 2^x*5^x from mul_pow 2 5 x, mul_assoc, ← pow_add,
        Nat.add_sub_of_le h]
    intro s
    rw [mul_left_comm, ← pow_add, show min (y-x) s+(x+s-y) = s by omega,
      Nat.add_sub_cancel_left, ← mul_pow]
    rfl

lemma shiftCut165 (p x t : ℕ)
    (test : ∀ a n : ℕ, t^n ≡ 1 [MOD p^(x+a)] ↔ p^a ∣ n) (d n : ℕ) :
    t^n ≡ 1 [MOD p^d] ↔ p^(d-x) ∣ n := by
  rcases le_total x d with h | h
  · have eq := test (d-x) n
    rwa [Nat.add_sub_of_le h] at eq
  · have eq := (test 0 n).mpr (by simp)
    rw [Nat.sub_eq_zero_of_le h, pow_zero]
    exact ⟨fun _ => one_dvd _, fun _ => eq.of_dvd (pow_dvd_pow _ h)⟩

lemma shiftPower165 (P Q a t : ℕ) (unit : Nat.Coprime Q a) (cop : Nat.Coprime Q t)
    (test : ∀ n : ℕ, t^n ≡ 1 [MOD Q] ↔ P ∣ n) (i j : ℕ) :
    a*t^i ≡ a*t^j [MOD Q] ↔ i ≡ j [MOD P] := by
  have step (u v : ℕ) (le : u ≤ v) : a*t^u ≡ a*t^v [MOD Q] ↔ u ≡ v [MOD P] := by
    have can := unit.mul_right (cop.pow_right u)
    have eq : a*t^u*(t^(v-u)) = a*t^v := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le le]
    rw [Nat.modEq_iff_dvd' le, ← test]
    constructor
    · intro he
      apply Nat.ModEq.cancel_left_of_coprime can
      rw [mul_one,eq]
      exact he.symm
    · intro he
      have h := he.mul_left (a*t^u)
      rw [mul_one,eq] at h
      exact h.symm
  rcases le_total i j with le | le
  · exact step i j le
  · rw [Nat.ModEq.comm, step j i le, Nat.ModEq.comm]

theorem periodShift165 (b : ℕ) (hb : 1 < b) (h : Nat.Coprime b 10) :
    ∃ m z p : ℕ, (p = 2 ∨ p = 5) ∧ 10^m ≤ b^4 ∧
      ∀ s i j r w : ℕ, Nat.Coprime w 10 →
        (w*b^(r+4*i) ≡ w*b^(r+4*j) [MOD 10^(m+s)] ↔ i ≡ j [MOD (10^s / p^(min z s))]) ∧
        (w*b^(r+4*i) ≡ w*b^(r+4*j) [MOD (10^m * p^(min z s))]) := by
  let t := b^4
  have ht : 1 < t := one_lt_pow₀ hb (by decide)
  have u2 : Nat.Coprime 2 b := h.symm.of_dvd_left (by decide : 2 ∣ 10)
  have u5 : Nat.Coprime 5 b := h.symm.of_dvd_left (by decide : 5 ∣ 10)
  have pr : Nat.Prime 5 := by decide
  have c2 : 16 ∣ t-1 := by
    have check : ∀ i : Fin 16, ¬ 2 ∣ i.val → i.val^4 ≡ 1 [MOD 16] := by decide
    have odd := Nat.prime_two.coprime_iff_not_dvd.mp u2
    have eq : b^4 ≡ 1 [MOD 16] := by
      apply ((Nat.mod_modEq b 16).symm.pow 4).trans
      exact check ⟨b%16, by omega⟩ (by change ¬2 ∣ b%16; omega)
    exact eq.symm.dvd'
  have c5 : 5 ∣ t-1 :=
    (Nat.ModEq.pow_card_sub_one_eq_one pr u5.symm).symm.dvd'
  let x := multiplicity 2 (t-1)
  let y := multiplicity 5 (t-1)
  have pos := Nat.sub_pos_of_lt ht
  have fin2 := Nat.finiteMultiplicity_iff.mpr ⟨Nat.prime_two.ne_one, pos⟩
  have fin5 := Nat.finiteMultiplicity_iff.mpr ⟨pr.ne_one, pos⟩
  have two := shiftCut165 2 x t (fun a n => genericTwo165 t x a n ht
    (Nat.prime_two.coprime_iff_not_dvd.mp (u2.pow_right 4)) c2 fin2.emultiplicity_eq_multiplicity)
  have five := shiftCut165 5 y t (fun a n => genericFive165 t y a n ht
    (pr.coprime_iff_not_dvd.mp (u5.pow_right 4)) c5 fin5.emultiplicity_eq_multiplicity)
  have div : 2^x*5^y ∣ t-1 :=
    (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 5)).mul_dvd_of_dvd_of_dvd
      (fin2.pow_dvd_iff_le_multiplicity.mpr le_rfl) (fin5.pow_dvd_iff_le_multiplicity.mpr le_rfl)
  obtain ⟨m,z,p,hp,factor,eq⟩ := shiftFactors165 x y
  rw [factor] at div
  refine ⟨m,z,p,hp,(Nat.le_of_dvd pos ((dvd_mul_right _ _).trans div)).trans (Nat.sub_le _ _),?_⟩
  intro s i j r w hw
  have fac (u : ℕ) : w*b^(r+4*u) = w*b^r*t^u := by rw [pow_add, pow_mul, mul_assoc]
  rw [fac i, fac j]
  constructor
  · have pp : 0 < p := by omega
    have test (n : ℕ) :
        t^n ≡ 1 [MOD 10^(m+s)] ↔ 10^s / p^(min z s) ∣ n := by
      rw [show (10:ℕ)^(m+s) = 2^(m+s)*5^(m+s) from mul_pow 2 5 (m+s),
        ← Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 5)),
        two, five, eq s, Nat.mul_div_cancel_left _ (by positivity)]
      exact ⟨fun d => (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 5)).mul_dvd_of_dvd_of_dvd
        d.1 d.2, fun d => ⟨(dvd_mul_right _ _).trans d, (dvd_mul_left _ _).trans d⟩⟩
    exact shiftPower165 _ _ _ _ ((hw.symm.mul_right (h.symm.pow_right _)).pow_left _)
      (Nat.Coprime.pow _ _ h.symm) test i j
  · have small : 10^m * p^(min z s) ∣ t-1 :=
      (Nat.mul_dvd_mul_left _ (pow_dvd_pow p (min_le_left z s))).trans div
    have fixed := (Nat.modEq_iff_dvd' ht.le).mpr small
    have same := (fixed.pow i).symm.trans (by simpa only [one_pow] using fixed.pow j)
    exact same.mul_left _

lemma shiftWitness167 (b : ℕ) (u : Nat.Coprime b 10) (pos : 1 < b) :
    ∃ d : ℕ, ∀ k s : ℕ,
      b^(k+4*10^s) ≡ b^k [MOD 10^(d+s)] ∧
      ¬ b^(k+4*10^s) ≡ b^k [MOD 10^(d+s+1)] := by
  obtain ⟨d,z,p,hp,_,test⟩ := periodShift165 b pos u
  have relation (n i k : ℕ) :
      b^(k+4*i) ≡ b^k [MOD 10^(d+n)] ↔ 10^n / p^(min z n) ∣ i := by
    simpa only [one_mul, mul_zero, add_zero, Nat.modEq_zero_iff_dvd] using
      (test n i 0 k 1 (by decide)).1
  have scale (n : ℕ) : p^(min z n) ∣ 10^n :=
    (pow_dvd_pow p (min_le_right z n)).trans (pow_dvd_pow_of_dvd
      (show p ∣ 10 by rcases hp with rfl | rfl <;> decide) n)
  refine ⟨d,fun k s => ⟨(relation s _ _).mpr (Nat.div_dvd_of_dvd (scale s)),?_⟩⟩
  rw [add_assoc, relation]
  intro div
  have high := Nat.mul_dvd_mul_left (p^(min z (s+1))) div
  rw [Nat.mul_div_cancel' (scale (s+1)), pow_succ, mul_comm (p^_)] at high
  have bad : 10 ∣ p^(min z (s+1)) :=
    Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < (10:ℕ)^s) high
  rcases hp with rfl | rfl
  · have := (by decide : Nat.Prime 5).dvd_of_dvd_pow ((by decide : 5 ∣ 10).trans bad)
    omega
  · have := Nat.prime_two.dvd_of_dvd_pow ((by decide : 2 ∣ 10).trans bad)
    omega

theorem periodic167 (b m k l : ℕ) (u : Nat.Coprime b 10) (pos : 1 < b)
    (p : b^4 ≡ 1 [MOD 10^m]) (q : ¬ b^4 ≡ 1 [MOD 10^(m+1)]) (hl : m ≤ l) :
    b^(k+4*10^(l-m)) ≡ b^k [MOD 10^l] ∧ ¬ b^(k+4*10^(l-m)) ≡ b^k [MOD 10^(l+1)] := by
  obtain ⟨d,step⟩ := shiftWitness167 b u pos
  have root := step 0 0
  simp only [pow_zero,mul_one,zero_add,add_zero] at root
  have eq : d = m := by
    rcases lt_trichotomy d m with lt | eq | gt
    · exact (root.2 (p.of_dvd (pow_dvd_pow _ lt))).elim
    · exact eq
    · exact (q (root.1.of_dvd (pow_dvd_pow _ gt))).elim
  have res := step k (l-m)
  rwa [eq, Nat.add_sub_of_le hl] at res

theorem exists167 (b : ℕ) (u : Nat.Coprime b 10) (pos : 1 < b) :
    ∃ m : ℕ, 1 ≤ m ∧ b^4 ≡ 1 [MOD 10^m] ∧ ¬ b^4 ≡ 1 [MOD 10^(m+1)] := by
  obtain ⟨d,step⟩ := shiftWitness167 b u pos
  have root := step 0 0
  simp only [pow_zero,mul_one,zero_add,add_zero] at root
  refine ⟨d,?_,root⟩
  by_contra! h
  have cyc := Nat.ModEq.pow_totient u
  rw [show Nat.totient 10 = 4 by decide] at cyc
  have bad := root.2
  rw [show d = 0 by omega, zero_add, pow_one] at bad
  exact bad cyc

lemma same167 (d i x y : ℕ) (e : x ≡ y [MOD 10^d]) (hi : i < d) :
    x / 10^i % 10 = y / 10^i % 10 := by
  have div : 10^i * 10 ∣ 10^d := by rw [← pow_succ]; exact pow_dvd_pow _ hi
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y]
  exact congrArg (· / 10^i) (show x % (10^i * 10) = y % (10^i * 10) from e.of_dvd div)

theorem lift167 (b m k : ℕ) (u : Nat.Coprime b 10) (pos : 1 < b)
    (p : b^4 ≡ 1 [MOD 10^m]) (q : ¬ b^4 ≡ 1 [MOD 10^(m+1)])
    (ok : ∀ i < m, b^k/10^i%10 ≠ 0) :
    ∀ D K : ℕ, ∃ t ≥ K, ∀ i < D, b^(k+4*t)/10^i%10 ≠ 0 := by
  intro D K
  induction D with
  | zero => exact ⟨K,le_rfl,by simp⟩
  | succ D ih =>
    by_cases small : D < m
    · have eq : b^(k+4*K) ≡ b^k [MOD 10^m] := by
        rw [pow_add,pow_mul]
        simpa using (p.pow K).mul_left (b^k)
      exact ⟨K,le_rfl,fun i hi => by
        rw [same167 _ _ _ _ eq (by omega)]
        exact ok i (by omega)⟩
    obtain ⟨t,ht,good⟩ := ih
    by_cases z : b^(k+4*t)/10^D%10 = 0
    · let j := t+10^(D-m)
      obtain ⟨a,c⟩ := periodic167 b m (k+4*t) D u pos p q (le_of_not_gt small)
      rw [show k+4*t+4*10^(D-m) = k+4*j by unfold j; ring] at a c
      refine ⟨j,ht.trans (Nat.le_add_right _ _),?_⟩
      intro i hi
      rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl|lower
      · intro hz
        apply c
        rw [pow_succ, Nat.ModEq, Nat.mod_mul, Nat.mod_mul, hz, z]
        rw [Nat.ModEq] at a
        rw [a]
      · rw [same167 _ _ _ _ a lower]
        exact good _ lower
    · refine ⟨t,ht,?_⟩
      intro i hi
      rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl|lower
      · exact z
      · exact good i lower

lemma lowFive167 (x y m : ℕ) (cls : x ≡ y [MOD 5]) (unit : ¬ 5 ∣ y)
    (eq : x^4 ≡ y^4 [MOD 5^m]) : x ≡ y [MOD 5^m] := by
  have cl : (↑(5 : ℕ) : ℤ) ∣ (y:ℤ)-x := cls.dvd
  have nd : ¬ (↑(5 : ℕ) : ℤ) ∣ (y:ℤ) := by
    rwa [Int.natCast_dvd_natCast]
  rw [Nat.modEq_iff_dvd, Nat.cast_pow, pow_dvd_iff_le_emultiplicity]
  rw [Nat.modEq_iff_dvd, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
    pow_dvd_iff_le_emultiplicity,
    Int.emultiplicity_pow_sub_pow (by decide : Nat.Prime 5) (by decide) cl nd 4,
    emultiplicity_eq_zero.mpr (by decide : ¬(5:ℕ) ∣ 4), add_zero] at eq
  exact eq

lemma lowTwo167 (x y m : ℕ) (cls : x ≡ y [MOD 4]) (unit : ¬ 2 ∣ y)
    (eq : x^4 ≡ y^4 [MOD 2^(m+2)]) : x ≡ y [MOD 2^m] := by
  have cl : (4:ℤ) ∣ (y:ℤ)-x := cls.dvd
  have nd : ¬ (2:ℤ) ∣ (y:ℤ) := by exact_mod_cast unit
  rw [Nat.modEq_iff_dvd, Nat.cast_pow, pow_dvd_iff_le_emultiplicity]
  rw [Nat.modEq_iff_dvd, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
    pow_dvd_iff_le_emultiplicity] at eq
  change (↑(m+2:ℕ) : ℕ∞) ≤ emultiplicity (2:ℤ) ((y:ℤ)^(2^2:ℕ) - (x:ℤ)^(2^2:ℕ)) at eq
  rw [Int.two_pow_two_pow_sub_pow_two_pow 2 cl nd] at eq
  rw [Nat.cast_add, ENat.add_le_add_iff_right (ENat.natCast_ne_top 2)] at eq
  exact eq

-- Below the CRT modulus a root must equal its class representative.
lemma lowTable167 (b d cut : ℕ) (pos : 1 < b) (p : b^4 ≡ 1 [MOD 10^(d+2)])
    (C : Fin 8 → ℕ) (small : cut ≤ 2^d * 5^(d+2))
    (table : ∀ r : Fin 20, r.val^4%20 = 1 → ∃ j : Fin 8,
      C j < 2^d * 5^(d+2) ∧ C j %20 = r.val ∧ ¬2 ∣ C j ∧ ¬5 ∣ C j ∧
      (C j)^4 ≡ 1 [MOD 10^(d+2)] ∧ (C j = 1 ∨ cut ≤ C j)) : cut ≤ b := by
  by_contra! h
  have low : (b%20)^4%20 = 1 := by
    have div : 20 ∣ 10^(d+2) :=
      (by decide : 20 ∣ (10:ℕ)^2).trans (pow_dvd_pow _ (by omega))
    have hb := p.of_dvd div
    rw [Nat.ModEq, Nat.pow_mod] at hb
    exact hb
  obtain ⟨j, lt, cl, odd, five, hy, gap⟩ :=
    table ⟨b%20, Nat.mod_lt _ (by decide)⟩ low
  have cls : b ≡ C j [MOD 20] := cl.symm
  have eq := p.trans hy.symm
  have crt : b ≡ C j [MOD 2^d * 5^(d+2)] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul
      (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 5))).mp
    exact ⟨lowTwo167 _ _ _ (cls.of_dvd (by decide)) odd
        (eq.of_dvd (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) _)),
      lowFive167 _ _ _ (cls.of_dvd (by decide)) five
        (eq.of_dvd (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _))⟩
  have ident := crt.eq_of_lt_of_lt (h.trans_le small) lt
  omega

theorem sizeCut167 (b m : ℕ) (pos : 1 < b) (p : b^4 ≡ 1 [MOD 10^m]) :
    10^(min m 32 - 1) ≤ b^2 := by
  have estimate (u t : ℕ) (up : min m 32 ≤ u) (lo : t ≤ b)
      (check : 10^(u-1) ≤ t^2) : 10^(min m 32 - 1) ≤ b^2 :=
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right up 1)).trans
      (check.trans (Nat.pow_le_pow_left lo _))
  by_cases a : m ≤ 1
  · exact estimate 1 1 (by omega) pos.le (by decide)
  by_cases a2 : m = 2
  · have lo : 7 ≤ b := by
      by_contra! lt
      have check : ∀ x : Fin 7, 1 < x.val → ¬ x.val^4 ≡ 1 [MOD 10^2] := by decide +kernel
      exact check ⟨b, lt⟩ pos (a2 ▸ p)
    exact estimate 2 7 (by omega) lo (by decide)
  by_cases a4 : m ≤ 4
  · have lo : 57 ≤ b := by
      by_contra! lt
      have check : ∀ x : Fin 57, 1 < x.val → ¬ x.val^4 ≡ 1 [MOD 10^3] := by decide +kernel
      exact check ⟨b, lt⟩ pos (p.of_dvd (pow_dvd_pow _ (by omega)))
    exact estimate 4 57 (by omega) lo (by decide)
  by_cases a7 : m ≤ 7
  · refine estimate 7 2057 (by omega) ?_ (by decide)
    exact lowTable167 b 3 2057 pos (p.of_dvd (pow_dvd_pow _ (by omega)))
      (fun j => [1,2057,4193,6249,18751,20807,22943,24999].getD j.val 0)
      (by decide) (by decide +kernel)
  by_cases a12 : m ≤ 12
  · refine estimate 12 781249 (by omega) ?_ (by decide)
    exact lowTable167 b 6 781249 pos (p.of_dvd (pow_dvd_pow _ (by omega)))
      (fun j => [1,781249,7922943,8704193,16295807,17077057,24218751,24999999].getD j.val 0)
      (by decide) (by decide +kernel)
  by_cases a23 : m ≤ 23
  · refine estimate 23 163574218751 (by omega) ?_ (by decide)
    exact lowTable167 b 11 163574218751 pos (p.of_dvd (pow_dvd_pow _ (by omega)))
      (fun j => [1,163574218751,918092077057,1081666295807,
        1418333704193,1581907922943,2336425781249,2499999999999].getD j.val 0)
      (by decide) (by decide +kernel)
  refine estimate 32 45215487480163574218751 (by omega) ?_ (by decide)
  exact lowTable167 b 22 45215487480163574218751 pos (p.of_dvd (pow_dvd_pow _ (by omega)))
    (fun j => [1,45215487480163574218751,67196359523418092077057,
      112411847003581666295807,137588152996418333704193,182803640476581907922943,
      204784512519836425781249,249999999999999999999999].getD j.val 0)
    (by decide) (by decide +kernel)

theorem roots167 (x M : ℕ) (large : 34 ≤ M) (root : x^4 ≡ 1 [MOD 10^M])
    (ok : ∀ i < 32, x/10^i%10 ≠ 0) : x % 100 = 99 := by
  let Q := 2^32 * 5^34
  -- One representative modulo Q for each unit class modulo 20.
  -- Each has four lifts modulo 10^34, all checked below.
  let C (j : Fin 8) : ℕ := [1, 161423787862411847003581666295807,
    508213239954784512519836425781249, 669637027817196359523418092077057,
    1830362972182803640476581907922943, 1991786760045215487480163574218751,
    2338576212137588152996418333704193, 2499999999999999999999999999999999].getD j.val 0
  have table : ∀ r : Fin 20, r.val^4%20 = 1 → ∃ j : Fin 8,
      C j < Q ∧ C j % 20 = r.val ∧ ¬2 ∣ C j ∧ ¬5 ∣ C j ∧
      (C j)^4 ≡ 1 [MOD 10^34] ∧ ∀ t : Fin 4,
        (C j + Q*t.val)%100 = 99 ∨ ∃ u : Fin 32, (C j + Q*t.val)/10^u.val%10 = 0 := by
    decide +kernel
  have rt : x^4 ≡ 1 [MOD 10^34] := root.of_dvd (pow_dvd_pow _ large)
  have low : (x%20)^4%20 = 1 := by
    have h := rt.of_dvd (by decide : 20 ∣ 10^34)
    rw [Nat.ModEq, Nat.pow_mod] at h
    exact h
  obtain ⟨j, lt, cl, odd, five, hy, lifts⟩ :=
    table ⟨x%20, Nat.mod_lt _ (by decide)⟩ low
  have cls : x ≡ C j [MOD 20] := cl.symm
  have eq := rt.trans hy.symm
  have crt : x ≡ C j [MOD Q] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul
      (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 5))).mp
    exact ⟨lowTwo167 _ _ 32 (cls.of_dvd (by decide)) odd (eq.of_dvd (by decide)),
      lowFive167 _ _ 34 (cls.of_dvd (by decide)) five (eq.of_dvd (by decide))⟩
  have rem : x%10^34%Q = C j := by
    rw [Nat.mod_mod_of_dvd _ (by decide : Q ∣ 10^34)]
    exact Eq.trans crt (Nat.mod_eq_of_lt lt)
  have small : x%10^34 / Q < 4 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < Q)).mpr
      (by rw [show 4 * Q = 10^34 by decide]; exact Nat.mod_lt _ (by decide))
  let t : Fin 4 := ⟨x%10^34 / Q, small⟩
  have rep : C j + Q*t.val = x%10^34 := by
    rw [← rem]
    exact Nat.mod_add_div _ _
  rcases lifts t with good|⟨u, bad⟩
  · rw [rep, Nat.mod_mod_of_dvd _ (by decide : 100 ∣ 10^34)] at good
    exact good
  · have dv : 10^u.val * 10 ∣ 10^34 := by
      rw [← pow_succ]
      exact pow_dvd_pow 10 (show u.val+1 ≤ 34 by have := u.isLt; omega)
    rw [rep, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ dv,
      Nat.mod_mul_right_div_self] at bad
    exact (ok u.val u.isLt bad).elim

-- At modulus 10^33 the residue conclusion can fail.
theorem rootsSharp167 :
    let x := 258213239954784512519836425781249
    x^4 ≡ 1 [MOD 10^33] ∧ (∀ i : Fin 33, x/10^i.val%10 ≠ 0) ∧ x%100 ≠ 99 := by
  decide +kernel

theorem minus167 (x m : ℕ) (large : 2 ≤ m)
    (root : x^4 ≡ 1 [MOD 10^m]) (last : x%100 = 99) :
    ∀ i < m, x/10^i%10 ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le large
  let q := x / 100
  have hx : x = 100*q + 99 := by unfold q; omega
  let A := 50*q + 49
  let C := 5000*q^2 + 9900*q + 4901
  have ca : Nat.Coprime 10 A := by
    rw [Nat.Coprime, Nat.gcd_rec, show A % 10 = 9 by unfold A; omega]
    decide
  have cc : Nat.Coprime 10 C := by
    rw [Nat.Coprime, Nat.gcd_rec, show C % 10 = 1 by unfold C; omega]
    decide
  have factor : x^4 = 1 + 4*(x+1)*(A*C) := by
    rw [hx]
    unfold A C
    ring
  have d := root.symm.dvd'
  rw [factor, Nat.add_sub_cancel_left] at d
  have dv : 10^(2+k) ∣ 4*(x+1) :=
    ((ca.mul_right cc).pow_left (2+k)).dvd_of_dvd_mul_right d
  intro i hi zero
  have md : 10^(i+1) ∣ 4*(x+1) := (pow_dvd_pow 10 hi).trans dv
  have cut : x % 10^(i+1) = x % 10^i := by
    rw [pow_succ, Nat.mod_mul, zero, mul_zero, add_zero]
  have low : 4*(x%10^i+1) ≡ 0 [MOD 10^(i+1)] := by
    have e := (Nat.mod_modEq x (10^(i+1))).add_right 1
    rw [cut] at e
    exact (e.mul_left 4).trans (Nat.modEq_zero_iff_dvd.mpr md)
  have impossible := Nat.le_of_dvd (by positivity) (Nat.modEq_zero_iff_dvd.mp low)
  rw [pow_succ] at impossible
  have small := Nat.mod_lt x (by positivity : 0 < 10^i)
  omega


theorem edge167 (x : ℕ) (root : x^4 ≡ 1 [MOD 10^33])
    (ok : ∀ i < 32, x/10^i%10 ≠ 0) : x/10^32%10 ≠ 0 := by
  let Q := 2^31 * 5^33
  -- One representative modulo Q for each unit class modulo 20.
  -- Each has four lifts modulo 10^33, all checked below.
  let C (j : Fin 8) : ℕ := [1, 8213239954784512519836425781249,
    80362972182803640476581907922943, 88576212137588152996418333704193,
    161423787862411847003581666295807, 169637027817196359523418092077057,
    241786760045215487480163574218751, 249999999999999999999999999999999].getD j.val 0
  have table : ∀ r : Fin 20, r.val^4%20 = 1 → ∃ j : Fin 8,
      C j < Q ∧ C j % 20 = r.val ∧ ¬2 ∣ C j ∧ ¬5 ∣ C j ∧
      (C j)^4 ≡ 1 [MOD 10^33] ∧ ∀ t : Fin 4,
        (C j + Q*t.val)/10^32 ≠ 0 ∨ ∃ u : Fin 32, (C j + Q*t.val)/10^u.val%10 = 0 := by
    decide +kernel
  have low : (x%20)^4%20 = 1 := by
    have h := root.of_dvd (by decide : 20 ∣ 10^33)
    rw [Nat.ModEq, Nat.pow_mod] at h
    exact h
  obtain ⟨j, lt, cl, odd, five, hy, lifts⟩ :=
    table ⟨x%20, Nat.mod_lt _ (by decide)⟩ low
  have cls : x ≡ C j [MOD 20] := cl.symm
  have eq := root.trans hy.symm
  have crt : x ≡ C j [MOD Q] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul
      (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 5))).mp
    exact ⟨lowTwo167 _ _ 31 (cls.of_dvd (by decide)) odd (eq.of_dvd (by decide)),
      lowFive167 _ _ 33 (cls.of_dvd (by decide)) five (eq.of_dvd (by decide))⟩
  have rem : x%10^33%Q = C j := by
    rw [Nat.mod_mod_of_dvd _ (by decide : Q ∣ 10^33)]
    exact Eq.trans crt (Nat.mod_eq_of_lt lt)
  have small : x%10^33 / Q < 4 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < Q)).mpr
      (by rw [show 4 * Q = 10^33 by decide]; exact Nat.mod_lt _ (by decide))
  let t : Fin 4 := ⟨x%10^33 / Q, small⟩
  have rep : C j + Q*t.val = x%10^33 := by
    rw [← rem]
    exact Nat.mod_add_div _ _
  rcases lifts t with good|⟨u, bad⟩
  · rw [rep] at good
    rw [← Nat.mod_mul_right_div_self, ← pow_succ]
    exact good
  · have dv : 10^u.val * 10 ∣ 10^33 := by
      rw [← pow_succ]
      exact pow_dvd_pow _ (show u.val+1 ≤ 33 by omega)
    rw [rep, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ dv,
      Nat.mod_mul_right_div_self] at bad
    exact (ok u.val u.isLt bad).elim


theorem adic167 (b m k : ℕ) (u : Nat.Coprime b 10) (pos : 1 < b)
    (p : b^4 ≡ 1 [MOD 10^m]) (q : ¬ b^4 ≡ 1 [MOD 10^(m+1)]) :
    (∀ i < min m 32, b^k/10^i%10 ≠ 0) ↔
      ∀ D K : ℕ, ∃ t ≥ K, ∀ i < D, b^(k+4*t)/10^i%10 ≠ 0 := by
  constructor
  · intro ok
    apply lift167 b m k u pos p q
    have root : (b^k)^4 ≡ 1 [MOD 10^m] := by
      rw [pow_right_comm]
      simpa only [one_pow] using p.pow k
    by_cases small : m ≤ 32
    · simpa only [min_eq_left small] using ok
    rw [min_eq_right (by omega : 32 ≤ m)] at ok
    by_cases e : m = 33
    · subst m
      intro i hi
      rcases lt_or_eq_of_le (show i ≤ 32 by omega) with x|rfl
      · exact ok i x
      · exact edge167 (b^k) root ok
    exact minus167 _ _ (by omega) root (roots167 _ m (by omega) root ok)
  · intro h i hi
    obtain ⟨t,_,e⟩ := h m 0
    have same : b^(k+4*t) ≡ b^k [MOD 10^m] := by
      rw [pow_add,pow_mul]
      simpa using (p.pow t).mul_left (b^k)
    rw [← same167 _ _ _ _ same (by omega)]
    exact e _ (by omega)

theorem hole167 (B P s r : ℕ) (hB : 0 < B) (hP : 10 ≤ P) (sh : 10^s = B*P)
    (f : ℕ → ℕ) (lt : ∀ i < P, f i < 10^s) (res : ∀ i < P, f i % B = r % B)
    (inj : ∀ i < P, ∀ j < P, f i = f j → i = j) :
    ∃ i < P, 10 * f i < 10^s := by
  let g (i : Fin P) : Fin P := ⟨f i / B, (Nat.div_lt_iff_lt_mul hB).mpr (by
    rw [Nat.mul_comm, ← sh]
    exact lt i i.isLt)⟩
  have one : Function.Injective g := by
    intro i j h
    have same : f i / B = f j / B := congrArg Fin.val h
    apply Fin.ext
    apply inj i i.isLt j j.isLt
    calc
      f i = f i % B + B * (f i / B) := (Nat.mod_add_div _ _).symm
      _ = f j := by rw [same, res i i.isLt, ← res j j.isLt, Nat.mod_add_div]
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective one ⟨0, by omega⟩
  have zero : f i / B = 0 := congrArg Fin.val hi
  have small : f i < B := by
    have h := (Nat.div_lt_iff_lt_mul hB).mp (show f i / B < 1 by omega)
    simpa using h
  refine ⟨i, i.isLt, ?_⟩
  rw [sh, Nat.mul_comm B P]
  exact (Nat.mul_lt_mul_of_pos_left small (by decide : 0 < 10)).trans_le
    (Nat.mul_le_mul_right B hP)

theorem size167 (z p : ℕ) (hp : p = 2 ∨ p = 5) :
    ∃ s P : ℕ, 1 ≤ s ∧ s ≤ 4 ∧ 10 ≤ P ∧ P ≤ 80 ∧ 10^s = p^(min z s)*P := by
  rcases hp with rfl | rfl
  · by_cases h : 2 ≤ z
    · exact ⟨2, 25, by rw [min_eq_right h]; decide⟩
    · interval_cases z
      · exact ⟨1, 10, by decide⟩
      · exact ⟨2, 50, by decide⟩
  · by_cases h : 4 ≤ z
    · exact ⟨4, 16, by rw [min_eq_right h]; decide⟩
    · interval_cases z
      · exact ⟨1, 10, by decide⟩
      · exact ⟨2, 20, by decide⟩
      · exact ⟨3, 40, by decide⟩
      · exact ⟨4, 80, by decide⟩


lemma earlyHole167 (B P s r : ℕ) (hB : 0 < B) (hP : 10 ≤ P) (h80 : P ≤ 80)
    (sh : 10^s = B*P) (f : ℕ → ℕ)
    (lt : ∀ i < P, f i < 10^s) (res : ∀ i < P, f i % B = r % B)
    (inj : ∀ i < P, ∀ j < P, f i = f j → i = j) :
    ∃ i < 73, 10 * f i < 10^s := by
  by_cases short : P ≤ 73
  · obtain ⟨i,hi,low⟩ := hole167 B P s r hB hP sh f lt res inj
    exact ⟨i,hi.trans_le short,low⟩
  let g (i : ℕ) := f i / B
  by_contra! h
  have large : (range 73).card ≤ (Ico (P-72) P).card := by
    refine card_le_card_of_injOn g ?_ ?_
    · intro i hi
      have u := mem_range.mp hi
      have ip : i < P := by omega
      refine mem_Ico.mpr ⟨?_,?_⟩
      · by_contra! bad
        have small := (Nat.div_lt_iff_lt_mul hB).mp (show f i / B < P-72 from bad)
        have impossible : 10 * f i < 10^s := calc
          _ < 10 * ((P-72)*B) := Nat.mul_lt_mul_of_pos_left small (by decide)
          _ = 10*(P-72)*B := by rw [mul_assoc]
          _ ≤ P*B := Nat.mul_le_mul_right _ (by omega)
          _ = _ := by rw [mul_comm, ← sh]
        exact (h i u).not_gt impossible
      · have val : g i < P := (Nat.div_lt_iff_lt_mul hB).mpr (by
          rw [mul_comm, ← sh]
          exact lt i ip)
        exact val
    · intro i hi j hj eq
      have ip := (mem_range.mp hi).trans (lt_of_not_ge short)
      have jp := (mem_range.mp hj).trans (lt_of_not_ge short)
      apply inj i ip j jp
      unfold g at eq
      calc
        f i = f i % B + B*(f i / B) := (Nat.mod_add_div _ _).symm
        _ = f j := by rw [eq, res i ip, ← res j jp, Nat.mod_add_div]
  rw [card_range, Nat.card_Ico] at large
  omega

theorem quick167 (b w : ℕ) (u : Nat.Coprime b 10) (hu : Nat.Coprime w 10)
    (hb : 1 < b) : ∃ i < 73, 0 ∈ Nat.digits 10 (w*b^(5+4*i)) := by
  obtain ⟨m,z,p,hp,hm,shift⟩ := periodShift165 b hb u
  obtain ⟨s,P,hs,h4,hP,h80,shape⟩ := size167 z p hp
  let B := p^(min z s)
  have bp : 0 < B := pow_pos (by omega) _
  have div : B ∣ 10^s := ⟨P,shape⟩
  let f (i : ℕ) := w*b^(5+4*i)
  let g (i : ℕ) := f i / 10^m % 10^s
  have res (i : ℕ) (_ : i < P) : g i % B = f 0 / 10^m % B := by
    have low : f i ≡ f 0 [MOD 10^m*B] := (shift s i 0 5 w hu).2
    unfold g
    rw [Nat.mod_mod_of_dvd _ div, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (f 0)]
    exact congrArg (· / 10^m) (show f i % (10^m*B) = f 0 % (10^m*B) from low)
  have inj (i : ℕ) (hi : i < P) (j : ℕ) (hj : j < P) (eq : g i = g j) : i = j := by
    have low : f i ≡ f j [MOD 10^m] := (shift s i j 5 w hu).2.of_dvd (dvd_mul_right _ _)
    have full : f i ≡ f j [MOD 10^(m+s)] := by
      unfold g at eq
      rw [pow_add, Nat.ModEq, Nat.mod_mul, Nat.mod_mul, eq]
      rw [show f i % 10^m = f j % 10^m from low]
    have close := (shift s i j 5 w hu).1.mp full
    rw [shape, Nat.mul_div_cancel_left _ bp] at close
    exact close.eq_of_lt_of_lt hi hj
  obtain ⟨i,hi,hole⟩ := earlyHole167 B P s (f 0 / 10^m) bp hP h80 shape g
    (fun _ _ => Nat.mod_lt _ (by positivity)) res inj
  refine ⟨i,hi,?_⟩
  have small : g i < 10^(s-1) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 10)
    rwa [← pow_succ', Nat.sub_add_cancel hs]
  have b3 : 3 ≤ b := by
    by_contra! h
    rw [show b = 2 by omega] at u
    exact (by decide : ¬ Nat.Coprime 2 10) u
  have wp : 0 < w := by
    by_contra! h
    rw [show w = 0 by omega] at hu
    exact (by decide : ¬ Nat.Coprime 0 10) hu
  have fixed : 10^m * B ∣ b^4-1 := by
    have d := (shift s 1 0 0 1 (by decide)).2
    simp only [mul_one,zero_add,one_mul,mul_zero,pow_zero] at d
    exact d.symm.dvd'
  have size : 10^(m+s) ≤ 80*b^4 := calc
    _ = P*(10^m*B) := by rw [pow_add, shape]; unfold B; ring
    _ ≤ 80*b^4 := Nat.mul_le_mul h80 ((Nat.le_of_dvd
      (Nat.sub_pos_of_lt (one_lt_pow₀ hb (by decide))) fixed).trans (Nat.sub_le _ _))
  have digits : 10^(m+(s-1)) ≤ b^5 := by
    by_cases large : 8 ≤ b
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 10)
      rw [← pow_succ', add_assoc, Nat.sub_add_cancel hs, pow_succ b]
      exact size.trans (by nlinarith [Nat.mul_le_mul_left (b^4) large])
    by_cases is3 : b = 3
    · subst b
      have last : m+s < 4 :=
        (pow_lt_pow_iff_right₀ (by decide : 1 < (10:ℕ))).mp (size.trans_lt (by decide))
      exact (Nat.pow_le_pow_right (by decide : 0 < 10)
        (show m+(s-1) ≤ 2 by omega)).trans (by decide)
    have is7 : b = 7 := by
      interval_cases b <;> first | rfl | contradiction
    subst b
    have last : m+s < 6 :=
      (pow_lt_pow_iff_right₀ (by decide : 1 < (10:ℕ))).mp (size.trans_lt (by decide))
    exact (Nat.pow_le_pow_right (by decide : 0 < 10)
      (show m+(s-1) ≤ 4 by omega)).trans (by decide)
  have bound : 10^(m+(s-1)) ≤ w*b^(5+4*i) :=
    (digits.trans (Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 5 ≤ 5+4*i))).trans
      (Nat.le_mul_of_pos_left _ wp)
  have ix := (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr bound
  have eq := Nat.getD_digits (w*b^(5+4*i)) (m+(s-1)) (by decide : 2 ≤ 10)
  rw [List.getD_eq_getElem _ _ ix, pow_add (10:ℕ) m, ← Nat.div_div_eq_div_mul,
    ← Nat.mod_mul_right_div_self, ← pow_succ, Nat.sub_add_cancel hs,
    Nat.div_eq_of_lt small] at eq
  exact eq ▸ List.getElem_mem ix

theorem avoid167 (b a d : ℕ) (pos : 1 < b) (u : Nat.Coprime b 10) (hd : 0 < d) :
    ∃ i < 294, 0 ∈ Nat.digits 10 (b^(a+d*i)) := by
  obtain ⟨j,hj,h⟩ := quick167 (b^d) (b^a) (u.pow_left _) (u.pow_left _) (one_lt_pow₀ pos hd.ne')
  exact ⟨5+4*j,by omega,by rwa [pow_add,pow_mul]⟩

theorem avoidClass167 (b r a d : ℕ) (pos : 1 < b) (u : Nat.Coprime b 10) (hd : 0 < d) :
    ∃ i < 75, 0 ∈ Nat.digits 10 (b^(r+4*(a+d*i))) := by
  obtain ⟨j,hj,h⟩ := quick167 (b^d) (b^(r+4*a+3*d)) (u.pow_left _) (u.pow_left _)
    (one_lt_pow₀ pos hd.ne')
  refine ⟨j+2,by omega,?_⟩
  rw [show r+4*(a+d*(j+2)) = (r+4*a+3*d) + d*(5+4*j) by ring,pow_add,pow_mul]
  exact h

theorem sharp167 :
    let b := 8213239954784512519836425781249
    (0 ∉ Nat.digits 10 b) ∧ (∀ k : ℕ, 2 ≤ k → 0 ∈ Nat.digits 10 (b^k)) ∧
    (∀ i < 31, b/10^i%10 ≠ 0) ∧ b^2 ≡ 1 [MOD 10^32] := by
  intro b
  have two : b^2 ≡ 1 [MOD 10^32] := by decide +kernel
  have small : b < 10^31 := by decide +kernel
  have digits : ∀ i < 31, b/10^i%10 ≠ 0 := by
    have test : ∀ i : Fin 31, b/10^i.val%10 ≠ 0 := by decide +kernel
    exact fun i hi => test ⟨i, hi⟩
  refine ⟨?_, ?_, digits, two⟩
  · intro h
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
    apply digits i (hi.trans_le ((Nat.digits_length_le_iff (by decide : 1 < 10) b).mpr small))
    rw [← Nat.getD_digits b i (by decide : 2 ≤ 10), List.getD_eq_getElem _ 0 hi, he]
  · have residues (j : ℕ) : b^j ≡ 1 [MOD 10^32] ∨ b^j ≡ b [MOD 10^32] := by
      induction j with
      | zero => exact Or.inl (by rw [pow_zero])
      | succ j ih =>
        rw [pow_succ b j]
        rcases ih with h | h
        · exact Or.inr (by simpa only [one_mul] using h.mul_right b)
        · exact Or.inl ((h.mul_right b).trans (by rw [← pow_two]; exact two))
    intro k hk
    have len : 31 < (Nat.digits 10 (b^k)).length := by
      apply (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr
      exact (show 10^31 ≤ b^2 by decide +kernel).trans
        (Nat.pow_le_pow_right (by decide +kernel : 0 < b) hk)
    have low : b^k % 10^32 < 10^31 := by
      rcases residues k with h | h
      · exact (show b^k % 10^32 = 1 % 10^32 from h).trans_lt (by decide)
      · exact (show b^k % 10^32 = b % 10^32 from h).trans_lt
          ((Nat.mod_le _ _).trans_lt small)
    refine List.mem_iff_getElem.mpr ⟨31, len, ?_⟩
    rw [← List.getD_eq_getElem _ 0 len, Nat.getD_digits _ _ (by decide : 2 ≤ 10),
      ← Nat.mod_mul_right_div_self, ← pow_succ]
    exact Nat.div_eq_of_lt low


theorem near167 (b r : ℕ) (root : b^4 ≡ 1 [MOD 100]) (hr : r < 4)
    (last : b^r % 100 = 99) : b%100 = 99 ∧ r%2 = 1 := by
  have check : ∀ a : Fin 100, ∀ j : Fin 4,
      a.val^4 % 100 = 1 → a.val^j.val % 100 = 99 → a.val = 99 ∧ j.val%2 = 1 := by
    decide +kernel
  rw [Nat.ModEq, Nat.pow_mod] at root
  rw [Nat.pow_mod] at last
  exact check ⟨b%100, Nat.mod_lt _ (by decide)⟩ ⟨r, hr⟩ root last

theorem nearAny167 (b r : ℕ) (root : b^4 ≡ 1 [MOD 100])
    (last : b^r % 100 = 99) : b%100 = 99 ∧ r%2 = 1 := by
  have eq : b^r ≡ b^(r%4) [MOD 100] := by
    have split : b^r = b^(r%4)*(b^4)^(r/4) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    rw [split]
    simpa only [one_pow, mul_one] using (root.pow (r/4)).mul_left (b^(r%4))
  have h := near167 b (r%4) root (Nat.mod_lt _ (by decide)) (Eq.trans eq.symm last)
  rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)] at h

lemma recur167 (b m k t : ℕ) (p : b^4 ≡ 1 [MOD 10^m]) :
    b^(k+4*t) ≡ b^k [MOD 10^m] := by
  rw [pow_add,pow_mul]
  simpa only [one_pow,mul_one] using (p.pow t).mul_left (b^k)

theorem cutoff167 (b m k : ℕ) (u : Nat.Coprime b 10) (pos : 1 < b)
    (p : b^4 ≡ 1 [MOD 10^m]) (q : ¬ b^4 ≡ 1 [MOD 10^(m+1)]) :
    (∃ t : ℕ, ∀ i < 32, b^(k+4*t)/10^i%10 ≠ 0) ↔
      ∀ D K : ℕ, ∃ t ≥ K, ∀ i < D, b^(k+4*t)/10^i%10 ≠ 0 := by
  constructor
  · rintro ⟨t,ok⟩
    apply (adic167 b m k u pos p q).mp
    intro i hi
    rw [← same167 _ _ _ _ (recur167 b m k t p) (by omega)]
    exact ok _ (by omega)
  · intro h
    obtain ⟨t,_,e⟩ := h 32 0
    exact ⟨t,e⟩

theorem fourTests167 (b m : ℕ) (u : Nat.Coprime b 10) (pos : 1 < b)
    (p : b^4 ≡ 1 [MOD 10^m]) (q : ¬ b^4 ≡ 1 [MOD 10^(m+1)]) :
    (∃ r < 4, ∀ i < min m 32, b^r/10^i%10 ≠ 0) ↔
      ∃ k : ℕ, ∀ i < 32, b^k/10^i%10 ≠ 0 := by
  constructor
  · rintro ⟨r,_,ok⟩
    obtain ⟨t,_,h⟩ := (adic167 b m r u pos p q).mp ok 32 0
    exact ⟨r+4*t,h⟩
  · rintro ⟨k,ok⟩
    refine ⟨k%4, Nat.mod_lt _ (by decide), ?_⟩
    intro i hi
    have e := recur167 b m (k%4) (k/4) p
    rw [Nat.mod_add_div] at e
    rw [← same167 _ _ _ _ e (by omega)]
    exact ok _ (by omega)

theorem everyLength167 (b : ℕ) (u : Nat.Coprime b 10) (pos : 1 < b) :
    (∃ k : ℕ, ∀ i < 32, b^k/10^i%10 ≠ 0) ↔
      ∀ D K : ℕ, ∃ k ≥ K, ∀ i < D, b^k/10^i%10 ≠ 0 := by
  obtain ⟨m,_,p,q⟩ := exists167 b u pos
  constructor
  · rintro ⟨k,ok⟩ D K
    have h := (cutoff167 b m k u pos p q).mp ⟨0,by simpa using ok⟩
    obtain ⟨t,ht,good⟩ := h D K
    exact ⟨k+4*t,by omega,good⟩
  · intro h
    obtain ⟨k,_,good⟩ := h 32 0
    exact ⟨k,good⟩

theorem sharpCutoff167 :
    let b := 8213239954784512519836425781249
    1 < b ∧ Nat.Coprime b 10 ∧
    (∀ K : ℕ, ∃ k ≥ K, ∀ i < 31, b^k/10^i%10 ≠ 0) ∧
    (∀ k : ℕ, b^k/10^31%10 = 0) := by
  intro b
  obtain ⟨_,_,test,two⟩ := sharp167
  have odd (j : ℕ) : b^(1+2*j) ≡ b [MOD 10^32] := by
    rw [pow_add,pow_one,pow_mul]
    simpa only [one_pow,mul_one] using (two.pow j).mul_left b
  refine ⟨by decide,by decide,?_,?_⟩
  · intro K
    refine ⟨1+2*K,by omega,fun i hi => ?_⟩
    rw [same167 _ _ _ _ (odd K) (by omega)]
    exact test i hi
  · intro k
    by_cases h : k%2=1
    · have eq := odd (k/2)
      rw [← h, Nat.mod_add_div] at eq
      rw [same167 _ _ _ _ eq (by decide)]
      decide
    · have eq : b^k ≡ 1 [MOD 10^32] := by
        rw [show k = 2*(k/2) by omega,pow_mul]
        simpa only [one_pow] using two.pow (k/2)
      rw [same167 _ _ _ _ eq (by decide)]
      decide

theorem enter167 (b m k : ℕ) (pos : 1 < b) (p : b^4 ≡ 1 [MOD 10^m])
    (hk : 2 ≤ k) (ok : 0 ∉ Nat.digits 10 (b^k)) :
    ∀ i < min m 32, b^(k%4)/10^i%10 ≠ 0 := by
  intro i hi
  have eq := recur167 b m (k%4) (k/4) p
  rw [Nat.mod_add_div] at eq
  have size : 10^i ≤ b^k :=
    (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : i ≤ min m 32 - 1)).trans
      ((sizeCut167 b m pos p).trans (Nat.pow_le_pow_right (by omega) hk))
  have ix := (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr size
  rw [← same167 _ _ _ _ eq (by omega), ← Nat.getD_digits _ _ (by decide : 2 ≤ 10),
    List.getD_eq_getElem _ 0 ix]
  intro hz
  exact ok (hz ▸ List.getElem_mem ix)

theorem terminal167 (b : ℕ) (u : Nat.Coprime b 10) (pos : 1 < b)
    (h : ¬ ∃ k : ℕ, ∀ i < 32, b^k/10^i%10 ≠ 0) :
    ∀ k ≥ 2, 0 ∈ Nat.digits 10 (b^k) := by
  obtain ⟨m,_,p,q⟩ := exists167 b u pos
  intro k hk
  by_contra ok
  exact h ((fourTests167 b m u pos p q).mp
    ⟨k%4,Nat.mod_lt _ (by decide),enter167 b m k pos p hk ok⟩)

theorem unit167 (b : ℕ) (odd : b%2=1) (five : b%5 ≠ 0) : Nat.Coprime b 10 := by
  have u2 : Nat.Coprime 2 b := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h => by have := Nat.mod_eq_zero_of_dvd h; omega)
  have u5 : Nat.Coprime 5 b := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr
    (fun h => five (Nat.mod_eq_zero_of_dvd h))
  exact (u2.mul_left u5).symm

theorem nearCut167 (b m r : ℕ) (p : b^4 ≡ 1 [MOD 10^m])
    (q : ¬ b^4 ≡ 1 [MOD 10^(m+1)])
    (ok : ∀ i < min m 32, b^r/10^i%10 ≠ 0) :
    (b%100 = 99 ∧ r%2 = 1) ∨ (b%100 ≠ 99 ∧ m ≤ 33) := by
  have high (large : 34 ≤ m) : b%100 = 99 ∧ r%2 = 1 := by
    have root : (b^r)^4 ≡ 1 [MOD 10^m] := by
      rw [pow_right_comm]
      simpa only [one_pow] using p.pow r
    have a := roots167 _ _ large root (fun i hi => ok i (by omega))
    exact nearAny167 b r (p.of_dvd (pow_dvd_pow 10 (by omega : 2 ≤ m))) a
  by_cases near : b%100 = 99
  · left
    refine ⟨near,?_⟩
    by_contra bad
    have base : b^2 ≡ 1 [MOD 100] := by
      rw [Nat.ModEq,Nat.pow_mod,near]
    have last : b^r ≡ 1 [MOD 100] := by
      rw [show r = 2*(r/2) by omega,pow_mul]
      simpa only [one_pow] using base.pow (r/2)
    by_cases h : 2 ≤ m
    · exact ok 1 (by omega) (same167 2 1 _ _ last (by decide))
    · apply q
      have sq := base.pow 2
      rw [← pow_mul,one_pow] at sq
      exact sq.of_dvd (pow_dvd_pow 10 (by omega : m+1 ≤ 2))
  · right
    exact ⟨near, by by_contra! h; exact near (high h).1⟩

theorem represent167 (b d : ℕ) (p : b^4 ≡ 1 [MOD 10^(d+2)]) (cap : d ≤ 30) :
    let C : List ℕ := [1, 161423787862411847003581666295807,
      508213239954784512519836425781249, 669637027817196359523418092077057,
      1830362972182803640476581907922943, 1991786760045215487480163574218751,
      2338576212137588152996418333704193, 2499999999999999999999999999999999]
    let Q := 2^d * 5^(d+2)
    ∃ j : Fin 8, ∃ t : Fin 4, b%10^(d+2) = C.getD j.val 0 % Q + Q*t.val := by
  intro C Q
  have table : ∀ r : Fin 20, r.val^4%20 = 1 → ∃ j : Fin 8,
      C.getD j.val 0 % 20 = r.val ∧ ¬2 ∣ C.getD j.val 0 ∧ ¬5 ∣ C.getD j.val 0 ∧
      (C.getD j.val 0)^4 ≡ 1 [MOD 10^34] := by
    decide +kernel
  have low : (b%20)^4%20 = 1 := by
    have div : 20 ∣ 10^(d+2) :=
      (by decide : 20 ∣ (10:ℕ)^2).trans (pow_dvd_pow _ (by omega))
    have hb := p.of_dvd div
    rw [Nat.ModEq, Nat.pow_mod] at hb
    exact hb
  obtain ⟨j, cl, odd, five, hy⟩ := table ⟨b%20, Nat.mod_lt _ (by decide)⟩ low
  have cls : b ≡ C.getD j.val 0 [MOD 20] := cl.symm
  have eq := p.trans (hy.of_dvd (pow_dvd_pow _ (by omega))).symm
  have crt : b ≡ C.getD j.val 0 [MOD Q] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul
      (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 5))).mp
    exact ⟨lowTwo167 _ _ _ (cls.of_dvd (by decide)) odd
        (eq.of_dvd (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) _)),
      lowFive167 _ _ _ (cls.of_dvd (by decide)) five
        (eq.of_dvd (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _))⟩
  have shape : 4*Q = 10^(d+2) := by
    change 2^2 * (2^d * 5^(d+2)) = (2*5)^(d+2)
    rw [mul_pow, pow_add 2 d 2]
    ac_rfl
  have rem : b%10^(d+2)%Q = C.getD j.val 0 % Q := by
    rw [Nat.mod_mod_of_dvd _ (show Q ∣ 10^(d+2) by rw [← shape]; exact dvd_mul_left _ _)]
    exact crt
  have small : b%10^(d+2) / Q < 4 :=
    (Nat.div_lt_iff_lt_mul (show 0 < Q by unfold Q; positivity)).mpr
      (by rw [shape]; exact Nat.mod_lt _ (by positivity))
  refine ⟨j, ⟨b%10^(d+2)/Q, small⟩, ?_⟩
  rw [← rem]
  exact (Nat.mod_add_div _ _).symm


theorem blocked167 (L : List (ℕ × ℕ))
    (cert : ∀ z ∈ L, z.1 ≤ 32 ∧ z.2^4 ≡ 1 [MOD 10^z.1] ∧
      ∀ r : Fin 4, ∃ i : Fin z.1, z.2^r.val/10^i.val%10 = 0)
    (b : ℕ) (h : ∃ z ∈ L, b%10^z.1 = z.2) :
    ¬ ∃ k : ℕ, ∀ i < 32, b^k/10^i%10 ≠ 0 := by
  obtain ⟨z, hz, eq⟩ := h
  obtain ⟨bound, root, zero⟩ := cert z hz
  have base : b ≡ z.2 [MOD 10^z.1] := by
    rw [Nat.ModEq, ← eq, Nat.mod_mod]
  rintro ⟨k, ok⟩
  obtain ⟨i, hi⟩ := zero ⟨k%4, Nat.mod_lt _ (by decide)⟩
  have per := recur167 z.2 z.1 (k%4) (k/4) root
  rw [Nat.mod_add_div] at per
  apply ok i.val (i.isLt.trans_le bound)
  exact (same167 _ _ _ _ ((base.pow k).trans per) i.isLt).trans hi

theorem blockedCert167 :
    let L : List (ℕ × ℕ) :=
    [(2, 1), (7, 422943),
     (7, 781249), (7, 1204193),
     (7, 3795807), (7, 4577057),
     (7, 6204193), (7, 9577057),
     (9, 74218751), (13, 163574218751),
     (15, 19836425781249), (15, 226581907922943),
     (15, 246418333704193), (15, 253581666295807),
     (15, 273418092077057), (15, 726581907922943),
     (15, 746418333704193), (15, 753581666295807),
     (15, 773418092077057), (18, 12519836425781249),
     (18, 97003581666295807), (18, 109523418092077057),
     (18, 390476581907922943), (18, 402996418333704193),
     (18, 597003581666295807), (18, 609523418092077057),
     (18, 890476581907922943), (18, 902996418333704193),
     (23, 4784512519836425781249), (23, 7803640476581907922943),
     (23, 12588152996418333704193), (23, 37411847003581666295807),
     (23, 42196359523418092077057), (23, 57803640476581907922943),
     (23, 62588152996418333704193), (23, 87411847003581666295807),
     (23, 92196359523418092077057), (32, 8213239954784512519836425781249),
     (32, 11423787862411847003581666295807), (32, 19637027817196359523418092077057),
     (32, 30362972182803640476581907922943), (32, 38576212137588152996418333704193),
     (32, 61423787862411847003581666295807), (32, 69637027817196359523418092077057),
     (32, 80362972182803640476581907922943), (32, 88576212137588152996418333704193)]
    ∀ z ∈ L, z.1 ≤ 32 ∧ z.2^4 ≡ 1 [MOD 10^z.1] ∧
      ∀ r : Fin 4, ∃ i : Fin z.1, z.2^r.val/10^i.val%10 = 0 := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem censusCheck167 :
  let L : List (ℕ × ℕ) := [(2, 1), (7, 422943), (7, 781249),
    (7, 1204193), (7, 3795807), (7, 4577057),
    (7, 6204193), (7, 9577057), (9, 74218751),
    (13, 163574218751), (15, 19836425781249), (15, 226581907922943),
    (15, 246418333704193), (15, 253581666295807), (15, 273418092077057),
    (15, 726581907922943), (15, 746418333704193), (15, 753581666295807),
    (15, 773418092077057), (18, 12519836425781249), (18, 97003581666295807),
    (18, 109523418092077057), (18, 390476581907922943), (18, 402996418333704193),
    (18, 597003581666295807), (18, 609523418092077057), (18, 890476581907922943),
    (18, 902996418333704193), (23, 4784512519836425781249), (23, 7803640476581907922943),
    (23, 12588152996418333704193), (23, 37411847003581666295807), (23, 42196359523418092077057),
    (23, 57803640476581907922943), (23, 62588152996418333704193), (23, 87411847003581666295807),
    (23, 92196359523418092077057), (32, 8213239954784512519836425781249), (32, 11423787862411847003581666295807),
    (32, 19637027817196359523418092077057), (32, 30362972182803640476581907922943), (32, 38576212137588152996418333704193),
    (32, 61423787862411847003581666295807), (32, 69637027817196359523418092077057), (32, 80362972182803640476581907922943),
    (32, 88576212137588152996418333704193)]
  let C : List ℕ := [1, 161423787862411847003581666295807,
    508213239954784512519836425781249, 669637027817196359523418092077057,
    1830362972182803640476581907922943, 1991786760045215487480163574218751,
    2338576212137588152996418333704193, 2499999999999999999999999999999999]
  ∀ d : Fin 31, ∀ j : Fin 8, ∀ t : Fin 4,
    let m := d.val+2
    let Q := 2^d.val * 5^m
    let x := C.getD j.val 0 % Q + Q*t.val
    (∃ r : Fin 4, ∀ i : Fin m, x^r.val/10^i.val%10 ≠ 0) ∨ ∃ z ∈ L, z.1 ≤ m ∧ x%10^z.1 = z.2
  := by decide +kernel

theorem classified167 (b : ℕ) (u : Nat.Coprime b 10) (pos : 1 < b) :
  let L : List (ℕ × ℕ) := [(2, 1), (7, 422943), (7, 781249),
    (7, 1204193), (7, 3795807), (7, 4577057),
    (7, 6204193), (7, 9577057), (9, 74218751),
    (13, 163574218751), (15, 19836425781249), (15, 226581907922943),
    (15, 246418333704193), (15, 253581666295807), (15, 273418092077057),
    (15, 726581907922943), (15, 746418333704193), (15, 753581666295807),
    (15, 773418092077057), (18, 12519836425781249), (18, 97003581666295807),
    (18, 109523418092077057), (18, 390476581907922943), (18, 402996418333704193),
    (18, 597003581666295807), (18, 609523418092077057), (18, 890476581907922943),
    (18, 902996418333704193), (23, 4784512519836425781249), (23, 7803640476581907922943),
    (23, 12588152996418333704193), (23, 37411847003581666295807), (23, 42196359523418092077057),
    (23, 57803640476581907922943), (23, 62588152996418333704193), (23, 87411847003581666295807),
    (23, 92196359523418092077057), (32, 8213239954784512519836425781249), (32, 11423787862411847003581666295807),
    (32, 19637027817196359523418092077057), (32, 30362972182803640476581907922943), (32, 38576212137588152996418333704193),
    (32, 61423787862411847003581666295807), (32, 69637027817196359523418092077057), (32, 80362972182803640476581907922943),
    (32, 88576212137588152996418333704193)]
  (¬ ∃ k : ℕ, ∀ i < 32, b^k/10^i%10 ≠ 0) ↔ ∃ z ∈ L, b%10^z.1 = z.2 := by
  intro L
  refine ⟨?_, blocked167 L blockedCert167 b⟩
  intro fail
  obtain ⟨m,_,p,q⟩ := exists167 b u pos
  have bad := mt (fourTests167 b m u pos p q).mp fail
  have big : 2 ≤ min m 32 := by
    by_contra! h
    apply bad
    refine ⟨0,by decide,fun i hi => ?_⟩
    rw [show i = 0 by omega, pow_zero]
    decide
  let d : Fin 31 := ⟨min m 32 - 2,by omega⟩
  have shape : d.val+2 = min m 32 := Nat.sub_add_cancel big
  obtain ⟨j,t,eq⟩ := represent167 b d.val (p.of_dvd (pow_dvd_pow _ (by omega))) (by omega)
  have check := censusCheck167 d j t
  dsimp only at check
  rw [← eq, shape] at check
  rcases check with ⟨r,pass⟩ | ⟨z,hz,sz,test⟩
  · apply False.elim
    apply bad
    refine ⟨r.val,r.isLt,fun i hi => ?_⟩
    have e : b ≡ b%10^(min m 32) [MOD 10^(min m 32)] := (Nat.mod_mod _ _).symm
    rw [same167 _ _ _ _ (e.pow r.val) hi]
    exact pass ⟨i,hi⟩
  · rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow _ sz)] at test
    exact ⟨z,hz,test⟩

lemma countSingle167 (N a r : ℕ) (ha : a ≤ N) (hr : r < 10^a) :
    ({b : ℕ | b < 10^N ∧ b % 10^a = r}).ncard = 10^(N-a) := by
  let f (i : ℕ) := r + 10^a*i
  have inj : Function.Injective f := by
    intro x y he
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 10^a) (Nat.add_left_cancel he)
  have shape : 10^(N-a)*10^a = (10:ℕ)^N := by rw [← pow_add, Nat.sub_add_cancel ha]
  have eq : {b : ℕ | b < 10^N ∧ b % 10^a = r} = f '' Set.Iio (10^(N-a)) := by
    ext b
    constructor
    · rintro ⟨hb, he⟩
      refine ⟨b / 10^a, (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10^a)).mpr ?_, ?_⟩
      · rwa [shape]
      · unfold f
        rw [← he, Nat.mod_add_div]
    · rintro ⟨i, hi, rfl⟩
      change i < 10^(N-a) at hi
      constructor
      · calc
          f i < 10^a + 10^a*i := Nat.add_lt_add_right hr _
          _ = (i+1) * 10^a := by ring
          _ ≤ 10^(N-a)*10^a := Nat.mul_le_mul_right _ hi
          _ = 10^N := shape
      · unfold f
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  rw [eq, Set.ncard_image_of_injective _ inj, Set.ncard_Iio_nat]

lemma countList167 (N : ℕ) (L : List (ℕ × ℕ))
    (ok : ∀ z ∈ L, z.1 ≤ N ∧ z.2 < 10^z.1)
    (sep : L.Pairwise fun z w => z.1 ≤ w.1 ∧ w.2 % 10^z.1 ≠ z.2) :
    ({b : ℕ | b < 10^N ∧ ∃ z ∈ L, b%10^z.1 = z.2}).ncard =
      (L.map fun z => 10^(N-z.1)).sum := by
  induction L with
  | nil => simp
  | cons z L ih =>
    obtain ⟨all, rest⟩ := List.pairwise_cons.mp sep
    obtain ⟨hz, hr⟩ := ok z (by simp)
    have tail : ∀ w ∈ L, w.1 ≤ N ∧ w.2 < 10^w.1 :=
      fun w hw => ok w (List.mem_cons_of_mem _ hw)
    let A := {b : ℕ | b < 10^N ∧ b % 10^z.1 = z.2}
    let B := {b : ℕ | b < 10^N ∧ ∃ w ∈ L, b % 10^w.1 = w.2}
    have union : {b : ℕ | b < 10^N ∧ ∃ w ∈ z::L, b%10^w.1 = w.2} = A ∪ B := by
      ext b
      constructor
      · rintro ⟨hb, w, hw, he⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · exact Or.inl ⟨hb, he⟩
        · exact Or.inr ⟨hb, w, hw, he⟩
      · rintro (⟨hb, he⟩ | ⟨hb, w, hw, he⟩)
        · exact ⟨hb, z, by simp, he⟩
        · exact ⟨hb, w, List.mem_cons_of_mem _ hw, he⟩
    have dis : Disjoint A B := by
      apply Set.disjoint_left.mpr
      rintro b ⟨_, hb⟩ ⟨_, w, hw, he⟩
      obtain ⟨le, ne⟩ := all w hw
      apply ne
      rw [← he, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ le), hb]
    have fa : A.Finite := (Set.finite_Iio (10^N)).subset fun _ h => h.1
    have fb : B.Finite := (Set.finite_Iio (10^N)).subset fun _ h => h.1
    rw [union, Set.ncard_union_eq dis fa fb, List.map_cons, List.sum_cons]
    exact congrArg₂ (· + ·) (countSingle167 N z.1 z.2 hz hr) (ih tail rest)

theorem countCensus167 :
  let L : List (ℕ × ℕ) := [(2, 1), (7, 422943), (7, 781249),
    (7, 1204193), (7, 3795807), (7, 4577057),
    (7, 6204193), (7, 9577057), (9, 74218751),
    (13, 163574218751), (15, 19836425781249), (15, 226581907922943),
    (15, 246418333704193), (15, 253581666295807), (15, 273418092077057),
    (15, 726581907922943), (15, 746418333704193), (15, 753581666295807),
    (15, 773418092077057), (18, 12519836425781249), (18, 97003581666295807),
    (18, 109523418092077057), (18, 390476581907922943), (18, 402996418333704193),
    (18, 597003581666295807), (18, 609523418092077057), (18, 890476581907922943),
    (18, 902996418333704193), (23, 4784512519836425781249), (23, 7803640476581907922943),
    (23, 12588152996418333704193), (23, 37411847003581666295807), (23, 42196359523418092077057),
    (23, 57803640476581907922943), (23, 62588152996418333704193), (23, 87411847003581666295807),
    (23, 92196359523418092077057), (32, 8213239954784512519836425781249), (32, 11423787862411847003581666295807),
    (32, 19637027817196359523418092077057), (32, 30362972182803640476581907922943), (32, 38576212137588152996418333704193),
    (32, 61423787862411847003581666295807), (32, 69637027817196359523418092077057), (32, 80362972182803640476581907922943),
    (32, 88576212137588152996418333704193)]
  ({b : ℕ | b < 10^32 ∧ ∃ z ∈ L, b%10^z.1 = z.2}).ncard =
    1000070100010900900009000000009 := by
  intro L
  rw [countList167 32 L (by decide +kernel) (by decide +kernel)]
  decide +kernel


theorem eight167 (b : ℕ) (u : Nat.Coprime b 10) (pos : 1 < b)
    (fail : ¬ ∃ k : ℕ, ∀ i < 32, b^k/10^i%10 ≠ 0) :
    0 ∉ Nat.digits 10 b ↔ b ∈ ([422943, 781249, 74218751, 163574218751,
      19836425781249, 12519836425781249, 4784512519836425781249,
      8213239954784512519836425781249] : List ℕ) := by
  let E : List ℕ := [422943, 781249, 74218751, 163574218751,
    19836425781249, 12519836425781249, 4784512519836425781249,
    8213239954784512519836425781249]
  let L : List (ℕ × ℕ) := [(2, 1), (7, 422943), (7, 781249),
    (7, 1204193), (7, 3795807), (7, 4577057),
    (7, 6204193), (7, 9577057), (9, 74218751),
    (13, 163574218751), (15, 19836425781249), (15, 226581907922943),
    (15, 246418333704193), (15, 253581666295807), (15, 273418092077057),
    (15, 726581907922943), (15, 746418333704193), (15, 753581666295807),
    (15, 773418092077057), (18, 12519836425781249), (18, 97003581666295807),
    (18, 109523418092077057), (18, 390476581907922943), (18, 402996418333704193),
    (18, 597003581666295807), (18, 609523418092077057), (18, 890476581907922943),
    (18, 902996418333704193), (23, 4784512519836425781249), (23, 7803640476581907922943),
    (23, 12588152996418333704193), (23, 37411847003581666295807), (23, 42196359523418092077057),
    (23, 57803640476581907922943), (23, 62588152996418333704193), (23, 87411847003581666295807),
    (23, 92196359523418092077057), (32, 8213239954784512519836425781249), (32, 11423787862411847003581666295807),
    (32, 19637027817196359523418092077057), (32, 30362972182803640476581907922943), (32, 38576212137588152996418333704193),
    (32, 61423787862411847003581666295807), (32, 69637027817196359523418092077057), (32, 80362972182803640476581907922943),
    (32, 88576212137588152996418333704193)]

  have table : ∀ z ∈ L, z.2 = 1 ∨ z.2 ∈ E ∨
      ∃ i : Fin z.1, 10^i.val ≤ z.2 ∧ z.2/10^i.val%10 = 0 := by
    decide +kernel
  change 0 ∉ Nat.digits 10 b ↔ b ∈ E
  constructor
  · intro good
    have digit (i : ℕ) (hi : 10^i ≤ b) : b/10^i%10 ≠ 0 := by
      have len := (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr hi
      rw [← Nat.getD_digits b i (by decide : 2 ≤ 10), List.getD_eq_getElem _ 0 len]
      intro hz
      exact good (hz ▸ List.getElem_mem len)
    obtain ⟨z, hz, eq⟩ := (classified167 b u pos).mp fail
    have small : b < 10^z.1 := by
      by_contra! h
      obtain ⟨i, hi⟩ := (blockedCert167 z hz).2.2 (⟨1,by decide⟩ : Fin 4)
      have cls : b ≡ z.2 [MOD 10^z.1] := by
        rw [Nat.ModEq, ← eq, Nat.mod_mod]
      apply digit i.val ((Nat.pow_le_pow_right (by decide) i.isLt.le).trans h)
      rw [same167 _ _ _ _ cls i.isLt]
      simpa only [pow_one] using (show z.2^1/10^i.val%10 = 0 from hi)
    rw [Nat.mod_eq_of_lt small] at eq
    rcases table z hz with one|mem|⟨i, le, zero⟩
    · omega
    · exact eq.symm ▸ mem
    · rw [← eq] at le zero
      exact (digit _ le zero).elim
  · intro mem bad
    have cert : ∀ x ∈ E, x < 10^31 ∧
        ∀ i : Fin 31, 10^i.val ≤ x → x/10^i.val%10 ≠ 0 := by decide +kernel
    obtain ⟨i, hi, hz⟩ := List.mem_iff_getElem.mp bad
    obtain ⟨small, clear⟩ := cert b mem
    have len := (Nat.digits_length_le_iff (by decide : 1 < 10) b).mpr small
    have le := (Nat.lt_digits_length_iff (by decide : 1 < 10) b).mp hi
    apply clear ⟨i, hi.trans_le len⟩ le
    change b/10^i%10 = 0
    rw [← Nat.getD_digits b i (by decide : 2 ≤ 10), List.getD_eq_getElem _ 0 hi, hz]

theorem eightAll167 (b : ℕ) (u : Nat.Coprime b 10) (pos : 1 < b) :
    (0 ∉ Nat.digits 10 b ∧ ¬ ∃ k : ℕ, ∀ i < 32, b^k/10^i%10 ≠ 0) ↔
    b ∈ ([422943, 781249, 74218751, 163574218751, 19836425781249,
      12519836425781249, 4784512519836425781249, 8213239954784512519836425781249] : List ℕ) := by
  constructor
  · rintro ⟨ok,fail⟩
    exact (eight167 b u pos fail).mp ok
  intro mem
  let E : List ℕ := [422943, 781249, 74218751, 163574218751,
    19836425781249, 12519836425781249, 4784512519836425781249,
    8213239954784512519836425781249]
  let L : List (ℕ × ℕ) := [(2, 1), (7, 422943), (7, 781249),
    (7, 1204193), (7, 3795807), (7, 4577057),
    (7, 6204193), (7, 9577057), (9, 74218751),
    (13, 163574218751), (15, 19836425781249), (15, 226581907922943),
    (15, 246418333704193), (15, 253581666295807), (15, 273418092077057),
    (15, 726581907922943), (15, 746418333704193), (15, 753581666295807),
    (15, 773418092077057), (18, 12519836425781249), (18, 97003581666295807),
    (18, 109523418092077057), (18, 390476581907922943), (18, 402996418333704193),
    (18, 597003581666295807), (18, 609523418092077057), (18, 890476581907922943),
    (18, 902996418333704193), (23, 4784512519836425781249), (23, 7803640476581907922943),
    (23, 12588152996418333704193), (23, 37411847003581666295807), (23, 42196359523418092077057),
    (23, 57803640476581907922943), (23, 62588152996418333704193), (23, 87411847003581666295807),
    (23, 92196359523418092077057), (32, 8213239954784512519836425781249), (32, 11423787862411847003581666295807),
    (32, 19637027817196359523418092077057), (32, 30362972182803640476581907922943), (32, 38576212137588152996418333704193),
    (32, 61423787862411847003581666295807), (32, 69637027817196359523418092077057), (32, 80362972182803640476581907922943),
    (32, 88576212137588152996418333704193)]
  have cert : ∀ x ∈ E, ∃ z ∈ L, x%10^z.1 = z.2 := by decide +kernel
  have fail := (classified167 b u pos).mpr (cert b mem)
  exact ⟨(eight167 b u pos fail).mpr mem,fail⟩

theorem main : H1 → H2 → OMA.R_oeis_a020665_R1.H1 := by
  intro regular near b pos odd five other
  have u := unit167 b odd five
  obtain ⟨m,hm,p,q⟩ := exists167 b u pos
  have each (r : Fin 4) : ∃ T : ℕ, ∀ t ≥ T, 0 ∈ Nat.digits 10 (b^(r.val+4*t)) := by
    by_cases ok : ∀ i < min m 32, b^r.val/10^i%10 ≠ 0
    · have unbounded := (adic167 b m r.val u pos p q).mp ok
      have ap := fun a d => avoidClass167 b r.val a d pos u
      rcases nearCut167 b m r.val p q ok with ⟨hn,ho⟩ | ⟨hn,small⟩
      · exact near b pos u hn r.val r.isLt ho unbounded ap
      · exact regular b pos u other hn m hm small p q r.val r.isLt ok unbounded ap
    refine ⟨1,fun t ht => ?_⟩
    by_contra good
    have e := enter167 b m (r.val+4*t) pos p (by omega) good
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt] at e
    exact ok e
  choose T hT using each
  let bound := Finset.univ.sup T
  apply (Set.finite_Iio (4*bound)).subset
  intro k hk
  change k < 4*bound
  by_contra! h
  let r : Fin 4 := ⟨k%4, Nat.mod_lt _ (by decide)⟩
  have hb : T r ≤ bound := Finset.le_sup (f := T) (Finset.mem_univ _)
  have he := hT r (k/4) (by omega)
  change 0 ∈ Nat.digits 10 (b^(k%4+4*(k/4))) at he
  rw [Nat.mod_add_div] at he
  exact hk 0 he rfl

end OMA.R_oeis_a020665_R1_H1_R2
