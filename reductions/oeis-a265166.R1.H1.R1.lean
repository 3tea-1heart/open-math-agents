import OMAReductions.R_oeis_a265166_R1
import Mathlib

-- Reduction oeis-a265166.R1.H1.R1 of step oeis-a265166.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a265166_R1_H1_R1

/-- Lower estimate for the number of exponents left by the cube-root sieve.
The tests involve just two classes of multipliers. -/
def H1 : Prop :=
  ∀ L : ℕ, ∃ X ≥ L,
    let P := ((Finset.range X).filter fun p => p.Prime ∧ p%4=3 ∧ ¬ (2*p+1).Prime)
    let S := P.filter (fun p : ℕ => ∀ k ∈ Finset.range (2^p), 8 ≤ k → (k%8=0 ∨ k%8=2) →
      (k*p+1).Prime → (k*p+1)^3 < 2^p → 2^p % (k*p+1) ≠ 1)
    2 * (∑ p ∈ P, Real.log p / p) ≤ (S.card : ℝ)

/-- Upper estimate, up to a bounded error, for a sum over pairs of
primes in a strip. Neither the size parameter j nor 4*j+3 has to be prime. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ X : ℕ,
    let P := ((Finset.range X).filter fun p => p.Prime ∧ p%4=3 ∧ ¬ (2*p+1).Prime)
    let D := (((Finset.range (2^X)) ×ˢ (Finset.range (2^X))).filter fun u =>
      u.1.Prime ∧ u.1%8=7 ∧ u.2.Prime ∧ u.2%8=1 ∧
      u.1 < u.2^2 ∧ u.2 < u.1^2 ∧
      ∃ j ∈ Finset.range X, 4*j+3 < X ∧ u.1 * u.2 + 1 = 8*16^j)
    4 * (D.card : ℝ) ≤ 7 * (∑ p ∈ P, Real.log p / p) + C

/- A prime exponent is the exact order of two at any prime divisor. -/
theorem dividesMinusOne {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (fac : q ∣ 2^p - 1) : p ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have e : (2 : ZMod q)^p = 1 := by
    have e' := (ZMod.natCast_eq_zero_iff (2^p-1) q).mpr fac
    rw [Nat.cast_sub (show 1 ≤ (2:ℕ)^p from Nat.one_le_pow' _ 1),Nat.cast_pow,
      Nat.cast_one,sub_eq_zero] at e'
    simpa only [Nat.cast_ofNat] using e'
  have nz : (2 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz,zero_pow hp.ne_zero] at e
    exact zero_ne_one e
  have h1 : (2 : ZMod q) ≠ 1 := by
    intro h
    have u : (1 : ZMod q) = 0 := by linear_combination h
    exact one_ne_zero u
  have d := orderOf_dvd_of_pow_eq_one e
  rcases hp.eq_one_or_self_of_dvd _ d with a|a
  · exact (h1 (orderOf_eq_one_iff.mp a)).elim
  · rw [← a]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)

/- With odd exponent, two is a square. The supplement at two leaves
only the two odd classes 1 and 7 modulo eight. -/
theorem allowedClass {p q : ℕ} (h : p % 4 = 3) (hq : q.Prime)
    (fac : q ∣ 2^p-1) : q%8 = 1 ∨ q%8 = 7 := by
  have : Fact q.Prime := ⟨hq⟩
  have eq : (2 : ZMod q) ^ p = 1 := by
    have e := (ZMod.natCast_eq_zero_iff (2^p-1) q).mpr fac
    rw [Nat.cast_sub (show 1 ≤ (2:ℕ)^p from Nat.one_le_pow' _ 1),Nat.cast_pow,
      Nat.cast_one,sub_eq_zero] at e
    simpa only [Nat.cast_ofNat] using e
  have square : IsSquare (2 : ZMod q) := by
    refine ⟨2^((p+1)/2),?_⟩
    rw [← pow_add, show (p+1)/2 + (p+1)/2 = p+1 by omega,pow_succ,eq,one_mul]
  have cls := FiniteField.isSquare_two_iff.mp square
  rw [ZMod.card] at cls
  have ne : q ≠ 2 := by
    rintro rfl
    have nz : (2 : ZMod 2) = 0 := by simpa only [Nat.cast_ofNat] using ZMod.natCast_self 2
    rw [nz, zero_pow (by omega : p ≠ 0)] at eq
    exact zero_ne_one eq
  have odd := hq.mod_two_eq_one_iff_ne_two.mpr ne
  omega

/- Under the initial restriction on 2*p+1, any remaining multiplier
is at least eight. -/
theorem multiplier {p q : ℕ} (hp : p.Prime) (h : p%4=3)
    (avoid : ¬ (2*p+1).Prime) (hq : q.Prime) (fac : q ∣ 2^p-1) :
    ∃ k : ℕ, 8 ≤ k ∧ (k%8=0 ∨ k%8=2) ∧ q=k*p+1 := by
  obtain ⟨k,hk⟩ := dividesMinusOne hp hq fac
  have gt := hq.one_lt
  have eq : q = k*p+1 := by rw [Nat.mul_comm k p];omega
  have cls := allowedClass h hq fac
  have km : k%8=0 ∨ k%8=2 := by
    have e : q%8 = (k%8 * (p%8) %8 + 1%8)%8 := by
      conv => lhs; rw [eq,Nat.add_mod,Nat.mul_mod]
    rcases (show p%8=3 ∨ p%8=7 by omega) with a|a <;> rw [a] at e <;> omega
  refine ⟨k,?_,km,eq⟩
  by_contra! small
  rcases (show k=0 ∨ k=2 by omega) with rfl|rfl
  · simp at eq; omega
  · exact avoid (eq ▸ hq)

/- Simultaneous avoidance for an arbitrary finite set of multipliers.
Arrange that p+5 is a multiple of 12 and of every 5*k-1 needed.
Then k*p+1 has the proper divisor 5*k-1. -/
theorem progression (K : ℕ) :
    ∃ m : ℕ, 0 < m ∧ Nat.Coprime 5 m ∧ ∀ p : ℕ, m ∣ p+5 →
      p%4=3 ∧ ¬ (2*p+1).Prime ∧ ∀ k ∈ Finset.Icc 1 K, ¬ (k*p+1).Prime := by
  let J := Finset.Icc 1 (K+2)
  let m := 12 * ∏ k ∈ J, (5*k-1)
  have one {k : ℕ} (hk : k ∈ J) : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have pos : 0 < m :=
    Nat.mul_pos (by decide) (Finset.prod_pos fun k hk => by have := one hk; omega)
  have co : Nat.Coprime 5 m := by
    refine Nat.Coprime.mul_right (by decide) (Nat.coprime_prod_right_iff.mpr ?_)
    intro k hk
    have := one hk
    rw [(show Nat.Prime 5 by decide).coprime_iff_not_dvd]
    omega
  refine ⟨m,pos,co,?_⟩
  intro p div
  have d : 12 ∣ p+5 := dvd_trans (dvd_mul_right _ _) div
  have small (k : ℕ) (hk : k ∈ J) : ¬ (k*p+1).Prime := by
    have kl := one hk
    have sub : 5*k-1 ∣ p+5 := dvd_trans
      (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun t => 5*t-1) hk) 12) div
    have e := Nat.dvd_sub (dvd_mul_of_dvd_right sub k) (dvd_refl (5*k-1))
    rw [Nat.mul_add,Nat.mul_comm k 5,show k*p+5*k-(5*k-1)=k*p+1 by omega] at e
    intro prime
    have f := prime.eq_one_or_self_of_dvd _ e
    have lt := Nat.mul_lt_mul_of_pos_left (show 5 < p by omega) (show 0 < k by omega)
    rw [Nat.mul_comm k 5] at lt
    omega
  refine ⟨by omega,small 2 (Finset.mem_Icc.mpr (by omega)),?_⟩
  intro k hk
  have := Finset.mem_Icc.mp hk
  exact small k (Finset.mem_Icc.mpr (by omega))

/- Dirichlet in that progression yields unbounded logarithmic weight
even after all these initial exclusions. -/
theorem mass (K : ℕ) (B : ℝ) (L : ℕ) :
    ∃ N ≥ L, ∀ X ≥ N, B ≤ ∑ p ∈ ((Finset.range X).filter fun p =>
      p.Prime ∧ p%4=3 ∧ ¬(2*p+1).Prime ∧ ∀ k ∈ Finset.Icc 1 K, ¬(k*p+1).Prime), Real.log p / p := by
  obtain ⟨m,pos,co,good⟩ := progression K
  have : NeZero m := ⟨pos.ne'⟩
  let a := -(↑(5:ℕ) : ZMod m)
  have unit : IsUnit a := ((ZMod.isUnit_iff_coprime _ _).mpr co).neg
  have cond (n : ℕ) : (n : ZMod m) = a ↔ m ∣ n+5 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add]
    exact eq_neg_iff_add_eq_zero
  let W := fun n : ℕ => (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass a n else 0) / (n:ℝ)
  have evalW (n : ℕ) : W n = if n.Prime ∧ m ∣ n+5 then Real.log n / n else 0 := by
    by_cases hn : n.Prime
    · simp [W,hn,ArithmeticFunction.vonMangoldt.residueClass,Set.indicator,cond,
        ArithmeticFunction.vonMangoldt_apply_prime hn,ite_div]
    · simp [W,hn]
  have nonneg (n : ℕ) : 0 ≤ W n := by
    rw [evalW]
    split
    · next h => exact div_nonneg (Real.log_nonneg (by exact_mod_cast h.1.one_le)) (by positivity)
    · exact le_rfl
  have div := (not_summable_iff_tendsto_nat_atTop_of_nonneg nonneg).mp
    (ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div unit)
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 div B)
  refine ⟨max T L,le_max_right _ _,?_⟩
  intro X hX
  refine (hT X (le_of_max_le_left hX)).trans ?_
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum ?_
  intro p _
  rw [evalW]
  split
  · next h => rw [if_pos ⟨h.1,good p h.2⟩]
  · split
    · next e => exact div_nonneg (Real.log_nonneg (by exact_mod_cast e.1.one_le)) (by positivity)
    · exact le_rfl

/- In particular the common comparison sum in the two estimates diverges. -/
theorem poolMass (B : ℝ) (L : ℕ) :
    ∃ N ≥ L, ∀ X ≥ N, B ≤ ∑ p ∈ ((Finset.range X).filter fun p => p.Prime ∧ p%4=3 ∧ ¬ (2*p+1).Prime), Real.log p / p := by
  obtain ⟨N,lo,hi⟩ := mass 0 B L
  refine ⟨N,lo,?_⟩
  intro X hx
  simpa using hi X hx

/- Summation by parts. The term involving the difference of the cumulative
bounds is kept until the last step. -/
theorem weighted (u f : ℕ → ℝ) (decr : Antitone u) (pos : ∀ n, 0 ≤ u n)
    (L : ℝ) (bound : ∀ N, (∑ n ∈ Finset.range N, f n) ≤
      L + 8 * ∑ n ∈ Finset.range N, u n) (N : ℕ) :
    (∑ n ∈ Finset.range N, u n*f n) ≤
      u 0 * L + 8 * ∑ n ∈ Finset.range N, u n * u n := by
  have strong (X : ℕ) :
      (∑ n ∈ Finset.range X, u n*f n) +
        u X * (L + 8 * (∑ n ∈ Finset.range X, u n) - ∑ n ∈ Finset.range X, f n) ≤
      u 0 * L + 8 * ∑ n ∈ Finset.range X, u n * u n := by
    induction X with
    | zero => simp
    | succ X ih =>
      have e := mul_le_mul_of_nonneg_right (decr (Nat.le_succ X)) (sub_nonneg.mpr (bound (X+1)))
      simp only [Finset.sum_range_succ] at e ⊢
      linarith
  exact (le_add_of_nonneg_right (mul_nonneg (pos N)
    (sub_nonneg.mpr (bound N)))).trans (strong N)

/- A decreasing square-summable majorant for the weight up to a constant. -/
theorem envelope :
    ∃ u : ℕ → ℝ, Antitone u ∧ (∀ n, 0 ≤ u n) ∧
    (∀ n : ℕ, 1 ≤ n → Real.log n / n ≤ 4 * u n) ∧ Summable (fun n => u n*u n) := by
  let u := fun n : ℕ => (max 1 (n:ℝ)) ^ ((1:ℝ)/4 - 1)
  have eq (n : ℕ) (h : 1 ≤ n) : u n = (n:ℝ)^((1:ℝ)/4-1) := by
    dsimp [u]
    rw [max_eq_right (by exact_mod_cast h : 1 ≤ (n:ℝ))]
  refine ⟨u,?_,?_,?_,?_⟩
  · intro n m h
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (max_le_max le_rfl (by exact_mod_cast h)) (by norm_num)
  · intro n
    unfold u
    positivity
  · intro n hn
    have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [eq n hn,Real.rpow_sub_one p.ne',← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (by linarith [Real.log_le_rpow_div p.le (by norm_num : 0 < (1:ℝ)/4)]) p.le
  · have ref : Summable (fun n : ℕ => (n:ℝ)^((1:ℝ)/4 - 1 + (1/4 - 1))) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    rw [← summable_nat_add_iff 1] at ref ⊢
    refine ref.congr ?_
    intro n
    rw [eq (n+1) (by omega),Real.rpow_add (by positivity)]

/- Unconditional version of the lower estimate for every fixed cutoff K.
It even excludes all primes of the form k*p+1 for 1 ≤ k ≤ K.
The open estimate allows the multiplier range to grow with p. -/
theorem fixedCut (K L : ℕ) : ∃ X ≥ L,
    2 * (∑ p ∈ ((Finset.range X).filter fun p => p.Prime ∧ p%4=3 ∧ ¬ (2*p+1).Prime), Real.log p / p) ≤
      (((Finset.range X).filter fun p =>
      p.Prime ∧ p%4=3 ∧ ¬(2*p+1).Prime ∧ ∀ k ∈ Finset.Icc 1 K, ¬(k*p+1).Prime).card : ℝ) := by
  obtain ⟨u,decr,pos,maj,convU⟩ := envelope
  let R := fun p : ℕ => p.Prime ∧ p%4=3 ∧ ¬(2*p+1).Prime ∧
      ∀ k ∈ Finset.Icc 1 K, ¬(k*p+1).Prime
  let f := fun n => if R n then (1:ℝ) else 0
  by_contra! bad
  have bound (X : ℕ) : (∑ n ∈ Finset.range X, f n) ≤
      (L:ℝ) + 8 * ∑ n ∈ Finset.range X, u n := by
    change (∑ n ∈ Finset.range X, if R n then (1:ℝ) else 0) ≤ _
    rw [Finset.sum_boole]
    by_cases h : L ≤ X
    · have est : (∑ n ∈ ((Finset.range X).filter fun p => p.Prime ∧ p%4=3 ∧ ¬ (2*p+1).Prime), Real.log n / n) ≤
          4 * ∑ n ∈ Finset.range X, u n := by
        rw [Finset.sum_filter,Finset.mul_sum]
        refine Finset.sum_le_sum ?_
        intro n _
        split
        · next t => exact maj n t.1.one_le
        · exact mul_nonneg (by norm_num) (pos n)
      refine (bad X h).le.trans ?_
      linarith [Nat.cast_nonneg (α := ℝ) L]
    · have card : ((Finset.range X).filter R).card ≤ L :=
        (Finset.card_filter_le _ _).trans (by rw [Finset.card_range];omega)
      exact (show _ ≤ (L:ℝ) by exact_mod_cast card).trans
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Finset.sum_nonneg fun n _ => pos n)))
  let Z := ∑' n, u n*u n
  obtain ⟨X,_,huge⟩ := mass K (4 * (u 0*L + 8*Z) + 1) L
  have small : (∑ n ∈ Finset.range X, u n * f n) ≤ u 0*L + 8*Z := by
    refine (weighted u f decr pos L bound X).trans ?_
    have s : (∑ n ∈ Finset.range X, u n*u n) ≤ Z :=
      convU.sum_le_tsum _ fun n _ => mul_nonneg (pos n) (pos n)
    linarith
  have tail := huge X le_rfl
  have compare : (∑ n ∈ (Finset.range X).filter R, Real.log n / n) ≤
      4 * ∑ n ∈ Finset.range X, u n*f n := by
    rw [Finset.sum_filter,Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro n _
    by_cases hr : R n
    · rw [if_pos hr]
      simpa only [f,if_pos hr,mul_one] using maj n hr.1.one_le
    · rw [if_neg hr]
      simp only [f,if_neg hr,mul_zero,le_refl]
  have := tail.trans compare
  linarith

/- The growing sieve only needs to exclude prime divisors through the
cube root. A survivor can still be composite. -/
theorem largeDivisors {p : ℕ} (hp : p.Prime) (h : p%4=3) (avoid : ¬(2*p+1).Prime)
    (passed : ∀ k ∈ Finset.range (2^p), 8 ≤ k → (k%8=0 ∨ k%8=2) →
      (k*p+1).Prime → (k*p+1)^3 < 2^p → 2^p % (k*p+1) ≠ 1) :
    ∀ q : ℕ, q.Prime → q ∣ 2^p-1 → 2^p-1 < q^3 := by
  intro q hq fac
  obtain ⟨k,lower,cls,eq⟩ := multiplier hp h avoid hq fac
  have one : 1 ≤ 2^p := Nat.one_le_pow' _ 1
  have e : 1 ≡ 2^p [MOD q] := (Nat.modEq_iff_dvd' one).mpr fac
  have le : k ≤ k*p := Nat.le_mul_of_pos_right _ hp.pos
  have gt : 0 < 2^p-1 := by
    have e2 : 2^1 < (2:ℕ)^p := Nat.pow_lt_pow_right (by decide) hp.one_lt
    omega
  have b := Nat.le_of_dvd gt fac
  have m : 2^p%q = 1 := Eq.trans e.symm (Nat.mod_eq_of_lt hq.one_lt)
  by_contra! small
  exact passed k (Finset.mem_range.mpr (by omega)) lower cls (eq ▸ hq)
    (by rw [← eq];omega) (by rw [← eq];exact m)

/- If a survivor had three nontrivial factors, the smallest would have
a prime divisor whose cube is at most the original number. -/
theorem twoFactors {m : ℕ} (hm : 2 ≤ m) (comp : ¬ m.Prime)
    (large : ∀ q : ℕ, q.Prime → q ∣ m → m < q^3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q*r=m ∧ q<r^2 ∧ r<q^2 := by
  have noTriple (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
      (eq : a*b*c=m) : False := by
    let d := min a (min b c)
    have lower : 2 ≤ d := le_min ha (le_min hb hc)
    have dvd : d ∣ m := by
      rw [← eq]
      rcases (show d=a ∨ d=b ∨ d=c by unfold d;omega) with e|e|e
      · rw [e];exact dvd_mul_of_dvd_left (dvd_mul_right a b) _
      · rw [e];exact dvd_mul_of_dvd_left (dvd_mul_left b a) _
      · rw [e];exact dvd_mul_left c _
    obtain ⟨q,hq,qd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
    have le := Nat.le_of_dvd (show 0 < d by omega) qd
    have gt := large _ hq (dvd_trans qd dvd)
    refine gt.not_ge ?_
    rw [← eq, pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (le.trans (min_le_left _ _))
      (le.trans ((min_le_right _ _).trans (min_le_left _ _))))
      (le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨q,qd,qb,ql⟩ := (Nat.not_prime_iff_exists_dvd_lt hm).mp comp
  obtain ⟨r,eq⟩ := qd
  have rb : 2 ≤ r := by
    by_contra! lt
    interval_cases r <;> simp_all
  have prime (x y : ℕ) (xb : 2 ≤ x) (yb : 2 ≤ y) (e : x*y=m) : x.Prime := by
    by_contra nc
    obtain ⟨a,ad,lo,lt⟩ := (Nat.not_prime_iff_exists_dvd_lt xb).mp nc
    obtain ⟨b,ef⟩ := ad
    have bb : 2 ≤ b := by
      by_contra! h
      interval_cases b <;> simp_all
    exact noTriple a b y lo bb yb (by rw [← ef,e])
  have qp := prime q r qb rb eq.symm
  have rp := prime r q rb qb (by rw [mul_comm,← eq])
  refine ⟨q,r,qp,rp,eq.symm,?_,?_⟩
  · have e := large r rp (by rw [eq]; exact dvd_mul_left r q)
    rw [eq,pow_succ] at e
    exact lt_of_mul_lt_mul_right e (Nat.zero_le _)
  · have e := large q qp (by rw [eq]; exact dvd_mul_right q r)
    rw [eq,mul_comm q r,pow_succ] at e
    exact lt_of_mul_lt_mul_right e (Nat.zero_le _)

theorem binaryForm {p : ℕ} (cong : p%4=3) :
    ∃ j : ℕ, p = 4*j+3 ∧ 2^p = 8*16^j := by
  have e : p = 4*(p/4)+3 := by omega
  refine ⟨p/4,e,?_⟩
  conv => lhs; rw [e, pow_add,pow_mul,mul_comm]
  rfl


/- The product is seven modulo eight, so the two classes give an
unambiguous orientation. -/
theorem orient {p : ℕ} (cong : p%4=3) (comp : ¬(2^p-1).Prime)
    (large : ∀ q : ℕ, q.Prime → q ∣ 2^p-1 → 2^p-1 < q^3) :
    ∃ q r : ℕ, q.Prime ∧ q%8=7 ∧ r.Prime ∧ r%8=1 ∧
      q<r^2 ∧ r<q^2 ∧ q*r+1=2^p := by
  obtain ⟨j,e,base⟩ := binaryForm cong
  have gt : 0 < 16^j := by positivity
  obtain ⟨q,r,qp,rp,prod,u,v⟩ := twoFactors (by omega) comp large
  have l := allowedClass cong qp (prod ▸ dvd_mul_right q r)
  have h := allowedClass cong rp (prod ▸ dvd_mul_left r q)
  have m : q%8 * (r%8) %8 = 7 := by rw [← Nat.mul_mod];omega
  rcases l with l|l <;> rcases h with h|h <;> rw [l,h] at m
  · contradiction
  · exact ⟨r,q,rp,h,qp,l,v,u,by rw [mul_comm];omega⟩
  · exact ⟨q,r,qp,l,rp,h,u,v,by omega⟩
  · contradiction

/- Recover the exponent from the product. This charges all composite
survivors to the bilinear count without a multiplicity loss. -/
theorem represented (X p : ℕ) (lt : p < X) (cong : p%4=3)
    (comp : ¬(2^p-1).Prime)
    (large : ∀ q : ℕ, q.Prime → q ∣ 2^p-1 → 2^p-1 < q^3) :
    p ∈ (((Finset.range (2^X)) ×ˢ (Finset.range (2^X))).filter fun u =>
      u.1.Prime ∧ u.1%8=7 ∧ u.2.Prime ∧ u.2%8=1 ∧
      u.1 < u.2^2 ∧ u.2 < u.1^2 ∧
      ∃ j ∈ Finset.range X, 4*j+3 < X ∧ u.1 * u.2 + 1 = 8*16^j).image
      (fun u => Nat.log 2 (u.1*u.2+1)) := by
  obtain ⟨q,r,qp,hq,rp,hr,u,v,e⟩ := orient cong comp large
  obtain ⟨j,hj,b⟩ := binaryForm cong
  have bound : 2^p < (2:ℕ)^X := Nat.pow_lt_pow_right (by decide) lt
  have l := Nat.le_mul_of_pos_right q rp.pos
  have s := Nat.le_mul_of_pos_left r qp.pos
  refine Finset.mem_image.mpr ⟨(q,r),Finset.mem_filter.mpr ⟨?_,qp,hq,rp,hr,u,v,
    ⟨j,Finset.mem_range.mpr (by omega),by omega,e.trans b⟩⟩,?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp;omega),
      Finset.mem_range.mpr (by dsimp;omega)⟩
  · dsimp
    rw [e,Nat.log_pow (by decide : 1 < (2:ℕ))]

/- Take the comparison sum large enough to absorb every exponent up
to a prescribed bound and the entire bounded error in the upper estimate. -/
theorem main : H1 → H2 → OMA.R_oeis_a265166_R1.H1 := by
  intro h₁ h₂
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨C,upper⟩ := h₂
  obtain ⟨N,_,eventual⟩ := poolMass (4*((a:ℝ)+1)+C+1) a
  obtain ⟨X,hX,lower⟩ := h₁ N
  let P := ((Finset.range X).filter fun p => p.Prime ∧ p%4=3 ∧ ¬ (2*p+1).Prime)
  let W := ∑ p ∈ P, Real.log p / p
  let S := P.filter (fun p : ℕ => ∀ k ∈ Finset.range (2^p), 8 ≤ k → (k%8=0 ∨ k%8=2) →
      (k*p+1).Prime → (k*p+1)^3 < 2^p → 2^p % (k*p+1) ≠ 1)
  let D := (((Finset.range (2^X)) ×ˢ (Finset.range (2^X))).filter fun u =>
      u.1.Prime ∧ u.1%8=7 ∧ u.2.Prime ∧ u.2%8=1 ∧
      u.1 < u.2^2 ∧ u.2 < u.1^2 ∧
      ∃ j ∈ Finset.range X, 4*j+3 < X ∧ u.1 * u.2 + 1 = 8*16^j)
  have w : 4*((a:ℝ)+1)+C+1 ≤ W := eventual X hX
  have s : 2*W ≤ (S.card : ℝ) := lower
  have d : 4*(D.card : ℝ) ≤ 7*W+C := upper X
  let f := fun u : ℕ × ℕ => Nat.log 2 (u.1*u.2+1)
  have gt : a+1+D.card < S.card := by
    suffices (a:ℝ)+1+(D.card:ℝ) < S.card by exact_mod_cast this
    linarith
  have lt : (Finset.range (a+1) ∪ D.image f).card < S.card := by
    have bound := Finset.card_union_le (Finset.range (a+1)) (D.image f)
    have im : (D.image f).card ≤ D.card := Finset.card_image_le
    rw [Finset.card_range] at bound
    omega
  obtain ⟨p,hp,left⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  obtain ⟨hb,sieve⟩ := Finset.mem_filter.mp hp
  obtain ⟨px,prime,cls,avoid⟩ := Finset.mem_filter.mp hb
  have greater : a < p := by
    by_contra! small
    exact left (Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)))
  refine ⟨p,⟨cls,?_⟩,greater⟩
  by_contra bad
  exact left (Finset.mem_union_right _ (represented X p (Finset.mem_range.mp px)
    cls bad (largeDivisors prime cls avoid sieve)))

end OMA.R_oeis_a265166_R1_H1_R1
