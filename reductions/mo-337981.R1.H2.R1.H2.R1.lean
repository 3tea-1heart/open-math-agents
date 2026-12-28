import OMAReductions.R_mo_337981_R1_H2_R1

-- Reduction mo-337981.R1.H2.R1.H2.R1 of step mo-337981.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_337981_R1_H2_R1_H2_R1

open Finset OMA.S_mo_337981
open OMA.R_mo_337981_R1_H2_R1 (cube_global endpoint_bound moment)

-- Remove the largest common divisor c that is coprime to both quotients.
-- On the quotients a,b the two moment differences are X and Y.
-- A collision forces X * L(c) = Y * B(c), with 0 < B(c) ≤ L(c).
-- The same bounds below restrict b independently of the size of c.

-- Joint equality. The stripped pair must consist of odd numbers with
-- matching exponent parities at every prime. No multiplier remains here.
def H1 : Prop :=
  let L (x : ℕ) : ℤ := x.divisors.card * (∑ d ∈ x.divisors, (d:ℤ)^2)
  let B (x : ℕ) : ℤ := (∑ d ∈ x.divisors, (d:ℤ))^2
  let M (x : ℕ) : ℕ := x*x.divisors.card^2
  let X (a b : ℕ) : ℤ := L a * M b - L b * M a
  let Y (a b : ℕ) : ℤ := B a * M b - B b * M a
  let stripped (a b : ℕ) : Prop :=
    ∀ x y d : ℕ, a=x*d → b=y*d → x.Coprime d → y.Coprime d → d≤1
  ∀ a b : ℕ, 0<a → a<b → stripped a b → Odd a → Odd b →
    (∀ p : ℕ, a.factorization p % 2 = b.factorization p % 2) →
    2*a*(b^2+1) ≤ (a^2+1)*b*b.divisors.card →
    35*b^2*a^3 ≤ 192*(a^2+1)^3 →
    Y a b = 0 → X a b ≠ 0

-- Nonzero differences. For a fixed a the cubic bound leaves finitely
-- many b. For each such b the cofactor runs over a finite sieve.
-- Its states are remaining depth, divisor count t and coefficient v.
-- Each transition removes a prime power p^e, with e+1 dividing t.
def H2 : Prop :=
  let L (x : ℕ) : ℤ := x.divisors.card * (∑ d ∈ x.divisors, (d:ℤ)^2)
  let B (x : ℕ) : ℤ := (∑ d ∈ x.divisors, (d:ℤ))^2
  let M (x : ℕ) : ℕ := x*x.divisors.card^2
  let X (a b : ℕ) : ℤ := L a * M b - L b * M a
  let Y (a b : ℕ) : ℤ := B a * M b - B b * M a
  let stripped (a b : ℕ) : Prop :=
    ∀ x y d : ℕ, a=x*d → b=y*d → x.Coprime d → y.Coprime d → d≤1
  let blocks : ℕ → ℕ → ℤ → Finset ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℤ → Finset ℕ) (fun _ _ => {1})
      (fun _ prev t v => insert 1 ((Icc 2 (v.natAbs*(2*t+t^2))).biUnion fun p =>
        ((Icc 1 (t-1)).filter fun e => (e+1)∣t ∧ p.Prime).biUnion fun e =>
          (prev (t/(e+1)) (v*B (p^e))).image fun a => p^e*a))
  let candidates (u v : ℤ) :=
    (Icc 1 (4*v.natAbs^2/u.natAbs^2)).biUnion fun t => blocks t t v
  ∀ a b : ℕ, 0<a → a<b → stripped a b →
    2*a*(b^2+1) ≤ (a^2+1)*b*b.divisors.card →
    35*b^2*a^3 ≤ 192*(a^2+1)^3 →
    ∀ u v : ℤ, 0<u → u≤v →
    ((u=X a b ∧ v=Y a b) ∨ (u= -X a b ∧ v= -Y a b)) →
    ∀ c ∈ candidates u v, 0<c → a.Coprime c → b.Coprime c →
    17≤a*c → ¬(b*c).Coprime 210 → 35*(b*c)^2 < 192*(a*c)^3 →
    u*L c ≠ v*B c

section Lemmas

-- On a prime power the difference of the orders at 2 of the two
-- divisor sums depends only on the parity of its exponent. The first
-- moment equality fixes these parities. Using the second as well fixes
-- the entire exponent at 2, which therefore vanishes after stripping.
set_option maxHeartbeats 4000000 in
private lemma joint :
  let L (x : ℕ) : ℤ := x.divisors.card * (∑ d ∈ x.divisors, (d:ℤ)^2)
  let B (x : ℕ) : ℤ := (∑ d ∈ x.divisors, (d:ℤ))^2
  let M (x : ℕ) : ℕ := x*x.divisors.card^2
  let X (a b : ℕ) : ℤ := L a * M b - L b * M a
  let Y (a b : ℕ) : ℤ := B a * M b - B b * M a
  let stripped (a b : ℕ) : Prop :=
    ∀ x y d : ℕ, a=x*d → b=y*d → x.Coprime d → y.Coprime d → d≤1
  ∀ {a b : ℕ}, 0<a → 0<b → X a b=0 → Y a b=0 → stripped a b →
    Odd a ∧ Odd b ∧ ∀ p : ℕ, a.factorization p%2=b.factorization p%2 := by
  intro L B M X Y stripped

  let Q (x : ℕ) : ℕ := ∑ i ∈ x.divisors, i^2
  let T (x : ℕ) := x.divisors.card

  have Q_mul {a b : ℕ} (h : a.Coprime b) : Q (a*b) = Q a * Q b := by
    simpa only [Q, ArithmeticFunction.sigma_apply] using
      (ArithmeticFunction.isMultiplicative_sigma (k:=2)).map_mul_of_coprime h.gcd_eq_one

  have T_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : T (p^e) = e+1 := by
    simp [T, Nat.divisors_prime_pow hp]

  have L_eq (x : ℕ) : L x = (T x:ℤ)*Q x := by
    simp [L,T,Q]

  have Q_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
      (Q (p^e) : ℤ) * ((p:ℤ)^2-1) = ((p:ℤ)^(e+1))^2-1 := by
    unfold Q
    rw [Nat.sum_divisors_prime_pow hp]
    push_cast
    have h := geom_sum_mul ((p:ℤ)^2) (e+1)
    simpa only [← pow_mul, mul_comm 2] using h

  have Tpos {n : ℕ} (h : 0 < n) : 0 < T n :=
    card_pos.mpr ⟨n,Nat.mem_divisors.mpr ⟨dvd_refl _,h.ne'⟩⟩

  let sum1 (x : ℕ) := ∑ i ∈ x.divisors,i

  have sum1_pos {x : ℕ} (hx : 0<x) : 0<sum1 x :=
    sum_pos (fun _ hi => Nat.pos_of_mem_divisors hi) (card_pos.mp (Tpos hx))

  have y_eq {a b : ℕ} (h : Y a b=0) :
      a*(sum1 b*T a)^2 = b*(sum1 a*T b)^2 := by
    unfold Y B at h
    rw [←Nat.cast_sum,←Nat.cast_sum,show M a=a*T a^2 by rfl,show M b=b*T b^2 by rfl] at h
    push_cast at h
    apply Int.ofNat_inj.mp
    unfold sum1
    push_cast
    linear_combination -h

  have order_parity {a b : ℕ} (ha : 0<a) (hb : 0<b) (h : Y a b=0) (p : ℕ) :
      a.factorization p % 2 = b.factorization p % 2 := by
    have hx := mul_pos (sum1_pos hb) (Tpos ha)
    have hy := mul_pos (sum1_pos ha) (Tpos hb)
    have he := congrArg (fun x : ℕ => x.factorization p) (y_eq h)
    rw [Nat.factorization_mul ha.ne' (pow_ne_zero _ hx.ne'),
      Nat.factorization_mul hb.ne' (pow_ne_zero _ hy.ne'),Nat.factorization_pow,
      Nat.factorization_pow] at he
    simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at he
    omega


  have square_odd {p : ℕ} (h : Odd p) : p^2 ≡ 1 [MOD 8] := by
    rw [Nat.odd_iff] at h
    change p^2%8 = 1%8
    rw [Nat.pow_mod]
    have h' : p%8 = 1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 := by omega
    rcases h' with h'|h'|h'|h' <;> rw [h']

  have odd_geo {p : ℕ} (hp : Odd p) (d : ℕ) (hd : 0 < d) :
      ∃ r u v : ℕ, Odd r ∧ u ≡ r [MOD 4] ∧
      (∑ i ∈ range d,(p^i)^2)*r = d*u ∧ (∑ i ∈ range d,p^i)*r = d*v := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      by_cases h : Odd d
      · refine ⟨d,∑ i ∈ range d,(p^i)^2,∑ i ∈ range d,p^i,h,?_,mul_comm _ _,mul_comm _ _⟩
        have hf (n : ℕ) : (∑ i ∈ range n,(p^i)^2) ≡ n [MOD 4] := by
          induction n with
          | zero => simp [Nat.ModEq]
          | succ n hn =>
            rw [sum_range_succ]
            exact hn.add (show (p^n)^2 ≡ 1 [MOD 4] by
              have h8 := square_odd (show Odd (p^n) from hp.pow)
              unfold Nat.ModEq at *
              omega)
        exact hf d
      rw [Nat.odd_iff] at h
      let j := d/2
      have hj : 0 < j := by dsimp [j]; omega
      have hd' : d = j+j := by dsimp [j]; omega
      obtain ⟨r,u,v,hr,hu,hq,hs⟩ := ih j (by omega) hj
      have ho := Nat.odd_iff.mp (show Odd (p^j) from hp.pow)
      have hh := square_odd (show Odd (p^j) from hp.pow)
      unfold Nat.ModEq at hh
      let A := (1+(p^j)^2)/2
      let B' := (1+p^j)/2
      have hA : 2*A = 1+(p^j)^2 := by dsimp [A]; omega
      have hB : 2*B' = 1+p^j := by dsimp [B']; omega
      refine ⟨r,u*A,v*B',hr,?_,?_,?_⟩
      · have hA' : A ≡ 1 [MOD 4] := by unfold Nat.ModEq; omega
        simpa using hu.mul hA'
      · rw [hd',sum_range_add]
        simp only [pow_add p j, mul_pow,← mul_sum]
        linear_combination (1+(p^j)^2)*hq - j*u*hA
      · rw [hd',sum_range_add]
        simp only [pow_add p j, ← mul_sum]
        linear_combination (1+p^j)*hs - j*v*hB

  have odd_moments {a : ℕ} (ha : Odd a) :
      ∃ r u v : ℕ, Odd r ∧ u ≡ r [MOD 4] ∧
      Q a*r = T a*u ∧ (∑ i ∈ a.divisors,i)*r = T a*v := by
    induction a using Nat.recOnPrimeCoprime with
    | zero => simp at ha
    | prime_pow p e hp =>
      by_cases he : e=0
      · subst e
        exact ⟨1,1,1,by decide,Nat.ModEq.refl _,by simp [Q,T],by simp [T]⟩
      have ho : Odd p := by
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
        rw [pow_succ,Nat.odd_mul] at ha
        exact ha.2
      rw [T_pow hp]
      unfold Q
      rw [Nat.sum_divisors_prime_pow hp, Nat.sum_divisors_prime_pow hp]
      exact odd_geo ho (e+1) (by omega)
    | coprime a b _ _ hc ia ib =>
      obtain ⟨ha,hb⟩ := Nat.odd_mul.mp ha
      obtain ⟨r,u,v,hr,hu,hq,hs⟩ := ia ha
      obtain ⟨r',u',v',hr',hu',hq',hs'⟩ := ib hb
      refine ⟨r*r',u*u',v*v',hr.mul hr',hu.mul hu',?_,?_⟩
      · rw [Q_mul hc,show T (a*b)=T a*T b from hc.card_divisors_mul]
        rw [mul_mul_mul_comm,hq,hq',mul_mul_mul_comm]
      · rw [hc.sum_divisors_mul,show T (a*b)=T a*T b from hc.card_divisors_mul]
        rw [mul_mul_mul_comm,hs,hs',mul_mul_mul_comm]

  have geo_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
      sum1 (p^e)*(p-1)=p^(e+1)-1 := by
    apply Int.ofNat_inj.mp
    have hq : 1 ≤ p^(e+1) := pow_pos hp.pos _
    unfold sum1
    rw [Nat.sum_divisors_prime_pow hp]
    push_cast [Nat.cast_sub hp.one_lt.le,Nat.cast_sub hq]
    exact geom_sum_mul (p:ℤ) (e+1)

  have block_K {p : ℕ} (hp : p.Prime) {e : ℕ} (he : Even e) :
      ∃ k : ℕ, Q (p^e)=sum1 (p^e)*k ∧ k*(p+1)=p^(e+1)+1 ∧ k ≤ sum1 (p^e) := by
    have ho : Odd (e+1) := by rw [Nat.odd_iff]; rw [Nat.even_iff] at he; omega
    have hd : p+1∣p^(e+1)+1 := by simpa using ho.nat_add_dvd_pow_add_pow p 1
    obtain ⟨k,hk⟩ := hd
    have ht := geo_one hp e
    have hq : 1 ≤ p^(e+1) := pow_pos hp.pos _
    have hh : 1 ≤ p := hp.pos
    have h1 : (p:ℤ) ≥ 2 := by exact_mod_cast hp.two_le
    have hk' := Int.ofNat_inj.mpr hk
    have ht' := Int.ofNat_inj.mpr ht
    push_cast [Nat.cast_sub hh,Nat.cast_sub hq] at hk' ht'
    refine ⟨k,?_,(mul_comm _ _).trans hk.symm,?_⟩
    · apply Int.ofNat_inj.mp
      push_cast
      apply mul_right_cancel₀ (show (p:ℤ)^2-1≠0 by nlinarith)
      linear_combination Q_pow hp e - ((p:ℤ)+1)*k*ht' + ((p:ℤ)^(e+1)-1)*hk'
    · have hpow : (p:ℤ) ≤ (p:ℤ)^(e+1) := by
        simpa using pow_le_pow_right₀ (by omega : (1:ℤ) ≤ p) (show 1 ≤ e+1 by omega)
      apply Int.ofNat_le.mp
      apply le_of_mul_le_mul_right _ (show 0 < (p:ℤ)^2-1 by nlinarith)
      linarith only [hpow,congrArg (fun z : ℤ => z*((p:ℤ)+1)) ht',
        congrArg (fun z : ℤ => z*((p:ℤ)-1)) hk']

  have x_eq {a b : ℕ} (ha : 0<a) (hb : 0<b) (he : X a b=0) :
      Q a*(b*T b) = Q b*(a*T a) := by
    unfold X at he
    rw [L_eq,L_eq,show M a=a*T a^2 by rfl,show M b=b*T b^2 by rfl] at he
    push_cast at he
    apply Int.ofNat_inj.mp
    push_cast
    have ht := Tpos ha
    have ht' := Tpos hb
    apply mul_left_cancel₀ (show (T a:ℤ)*T b≠0 by positivity)
    linear_combination he

  have odd_A {a : ℕ} (ha : Odd a) :
      ∃ r u : ℕ, Odd r ∧ Odd u ∧ Q a*r = T a*u := by
    obtain ⟨r,u,v,hr,hu,hq,_⟩ := odd_moments ha
    refine ⟨r,u,hr,?_,hq⟩
    rw [Nat.odd_iff] at hr ⊢
    unfold Nat.ModEq at hu
    omega

  have Qpos {a : ℕ} (ha : 0<a) : 0<Q a := by
    unfold Q
    exact sum_pos (fun _ hi => pow_pos (Nat.pos_of_mem_divisors hi) _) (card_pos.mp (Tpos ha))

  let delta2 (a : ℕ) : ℤ :=
    ((Q a).factorization 2:ℤ) - (sum1 a).factorization 2

  have delta2_mul {a b : ℕ} (ha : 0<a) (hb : 0<b) (hc : a.Coprime b) :
      delta2 (a*b)=delta2 a + delta2 b := by
    have hs : sum1 (a*b)=sum1 a*sum1 b := hc.sum_divisors_mul
    unfold delta2
    rw [hs,Q_mul hc,Nat.factorization_mul (Qpos ha).ne' (Qpos hb).ne',
      Nat.factorization_mul (sum1_pos ha).ne' (sum1_pos hb).ne',Finsupp.add_apply,Finsupp.add_apply]
    omega

  have delta2_base {p : ℕ} (hp : p.Prime) (e : ℕ) :
      delta2 (p^e)=((p^(e+1)+1).factorization 2:ℤ)-(p+1).factorization 2 := by
    have hg := Int.ofNat_inj.mpr (geo_one hp e)
    have ht : 1≤p^(e+1) := pow_pos hp.pos _
    push_cast [Nat.cast_sub ht,Nat.cast_sub hp.one_lt.le] at hg
    have he : Q (p^e)*(p+1)=sum1 (p^e)*(p^(e+1)+1) := by
      apply Int.ofNat_inj.mp
      push_cast
      apply mul_right_cancel₀ (show (p:ℤ)-1≠0 by have := hp.two_le;omega)
      linear_combination Q_pow hp e - ((p:ℤ)^(e+1)+1)*hg
    have hx := congrArg (fun x : ℕ => x.factorization 2) he
    have h0 := pow_pos hp.pos e
    rw [Nat.factorization_mul (Qpos h0).ne' (show p+1≠0 by omega),
      Nat.factorization_mul (sum1_pos h0).ne' (show p^(e+1)+1≠0 by omega),
      Finsupp.add_apply,Finsupp.add_apply] at hx
    unfold delta2
    omega

  have delta2_even {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : Even e) :
      delta2 (p^e)=0 := by
    have hodd : Odd (Q (p^e)) := by
      obtain ⟨r,u,hr,hu,hq⟩ := odd_A (show Odd (p^e) from ho.pow)
      have ht : Odd (T (p^e)) := by rw [T_pow hp,Nat.odd_iff];rw [Nat.even_iff] at he;omega
      exact (Nat.odd_mul.mp (hq.symm ▸ ht.mul hu : Odd (Q (p^e)*r))).1
    obtain ⟨k,hk,_⟩ := block_K hp he
    have hs : Odd (sum1 (p^e)) := (Nat.odd_mul.mp (hk ▸ hodd : Odd (sum1 (p^e)*k))).1
    rw [Nat.odd_iff] at hs hodd
    unfold delta2; rw [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2∣Q (p^e)),
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2∣sum1 (p^e))]
    rfl

  have plus_order {p e : ℕ} (hp : Odd p) (he : Odd e) :
      (p^(e+1)+1).factorization 2=1 := by
    obtain ⟨j,rfl⟩ := he
    have h : p^(2*j+1+1) ≡ 1 [MOD 8] := by
      rw [show 2*j+1+1=2*(j+1) by ring,pow_mul]
      simpa using (square_odd hp).pow (j+1)
    unfold Nat.ModEq at h
    have hl := Nat.prime_two.dvd_iff_one_le_factorization
      (show p^(2*j+1+1)+1 ≠ 0 by omega)
    have hu : 2^2 ∣ p^(2*j+1+1)+1 ↔ 2≤(p^(2*j+1+1)+1).factorization 2 :=
      Nat.prime_two.pow_dvd_iff_le_factorization (by omega)
    omega

  have delta2_parity {p e f : ℕ} (hp : p.Prime) (h : e%2=f%2) :
      delta2 (p^e) = delta2 (p^f) := by
    by_cases hp2 : p=2
    · subst p
      have h0 (d : ℕ) : (2^(d+1)+1).factorization 2=0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        rw [pow_succ]
        omega
      rw [delta2_base hp,delta2_base hp,h0,h0]
    have ho := hp.odd_of_ne_two hp2
    by_cases he : e%2=0
    · rw [delta2_even hp ho (Nat.even_iff.mpr he),delta2_even hp ho (Nat.even_iff.mpr (h.symm.trans he))]
    rw [delta2_base hp,delta2_base hp, plus_order ho (by rw [Nat.odd_iff];omega : Odd e),
      plus_order ho (by rw [Nat.odd_iff];omega : Odd f)]

  have ord_other {q b i p : ℕ} (hq : q.Prime)
      (hp : p.Prime) (h : p≠q) (hb : 0<b) :
      (q^i*b).factorization p=b.factorization p := by
    have hn : ¬p∣q^i := fun hd => h ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd))
    have hq0 := hq.pos
    rw [Nat.factorization_mul (by positivity) hb.ne',Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hn,zero_add]

  have exponent_out {a p e : ℕ} (hp : p.Prime) (ha : 0<a) (hr : ¬p∣a) :
      (p^e*a).factorization p=e := by
    rw [Nat.factorization_mul (pow_pos hp.pos _).ne' ha.ne',Finsupp.add_apply,
        Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,hp.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd hr,mul_one,add_zero]

  have delta2_equal {a b : ℕ} (ha : 0<a) (hb : 0<b)
      (he : ∀ p : ℕ, p.Prime → a.factorization p%2=b.factorization p%2) : delta2 a=delta2 b := by
    suffices h : ∀ n a b : ℕ, a+b=n → 0<a → 0<b →
        (∀ p : ℕ, p.Prime → a.factorization p%2=b.factorization p%2) → delta2 a=delta2 b from
      h (a+b) a b rfl ha hb he
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b hn ha hb he
      by_cases h : a*b=1
      · have h₁ := Nat.le_mul_of_pos_left b ha
        have h₂ := Nat.le_mul_of_pos_right a hb
        rw [show a=b by omega]
      let p := (a*b).minFac
      have hp : p.Prime := Nat.minFac_prime h
      have hdiv : p∣a*b := Nat.minFac_dvd _
      obtain ⟨e,x,hx,ha'⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha.ne' p hp.ne_one
      obtain ⟨f,y,hy,hb'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb.ne' p hp.ne_one
      have hx0 : 0<x := by by_contra! hh;rw [show x=0 by omega,mul_zero] at ha';omega
      have hy0 : 0<y := by by_contra! hh;rw [show y=0 by omega,mul_zero] at hb';omega
      have hn' : x+y<n := by
        have hx' : x≤a := by rw [ha'];exact Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
        have hy' : y≤b := by rw [hb'];exact Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
        by_contra! hh
        rw [show a=x by omega,show b=y by omega] at hdiv
        exact (hp.dvd_mul.mp hdiv).elim hx hy
      have hep := he p hp
      rw [ha',hb',exponent_out hp hx0 hx,exponent_out hp hy0 hy] at hep
      have hxy : delta2 x=delta2 y := by
        apply ih (x+y) hn' x y rfl hx0 hy0
        intro q hq
        by_cases hq' : q=p
        · subst q;rw [Nat.factorization_eq_zero_of_not_dvd hx,Nat.factorization_eq_zero_of_not_dvd hy]
        have hq'' := he q hq
        rwa [ha',hb',ord_other hp hq hq' hx0,ord_other hp hq hq' hy0] at hq''
      rw [ha',hb',delta2_mul (pow_pos hp.pos _) hx0 ((hp.coprime_iff_not_dvd.mpr hx).pow_left _),
          delta2_mul (pow_pos hp.pos _) hy0 ((hp.coprime_iff_not_dvd.mpr hy).pow_left _),
          delta2_parity hp hep,hxy]

  have joint_two {a b : ℕ} (ha : 0<a) (hb : 0<b) (hx : X a b=0) (hy : Y a b=0) :
      a.factorization 2=b.factorization 2 := by
    have hd := delta2_equal ha hb (fun p _ => order_parity ha hb hy p)
    have hu := congrArg (fun x : ℕ => x.factorization 2) (x_eq ha hb hx)
    have hv := congrArg (fun x : ℕ => x.factorization 2) (y_eq hy)
    have hta := Tpos ha
    have htb := Tpos hb
    have hsa := sum1_pos ha
    have hsb := sum1_pos hb
    rw [Nat.factorization_mul (Qpos ha).ne' (mul_pos hb htb).ne',
      Nat.factorization_mul (Qpos hb).ne' (mul_pos ha hta).ne',
      Nat.factorization_mul ha.ne' hta.ne',Nat.factorization_mul hb.ne' htb.ne'] at hu
    rw [Nat.factorization_mul ha.ne' (pow_ne_zero _ (mul_pos hsb hta).ne'),
      Nat.factorization_mul hb.ne' (pow_ne_zero _ (mul_pos hsa htb).ne'),
      Nat.factorization_pow,Nat.factorization_pow,Nat.factorization_mul hsb.ne' hta.ne',
      Nat.factorization_mul hsa.ne' htb.ne'] at hv
    simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hu hv
    unfold delta2 at hd
    omega

  have at_power {p a : ℕ} (hp : p.Prime) (ha : 0<a) :
      ∃ r, a=r*p^(a.factorization p) ∧ r.Coprime (p^(a.factorization p)) := by
    obtain ⟨e,r,hr,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha.ne' p hp.ne_one
    have hr0 : 0<r := Nat.pos_of_ne_zero (by rintro rfl; simp at he; omega)
    have hg : a.factorization p=e := by
      rw [he,Nat.factorization_mul (pow_pos hp.pos _).ne' hr0.ne',Nat.factorization_pow]
      simp [hp.factorization_self,Nat.factorization_eq_zero_of_not_dvd hr]
    rw [hg]
    exact ⟨r,he.trans (mul_comm _ _),(hp.coprime_iff_not_dvd.mpr hr).symm.pow_right _⟩


  have joint_stripped_odd {a b : ℕ} (ha : 0<a) (hb : 0<b) (hx : X a b=0)
      (hy : Y a b=0) (hs : stripped a b) : Odd a ∧ Odd b := by
    have he := joint_two ha hb hx hy
    obtain ⟨x,hax,hx'⟩ := at_power Nat.prime_two ha
    obtain ⟨y,hby,hy'⟩ := at_power Nat.prime_two hb
    rw [he] at hax hx'
    have ht := hs x y _ hax hby hx' hy'
    have hn : b.factorization 2=0 := by
      by_contra! h
      exact not_lt.mpr ht (Nat.one_lt_pow h (by decide))
    have hna := mt (Nat.prime_two.dvd_iff_one_le_factorization ha.ne').mp
      (by omega : ¬1≤a.factorization 2)
    have hnb := mt (Nat.prime_two.dvd_iff_one_le_factorization hb.ne').mp
      (by omega : ¬1≤b.factorization 2)
    rw [Nat.odd_iff,Nat.odd_iff]
    omega

  intro a b ha hb hx hy hs
  obtain ⟨h₁,h₂⟩ := joint_stripped_odd ha hb hx hy hs
  exact ⟨h₁,h₂,order_parity ha hb hy⟩

-- B(c)^2 ≤ 4 T(c) Q(c)^2, where T counts divisors and Q sums
-- their squares. This bounds T(c). For c>1 the integer gap between
-- u T(c) and v then bounds the least prime of c. Iterate on the rest.
set_option maxHeartbeats 4000000 in
private lemma sieve :
  let L (x : ℕ) : ℤ := x.divisors.card * (∑ d ∈ x.divisors, (d:ℤ)^2)
  let B (x : ℕ) : ℤ := (∑ d ∈ x.divisors, (d:ℤ))^2
  let blocks : ℕ → ℕ → ℤ → Finset ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℤ → Finset ℕ) (fun _ _ => {1})
      (fun _ prev t v => insert 1 ((Icc 2 (v.natAbs*(2*t+t^2))).biUnion fun p =>
        ((Icc 1 (t-1)).filter fun e => (e+1)∣t ∧ p.Prime).biUnion fun e =>
          (prev (t/(e+1)) (v*B (p^e))).image fun a => p^e*a))
  let candidates (u v : ℤ) :=
    (Icc 1 (4*v.natAbs^2/u.natAbs^2)).biUnion fun t => blocks t t v
  ∀ {c : ℕ} {u v : ℤ}, 0<c → 0<u → 0<v → u*L c=v*B c → c ∈ candidates u v := by
  intro L B blocks candidates

  have mul_L {a c : ℕ} (h : a.Coprime c) : L (a*c) = L a * L c := by
    have hs := (ArithmeticFunction.isMultiplicative_sigma (k:=2)).map_mul_of_coprime h.gcd_eq_one
    simp only [ArithmeticFunction.sigma_apply] at hs
    have he := congrArg Nat.cast (α := ℕ) (β := ℤ) hs
    push_cast at he
    unfold L
    rw [h.card_divisors_mul, Nat.cast_mul, he]
    ring

  have mul_B {a c : ℕ} (h : a.Coprime c) : B (a*c) = B a * B c := by
    have he := congrArg Nat.cast (α := ℕ) (β := ℤ) h.sum_divisors_mul
    push_cast at he
    unfold B
    rw [he, mul_pow]

  have Bpos {x : ℕ} (hx : 0 < x) : 0 < B x := by
    have h : 0 < ∑ d ∈ x.divisors, (d : ℤ) := by
      apply sum_pos (fun i hi => ?_)
      · exact ⟨x, Nat.mem_divisors.mpr ⟨dvd_refl x,hx.ne'⟩⟩
      exact_mod_cast Nat.pos_of_mem_divisors hi
    exact pow_pos h _

  let Q (x : ℕ) : ℕ := ∑ i ∈ x.divisors, i^2
  let T (x : ℕ) := x.divisors.card

  have Q_mul {a b : ℕ} (h : a.Coprime b) : Q (a*b) = Q a * Q b := by
    simpa only [Q, ArithmeticFunction.sigma_apply] using
      (ArithmeticFunction.isMultiplicative_sigma (k:=2)).map_mul_of_coprime h.gcd_eq_one

  have T_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : T (p^e) = e+1 := by
    simp [T, Nat.divisors_prime_pow hp]

  have L_eq (x : ℕ) : L x = (T x:ℤ)*Q x := by
    simp [L,T,Q]

  have Q_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
      (Q (p^e) : ℤ) * ((p:ℤ)^2-1) = ((p:ℤ)^(e+1))^2-1 := by
    unfold Q
    rw [Nat.sum_divisors_prime_pow hp]
    push_cast
    have h := geom_sum_mul ((p:ℤ)^2) (e+1)
    simpa only [← pow_mul, mul_comm 2] using h

  have B_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
      B (p^e) * ((p:ℤ)-1)^2 = ((p:ℤ)^(e+1)-1)^2 := by
    unfold B
    rw [Nat.sum_divisors_prime_pow hp, ← mul_pow]
    push_cast
    rw [geom_sum_mul]

  have B_three {p : ℕ} (hp : p.Prime) (e : ℕ) :
      B (p^e) ≤ 3 * (Q (p^e) : ℤ) := by
    have ht : (2:ℤ) ≤ p := by exact_mod_cast hp.two_le
    have h₁ : (1:ℤ) ≤ (p:ℤ)^(e+1) := one_le_pow₀ (by omega)
    have h₂ : (p:ℤ)^2-1 ≤ 3*((p:ℤ)-1)^2 := by nlinarith
    apply le_of_mul_le_mul_right _ (show 0 < ((p:ℤ)-1)^2 by exact sq_pos_of_pos (by omega))
    rw [B_pow hp]
    nlinarith only [h₁,Q_pow hp e, mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℤ) (Q (p^e)))]

  have Q_low {x : ℕ} (hx : 0 < x) : x^2 ≤ Q x := by
    exact single_le_sum (f:=fun i : ℕ => i^2) (fun _ _ => Nat.zero_le _)
      (show x ∈ x.divisors from Nat.mem_divisors.mpr ⟨dvd_refl x,hx.ne'⟩)
  have Tpos {n : ℕ} (h : 0 < n) : 0 < T n :=
    card_pos.mpr ⟨n,Nat.mem_divisors.mpr ⟨dvd_refl _,h.ne'⟩⟩

  have shape {p : ℕ} (hp : p.Prime) (e : ℕ) :
      (Q (p^e):ℤ) ≤ B (p^e) ∧
      ((p:ℤ)-1)*B (p^e) ≤ ((p:ℤ)+1)*Q (p^e) := by
    have hp2 : (2:ℤ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : (0:ℤ) < p-1 := by omega
    have hq := Q_pow hp e
    have hb := B_pow hp e
    let z := (p:ℤ)^(e+1)
    have hz : (p:ℤ) ≤ z := by
      simpa [z] using pow_le_pow_right₀ (show (1:ℤ) ≤ p by omega)
        (show 1 ≤ e+1 by omega)
    change _ = z^2-1 at hq
    change _ = (z-1)^2 at hb
    constructor
    · apply le_of_mul_le_mul_right _ (show 0 < ((p:ℤ)-1)^2*(p+1:ℤ) by positivity)
      have h := mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ z-1 by omega)
      linarith only [h,congrArg (fun v : ℤ => v*(p+1:ℤ)) hb,
        congrArg (fun v : ℤ => v*(p-1:ℤ)) hq]
    · apply le_of_mul_le_mul_right _ hp0
      linarith only [hb,hq, show 1 ≤ z by omega]

  have T_prod {p a : ℕ} (hp : p.Prime) (ha : a.Coprime p) (e : ℕ) :
      T (a*p^e) = (e+1)*T a := by
    rw [mul_comm, ← T_pow hp e]
    exact (ha.symm.pow_left _).card_divisors_mul

  let bonus (c : ℕ) : ℤ :=
    (if 2∣c then 2 else 1) * (if 3∣c then 2 else 1)

  have bonus_pos (c : ℕ) : 1 ≤ bonus c ∧ bonus c ≤ 4 := by
    unfold bonus; split_ifs <;> norm_num

  have bonus_mul {a b : ℕ} (h : a.Coprime b) : bonus (a*b)=bonus a*bonus b := by
    have step {p : ℕ} (hp : p.Prime) :
        (if p∣a*b then (2:ℤ) else 1)=(if p∣a then 2 else 1)*(if p∣b then 2 else 1) := by
      have hn : ¬(p∣a ∧ p∣b) := by
        rintro ⟨ha,hb⟩
        have hd := Nat.dvd_gcd ha hb
        rw [h.gcd_eq_one] at hd
        exact hp.not_dvd_one hd
      by_cases ha : p∣a
      · have hb : ¬p∣b := fun z => hn ⟨ha,z⟩
        simp [hp.dvd_mul,ha,hb]
      · simp [hp.dvd_mul,ha]
    unfold bonus
    rw [step Nat.prime_two,step Nat.prime_three]
    ring

  have bonus_small :
      ∀ p : Fin 6, ∀ e : Fin 4, 2≤p.val →
      let x := p.val^e.val
      B x^2 ≤ bonus x*T x*(Q x:ℤ)^2 := by
      dsimp only [B,bonus,T,Q]; decide +kernel

  have bonus_shape {p : ℕ} (hp : p.Prime) (e : ℕ) :
      B (p^e)^2 ≤ bonus (p^e)*T (p^e)*(Q (p^e):ℤ)^2 := by
    by_cases h0 : e=0
    · rw [h0,pow_zero]; dsimp only [B,bonus,T,Q]; decide +kernel
    have ht : 1 ≤ (e:ℤ) := by omega
    have hb := (bonus_pos (p^e)).1
    have hp0 := hp.pos
    have hl := Bpos (pow_pos hp0 e)
    have hq : 0≤(Q (p^e):ℤ) := by positivity
    have h := (shape hp e).2
    have hr := (shape hp e).1
    by_cases h1 : p≤5 ∧ e≤3
    · exact bonus_small ⟨p,by omega⟩ ⟨e,by omega⟩ hp.two_le
    rw [T_pow hp]
    push_cast
    by_cases h2 : p≤3
    · have hp23 : p=2 ∨ p=3 := by have := hp.two_le; omega
      have hh : 2 ≤ bonus (p^e) := by
        have hd := dvd_pow_self p h0
        unfold bonus
        split_ifs <;> norm_num
        rcases hp23 with rfl|rfl <;> contradiction
      have hg : 9 ≤ bonus (p^e)*((e:ℤ)+1) := by nlinarith [show 4≤(e:ℤ) by omega]
      nlinarith only [mul_le_mul_of_nonneg_right hg (sq_nonneg (Q (p^e):ℤ)),
        pow_le_pow_left₀ hl.le (B_three hp e) 2]
    have h5 : 5≤(p:ℤ) := by
      have hn : p≠4 := by rintro rfl; norm_num at hp
      omega
    by_cases h3 : e=1
    · have h4 : 5*B (p^e) ≤ 7*(Q (p^e):ℤ) := by
        linarith only [h,mul_nonneg (show 0 ≤ (p:ℤ)-6 by omega) (sub_nonneg.mpr hr)]
      have hg : 2 ≤ bonus (p^e)*((e:ℤ)+1) := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_right hg (sq_nonneg (Q (p^e):ℤ)),
        pow_le_pow_left₀ (by positivity) h4 2, sq_nonneg (Q (p^e):ℤ)]
    · have h4 : 2*B (p^e) ≤ 3*(Q (p^e):ℤ) := by
        linarith only [h,mul_nonneg (show 0 ≤ (p:ℤ)-5 by omega) (sub_nonneg.mpr hr)]
      have hg : 3 ≤ bonus (p^e)*((e:ℤ)+1) := by nlinarith [show 2≤(e:ℤ) by omega]
      nlinarith only [mul_le_mul_of_nonneg_right hg (sq_nonneg (Q (p^e):ℤ)),
        pow_le_pow_left₀ (by positivity) h4 2, sq_nonneg (Q (p^e):ℤ)]

  have budget_B (x : ℕ) :
      B x^2 ≤ bonus x*T x*(Q x:ℤ)^2 := by
    induction x using Nat.recOnPrimeCoprime with
    | zero => dsimp only [B,bonus,T,Q]; decide +kernel
    | prime_pow p e hp => exact bonus_shape hp e
    | coprime a b ha hb h ia ib =>
      have he := mul_le_mul ia ib (sq_nonneg _) ((sq_nonneg _).trans ia)
      rw [mul_B h,bonus_mul h,show T (a*b)=T a*T b from h.card_divisors_mul,Q_mul h]
      push_cast
      linarith only [he]

  have ratio_budget {x : ℕ} {u v : ℤ} (hx : 0<x)
      (he : u*L x=v*B x) : (T x:ℤ)*u^2 ≤ bonus x*v^2 := by
    have h := mul_le_mul_of_nonneg_left (budget_B x) (sq_nonneg v)
    rw [←mul_pow,←he,L_eq] at h
    have ht := Tpos hx
    have hq := lt_of_lt_of_le (pow_pos hx 2) (Q_low hx)
    apply le_of_mul_le_mul_right _ (show 0 < (T x:ℤ)*(Q x:ℤ)^2 by positivity)
    linarith only [h]

  have ratio_gap_raw {x : ℕ} (hx : 1<x) : (Q x:ℤ) < B x := by
    have hx0 : 0<x := by omega
    have hd : x < ∑ i ∈ x.divisors,i := by
      have hi : ({1,x} : Finset ℕ) ⊆ x.divisors := by
        intro i h
        simp only [mem_insert,mem_singleton] at h
        rcases h with rfl|rfl
        · exact Nat.mem_divisors.mpr ⟨one_dvd _,hx0.ne'⟩
        · exact Nat.mem_divisors.mpr ⟨dvd_refl _,hx0.ne'⟩
      have h := sum_le_sum_of_subset (f:=fun i : ℕ => i) hi
      rw [sum_pair (by omega : 1 ≠ x)] at h
      omega
    have hq : Q x ≤ x*∑ i ∈ x.divisors,i := by
      unfold Q; rw [mul_sum]
      apply sum_le_sum
      intro i hi
      rw [sq]
      exact Nat.mul_le_mul_right _ (Nat.le_of_dvd hx0 (Nat.mem_divisors.mp hi).1)
    have he : Q x < (∑ i ∈ x.divisors,i)^2 := by nlinarith
    unfold B
    have h := Int.ofNat_lt.mpr he
    push_cast at h
    exact h

  have minfac_mean {x : ℕ} (hx : 1<x) :
      (x.minFac:ℤ)^2*B x ≤ ((x.minFac:ℤ)+T x)^2*(Q x:ℤ) := by
    have hx0 : 0<x := by omega
    have hu (i : ℕ) (hi : i∈x.divisors) : x.minFac*i ≤ x+(if i=x then x.minFac*x else 0) := by
      by_cases h : i=x
      · rw [h,if_pos rfl]; omega
      rw [if_neg h,add_zero]
      obtain ⟨j,hj⟩ := (Nat.mem_divisors.mp hi).1
      have hj1 : j≠1 := by rintro rfl; simp at hj; omega
      have hjx : j∣x := ⟨i,hj.trans (mul_comm i j)⟩
      have hj0 : j≠0 := by intro hz; simp [hz] at hj; omega
      have hle : x.minFac ≤ j := Nat.minFac_le_of_dvd (by omega) hjx
      exact (Nat.mul_le_mul_right i hle).trans_eq ((mul_comm j i).trans hj.symm)
    have hf : x.minFac*(∑ i ∈ x.divisors,i) ≤ (x.minFac+T x)*x := by
      have he := sum_le_sum hu
      rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq',if_pos
        (Nat.mem_divisors.mpr ⟨dvd_refl _,hx0.ne'⟩)] at he
      unfold T
      nlinarith only [he]
    have hpow := (Nat.pow_le_pow_left hf 2).trans_eq (mul_pow _ _ 2)
    have hh := hpow.trans (Nat.mul_le_mul_left _ (Q_low hx0))
    rw [mul_pow] at hh
    unfold B
    have h := Int.ofNat_le.mpr hh
    push_cast at h
    exact h

  have ratio_factor {u v : ℤ} {x : ℕ} (hx : 1<x)
      (hv : 0<v) (he : u*L x=v*B x) :
      v < u*T x ∧ (x.minFac:ℤ) ≤ v*(2*T x+(T x:ℤ)^2) := by
    have hx0 : 0<x := by omega
    have hp0 := (Nat.minFac_prime (n:=x) (by omega)).pos
    have hq0 := lt_of_lt_of_le (pow_pos hx0 2) (Q_low hx0)
    have hq : 0<(Q x:ℤ) := by exact_mod_cast hq0
    have hp : 0<(x.minFac:ℤ) := by exact_mod_cast hp0
    rw [L_eq] at he
    have hu : v < u*T x := by
      apply lt_of_mul_lt_mul_right _ hq.le
      linarith only [he,mul_lt_mul_of_pos_left (ratio_gap_raw hx) hv]
    refine ⟨hu,?_⟩
    have hw : v+1 ≤ u*T x := by omega
    apply le_of_mul_le_mul_right _ (mul_pos hp hq)
    linarith only [mul_le_mul_of_nonneg_left (minfac_mean hx) hv.le,
      congrArg (fun z : ℤ => z*(x.minFac:ℤ)^2) he,
      mul_le_mul_of_nonneg_right hw (show 0 ≤ (x.minFac:ℤ)^2*Q x by positivity),
      mul_le_mul_of_nonneg_right (show 1 ≤ (x.minFac:ℤ) by omega)
        (show 0 ≤ v*(T x:ℤ)^2*Q x by positivity)]

  have blocks_cover {u v : ℤ} {x : ℕ} (hx : 0<x)
      (hv : 0<v) (he : u*L x=v*B x) (k : ℕ) (hk : T x ≤ k) :
      x ∈ blocks k (T x) v := by
    induction k generalizing x u v with
    | zero => have := Tpos hx; omega
    | succ k ih =>
      simp only [blocks,mem_insert]
      by_cases hu : x=1
      · exact .inl hu
      right
      let p := x.minFac
      have hp : p.Prime := Nat.minFac_prime hu
      have hpx : p ∣ x := Nat.minFac_dvd x
      have hhi : p ≤ v.natAbs*(2*T x+(T x)^2) := by
        apply Int.ofNat_le.mp
        push_cast
        rw [abs_of_nonneg hv.le]
        exact (ratio_factor (by omega) hv he).2
      apply mem_biUnion.mpr
      refine ⟨p,mem_Icc.mpr ⟨hp.two_le,hhi⟩,?_⟩
      obtain ⟨e,a,ha,hxa⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx.ne' p hp.ne_one
      have ha0 : 0<a := Nat.pos_of_ne_zero (by rintro rfl; simp at hxa; omega)
      have he0 : 0<e := Nat.pos_of_ne_zero (by intro h; simp [h] at hxa; exact ha (hxa ▸ hpx))
      have hca := (hp.coprime_iff_not_dvd.mpr ha).pow_left e
      have ht : T x=(e+1)*T a := by rw [hxa,mul_comm]; exact T_prod hp (hp.coprime_iff_not_dvd.mpr ha).symm e
      have ht0 := Tpos ha0
      have hle : e+1 ≤ T x := Nat.le_of_dvd (Tpos hx) ⟨T a,ht⟩
      refine mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_Icc.mpr ⟨he0,by omega⟩,⟨T a,ht⟩,hp⟩,?_⟩
      refine mem_image.mpr ⟨a,?_,hxa.symm⟩
      rw [ht,Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
      rw [hxa,mul_L hca,mul_B hca,←mul_assoc u,←mul_assoc v] at he
      exact ih ha0 (mul_pos hv (Bpos (pow_pos hp.pos e))) he (by nlinarith)

  intro c u v hc hu hv he
  have ht : T c ≤ 4*v.natAbs^2/u.natAbs^2 := by
    apply (Nat.le_div_iff_mul_le (pow_pos (Int.natAbs_pos.mpr hu.ne') _)).mpr
    apply Int.ofNat_le.mp
    push_cast
    rw [abs_of_nonneg hu.le,abs_of_nonneg hv.le]
    exact (ratio_budget hc he).trans (mul_le_mul_of_nonneg_right (bonus_pos c).2 (sq_nonneg v))
  exact mem_biUnion.mpr ⟨T c,mem_Icc.mpr ⟨Tpos hc,ht⟩,blocks_cover hc hv he _ le_rfl⟩

-- The sign of Y gives either the raw second-moment comparison
-- or the variance comparison on the stripped pair. Both give a bound
-- involving only a and b, even if the common factor is arbitrarily large.
set_option maxHeartbeats 2000000 in
private lemma bounds :
  let L (x : ℕ) : ℤ := x.divisors.card * (∑ d ∈ x.divisors, (d:ℤ)^2)
  let B (x : ℕ) : ℤ := (∑ d ∈ x.divisors, (d:ℤ))^2
  let M (x : ℕ) : ℕ := x*x.divisors.card^2
  let X (a b : ℕ) : ℤ := L a * M b - L b * M a
  let Y (a b : ℕ) : ℤ := B a * M b - B b * M a
  ∀ {a b : ℕ}, 0<a → a<b → (0 ≤ X a b ∨ Y a b ≤ X a b) →
    2*a*(b^2+1) ≤ (a^2+1)*b*b.divisors.card ∧
    35*b^2*a^3 ≤ 192*(a^2+1)^3 := by
  intro L B M X Y

  let Q (x : ℕ) : ℕ := ∑ i ∈ x.divisors, i^2
  let T (x : ℕ) := x.divisors.card

  have L_eq (x : ℕ) : L x = (T x:ℤ)*Q x := by
    simp [L,T,Q]

  have Tpos {n : ℕ} (h : 0 < n) : 0 < T n :=
    card_pos.mpr ⟨n,Nat.mem_divisors.mpr ⟨dvd_refl _,h.ne'⟩⟩

  let D (a : ℕ) : ℤ := ∑ i ∈ a.divisors, (i:ℤ)

  have chord (a : ℕ) :
      (Q a:ℤ)+a*T a ≤ (a+1:ℤ)*D a ∧ 2*D a ≤ (a+1:ℤ)*T a := by
    have he : (Q a:ℤ) = ∑ i ∈ a.divisors, (i:ℤ)^2 := by unfold Q; push_cast; rfl
    have ht (z : ℤ) : z * T a = ∑ _i ∈ a.divisors, z := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
    have hd : D a = ∑ i ∈ a.divisors, ((a/i:ℕ):ℤ) :=
      (Nat.sum_div_divisors a (fun i => (i:ℤ))).symm
    constructor
    · unfold D; rw [he,ht, ← sum_add_distrib,mul_sum]
      apply sum_le_sum
      intro i hi
      obtain ⟨hv,ha⟩ := Nat.mem_divisors.mp hi
      have hlo : 1 ≤ (i:ℤ) := by exact_mod_cast Nat.pos_of_mem_divisors hi
      have hhi : (i:ℤ) ≤ a := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hv
      nlinarith only [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
    · rw [two_mul,ht]
      conv_lhs => rhs; rw [hd]
      unfold D; rw [← sum_add_distrib]
      apply sum_le_sum
      intro i hi
      obtain ⟨hv,ha⟩ := Nat.mem_divisors.mp hi
      have hi0 := Nat.pos_of_mem_divisors hi
      have hd0 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hv) hi0
      have hmul : (i:ℤ)*(a/i:ℕ) = a := by exact_mod_cast Nat.mul_div_cancel' hv
      have hx : (1:ℤ) ≤ i := by exact_mod_cast hi0
      have hy : (1:ℤ) ≤ (a/i:ℕ) := by exact_mod_cast hd0
      nlinarith only [hmul,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

  have raw_upper (a : ℕ) :
      2*L a ≤ ((a:ℤ)^2+1)*(T a:ℤ)^2 ∧ 4*(L a-B a) ≤ (a-1:ℤ)^2*(T a:ℤ)^2 := by
    obtain ⟨h,g⟩ := chord a
    rw [L_eq, show B a=(D a)^2 by rfl]
    have u := mul_le_mul_of_nonneg_left h (show 0 ≤ (T a:ℤ) by positivity)
    constructor
    · linarith only [u, mul_le_mul_of_nonneg_left g
        (show 0 ≤ ((a:ℤ)+1)*T a by positivity)]
    · linarith only [u,sq_nonneg (((a:ℤ)+1)*T a-2*D a)]

  have spread_eq (x : ℕ) (hx : 0 < x) :
      ((L x - B x : ℤ):ℚ) = (T x:ℚ)^2 * divisorVariance x := by
    unfold T
    rw [moment hx]
    simp [L, B]

  have raw_lower {b : ℕ} (hb : 2 ≤ b) :
      T b * (b-1:ℤ)^2 ≤ 2*(L b-B b) := by
    have hb0 : 0<b := by omega
    have ht := Tpos hb0
    have h := endpoint_bound hb
    change _ ≤ 2*(T b:ℚ)*divisorVariance b at h
    apply Int.cast_le (R := ℚ) |>.mp
    rw [Int.cast_mul 2,spread_eq b hb0]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (T b:ℚ) by positivity)]

  intro a b ha hab hxy
  have hb : 2≤b := by omega
  have hb0 : 0<b := by omega
  have ht := Tpos ha
  have ht' := Tpos hb0
  have sub : ({1,b} : Finset ℕ) ⊆ b.divisors := by
    simp [Finset.insert_subset_iff, Nat.mem_divisors, hb0.ne']
  have htwo : 2 ≤ T b := by
    simpa [T,show 1≠b by omega] using card_le_card sub
  have hq : b^2+1 ≤ Q b := by
    have hh := sum_le_sum_of_subset (f:=fun i : ℕ => i^2) sub
    simpa [Q,show 1≠b by omega,add_comm] using hh
  have hh : 2*a*(b^2+1) ≤ (a^2+1)*b*T b := by
    apply Int.ofNat_le.mp
    push_cast
    apply le_of_mul_le_mul_right _ (show 0 < (T a:ℤ)^2*T b by positivity)
    obtain ⟨hu,hv⟩ := raw_upper a
    unfold X Y at hxy
    rw [show M a=a*T a^2 by rfl,show M b=b*T b^2 by rfl] at hxy
    push_cast at hxy
    rcases hxy with h|h
    · have hw : ((b:ℤ)^2+1)*T b ≤ L b := by
        rw [L_eq,mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hq) (by positivity)
      linarith only [h,mul_le_mul_of_nonneg_right hu (show 0≤(b:ℤ)*T b^2 by positivity),
        mul_le_mul_of_nonneg_right hw (show 0≤(a:ℤ)*T a^2 by positivity)]
    · linarith only [h,mul_le_mul_of_nonneg_right hv (show 0≤(b:ℤ)*T b^2 by positivity),
        mul_le_mul_of_nonneg_right (raw_lower hb) (show 0≤(a:ℤ)*T a^2 by positivity),
        mul_le_mul_of_nonneg_left (show (2:ℤ) ≤ T b by exact_mod_cast htwo)
          (show 0≤(a:ℤ)*b*T a^2*T b by positivity)]
  refine ⟨hh,?_⟩
  have hh' : 2*a*b ≤ (a^2+1)*T b := by
    apply le_of_mul_le_mul_right _ hb0
    nlinarith only [hh,Nat.zero_le a]
  have hg : 35*T b^3 ≤ 1536*b := cube_global b
  apply le_of_mul_le_mul_right _ hb0
  nlinarith only [Nat.mul_le_mul_left ((a^2+1)^3) hg,Nat.pow_le_pow_left hh' 3]

end Lemmas

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_mo_337981_R1_H2_R1.H2 := by
  let L (x : ℕ) : ℤ := x.divisors.card * (∑ d ∈ x.divisors, (d:ℤ)^2)
  let B (x : ℕ) : ℤ := (∑ d ∈ x.divisors, (d:ℤ))^2
  let M (x : ℕ) : ℕ := x*x.divisors.card^2
  let X (a b : ℕ) : ℤ := L a * M b - L b * M a
  let Y (a b : ℕ) : ℤ := B a * M b - B b * M a
  let stripped (a b : ℕ) : Prop :=
    ∀ x y d : ℕ, a=x*d → b=y*d → x.Coprime d → y.Coprime d → d≤1

  have mul_L {a c : ℕ} (h : a.Coprime c) : L (a*c) = L a * L c := by
    have hs := (ArithmeticFunction.isMultiplicative_sigma (k:=2)).map_mul_of_coprime h.gcd_eq_one
    simp only [ArithmeticFunction.sigma_apply] at hs
    have he := congrArg Nat.cast (α := ℕ) (β := ℤ) hs
    push_cast at he
    unfold L
    rw [h.card_divisors_mul, Nat.cast_mul, he]
    ring

  have mul_B {a c : ℕ} (h : a.Coprime c) : B (a*c) = B a * B c := by
    have he := congrArg Nat.cast (α := ℕ) (β := ℤ) h.sum_divisors_mul
    push_cast at he
    unfold B
    rw [he, mul_pow]

  have mul_M {a c : ℕ} (h : a.Coprime c) : M (a*c) = M a * M c := by
    unfold M
    rw [h.card_divisors_mul]
    ring

  have Mpos {x : ℕ} (hx : 0 < x) : 0 < M x := by
    have h : 0 < x.divisors.card :=
      Finset.card_pos.mpr ⟨x, Nat.mem_divisors.mpr ⟨dvd_refl x, hx.ne'⟩⟩
    unfold M
    positivity

  have common {a b c : ℕ} (ha : a.Coprime c) (hb : b.Coprime c) (hc : 0 < c)
      (h : (L (a*c) - B (a*c)) * M (b*c) = (L (b*c) - B (b*c)) * M (a*c)) :
      X a b * L c = Y a b * B c := by
    rw [mul_L ha, mul_L hb, mul_B ha, mul_B hb, mul_M ha, mul_M hb,
      Nat.cast_mul (M b) (M c), Nat.cast_mul (M a) (M c)] at h
    apply mul_right_cancel₀ (show (M c : ℤ) ≠ 0 by exact_mod_cast (Mpos hc).ne')
    unfold X Y
    linear_combination h

  have Bpos {x : ℕ} (hx : 0 < x) : 0 < B x := by
    have h : 0 < ∑ d ∈ x.divisors, (d : ℤ) := by
      apply sum_pos (fun i hi => ?_)
      · exact ⟨x, Nat.mem_divisors.mpr ⟨dvd_refl x,hx.ne'⟩⟩
      exact_mod_cast Nat.pos_of_mem_divisors hi
    exact pow_pos h _

  have CS (a : ℕ) : B a ≤ L a := by
    simpa [B,L] using sum_mul_sq_le_sq_mul_sq a.divisors
      (fun _ => (1:ℤ)) (fun i => (i:ℤ))

  have find_core (m n : ℕ) (hm : 0 < m) :
      ∃ a b c : ℕ, m=a*c ∧ n=b*c ∧ a.Coprime c ∧ b.Coprime c ∧ stripped a b := by
    suffices aux : ∀ x y c : ℕ, m=x*c → n=y*c → x.Coprime c → y.Coprime c →
        ∃ a b c : ℕ, m=a*c ∧ n=b*c ∧ a.Coprime c ∧ b.Coprime c ∧ stripped a b from
      aux m n 1 (mul_one _).symm (mul_one _).symm (Nat.coprime_one_right _) (Nat.coprime_one_right _)
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro y c h₁ h₂ hx hy
      by_cases h : stripped x y
      · exact ⟨x,y,c,h₁,h₂,hx,hy,h⟩
      unfold stripped at h
      push Not at h
      obtain ⟨a,b,d,rfl,rfl,ha,hb,hd⟩ := h
      have ha0 : 0<a := Nat.pos_of_ne_zero (by rintro rfl; simp at h₁; omega)
      refine ih a ((lt_mul_iff_one_lt_right ha0).mpr hd) b (d*c)
        (h₁.trans (mul_assoc _ _ _)) (h₂.trans (mul_assoc _ _ _)) ?_ ?_
      · exact ha.mul_right (hx.of_dvd_left (dvd_mul_right _ _))
      · exact hb.mul_right (hy.of_dvd_left (dvd_mul_right _ _))

  have equal_cross {m n k : ℕ} (hm : 0 < m)
      (hmass : M n = (Rat.divInt (L m - B m) (M m)).den*k)
      (hspread : L n - B n = (Rat.divInt (L m - B m) (M m)).num*k) :
      (L m - B m)*M n = (L n - B n)*M m := by
    let r := Rat.divInt (L m - B m) (M m)
    have hden : (r.den:ℤ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
    have hm' : (M m:ℤ) ≠ 0 := by exact_mod_cast (Mpos hm).ne'
    have h := (Rat.divInt_eq_divInt_iff hden hm').mp (Rat.num_divInt_den r)
    change r.num * (M m:ℤ) = (L m - B m) * (r.den:ℤ) at h
    rw [hmass, hspread, Nat.cast_mul]
    change (L m - B m)*((r.den:ℤ)*k) = r.num*k*M m
    linear_combination -(k:ℤ)*h

  intro h₁ h₂ m n k hm hn hsmall hsize hmass hspread
  have hpos : 0 < m := by omega
  have he := equal_cross (n:=n) (k:=k) hpos hmass hspread
  obtain ⟨a,b,c,rfl,rfl,hac,hbc,hs⟩ := find_core m n hpos
  have hc : 0<c := Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
  have ha : 0<a := Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
  have hab := (Nat.mul_lt_mul_right hc).mp hn
  have h := common hac hbc hc he
  have hp := Bpos hc
  have hl := hp.trans_le (CS c)
  have hsign : 0 ≤ X a b ∨ Y a b ≤ X a b := by
    rcases le_total 0 (Y a b) with hy|hy
    · left
      exact nonneg_of_mul_nonneg_left (h.symm ▸ mul_nonneg hy hp.le) hl
    · right
      apply le_of_mul_le_mul_right _ hl
      exact (mul_le_mul_of_nonpos_left (CS c) hy).trans_eq h.symm
  obtain ⟨hr,ht⟩ := bounds ha hab hsign
  have finish (u v : ℤ) (hu : 0<u) (hv : 0<v)
      (hd : (u=X a b ∧ v=Y a b) ∨ (u= -X a b ∧ v= -Y a b))
      (heq : u*L c=v*B c) : False := by
    have huv : u≤v := le_of_mul_le_mul_right
      ((mul_le_mul_of_nonneg_left (CS c) hu.le).trans_eq heq) hp
    exact h₂ a b ha hab hs hr ht u v hu huv hd c (sieve hc hu hv heq)
      hc hac hbc hm hsmall hsize heq
  rcases lt_trichotomy 0 (X a b) with hx|hx|hx
  · have hy : 0<Y a b := pos_of_mul_pos_left (h ▸ mul_pos hx hl) hp.le
    exact finish _ _ hx hy (.inl ⟨rfl,rfl⟩) h
  · rw [←hx,zero_mul] at h
    have hy := (mul_eq_zero.mp h.symm).resolve_right hp.ne'
    obtain ⟨hoa,hob,hpar⟩ := joint ha (ha.trans hab) hx.symm hy hs
    exact h₁ a b ha hab hs hoa hob hpar hr ht hy hx.symm
  · have hu := neg_pos.mpr hx
    have heq : -X a b*L c= -Y a b*B c := by rw [neg_mul,neg_mul,h]
    have hv : 0< -Y a b := pos_of_mul_pos_left (heq ▸ mul_pos hu hl) hp.le
    exact finish _ _ hu hv (.inr ⟨rfl,rfl⟩) heq

end OMA.R_mo_337981_R1_H2_R1_H2_R1
