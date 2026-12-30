import OMAReductions.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1

-- Reduction oeis-a000043.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.R1 of step oeis-a000043.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1

open OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1 (double_fermat extend_sign)
open OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1 (lower_term)

-- Replace the two large power tests modulo M by orders at q and at
-- the cofactor R. Even when q divides R, their lcm recovers E because
-- lifting the common exponent costs at most q², coprime to E.
-- Put K=2b+1. Since K-q=-2b(p-1), the signed power at q² gives
-- a first-order correction to K^e modulo q² with e the order at q.
-- In particular q must divide one of two binomials exactly once.
-- The two remaining problems exclude that correction for each sign.

-- The sum has q-adic valuation one.
def H1 : Prop :=
  ∀ p q b d c : ℕ, p.Prime → 5003 ≤ p → q.Prime → 524288 ≤ q →
    (q%8=1 ∨ q%8=7) → q=1+2*p*b →
    let M := 2^p-1
    let X := 2^((p-1)/2)
    let A := (q-1).gcd (X-1)
    let B := (q-1).gcd (X+1)
    let H := A*B
    let R := 1+2*H*c
    let e := orderOf (((p-1:ℕ):ZMod q)^(2*p))
    let F := orderOf (((p-1:ℕ):ZMod R)^(2*p))
    let E := e.lcm F
    0 < d → 0 < c → Odd c → d.Coprime c → 5 ≤ d^2*c →
    q=1+2*H*d → M=q^2*R → 40*H^3 < M →
    A.Coprime B → p*E ∣ H → A^4 < 2*M → B^4 < 3*M →
    3 ≤ E → Odd E → E ∣ b → E ∣ 2^((p-1).gcd b.totient)-1 →
    0 < e → e ≤ b → Odd e → 0 < F → F ∣ (R-1)/(2*p) →
    let K := 2*b+1
    ∀ j < p, q ∣ K^e+b^e*2^j → ¬ q^2 ∣ K^e+b^e*2^j →
      ¬ K^e+b^e*2^j ≡ e*q*K^(e-1) [MOD q^2]

-- The difference has q-adic valuation one.
def H2 : Prop :=
  ∀ p q b d c : ℕ, p.Prime → 5003 ≤ p → q.Prime → 524288 ≤ q →
    (q%8=1 ∨ q%8=7) → q=1+2*p*b →
    let M := 2^p-1
    let X := 2^((p-1)/2)
    let A := (q-1).gcd (X-1)
    let B := (q-1).gcd (X+1)
    let H := A*B
    let R := 1+2*H*c
    let e := orderOf (((p-1:ℕ):ZMod q)^(2*p))
    let F := orderOf (((p-1:ℕ):ZMod R)^(2*p))
    let E := e.lcm F
    0 < d → 0 < c → Odd c → d.Coprime c → 5 ≤ d^2*c →
    q=1+2*H*d → M=q^2*R → 40*H^3 < M →
    A.Coprime B → p*E ∣ H → A^4 < 2*M → B^4 < 3*M →
    3 ≤ E → Odd E → E ∣ b → E ∣ 2^((p-1).gcd b.totient)-1 →
    0 < e → e ≤ b → Odd e → 0 < F → F ∣ (R-1)/(2*p) →
    let K := 2*b+1
    ∀ j < p, K^e ≡ b^e*2^j [MOD q] → ¬ K^e ≡ b^e*2^j [MOD q^2] →
      ¬ K^e ≡ b^e*2^j+e*q*K^(e-1) [MOD q^2]

-- A first-order identity used for both the cofactor and the local test.
lemma linear_power {S : Type*} [CommRing S] {w : S} (sq : w^2=0) (a : S) (n : ℕ) :
    (a+w)^n*a = a^(n+1)+(n:S)*w*a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ((a+w)^n*a)*(a+w) := by ring
      _ = _ := by rw [ih,Nat.cast_succ];linear_combination (n:S)*a^n*sq

lemma grow_modulus {x t q : ℕ} (xt : x ≡ 1 [MOD t]) (xq : x ≡ 1 [MOD q]) :
    x^q ≡ 1 [MOD q*t] := by
  by_cases pos : 1 ≤ x
  · have qt := (Nat.modEq_iff_dvd' pos).mp xt.symm
    have qq := (Nat.modEq_iff_dvd' pos).mp xq.symm
    let w := ((x-1:ℕ):ZMod (q*t))
    have sq : w^2=0 := by
      unfold w
      rw [←Nat.cast_pow,ZMod.natCast_eq_zero_iff,pow_two]
      exact Nat.mul_dvd_mul qq qt
    have qw : (q:ZMod (q*t))*w=0 := by
      unfold w
      rw [←Nat.cast_mul,ZMod.natCast_eq_zero_iff]
      exact Nat.mul_dvd_mul_left q qt
    have eq : (1:ZMod (q*t))+w=x := by
      unfold w
      rw [Nat.cast_sub pos,Nat.cast_one];ring
    have h := linear_power sq 1 q
    rw [eq,mul_one,one_pow,qw,zero_mul,add_zero] at h
    rwa [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
  have z : x=0 := by omega
  have q1 : q ∣ 1 := Nat.modEq_zero_iff_dvd.mp (z ▸ xq.symm)
  rw [Nat.dvd_one.mp q1,one_mul,pow_one]
  exact xt

lemma local_period (p n k : ℕ) :
    orderOf (((p-1:ℕ):ZMod n)^(2*p)) ∣ k ↔ (p-1)^(2*p*k) ≡ 1 [MOD n] := by
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,orderOf_dvd_iff_pow_eq_one,←pow_mul]

-- The overlap of q and the cofactor is allowed.
lemma period_split {p q R M E : ℕ} (fact : M=q^2*R)
    (qe : E.Coprime q) (eM : E=orderOf (((p-1:ℕ):ZMod M)^(2*p))) :
    let e := orderOf (((p-1:ℕ):ZMod q)^(2*p))
    let F := orderOf (((p-1:ℕ):ZMod R)^(2*p))
    E = e.lcm F := by
  intro e F
  have qm : q ∣ M := by rw [fact,pow_two,mul_assoc];exact dvd_mul_right _ _
  have rm : R ∣ M := by rw [fact];exact dvd_mul_left _ _
  have global := (local_period p M E).mp (dvd_of_eq eM.symm)
  apply Nat.dvd_antisymm
  · let n := e.lcm F
    have xq := (local_period p q n).mp (Nat.dvd_lcm_left _ _)
    have xr := (local_period p R n).mp (Nat.dvd_lcm_right _ _)
    have lifted := grow_modulus (grow_modulus xr xq) ((grow_modulus xq xq).of_dvd (dvd_mul_left q q))
    rw [←mul_assoc,←pow_two,←fact,←pow_mul,←pow_mul,←pow_two q,mul_assoc (2*p) n] at lifted
    apply (qe.pow_right 2).dvd_of_dvd_mul_right
    rw [eM,local_period]
    exact lifted
  apply Nat.lcm_dvd
  · exact (local_period p q E).mpr (global.of_dvd qm)
  exact (local_period p R E).mpr (global.of_dvd rm)

lemma derivative_nonzero {q e K : ℕ} (hq : q.Prime) (ep : 0<e) (es : e<q)
    (kp : 0<K) (ks : K<q) : ¬ q^2 ∣ e*q*K^(e-1) := by
  intro dv
  rw [pow_two,mul_comm e q,mul_assoc q] at dv
  have g := Nat.dvd_of_mul_dvd_mul_left hq.pos dv
  rcases hq.dvd_mul.mp g with h|h
  · exact es.not_ge (Nat.le_of_dvd ep h)
  exact ks.not_ge (Nat.le_of_dvd kp (hq.dvd_of_dvd_pow h))

-- A congruence modulo q squared becomes a simple (multiplicity-one)
-- divisibility condition in two coprime small bases K=2b+1 and b.
lemma change_base {q e K b u j : ℕ} (hq : q.Prime) (ep : 0<e) (es : e<q) (eo : Odd e)
    (kp : 0<K) (ks : K<q) (eq : q=K+b*u)
    (sg : ((u^e:ℕ):ZMod (q^2))=2^j ∨ ((u^e:ℕ):ZMod (q^2))= -(2^j)) :
    let L := K^e
    let V := b^e*2^j
    let D := e*q*K^(e-1)
    (q ∣ L+V ∧ ¬ q^2 ∣ L+V ∧ L+V ≡ D [MOD q^2]) ∨
    (L ≡ V [MOD q] ∧ ¬ L ≡ V [MOD q^2] ∧ L ≡ V+D [MOD q^2]) := by
  intro L V D
  have dn : ¬ q^2 ∣ D := derivative_nonzero hq ep es kp ks
  have dd : D ≡ 0 [MOD q] :=
    Nat.modEq_zero_iff_dvd.mpr ((dvd_mul_left _ e).trans (dvd_mul_right _ _))
  have w : (-(q:ZMod (q^2)))^2=0 := by
    rw [neg_sq,←Nat.cast_pow,ZMod.natCast_eq_zero_iff]
  have ck : q.Coprime K := hq.coprime_iff_not_dvd.mpr (fun g => ks.not_ge (Nat.le_of_dvd kp g))
  have lp := linear_power w K e
  have coeff : (K:ZMod (q^2))^e=K*(K:ZMod (q^2))^(e-1) := by rw [←pow_succ',Nat.sub_add_cancel ep]
  have k : (K:ZMod (q^2)) + -q = -(b*u:ZMod (q^2)) := by
    rw [eq,Nat.cast_add,Nat.cast_mul];ring
  rw [k,eo.neg_pow,mul_pow] at lp
  have de := dvd_pow_self q (by decide : (2:ℕ)≠0)
  rw [Nat.cast_pow] at sg
  rcases sg with s|s
  · left
    have term : L+V ≡ D [MOD q^2] := by
      rw [s,pow_succ _ e,coeff] at lp
      apply Nat.ModEq.cancel_left_of_coprime (ck.pow_left 2)
      rw [←ZMod.natCast_eq_natCast_iff]
      unfold L V D
      push_cast
      rw [coeff]
      linear_combination -lp
    refine ⟨Nat.modEq_zero_iff_dvd.mp ((term.of_dvd de).trans dd),?_,term⟩
    exact fun dv => dn (Nat.modEq_zero_iff_dvd.mp (term.symm.trans (Nat.modEq_zero_iff_dvd.mpr dv)))
  right
  have term : L ≡ V+D [MOD q^2] := by
    rw [s,pow_succ _ e,coeff] at lp
    apply Nat.ModEq.cancel_left_of_coprime (ck.pow_left 2)
    rw [←ZMod.natCast_eq_natCast_iff]
    unfold L V D
    push_cast
    rw [coeff]
    linear_combination -lp
  have simple := dd.add_left V
  rw [add_zero] at simple
  refine ⟨(term.of_dvd de).trans simple,?_,term⟩
  intro bad
  have z := (term.symm.trans bad)
  change V+D ≡ V+0 [MOD q^2] at z
  exact dn (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel (Nat.ModEq.refl V) z))

-- The two offsets are primitive because H is the full odd gcd.
lemma primitive_offsets {q R M H d c X : ℕ}
    (hp : 0 < H) (qf : q=1+2*H*d) (rf : R=1+2*H*c)
    (mf : M=q^2*R) (xp : 1 < X) (xe : Even X) (xm : 2*X^2=M+1)
    (hm : H=(q-1).gcd (X-1)*(q-1).gcd (X+1)) :
    d.Coprime c := by
  let g := d.gcd c
  have q1 : 1 ≡ q [MOD 2*H*g] := by
    rw [qf,Nat.modEq_iff_dvd' (by omega : 1≤1+2*H*d),Nat.add_sub_cancel_left]
    exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_left d c)
  have r1 : 1 ≡ R [MOD 2*H*g] := by
    rw [rf,Nat.modEq_iff_dvd' (by omega : 1≤1+2*H*c),Nat.add_sub_cancel_left]
    exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right d c)
  have m1 := (q1.pow 2).mul r1
  rw [one_pow,one_mul,←mf,Nat.modEq_iff_dvd' (by nlinarith : 1 ≤ M)] at m1
  have h : M-1=2*((X-1)*(X+1)) := by
    rw [mul_comm (X-1),←Nat.sq_sub_sq,one_pow,Nat.mul_sub,mul_one];omega
  rw [h,mul_assoc 2 H] at m1
  have dv : H*g ∣ H := by
    have t := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) m1
    have eq : H=(q-1).gcd ((X-1)*(X+1)) :=
      hm.trans ((Nat.coprime_of_dvd (m:=X-1) (n:=X+1) (by
        intro l hl l1 l2
        have ld : l ∣ 2 := by
          convert Nat.dvd_sub l2 l1 using 1
          omega
        have e := (Nat.prime_two.dvd_iff_eq hl.ne_one).mp ld
        subst l
        have := Nat.even_iff.mp xe
        omega)).gcd_mul _).symm
    conv_rhs => rw [eq]
    exact Nat.dvd_gcd ((dvd_mul_left _ 2).trans (by rw [←mul_assoc];exact
      (Nat.modEq_iff_dvd' (by rw [qf];omega : 1 ≤ q)).mp q1)) t
  change g=1
  exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_left hp (by simpa only [mul_one] using dv : H*g ∣ H*1))

-- q^2 contributes 1 modulo 8. The cofactor must contribute 7.
lemma gap {p q M H d c : ℕ} (pl : 5003 ≤ p)
    (qm : q%8=1 ∨ q%8=7) (dp : 0<d) (cp : 0<c)
    (qf : q=1+2*H*d) (mf : M=q^2*(1+2*H*c)) (me : M=2^p-1) :
    5 ≤ d^2*c := by
  have m8 : M%8=7 := by
    have h : 8 ∣ 2^p := pow_dvd_pow 2 (by omega : 3 ≤ p)
    have := Nat.one_le_pow p 2 (by decide)
    omega
  have q8 : q^2%8=1 := by
    rw [pow_two,Nat.mul_mod]
    rcases qm with h|h <;> rw [h]
  have rem : (1+2*H*c)%8=7 := by
    rw [mf,Nat.mul_mod,q8,one_mul,Nat.mod_mod] at m8
    exact m8
  have ho : ¬ 2 ∣ H := by
    rintro ⟨k,hk⟩
    have m : 4 ∣ 2*H*c := ⟨k*c,by rw [hk];ring⟩
    omega
  by_cases z : d=1
  · subst d
    rw [mul_one] at qf
    have r : (2*H)%8=6 := by omega
    rw [Nat.add_mod,Nat.mul_mod (2*H),r] at rem
    by_cases one : c=1
    · rw [one,mul_one,←qf] at mf
      have od : Odd (q*(q-1)+1) := by
        have e : Even (q-1) := Nat.even_iff.mpr (by omega)
        exact (e.mul_left q).add_one
      have dd : q*(q-1)+1 ∣ 2^p := by
        refine ⟨q+1,?_⟩
        have h := Nat.one_le_pow p 2 (by decide)
        have hq : q-1+1=q := by omega
        have k : 2^p=q^2*q+1 := by omega
        rw [k]
        set a := q-1
        rw [←hq];ring
      have n := ((Nat.coprime_two_right.mpr od).pow_right p).eq_one_of_dvd dd
      have := Nat.mul_pos (show 0 < q by omega) (show 0 < q-1 by omega)
      omega
    rw [one_pow,one_mul]
    omega
  by_cases t : d=2
  · rw [t] at qf
    omega
  have y := Nat.le_mul_of_pos_right (d^2) cp
  nlinarith [show 3 ≤ d by omega]

-- For each eligible q below the threshold the half-power test fails.
set_option maxRecDepth 16384 in
lemma block_0 : ∀ j : Fin 2048,
    let t := 17489 + j.val
    2^(4*t) % ((8*t+1)^2) ≠ 1 ∧ 2^(4*t+3) % ((8*t+7)^2) ≠ 1 := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma block_1 : ∀ j : Fin 2048,
    let t := 19537 + j.val
    2^(4*t) % ((8*t+1)^2) ≠ 1 ∧ 2^(4*t+3) % ((8*t+7)^2) ≠ 1 := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma block_2 : ∀ j : Fin 2048,
    let t := 21585 + j.val
    2^(4*t) % ((8*t+1)^2) ≠ 1 ∧ 2^(4*t+3) % ((8*t+7)^2) ≠ 1 := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma block_3 : ∀ j : Fin 2048,
    let t := 23633 + j.val
    2^(4*t) % ((8*t+1)^2) ≠ 1 ∧ 2^(4*t+3) % ((8*t+7)^2) ≠ 1 := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma block_4 : ∀ j : Fin 2048,
    let t := 25681 + j.val
    2^(4*t) % ((8*t+1)^2) ≠ 1 ∧ 2^(4*t+3) % ((8*t+7)^2) ≠ 1 := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma block_5 : ∀ j : Fin 2048,
    let t := 27729 + j.val
    2^(4*t) % ((8*t+1)^2) ≠ 1 ∧ 2^(4*t+3) % ((8*t+7)^2) ≠ 1 := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma block_6 : ∀ j : Fin 2048,
    let t := 29777 + j.val
    2^(4*t) % ((8*t+1)^2) ≠ 1 ∧ 2^(4*t+3) % ((8*t+7)^2) ≠ 1 := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma block_7 : ∀ j : Fin 2048,
    let t := 31825 + j.val
    2^(4*t) % ((8*t+1)^2) ≠ 1 ∧ 2^(4*t+3) % ((8*t+7)^2) ≠ 1 := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma block_8 : ∀ j : Fin 2048,
    let t := 33873 + j.val
    2^(4*t) % ((8*t+1)^2) ≠ 1 ∧ 2^(4*t+3) % ((8*t+7)^2) ≠ 1 := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma block_9 : ∀ j : Fin 2048,
    let t := 35921 + j.val
    2^(4*t) % ((8*t+1)^2) ≠ 1 ∧ 2^(4*t+3) % ((8*t+7)^2) ≠ 1 := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma block_10 : ∀ j : Fin 2048,
    let t := 37969 + j.val
    2^(4*t) % ((8*t+1)^2) ≠ 1 ∧ 2^(4*t+3) % ((8*t+7)^2) ≠ 1 := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma block_11 : ∀ j : Fin 2048,
    let t := 40017 + j.val
    2^(4*t) % ((8*t+1)^2) ≠ 1 ∧ 2^(4*t+3) % ((8*t+7)^2) ≠ 1 := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma block_12 : ∀ j : Fin 2048,
    let t := 42065 + j.val
    2^(4*t) % ((8*t+1)^2) ≠ 1 ∧ 2^(4*t+3) % ((8*t+7)^2) ≠ 1 := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma block_13 : ∀ j : Fin 2048,
    let t := 44113 + j.val
    2^(4*t) % ((8*t+1)^2) ≠ 1 ∧ 2^(4*t+3) % ((8*t+7)^2) ≠ 1 := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma block_14 : ∀ j : Fin 2048,
    let t := 46161 + j.val
    2^(4*t) % ((8*t+1)^2) ≠ 1 ∧ 2^(4*t+3) % ((8*t+7)^2) ≠ 1 := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma block_15 : ∀ j : Fin 2048,
    let t := 48209 + j.val
    2^(4*t) % ((8*t+1)^2) ≠ 1 ∧ 2^(4*t+3) % ((8*t+7)^2) ≠ 1 := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma block_16 : ∀ j : Fin 2048,
    let t := 50257 + j.val
    2^(4*t) % ((8*t+1)^2) ≠ 1 ∧ 2^(4*t+3) % ((8*t+7)^2) ≠ 1 := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma block_17 : ∀ j : Fin 2048,
    let t := 52305 + j.val
    2^(4*t) % ((8*t+1)^2) ≠ 1 ∧ 2^(4*t+3) % ((8*t+7)^2) ≠ 1 := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma block_18 : ∀ j : Fin 2048,
    let t := 54353 + j.val
    2^(4*t) % ((8*t+1)^2) ≠ 1 ∧ 2^(4*t+3) % ((8*t+7)^2) ≠ 1 := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma block_19 : ∀ j : Fin 2048,
    let t := 56401 + j.val
    2^(4*t) % ((8*t+1)^2) ≠ 1 ∧ 2^(4*t+3) % ((8*t+7)^2) ≠ 1 := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma block_20 : ∀ j : Fin 2048,
    let t := 58449 + j.val
    2^(4*t) % ((8*t+1)^2) ≠ 1 ∧ 2^(4*t+3) % ((8*t+7)^2) ≠ 1 := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma block_21 : ∀ j : Fin 2048,
    let t := 60497 + j.val
    2^(4*t) % ((8*t+1)^2) ≠ 1 ∧ 2^(4*t+3) % ((8*t+7)^2) ≠ 1 := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma block_22 : ∀ j : Fin 2048,
    let t := 62545 + j.val
    2^(4*t) % ((8*t+1)^2) ≠ 1 ∧ 2^(4*t+3) % ((8*t+7)^2) ≠ 1 := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma block_23 : ∀ j : Fin 943,
    let t := 64593 + j.val
    2^(4*t) % ((8*t+1)^2) ≠ 1 ∧ 2^(4*t+3) % ((8*t+7)^2) ≠ 1 := by
  decide +kernel

lemma prime_threshold {q : ℕ} (lo : 139912 ≤ q) (r : q%8=1 ∨ q%8=7)
    (test : 2^((q-1)/2) ≡ 1 [MOD q^2]) : 524288 ≤ q := by
  let t := q/8
  have low : 17489 ≤ t := by unfold t;omega
  have bad (h : 2^(4*t) % ((8*t+1)^2) ≠ 1 ∧ 2^(4*t+3) % ((8*t+7)^2) ≠ 1) :
      524288 ≤ q := by
    change 2^((q-1)/2)%(q^2)=1%(q^2) at test
    rw [Nat.mod_eq_of_lt (by nlinarith : 1<q^2)] at test
    rcases r with r|r
    · rw [show 4*t=(q-1)/2 by unfold t;omega, show 8*t+1=q by unfold t;omega] at h
      exact (h.1 test).elim
    rw [show 4*t+3=(q-1)/2 by unfold t;omega, show 8*t+7=q by unfold t;omega] at h
    exact (h.2 test).elim
  by_cases u0 : t < 19537
  · have h := block_0 ⟨t-17489,by omega⟩
    simp only [show 17489+(t-17489)=t by omega] at h
    exact bad h
  by_cases u1 : t < 21585
  · have h := block_1 ⟨t-19537,by omega⟩
    simp only [show 19537+(t-19537)=t by omega] at h
    exact bad h
  by_cases u2 : t < 23633
  · have h := block_2 ⟨t-21585,by omega⟩
    simp only [show 21585+(t-21585)=t by omega] at h
    exact bad h
  by_cases u3 : t < 25681
  · have h := block_3 ⟨t-23633,by omega⟩
    simp only [show 23633+(t-23633)=t by omega] at h
    exact bad h
  by_cases u4 : t < 27729
  · have h := block_4 ⟨t-25681,by omega⟩
    simp only [show 25681+(t-25681)=t by omega] at h
    exact bad h
  by_cases u5 : t < 29777
  · have h := block_5 ⟨t-27729,by omega⟩
    simp only [show 27729+(t-27729)=t by omega] at h
    exact bad h
  by_cases u6 : t < 31825
  · have h := block_6 ⟨t-29777,by omega⟩
    simp only [show 29777+(t-29777)=t by omega] at h
    exact bad h
  by_cases u7 : t < 33873
  · have h := block_7 ⟨t-31825,by omega⟩
    simp only [show 31825+(t-31825)=t by omega] at h
    exact bad h
  by_cases u8 : t < 35921
  · have h := block_8 ⟨t-33873,by omega⟩
    simp only [show 33873+(t-33873)=t by omega] at h
    exact bad h
  by_cases u9 : t < 37969
  · have h := block_9 ⟨t-35921,by omega⟩
    simp only [show 35921+(t-35921)=t by omega] at h
    exact bad h
  by_cases u10 : t < 40017
  · have h := block_10 ⟨t-37969,by omega⟩
    simp only [show 37969+(t-37969)=t by omega] at h
    exact bad h
  by_cases u11 : t < 42065
  · have h := block_11 ⟨t-40017,by omega⟩
    simp only [show 40017+(t-40017)=t by omega] at h
    exact bad h
  by_cases u12 : t < 44113
  · have h := block_12 ⟨t-42065,by omega⟩
    simp only [show 42065+(t-42065)=t by omega] at h
    exact bad h
  by_cases u13 : t < 46161
  · have h := block_13 ⟨t-44113,by omega⟩
    simp only [show 44113+(t-44113)=t by omega] at h
    exact bad h
  by_cases u14 : t < 48209
  · have h := block_14 ⟨t-46161,by omega⟩
    simp only [show 46161+(t-46161)=t by omega] at h
    exact bad h
  by_cases u15 : t < 50257
  · have h := block_15 ⟨t-48209,by omega⟩
    simp only [show 48209+(t-48209)=t by omega] at h
    exact bad h
  by_cases u16 : t < 52305
  · have h := block_16 ⟨t-50257,by omega⟩
    simp only [show 50257+(t-50257)=t by omega] at h
    exact bad h
  by_cases u17 : t < 54353
  · have h := block_17 ⟨t-52305,by omega⟩
    simp only [show 52305+(t-52305)=t by omega] at h
    exact bad h
  by_cases u18 : t < 56401
  · have h := block_18 ⟨t-54353,by omega⟩
    simp only [show 54353+(t-54353)=t by omega] at h
    exact bad h
  by_cases u19 : t < 58449
  · have h := block_19 ⟨t-56401,by omega⟩
    simp only [show 56401+(t-56401)=t by omega] at h
    exact bad h
  by_cases u20 : t < 60497
  · have h := block_20 ⟨t-58449,by omega⟩
    simp only [show 58449+(t-58449)=t by omega] at h
    exact bad h
  by_cases u21 : t < 62545
  · have h := block_21 ⟨t-60497,by omega⟩
    simp only [show 60497+(t-60497)=t by omega] at h
    exact bad h
  by_cases u22 : t < 64593
  · have h := block_22 ⟨t-62545,by omega⟩
    simp only [show 62545+(t-62545)=t by omega] at h
    exact bad h
  by_cases u23 : t < 65536
  · have h := block_23 ⟨t-64593,by omega⟩
    simp only [show 64593+(t-64593)=t by omega] at h
    exact bad h
  unfold t at *;omega

theorem main : H1 → H2 → OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro plus minus p q hp pl hq ql qm M E b X A B P el eo eb ek _qpow full ab pe aa bb shape
    _n3 _n5 _n8 _n13 _n17 _n34 _n103 _n207
  obtain ⟨d,c,dp,cp,oc,qf,mf⟩ := shape
  let H := A*B
  let R := 1+2*H*c
  let e := orderOf (((p-1:ℕ):ZMod q)^(2*p))
  let F := orderOf (((p-1:ℕ):ZMod R)^(2*p))
  have ep : 0 < E := by omega
  have hh := Nat.gcd_pos_of_pos_left (X-1) (by omega : 0 < q-1)
  have hp0 : 0 < H := by
    have hb := Nat.gcd_pos_of_pos_left (X+1) (by omega : 0 < q-1)
    exact Nat.mul_pos hh hb
  obtain ⟨h,hf⟩ := pe
  have db : b=E*h*d := by
    unfold b
    rw [qf,Nat.add_sub_cancel_left,hf,show 2*(p*E*h)*d=2*p*(E*h*d) by ring,
      Nat.mul_div_cancel_left _ (by omega : 0<2*p)]
  have bq : q=1+2*p*b := by rw [db,qf,hf];ring
  have bp : 0 < b := Nat.pos_of_ne_zero (by intro z;rw [z,mul_zero] at bq;omega)
  have bl : 2*b+1 < q := by
    have x := Nat.mul_lt_mul_of_pos_right (show 2 < 2*p by omega) bp
    omega
  have Elt := Nat.le_of_dvd bp eb
  have eq : E.Coprime q := by
    apply Nat.Coprime.symm
    exact hq.coprime_iff_not_dvd.mpr (fun x => by have := Nat.le_of_dvd ep x;omega)
  have split : E=e.lcm F := period_split (p:=p) (R:=R) mf eq rfl
  have ee : e ∣ E := by rw [split];exact Nat.dvd_lcm_left _ _
  have fe : F ∣ E := by rw [split];exact Nat.dvd_lcm_right _ _
  have ep0 := Nat.pos_of_dvd_of_pos ee ep
  have fp0 := Nat.pos_of_dvd_of_pos fe ep
  have eo0 : Odd e := by
    apply Nat.odd_iff.mpr
    by_contra! x
    exact eo.not_two_dvd_nat ((show 2 ∣ e by omega).trans ee)
  have el0 := Nat.le_of_dvd bp (ee.trans eb)
  have fdiv : F ∣ (R-1)/(2*p) := by
    unfold R H
    rw [Nat.add_sub_cancel_left,hf,show 2*(p*E*h)*c=2*p*(E*h*c) by ring,
      Nat.mul_div_cancel_left _ (by omega : 0<2*p)]
    exact fe.trans ((dvd_mul_right _ h).trans (dvd_mul_right _ c))
  have q2 : q^2 ∣ M := ⟨R,mf⟩
  have two : 2^p ≡ 1 [MOD M] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow p 2 (by decide))).mpr (dvd_refl _)).symm
  have test : 2^((q-1)/2) ≡ 1 [MOD q^2] := by
    rw [show (q-1)/2=p*b by
      rw [bq,Nat.add_sub_cancel_left,mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 2)],pow_mul]
    simpa only [one_pow] using (two.of_dvd q2).pow b
  have high := prime_threshold ql qm test
  have po := hp.odd_of_ne_two (by omega)
  have xe : Even X := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega : (p-1)/2≠0))
  have xp : 1 < X := Nat.one_lt_pow (by omega : (p-1)/2≠0) (by decide)
  have xm : 2*X^2=M+1 := by
    have n : 2*((p-1)/2)+1=p := by have := Nat.odd_iff.mp po;omega
    unfold X M
    rw [←pow_mul,mul_comm ((p-1)/2),←pow_succ',n,Nat.sub_add_cancel
      (Nat.one_le_pow _ _ (by decide : 0 < 2))]
  have cop := primitive_offsets hp0 qf (show R=1+2*H*c from rfl) mf xp xe xm rfl
  have g := gap pl qm dp cp qf mf rfl
  have size : 40*H^3 < M := by
    have lo := lower_term (H:=H) (a:=d) (c:=c) (M:=M) (by rw [←qf];exact mf)
    exact lt_of_le_of_lt (by nlinarith only [Nat.mul_le_mul_left (8*H^3) g]) lo
  let u := 2*(p-1)
  have mul (n : ℕ) (pn : p ∣ n) : 2^n ≡ 1 [MOD M] := by
    obtain ⟨v,rfl⟩ := pn
    rw [pow_mul]
    simpa only [one_pow] using two.pow v
  have uf : u^(2^p-2) ≡ 1 [MOD M] := by
    have t := mul _ ((dvd_mul_left p 2).trans (double_fermat hp po))
    unfold u
    rw [mul_pow]
    simpa only [one_mul] using t.mul full
  have loc : (u:ZMod q)^(2*p*e)=1 := by
    have m := (dvd_pow_self q (by decide : (2:ℕ)≠0)).trans q2
    have t := (mul (2*p*e) ((dvd_mul_left p 2).trans (dvd_mul_right _ e))).of_dvd m
    have pw := (local_period p q e).mp (dvd_refl _)
    have comb := t.mul pw
    rw [one_mul,←mul_pow,←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at comb
    exact comb
  obtain ⟨j,jp,sg⟩ := extend_sign hp po hq (by decide : 0<2) q2 uf
    (orderOf_dvd_iff_pow_eq_one.mpr loc)
  have qk : q=2*b+1+b*u := by
    unfold u
    have h1 : p-1+1=p := by omega
    rw [bq]
    set a := p-1
    rw [←h1];ring
  have pair := change_base hq ep0 (by omega) eo0 (by omega) bl qk sg
  have start1 := plus p q b d c hp pl hq high qm bq dp cp oc cop g qf mf size ab
  have start2 := minus p q b d c hp pl hq high qm bq dp cp oc cop g qf mf size ab
  have pe : p*E ∣ H := ⟨h,hf⟩
  rw [split] at pe el eo eb ek
  rcases pair with ⟨a,x,y⟩|⟨a,x,y⟩
  · exact start1 pe aa bb el eo eb ek ep0 el0 eo0 fp0 fdiv j jp a x y
  exact start2 pe aa bb el eo eb ek ep0 el0 eo0 fp0 fdiv j jp a x y

end OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
