import OMAReductions.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1

-- Reduction oeis-a000043.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H1.R1 of step oeis-a000043.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1

open OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1 (orbit extend_sign)
open OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1 (index_period)

-- The parent does not require q to divide M. In particular h ∣ e
-- allows e = 0. Eliminate q without assuming a repeated prime factor.
-- Write u for the odd part of p-1. Measure the first positive n with
-- u^n equal to a signed power of two modulo M, and the first positive
-- n with u^(2n) equal to a power of two. The remaining assertions
-- involve only p. The squaring tests extend the windows in PR #384360.

-- The first signed power of two occurs at E.
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 6001 ≤ p →
    let M := 2^p-1
    let u := (p-1)/2^((p-1).factorization 2)
    let E := orderOf ((u:ZMod M)^(2*p))
    Odd E → 2*p*E ∣ M-1 → 32*(p*E)^2 < M →
    (∃ l : ℕ, l.Prime ∧ l ≠ p ∧ l ∣ E ∧ (l^(E.factorization l))^4 < 3*M) →
    501 ≤ E → (∀ n : ℕ, (∃ i : ℕ, (u:ZMod M)^n=2^i ∨ (u:ZMod M)^n= -(2^i)) ↔ E ∣ n) →
    False

-- The first such return is at 2E. There is a nontrivial square root
-- of one. The least positive residues of both signs exceed sqrt M.
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 6001 ≤ p →
    let M := 2^p-1
    let u := (p-1)/2^((p-1).factorization 2)
    let E := orderOf ((u:ZMod M)^(2*p))
    Odd E → 2*p*E ∣ M-1 → 32*(p*E)^2 < M →
    (∃ l : ℕ, l.Prime ∧ l ≠ p ∧ l ∣ E ∧ (l^(E.factorization l))^4 < 3*M) →
    251 ≤ E → ¬IsPrimePow M →
    (∀ n : ℕ, (∃ i : ℕ, (u:ZMod M)^n=2^i ∨ (u:ZMod M)^n= -(2^i)) ↔ 2*E ∣ n) →
    (∀ n : ℕ, (∃ i : ℕ, (u:ZMod M)^(2*n)=2^i) ↔ E ∣ n) →
    let v := u^(p*E)%M
    v^2 ≡ 1 [MOD M] → M < v^2 → M < (M-v)^2 → False

-- Powers of u² meet powers of two only at one. There are p² distinct
-- residues from the two independent cycles of length p.
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 6001 ≤ p →
    let M := 2^p-1
    let u := (p-1)/2^((p-1).factorization 2)
    let E := orderOf ((u:ZMod M)^(2*p))
    Odd E → 2*p*E ∣ M-1 → 32*(p*E)^2 < M →
    (∃ l : ℕ, l.Prime ∧ l ≠ p ∧ l ∣ E ∧ (l^(E.factorization l))^4 < 3*M) →
    1 < E → ¬IsPrimePow M →
    (∀ n : ℕ, (∃ i : ℕ, (u:ZMod M)^(2*n)=2^i) ↔ p*E ∣ n) →
    (∀ n i : ℕ, (u:ZMod M)^(2*n)=2^i → p ∣ i) →
    Function.Injective (fun ij : Fin p × Fin p =>
      ((u:ZMod M)^(2*E))^ij.1.val * 2^ij.2.val) → False

-- An odd prime of W occurs there with its entire multiplicity in E,
-- since it divides z+1 and cannot divide z-1. It belongs to one side
-- of the coprime product A*B.
lemma primary_piece {p M E z A B : ℕ}
    (ep : 0 < E) (zp : 1 < z) (dz : 2*p ∣ z-1)
    (H : let G := E.gcd ((z-1)/(2*p))
         let W := E/G
         1 < W ∧ Odd W ∧ W ∣ z+1 ∧ A.Coprime B ∧ W=A*B ∧
         A^4 < 3*M ∧ B^4 < 3*M) :
    ∃ l : ℕ, l.Prime ∧ l ≠ p ∧ l ∣ E ∧ (l^(E.factorization l))^4 < 3*M := by
  let G := E.gcd ((z-1)/(2*p))
  let W := E/G
  obtain ⟨wp,wo,wd,co,ab,al,bl⟩ := H
  have gw : G*W=E := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have dg : 2*p*G ∣ z-1 := by
    exact (Nat.mul_dvd_mul_left (2*p) (Nat.gcd_dvd_right _ _)).trans
      (dvd_of_eq (Nat.mul_div_cancel' dz))
  obtain ⟨l,hl,lw⟩ := Nat.exists_prime_and_dvd wp.ne'
  have nd : ¬ l ∣ 2*p*G := by
    intro bad
    have dif := Nat.dvd_sub (lw.trans wd) (bad.trans dg)
    rw [show z+1-(z-1)=2 by omega] at dif
    have eq := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp dif
    exact wo.not_two_dvd_nat (eq ▸ lw)
  have np : l ≠ p := by
    intro eq
    apply nd
    rw [eq]
    exact (dvd_mul_left p 2).mul_right _
  have ng := hl.coprime_iff_not_dvd.mpr (show ¬ l ∣ G from fun h => nd (h.mul_left _))
  have le := lw.trans (show W ∣ E by rw [←gw];exact dvd_mul_left _ _)
  let L := l^(E.factorization l)
  have dL : L ∣ E := (hl.pow_dvd_iff_le_factorization ep.ne').mpr le_rfl
  have dW := (ng.pow_left (E.factorization l)).dvd_of_dvd_mul_left (dL.trans (dvd_of_eq gw.symm))
  refine ⟨l,hl,np,le,?_⟩
  change W=A*B at ab
  change l ∣ W at lw
  change 1 < W at wp
  rw [ab] at dW lw
  have ap : 0 < A := Nat.pos_of_mul_pos_right (by omega : 0 < A*B)
  have bp : 0 < B := Nat.pos_of_mul_pos_left (by omega : 0 < A*B)
  rcases hl.dvd_mul.mp lw with a|b
  · have d := ((co.of_dvd_left a).pow_left (E.factorization l)).dvd_of_dvd_mul_right dW
    exact lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_of_dvd ap d) 4) al
  have d := ((co.symm.of_dvd_left b).pow_left (E.factorization l)).dvd_of_dvd_mul_left dW
  exact lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_of_dvd bp d) 4) bl

lemma digit_width {p : ℕ} (pl : 6001 ≤ p) : (p-1)/2 ≤ 2^((p-1)/500) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases h : p < 6501
    · have g : 2^12 ≤ 2^((p-1)/500) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have b := ih (p-500) (by omega) (by omega)
    rw [show (p-1)/500=(p-500-1)/500+1 by omega,pow_succ]
    omega

lemma two_eq {p : ℕ} (hp : p.Prime) :
    orderOf (2:ZMod (2^p-1))=p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have pm : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp.two_le
  have h : (2:ZMod (2^p-1))^p=1 := by
    have m : 2^p ≡ 1 [MOD 2^p-1] :=
      ((Nat.modEq_iff_dvd' (by omega : 1 ≤ 2^p)).mpr (dvd_refl _)).symm
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr m
  refine orderOf_eq_prime h ?_
  intro e
  have k : 2 ≡ 1 [MOD 2^p-1] := by rw [←ZMod.natCast_eq_natCast_iff];simpa using e
  have := k.eq_of_lt_of_lt (by omega) (by omega)
  omega

-- At a ring with zero divisors, x^2 being a power of two is not
-- enough. The sign of x^p is the other necessary and sufficient test.
lemma signed_criterion {M p : ℕ} (po : Odd p) (two : (2:ZMod M)^p=1) (x : ZMod M) :
    (∃ i : ℕ, x=2^i ∨ x= -(2^i)) ↔
      (∃ i : ℕ, x^2=2^i) ∧ (x^p=1 ∨ x^p= -1) := by
  constructor
  · rintro ⟨i,rfl|rfl⟩
    · exact ⟨⟨i*2,(pow_mul _ _ _).symm⟩,.inl (by rw [←pow_mul,mul_comm,pow_mul,two,one_pow])⟩
    exact ⟨⟨i*2,by rw [neg_sq,pow_mul]⟩,.inr (by rw [po.neg_pow,←pow_mul,mul_comm,pow_mul,two,one_pow])⟩
  rintro ⟨⟨i,hi⟩,sg⟩
  obtain ⟨k,hk⟩ := po
  have e : x^p*x=2^(i*(k+1)) := by
    rw [←pow_succ,hk,show 2*k+1+1=2*(k+1) by omega,pow_mul,hi,pow_mul]
  refine ⟨i*(k+1),?_⟩
  rcases sg with h|h
  · left;simpa only [h,one_mul] using e
  right
  rw [←e,h,neg_one_mul,neg_neg]

lemma half_orbit {M p : ℕ} (hp : p.Prime) (w : ZMod M) (pw : w^p=1)
    (no : ¬∃ i : ℕ, w=2^i) (k : ℕ) :
    (∃ i : ℕ, w^k=2^i) ↔ p ∣ k := by
  constructor
  · rintro ⟨i,hi⟩
    by_contra h
    obtain ⟨t,_,eq⟩ := Nat.exists_mul_mod_eq_one_of_coprime
      (hp.coprime_iff_not_dvd.mpr h).symm hp.one_lt
    have q := Nat.mod_add_div (k*t) p
    rw [eq] at q
    apply no
    refine ⟨i*t,?_⟩
    rw [pow_mul,←hi,←pow_mul,←q,pow_add,pow_mul,pw,one_pow,pow_one,mul_one]
  rintro ⟨t,rfl⟩
  exact ⟨0,by rw [pow_mul,pw,one_pow,pow_zero]⟩

lemma sign_orbit {M : ℕ} (w : ZMod M) (sqw : w^2=1) (no : ¬(w=1 ∨ w= -1))
    (k : ℕ) : (w^k=1 ∨ w^k= -1) ↔ 2 ∣ k := by
  constructor
  · intro sign
    by_contra h
    rw [show k=2*(k/2)+1 by omega,pow_succ,pow_mul,sqw,one_pow,one_mul] at sign
    exact no sign
  rintro ⟨t,rfl⟩
  exact .inl (by rw [pow_mul,sqw,one_pow])

lemma high_signed {p d u : ℕ} (pl : 6001 ≤ p)
    (ord : orderOf (2:ZMod (2^p-1))=p)
    (up : 1 < u) (uo : Odd u) (us : u ≤ (p-1)/2) (dp : 0 < d)
    (sg : ∃ i : ℕ, (u:ZMod (2^p-1))^d=2^i ∨ (u:ZMod (2^p-1))^d= -(2^i)) :
    500 ≤ d := by
  by_contra! h
  have le : u^d*2 ≤ 2^(p-1) := by
    have b := Nat.pow_le_pow_left (us.trans (digit_width pl)) d
    refine (Nat.mul_le_mul_right 2 b).trans ?_
    rw [←pow_mul,←pow_succ]
    apply Nat.pow_le_pow_right (by decide)
    have := Nat.mul_lt_mul_of_pos_left h (show 0 < (p-1)/500 by omega)
    omega
  have ub := Nat.one_lt_pow dp.ne' up
  have upar := Nat.odd_iff.mp (show Odd (u^d) from uo.pow)
  obtain ⟨i,hx⟩ := sg
  let j := i%p
  have jl : j < p := Nat.mod_lt i (by omega)
  have ji : (2:ZMod (2^p-1))^j=2^i := by
    have a := pow_mod_orderOf (2:ZMod (2^p-1)) i
    rw [ord] at a
    exact a
  have jb : 2^j ≤ 2^(p-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have big := Nat.one_lt_pow (show p-1 ≠ 0 by omega) (show 1 < (2:ℕ) by decide)
  have pw : 2^p=2^(p-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p)]
  rw [←ji] at hx
  rcases hx with h|h
  · have e : u^d ≡ 2^j [MOD 2^p-1] := by
      rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,h]
    have eq := e.eq_of_lt_of_lt (by omega) (by omega)
    have jn : j ≠ 0 := by intro z;rw [z,pow_zero] at eq;omega
    have dv := dvd_pow_self 2 jn
    omega
  have eu : 2^p-1 ∣ u^d+2^j := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,h,neg_add_cancel]
  have b := Nat.le_of_dvd (by positivity : 0 < u^d+2^j) eu
  omega

lemma signed_period {p M E u : ℕ} (po : Odd p) (two : (2:ZMod M)^p=1)
    (per : ∀ n : ℕ, (u:ZMod M)^(2*p*n)=1 ↔ E ∣ n)
    (n : ℕ) (h : ∃ i : ℕ, (u:ZMod M)^n=2^i ∨ (u:ZMod M)^n= -(2^i)) : E ∣ n := by
  obtain ⟨⟨i,hi⟩,_⟩ := (signed_criterion po two _).mp h
  rw [←per,show 2*p*n=n*2*p by ring,pow_mul,pow_mul,hi,←pow_mul,mul_comm,pow_mul,two,one_pow]

lemma multiply_phase {M : ℕ} {x : ZMod M}
    (h : ∃ i : ℕ, x=2^i ∨ x= -(2^i)) (k : ℕ) :
    ∃ i : ℕ, x^k=2^i ∨ x^k= -(2^i) := by
  obtain ⟨i,e|e⟩ := h
  · exact ⟨i*k,.inl (by rw [e,pow_mul])⟩
  refine ⟨i*k,?_⟩
  rw [e,pow_mul]
  rcases Nat.even_or_odd k with g|g
  · exact .inl (g.neg_pow _)
  exact .inr (g.neg_pow _)

-- If a return occurs at n, E divides n. On the multiples of E,
-- the square has period dividing p and the p-th power is an involution.
lemma period_alternatives {p M E u : ℕ} (hp : p.Prime) (po : Odd p) (ord : orderOf (2:ZMod M)=p)
    (per : ∀ n : ℕ, (u:ZMod M)^(2*p*n)=1 ↔ E ∣ n) :
    let T := fun n : ℕ => ∃ i : ℕ, (u:ZMod M)^n=2^i ∨ (u:ZMod M)^n= -(2^i)
    let U := fun n : ℕ => ∃ i : ℕ, (u:ZMod M)^(2*n)=2^i
    (∀ n, T n ↔ E ∣ n) ∨
    ((∀ n, T n ↔ 2*E ∣ n) ∧ (∀ n, U n ↔ E ∣ n)) ∨
    ((∀ n, U n ↔ p*E ∣ n) ∧ (∀ n i : ℕ, (u:ZMod M)^(2*n)=2^i → p ∣ i)) := by
  intro T U
  have two : (2:ZMod M)^p=1 := by rw [←ord,pow_orderOf_eq_one]
  have back (n : ℕ) : U n → E ∣ n := by
    rintro ⟨i,hi⟩
    rw [←per,show 2*p*n=2*n*p by ring,pow_mul,hi,←pow_mul,mul_comm,pow_mul,two,one_pow]
  have onT := signed_period po two per
  by_cases te : T E
  · left
    intro n
    refine ⟨onT n,?_⟩
    rintro ⟨k,rfl⟩
    unfold T
    rw [pow_mul]
    exact multiply_phase te k
  have val := (per E).mpr (dvd_refl _)
  right
  by_cases pe : U E
  · left
    obtain ⟨i,hi⟩ := pe
    have miss : ¬(((u:ZMod M)^E)^p=1 ∨ ((u:ZMod M)^E)^p= -1) := fun z =>
      te ((signed_criterion po two _).mpr ⟨⟨i,by rw [←pow_mul,mul_comm E 2,hi]⟩,z⟩)
    constructor
    · intro n
      constructor
      · intro h
        obtain ⟨k,rfl⟩ := onT n h
        have sign := ((signed_criterion po two _).mp h).2
        rw [mul_comm E k,pow_mul] at sign
        rw [show 2*p*E=E*p*2 by ring,pow_mul,pow_mul] at val
        have hd := (sign_orbit _ val miss k).mp (by
          rw [←pow_mul,←pow_mul,show E*(p*k)=E*k*p by ring]
          simpa only [←pow_mul, mul_comm k E] using sign)
        rw [mul_comm 2 E]
        exact Nat.mul_dvd_mul_left E hd
      rintro ⟨k,rfl⟩
      exact ⟨i*k,.inl (by rw [pow_mul,hi,pow_mul])⟩
    intro n
    refine ⟨back n,?_⟩
    rintro ⟨k,rfl⟩
    exact ⟨i*k,by rw [←mul_assoc,pow_mul,hi,pow_mul]⟩
  right
  have full : ∀ n, U n ↔ p*E ∣ n := by
    intro n
    constructor
    · intro h
      obtain ⟨k,rfl⟩ := back n h
      rw [show 2*p*E=2*E*p by ring,pow_mul] at val
      rw [mul_comm p E]
      apply Nat.mul_dvd_mul_left
      apply (half_orbit hp _ val pe k).mp
      rw [←pow_mul,mul_assoc]
      exact h
    rintro ⟨k,rfl⟩
    exact ⟨0,by rw [←mul_assoc,←mul_assoc,pow_mul,val,one_pow,pow_zero]⟩
  refine ⟨full,?_⟩
  intro n i hi
  obtain ⟨k,rfl⟩ := (full n).mp ⟨i,hi⟩
  rw [←mul_assoc,←mul_assoc,pow_mul,val,one_pow] at hi
  rw [←ord]
  exact orderOf_dvd_of_pow_eq_one hi.symm

lemma square_root_gap {M v : ℕ} (mp : 2 < M)
    (h : (v:ZMod M)^2=1) (no : ¬((v:ZMod M)=1 ∨ (v:ZMod M)= -1)) :
    M < (v%M)^2 ∧ M < (M-v%M)^2 := by
  have aux (n : ℕ) (h : (n:ZMod M)^2=1) (ne : (n:ZMod M) ≠ 1) : M < n^2 := by
    have eq : n^2 ≡ 1 [MOD M] := by rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,h]
    by_contra! bad
    have ns : n^2 ≠ M := by
      intro b
      change n^2%M=1%M at eq
      rw [b,Nat.mod_self,Nat.mod_eq_of_lt (by omega : 1<M)] at eq
      omega
    have t := eq.eq_of_lt_of_lt (by omega) (by omega)
    have e : n=1 := by nlinarith
    exact ne (by rw [e,Nat.cast_one])
  have pos := Nat.mod_lt v (by omega : 0 < M)
  have first : ((v%M:ℕ):ZMod M)=(v:ZMod M) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq _ _)
  have second : ((M-v%M:ℕ):ZMod M)= -(v:ZMod M) := by
    rw [Nat.cast_sub pos.le,first,ZMod.natCast_self,zero_sub]
  constructor
  · exact aux _ (by rw [first,h]) (by rw [first];exact fun e => no (.inl e))
  exact aux _ (by rw [second,neg_sq,h]) (by rw [second];exact fun e => no (.inr (neg_eq_iff_eq_neg.mp e)))

-- Independence of the two p-cycles gives a full p by p array.
lemma block_inj {M p : ℕ} {w : ZMod M}
    (op : orderOf (2:ZMod M)=p) (pw : w^p=1)
    (disjoint : ∀ a b : ℕ, w^a=2^b → p ∣ a) :
    Function.Injective (fun ij : Fin p × Fin p => w^ij.1.val * 2^ij.2.val) := by
  have two : (2:ZMod M)^p=1 := by rw [←op,pow_orderOf_eq_one]
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  change w^i.val * 2^j.val = w^k.val * 2^l.val at h
  have diff : w^(i.val+(p-k.val))=2^(l.val+(p-j.val)) := by
    have eq := congrArg (fun t : ZMod M => t * w^(p-k.val) * 2^(p-j.val)) h
    rw [mul_right_comm (w^i.val),mul_right_comm (w^k.val),←pow_add,←pow_add,
      Nat.add_sub_of_le k.isLt.le,pw,one_mul,mul_assoc,←pow_add,Nat.add_sub_of_le j.isLt.le,two,mul_one,
      ←pow_add] at eq
    exact eq
  have d := disjoint _ _ diff

  have small (a b : Fin p) (d : p ∣ a.val+(p-b.val)) : a.val=b.val := by
    have add := (Nat.modEq_zero_iff_dvd.mpr d).add_right b.val
    rw [show a.val+(p-b.val)+b.val=a.val+p by omega,zero_add] at add
    change (a.val+p)%p=b.val%p at add
    rwa [Nat.add_mod_right,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] at add
  have same := small i k d
  rw [same,Nat.add_sub_of_le k.isLt.le,pw] at diff
  have b : p ∣ l.val+(p-j.val) := by
    have m := orderOf_dvd_of_pow_eq_one diff.symm
    rwa [op] at m
  exact Prod.ext (Fin.ext same) (Fin.ext (small l j b).symm)

lemma canon_odd {p : ℕ} (pl : 6001 ≤ p) (po : Odd p) :
    let a := (p-1).factorization 2
    let u := (p-1)/2^a
    p-1=2^a*u ∧ Odd u ∧ u ≤ (p-1)/2 := by
  intro a u
  obtain ⟨k,v,vo,eq⟩ := Nat.exists_eq_two_pow_mul_odd (show p-1≠0 by omega)
  have vp := Nat.odd_iff.mp vo
  have ak : a=k := by
    unfold a
    rw [eq,Nat.factorization_mul (by positivity) (by omega),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd vo.not_two_dvd_nat,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.prime_two.factorization_self]
    simp
  have eqv : u=v := by
    unfold u
    rw [ak,eq,Nat.mul_div_cancel_left _ (by positivity)]
  have kp : 0 < k := by
    by_contra! bad
    rw [show k=0 by omega,pow_zero,one_mul] at eq
    have := Nat.odd_iff.mp po
    omega
  have l := Nat.mul_le_mul_right v (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤k by omega))
  rw [pow_one] at l
  rw [ak,eqv]
  exact ⟨eq,vo,by omega⟩

-- Check odd exponents through 5999. The divisibility filter runs
-- before the iterated squarings. No external primality oracle is used.
set_option maxRecDepth 8192 in
lemma orbit_window_0 : ∀ t : Fin 50,
    let k := 5003+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma orbit_window_1 : ∀ t : Fin 50,
    let k := 5103+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma orbit_window_2 : ∀ t : Fin 50,
    let k := 5203+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma orbit_window_3 : ∀ t : Fin 50,
    let k := 5303+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma orbit_window_4 : ∀ t : Fin 50,
    let k := 5403+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma orbit_window_5 : ∀ t : Fin 50,
    let k := 5503+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma orbit_window_6 : ∀ t : Fin 50,
    let k := 5603+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma orbit_window_7 : ∀ t : Fin 50,
    let k := 5703+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma orbit_window_8 : ∀ t : Fin 50,
    let k := 5803+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma orbit_window_9 : ∀ t : Fin 49,
    let k := 5903+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

lemma orbit_bound {p : ℕ} (pl : 5003 ≤ p) (po : Odd p)
    (pd : p ∣ 2^p-2)
    (test : let N := 2^p-1
            let f := fun r : ℕ => (r*r)%N
            (f^[64])^[p/64] (f^[p%64] (p-1)) = ((p-1)^2)%N) :
    6001 ≤ p := by
  have par := Nat.odd_iff.mp po
  by_cases hi0 : p < 5103
  · have h := orbit_window_0 ⟨(p-5003)/2,by omega⟩
    simp only [show 5003+2*((p-5003)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi1 : p < 5203
  · have h := orbit_window_1 ⟨(p-5103)/2,by omega⟩
    simp only [show 5103+2*((p-5103)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi2 : p < 5303
  · have h := orbit_window_2 ⟨(p-5203)/2,by omega⟩
    simp only [show 5203+2*((p-5203)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi3 : p < 5403
  · have h := orbit_window_3 ⟨(p-5303)/2,by omega⟩
    simp only [show 5303+2*((p-5303)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi4 : p < 5503
  · have h := orbit_window_4 ⟨(p-5403)/2,by omega⟩
    simp only [show 5403+2*((p-5403)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi5 : p < 5603
  · have h := orbit_window_5 ⟨(p-5503)/2,by omega⟩
    simp only [show 5503+2*((p-5503)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi6 : p < 5703
  · have h := orbit_window_6 ⟨(p-5603)/2,by omega⟩
    simp only [show 5603+2*((p-5603)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi7 : p < 5803
  · have h := orbit_window_7 ⟨(p-5703)/2,by omega⟩
    simp only [show 5703+2*((p-5703)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi8 : p < 5903
  · have h := orbit_window_8 ⟨(p-5803)/2,by omega⟩
    simp only [show 5803+2*((p-5803)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi9 : p < 6001
  · have h := orbit_window_9 ⟨(p-5903)/2,by omega⟩
    simp only [show 5903+2*((p-5903)/2)=p by omega] at h
    exact (h pd test).elim
  exact Nat.le_of_not_lt hi9

lemma classify (one : H1) (mix : H2) (cycles : H3)
    {p : ℕ} (hp : p.Prime) (pl : 6001 ≤ p) (po : Odd p)
    (input : let M := 2^p-1
             let E := orderOf (((p-1:ℕ):ZMod M)^(2*p))
             1 < E ∧ Odd E ∧ 2*p*E ∣ M-1 ∧ 32*(p*E)^2 < M ∧
               ∃ l : ℕ, l.Prime ∧ l ≠ p ∧ l ∣ E ∧ (l^(E.factorization l))^4 < 3*M) :
    False := by
  let M := 2^p-1
  let a := (p-1).factorization 2
  let u := (p-1)/2^a
  let E := orderOf ((u:ZMod M)^(2*p))
  obtain ⟨pe,uo,us⟩ := canon_odd pl po
  change p-1=2^a*u at pe
  have op : orderOf (2:ZMod M)=p := two_eq hp
  have two : (2:ZMod M)^p=1 := by
    have h := pow_orderOf_eq_one (2:ZMod M)
    rwa [op] at h
  have equal : orderOf (((p-1:ℕ):ZMod M)^(2*p))=E := by
    unfold E
    rw [pe,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,←pow_mul,
      show a*(2*p)=p*(a*2) by ring,pow_mul,two,one_pow,one_mul]
  change 1 < orderOf (((p-1:ℕ):ZMod M)^(2*p)) ∧ _ at input
  rw [equal] at input
  obtain ⟨ep,eo,em,sm,piece⟩ := input
  have up : 1 < u := by
    have pos : 0 < u := Odd.pos uo
    by_contra! bad
    have eq : E=1 := by
      unfold E
      rw [show u=1 by omega,Nat.cast_one,one_pow,orderOf_one]
    omega
  have per (n : ℕ) : (u:ZMod M)^(2*p*n)=1 ↔ E ∣ n := by
    rw [pow_mul,←orderOf_dvd_iff_pow_eq_one]
  have mu : u^(2*p*E) ≡ 1 [MOD M] := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
    exact (per E).mpr (dvd_refl _)
  have big : 2 < M := by
    have h : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0<2) hp.two_le
    unfold M
    omega
  have ppow (ht : IsPrimePow M) : ∃ i : ℕ, (u:ZMod M)^E=2^i ∨ (u:ZMod M)^E= -(2^i) := by
    obtain ⟨t,f,ht,fp,tf⟩ := (isPrimePow_nat_iff M).mp ht
    have td := (dvd_pow_self t fp.ne').trans (dvd_of_eq tf)
    have sub := mu.of_dvd td
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at sub
    have full : u^(2^p-2) ≡ 1 [MOD 2^p-1] := by
      have eq : 2^p-2=M-1 := by unfold M;omega
      obtain ⟨k,hk⟩ := em
      rw [eq,hk,pow_mul]
      simpa only [one_pow] using mu.pow k
    obtain ⟨i,_,si⟩ := extend_sign hp po ht fp (dvd_of_eq tf) full
      (orderOf_dvd_iff_pow_eq_one.mpr sub)
    rw [tf,Nat.cast_pow] at si
    exact ⟨i,si⟩
  rcases period_alternatives hp po op per with first | ⟨second,even⟩ | ⟨last,none⟩
  · have b := high_signed pl op up uo us (by omega : 0 < E) ((first E).mpr (dvd_refl _))
    have par := Nat.odd_iff.mp eo
    exact one p hp pl eo em sm piece (by omega : 501 ≤ E) first
  · have b := high_signed pl op up uo us (by omega : 0 < 2*E) ((second (2*E)).mpr (dvd_refl _))
    have par := Nat.odd_iff.mp eo
    have miss : ¬∃ i : ℕ, (u:ZMod M)^E=2^i ∨ (u:ZMod M)^E= -(2^i) := by
      intro e
      have := Nat.le_of_dvd (by omega : 0 < E) ((second E).mp e)
      omega
    have notp := mt ppow miss
    have v2 : ((u^(p*E):ℕ):ZMod M)^2=1 := by
      rw [Nat.cast_pow,←pow_mul,show p*E*2=2*p*E by ring]
      exact (per E).mpr (dvd_refl _)
    have no : ¬(((u^(p*E):ℕ):ZMod M)=1 ∨ ((u^(p*E):ℕ):ZMod M)= -1) := by
      intro h
      apply miss
      apply (signed_criterion po two _).mpr
      rw [Nat.cast_pow,mul_comm p E,pow_mul] at h
      rw [←pow_mul,mul_comm E 2]
      exact ⟨(even E).mpr (dvd_refl _),h⟩
    obtain ⟨ga,gb⟩ := square_root_gap big v2 no
    have rel : (u^(p*E)%M)^2 ≡ 1 [MOD M] := by
      apply ((Nat.mod_modEq _ _).pow 2).trans
      rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_one,Nat.cast_pow]
      exact v2
    exact mix p hp pl eo em sm piece (by omega : 251 ≤ E) notp second even rel ga gb
  have notp : ¬IsPrimePow M := by
    intro prime
    have sq := ((signed_criterion po two _).mp (ppow prime)).1
    rw [←pow_mul,mul_comm E 2] at sq
    have low := Nat.le_of_dvd (by omega : 0 < E) ((last E).mp sq)
    exact (Nat.mul_lt_mul_of_pos_right hp.one_lt (by omega : 0 < E)).not_ge
      (by simpa using low)
  apply cycles p hp pl eo em sm piece ep notp last none
  apply block_inj op
  · rw [←pow_mul,show 2*E*p=2*p*E by ring]
    exact (per E).mpr (dvd_refl _)
  intro i j eq
  rw [←pow_mul,mul_assoc] at eq
  have dv := (last (E*i)).mp ⟨j,eq⟩
  rw [mul_comm p E] at dv
  exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < E) dv

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro one mix cycles p q hp pl hq _ql dq _qm M _e _R E h s z G W
    hh _he _sm em _er _rl _period _cap _order wp wo hs _X A B dw co ab al bl _shape sm
  have po := hp.odd_of_ne_two (by omega)
  have pp : 1 < p := hp.one_lt
  have mp : 1 < M := by
    have hi : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0<2) hp.two_le
    unfold M
    omega
  have ep : 0 < E := by
    have := Nat.pos_of_dvd_of_pos em (by omega : 0 < M-1)
    exact Nat.pos_of_mul_pos_left this
  have gt : 1 < E := by
    have := Nat.div_le_self E G
    change 1 < E/G at wp
    omega
  have eq : M-1=2^p-2 := by unfold M;omega
  have orig : (p-1)^(2*p*E) ≡ 1 [MOD 2^p-1] := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,pow_mul]
    exact pow_orderOf_eq_one _
  have de := em
  rw [eq] at de
  obtain ⟨_,_,eo,_,full,_⟩ := index_period pp ep de orig
  have pd := (dvd_mul_left p 2).trans ((dvd_mul_right _ E).trans de)
  have bound := orbit_bound pl po pd (orbit pp full)
  have zp : 1 < z := by
    unfold z
    rw [hs]
    exact Nat.one_lt_pow (by omega : h/2 ≠ 0) hq.one_lt
  have dz : 2*p ∣ z-1 := by
    have d := Nat.pow_sub_one_dvd_pow_sub_one q (one_dvd (h/s))
    rw [pow_one] at d
    exact dq.trans d
  exact classify one mix cycles hp bound po
    ⟨gt,eo,em,sm,primary_piece (A:=A) (B:=B) ep zp dz ⟨wp,wo,dw,co,ab,al,bl⟩⟩

end OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
