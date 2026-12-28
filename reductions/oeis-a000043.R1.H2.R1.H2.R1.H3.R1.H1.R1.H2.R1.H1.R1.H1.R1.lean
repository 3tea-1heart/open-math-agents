import OMAReductions.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1

-- Reduction oeis-a000043.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1 of step oeis-a000043.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1

open OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1 (canon_odd two_eq)
open OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1 (orbit)

-- Determine the sign from u and M. Every divisor 2kp+1 then gives a test
-- with denominator 2k+1. The first test excludes three residue classes
-- when u, 2u+1 and 4u+3 are all prime.
-- For the signed base v, put x=v^p. Its exact order is E. Squaring
-- (p-1)/2 times acts as an involution on the cycle of x. Project onto
-- the fixed and inverted parts using x^(T+1) and x^(T-1), respectively.
-- The orders multiply without overlap. The bounded checks extend the
-- squaring argument of PR #386336 and use the imported orbit lemma.

-- The half iterate fixes x. Only the minus side survives.
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7501 ≤ p →
    let M := 2^p-1
    let T := 2^((p-1)/2)
    let u := (p-1)/2^((p-1).factorization 2)
    let s := jacobiSym u M
    let v := (s:ZMod M)*u
    let x := v^p
    (∀ k : ℕ, 2*k*p+1 ∣ M → jacobiSym u (2*k+1) = s^k) →
    (p=2*u+1 → u.Prime → (2*p+1).Prime → u%7=3 ∨ u%7=5 ∨ u%7=6) →
    x^(T-1) = 1 →
    let a := orderOf (x^(T+1))
    a ∣ T-1 → (p*a ∣ T-1 ∨ p ∣ T+1) →
    501 ≤ a → 4*p*a < T → 2^p ≤ u^a+u+2 →
    (∃ i : ℕ, v^a = 2^i) →
    (∃ l : ℕ, l.Prime ∧ l ≠ p ∧ l ∣ a ∧ (l^(a.factorization l))^4 < 3*M) →
    False

-- The half iterate inverts x. Only the plus side survives.
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7501 ≤ p →
    let M := 2^p-1
    let T := 2^((p-1)/2)
    let u := (p-1)/2^((p-1).factorization 2)
    let s := jacobiSym u M
    let v := (s:ZMod M)*u
    let x := v^p
    (∀ k : ℕ, 2*k*p+1 ∣ M → jacobiSym u (2*k+1) = s^k) →
    (p=2*u+1 → u.Prime → (2*p+1).Prime → u%7=3 ∨ u%7=5 ∨ u%7=6) →
    x^(T+1) = 1 →
    let b := orderOf (x^(T-1))
    b ∣ T+1 → (p ∣ T-1 ∨ p*b ∣ T+1) →
    501 ≤ b → 4*p*b < T → 2^p ≤ u^b+u+2 →
    (∃ i : ℕ, v^b = 2^i) →
    (∃ l : ℕ, l.Prime ∧ l ≠ p ∧ l ∣ b ∧ (l^(b.factorization l))^4 < 3*M) →
    False

-- Two nontrivial coprime orders, on opposite sides of T.
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 7501 ≤ p →
    let M := 2^p-1
    let T := 2^((p-1)/2)
    let u := (p-1)/2^((p-1).factorization 2)
    let s := jacobiSym u M
    let v := (s:ZMod M)*u
    let x := v^p
    (∀ k : ℕ, 2*k*p+1 ∣ M → jacobiSym u (2*k+1) = s^k) →
    (p=2*u+1 → u.Prime → (2*p+1).Prime → u%7=3 ∨ u%7=5 ∨ u%7=6) →
    let a := orderOf (x^(T+1))
    let b := orderOf (x^(T-1))
    1 < a → 1 < b → a.Coprime b → a ∣ T-1 → b ∣ T+1 →
    (p*a ∣ T-1 ∨ p*b ∣ T+1) →
    501 ≤ (a*b) → 4*p*(a*b) < T → 2^p ≤ u^(a*b)+u+2 →
    (∃ i : ℕ, v^(a*b) = 2^i) →
    (∃ l : ℕ, l.Prime ∧ l ≠ p ∧ l ∣ (a*b) ∧ (l^((a*b).factorization l))^4 < 3*M) →
    False

lemma symbol_eq {m : ℕ} {a b : ℤ} (h : (a:ZMod m)=(b:ZMod m)) :
    jacobiSym a m = jacobiSym b m := by
  have eq : a % (m:ℤ) = b % (m:ℤ) := (ZMod.intCast_eq_intCast_iff a b m).mp h
  rw [jacobiSym.mod_left a m,eq,←jacobiSym.mod_left b m]

lemma symm_odd_pow {u : ℤ} {m E : ℕ} (mo : Odd m) (eo : Odd E) (target : jacobiSym u m ^ E = 1 ∨ jacobiSym u m ^ E = -1) :
    jacobiSym u m ^ E = jacobiSym u m := by
  have g : u.gcd ↑m = 1 := by
    by_contra ne
    have h := jacobiSym.eq_zero_iff.mpr ⟨mo.pos.ne',ne⟩
    rw [h,zero_pow eo.pos.ne'] at target
    omega
  rcases jacobiSym.eq_one_or_neg_one g with e|e
  · rw [e,one_pow]
  rw [e,eo.neg_one_pow]

lemma symbol_two {p m : ℕ} (po : Odd p) (mo : Odd m)
    (two : (2:ZMod m)^p=1) : jacobiSym 2 m = 1 := by
  have h := symbol_eq (m:=m) (a:=2^p) (b:=1) (by push_cast;exact two)
  rw [jacobiSym.pow_left,jacobiSym.one_left] at h
  rw [symm_odd_pow mo po (Or.inl h)] at h
  exact h

lemma minus_symbol {b p : ℕ} (po : Odd p) :
    jacobiSym (-1) (2*b*p+1) = (-1:ℤ)^b := by
  have mo : Odd (2*b*p+1) := ⟨b*p,by ring⟩
  rw [jacobiSym.at_neg_one mo]
  have eq : ((2*b*p+1:ℕ):ZMod 4) = ↑((2*b*p+1)%4) := by simp
  rw [eq]
  rcases Nat.even_or_odd b with h|h
  · rw [h.neg_one_pow,show (2*b*p+1)%4=1 by obtain ⟨k,h⟩:=h;rw [h];ring_nf;omega]
    decide
  · rw [h.neg_one_pow,show (2*b*p+1)%4=3 by
          obtain ⟨k,h⟩:=h;obtain ⟨l,e⟩:=po;rw [h,e];ring_nf;omega]
    decide

-- Since 2u divides p-1 the two odd denominators agree modulo 4u.
lemma short_symbol {p u b : ℕ} (hu : 2*u ∣ p-1) (pp : 1 ≤ p) :
    jacobiSym u (2*b*p+1) = jacobiSym u (2*b+1) := by
  have mo : Odd (2*b*p+1) := ⟨b*p,by ring⟩
  have bo : Odd (2*b+1) := ⟨b,rfl⟩
  rw [jacobiSym.mod_right _ mo,jacobiSym.mod_right _ bo,Int.natAbs_natCast]
  suffices 2*b+1 ≡ 2*b*p+1 [MOD 4*u] by rw [show (2*b+1)%(4*u)=(2*b*p+1)%(4*u) from this]
  obtain ⟨k,h⟩ := hu
  rw [show p=2*u*k+1 by omega]
  rw [show 2*b*(2*u*k+1)+1=2*b+1+b*k*(4*u) by ring]
  apply (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
  rw [Nat.add_sub_cancel_left]
  exact dvd_mul_left _ _

lemma local_signature {p m u E i : ℕ} {s : ℤ}
    (po : Odd p) (mo : Odd m) (eo : Odd E) (sg : s=1 ∨ s= -1)
    (two : (2:ZMod m)^p=1)
    (eq : (u:ZMod m)^E = s * 2^i) :
    jacobiSym u m = jacobiSym s m := by
  have h := symbol_eq (m:=m) (a:=(u:ℤ)^E) (b:=s*2^i) (by push_cast;exact eq)
  rw [jacobiSym.pow_left,jacobiSym.mul_left,jacobiSym.pow_left,symbol_two po mo two,
      one_pow,mul_one] at h
  have one : jacobiSym s m = 1 ∨ jacobiSym s m = -1 := by
    rcases sg with e|e
    · rw [e,jacobiSym.one_left]
      exact Or.inl rfl
    rw [e]
    exact jacobiSym.eq_one_or_neg_one (by simp)
  have val : jacobiSym u m ^ E = 1 ∨ jacobiSym u m ^ E = -1 := by rwa [h]
  rwa [symm_odd_pow mo eo val] at h

-- The Jacobi symbol of two is one on every odd divisor here. The
-- character of minus one on 2bp+1 is determined by the parity of b.
lemma factor_sign {p M u E : ℕ} (po : Odd p) (pp : 3 ≤ p) (mo : M%4=3)
    (hu : 2*u ∣ p-1) (eo : Odd E)
    (two : (2:ZMod M)^p=1)
    (srel : ∃ i : ℕ, (u:ZMod M)^E=2^i ∨ (u:ZMod M)^E= -(2^i)) :
    let s := jacobiSym u M
    (s=1 ∨ s= -1) ∧
    (∃ i : ℕ, ((s:ZMod M)*u)^E=2^i) ∧
    (∀ b : ℕ, 2*b*p+1 ∣ M → jacobiSym u (2*b+1) = s^b) := by
  obtain ⟨i,ei⟩ := srel
  obtain ⟨s,sg,h⟩ : ∃ s : ℤ, (s=1 ∨ s= -1) ∧ (u:ZMod M)^E = s*2^i := by
    rcases ei with k|k
    · exact ⟨1,Or.inl rfl,by rw [k,Int.cast_one,one_mul]⟩
    exact ⟨-1,Or.inr rfl,by rw [k,Int.cast_neg,Int.cast_one,neg_one_mul]⟩
  have oddM : Odd M := Nat.odd_iff.mpr (by omega)
  have spec := local_signature po oddM eo sg two h
  have val : jacobiSym u M=s := by
    rw [spec]
    rcases sg with t|t
    · rw [t,jacobiSym.one_left]
    rw [t,jacobiSym.at_neg_one oddM,
        show (M:ZMod 4)=3 by rw [show (M:ZMod 4)=↑(M%4) by simp,mo];rfl]
    decide
  dsimp only
  rw [val]
  refine ⟨sg,⟨i,?_⟩,?_⟩
  · rw [mul_pow,h,←mul_assoc]
    rcases sg with t|t
    · rw [t,Int.cast_one,one_pow,one_mul,one_mul]
    rw [t,Int.cast_neg,Int.cast_one,eo.neg_one_pow,neg_mul_neg,one_mul,one_mul]
  intro b dv
  have mb : Odd (2*b*p+1) := ⟨b*p,by ring⟩
  have cast := ZMod.castHom dv (ZMod (2*b*p+1))
  have ht := congrArg cast two
  have he := congrArg cast h
  simp only [map_pow,map_ofNat,map_one,map_mul,map_intCast,map_natCast] at ht he
  rw [←short_symbol hu (by omega),local_signature po mb eo sg ht he]
  rcases sg with t|t
  · rw [t,jacobiSym.one_left,one_pow]
  rw [t,minus_symbol po]

-- For p = 2u+1 with u prime, M and 7 have identical symbols against u.
lemma seven_symbol {u M : ℕ} (up : u.Prime) (ul : 3 ≤ u) (mo : M%4=3)
    (eq : M=2^(2*u+1)-1) : jacobiSym u M = jacobiSym u 7 := by
  have uo := up.odd_of_ne_two (by omega)
  have two : u.Coprime 2 := (Nat.coprime_two_left.mpr uo).symm
  have pow : 2^(u-1) ≡ 1 [MOD u] := by
    simpa only [Nat.totient_prime up] using Nat.ModEq.pow_totient two.symm
  have M7 : M ≡ 7 [MOD u] := by
    have h := (pow.pow 2).mul_right 8
    rw [one_pow,one_mul,←pow_mul,show (8:ℕ)=2^3 by decide,←pow_add,
      show (u-1)*2+3=2*u+1 by omega] at h
    apply Nat.ModEq.add_right_cancel' 1
    rw [eq,Nat.sub_add_cancel (show 1 ≤ 2^(2*u+1) from Nat.one_le_pow _ _ (by decide))]
    exact h
  have k : jacobiSym M u = jacobiSym 7 u := by
    apply symbol_eq
    push_cast
    exact (ZMod.natCast_eq_natCast_iff M 7 u).mpr M7
  have un := Nat.odd_iff.mp uo
  rcases show u%4=1 ∨ u%4=3 by omega with h|h
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four h (Nat.odd_iff.mpr (by omega : M%2=1)),
        jacobiSym.quadratic_reciprocity_one_mod_four h (by decide : Odd 7),k]
    rfl
  rw [jacobiSym.quadratic_reciprocity_three_mod_four h mo,
      jacobiSym.quadratic_reciprocity_three_mod_four h (by decide : 7%4=3),k]
  rfl

lemma safe_sieve {p M u : ℕ} (hp : p.Prime) (pl : 6001 ≤ p)
    (mo : M%4=3) (eq : M=2^p-1)
    (law : ∀ b : ℕ, 2*b*p+1 ∣ M → jacobiSym u (2*b+1) = jacobiSym u M ^ b)
    (big : p=2*u+1) (prime : u.Prime) (qprime : (2*p+1).Prime) :
    u%7=3 ∨ u%7=5 ∨ u%7=6 := by
  let q := 2*p+1
  let _ : Fact q.Prime := ⟨qprime⟩
  have qo : q%8=7 := by
    have po := Nat.odd_iff.mp (prime.odd_of_ne_two (by omega))
    unfold q
    omega
  have ql : 2 < q := by unfold q;omega
  have nz : (2:ZMod q) ≠ 0 := by
    intro h
    have dv : q ∣ 2 := by simpa using (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    exact ql.not_ge (Nat.le_of_dvd (by decide) dv)
  have root := (ZMod.exists_sq_eq_two_iff ql.ne').mpr (Or.inr qo)
  have pw := (ZMod.euler_criterion q nz).mp root
  rw [show q/2=p by unfold q;omega] at pw
  have div : 2*p+1 ∣ M := by
    rw [eq,←Nat.modEq_iff_dvd' (Nat.one_le_pow p 2 (by decide))]
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
    exact pw.symm
  have k := law 1 (by simpa using div)
  rw [pow_one,seven_symbol prime (by omega) mo (by rw [←big,eq])] at k
  have u3 : u%3=2 := by
    have a : ¬3 ∣ u := fun d => (by have := (prime.dvd_iff_eq (by decide : 3≠1)).mp d;omega)
    have b : ¬3 ∣ p := fun d => (by have := (hp.dvd_iff_eq (by decide : 3≠1)).mp d;omega)
    omega
  have sm (n : ℕ) : jacobiSym u n = jacobiSym (u%n:ℕ) n := by
    rw [jacobiSym.mod_left u n]
    simp [Int.natCast_emod]
  change jacobiSym u 3=jacobiSym u 7 at k
  rw [sm 3,sm 7,u3] at k
  have t : ∀ r : Fin 7, jacobiSym (2:ℕ) 3=jacobiSym (r.val:ℕ) 7 →
      r.val=3 ∨ r.val=5 ∨ r.val=6 := by
    intro r
    fin_cases r <;> norm_num
  exact t ⟨u%7,by omega⟩ k

-- For an odd exponent the even part of u^E + 1 is already in u + 1.
lemma two_descent {u E j : ℕ} (uo : Odd u) (eo : Odd E) (dv : 2^j ∣ u^E+1) :
    2^j ∣ u+1 := by
  have rel : 1 ≡ u^2 [MOD 2*(u+1)] := by
    obtain ⟨w,ew⟩ := uo
    rw [ew,show (2*w+1)^2=1+2*(2*w+1+1)*w by ring]
    apply (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
    rw [Nat.add_sub_cancel_left]
    exact dvd_mul_right _ _
  have step : u ≡ u^E [MOD 2*(u+1)] := by
    obtain ⟨z,ez⟩ := eo
    rw [ez,pow_succ,pow_mul]
    simpa only [one_pow,one_mul] using (rel.pow z).mul_right u
  have lo : u ≤ u^E := by
    have ht := Nat.pow_le_pow_right uo.pos (show 1 ≤ E from eo.pos)
    simpa using ht
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' lo).mp step
  have f : u^E+1=(u+1)*(2*k+1) := by
    have h := Nat.sub_add_cancel lo
    rw [hk] at h
    rw [←h]
    ring
  rw [f] at dv
  have odd : Odd (2*k+1) := ⟨k,rfl⟩
  exact ((Nat.coprime_two_left.mpr odd).pow_left j).dvd_of_dvd_mul_right dv

lemma first_height {p u E : ℕ} (pp : 3 ≤ p) (uo : Odd u) (up : 1 < u) (eo : Odd E)
    (ord : orderOf (2:ZMod (2^p-1))=p)
    (h : ∃ i : ℕ, (u:ZMod (2^p-1))^E=2^i ∨ (u:ZMod (2^p-1))^E= -(2^i)) :
    2^p ≤ u^E+u+2 := by
  by_contra! small
  obtain ⟨i,hi⟩ := h
  let j := i%p
  have jl : j < p := Nat.mod_lt i (by omega)
  have pw : (2:ZMod (2^p-1))^j=2^i := by
    have h := pow_mod_orderOf (2:ZMod (2^p-1)) i
    rwa [ord] at h
  rw [←pw] at hi
  have jb : 2^j < 2^p-1 := by
    have lo : 2^j ≤ 2^(p-1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hi : 4 ≤ 2^(p-1) := Nat.pow_le_pow_right (by decide : 0<2) (show 2 ≤ p-1 by omega)
    rw [show 2^p=2^(p-1)*2 by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p)]]
    omega
  rcases hi with h|h
  · have e : u^E ≡ 2^j [MOD 2^p-1] := by
      rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,h]
    have eq := e.eq_of_lt_of_lt (by omega) jb
    have n : j ≠ 0 := by
      intro z
      rw [z,pow_zero] at eq
      exact (Nat.one_lt_pow eo.pos.ne' up).ne' eq
    exact (show Odd (u^E) from uo.pow).not_two_dvd_nat (eq.symm ▸ dvd_pow_self 2 n)
  have dv : 2^p-1 ∣ u^E+2^j := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,h,neg_add_cancel]
  have eq : u^E+2^j=2^p-1 := by
    obtain ⟨k,hk⟩ := dv
    have one : k=1 := by
      have z : 0 < 2^j := by positivity
      by_contra! bad
      rcases show k=0 ∨ 2 ≤ k by omega with h|h
      · rw [h,mul_zero] at hk;omega
      have le := Nat.mul_le_mul_left (2^p-1) h
      omega
    rwa [one,mul_one] at hk
  have d : 2^j ∣ u^E+1 := by
    have dv := Nat.dvd_sub (pow_dvd_pow 2 jl.le) (dvd_refl (2^j))
    rwa [show 2^p-2^j=u^E+1 by omega] at dv
  have b := Nat.le_of_dvd (by omega : 0 < u+1) (two_descent uo eo d)
  omega

lemma halves {p E : ℕ} (pl : 6001 ≤ p) (po : Odd p)
    (em : 2*p*E ∣ (2^p-1)-1) (sm : 32*(p*E)^2 < 2^p-1) :
    let T := 2^((p-1)/2)
    4*p*E < T ∧ (T-1).Coprime (T+1) ∧ p*E ∣ (T-1)*(T+1) ∧
      (2^p-1)%4=3 := by
  intro T
  have par := Nat.odd_iff.mp po
  have ev : 2 ∣ T := dvd_pow_self 2 (by omega : (p-1)/2 ≠ 0)
  have tp : 0 < T := by unfold T;positivity
  have id : 2^p=2*T^2 := by
    unfold T
    rw [←pow_mul,←pow_succ',show (p-1)/2*2+1=p by omega]
  have tp2 : 1 ≤ T^2 := Nat.one_le_pow _ _ tp
  have size : 4*p*E < T := by
    by_contra! le
    have bd := Nat.pow_le_pow_left le 2
    rw [id] at sm
    rw [show (4*p*E)^2=16*(p*E)^2 by ring] at bd
    omega
  have cop : (T-1).Coprime (T+1) := by
    have t : (T-1).Coprime 2 := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))).symm
    rwa [show T+1=2+(T-1) by omega,Nat.coprime_add_self_right]
  have eq : (2^p-1)-1=2*((T-1)*(T+1)) := by
    have fr : (T-1)*(T+1)+1=T^2 := by
      have h := congrArg (fun x : ℕ => x*(T+1)) (Nat.sub_add_cancel tp)
      simp only [add_mul] at h
      nlinarith
    omega
  rw [eq,mul_assoc] at em
  have mod : (2^p-1)%4=3 := by
    have four : 4 ∣ 2^p := pow_dvd_pow 2 (show 2 ≤ p by omega)
    omega
  exact ⟨size,cop,Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) em,mod⟩

-- The two orders are exactly gcd(E,A) and gcd(E,B).
lemma projected {M E A B : ℕ} {x : ZMod M}
    (ep : 0 < E) (co : A.Coprime B) (ap : 0 < A) (bp : 0 < B)
    (dv : E ∣ A*B) (ord : orderOf x = E) :
    let a := orderOf (x^B)
    let b := orderOf (x^A)
    a*b=E ∧ a ∣ A ∧ b ∣ B ∧ a.Coprime b := by
  intro a b
  have prod : E.gcd A * E.gcd B = E := by
    rw [←co.gcd_mul,Nat.gcd_eq_left dv]
  have l : 0 < E.gcd A := Nat.gcd_pos_of_pos_left _ ep
  have r : 0 < E.gcd B := Nat.gcd_pos_of_pos_left _ ep
  have ax : a = E.gcd A := by
    unfold a
    rw [orderOf_pow' _ bp.ne',ord]
    exact (congrArg (fun n => n / E.gcd B) prod.symm).trans (Nat.mul_div_cancel _ r)
  have bx : b = E.gcd B := by
    unfold b
    rw [orderOf_pow' _ ap.ne',ord]
    exact (congrArg (fun n => n / E.gcd A) prod.symm).trans (Nat.mul_div_cancel_left _ l)
  rw [ax,bx]
  exact ⟨prod,Nat.gcd_dvd_right _ _,Nat.gcd_dvd_right _ _,
         Nat.Coprime.of_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _) co⟩

-- Allocate the extra copy of p on its own side, including when p divides E.
lemma keep_p {p a b A B : ℕ} (hp : p.Prime) (co : A.Coprime B) (al : a ∣ A) (br : b ∣ B)
    (sz : p*(a*b) ∣ A*B) : p*a ∣ A ∨ p*b ∣ B := by
  have div := (dvd_mul_right p (a*b)).trans sz
  rcases hp.dvd_mul.mp div with d|d
  · have h : p*a ∣ A*B := by
      rw [←mul_assoc] at sz
      exact (dvd_mul_right _ b).trans sz
    exact Or.inl (((co.coprime_dvd_left d).mul_left (co.coprime_dvd_left al)).dvd_of_dvd_mul_right h)
  have h : p*b ∣ A*B := by
    rw [mul_comm a b,←mul_assoc] at sz
    exact (dvd_mul_right _ a).trans sz
  exact Or.inr (((co.symm.coprime_dvd_left d).mul_left (co.symm.coprime_dvd_left br)).dvd_of_dvd_mul_left h)

lemma signed_order {M E u p : ℕ} {s : ℤ}
    (sg : s=1 ∨ s= -1) (two : (2:ZMod M)^p=1)
    (ret : ∃ i : ℕ, ((s:ZMod M)*u)^E=2^i)
    (ord : orderOf ((u:ZMod M)^(2*p))=E) :
    orderOf (((s:ZMod M)*u)^p) = E := by
  obtain ⟨i,h⟩ := ret
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    rw [←pow_mul,mul_comm p E,pow_mul,h,←pow_mul,mul_comm i p,pow_mul,two,one_pow]
  have eq : (((s:ZMod M)*u)^p)^2=(u:ZMod M)^(2*p) := by
    rw [←pow_mul,mul_comm p 2,pow_mul,mul_pow]
    have hsq : (s:ZMod M)^2=1 := by
      rcases sg with t|t <;> rw [t] <;> norm_num
    rw [hsq,one_mul,pow_mul]
  rw [←ord,←eq]
  apply orderOf_dvd_of_pow_eq_one
  rw [←pow_mul,mul_comm 2,pow_mul,pow_orderOf_eq_one,one_pow]

-- Eliminate odd exponents through 7499 using necessary congruences.
-- Filter by divisibility first, then evaluate the modular squarings.
set_option maxRecDepth 8192 in
lemma binary_window_0 : ∀ t : Fin 50,
    let k := 6001+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma binary_window_1 : ∀ t : Fin 50,
    let k := 6101+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma binary_window_2 : ∀ t : Fin 50,
    let k := 6201+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma binary_window_3 : ∀ t : Fin 50,
    let k := 6301+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma binary_window_4 : ∀ t : Fin 50,
    let k := 6401+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma binary_window_5 : ∀ t : Fin 50,
    let k := 6501+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma binary_window_6 : ∀ t : Fin 50,
    let k := 6601+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma binary_window_7 : ∀ t : Fin 50,
    let k := 6701+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma binary_window_8 : ∀ t : Fin 50,
    let k := 6801+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma binary_window_9 : ∀ t : Fin 50,
    let k := 6901+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma binary_window_10 : ∀ t : Fin 50,
    let k := 7001+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma binary_window_11 : ∀ t : Fin 50,
    let k := 7101+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma binary_window_12 : ∀ t : Fin 50,
    let k := 7201+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma binary_window_13 : ∀ t : Fin 50,
    let k := 7301+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma binary_window_14 : ∀ t : Fin 50,
    let k := 7401+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

lemma binary_bound {p : ℕ} (pl : 6001 ≤ p) (po : Odd p)
    (pd : p ∣ 2^p-2)
    (test : let N := 2^p-1
            let f := fun r : ℕ => (r*r)%N
            (f^[64])^[p/64] (f^[p%64] (p-1)) = ((p-1)^2)%N) :
    7501 ≤ p := by
  have par := Nat.odd_iff.mp po
  by_cases hi0 : p < 6101
  · have h := binary_window_0 ⟨(p-6001)/2,by omega⟩
    simp only [show 6001+2*((p-6001)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi1 : p < 6201
  · have h := binary_window_1 ⟨(p-6101)/2,by omega⟩
    simp only [show 6101+2*((p-6101)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi2 : p < 6301
  · have h := binary_window_2 ⟨(p-6201)/2,by omega⟩
    simp only [show 6201+2*((p-6201)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi3 : p < 6401
  · have h := binary_window_3 ⟨(p-6301)/2,by omega⟩
    simp only [show 6301+2*((p-6301)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi4 : p < 6501
  · have h := binary_window_4 ⟨(p-6401)/2,by omega⟩
    simp only [show 6401+2*((p-6401)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi5 : p < 6601
  · have h := binary_window_5 ⟨(p-6501)/2,by omega⟩
    simp only [show 6501+2*((p-6501)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi6 : p < 6701
  · have h := binary_window_6 ⟨(p-6601)/2,by omega⟩
    simp only [show 6601+2*((p-6601)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi7 : p < 6801
  · have h := binary_window_7 ⟨(p-6701)/2,by omega⟩
    simp only [show 6701+2*((p-6701)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi8 : p < 6901
  · have h := binary_window_8 ⟨(p-6801)/2,by omega⟩
    simp only [show 6801+2*((p-6801)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi9 : p < 7001
  · have h := binary_window_9 ⟨(p-6901)/2,by omega⟩
    simp only [show 6901+2*((p-6901)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi10 : p < 7101
  · have h := binary_window_10 ⟨(p-7001)/2,by omega⟩
    simp only [show 7001+2*((p-7001)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi11 : p < 7201
  · have h := binary_window_11 ⟨(p-7101)/2,by omega⟩
    simp only [show 7101+2*((p-7101)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi12 : p < 7301
  · have h := binary_window_12 ⟨(p-7201)/2,by omega⟩
    simp only [show 7201+2*((p-7201)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi13 : p < 7401
  · have h := binary_window_13 ⟨(p-7301)/2,by omega⟩
    simp only [show 7301+2*((p-7301)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi14 : p < 7501
  · have h := binary_window_14 ⟨(p-7401)/2,by omega⟩
    simp only [show 7401+2*((p-7401)/2)=p by omega] at h
    exact (h pd test).elim
  exact Nat.le_of_not_lt hi14

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro left right both p hp pl M u E eo em sm piece ep first
  let T := 2^((p-1)/2)
  let s := jacobiSym u M
  let v := (s:ZMod M)*u
  let x := v^p
  let a := orderOf (x^(T+1))
  let b := orderOf (x^(T-1))
  have po := hp.odd_of_ne_two (by omega)
  obtain ⟨eq,uo,us⟩ := canon_odd pl po
  change p-1=2^((p-1).factorization 2)*u at eq
  have up : 1 < u := by
    by_contra! le
    have pos := uo.pos
    have k : E=1 := by
      unfold E
      rw [show u=1 by change 0<u at pos;omega,Nat.cast_one,one_pow,orderOf_one]
    omega
  have hu : 2*u ∣ p-1 := by
    have dp : 2 ∣ p-1 := by have := Nat.odd_iff.mp po;omega
    rw [eq] at dp
    have pw := Nat.prime_two.dvd_mul.mp dp
    exact (mul_dvd_mul (pw.resolve_right uo.not_two_dvd_nat) (dvd_refl u)).trans (dvd_of_eq eq.symm)
  have ord : orderOf (2:ZMod M)=p := two_eq hp
  have two : (2:ZMod M)^p=1 := by
    have h := pow_orderOf_eq_one (2:ZMod M)
    rwa [ord] at h
  have full : (p-1)^(2^p-2) ≡ 1 [MOD M] := by
    have e : (((p-1:ℕ):ZMod M))^(2*p*E) = 1 := by
      rw [pow_mul,eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,←pow_mul,
          show (p-1).factorization 2*(2*p)=p*((p-1).factorization 2*2) by ring,
          pow_mul,two,one_pow,one_mul]
      exact pow_orderOf_eq_one _
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
    have de : 2*p*E ∣ 2^p-2 := by rw [show 2^p-2=M-1 by unfold M;omega];exact em
    obtain ⟨k,hk⟩ := de
    rw [hk,pow_mul,e,one_pow]
  have pd : p ∣ 2^p-2 := by
    rw [show 2^p-2=M-1 by unfold M;omega]
    exact (dvd_mul_left p 2).trans ((dvd_mul_right _ E).trans em)
  have high := binary_bound pl po pd (orbit hp.one_lt full)
  obtain ⟨size,co,twice,mo⟩ := halves pl po em sm
  change 4*p*E < T at size
  have tp : 1 < T := by
    have h := Nat.mul_pos (show 0 < 4*p by omega) (show 0 < E by omega)
    omega
  have signed := (first E).mpr (dvd_refl E)
  have height := first_height (by omega : 3 ≤ p) uo up eo ord signed
  obtain ⟨sg,ret,law⟩ := factor_sign po (by omega) mo hu eo two signed
  have safe := safe_sieve hp pl mo rfl law
  have ox : orderOf x=E := signed_order sg two ret rfl
  have ed := (dvd_mul_left E p).trans twice
  obtain ⟨prod,al,br,cop⟩ := projected (by omega : 0 < E) co
    (by change 0 < T-1;omega) (by omega) ed ox
  change a*b=E at prod
  change a ∣ T-1 at al
  change b ∣ T+1 at br
  change Nat.Coprime a b at cop
  have extra := keep_p hp co al br (by rw [prod];exact twice)
  by_cases rb : b=1
  · have aa : a=E := by simpa only [rb,mul_one] using prod
    rw [rb,mul_one] at extra
    have fixed : x^(T-1) = 1 := orderOf_eq_one_iff.mp rb
    rw [←aa] at ep size height ret piece
    exact left p hp high law safe fixed al extra ep size height ret piece
  by_cases la : a=1
  · have bb : b=E := by simpa only [la,one_mul] using prod
    rw [la,mul_one] at extra
    have inverse : x^(T+1) = 1 := orderOf_eq_one_iff.mp la
    rw [←bb] at ep size height ret piece
    exact right p hp high law safe inverse br extra ep size height ret piece
  have ap : 1 < a := by by_contra! h;rw [show a=0 by omega,zero_mul] at prod;omega
  have bp : 1 < b := by by_contra! h;rw [show b=0 by omega,mul_zero] at prod;omega
  rw [←prod] at ep size height ret piece
  exact both p hp high law safe ap bp cop al br extra ep size height ret piece

end OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
