import OMAReductions.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H2_R1

-- Reduction oeis-a000043.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.R1 of step oeis-a000043.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1

open Finset
open OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1 (order_divisibility factors_one)

-- For a=p-1 and n=ord_M(a)/l, decompose M into coprime factors
-- C=gcd(M,a^n-1) and D=M/C. The full power q^e stays in C.
-- Every prime of D sees a^n of order l and is 1 modulo 2pl.
-- Separate a single prime from a product, allowing repeated factors.
-- In the latter case the extra factor must divide the remaining
-- cyclotomic quotient after the first prime is accounted for.

-- A single prime remains. Only its shortened cyclotomic sum is needed.
def H1 : Prop :=
  ∀ p q e l S r n k : ℕ, p.Prime → 4423 ≤ p → q.Prime → 139912 ≤ q →
    2 ≤ e → l.Prime → Odd l → l≠p → r.Prime →
    let a := p-1
    let Q := q^e
    let C := Q*S
    let M := 2^p-1
    2*p+1 ≤ S → 2*p ∣ S-1 → ¬ q ∣ S → ¬ l ∣ Q-1 →
    2*p*l ∣ C-1 → 2*p*l ∣ r-1 →
    M=C*r → C.Coprime r →
    e < n → l*n ∣ M-1 → a^n ≡ 1 [MOD C] →
    a^(q-1) ≡ 1 [MOD Q] → a^(S*r-1) ≡ 1 [MOD Q] →
    0 < k → k ∣ n → ¬ l*k ∣ n → l*k ∣ (r-1).gcd (C-1) →
    ¬ r ∣ (∑ i ∈ range l, (a^k)^i)

-- At least two prime factors with multiplicity. Account for the first copy of r.
def H2 : Prop :=
  ∀ p q e l S r W n k : ℕ, p.Prime → 4423 ≤ p → q.Prime → 139912 ≤ q →
    2 ≤ e → l.Prime → Odd l → l≠p → r.Prime →
    let a := p-1
    let Q := q^e
    let C := Q*S
    let M := 2^p-1
    2*p+1 ≤ S → 2*p ∣ S-1 → ¬ q ∣ S → ¬ l ∣ Q-1 →
    2*p*l ∣ C-1 → 2*p*l ∣ r-1 → 2*p*l ∣ W-1 → 1 < W →
    M=C*(r*W) → C.Coprime (r*W) →
    C*(2*p*l+1)^2 ≤ M → (∀ v : ℕ, v.Prime → v ∣ W → 2*p*l ∣ v-1) →
    e < n → l*n ∣ M-1 → a^n ≡ 1 [MOD C] →
    a^(q-1) ≡ 1 [MOD Q] → a^(S*(r*W)-1) ≡ 1 [MOD Q] →
    0 < k → k ∣ n → ¬ l*k ∣ n → l*k ∣ (r-1).gcd (C*W-1) →
    r ∣ (∑ i ∈ range l, (a^k)^i) →
    ¬ W ∣ (∑ i ∈ range l, (a^n)^i)/r

-- A prime-order power separates entire prime powers, even for nonsquarefree M.
lemma split_power {M l Z : ℕ} (mp : 1 < M) (hl : l.Prime)
    (nl : ¬ l ∣ M) (zp : 1 < Z) (test : Z^l ≡ 1 [MOD M]) (bad : ¬ Z ≡ 1 [MOD M]) :
    let C := M.gcd (Z-1)
    let D := M/C
    M=C*D ∧ 1<D ∧ C.Coprime D ∧ D ∣ ∑ i ∈ range l, Z^i ∧
      ∀ r : ℕ, r.Prime → r ∣ D → orderOf (Z:ZMod r)=l ∧ l ∣ r-1 := by
  intro C D
  have cm : C ∣ M := Nat.gcd_dvd_left _ _
  have cz : C ∣ Z-1 := Nat.gcd_dvd_right _ _
  have cp := Nat.pos_of_dvd_of_pos cm (by omega)
  have md : M=C*D := (Nat.mul_div_cancel' cm).symm
  have dp : 1 < D := by
    have pd := Nat.pos_of_mul_pos_left (by omega : 0 < C*D)
    by_contra! small
    rw [show D=1 by omega,mul_one] at md
    exact bad ((Nat.modEq_iff_dvd' zp.le).mpr (md ▸ cz : M ∣ Z-1)).symm
  let V := ∑ i ∈ range l, Z^i
  have prod : M ∣ (Z-1)*V := by
    have h := geom_sum_mul_add (Z-1) l
    rw [Nat.sub_add_cancel zp.le] at h
    have z := (Nat.modEq_iff_dvd' (Nat.one_le_pow l Z (by omega))).mp test.symm
    rw [←h,Nat.add_sub_cancel,mul_comm] at z
    exact z
  have dv : D ∣ V := by
    apply (Nat.coprime_div_gcd_div_gcd cp).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left cp
    rw [←mul_assoc,Nat.mul_div_cancel' cm,Nat.mul_div_cancel' cz]
    exact prod
  have distinct (r : ℕ) (hr : r.Prime) (rd : r ∣ D) : ¬ Z ≡ 1 [MOD r] := by
    intro x
    have h : V ≡ (∑ _i ∈ range l, (1:ℕ)) [MOD r] := by
      apply Nat.ModEq.sum
      intro i _
      simpa only [one_pow] using x.pow i
    simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one] at h
    have rl := (h.dvd_iff (dvd_refl r)).mp (rd.trans dv)
    have eq := (Nat.prime_dvd_prime_iff_eq hr hl).mp rl
    exact nl (eq ▸ rd.trans (show D ∣ M from ⟨C,by rw [md,mul_comm]⟩))
  have cop : C.Coprime D := by
    apply Nat.coprime_of_dvd
    intro r hr rc rd
    exact distinct r hr rd ((Nat.modEq_iff_dvd' zp.le).mpr (rc.trans cz)).symm
  refine ⟨md,dp,cop,dv,?_⟩
  intro r hr rd
  let _ : Fact r.Prime := ⟨hr⟩
  let _ : Fact l.Prime := ⟨hl⟩
  have rm := rd.trans (show D ∣ M from ⟨C,by rw [md,mul_comm]⟩)
  have eq := test.of_dvd rm
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_one,Nat.cast_pow] at eq
  have ne : (Z:ZMod r) ≠ 1 := by
    simpa only [←ZMod.natCast_eq_natCast_iff,Nat.cast_one] using distinct r hr rd
  have o := orderOf_eq_prime eq ne
  have hz : (Z:ZMod r) ≠ 0 := by
    intro z
    rw [z,zero_pow hl.ne_zero] at eq
    exact zero_ne_one eq
  exact ⟨o,o ▸ ZMod.orderOf_dvd_card_sub_one hz⟩

lemma ord_test (a n d : ℕ) :
    orderOf (a:ZMod n) ∣ d ↔ a^d ≡ 1 [MOD n] := by
  rw [orderOf_dvd_iff_pow_eq_one,←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]

lemma select_power {a M q Q t l : ℕ}
    (mp : 1<M) (tm : t ∣ M) (qm : Q ∣ M)
    (hl : l.Prime) (no : ¬ l ∣ q-1)
    (full : a^(M-1) ≡ 1 [MOD M]) (test : a^(q-1) ≡ 1 [MOD Q])
    (loss : l ∣ orderOf (a:ZMod t)) :
    ∃ n : ℕ, 0<n ∧ l*n ∣ M-1 ∧ a^n ≡ 1 [MOD Q] ∧
      (a^n)^l ≡ 1 [MOD M] ∧ ¬ a^n ≡ 1 [MOD M] := by
  let L := orderOf (a:ZMod M)
  have ld : L ∣ M-1 := (ord_test _ _ _).mpr full
  have lt : 0 < L := Nat.pos_of_dvd_of_pos ld (by omega)
  have identity : a^L ≡ 1 [MOD M] := (ord_test _ _ _).mp (dvd_refl _)
  have div := loss.trans ((ord_test a t L).mpr (identity.of_dvd tm))
  obtain ⟨n,hn⟩ := div
  have np := Nat.pos_of_mul_pos_left (by omega : 0 < l*n)
  have qd := (ord_test a Q L).mpr (identity.of_dvd qm)
  have cop := (hl.coprime_iff_not_dvd.mpr no).symm.of_dvd_left ((ord_test a Q _).mpr test)
  refine ⟨n,np,by rwa [←hn],(ord_test a Q n).mp (cop.dvd_of_dvd_mul_left (by rwa [←hn])),?_,?_⟩
  · rw [←pow_mul,mul_comm n,←hn]
    exact identity
  intro bad
  have le := Nat.le_of_dvd np ((ord_test a M n).mpr bad)
  have h := Nat.mul_lt_mul_of_pos_right hl.one_lt np
  change L ≤ n at le
  omega

lemma complementary_period {a M C D : ℕ} (hd : D.Prime) (fact : M=C*D) (cp : 1<C)
    (full : a^(M-1) ≡ 1 [MOD M]) : a^(C-1) ≡ 1 [MOD D] := by
  let _ : Fact D.Prime := ⟨hd⟩
  have dm : D ∣ M := ⟨C,by rw [fact,mul_comm]⟩
  have h := full.of_dvd dm
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at h
  have eq : M-1=(D-1)*C+(C-1) := by
    rw [fact,Nat.sub_mul,one_mul]
    have := Nat.le_mul_of_pos_left C hd.pos
    rw [mul_comm C D];omega
  have nz : (a:ZMod D)≠0 := by
    intro z
    have t := Nat.mul_lt_mul_of_pos_left hd.one_lt (by omega : 0<C)
    rw [z,zero_pow (by omega : M-1≠0)] at h
    exact zero_ne_one h
  rw [eq,pow_add,pow_mul,ZMod.pow_card_sub_one_eq_one nz,one_pow,one_mul] at h
  rwa [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]

-- At any prime in the second factor, shrink the cyclotomic test
-- from the global exponent n to a divisor k of n bounded on both sides.
lemma short_test {a r n l M U : ℕ} (hr : r.Prime) (hu : 1<U) (hl : l.Prime)
    (fact : M=U*r) (full : a^(M-1) ≡ 1 [MOD M])
    (ord : orderOf (((a^n:ℕ)):ZMod r)=l) :
    ∃ k : ℕ, 0 < k ∧ k ∣ n ∧ ¬ l*k ∣ n ∧ l*k ∣ (r-1).gcd (U-1) ∧
      r ∣ ∑ i ∈ range l, (a^k)^i := by
  let _ : Fact r.Prime := ⟨hr⟩
  have h := complementary_period hr fact hu full
  have E := (ord_test a r _).mpr h
  have pos := Nat.pos_of_dvd_of_pos E (by omega)
  have nz : (a:ZMod r)≠0 := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at h
    intro z
    rw [z,zero_pow (by omega : U-1≠0)] at h
    exact zero_ne_one h
  rw [Nat.cast_pow] at ord
  have d : l ∣ orderOf (a:ZMod r) := by
    rw [←ord,orderOf_dvd_iff_pow_eq_one,←pow_mul,mul_comm,pow_mul,pow_orderOf_eq_one,one_pow]
  obtain ⟨k,ek⟩ := d
  have kp := Nat.pos_of_mul_pos_left (by omega : 0 < l*k)
  have y := ZMod.orderOf_dvd_card_sub_one nz
  have test : orderOf (a:ZMod r) ∣ l*n := by
    rw [orderOf_dvd_iff_pow_eq_one,mul_comm,pow_mul,←ord,pow_orderOf_eq_one]
  have kn := Nat.dvd_of_mul_dvd_mul_left hl.pos (show l*k ∣ l*n by rwa [←ek])
  have nk : ¬ l*k ∣ n := by
    intro bad
    rw [←ek,orderOf_dvd_iff_pow_eq_one] at bad
    rw [bad,orderOf_one] at ord
    exact hl.ne_one ord.symm
  refine ⟨k,kp,kn,nk,by rw [←ek];exact Nat.dvd_gcd y E,?_⟩
  have ne : (a:ZMod r)^k ≠ 1 := by
    intro bad
    have le := Nat.le_of_dvd kp (orderOf_dvd_iff_pow_eq_one.mpr bad)
    have gg := Nat.mul_lt_mul_of_pos_right hl.one_lt kp
    omega
  have test2 : ((a:ZMod r)^k)^l=1 := by
    rw [←pow_mul,mul_comm,←ek,pow_orderOf_eq_one]
  rw [←ZMod.natCast_eq_zero_iff]
  push_cast
  apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
  rw [geom_sum_mul,test2,sub_self,zero_mul]

lemma reduce_exponent {a q e M U : ℕ} (qp : 1 < q) (up : 1 < U)
    (hm : M=q^e*U) (full : a^(M-1) ≡ 1 [MOD M])
    (test : a^(q-1) ≡ 1 [MOD q^e]) : a^(U-1) ≡ 1 [MOD q^e] := by
  have h := full.of_dvd (show q^e ∣ M from ⟨U,hm⟩)
  have eq : M-1=(q^e-1)*U+(U-1) := by
    rw [hm,Nat.sub_mul,one_mul]
    have := Nat.le_mul_of_pos_left U (pow_pos (by omega : 0<q) e)
    omega
  have d := Nat.pow_sub_one_dvd_pow_sub_one q (one_dvd e)
  rw [pow_one] at d
  have x := (ord_test a (q^e) (q^e-1)).mp (((ord_test a (q^e) _).mpr test).trans d)
  rw [eq,pow_add,pow_mul] at h
  have w := (x.pow U).mul_right (a^(U-1))
  rw [one_pow,one_mul] at w
  exact w.symm.trans h

lemma long_exponent {q a e n : ℕ} (ap : 1<a) (aq : a<q) (np : 0<n)
    (hit : a^n ≡ 1 [MOD q^e]) : e<n := by
  have hi := Nat.one_lt_pow np.ne' ap
  have dv := (Nat.modEq_iff_dvd' hi.le).mp hit.symm
  have lo := Nat.le_of_dvd (by omega : 0 < a^n-1) dv
  by_contra! bad
  have h := (Nat.pow_le_pow_left aq.le n).trans
    (Nat.pow_le_pow_right (by omega : 0 < q) bad)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro single many p q e t Y l hp pl hq ql el ht tq _yl _py ny M Q G _X
    fact full test hl ol lp lg _cube _sign _small _inv no _big _div _eq _base loss
  let a := p-1
  have ap : 1<a := by unfold a;omega
  have po := hp.odd_of_ne_two (by omega)
  have hi : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp.two_le
  have mp : 1<M := by unfold M;omega
  have qp : 1<Q := Nat.one_lt_pow (by omega : e≠0) hq.one_lt
  have tm : t ∣ M := ⟨_,fact⟩
  have mf : M=Q*(t*Y) := by rw [fact];ring
  have qm : Q ∣ M := ⟨_,mf⟩
  have qd := (dvd_pow_self q (by omega : e≠0)).trans qm
  have large := Nat.le_of_dvd (by omega : 0<q-1) (order_divisibility hp po hq qd).1
  have jl : ¬l ∣ Q-1 := by
    intro h
    apply no
    rw [ord_test]
    exact ((Nat.modEq_iff_dvd' qp.le).mpr h).symm
  have lq : ¬l ∣ q-1 := by
    have f := Nat.pow_sub_one_dvd_pow_sub_one q (one_dvd e)
    rw [pow_one] at f
    exact fun d => jl (d.trans f)
  have fm : M-1=2^p-2 := by unfold M;omega
  rw [←fm] at full
  have lm : l ∣ M-1 := by
    rw [fm]
    exact lg.trans ((Nat.div_dvd_of_dvd (Nat.dvd_gcd
      ((dvd_mul_right 2 p).trans (order_divisibility hp po ht tm).1)
      (show 2 ∣ 2^p-2 by have := dvd_pow_self 2 hp.ne_zero;omega))).trans (Nat.gcd_dvd_right _ _))
  have nl : ¬l ∣ M := fun h => hl.not_dvd_one (by
    have := Nat.dvd_sub h lm
    rwa [show M-(M-1)=1 by omega] at this)
  obtain ⟨n,np,hit,fix,powL,ne⟩ := select_power mp tm qm hl lq full test loss
  have height := long_exponent ap (by unfold a;omega : a<q) np fix
  let Z := a^n
  have zp : 1<Z := Nat.one_lt_pow np.ne' ap
  let C := M.gcd (Z-1)
  let D := M/C
  obtain ⟨md,dp,cop,ds,ords⟩ := split_power mp hl nl zp powL ne
  change M=C*D at md
  change 1<D at dp
  change D ∣ ∑ i ∈ range l, Z^i at ds
  have cz : C ∣ Z-1 := Nat.gcd_dvd_right _ _
  have cm : C ∣ M := Nat.gcd_dvd_left _ _
  have cp := Nat.pos_of_dvd_of_pos cm (by omega)
  have dm : D ∣ M := ⟨C,by rw [mul_comm];exact md⟩
  have ac : a^n ≡ 1 [MOD C] := ((Nat.modEq_iff_dvd' zp.le).mpr cz).symm
  have qc : Q ∣ C := Nat.dvd_gcd qm ((Nat.modEq_iff_dvd' zp.le).mp fix.symm)
  have chi := qp.trans_le (Nat.le_of_dvd cp qc)
  have cl : (2*p).Coprime l := by
    apply Nat.Coprime.symm
    apply hl.coprime_iff_not_dvd.mpr
    intro z
    rcases hl.dvd_mul.mp z with x|x
    · have h := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp x
      subst l
      exact ol.not_two_dvd_nat (dvd_refl _)
    exact lp ((Nat.prime_dvd_prime_iff_eq hl hp).mp x)
  have each (v : ℕ) (hv : v.Prime) (vd : v ∣ D) : 2*p*l ∣ v-1 :=
    cl.mul_dvd_of_dvd_of_dvd (order_divisibility hp po hv (vd.trans dm)).1 (ords v hv vd).2
  have all (W : ℕ) (wp : 1<W) (wd : W ∣ D) : 2*p*l ∣ W-1 := by
    apply (Nat.modEq_iff_dvd' wp.le).mp
    exact (factors_one (by omega) (fun v hv vw =>
      ((Nat.modEq_iff_dvd' hv.pos).mpr (each v hv (vw.trans wd))).symm)).symm
  have ld := all D dp (dvd_refl _)
  have cs : 2*p*l ∣ C-1 := by
    have lc := ((Nat.modEq_iff_dvd' dp.le).mpr ld).mul_left C
    rw [mul_one,←md] at lc
    have mm : 2*p ∣ M-1 := by
      apply (Nat.modEq_iff_dvd' mp.le).mp
      exact (factors_one (by omega) (fun v hv vm =>
        ((Nat.modEq_iff_dvd' hv.pos).mpr (order_divisibility hp po hv vm).1).symm)).symm
    exact (Nat.modEq_iff_dvd' chi.le).mp (((Nat.modEq_iff_dvd' mp.le).mpr
      (cl.mul_dvd_of_dvd_of_dvd mm lm)).trans lc.symm)
  obtain ⟨S,sc⟩ := qc
  have mm : M=Q*(S*D) := by rw [md,sc,mul_assoc]
  have sp : 1<S := by
    have y := Nat.pos_of_mul_pos_left (by omega : 0<Q*S)
    by_contra! small
    rw [show S=1 by omega,mul_one] at sc
    exact jl ((dvd_mul_left l (2*p)).trans (sc ▸ cs))
  have sm : S ∣ M := (dvd_mul_left S Q).trans (by rw [←sc];exact cm)
  have sd : 2*p ∣ S-1 := by
    apply (Nat.modEq_iff_dvd' sp.le).mp
    exact (factors_one (by omega) (fun v hv vm =>
      ((Nat.modEq_iff_dvd' hv.pos).mpr (order_divisibility hp po hv (vm.trans sm)).1).symm)).symm
  have slo := Nat.le_of_dvd (by omega : 0<S-1) sd
  have sn : ¬ q ∣ S := by
    intro bad
    have m : t*Y=S*D := Nat.eq_of_mul_eq_mul_left (by omega : 0<Q) (mf.symm.trans mm)
    have div := bad.trans (dvd_mul_right S D)
    rw [←m] at div
    exact tq ((Nat.prime_dvd_prime_iff_eq hq ht).mp ((hq.dvd_mul.mp div).resolve_right ny)).symm
  have mid := reduce_exponent hq.one_lt
    (sp.trans_le (Nat.le_mul_of_pos_right S (by omega : 0 < D))) mm full test
  have sC : 2*p*l ∣ Q*S-1 := by rw [←sc];exact cs
  have fixC : a^n ≡ 1 [MOD Q*S] := by rw [←sc];exact ac
  have cd : (Q*S).Coprime D := by rw [←sc];exact cop
  have base : M=Q*S*D := by rw [←sc];exact md
  by_cases prime : D.Prime
  · obtain ⟨k,kp,kn,nk,kg,kk⟩ := short_test prime chi hl md full (ords D prime (dvd_refl _)).1
    rw [sc] at kg
    exact single p q e l S D n k hp pl hq ql el hl ol lp prime (by omega) sd sn jl
      sC ld base cd height hit fixC test mid kp kn nk kg kk
  obtain ⟨r,hr,rd⟩ := Nat.exists_prime_and_dvd (by omega : D≠1)
  obtain ⟨W,rw'⟩ := rd
  have wp : 1<W := by
    have w := Nat.pos_of_mul_pos_left (by omega : 0 < r*W)
    by_contra! small
    rw [show W=1 by omega,mul_one] at rw'
    exact prime (rw'.symm ▸ hr)
  have wd : W ∣ D := ⟨r,by rw [mul_comm];exact rw'⟩
  have wd1 := all W wp wd
  have rd1 := each r hr ⟨W,rw'⟩
  have aux := fun v hv vw => each v hv (dvd_trans (show v ∣ W from vw) wd)
  have rr := Nat.le_of_dvd (by have := hr.one_lt;omega : 0<r-1) rd1
  have ww := Nat.le_of_dvd (by omega : 0<W-1) wd1
  have sz : Q*S*(2*p*l+1)^2 ≤ M := by
    rw [base,rw',pow_two]
    have rl : 2*p*l+1 ≤ r := by have := hr.one_lt;omega
    have wl : 2*p*l+1 ≤ W := by omega
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul rl wl)
  have mt : M=C*W*r := by rw [md,rw'];ring
  obtain ⟨k,kp,kn,nk,kg,kk⟩ := short_test hr
    (chi.trans_le (Nat.le_mul_of_pos_right C (by omega : 0<W))) hl mt full
    (ords r hr ⟨W,rw'⟩).1
  rw [sc] at kg
  rw [rw'] at ds base cd mid
  exact many p q e l S r W n k hp pl hq ql el hl ol lp hr (by omega) sd sn jl
    sC rd1 wd1 wp base cd sz aux height hit fixC test mid kp kn nk kg kk
    (Nat.dvd_div_of_mul_dvd ds)

end OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
