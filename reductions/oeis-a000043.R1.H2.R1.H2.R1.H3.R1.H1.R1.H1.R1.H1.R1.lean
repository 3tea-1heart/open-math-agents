import OMAReductions.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1

-- Reduction oeis-a000043.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1 of step oeis-a000043.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

open Finset
open OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1 (two_generator order_divisibility double_fermat extend_sign)
open OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1 (hex_witness)
open OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1 (strip_two compact_cap)

-- Write u for the odd part of p-1. Gather the full prime powers of M
-- by the exponent at which u² equals a power of two. The product is
-- exact, so the bound on a whole group forces at least 39 groups.
-- We reuse the order, lifting and size lemmas from the three ancestors.
-- A repeated prime would then pass one of two paired tests. Fold its
-- signed exponent j about p/2, leaving exponents a and b with 2a+b=p.
-- In either orientation the second quotient must be 7 modulo 8.

-- The short rotation equals the odd part up to sign.
def H1 : Prop :=
  ∀ p u : ℕ, p.Prime → 65537 ≤ p → 1 < u → Odd u → (∃ r : ℕ, p-1=2^r*u) →
    let M := 2^p-1
    let G := fun i : ℕ => M.gcd (2^i+M-u^2)
    let S := (Finset.range p).filter fun i => 1 < G i
    M = (∏ i ∈ S, G i) → 38 < S.card → (∀ i : ℕ, (G i)^38 < M) →
    54 < M.primeFactors.card →
    (∀ t f : ℕ, t.Prime → 0 < f → t^f ∣ M → (t^f)^54 < M) →
    ∀ q a b k : ℕ, q.Prime → 2*p ∣ q-1 → q ≠ 8*p+1 → (q^2)^54 < M →
    0 < a → 0 < b → p=2*a+b → q^2 ≤ 2^a+u →
    (2^a ≡ u [MOD q^2] ∨ q^2 ∣ 2^a+u) → 2^b*u^2 ≠ 1+(8*k+7)*q^2

-- The short rotation times the odd part equals one up to sign.
def H2 : Prop :=
  ∀ p u : ℕ, p.Prime → 65537 ≤ p → 1 < u → Odd u → (∃ r : ℕ, p-1=2^r*u) →
    let M := 2^p-1
    let G := fun i : ℕ => M.gcd (2^i+M-u^2)
    let S := (Finset.range p).filter fun i => 1 < G i
    M = (∏ i ∈ S, G i) → 38 < S.card → (∀ i : ℕ, (G i)^38 < M) →
    54 < M.primeFactors.card →
    (∀ t f : ℕ, t.Prime → 0 < f → t^f ∣ M → (t^f)^54 < M) →
    ∀ q a b k : ℕ, q.Prime → 2*p ∣ q-1 → q ≠ 8*p+1 → (q^2)^54 < M →
    0 < a → 0 < b → p=2*a+b → q^2 ≤ 2^a*u+1 →
    (2^a*u ≡ 1 [MOD q^2] ∨ q^2 ∣ 2^a*u+1) → 2^b ≠ u^2+(8*k+7)*q^2

lemma group_eq {n M u i : ℕ} (us : u^2 ≤ M) (dv : n ∣ M) :
    n ∣ M.gcd (2^i+M-u^2) ↔ u^2 ≡ 2^i [MOD n] := by
  have h := (Nat.modEq_zero_iff_dvd.mpr dv).add_left (2^i)
  rw [add_zero] at h
  constructor
  · exact fun d => ((Nat.modEq_iff_dvd' (us.trans (Nat.le_add_left M (2^i)))).mpr
      (d.trans (Nat.gcd_dvd_right _ _))).trans h
  intro e
  exact Nat.dvd_gcd dv ((Nat.modEq_iff_dvd' (us.trans (Nat.le_add_left M (2^i)))).mp (e.trans h.symm))

lemma coprime_product {M : ℕ} (G : ℕ → ℕ) (S : Finset ℕ)
    (div : ∀ i ∈ S, G i ∣ M)
    (cop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (G i).Coprime (G j)) :
    (∏ i ∈ S, G i) ∣ M := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi]
    have c : (G i).Coprime (∏ j ∈ S, G j) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro j hj
      exact cop i (by simp) j (Finset.mem_insert_of_mem hj) (by rintro rfl;exact hi hj)
    exact c.mul_dvd_of_dvd_of_dvd (div i (by simp))
      (ih (fun j hj => div j (Finset.mem_insert_of_mem hj))
        (fun j hj k hk => cop j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)))

-- Collect the full multiplicity of every prime at its unique exponent.
lemma aggregate {p u M : ℕ} (us : u^2 ≤ M) (mp : 1 < M)
    (gen : ∀ q : ℕ, q.Prime → q ∣ M → IsPrimitiveRoot (2:ZMod q) p)
    (cover : ∀ q f : ℕ, q.Prime → 0 < f → q^f ∣ M →
      ∃ i < p, u^2 ≡ 2^i [MOD q^f]) :
    let G := fun i : ℕ => M.gcd (2^i+M-u^2)
    let S := (Finset.range p).filter fun i => 1 < G i
    M = ∏ i ∈ S, G i := by
  intro G S
  have div (i : ℕ) : G i ∣ M := Nat.gcd_dvd_left _ _
  apply Nat.dvd_antisymm
  · rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro q f hq qf
    by_cases z : f=0
    · simp [z]
    obtain ⟨i,ip,r⟩ := cover q f hq (by omega) qf
    have qg : q^f ∣ G i := (group_eq us qf).mpr r
    have gp := Nat.pos_of_dvd_of_pos (div i) (by omega)
    have gi := (Nat.one_lt_pow z hq.one_lt).trans_le (Nat.le_of_dvd gp qg)
    exact qg.trans (Finset.dvd_prod_of_mem G (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ip,gi⟩))
  apply coprime_product G S (fun i _ => div i)
  intro i hi j hj ne
  apply Nat.coprime_of_dvd
  intro q hq qi qj
  have m := qi.trans (div i)
  have a := (group_eq (i:=i) us m).mp qi
  have b := (group_eq (i:=j) us m).mp qj
  have h := a.symm.trans b
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat] at h
  exact ne ((gen q hq m).pow_inj (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) h)

lemma bit_length {p : ℕ} (pl : 65537 ≤ p) : (p-1)/2 ≤ 2^(p/4096) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases h : p < 69633
    · have g : 2^16 ≤ 2^(p/4096) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have b := ih (p-4096) (by omega) (by omega)
    rw [show p/4096=(p-4096)/4096+1 by omega,pow_succ]
    omega

lemma count_groups {p M : ℕ} (plarge : 65537 ≤ p) (eq : M=2^p-1)
    (G : ℕ → ℕ) (S : Finset ℕ) (prod : M = ∏ i ∈ S, G i)
    (cap : ∀ i : ℕ, G i < 2^(2*((p-39)/76)+1)) :
    38 < S.card ∧ ∀ i : ℕ, (G i)^38 < M := by
  let n := 2*((p-39)/76)+1
  have pp : 0 < p := by omega
  have room (t : ℕ) (le : t ≤ 38) : (2^n)^t < M := by
    rw [←pow_mul]
    have lt : n*t ≤ p-1 := (Nat.mul_le_mul_left n le).trans (by unfold n;omega)
    have h := Nat.pow_le_pow_right (by decide : 0<2) lt
    have hi := Nat.one_lt_pow (by omega : p-1≠0) (by decide : 1 < (2:ℕ))
    rw [show 2^p=2^(p-1)*2 by rw [←pow_succ,Nat.sub_add_cancel pp]] at eq
    omega
  constructor
  · by_contra! bad
    have bound := room S.card bad
    rw [←Finset.prod_const] at bound
    exact bound.not_ge (by rw [prod];exact Finset.prod_le_prod' (fun i _ => (cap i).le))
  exact fun i => (Nat.pow_le_pow_left (cap i).le 38).trans_lt (room _ (by decide))

-- A prime q=8p+1 would make -3 a square. This yields a nontrivial
-- cube root of unity in a field with 3 not dividing q-1.
lemma exclude_eight {p q : ℕ} (hp : p.Prime) (pl : 5003 ≤ p)
    (hq : q.Prime) (two : (2:ZMod q)^p=1)
    (pw : (((p-1:ℕ):ZMod q))^(2*p)=1) : q ≠ 8*p+1 := by
  intro eq
  let _ : Fact q.Prime := ⟨hq⟩
  have nonzero (n : ℕ) (ng : 0 < n) (nl : n < q) : (n:ZMod q)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun d => nl.not_ge (Nat.le_of_dvd ng d)
  have t2 : (2:ZMod q)≠0 := by simpa using nonzero 2 (by decide) (by omega)
  have t3 : (3:ZMod q)≠0 := by simpa using nonzero 3 (by decide) (by omega)
  have he : 8*(((p-1:ℕ):ZMod q))=(-3:ZMod q)^2*(-1) := by
    have h : ((8*p+1:ℕ):ZMod q)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_of_eq eq)
    rw [Nat.cast_sub hp.pos,Nat.cast_one]
    push_cast at h
    linear_combination h
  have pow : (-3:ZMod q)^(q/2)=1 := by
    have e8 : (8:ZMod q)^(2*p)=1 := by
      rw [show (8:ZMod q)=2^3 by norm_num,←pow_mul,show 3*(2*p)=p*6 by ring,pow_mul,two,one_pow]
    have e := congrArg (fun x : ZMod q => x^(2*p)) he
    simp only [mul_pow,pw,e8,show (-1:ZMod q)^(2*p)=1 by rw [pow_mul,neg_one_sq,one_pow],
      mul_one] at e
    rw [show q/2=2*(2*p) by omega,pow_mul]
    exact e.symm
  obtain ⟨r,hr⟩ := IsSquare.exists_sq _ ((ZMod.euler_criterion q (neg_ne_zero.mpr t3)).mpr pow)
  let z := (r-1)/2
  have heq : 2*z=r-1 := by unfold z;field_simp
  have rel : z^2+z+1=0 := by
    apply mul_left_cancel₀ (show (4:ZMod q)≠0 by simpa using nonzero 4 (by decide) (by omega))
    linear_combination (2*z+r+1)*heq - hr
  have nz : z≠0 := by intro h;rw [h] at rel;norm_num at rel
  have ne : z≠1 := by
    intro h
    apply t3
    rw [h] at rel
    linear_combination rel
  have three : z^3=1 := by linear_combination (z-1)*rel
  have d := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  have fact : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [orderOf_eq_prime three ne,eq,Nat.add_sub_cancel] at d
  rcases Nat.prime_three.dvd_mul.mp d with h|h
  · omega
  have := (hp.dvd_iff_eq (by decide : (3:ℕ)≠1)).mp h
  omega

lemma short_pair {x y n : ℕ} (ne : x ≠ y) (yp : 0 < y)
    (eq : (y:ZMod n)=x ∨ (y:ZMod n)= -x) :
    n ≤ x+y ∧ (x ≡ y [MOD n] ∨ n ∣ x+y) := by
  rcases eq with t|t
  · have r := (ZMod.natCast_eq_natCast_iff x y n).mp t.symm
    refine ⟨?_,Or.inl r⟩
    by_contra! small
    exact ne (r.eq_of_lt_of_lt (by omega) (by omega))
  have d : n ∣ x+y := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,t,add_neg_cancel]
  exact ⟨Nat.le_of_dvd (by omega) d,Or.inr d⟩

lemma odd_square {q : ℕ} (qo : Odd q) : q^2%8=1 := by
  have t : ∀ a : Fin 8, a.val%2=1 → (a.val*a.val)%8=1 := by decide
  rw [pow_two,Nat.mul_mod]
  exact t ⟨q%8,by omega⟩ (by change q%8%2=1;have := Nat.odd_iff.mp qo;omega)

lemma seven_fold {q d x y : ℕ} (qo : Odd q) (y1 : y%8=1)
    (ys : 16*y < q^2) (xs : 16*x < q^2)
    (ne : 2^d*x≠y) (eq : 2^d*x ≡ y [MOD q^2]) :
    ∃ k : ℕ, 2^d*x=y+(8*k+7)*q^2 := by
  have big : q^2 ≤ 2^d*x := by
    by_contra! small
    exact ne (eq.eq_of_lt_of_lt small (by omega))
  have dl : 3 ≤ d := by
    by_contra! bad
    have v := Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show d ≤ 2 by omega))
    omega
  obtain ⟨k,e⟩ := (Nat.modEq_iff_dvd' (by omega : y ≤ 2^d*x)).mp eq.symm
  have ex : 2^d*x=y+k*q^2 := by rw [mul_comm k];omega
  have eight : 8 ∣ 2^d*x := (pow_dvd_pow 2 dl).trans (dvd_mul_right _ _)
  have rem := Nat.modEq_zero_iff_dvd.mpr eight
  rw [ex] at rem
  change (y+k*q^2)%8=0 at rem
  rw [Nat.add_mod,Nat.mul_mod k,y1,odd_square qo,mul_one] at rem
  exact ⟨k/8,by rw [show 8*(k/8)+7=k by omega];exact ex⟩

lemma two_short_tests {p q u : ℕ} (po : Odd p) (uo : Odd u) (up : 1 < u)
    (qo : Odd q) (qs : 16*u^2 < q^2)
    (two : (2:ZMod (q^2))^p=1)
    (ret : ∃ j < p, (u:ZMod (q^2))=2^j ∨ (u:ZMod (q^2))= -(2^j)) :
    (∃ a b k : ℕ, 0 < a ∧ 0 < b ∧ p=2*a+b ∧ q^2 ≤ 2^a+u ∧
      (2^a ≡ u [MOD q^2] ∨ q^2 ∣ 2^a+u) ∧ 2^b*u^2=1+(8*k+7)*q^2) ∨
    (∃ a b k : ℕ, 0 < a ∧ 0 < b ∧ p=2*a+b ∧ q^2 ≤ 2^a*u+1 ∧
      (2^a*u ≡ 1 [MOD q^2] ∨ q^2 ∣ 2^a*u+1) ∧ 2^b=u^2+(8*k+7)*q^2) := by
  have par := Nat.odd_iff.mp po
  have ub := Nat.one_lt_pow (by decide : (2:ℕ)≠0) up
  have ul : u ≤ u^2 := by nlinarith
  obtain ⟨j,jp,h⟩ := ret
  have sq : (u:ZMod (q^2))^2=2^(2*j) := by
    rw [mul_comm 2 j,pow_mul]
    rcases h with t|t
    · rw [t]
    rw [t,neg_sq]
  by_cases small : 2*j < p
  · left
    let b := p-2*j
    have eq : 2^b*u^2 ≡ 1 [MOD q^2] := by
      rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
        Nat.cast_one,sq,←pow_add,show b+2*j=p by unfold b;omega,two]
    have ne : 2^j ≠ u := by
      intro e
      by_cases z : j=0
      · rw [z,pow_zero] at e;omega
      exact uo.not_two_dvd_nat (e ▸ dvd_pow_self 2 z)
    have sh := short_pair ne (by omega) (n:=q^2) (by push_cast;exact h)
    have jp0 : 0 < j := by by_contra! bad;rw [show j=0 by omega,pow_zero] at sh;omega
    have gt := (Nat.le_mul_of_pos_left (u^2) (show 0<2^b by positivity))
    obtain ⟨k,hk⟩ := seven_fold qo (by decide : 1%8=1) (by omega) qs (by omega) eq
    exact ⟨j,b,k,jp0,by unfold b;omega,by unfold b;omega,sh.1,sh.2,hk⟩
  right
  let a := p-j
  let b := 2*j-p
  have ap : 0 < a := by unfold a;omega
  have bp : 0 < b := by unfold b;omega
  have test : (1:ZMod (q^2))=2^a*u ∨ (1:ZMod (q^2))= -(2^a*u) := by
    rcases h with t|t
    · left;rw [t,←pow_add,show a+j=p by unfold a;omega,two]
    right;rw [t,mul_neg,neg_neg,←pow_add,show a+j=p by unfold a;omega,two]
  have ne : 2^a*u ≠ 1 := by
    have := Nat.le_mul_of_pos_left u (show 0<2^a by positivity)
    omega
  have sh := short_pair ne (by decide) (n:=q^2) (by push_cast;exact test)
  have eq : 2^b*1 ≡ u^2 [MOD q^2] := by
    rw [mul_one,←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,sq,
        show 2*j=p+b by unfold b;omega,pow_add,two,one_mul]
  have ne2 : 2^b*1 ≠ u^2 := by
    rw [mul_one]
    intro e
    exact (show Odd (u^2) from uo.pow).not_two_dvd_nat (e ▸ dvd_pow_self 2 bp.ne')
  obtain ⟨k,hk⟩ := seven_fold qo (odd_square uo) qs (by omega) ne2 eq
  rw [mul_one] at hk
  exact ⟨a,b,k,ap,bp,by unfold a b;omega,sh.1,sh.2,hk⟩

-- Sieve odd indices in kernel-sized blocks, testing divisibility first.
set_option maxRecDepth 8192 in
lemma window_0 : ∀ t : Fin 1000,
    let p := 5003+2*t.val
    p ∣ 2^p-2 → ((p-1)^(2*p))%(2^p-1) = 1 → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma window_1 : ∀ t : Fin 1000,
    let p := 7003+2*t.val
    p ∣ 2^p-2 → ((p-1)^(2*p))%(2^p-1) = 1 → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma window_2 : ∀ t : Fin 1000,
    let p := 9003+2*t.val
    p ∣ 2^p-2 → ((p-1)^(2*p))%(2^p-1) = 1 → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma window_3 : ∀ t : Fin 1000,
    let p := 11003+2*t.val
    p ∣ 2^p-2 → ((p-1)^(2*p))%(2^p-1) = 1 → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma window_4 : ∀ t : Fin 1000,
    let p := 13003+2*t.val
    p ∣ 2^p-2 → ((p-1)^(2*p))%(2^p-1) = 1 → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma window_5 : ∀ t : Fin 1000,
    let p := 15003+2*t.val
    p ∣ 2^p-2 → ((p-1)^(2*p))%(2^p-1) = 1 → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma window_6 : ∀ t : Fin 1000,
    let p := 17003+2*t.val
    p ∣ 2^p-2 → ((p-1)^(2*p))%(2^p-1) = 1 → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma window_7 : ∀ t : Fin 1000,
    let p := 19003+2*t.val
    p ∣ 2^p-2 → ((p-1)^(2*p))%(2^p-1) = 1 → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma window_8 : ∀ t : Fin 1000,
    let p := 21003+2*t.val
    p ∣ 2^p-2 → ((p-1)^(2*p))%(2^p-1) = 1 → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma window_9 : ∀ t : Fin 1000,
    let p := 23003+2*t.val
    p ∣ 2^p-2 → ((p-1)^(2*p))%(2^p-1) = 1 → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma window_10 : ∀ t : Fin 1000,
    let p := 25003+2*t.val
    p ∣ 2^p-2 → ((p-1)^(2*p))%(2^p-1) = 1 → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma window_11 : ∀ t : Fin 1000,
    let p := 27003+2*t.val
    p ∣ 2^p-2 → ((p-1)^(2*p))%(2^p-1) = 1 → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma window_12 : ∀ t : Fin 1000,
    let p := 29003+2*t.val
    p ∣ 2^p-2 → ((p-1)^(2*p))%(2^p-1) = 1 → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma window_13 : ∀ t : Fin 1000,
    let p := 31003+2*t.val
    p ∣ 2^p-2 → ((p-1)^(2*p))%(2^p-1) = 1 → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma window_14 : ∀ t : Fin 1000,
    let p := 33003+2*t.val
    p ∣ 2^p-2 → ((p-1)^(2*p))%(2^p-1) = 1 → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma window_15 : ∀ t : Fin 1000,
    let p := 35003+2*t.val
    p ∣ 2^p-2 → ((p-1)^(2*p))%(2^p-1) = 1 → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma window_16 : ∀ t : Fin 1000,
    let p := 37003+2*t.val
    p ∣ 2^p-2 → ((p-1)^(2*p))%(2^p-1) = 1 → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma window_17 : ∀ t : Fin 1000,
    let p := 39003+2*t.val
    p ∣ 2^p-2 → ((p-1)^(2*p))%(2^p-1) = 1 → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma window_18 : ∀ t : Fin 1000,
    let p := 41003+2*t.val
    p ∣ 2^p-2 → ((p-1)^(2*p))%(2^p-1) = 1 → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma window_19 : ∀ t : Fin 1000,
    let p := 43003+2*t.val
    p ∣ 2^p-2 → ((p-1)^(2*p))%(2^p-1) = 1 → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma window_20 : ∀ t : Fin 1000,
    let p := 45003+2*t.val
    p ∣ 2^p-2 → ((p-1)^(2*p))%(2^p-1) = 1 → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma window_21 : ∀ t : Fin 1000,
    let p := 47003+2*t.val
    p ∣ 2^p-2 → ((p-1)^(2*p))%(2^p-1) = 1 → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma window_22 : ∀ t : Fin 1000,
    let p := 49003+2*t.val
    p ∣ 2^p-2 → ((p-1)^(2*p))%(2^p-1) = 1 → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma window_23 : ∀ t : Fin 1000,
    let p := 51003+2*t.val
    p ∣ 2^p-2 → ((p-1)^(2*p))%(2^p-1) = 1 → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma window_24 : ∀ t : Fin 1000,
    let p := 53003+2*t.val
    p ∣ 2^p-2 → ((p-1)^(2*p))%(2^p-1) = 1 → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma window_25 : ∀ t : Fin 1000,
    let p := 55003+2*t.val
    p ∣ 2^p-2 → ((p-1)^(2*p))%(2^p-1) = 1 → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma window_26 : ∀ t : Fin 1000,
    let p := 57003+2*t.val
    p ∣ 2^p-2 → ((p-1)^(2*p))%(2^p-1) = 1 → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma window_27 : ∀ t : Fin 1000,
    let p := 59003+2*t.val
    p ∣ 2^p-2 → ((p-1)^(2*p))%(2^p-1) = 1 → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma window_28 : ∀ t : Fin 1000,
    let p := 61003+2*t.val
    p ∣ 2^p-2 → ((p-1)^(2*p))%(2^p-1) = 1 → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma window_29 : ∀ t : Fin 1000,
    let p := 63003+2*t.val
    p ∣ 2^p-2 → ((p-1)^(2*p))%(2^p-1) = 1 → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma window_30 : ∀ t : Fin 267,
    let p := 65003+2*t.val
    p ∣ 2^p-2 → ((p-1)^(2*p))%(2^p-1) = 1 → False := by
  decide +kernel

lemma large_index {p : ℕ} (pl : 5003 ≤ p) (po : Odd p)
    (pd : p ∣ 2^p-2) (test : ((p-1)^(2*p))%(2^p-1) = 1) :
    65537 ≤ p := by
  have par := Nat.odd_iff.mp po
  by_cases hi0 : p < 7003
  · have h := window_0 ⟨(p-5003)/2,by omega⟩
    simp only [show 5003+2*((p-5003)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi1 : p < 9003
  · have h := window_1 ⟨(p-7003)/2,by omega⟩
    simp only [show 7003+2*((p-7003)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi2 : p < 11003
  · have h := window_2 ⟨(p-9003)/2,by omega⟩
    simp only [show 9003+2*((p-9003)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi3 : p < 13003
  · have h := window_3 ⟨(p-11003)/2,by omega⟩
    simp only [show 11003+2*((p-11003)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi4 : p < 15003
  · have h := window_4 ⟨(p-13003)/2,by omega⟩
    simp only [show 13003+2*((p-13003)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi5 : p < 17003
  · have h := window_5 ⟨(p-15003)/2,by omega⟩
    simp only [show 15003+2*((p-15003)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi6 : p < 19003
  · have h := window_6 ⟨(p-17003)/2,by omega⟩
    simp only [show 17003+2*((p-17003)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi7 : p < 21003
  · have h := window_7 ⟨(p-19003)/2,by omega⟩
    simp only [show 19003+2*((p-19003)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi8 : p < 23003
  · have h := window_8 ⟨(p-21003)/2,by omega⟩
    simp only [show 21003+2*((p-21003)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi9 : p < 25003
  · have h := window_9 ⟨(p-23003)/2,by omega⟩
    simp only [show 23003+2*((p-23003)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi10 : p < 27003
  · have h := window_10 ⟨(p-25003)/2,by omega⟩
    simp only [show 25003+2*((p-25003)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi11 : p < 29003
  · have h := window_11 ⟨(p-27003)/2,by omega⟩
    simp only [show 27003+2*((p-27003)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi12 : p < 31003
  · have h := window_12 ⟨(p-29003)/2,by omega⟩
    simp only [show 29003+2*((p-29003)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi13 : p < 33003
  · have h := window_13 ⟨(p-31003)/2,by omega⟩
    simp only [show 31003+2*((p-31003)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi14 : p < 35003
  · have h := window_14 ⟨(p-33003)/2,by omega⟩
    simp only [show 33003+2*((p-33003)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi15 : p < 37003
  · have h := window_15 ⟨(p-35003)/2,by omega⟩
    simp only [show 35003+2*((p-35003)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi16 : p < 39003
  · have h := window_16 ⟨(p-37003)/2,by omega⟩
    simp only [show 37003+2*((p-37003)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi17 : p < 41003
  · have h := window_17 ⟨(p-39003)/2,by omega⟩
    simp only [show 39003+2*((p-39003)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi18 : p < 43003
  · have h := window_18 ⟨(p-41003)/2,by omega⟩
    simp only [show 41003+2*((p-41003)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi19 : p < 45003
  · have h := window_19 ⟨(p-43003)/2,by omega⟩
    simp only [show 43003+2*((p-43003)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi20 : p < 47003
  · have h := window_20 ⟨(p-45003)/2,by omega⟩
    simp only [show 45003+2*((p-45003)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi21 : p < 49003
  · have h := window_21 ⟨(p-47003)/2,by omega⟩
    simp only [show 47003+2*((p-47003)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi22 : p < 51003
  · have h := window_22 ⟨(p-49003)/2,by omega⟩
    simp only [show 49003+2*((p-49003)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi23 : p < 53003
  · have h := window_23 ⟨(p-51003)/2,by omega⟩
    simp only [show 51003+2*((p-51003)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi24 : p < 55003
  · have h := window_24 ⟨(p-53003)/2,by omega⟩
    simp only [show 53003+2*((p-53003)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi25 : p < 57003
  · have h := window_25 ⟨(p-55003)/2,by omega⟩
    simp only [show 55003+2*((p-55003)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi26 : p < 59003
  · have h := window_26 ⟨(p-57003)/2,by omega⟩
    simp only [show 57003+2*((p-57003)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi27 : p < 61003
  · have h := window_27 ⟨(p-59003)/2,by omega⟩
    simp only [show 59003+2*((p-59003)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi28 : p < 63003
  · have h := window_28 ⟨(p-61003)/2,by omega⟩
    simp only [show 61003+2*((p-61003)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi29 : p < 65003
  · have h := window_29 ⟨(p-63003)/2,by omega⟩
    simp only [show 63003+2*((p-63003)/2)=p by omega] at h
    exact (h pd test).elim
  by_cases hi30 : p < 65537
  · have h := window_30 ⟨(p-65003)/2,by omega⟩
    simp only [show 65003+2*((p-65003)/2)=p by omega] at h
    exact (h pd test).elim
  exact Nat.le_of_not_lt hi30

theorem main : H1 → H2 → OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro left right p hp pl np M pw _card _cap
  have po := hp.odd_of_ne_two (by omega)
  have mp : 1 < M := by
    have h : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp.two_le
    unfold M
    omega
  have pd := double_fermat hp po
  have high := large_index pl po ((dvd_mul_left p 2).trans pd) (by
    change ((p-1)^(2*p))%M=1%M at pw
    rw [Nat.mod_eq_of_lt mp] at pw
    exact pw)
  obtain ⟨r,u,uo,eq⟩ := Nat.exists_eq_two_pow_mul_odd (show p-1≠0 by omega)
  have up : 1 < u := by
    by_contra! small
    have := uo.pos
    exact np ⟨r,by rw [eq,show u=1 by omega,mul_one]⟩
  have us : u ≤ (p-1)/2 := by
    have ro : 1 ≤ r := by
      by_contra! no
      rw [show r=0 by omega,pow_zero,one_mul] at eq
      have := Nat.odd_iff.mp po
      have := Nat.odd_iff.mp uo
      omega
    have d := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<2) ro)
    rw [pow_one,←eq] at d
    omega
  have hpow : u^(2*p*1) ≡ 1 [MOD 2^p-1] := strip_two eq (by simpa only [mul_one] using pw)
  have hd : 2*p*1 ∣ 2^p-2 := by simpa only [mul_one] using pd
  have bw := us.trans (bit_length high)
  obtain ⟨card,cap⟩ := compact_cap (E:=1) (s:=37) (B:=(p-55)/108) (m:=54)
    hp po (by decide) up uo hpow hd (by rw [pow_one];exact bw : u^1 ≤ 2^(p/4096))
    (by omega) (by omega) (by omega)
  have full : u^(2^p-2) ≡ 1 [MOD 2^p-1] := by
    obtain ⟨k,hk⟩ := hd
    rw [hk,pow_mul]
    simpa only [one_pow] using hpow.pow k
  have signed (q f : ℕ) (hq : q.Prime) (fp : 0 < f) (dv : q^f ∣ M) :
      ∃ j < p, (u:ZMod (q^f))=2^j ∨ (u:ZMod (q^f))= -(2^j) := by
    have localp := hpow.of_dvd ((dvd_pow_self q fp.ne').trans dv)
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at localp
    simpa only [pow_one] using extend_sign hp po hq fp dv full
      (orderOf_dvd_iff_pow_eq_one.mpr localp)
  have two : 2^p ≡ 1 [MOD M] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow p 2 (by decide))).mpr (dvd_refl _)).symm
  have cover (q f : ℕ) (hq : q.Prime) (fp : 0 < f) (dv : q^f ∣ M) :
      ∃ i < p, u^2 ≡ 2^i [MOD q^f] := by
    obtain ⟨j,_,hj⟩ := signed q f hq fp dv
    have t := two.of_dvd dv
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at t
    refine ⟨(j*2)%p,Nat.mod_lt _ hp.pos,?_⟩
    have e : (2:ZMod (q^f))^(j*2) = 2^((j*2)%p) := by
      calc
        _ = (2:ZMod (q^f))^((j*2)%p+p*((j*2)/p)) := by rw [Nat.mod_add_div]
        _ = _ := by rw [pow_add,pow_mul,t,one_pow,mul_one]
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,←e,pow_mul]
    rcases hj with h|h
    · rw [h]
    rw [h,neg_sq]
  let G := fun i : ℕ => M.gcd (2^i+M-u^2)
  let S := (Finset.range p).filter fun i => 1 < G i
  have bits : u^2 ≤ 2^(p/4096*2) := by rw [pow_mul];exact Nat.pow_le_pow_left bw _
  have small : u^2 ≤ M := by
    have h := bits.trans (Nat.pow_le_pow_right (by decide) (show p/4096*2 ≤ p-1 by omega))
    unfold M
    rw [show 2^p=2^(p-1)*2 by rw [←pow_succ,Nat.sub_add_cancel hp.pos]]
    have := Nat.one_lt_pow (by omega : p-1≠0) (by decide : 1 < (2:ℕ))
    omega
  have prod : M = ∏ i ∈ S, G i :=
    aggregate small mp (fun _ hq d => two_generator hp hq d) cover
  have tiny (i : ℕ) : G i < 2^(2*((p-39)/76)+1) := by
    have d : G i ∣ M := Nat.gcd_dvd_left _ _
    have h := (group_eq (i:=i) small d).mp (dvd_refl _)
    obtain ⟨w,wp,wl,wd⟩ := hex_witness (s:=26) (B:=(p-39)/76) hp.pos
      (Nat.one_lt_pow (by decide : (2:ℕ)≠0) up) uo.pow bits (by omega) (by omega) i 1 (by decide)
    have e : ((u^2:ℕ):ZMod (G i))= (1:ℤ)*2^i := by
      rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow 2,Nat.cast_ofNat] at h
      simpa only [Int.cast_one,one_mul] using h
    exact (Nat.le_of_dvd wp (wd (G i) d e)).trans_lt wl
  obtain ⟨many,each⟩ := count_groups high rfl G S prod tiny
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro q hq qq
  have q2 : q^2 ∣ M := by simpa only [pow_two] using qq
  have qm := (dvd_pow_self q (by decide : (2:ℕ)≠0)).trans q2
  obtain ⟨mul,qo⟩ := order_divisibility hp po hq qm
  have low := Nat.le_of_dvd (by have := hq.one_lt;omega : 0 < q-1) mul
  have qs : 16*u^2 < q^2 := by nlinarith [show 4*u < q by omega]
  have tq := two.of_dvd qm
  have ts := two.of_dvd q2
  have pq := pw.of_dvd qm
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at tq ts
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at pq
  have eight := exclude_eight hp pl hq tq pq
  have smallq := cap q 2 hq (by decide) q2
  rcases two_short_tests po uo up qo qs ts (signed q 2 hq (by decide) q2) with
    ⟨a,b,k,ap,bp,ab,z,rot,t⟩ | ⟨a,b,k,ap,bp,ab,z,rot,t⟩
  · exact left p u hp high up uo ⟨r,eq⟩ prod many each card cap q a b k hq mul eight smallq
      ap bp ab z rot t
  exact right p u hp high up uo ⟨r,eq⟩ prod many each card cap q a b k hq mul eight smallq
    ap bp ab z rot t

end OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
