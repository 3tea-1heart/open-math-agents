import OMAReductions.R_oeis_a369375_R1_H1_R2

-- Reduction oeis-a369375.R1.H1.R2.H1.R1 of step oeis-a369375.R1.H1.R2.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a369375_R1_H1_R2_H1_R1

open OMA.S_oeis_a369375

private lemma term (t : ℕ) (ht : 2 ≤ t) :
    2 * D 6 (64*t-1) + (2^64-2) = (2^64)^t := by
  have he : 63 ≤ 64*t-1 := by omega
  have hp := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) he
  have h : (D 6 (64*t-1) : ℤ) = 2^(64*t-1) - 2^63 + 1 := by
    unfold D
    change (Int.natAbs ((2:ℤ)^63 - 1 - 2^(64*t-1)) : ℤ) = _
    rw [Int.natCast_natAbs,abs_of_nonpos (by linarith)]
    ring
  have heq : ((2:ℤ)^64)^t = 2*2^(64*t-1) := by
    rw [← pow_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]
  change 2 * D 6 (64*t-1) + 18446744073709551614 = (2^64)^t
  zify
  rw [h,heq]
  norm_num
  ring

private lemma size (t : ℕ) (ht : 2 ≤ t) :
    (2^64)^(t-1) < D 6 (64*t-1) := by
  have h := term t ht
  have he := pow_le_pow_right₀ (by decide : 1 ≤ (2^64:ℕ)) (by omega : 1 ≤ t-1)
  rw [show (2^64:ℕ)^t = (2^64)^(t-1)*2^64 by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]] at h
  norm_num at h he ⊢
  omega

private lemma low_residue (t n : ℕ) (ht : 2 ≤ t) (hn : 1 ≤ n) (hmax : n ≤ t*(t-1)) :
    ¬ (2^64)^n ≡ 1 [MOD D 6 (64*t-1)] := by
  let P := D 6 (64*t-1)
  let B : ℕ := 2^64
  let C : ℕ := B-2
  let q := (n-1)/t + 1
  let r := t-1-(n-1)%t
  have hdiv := Nat.mod_add_div (n-1) t
  have hrem := Nat.mod_lt (n-1) (by omega : 0 < t)
  have hqr : n+r = t*q := by dsimp [r,q]; rw [Nat.mul_add,mul_one];omega
  have hq : q ≤ t-1 := by
    have hh : (n-1)/t < t-1 :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < t)).mpr (by rw [mul_comm];omega)
    dsimp [q];omega
  have hr : r ≤ t-1 := Nat.sub_le _ _
  have upper : B^(t-1) < P := size t ht
  have hb : 1 ≤ B := by decide
  have hC : C^q < P :=
    lt_of_le_of_lt ((Nat.pow_le_pow_left (Nat.sub_le B 2) q).trans
      (Nat.pow_le_pow_right hb hq)) upper
  have hR : B^r < P := lt_of_le_of_lt (Nat.pow_le_pow_right hb hr) upper
  have rel : B^t ≡ C [MOD P] := by
    have e : 2*P+C = B^t := term t ht
    rw [← e]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left P 2)).add_right C |>.trans
      (by rw [zero_add])
  intro period
  change B^n ≡ 1 [MOD P] at period
  have he : C^q ≡ B^r [MOD P] := by
    refine (rel.pow q).symm.trans ?_
    rw [← pow_mul, ← hqr, pow_add]
    simpa only [one_mul] using period.mul_right (B^r)
  have seven : 7 ∣ C^q := dvd_pow (by decide : 7 ∣ C) (Nat.succ_ne_zero _)
  rw [he.eq_of_lt_of_lt hC hR] at seven
  exact (by decide : ¬ 7 ∣ B) ((by decide : Nat.Prime 7).dvd_of_dvd_pow seven)

lemma short_sieve (t : ℕ) (ht : 2 ≤ t) (hp : (D 6 (64*t-1)).Prime)
    (n : ℕ) (hn : 1 ≤ n) (hmax : n ≤ t*(t-1)) :
    (D 6 (64*t-1)).Coprime ((2^64)^n-1) := by
  rw [hp.coprime_iff_not_dvd]
  intro h
  have h1 : 1 ≤ (2^64:ℕ)^n := Nat.one_le_pow _ _ (by decide)
  exact low_residue t n ht hn hmax ((Nat.modEq_iff_dvd' h1).mpr h).symm

private lemma minus_one (t : ℕ) (ht : 2 ≤ t) :
    D 6 (64*t-1) = 1 + 2^63 * ((2^64)^(t-1)-1) := by
  have eq := term t ht
  have e : 1 ≤ (2^64:ℕ)^(t-1) := Nat.one_le_pow _ _ (by decide)
  rw [show (2^64:ℕ)^t = (2^64)^(t-1)*2^64 by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]] at eq
  norm_num at eq e ⊢
  omega

private lemma odd_row (t : ℕ) (ht : 2 ≤ t) :
    Nat.Coprime 2 (D 6 (64*t-1)) := by
  rw [Nat.coprime_two_left, minus_one t ht]
  refine ⟨2^62 * ((2^64)^(t-1)-1), ?_⟩
  ring

lemma inherited (s t : ℕ) (hs : 2 ≤ s) (hst : s < t)
    (hd : (D 6 (64*s-1)).totient ∣ t-s) :
    D 6 (64*s-1) ∣ D 6 (64*t-1) ∧ ¬ (D 6 (64*t-1)).Prime := by
  let B : ℕ := 2^64
  let P := D 6 (64*s-1)
  let Q := D 6 (64*t-1)
  have ht : 2 ≤ t := by omega
  have hcop : B.Coprime P := (odd_row s hs).pow_left _
  have cycle : B^(t-s) ≡ 1 [MOD P] := by
    obtain ⟨k,hk⟩ := hd
    rw [hk,pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient hcop).pow k
  have eq : B^t ≡ B^s [MOD P] := by
    conv_lhs => rw [← Nat.sub_add_cancel hst.le,pow_add]
    simpa only [one_mul] using cycle.mul_right (B^s)
  have h : 2 * Q ≡ 2 * P [MOD P] := by
    refine (Nat.ModEq.rfl : 2^64-2 ≡ 2^64-2 [MOD P]).add_right_cancel ?_
    rw [show 2 * Q + (2^64-2) = B^t from term t ht,
        show 2 * P + (2^64-2) = B^s from term s hs]
    exact eq
  have hdiv : P ∣ Q := by
    have e := Nat.ModEq.cancel_left_of_coprime (odd_row s hs).symm.gcd_eq_one h
    exact Nat.modEq_zero_iff_dvd.mp (e.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl P)))
  refine ⟨hdiv, fun prime => ?_⟩
  have one : 1 < P := lt_of_le_of_lt (Nat.one_le_pow _ _ (by decide)) (size s hs)
  have bound : P < Q := by
    have grow := Nat.pow_lt_pow_right (by decide : 1 < B) hst
    have es : 2 * P + (B-2) = B^s := term s hs
    have et : 2 * Q + (B-2) = B^t := term t ht
    omega
  rcases prime.eq_one_or_self_of_dvd P hdiv with small | large
  · exact one.ne' small
  · exact bound.ne large

lemma class_31 (t : ℕ) (ht : 2 ≤ t) (hm : t % 31 = 16) :
    ¬ (D 6 (64*t-1)).Prime := by
  intro hp
  have h : 16 ≤ t := by omega
  have hn : 31 ≤ t*(t-1) :=
    le_trans (by decide : 31 ≤ 16*15) (Nat.mul_le_mul h (by omega))
  have cop := short_sieve t ht hp 31 (by decide) hn
  have cycle : (2^64)^31 ≡ 1 [MOD 2147483647] := by decide +kernel
  have align : (2^64)^t ≡ 2^64-2 [MOD 2147483647] := by
    conv_lhs => rw [← Nat.mod_add_div t 31, pow_add, pow_mul, hm]
    refine ((cycle.pow (t/31)).mul_left ((2^64)^16)).trans ?_
    rw [one_pow]
    decide +kernel
  rw [← term t ht] at align
  have hd : 2147483647 ∣ 2 * D 6 (64*t-1) := by
    apply Nat.modEq_zero_iff_dvd.mp
    refine (Nat.ModEq.rfl : 2^64-2 ≡ 2^64-2 [MOD 2147483647]).add_right_cancel ?_
    rwa [zero_add]
  have hcop := (by decide +kernel : Nat.Coprime 2 ((2^64)^31-1)).mul_left cop
  have falseCop := hcop.of_dvd_left hd
  exact (by decide +kernel : ¬ Nat.Coprime 2147483647 ((2^64)^31-1)) falseCop

private lemma mod_iter (p k : ℕ) :
    (fun x : ℕ => (x*x*2)%p)^[k] 1 ≡ 2^(2^k-1) [MOD p] := by
  induction k with
  | zero => simp; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',show 2^(k+1)-1 = (2^k-1)+(2^k-1)+1 by
      rw [pow_succ];have := Nat.two_pow_pos k;omega, pow_succ,pow_add]
    exact Nat.mod_mod _ _ |>.trans (show (_ : ℕ) ≡ _ [MOD p] from (ih.mul ih).mul_right 2)

private lemma square_iter (p x k : ℕ) :
    (fun y : ℕ => (y*y)%p)^[k] x ≡ x^(2^k) [MOD p] := by
  induction k with
  | zero => simp; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',pow_succ,pow_mul,sq]
    exact Nat.mod_mod _ _ |>.trans (show (_ : ℕ) ≡ _ [MOD p] from ih.mul ih)

private lemma witness (t : ℕ) (ht : 2 ≤ t) (hp : (D 6 (64*t-1)).Prime) :
    let p := D 6 (64*t-1)
    (fun y : ℕ => (y*y)%p)^[63] ((fun x : ℕ => (x*x*2)%p)^[64*(t-1)] 1) ≡ 1 [MOD p] := by
  intro p
  refine (square_iter p _ 63).trans (((mod_iter p (64*(t-1))).pow (2^63)).trans ?_)
  have he : (2^(64*(t-1))-1)*2^63 = p-1 := by
    rw [mul_comm, pow_mul,show p = _ from minus_one t ht, Nat.add_sub_cancel_left]
  rw [← pow_mul,he]
  exact Nat.ModEq.pow_card_sub_one_eq_one hp (odd_row t ht)

set_option maxRecDepth 20000 in
private lemma initial : ∀ t : Fin 97, 2 ≤ t.val → t.val % 3 ≠ 0 →
    (let M := 2 ^ 20160 - 1; let B := 2^64; (B ^ (t.val % 315) + 2 + (M - B)).Coprime M) →
    let p := D 6 (64*t.val-1)
    ¬ (fun y : ℕ => (y*y)%p)^[63] ((fun x : ℕ => (x*x*2)%p)^[64*(t.val-1)] 1) ≡ 1 [MOD p] := by
  decide +kernel

private lemma desc (p x k : ℕ) (hp : p.Prime) (hx : 0 < x)
    (h : x^(2^k) ≡ 1 [MOD p]) :
    x ≡ 1 [MOD p] ∨ ∃ j < k, p ∣ x^(2^j)+1 := by
  induction k with
  | zero => left; simpa only [pow_zero,pow_one] using h
  | succ k ih =>
    let y := x^(2^k)
    have hy : 1 ≤ y := Nat.one_le_pow _ _ hx
    rw [pow_succ,pow_mul] at h
    have hs : p ∣ (y-1)*(y+1) := by
      have e : (y-1)*(y+1) = y^2-1 := by
        obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hy
        rw [hz,Nat.add_sub_cancel_left]
        rw [show (1+z)^2 = 1+z*(1+z+1) by ring, Nat.add_sub_cancel_left]
      rw [e]
      exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hy)).mp h.symm
    rcases hp.dvd_mul.mp hs with a | b
    · rcases ih ((Nat.modEq_iff_dvd' hy).mpr a).symm with small | ⟨j,hj,div⟩
      · exact Or.inl small
      · exact Or.inr ⟨j, by omega,div⟩
    · exact Or.inr ⟨k, by omega,b⟩

private lemma signs (t : ℕ) (ht : 2 ≤ t) (hp : (D 6 (64*t-1)).Prime) :
    let p := D 6 (64*t-1)
    let x := (2^64)^((2^64)^(t-1)-1)
    x ≡ 1 [MOD p] ∨ ∃ j < 57, p ∣ x^(2^j)+1 := by
  intro p x
  apply desc p x 57 hp (by dsimp [x]; positivity)
  have he : 64*((2^64)^(t-1)-1)*2^57 = p-1 := by
    rw [show p = _ from minus_one t ht, Nat.add_sub_cancel_left]
    ring
  dsimp only [x]
  rw [← pow_mul (2 : ℕ) 64, ← pow_mul, he]
  exact Nat.ModEq.pow_card_sub_one_eq_one hp (odd_row t ht)

private lemma contrary (p a : ℕ) (hp : p.Prime) (ha : 1 < a) (hs : a*a ≤ p)
    (h : ¬ a^(p-1) ≡ 1 [MOD p]) : False := by
  have hlt : a < p := lt_of_lt_of_le (by nlinarith) hs
  have cop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hlt)
  exact h (Nat.ModEq.pow_card_sub_one_eq_one hp cop.symm)

-- The witness range loses no composite term that passes the short sieve.
lemma witness_range (t : ℕ) (ht : 2 ≤ t)
    (sieve : ∀ n : ℕ, 1 ≤ n → n ≤ t*(t-1) →
      (D 6 (64*t-1)).Coprime ((2^64)^n-1))
    (hc : ¬ (D 6 (64*t-1)).Prime) :
    let p := D 6 (64*t-1)
    ∃ a : ℕ, t*(t-1)+1 < a ∧ a*a ≤ p ∧ ¬ a^(p-1) ≡ 1 [MOD p] := by
  intro p
  let a := p.minFac
  have big : 1 < p := lt_of_le_of_lt (Nat.one_le_pow _ _ (by decide)) (size t ht)
  have prime : a.Prime := Nat.minFac_prime big.ne'
  have div : a ∣ p := Nat.minFac_dvd p
  have ha := prime.one_lt
  have small : a*a ≤ p := by rw [← sq]; exact Nat.minFac_sq_le_self (by omega) hc
  have lower : t*(t-1)+1 < a := by
    by_contra! low
    have cop := (sieve (a-1) (by omega) (by omega)).of_dvd_left div
    have u := (odd_row t ht).of_dvd_right div
    have he := Nat.ModEq.pow_card_sub_one_eq_one prime (u.pow_left 64)
    have hd := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp he.symm
    exact ha.ne' (cop.eq_one_of_dvd hd)
  refine ⟨a,lower,small,fun h => ?_⟩
  have h1 := Nat.ModEq.of_dvd div h
  have h0 : a^(p-1) ≡ 0 [MOD a] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_pow (dvd_refl a) (by omega))
  have hdiv : a ∣ 1 := Nat.modEq_zero_iff_dvd.mp (h1.symm.trans h0)
  exact ha.ne' (Nat.eq_one_of_dvd_one hdiv)

-- After the finite checks, prime candidates must satisfy a short-period
-- sieve as well as the inherited and period-31 exclusions. Since p-1 has
-- odd part B^(t-1)-1, repeated squaring from x has only two ways to reach
-- one in a field. These conditions ask for a bounded Fermat witness on
-- each remaining branch. The witness need not be coprime to the modulus.

def H1 : Prop :=
  ∀ t : ℕ, 96 < t → t % 3 ≠ 0 → t % 31 ≠ 16 →
    let M := 2^20160 - 1
    let B := 2^64
    let p := D 6 (64*t-1)
    let x := B^(B^(t-1)-1)
    (B^(t % 315) + 2 + (M-B)).Coprime M →
    (∀ s : ℕ, 2 ≤ s → s < t → ¬ (D 6 (64*s-1)).totient ∣ t-s) →
    (∀ n : ℕ, 1 ≤ n → n ≤ t*(t-1) → p.Coprime (B^n-1)) →
    x ≡ 1 [MOD p] →
    ∃ a : ℕ, t*(t-1)+1 < a ∧ a*a ≤ p ∧ ¬ a^(p-1) ≡ 1 [MOD p]

def H2 : Prop :=
  ∀ t : ℕ, 96 < t → t % 3 ≠ 0 → t % 31 ≠ 16 →
    let M := 2^20160 - 1
    let B := 2^64
    let p := D 6 (64*t-1)
    let x := B^(B^(t-1)-1)
    (B^(t % 315) + 2 + (M-B)).Coprime M →
    (∀ s : ℕ, 2 ≤ s → s < t → ¬ (D 6 (64*s-1)).totient ∣ t-s) →
    (∀ n : ℕ, 1 ≤ n → n ≤ t*(t-1) → p.Coprime (B^n-1)) →
    (∃ j < 57, p ∣ x^(2^j)+1) →
    ∃ a : ℕ, t*(t-1)+1 < a ∧ a*a ≤ p ∧ ¬ a^(p-1) ≡ 1 [MOD p]

theorem main : H1 → H2 → OMA.R_oeis_a369375_R1_H1_R2.H1 := by
  intro oddCase evenCase t ht eligible modulus base cop prime
  have large : 96 < t := by
    by_contra! small
    exact initial ⟨t, by omega⟩ ht eligible cop (witness t ht prime)
  have left : t % 31 ≠ 16 := fun r => class_31 t ht r prime
  have fresh : ∀ s : ℕ, 2 ≤ s → s < t → ¬ (D 6 (64*s-1)).totient ∣ t-s :=
    fun s hs hst hd => (inherited s t hs hst hd).2 prime
  have sieve := short_sieve t ht prime
  rcases signs t ht prime with plus | minus
  · obtain ⟨a,ha,hs,h⟩ := oddCase t large eligible left cop fresh sieve plus
    exact contrary _ a prime (by omega) hs h
  · obtain ⟨a,ha,hs,h⟩ := evenCase t large eligible left cop fresh sieve minus
    exact contrary _ a prime (by omega) hs h

end OMA.R_oeis_a369375_R1_H1_R2_H1_R1
