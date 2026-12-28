import OMAReductions.R_oeis_a054767_R1_H2_R1_H2_R1
import Mathlib

-- Reduction oeis-a054767.R1.H2.R1.H2.R1.H1.R1 of step oeis-a054767.R1.H2.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a054767_R1_H2_R1_H2_R1_H1_R1

open Polynomial Finset

-- Bell periods via short signed sums and a natural number test.
-- The prime quotient criterion is due to Montgomery, Nahm and Wagstaff.
-- Credit to @brentglasgow and @parton69 for the ancestor reductions.
-- The Frobenius and Lucas inductions below adapt ideas in those files.
-- Related bounds by counting short products appear in Voloch, JTNB 16
-- (2004). The finite cases use the list in OEIS A214811 as input only.
-- The kernel verifies all products, primality claims and residues here.
variable {p : ℕ} [Fact p.Prime]

private lemma degree_bound : (X^p-X-1 : (ZMod p)[X]).natDegree = p := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hb : (X+1 : (ZMod p)[X]).natDegree ≤ 1 := by compute_degree!
  rw [sub_sub, natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega), natDegree_X_pow]

private lemma root_shift (i : ℕ) :
    let f := (X^p-X-1 : (ZMod p)[X])
    (AdjoinRoot.root f) ^ (p^i) = AdjoinRoot.mk f (X + C (i : ZMod p)) := by
  intro f
  have h0 : AdjoinRoot.mk f f = 0 := AdjoinRoot.mk_self
  have hr : (AdjoinRoot.root f) ^ p = AdjoinRoot.root f + 1 := by
    change AdjoinRoot.mk f (X^p-X-1) = 0 at h0
    rw [map_sub,map_sub,map_pow,map_one,AdjoinRoot.mk_X] at h0
    exact eq_add_of_sub_eq' (sub_eq_zero.mp h0)
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,pow_mul,ih,← map_pow,add_pow_char,← map_pow,ZMod.pow_card]
    rw [map_add,map_pow,AdjoinRoot.mk_X,hr]
    simp only [Nat.cast_succ,map_add,map_one,AdjoinRoot.mk_X]
    ring

private lemma shift_product (a : ZMod p → ℕ) :
    let f := (X^p-X-1 : (ZMod p)[X])
    AdjoinRoot.mk f (∏ i : ZMod p, (X + C i)^a i) =
      (AdjoinRoot.root f) ^ (∑ i : ZMod p, p ^ i.val * a i) := by
  intro f
  rw [map_prod,← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro i _
  rw [map_pow,pow_mul,root_shift (p:=p) i.val,ZMod.natCast_zmod_val]

private lemma shift_degree (a : ZMod p → ℕ) :
    (∏ i : ZMod p, (X+C i)^a i).natDegree ≤ ∑ i : ZMod p, a i := by
  refine (natDegree_prod_le _ _).trans ?_
  simp only [natDegree_pow,natDegree_X_add_C,mul_one,le_refl]

-- Small nonnegative digit sums give products of degree below p.
-- Their residues therefore determine the products, and the multiplicity
-- of each linear factor recovers its exponent.
private lemma shift_mult (a : ZMod p → ℕ) (i : ZMod p) :
    rootMultiplicity (-i) (∏ j : ZMod p, (X + C j)^a j) = a i := by
  classical
  let R := ∏ j ∈ (univ.erase i), (X+C j)^a j
  have h : R.eval (-i) ≠ 0 := by
    unfold R
    rw [eval_prod,prod_ne_zero_iff]
    intro j hj
    rw [eval_pow,eval_add,eval_X,eval_C]
    exact pow_ne_zero _ fun he => (mem_erase.mp hj).1 (neg_add_eq_zero.mp he).symm
  have hr : R ≠ 0 := fun he => h (by rw [he,eval_zero])
  have hz : rootMultiplicity (-i) R = 0 := rootMultiplicity_eq_zero h
  rw [← mul_prod_erase _ _ (mem_univ i)]
  change rootMultiplicity (-i) ((X+C i)^a i * R) = a i
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_add_C_ne_zero i)) hr),
    hz,add_zero]
  simpa only [map_neg,sub_neg_eq_add] using rootMultiplicity_X_sub_C_pow (-i) (a i)

private lemma same_digits {m : ℕ}
    (h : (X^p-X-1 : (ZMod p)[X]) ∣ X^m-1)
    (a b : ZMod p → ℕ) (ha : ∑ i, a i < p) (hb : ∑ i, b i < p)
    (hm : (∑ i : ZMod p, p ^ i.val * a i) ≡ (∑ i : ZMod p, p ^ i.val * b i) [MOD m]) :
    a = b := by
  let f := (X^p-X-1 : (ZMod p)[X])
  have hroot : (AdjoinRoot.root f)^m = 1 := by
    have he := AdjoinRoot.mk_eq_zero.mpr h
    rw [map_sub,map_pow,map_one,AdjoinRoot.mk_X,sub_eq_zero] at he
    exact he
  have hp : (∏ i : ZMod p, (X+C i)^a i) = ∏ i : ZMod p, (X+C i)^b i := by
    by_contra hne
    have hd : f ∣ (∏ i : ZMod p, (X+C i)^a i) - ∏ i : ZMod p, (X+C i)^b i := by
      apply AdjoinRoot.mk_eq_mk.mp
      rw [shift_product,shift_product]
      exact pow_eq_pow_of_modEq hm hroot
    have hb' := (natDegree_le_of_dvd hd (sub_ne_zero.mpr hne)).trans (natDegree_sub_le _ _)
    rw [show f.natDegree = p from degree_bound] at hb'
    exact hb'.not_gt (max_lt (lt_of_le_of_lt (shift_degree a) ha) (lt_of_le_of_lt (shift_degree b) hb))
  funext i
  rw [← shift_mult a i,← shift_mult b i,hp]

-- Compare two signed sums by moving negative terms across the equality.
-- The two cross sums have degree at most r+s. Disjointness then makes
-- the original positive and negative coordinates unique.
private lemma packingMap {m : ℕ} (hm : 0 < m)
    (h : (X^p-X-1 : (ZMod p)[X]) ∣ X^m-1)
    (r s : ℕ) (hrs : r + s < p) :
    ∃ B : {z : (ZMod p → ℕ) × (ZMod p → ℕ) //
      (∑ i, z.1 i) ≤ r ∧ (∑ i, z.2 i) ≤ s ∧ ∀ i, z.1 i = 0 ∨ z.2 i = 0} → ZMod m, Function.Injective B := by
  have : NeZero m := ⟨hm.ne'⟩
  let D := {z : (ZMod p → ℕ) × (ZMod p → ℕ) //
      (∑ i, z.1 i) ≤ r ∧ (∑ i, z.2 i) ≤ s ∧ ∀ i, z.1 i = 0 ∨ z.2 i = 0}
  let E := fun a : ZMod p → ℕ => ∑ i : ZMod p, p ^ i.val * a i
  let B := fun a : D => (E a.val.1 : ZMod m) - E a.val.2
  have hi : Function.Injective B := by
    rintro ⟨⟨a,b⟩,ha,hb,hab⟩ ⟨⟨c,d⟩,hc,hd,hcd⟩ he
    change (E a : ZMod m) - E b = (E c : ZMod m) - E d at he
    have hmod : E (a+d) ≡ E (c+b) [MOD m] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simp only [E,Pi.add_apply,mul_add,sum_add_distrib,Nat.cast_add]
      exact sub_eq_sub_iff_add_eq_add.mp he
    have h1 : ∑ i, (a+d) i < p := by
      simp only [Pi.add_apply,sum_add_distrib]
      exact lt_of_le_of_lt (Nat.add_le_add ha hd) hrs
    have h2 : ∑ i, (c+b) i < p := by
      simp only [Pi.add_apply,sum_add_distrib]
      exact lt_of_le_of_lt (Nat.add_le_add hc hb) hrs
    have hh := same_digits h (a+d) (c+b) h1 h2 hmod
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · change a = c
      funext i
      have heq : a i + d i = c i + b i := congrFun hh i
      have hi : a i = 0 ∨ b i = 0 := hab i
      have hj : c i = 0 ∨ d i = 0 := hcd i
      omega
    · change b = d
      funext i
      have heq : a i + d i = c i + b i := congrFun hh i
      have hi : a i = 0 ∨ b i = 0 := hab i
      have hj : c i = 0 ∨ d i = 0 := hcd i
      omega
  exact ⟨B,hi⟩

private lemma zsum (g : ℕ → ℕ) :
    (∑ x : ZMod p, g x.val) = ∑ i ∈ range p, g i := by
  symm
  refine sum_nbij' (fun x => (x : ZMod p)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ => mem_univ _
  · exact fun x _ => mem_range.mpr (ZMod.val_lt x)
  · exact fun x hx => ZMod.val_natCast_of_lt (mem_range.mp hx)
  · exact fun x _ => ZMod.natCast_zmod_val x
  · intro x hx
    rw [ZMod.val_natCast_of_lt (mem_range.mp hx)]

private lemma candidate_sum :
    (∑ i ∈ range p, p^i) = (p^p-1)/(p-1) := by
  have hp := (Fact.out : p.Prime).two_le
  have h1 : (p-1)*(∑ i ∈ range p, p^i) = p^p-1 := by
    have hg := geom_sum_mul (p : ℤ) p
    have hpos : 1 ≤ p^p := Nat.one_le_pow _ p (by omega)
    zify [show 1 ≤ p by omega,hpos]
    linarith
  rw [← h1,Nat.mul_div_cancel_left _ (by omega)]

private lemma factor_progression {q : ℕ} (hq : q.Prime)
    (hd : q ∣ (p^p-1)/(p-1)) : p ∣ q-1 := by
  have hp := (Fact.out : p.Prime)
  rw [← candidate_sum] at hd
  have : Fact q.Prime := ⟨hq⟩
  have h0 : (∑ i ∈ range p, (p : ZMod q)^i) = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ q).mpr hd
  have hpow : (p : ZMod q)^p = 1 := by
    apply sub_eq_zero.mp
    rw [← geom_sum_mul,h0,zero_mul]
  have hne : (p : ZMod q) ≠ 0 := by
    intro hz
    rw [hz,zero_pow hp.ne_zero] at hpow
    exact zero_ne_one hpow
  have h1 : (p : ZMod q) ≠ 1 := by
    intro heq
    simp only [heq,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at h0
    exact one_ne_zero h0
  have ho := orderOf_dvd_of_pow_eq_one hpow
  have heq := (Nat.dvd_prime hp).mp ho
  rcases heq with h|h
  · exact (h1 (orderOf_eq_one_iff.mp h)).elim
  · rw [← h]
    exact ZMod.orderOf_dvd_card_sub_one hne

private lemma period_pos {q : ℕ} (hq : q.Prime)
    (hd : q ∣ (p^p-1)/(p-1)) : 0 < ((p^p-1)/(p-1))/q := by
  have hp := (Fact.out : p.Prime)
  have hpos : 0 < (p^p-1)/(p-1) := by
    have hge : p ≤ p^p := Nat.le_self_pow hp.ne_zero _
    have := hp.two_le
    exact Nat.div_pos (by omega) (by omega)
  exact Nat.div_pos (Nat.le_of_dvd hpos hd) hq.pos

-- The progression for q and the packing bound leave a short range at p ≤ 11.
private lemma small_factor_certificate (p : ℕ) (hp : p.Prime) (hle : p ≤ 11) :
    let N := (p^p-1)/(p-1)
    let L := (∑ j ∈ range ((p-1-p/2)+1), p.choose j * ((p-j+p/2).choose (p/2) * (p-1-p/2).choose j))
    ∃ c : ℕ, N < L*(p*(c+1)+1) ∧ ∀ k : Fin (c+1), k.val ≠ 0 → ¬ (p*k.val+1) ∣ N := by
  have := hp.two_le
  interval_cases p <;> norm_num at hp
  · exact ⟨0,by decide +kernel⟩
  · exact ⟨0,by decide +kernel⟩
  · exact ⟨0,by decide +kernel⟩
  · exact ⟨2,by decide +kernel⟩
  · exact ⟨527,by decide +kernel⟩

private lemma large_prime {q : ℕ} (hq : q.Prime)
    (hd : q ∣ (p^p-1)/(p-1))
    (hl : (∑ j ∈ range ((p-1-p/2)+1), p.choose j * ((p-j+p/2).choose (p/2) * (p-1-p/2).choose j)) ≤ ((p^p-1)/(p-1))/q) : 11 < p := by
  by_contra! hle
  obtain ⟨c,hc,hc'⟩ := small_factor_certificate p Fact.out hle
  obtain ⟨k,hk⟩ := factor_progression hq hd
  have hqk : q = p*k+1 := by have := hq.two_le; omega
  have hkc : k < c+1 := by
    by_contra! hge
    have hu := Nat.mul_le_mul hl (show p*(c+1)+1 ≤ q from
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hge) _).trans_eq hqk.symm)
    rw [Nat.div_mul_cancel hd] at hu
    exact hc.not_ge hu
  have hk0 : k ≠ 0 := by intro h;rw [h,mul_zero,zero_add] at hqk; exact hq.ne_one hqk
  exact hc' ⟨k,hkc⟩ hk0 (hqk ▸ hd)

private lemma digit_sum (p n m : ℕ) :
    ∑ i ∈ range n, p^i * (m / p^i % p) = m % p^n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih => rw [sum_range_succ,ih,Nat.mod_pow_succ]

private lemma shift_nat (a : ℕ → ℕ) (n : ℕ) :
    let f := (X^p-X-1 : (ZMod p)[X])
    AdjoinRoot.mk f ((∏ i ∈ range n, (X + C i)^a i : ℕ[X]).map (Nat.castRingHom (ZMod p))) =
      (AdjoinRoot.root f) ^ (∑ i ∈ range n, p^i * a i) := by
  intro f
  rw [Polynomial.map_prod,map_prod,← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro i _
  rw [Polynomial.map_pow,map_pow,pow_mul,root_shift (p:=p) i,
    Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
  rfl

private lemma smaller_digits {q : ℕ} (hq : q.Prime) :
    ((p^p-1)/(p-1))/q < p^(p-1) := by
  have hp := (Fact.out : p.Prime).two_le
  have hq' := hq.two_le
  rw [Nat.div_lt_iff_lt_mul hq.pos,Nat.div_lt_iff_lt_mul (show 0 < p-1 by omega)]
  have hl : p ≤ q*(p-1) := (show p ≤ 2*(p-1) by omega).trans (Nat.mul_le_mul_right _ hq')
  have he : p^(p-1)*p = p^p := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [mul_assoc]
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left (p^(p-1)) hl)
  rw [he]
  exact Nat.sub_lt (pow_pos (by omega) _) (by omega)

-- For a multiple n of m, subtract t copies of the all-ones vector.
-- If both masses are small, uniqueness forces n = t*N.
private lemma balanced {m n : ℕ} (hn : 0 < n) (hu : n < (p^p-1)/(p-1))
    (hd : m ∣ (p^p-1)/(p-1)) (hd' : m ∣ n)
    (h : (X^p-X-1 : (ZMod p)[X]) ∣ X^m-1) (t : ℕ) :
    p ≤ ∑ i ∈ range p, (n/p^i%p-t) ∨ p ≤ ∑ i ∈ range p, (t-n/p^i%p) := by
  let d := fun i : ℕ => n / p^i % p
  let a := fun i : ZMod p => d i.val - t
  let b := fun i : ZMod p => t - d i.val
  let E := fun v : ZMod p → ℕ => ∑ i : ZMod p, p^i.val * v i
  have hpow : n < p^p := by
    have := Nat.div_le_self (p^p-1) (p-1)
    omega
  have hD : E (fun i => d i.val) = n := by
    rw [show E (fun i => d i.val) = ∑ i ∈ range p, p^i*d i
        from zsum (p:=p) (fun i => p^i*d i)]
    exact (digit_sum p p n).trans (Nat.mod_eq_of_lt hpow)
  have hT : E (fun _ => t) = (p^p-1)/(p-1)*t := by
    rw [show E (fun _ => t) = ∑ i ∈ range p, p^i*t
        from zsum (p:=p) (fun i => p^i*t),← sum_mul,candidate_sum]
  have heq : E a + E (fun _ => t) = E b + E (fun i => d i.val) := by
    unfold E
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← mul_add,← mul_add]
    congr 1
    change d i.val - t + t = t - d i.val + d i.val
    omega
  rw [hT,hD] at heq
  have hc : E a ≡ E b [MOD m] := by
    have hx := congrArg (fun u => u % m) heq
    rw [Nat.add_mod,Nat.add_mod (E b),Nat.mod_eq_zero_of_dvd hd',
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd t),add_zero,add_zero,
      Nat.mod_mod,Nat.mod_mod] at hx
    exact hx
  by_contra! hneg
  have ha : ∑ i, a i < p := (zsum (p:=p) (fun i => d i - t)).trans_lt hneg.1
  have hb : ∑ i, b i < p := (zsum (p:=p) (fun i => t - d i)).trans_lt hneg.2
  have hab := same_digits h a b ha hb hc
  rw [hab,add_right_inj] at heq
  by_cases ht : t=0
  · rw [ht,mul_zero] at heq
    omega
  · exact hu.not_ge (heq ▸ Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ht))

-- Replace X^(p+i) by X^i + X^(i+1). In the natural numbers this
-- preserves the value at b modulo b^p-b-1 and never increases the
-- value at 2. Both invariants hold for every natural polynomial.
private lemma no_carry_mod (b : ℕ) (hb : 2 ≤ b) :
    b + 1 ≡ b^p [MOD b^p-b-1] := by
  have hp := (Fact.out : p.Prime).two_le
  have hpow : b^2 ≤ b^p := Nat.pow_le_pow_right (by omega) hp
  have hle : b+1 ≤ b^p := by nlinarith
  apply (Nat.modEq_iff_dvd' hle).mpr
  rw [Nat.sub_sub]

private lemma reduce_power (n : ℕ) :
    let f := (X^p-X-1 : (ZMod p)[X])
    ∃ R : ℕ[X], R.natDegree < p ∧ R.eval 2 ≤ 2^n ∧
      (∀ b : ℕ, 2 ≤ b → R.eval b ≡ b^n [MOD b^p-b-1]) ∧
      AdjoinRoot.mk f (R.map (Nat.castRingHom (ZMod p))) = AdjoinRoot.root f ^ n := by
  intro f
  have hp := (Fact.out : p.Prime).two_le
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < p
    · refine ⟨X^n,by rwa [natDegree_X_pow],by simp,fun b _ => by simp; exact Nat.ModEq.rfl,?_⟩
      rw [Polynomial.map_pow,Polynomial.map_X,map_pow,AdjoinRoot.mk_X]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
    obtain ⟨R,hr,hs,hb,he⟩ := ih i (by omega)
    obtain ⟨S,ht,hu,hc,hg⟩ := ih (i+1) (by omega)
    refine ⟨R+S,lt_of_le_of_lt (natDegree_add_le _ _) (max_lt hr ht),?_,?_,?_⟩
    · rw [eval_add,pow_add]
      have h3 : 2^2 ≤ 2^p := Nat.pow_le_pow_right (by omega) hp
      rw [pow_succ] at hu
      nlinarith [Nat.mul_le_mul_right (2^i) h3]
    · intro b hl
      rw [eval_add,pow_add]
      refine ((hb b hl).add (hc b hl)).trans ?_
      rw [pow_succ,show b^i + b^i*b = (b+1)*b^i by ring]
      exact (no_carry_mod b hl).mul_right _
    · have hx : AdjoinRoot.root f ^ p = AdjoinRoot.root f + 1 := by
        have h0 : AdjoinRoot.mk f (X^p-X-1) = 0 := AdjoinRoot.mk_self
        rw [map_sub,map_sub,map_pow,AdjoinRoot.mk_X,map_one] at h0
        exact eq_add_of_sub_eq' (sub_eq_zero.mp h0)
      rw [Polynomial.map_add,map_add,he,hg,pow_add _ p i,hx,pow_succ]
      ring

private lemma reduce_polynomial (P : ℕ[X]) :
    let f := (X^p-X-1 : (ZMod p)[X])
    ∃ R : ℕ[X], R.natDegree < p ∧ R.eval 2 ≤ P.eval 2 ∧
      (∀ b : ℕ, 2 ≤ b → R.eval b ≡ P.eval b [MOD b^p-b-1]) ∧
      AdjoinRoot.mk f (R.map (Nat.castRingHom (ZMod p))) =
        AdjoinRoot.mk f (P.map (Nat.castRingHom (ZMod p))) := by
  intro f
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨R,hr,hs,hb,he⟩ := hp
    obtain ⟨S,ht,hu,hc,hg⟩ := hq
    refine ⟨R+S,lt_of_le_of_lt (natDegree_add_le _ _) (max_lt hr ht),?_,?_,?_⟩
    · rw [eval_add,eval_add];exact Nat.add_le_add hs hu
    · intro b hl
      rw [eval_add,eval_add]
      exact (hb b hl).add (hc b hl)
    · rw [Polynomial.map_add,Polynomial.map_add,map_add,map_add,he,hg]
  | monomial n c =>
    obtain ⟨R,hr,hs,hb,he⟩ := reduce_power (p:=p) n
    rw [← C_mul_X_pow_eq_monomial]
    refine ⟨C c * R,?_,?_,?_,?_⟩
    · exact lt_of_le_of_lt natDegree_mul_le (by rw [natDegree_C,zero_add];exact hr)
    · rw [eval_mul,eval_C,eval_mul,eval_C,eval_pow,eval_X]
      exact Nat.mul_le_mul_left c hs
    · intro b hl
      rw [eval_mul,eval_C,eval_mul,eval_C,eval_pow,eval_X]
      exact (hb b hl).mul_left c
    · rw [Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
        map_mul,map_mul,map_pow,AdjoinRoot.mk_X,he]

private lemma digits_size (R : ℕ[X]) (b : ℕ) (hd : R.natDegree < p) (hb : R.eval 2 + 2 ≤ b) :
    R.eval b < b^p-b-1 := by
  have hp := (Fact.out : p.Prime).two_le
  have hb2 : 2 ≤ b := by omega
  have hscale : R.eval b ≤ R.eval 2 * b^(p-1) := by
    rw [R.as_sum_range_C_mul_X_pow' hd]
    simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,sum_mul]
    apply sum_le_sum
    intro i hi
    have he := mem_range.mp hi
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    refine le_trans (Nat.pow_le_pow_right (show 0 < b by omega) (show i ≤ p-1 by omega)) ?_
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have he : b ≤ b^(p-1) := Nat.le_self_pow (by omega) _
  have he' : b*b^(p-1) = b^p := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have hu := Nat.mul_le_mul_right (b^(p-1)) hb
  rw [add_mul,he'] at hu
  omega

-- At b = P(2)+2 the entire reduced value fits below b^p-b-1.
-- Its constant term fits below b, so two remainders read it exactly.
private lemma constant_bound (R : ℕ[X]) :
    R.eval 0 ≤ R.eval 2 ∧ ∀ b : ℕ, R.eval b ≡ R.eval 0 [MOD b] := by
  induction R using Polynomial.induction_on' with
  | add P Q h g =>
    simp only [eval_add]
    exact ⟨Nat.add_le_add h.1 g.1,fun b => (h.2 b).add (g.2 b)⟩
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [eval_mul,eval_C,eval_X,eval_pow]
    exact ⟨Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _),fun b =>
      ((show b ≡ 0 [MOD b] by rw [Nat.ModEq,Nat.mod_self,Nat.zero_mod]).pow n).mul_left c⟩

private lemma base_test (P : ℕ[X]) {j : ℕ} (hj : j < p)
    (he : AdjoinRoot.mk (X^p-X-1 : (ZMod p)[X]) (P.map (Nat.castRingHom (ZMod p))) =
      AdjoinRoot.root (X^p-X-1 : (ZMod p)[X]) ^ j) :
    let b := P.eval 2 + 2
    P.eval b % (b^p-b-1) % b % p = (0:ℕ)^j := by
  intro b
  obtain ⟨R,hr,hs,hb,hf⟩ := reduce_polynomial (p:=p) P
  have hlt := digits_size R b hr (Nat.add_le_add_right hs 2)
  have hmod := (hb b (by unfold b;omega)).symm
  unfold Nat.ModEq at hmod
  rw [Nat.mod_eq_of_lt hlt] at hmod
  obtain ⟨h0,hz⟩ := constant_bound R
  have he0 : R.eval 0 < b := by unfold b;omega
  have hmod' := hz b
  unfold Nat.ModEq at hmod'
  rw [Nat.mod_eq_of_lt he0] at hmod'
  rw [hmod,hmod']
  have eq : R.map (Nat.castRingHom (ZMod p)) = X^j := by
    by_contra hn
    have hg : (X^p-X-1 : (ZMod p)[X]) ∣ R.map (Nat.castRingHom (ZMod p)) - X^j := by
      apply AdjoinRoot.mk_eq_mk.mp
      rw [hf,he,map_pow,AdjoinRoot.mk_X]
    have h1 := (natDegree_le_of_dvd hg (sub_ne_zero.mpr hn)).trans (natDegree_sub_le _ _)
    rw [degree_bound,natDegree_X_pow] at h1
    exact h1.not_gt (max_lt (lt_of_le_of_lt natDegree_map_le hr) hj)
  have ce : (R.eval 0 : ℕ) ≡ (0:ℕ)^j [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have he' := eval_map_apply (p:=R) (Nat.castRingHom (ZMod p)) 0
    rw [eq,eval_pow,eval_X,map_zero] at he'
    exact he'.symm.trans (by rw [Nat.cast_pow,Nat.cast_zero])
  have hp := (Fact.out : p.Prime).two_le
  have hc : (0:ℕ)^j < p := by cases j <;> simp <;> omega
  exact Eq.trans ce (Nat.mod_eq_of_lt hc)

-- After the Frobenius shifts, X^m becomes a product of linear factors.
-- If m is a period, multiplying this product by X^j and reducing must
-- return the constant term of X^j modulo p, for each j below p.
private lemma integer_test {m : ℕ} (hm : m < p^(p-1))
    (h : (X^p-X-1 : (ZMod p)[X]) ∣ X^m-1)
    (j : ℕ) (hj : j < p) :
    let V := fun x : ℕ => x^j * ∏ i ∈ range (p-1), (x+i)^(m/p^i%p)
    let b := V 2 + 2
    V b % (b^p-b-1) % b % p = (0:ℕ)^j := by
  intro V b
  let P := (X^j * ∏ i ∈ range (p-1), (X+C i)^(m/p^i%p) : ℕ[X])
  have he : AdjoinRoot.mk (X^p-X-1 : (ZMod p)[X]) (P.map (Nat.castRingHom (ZMod p))) =
      AdjoinRoot.root (X^p-X-1 : (ZMod p)[X]) ^ j := by
    have hroot := AdjoinRoot.mk_eq_zero.mpr h
    rw [map_sub,map_pow,map_one,AdjoinRoot.mk_X,sub_eq_zero] at hroot
    unfold P
    rw [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,map_mul,map_pow,
      AdjoinRoot.mk_X,shift_nat (p:=p) (fun i => m/p^i%p) (p-1),digit_sum,
      Nat.mod_eq_of_lt hm,hroot,mul_one]
  simpa only [V,b,P,eval_mul,eval_prod,eval_pow,eval_X,eval_add,eval_C] using base_test P hj he

-- Use the natural recursor to evaluate range products in closed goals.
private lemma prod_count (n : ℕ) (f : ℕ → ℕ) :
    ∏ i ∈ range n, f i = Nat.rec (motive:=fun _ => ℕ) 1 (fun i v => v * f i) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ,ih]

-- Lucas certificates for the larger fixed primes used below.
private lemma lucasCheck (n a bits : ℕ) (fs : List ℕ)
    (hf : n-1 = fs.prod) (ha : ∀ q ∈ fs, Nat.Prime q) (hn : n-1 < 2^bits) :
    let F : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ g k => let u := g (k/2)
                    if k%2=0 then (u*u)%n else (u*u*a)%n)
    F bits (n-1) = 1 → (∀ q ∈ fs, F bits ((n-1)/q) % n ≠ 1 % n) → n.Prime := by
  intro F h0 hh
  have hmem (q : ℕ) (hq : Nat.Prime q) (h : q ∣ n-1) : q ∈ fs := by
    rw [hf] at h
    suffices ∀ l : List ℕ, (∀ u ∈ l, Nat.Prime u) → q ∣ l.prod → q ∈ l from this fs ha h
    intro l
    induction l with
    | nil =>
      intro _ hh
      exact (hq.ne_one (Nat.dvd_one.mp hh)).elim
    | cons x xs ih =>
      intro hh hd
      rcases hq.dvd_mul.mp hd with h1|h2
      · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hh x (by simp))).mp h1))
      · exact List.mem_cons.mpr (Or.inr (ih (fun z hz => hh z (List.mem_cons_of_mem x hz)) h2))
  have power (t k : ℕ) (h : k < 2^t) : ((F t k : ℕ) : ZMod n) = (a : ZMod n)^k := by
    induction t generalizing k with
    | zero =>
      have he : k = 0 := by simpa using h
      subst k
      change ((1 : ℕ) : ZMod n) = a^0
      simp
    | succ t ih =>
      rw [pow_succ] at h
      have hc := ih (k/2) (by omega)
      change ((if k%2=0 then (F t (k/2) * F t (k/2))%n else
        (F t (k/2)*F t (k/2)*a)%n : ℕ) : ZMod n) = _
      split
      · rw [ZMod.natCast_mod,Nat.cast_mul,hc,← pow_add]
        congr 1
        omega
      · rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,hc,← pow_add]
        rw [← pow_succ]
        congr 1
        omega
  apply lucas_primality n (a : ZMod n)
  · rw [← power _ _ hn,h0,Nat.cast_one]
  · intro q hq hd he
    have hl := lt_of_le_of_lt (Nat.div_le_self (n-1) q) hn
    rw [← power _ _ hl] at he
    apply hh q (hmem q hq hd)
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa using he

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private lemma prime_109912203092239643840221 : Nat.Prime 109912203092239643840221 := by
  let fs : List ℕ := [19,2,2,5,3,127,7,7,7,3,523,29989,199,236377]
  apply lucasCheck _ 10 77 fs (by decide +kernel) _ (by decide +kernel)
  · decide +kernel
  · intro q hq
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · intro q hq
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

set_option maxRecDepth 65000 in
set_option maxHeartbeats 900000 in
private lemma last17 : Nat.Prime 2699538733 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 700000 in
private lemma prime_831603031789 : Nat.Prime 831603031789 := by
  let fs : List ℕ := [2,2,3,23,83,36301861]
  apply lucasCheck _ 10 77 fs (by decide +kernel) _ (by decide +kernel)
  · decide +kernel
  · intro q hq
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · intro q hq
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 700000 in
private lemma prime_1920647391913 : Nat.Prime 1920647391913 := by
  let fs : List ℕ := [2,2,2,3,3,23,983,1179869]
  apply lucasCheck _ 10 77 fs (by decide +kernel) _ (by decide +kernel)
  · decide +kernel
  · intro q hq
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · intro q hq
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private lemma prime_880374069121 : Nat.Prime 880374069121 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,3,5,7,13,23,31,37,191]
  apply lucasCheck _ 11 41 fs (by decide +kernel) _ (by decide +kernel)
  · decide +kernel
  · intro q hq
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · intro q hq
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private lemma prime_568972471024107865287021434301977158534824481 : Nat.Prime 568972471024107865287021434301977158534824481 := by
  let fs : List ℕ := [31,2,2,2,2,2,3,331,7,7,19,5,11,17351,41,21821,2521,327412201,880374069121]
  apply lucasCheck _ 26 149 fs (by decide +kernel) _ (by decide +kernel)
  · decide +kernel
  · intro q hq
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · intro q hq
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact prime_880374069121 | norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private lemma prime_15304377863 : Nat.Prime 15304377863 := by
  let fs : List ℕ := [2,269,28446799]
  apply lucasCheck _ 5 34 fs (by decide +kernel) _ (by decide +kernel)
  · decide +kernel
  · intro q hq
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
  · intro q hq
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private lemma prime_10192715656759 : Nat.Prime 10192715656759 := by
  let fs : List ℕ := [2,3,3,37,15304377863]
  apply lucasCheck _ 3 44 fs (by decide +kernel) _ (by decide +kernel)
  · decide +kernel
  · intro q hq
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · intro q hq
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact prime_15304377863 | norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private lemma prime_41903425553544839998158239 : Nat.Prime 41903425553544839998158239 := by
  let fs : List ℕ := [2,31,37,6679,25523,1219721,87852161]
  apply lucasCheck _ 7 86 fs (by decide +kernel) _ (by decide +kernel)
  · decide +kernel
  · intro q hq
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · intro q hq
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

-- A single shift j = 1 detects every remaining case through p = 37
-- except at 19 and 31, where the candidate itself is certified prime.
set_option maxRecDepth 65000 in
set_option maxHeartbeats 1200000 in
private lemma witnesses_13 (p q : ℕ) (hp : p=13) (hq : q.Prime)
    (hd : q ∣ (p^p-1)/(p-1))
    (hl : (∑ j ∈ range ((p-1-p/2)+1), p.choose j * ((p-j+p/2).choose (p/2) * (p-1-p/2).choose j)) ≤ ((p^p-1)/(p-1))/q)
    : let m := ((p^p-1)/(p-1))/q
    let V := fun x : ℕ => x * ∏ i ∈ range (p-1), (x+i)^(m/p^i%p)
    let b := V 2 + 2
    V b % (b^p-b-1) % b % p ≠ 0 := by
  subst p
  have he : (13^13-1)/(13-1) = 53*264031*1803647 := by decide +kernel
  change (∑ j ∈ range 7, (13 : ℕ).choose j * ((13-j+6).choose 6 * (6 : ℕ).choose j)) ≤
      ((13^13-1)/(13-1))/q at hl
  have hc : (∑ j ∈ range 7, (13 : ℕ).choose j * ((13-j+6).choose 6 * (6 : ℕ).choose j)) =
      141573251 := by decide +kernel
  rw [hc] at hl
  have hb := Nat.mul_le_mul_right q hl
  rw [Nat.div_mul_cancel hd,he] at hb
  rw [he] at hd
  rcases hq.dvd_mul.mp hd with h|h
  · rcases hq.dvd_mul.mp h with h|h
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 53)).mp h
      subst q
      simp only [prod_count]
      decide +kernel
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 264031)).mp h
      omega
  · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1803647)).mp h
    omega

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1200000 in
private lemma witnesses_17 (p q : ℕ) (hp : p=17) (hq : q.Prime)
    (hd : q ∣ (p^p-1)/(p-1))
    (hl : (∑ j ∈ range ((p-1-p/2)+1), p.choose j * ((p-j+p/2).choose (p/2) * (p-1-p/2).choose j)) ≤ ((p^p-1)/(p-1))/q)
    : let m := ((p^p-1)/(p-1))/q
    let V := fun x : ℕ => x * ∏ i ∈ range (p-1), (x+i)^(m/p^i%p)
    let b := V 2 + 2
    V b % (b^p-b-1) % b % p ≠ 0 := by
  subst p
  have he : (17^17-1)/(17-1) = 10949*1749233*2699538733 := by decide +kernel
  change (∑ j ∈ range 9, (17 : ℕ).choose j * ((17-j+8).choose 8 * (8 : ℕ).choose j)) ≤
      ((17^17-1)/(17-1))/q at hl
  have hc : (∑ j ∈ range 9, (17 : ℕ).choose j * ((17-j+8).choose 8 * (8 : ℕ).choose j)) =
      125288929171 := by decide +kernel
  rw [hc] at hl
  have hb := Nat.mul_le_mul_right q hl
  rw [Nat.div_mul_cancel hd,he] at hb
  rw [he] at hd
  rcases hq.dvd_mul.mp hd with h|h
  · rcases hq.dvd_mul.mp h with h|h
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 10949)).mp h
      subst q
      simp only [prod_count]
      decide +kernel
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1749233)).mp h
      subst q
      simp only [prod_count]
      decide +kernel
  · have hq' := (Nat.prime_dvd_prime_iff_eq hq last17).mp h
    omega

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1200000 in
private lemma witnesses_23 (p q : ℕ) (hp : p=23) (hq : q.Prime)
    (hd : q ∣ (p^p-1)/(p-1))
    : let m := ((p^p-1)/(p-1))/q
    let V := fun x : ℕ => x * ∏ i ∈ range (p-1), (x+i)^(m/p^i%p)
    let b := V 2 + 2
    V b % (b^p-b-1) % b % p ≠ 0 := by
  subst p
  have he : (23^23-1)/(23-1) = 461*1289*831603031789*1920647391913 := by decide +kernel
  rw [he] at hd
  rcases hq.dvd_mul.mp hd with h|h
  · rcases hq.dvd_mul.mp h with h|h
    · rcases hq.dvd_mul.mp h with h|h
      · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 461)).mp h
        subst q
        simp only [prod_count]
        decide +kernel
      · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1289)).mp h
        subst q
        simp only [prod_count]
        decide +kernel
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq prime_831603031789).mp h
      subst q
      simp only [prod_count]
      decide +kernel
  · have hq' := (Nat.prime_dvd_prime_iff_eq hq prime_1920647391913).mp h
    subst q
    simp only [prod_count]
    decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1200000 in
private lemma witnesses_29 (p q : ℕ) (hp : p=29) (hq : q.Prime)
    (hd : q ∣ (p^p-1)/(p-1))
    : let m := ((p^p-1)/(p-1))/q
    let V := fun x : ℕ => x * ∏ i ∈ range (p-1), (x+i)^(m/p^i%p)
    let b := V 2 + 2
    V b % (b^p-b-1) % b % p ≠ 0 := by
  subst p
  have he : (29^29-1)/(29-1) = 59*16763*84449*2428577*14111459*58320973*549334763 := by decide +kernel
  rw [he] at hd
  rcases hq.dvd_mul.mp hd with h|h
  · rcases hq.dvd_mul.mp h with h|h
    · rcases hq.dvd_mul.mp h with h|h
      · rcases hq.dvd_mul.mp h with h|h
        · rcases hq.dvd_mul.mp h with h|h
          · rcases hq.dvd_mul.mp h with h|h
            · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 59)).mp h
              subst q
              simp only [prod_count]
              decide +kernel
            · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 16763)).mp h
              subst q
              simp only [prod_count]
              decide +kernel
          · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 84449)).mp h
            subst q
            simp only [prod_count]
            decide +kernel
        · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2428577)).mp h
          subst q
          simp only [prod_count]
          decide +kernel
      · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 14111459)).mp h
        subst q
        simp only [prod_count]
        decide +kernel
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 58320973)).mp h
      subst q
      simp only [prod_count]
      decide +kernel
  · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 549334763)).mp h
    subst q
    simp only [prod_count]
    decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1200000 in
private lemma witnesses_37 (p q : ℕ) (hp : p=37) (hq : q.Prime)
    (hd : q ∣ (p^p-1)/(p-1))
    : let m := ((p^p-1)/(p-1))/q
    let V := fun x : ℕ => x * ∏ i ∈ range (p-1), (x+i)^(m/p^i%p)
    let b := V 2 + 2
    V b % (b^p-b-1) % b % p ≠ 0 := by
  subst p
  have he : (37^37-1)/(37-1) = 149*1999*7993*16651*17317*10192715656759*41903425553544839998158239 := by decide +kernel
  rw [he] at hd
  rcases hq.dvd_mul.mp hd with h|h
  · rcases hq.dvd_mul.mp h with h|h
    · rcases hq.dvd_mul.mp h with h|h
      · rcases hq.dvd_mul.mp h with h|h
        · rcases hq.dvd_mul.mp h with h|h
          · rcases hq.dvd_mul.mp h with h|h
            · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 149)).mp h
              subst q
              simp only [prod_count]
              decide +kernel
            · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1999)).mp h
              subst q
              simp only [prod_count]
              decide +kernel
          · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7993)).mp h
            subst q
            simp only [prod_count]
            decide +kernel
        · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 16651)).mp h
          subst q
          simp only [prod_count]
          decide +kernel
      · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17317)).mp h
        subst q
        simp only [prod_count]
        decide +kernel
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq prime_10192715656759).mp h
      subst q
      simp only [prod_count]
      decide +kernel
  · have hq' := (Nat.prime_dvd_prime_iff_eq hq prime_41903425553544839998158239).mp h
    subst q
    simp only [prod_count]
    decide +kernel

private lemma prime_size19 {q : ℕ} (hq : q.Prime)
    (hd : q ∣ (p^p-1)/(p-1)) (hp : p=19)
    (hl : (∑ j ∈ range ((p-1-p/2)+1), p.choose j * ((p-j+p/2).choose (p/2) * (p-1-p/2).choose j)) ≤ ((p^p-1)/(p-1))/q) : False := by
  subst p
  have h : Nat.Prime ((19^19-1)/(19-1)) := by
    rw [show (19^19-1)/(19-1) = 109912203092239643840221 by decide +kernel]
    exact prime_109912203092239643840221
  have he := (Nat.prime_dvd_prime_iff_eq hq h).mp hd
  rw [he,Nat.div_self h.pos] at hl
  exact (by decide +kernel : ¬ (∑ j ∈ range (((19:ℕ)-1-(19:ℕ)/2)+1), (19:ℕ).choose j * (((19:ℕ)-j+(19:ℕ)/2).choose ((19:ℕ)/2) * ((19:ℕ)-1-(19:ℕ)/2).choose j)) ≤ 1) hl

private lemma prime_size31 {q : ℕ} (hq : q.Prime)
    (hd : q ∣ (p^p-1)/(p-1)) (hp : p=31)
    (hl : (∑ j ∈ range ((p-1-p/2)+1), p.choose j * ((p-j+p/2).choose (p/2) * (p-1-p/2).choose j)) ≤ ((p^p-1)/(p-1))/q) : False := by
  subst p
  have h : Nat.Prime ((31^31-1)/(31-1)) := by
    rw [show (31^31-1)/(31-1) = 568972471024107865287021434301977158534824481 by decide +kernel]
    exact prime_568972471024107865287021434301977158534824481
  have he := (Nat.prime_dvd_prime_iff_eq hq h).mp hd
  rw [he,Nat.div_self h.pos] at hl
  exact (by decide +kernel : ¬ (∑ j ∈ range (((31:ℕ)-1-(31:ℕ)/2)+1), (31:ℕ).choose j * (((31:ℕ)-j+(31:ℕ)/2).choose ((31:ℕ)/2) * ((31:ℕ)-1-(31:ℕ)/2).choose j)) ≤ 1) hl

private lemma surviving {q : ℕ} (hq : q.Prime)
    (hd : q ∣ (p^p-1)/(p-1))
    (hl : (∑ j ∈ range ((p-1-p/2)+1), p.choose j * ((p-j+p/2).choose (p/2) * (p-1-p/2).choose j)) ≤ ((p^p-1)/(p-1))/q)
    (h : (X^p-X-1 : (ZMod p)[X]) ∣ X^(((p^p-1)/(p-1))/q)-1) :
    37 < p := by
  have h11 := large_prime hq hd hl
  by_contra! hle
  have hp := (Fact.out : p.Prime)
  have hcases : p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 := by
    interval_cases p <;> norm_num at hp <;> norm_num
  have h1 := integer_test (smaller_digits hq) h 1 (by omega)
  simp only [pow_one] at h1
  rcases hcases with he|he|he|he|he|he|he
  · exact witnesses_13 p q he hq hd hl h1
  · exact witnesses_17 p q he hq hd hl h1
  · exact prime_size19 hq hd he hl
  · exact witnesses_23 p q he hq hd h1
  · exact witnesses_29 p q he hq hd h1
  · exact prime_size31 hq hd he hl
  · exact witnesses_37 p q he hq hd h1

-- A count of pairs of nonnegative vectors with disjoint supports.
def H1 : Prop :=
  ∀ (α : Type) [Fintype α] (r s : ℕ),
    (∑ j ∈ range (s+1), (Fintype.card α).choose j *
       ((Fintype.card α - j + r).choose r * s.choose j)) ≤
      Nat.card {z : (α → ℕ) × (α → ℕ) //
        (∑ i, z.1 i) ≤ r ∧ (∑ i, z.2 i) ≤ s ∧ ∀ i, z.1 i = 0 ∨ z.2 i = 0}

-- A single residue test on ordinary natural numbers for larger primes.
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 37 < p → p ≠ 181 →
    ∀ q : ℕ, q.Prime → q ∣ (p^p-1)/(p-1) → p ∣ q-1 →
    let N := (p^p-1)/(p-1)
    let m := N/q
    let r := p/2
    let s := p-1-r
    (∑ j ∈ range (s+1), p.choose j * ((p-j+r).choose r * s.choose j)) ≤ m →
    (∀ n : ℕ, 0 < n → n < N → m ∣ n → ∀ t : ℕ,
      p ≤ ∑ i ∈ range p, (n/p^i%p-t) ∨ p ≤ ∑ i ∈ range p, (t-n/p^i%p)) →
    ∃ j : ℕ, j < p ∧
      let V := fun x : ℕ => x^j * ∏ i ∈ range (p-1), (x+i)^(m/p^i%p)
      let b := V 2 + 2
      V b % (b^p-b-1) % b % p ≠ (0:ℕ)^j

theorem main : H1 → H2 → OMA.R_oeis_a054767_R1_H2_R1_H2_R1.H1 := by
  intro hcount hw p hp he q hq hd h
  let : Fact p.Prime := ⟨hp⟩
  let N := (p^p-1)/(p-1)
  let m := N/q
  let r := p/2
  let s := p-1-r
  have hm : 0 < m := period_pos hq hd
  have : NeZero m := ⟨hm.ne'⟩
  have hrs : r+s < p := by
    have := hp.two_le
    unfold s r
    omega
  obtain ⟨B,hB⟩ := packingMap hm h r s hrs
  have hl := (hcount (ZMod p) r s).trans (Nat.card_le_card_of_injective B hB)
  rw [ZMod.card,Nat.card_zmod] at hl
  have hlarge := surviving hq hd hl h
  have hdiv : m ∣ N := ⟨q,(Nat.div_mul_cancel hd).symm⟩
  obtain ⟨j,hj,hne⟩ := hw p hp hlarge he q hq hd (factor_progression hq hd) hl
    (fun _ hn hu hd' => balanced hn hu hdiv hd' h)
  exact hne (integer_test (smaller_digits hq) h j hj)
end OMA.R_oeis_a054767_R1_H2_R1_H2_R1_H1_R1
