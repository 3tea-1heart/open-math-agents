import OMAReductions.R_OeisA245212_conjecture_R1_H2_R2_H1_R1

-- Reduction OeisA245212.conjecture.R1.H2.R2.H1.R1.H2.R2 of step OeisA245212.conjecture.R1.H2.R2.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_OeisA245212_conjecture_R1_H2_R2_H1_R1_H2_R2

/-!
## Recovering a repeated prime and its exponent from the smaller cofactor

Write v⁴ = P W with P = p^e, e ≥ 8, W = w⁴ and p coprime to w.
Use A(n) = n τ(n), F(n) = ∑ d τ(d) over divisors, and S(n) = σ₁(n).
Multiplicativity converts balance to c F(P) + d S(P) = f A(P), where
c, d and f depend only on w and k. The identity (p−1)F(P) + S(P) = p A(P)
then gives b A(P) = a S(P) with

    a = |c − (p−1)d|,   b = |pc − (p−1)f|.

Simultaneous vanishing would give f = p d, impossible by parity.
A(P) > S(P) rules out c + d = f, in particular w = 1. Put t = (p−1)b.
Then pa P = (e+1)t P + a and 0 < a < t P. Euclidean division of pa
by t recovers e+1 and leaves a remainder r satisfying r P = a.
Consequently p divides c+d.

If 9 divides v, take p = 3. The bound 12 F(P) ≥ 17 A(P) forces k = 1.
H1 has just one remainder test per cofactor. Otherwise H2 only needs
k ≤ (A(W)−1)/(F(W)−A(W)) and p in the prime support of c+d.
Both tests retain the two inherited residue restrictions on the reconstructed root.

The moment product and prime-power lemmas follow the merged ancestor
OeisA245212.conjecture.R1.H2.R2, credit @anmolspace and DomTheDeveloper.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
private lemma moment_function :
    ∃ F : ArithmeticFunction ℕ, F.IsMultiplicative ∧
      ∀ n, F n = ∑ d ∈ n.divisors, d*d.divisors.card := by
  refine ⟨(ArithmeticFunction.id.pmul (σ 0))*ArithmeticFunction.zeta,
    (isMultiplicative_id.pmul isMultiplicative_sigma).mul isMultiplicative_zeta, ?_⟩
  intro n
  rw [ArithmeticFunction.mul_zeta_apply]
  simp only [pmul_apply, id_apply, sigma_zero_apply]

private lemma moment_mul (u v : ℕ) (hc : u.Coprime v) :
    (∑ d ∈ (u*v).divisors, d*d.divisors.card) =
      (∑ d ∈ u.divisors, d*d.divisors.card)*(∑ d ∈ v.divisors, d*d.divisors.card) := by
  obtain ⟨F,hF,h⟩ := moment_function
  simpa only [h] using hF.map_mul_of_coprime hc

private lemma moment_at_power (p e : ℕ) (hp : p.Prime) :
    (∑ d ∈ (p^e).divisors, d*d.divisors.card) = ∑ j ∈ range (e+1), p^j*(j+1) := by
  rw [Nat.sum_divisors_prime_pow hp]
  simp only [Nat.divisors_prime_pow hp, card_map, card_range]

private lemma weighted_gt (m : ℕ) (hm : 1 < m) :
    m*m.divisors.card < ∑ d ∈ m.divisors, d*d.divisors.card := by
  have hone := Nat.one_mem_properDivisors_iff_one_lt.mpr hm
  have hrest : 0 < ∑ d ∈ m.properDivisors, d*d.divisors.card :=
    sum_pos' (fun _ _ => Nat.zero_le _) ⟨1,hone,by simp⟩
  calc
    _ < m*m.divisors.card + ∑ d ∈ m.properDivisors, d*d.divisors.card := by omega
    _ = ∑ d ∈ insert m m.properDivisors, d*d.divisors.card := by rw [sum_insert Nat.self_notMem_properDivisors]
    _ = _ := by rw [Nat.insert_self_properDivisors (by omega)]

private lemma geom_pair (p e : ℕ) (hp : p.Prime) :
    (p-1)*σ 1 (p^e) + 1 = p*p^e ∧
    (p-1)*(∑ j ∈ (p^e).divisors, j*j.divisors.card) + σ 1 (p^e) = p * ((p^e)*(p^e).divisors.card) := by
  rw [sigma_apply_prime_pow hp, moment_at_power _ _ hp, Nat.divisors_prime_pow hp,
    card_map,card_range]
  simp only [mul_one]
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ, sum_range_succ (fun j => (p+1)^j*(j+1))]
    constructor
    · linear_combination (norm := ring) ih.1
    · linear_combination (norm := ring) ih.2

private lemma odd_sig (w : ℕ) (ho : Odd w) : Odd (σ 1 (w^4)) := by
  induction w using Nat.recOnPosPrimePosCoprime with
  | zero => simp at ho
  | one => simp
  | prime_pow p a hp ha =>
    have op := ho.of_dvd_nat (dvd_pow_self p ha.ne')
    rw [← pow_mul, sigma_apply_prime_pow hp]
    simp only [mul_one]
    have h : p ≡ 1 [MOD 2] := Nat.odd_iff.mp op
    have hsum := Nat.ModEq.sum (s := range (a*4+1)) (fun j _ ↦ h.pow j)
    simp only [one_pow,sum_const,card_range,smul_eq_mul,mul_one,Nat.ModEq] at hsum
    rw [Nat.odd_iff, hsum]
    omega
  | coprime a b _ _ hc ia ib =>
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime ((hc.pow_left 4).pow_right 4)]
    exact (ia (ho.of_dvd_nat (dvd_mul_right _ _))).mul (ib (ho.of_dvd_nat (dvd_mul_left _ _)))

private lemma linearise (m k : ℕ) (hm : 1 < m)
    (hk : k = ((m*m.divisors.card) - σ 1 m)/((∑ j ∈ m.divisors, j*j.divisors.card)-(m*m.divisors.card)))
    (h : 2^(k+1)*(((m*m.divisors.card) - σ 1 m)-k*((∑ j ∈ m.divisors, j*j.divisors.card)-(m*m.divisors.card))) =
      ((m*m.divisors.card)-σ 1 m)+((∑ j ∈ m.divisors, j*j.divisors.card)-(m*m.divisors.card))) :
    (2^(k+1)*k+1)*(∑ j ∈ m.divisors, j*j.divisors.card) + (2^(k+1)-1)*σ 1 m =
      ((2^(k+1)*k+1)+(2^(k+1)-1))*(m*m.divisors.card) := by
  have hsa : σ 1 m ≤ (m*m.divisors.card) := by
    rw [sigma_one_apply]
    calc
      _ ≤ ∑ _d ∈ m.divisors, m := sum_le_sum fun _ hd ↦ Nat.divisor_le hd
      _ = _ := by simp [mul_comm]
  have haf : (m*m.divisors.card) < (∑ j ∈ m.divisors, j*j.divisors.card) := weighted_gt m hm
  have le : k*((∑ j ∈ m.divisors, j*j.divisors.card)-(m*m.divisors.card)) ≤ (m*m.divisors.card)-σ 1 m := by
    rw [hk]; exact Nat.div_mul_le_self _ _
  have one : 1 ≤ 2^(k+1) := Nat.one_le_pow _ _ (by decide)
  zify [le,hsa,haf.le,one] at h ⊢
  linear_combination -h

/-- The geometric sum makes the power exponent a Euclidean quotient. -/
private lemma digit {p e a b : ℕ} (hp : p.Prime) (hg : 3 ≤ p) (he : 1 ≤ e)
    (ha : 0 < a) (hb : 0 < b)
    (h : b * ((p^e)*(p^e).divisors.card) = a * σ 1 (p^e)) :
    let t := (p-1)*b
    (p*a)/t = e+1 ∧ ((p*a)%t)*p^e = a ∧ p ∣ a := by
  let t := (p-1)*b
  have g := (geom_pair p e hp).1
  have ht : 0 < t := Nat.mul_pos (by omega) hb
  rw [Nat.divisors_prime_pow hp,card_map,card_range] at h
  have eq : (e+1)*t*p^e + a = p*a*p^e := by
    dsimp [t]
    linear_combination (p-1)*h + a*g
  have hpow : 0 < p^e := pow_pos hp.pos _
  have grow : e < p^e := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp.two_le e)
  have bound : e+1 < (p-1)*σ 1 (p^e) := by
    have := Nat.mul_le_mul_right (p^e) hg
    omega
  have small : a < t*p^e := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ e+1 by omega)
    calc
      a*(e+1) < a*((p-1)*σ 1 (p^e)) := Nat.mul_lt_mul_of_pos_left bound ha
      _ = t*p^e*(e+1) := by dsimp [t]; linear_combination (p-1)*h.symm
  have q : p*a/t = e+1 := by
    apply Nat.div_eq_of_lt_le
    · apply Nat.le_of_mul_le_mul_right _ hpow
      omega
    · apply lt_of_mul_lt_mul_right _ (Nat.zero_le (p^e))
      rw [add_mul, one_mul, add_mul]
      omega
  have z := Nat.div_add_mod (p*a) t
  rw [q,mul_comm t] at z
  have rem : ((p*a)%t)*p^e = a := by
    rw [← z] at eq
    rw [add_mul ((e+1)*t) _ (p^e)] at eq
    omega
  exact ⟨q,rem,rem ▸ (dvd_mul_of_dvd_right (dvd_pow_self p (by omega : e ≠ 0)) _)⟩

private lemma rearrange {p e c d f : ℕ} (hp : p.Prime)
    (h : c*(∑ j ∈ (p^e).divisors, j*j.divisors.card)+d*σ 1 (p^e) = f*((p^e)*(p^e).divisors.card)) :
    (p-1)*f*((p^e)*(p^e).divisors.card)+c*σ 1 (p^e) =
      p*c*((p^e)*(p^e).divisors.card)+(p-1)*d*σ 1 (p^e) := by
  linear_combination (p-1)*h.symm + c*(geom_pair p e hp).2

private lemma orient {p e u v m n : ℕ}
    (hp : p.Prime) (hg : 3 ≤ p) (he : 1 ≤ e)
    (h : u * ((p^e)*(p^e).divisors.card) + m * σ 1 (p^e) =
      v * ((p^e)*(p^e).divisors.card) + n * σ 1 (p^e))
    (hu : v < u) :
    m < n ∧ u-v < n-m ∧
    (u-v)*((p^e)*(p^e).divisors.card) = (n-m)*σ 1 (p^e) := by
  have hA : ((p^e)*(p^e).divisors.card) = p^e*(e+1) := by
    rw [Nat.divisors_prime_pow hp, card_map,card_range]
  have ha : 0 < ((p^e)*(p^e).divisors.card) := by rw [hA]; positivity
  have hnm : m < n := by
    by_contra! hle
    exact (Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hu ha)
      (Nat.mul_le_mul_right (σ 1 (p^e)) hle)).ne h.symm
  have hb : (u-v)*((p^e)*(p^e).divisors.card) = (n-m)*σ 1 (p^e) := by
    rw [Nat.sub_mul,Nat.sub_mul]
    omega
  have hlt : σ 1 (p^e) < ((p^e)*(p^e).divisors.card) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (p-1))
    have h1 := (geom_pair p e hp).1
    have h2 : p ≤ (p-1)*(e+1) := by
      have := Nat.mul_le_mul_left (p-1) (show 2 ≤ e+1 by omega)
      omega
    rw [hA,mul_left_comm]
    rw [mul_comm (p^e)]
    exact lt_of_lt_of_le (by omega : (p-1)*σ 1 (p^e) < p*p^e)
      (Nat.mul_le_mul_right _ h2)
  refine ⟨hnm,?_,hb⟩
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (((p^e)*(p^e).divisors.card)))
  rw [hb]
  exact Nat.mul_lt_mul_of_pos_left hlt (by omega)

/-- Parity excludes the singular case. The two differences have the same sign. -/
private lemma signs {p e c d f : ℕ} (hp : p.Prime) (hg : 3 ≤ p)
    (he : 1 ≤ e) (ho : Odd (p*d)) (hf : Even f)
    (h : c*(∑ j ∈ (p^e).divisors, j*j.divisors.card)+d*σ 1 (p^e) = f*((p^e)*(p^e).divisors.card)) :
    (c+d < f ∧ (p-1)*f < p*c ∧ (p-1)*d < c ∧
      (p*c-(p-1)*f)*((p^e)*(p^e).divisors.card) = (c-(p-1)*d)*σ 1 (p^e)) ∨
    (f < c+d ∧ p*c < (p-1)*f ∧ c < (p-1)*d ∧
      ((p-1)*f-p*c)*((p^e)*(p^e).divisors.card) = ((p-1)*d-c)*σ 1 (p^e)) := by
  have eq := rearrange hp h
  have pc : p*c = (p-1)*c+c := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  rcases lt_trichotomy ((p-1)*f) (p*c) with hlt | heq | hgt
  · obtain ⟨hd,hs,heq⟩ := orient hp hg he eq.symm hlt
    refine Or.inl ⟨?_,hlt,hd,heq⟩
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (p-1))
    rw [mul_add]
    omega
  · rw [heq] at eq
    have hs : 0 < σ 1 (p^e) := by
      have g := (geom_pair p e hp).1
      have hpow : 1 ≤ p^e := Nat.one_le_pow _ _ hp.pos
      have := Nat.mul_le_mul_left p hpow
      by_contra! hz
      rw [show σ 1 (p^e) = 0 by omega,mul_zero] at g
      omega
    have hc : c = (p-1)*d := Nat.eq_of_mul_eq_mul_right hs (Nat.add_left_cancel eq)
    rw [hc,mul_left_comm] at heq
    have : f = p*d := Nat.eq_of_mul_eq_mul_left (by omega) heq
    exact absurd (this ▸ hf : Even (p*d)) (Nat.not_even_iff_odd.mpr ho)
  · obtain ⟨hd,hs,heq⟩ := orient hp hg he eq hgt
    refine Or.inr ⟨?_,hgt,hd,heq⟩
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (p-1))
    rw [mul_add]
    omega

private lemma strict {p e c d f : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hc : 0 < c)
    (h : c*(∑ j ∈ (p^e).divisors, j*j.divisors.card) + d*σ 1 (p^e) = f*((p^e)*(p^e).divisors.card)) : c < f := by
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (((p^e)*(p^e).divisors.card)))
  have hlt : ((p^e)*(p^e).divisors.card) < (∑ j ∈ (p^e).divisors, j*j.divisors.card) :=
    weighted_gt _ (one_lt_pow₀ hp.one_lt (by omega : e ≠ 0))
  exact (Nat.mul_lt_mul_of_pos_left hlt hc).trans_le (by omega)

/-- A repeated factor of three forces the dyadic index k to be one. -/
private lemma at_three {e k t s : ℕ} (he : 8 ≤ e) (hk : 1 ≤ k) (ht : 0 < t)
    (hs : s ≤ t) (d : ℕ)
    (h : ((2^(k+1)*k+1)*t)*(∑ j ∈ (3^e).divisors, j*j.divisors.card)+d*σ 1 (3^e) =
      (((2^(k+1)*k+1)+(2^(k+1)-1))*s)*((3^e)*(3^e).divisors.card)) : k = 1 := by
  by_contra hn
  have small : 17*((2^(k+1)*k+1)+(2^(k+1)-1)) ≤ 24*(2^(k+1)*k+1) := by
    by_cases heq : k = 2
    · subst k; decide
    have h3 := Nat.mul_le_mul_left (2^(k+1)) (show 3 ≤ k by omega)
    omega
  obtain ⟨g,w⟩ := geom_pair 3 e (by decide)
  have a : 9 * 3^e ≤ ((3^e)*(3^e).divisors.card) := by
    rw [Nat.divisors_prime_pow (by decide : Nat.Prime 3),card_map,card_range]
    rw [mul_comm 9]
    exact Nat.mul_le_mul_left _ (by omega)
  have b : 17 * ((3^e)*(3^e).divisors.card) ≤ 12 * (∑ j ∈ (3^e).divisors, j*j.divisors.card) := by omega
  have ha : 0 < ((3^e)*(3^e).divisors.card) := lt_of_lt_of_le (by positivity) a
  have h1 := Nat.mul_le_mul small hs
  have h2 := Nat.mul_le_mul_left ((2^(k+1)*k+1)*t) b
  have h3 := Nat.mul_le_mul_right (((3^e)*(3^e).divisors.card)) h1
  have h4 : 0 < (2^(k+1)*k+1)*t*((3^e)*(3^e).divisors.card) := by positivity
  have h5 : (2^(k+1)*k+1)*t*(∑ j ∈ (3^e).divisors, j*j.divisors.card) ≤
      ((2^(k+1)*k+1)+(2^(k+1)-1))*s*((3^e)*(3^e).divisors.card) := by omega
  simp only [mul_assoc, mul_left_comm, mul_comm] at h2 h3 h4 h5
  nlinarith only [h2,h3,h4,h5]

private lemma wt_lower {m : ℕ} (hm : 1 < m) : 6*σ 1 m < 5*(∑ j ∈ m.divisors, j*j.divisors.card) := by
  have card {d : ℕ} (hd : 1 < d) : 2 ≤ d.divisors.card := by
    have hh : ({1,d} : Finset ℕ) ⊆ d.divisors := by
      simp only [insert_subset_iff,singleton_subset_iff,Nat.mem_divisors]
      exact ⟨⟨one_dvd _,by omega⟩,dvd_refl _,by omega⟩
    simpa [hd.ne] using card_le_card hh
  have hs : 2 * σ 1 m ≤ (∑ j ∈ m.divisors, j*j.divisors.card) + 1 := by
    rw [sigma_one_apply, mul_sum]
    have h : ∑ d ∈ m.divisors, (if d = 1 then 1 else 0 : ℕ) = 1 := by
      simp [Nat.mem_divisors, show m ≠ 0 by omega]
    conv_rhs => rhs; rw [← h]
    rw [← sum_add_distrib]
    refine sum_le_sum fun d hd => ?_
    have pos := Nat.pos_of_mem_divisors hd
    by_cases he : d = 1
    · simp [he]
    · rw [if_neg he,add_zero,mul_comm]
      exact Nat.mul_le_mul_left _ (card (by omega))
  have hl := weighted_gt m hm
  change (m*m.divisors.card) < (∑ j ∈ m.divisors, j*j.divisors.card) at hl
  have h2 : 2 ≤ (m*m.divisors.card) := by
    exact (card hm).trans (Nat.le_mul_of_pos_left _ (by omega))
  omega

/-- Recover p from a finite set, and then recover the exponent from p. -/
private lemma recover {p e c d f : ℕ} (hp : p.Prime) (hg : 3 ≤ p)
    (he : 1 ≤ e) (ho : Odd (p*d)) (hf : Even f)
    (h : c*(∑ j ∈ (p^e).divisors, j*j.divisors.card)+d*σ 1 (p^e) = f*((p^e)*(p^e).divisors.card)) :
    let a := Nat.dist c ((p-1)*d)
    let t := (p-1)*Nat.dist (p*c) ((p-1)*f)
    c+d ≠ f ∧ p ∈ (c+d).primeFactors ∧
    (p*a)/t = e+1 ∧ ((p*a)%t)*p^e = a := by
  dsimp only
  have pd : p*d = (p-1)*d+d := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  rcases signs hp hg he ho hf h with ⟨hlt,hu,hv,hb⟩ | ⟨hgt,hu,hv,hb⟩
  · rw [Nat.dist_comm c, Nat.dist_eq_sub_of_le hv.le, Nat.dist_comm (p*c),
      Nat.dist_eq_sub_of_le hu.le]
    obtain ⟨q,r,hd⟩ := digit hp hg he (Nat.sub_pos_of_lt hv) (Nat.sub_pos_of_lt hu) hb
    refine ⟨hlt.ne,Nat.mem_primeFactors.mpr ⟨hp,?_,by omega⟩,q,r⟩
    rw [show c+d=c-(p-1)*d+p*d by omega]
    exact dvd_add hd (dvd_mul_right _ _)
  · rw [Nat.dist_eq_sub_of_le hv.le,Nat.dist_eq_sub_of_le hu.le]
    obtain ⟨q,r,hd⟩ := digit hp hg he (Nat.sub_pos_of_lt hv) (Nat.sub_pos_of_lt hu) hb
    refine ⟨hgt.ne',Nat.mem_primeFactors.mpr ⟨hp,?_,by omega⟩,q,r⟩
    rw [show c+d=p*d-((p-1)*d-c) by omega]
    exact Nat.dvd_sub (dvd_mul_right _ _) hd

private lemma peel {p e w c d : ℕ} (hc : p.Coprime w)
    (h : c*(∑ j ∈ (p^e*w).divisors, j*j.divisors.card)+d*σ 1 (p^e*w) = (c+d)*((p^e*w)*(p^e*w).divisors.card)) :
    (c*(∑ j ∈ w.divisors, j*j.divisors.card))*(∑ j ∈ (p^e).divisors, j*j.divisors.card)+(d*σ 1 w)*σ 1 (p^e) = ((c+d)*(w*w.divisors.card))*((p^e)*(p^e).divisors.card) := by
  have co := hc.pow_left e
  have hw : (∑ j ∈ (p^e*w).divisors, j*j.divisors.card) = (∑ j ∈ (p^e).divisors, j*j.divisors.card)*(∑ j ∈ w.divisors, j*j.divisors.card) := moment_mul _ _ co
  rw [hw,isMultiplicative_sigma.map_mul_of_coprime co,co.card_divisors_mul] at h
  linear_combination h

/-- The smaller cofactor bounds the dyadic index. -/
private lemma cut {k t s : ℕ} (hst : s < t)
    (h : (2^(k+1)*k+1)*t < ((2^(k+1)*k+1)+(2^(k+1)-1))*s) :
    k ≤ (s-1)/(t-s) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < t-s)).mpr
  have ht : 1 ≤ 2^(k+1) := Nat.one_le_pow _ _ (by decide)
  have h1 : 2^(k+1)*k*t+t < 2^(k+1)*k*s+2^(k+1)*s := by
    rw [add_mul,one_mul,add_assoc, Nat.add_sub_of_le ht,add_mul] at h
    exact h
  have pos : 0 < 2^(k+1)*s := by
    apply Nat.mul_pos ht
    by_contra! hs
    rw [show s = 0 by omega] at h1
    simp at h1
  have h2 : k*(t-s) < s := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^(k+1)))
    rw [Nat.mul_sub, Nat.mul_sub, ← mul_assoc, ← mul_assoc]
    omega
  omega

private lemma repeat_prime {v : ℕ} (h : ¬Squarefree v) :
    ∃ p : ℕ, p.Prime ∧ p^2 ∣ v ∧ (p = 3 ∨ (5 ≤ p ∨ p = 2) ∧ ¬9 ∣ v) := by
  by_cases h3 : 9 ∣ v
  · exact ⟨3, by decide, h3, Or.inl rfl⟩
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨p,hp,hd⟩ := h
  refine ⟨p,hp,by rwa [pow_two],Or.inr ⟨?_,h3⟩⟩
  by_contra! hlt
  obtain ⟨h5,h2⟩ := hlt
  interval_cases p <;> first | exact h2 rfl | exact h3 hd | exact absurd hp (by decide)

/-- When 9 divides the root the cofactor alone determines a single test. -/
def H1 : Prop :=
  ∀ w : ℕ, Odd w → 1 < w → Nat.Coprime 3 w →
    let W := w^4
    let A := W*W.divisors.card
    let F := ∑ j ∈ W.divisors, j*j.divisors.card
    let a := 5*F - 6*σ 1 W
    let t := 2*(15*F - 16*A)
    let q := 3*a/t
    5*F < 8*A → 16*A < 15*F →
    9 ≤ q → q % 4 = 1 →
    let v := (3^(q/4)*w)
    (∀ s : ℕ, (∀ p : ℕ, p.Prime → p ∣ v^2 → p ≡ 1 [MOD 2^s]) →
          (v^2).divisors.card ≡ 1 [MOD 2^s]) ∧
        (v^2).divisors.card ≡ (if v%8=3 ∨ v%8=5 then 9 else 1) [MOD 16] →
    (3*a%t)*3^(q-1) ≠ a

/-- Away from multiples of 9 the cofactor gives a finite list of pairs (k,p). -/
def H2 : Prop :=
  ∀ w : ℕ, Odd w → 1 < w → ¬9 ∣ w →
    let W := w^4
    let A := W*W.divisors.card
    let F := ∑ j ∈ W.divisors, j*j.divisors.card
    ∀ k : ℕ, 1 ≤ k → k ≤ (A-1)/(F-A) →
    let c := (2^(k+1)*k+1)*F
    let d := (2^(k+1)-1)*σ 1 W
    let f := ((2^(k+1)*k+1)+(2^(k+1)-1))*A
    c < f → c+d ≠ f →
    ∀ p ∈ (c+d).primeFactors, 5 ≤ p → Nat.Coprime p w →
    let a := Nat.dist c ((p-1)*d)
    let t := (p-1)*Nat.dist (p*c) ((p-1)*f)
    let q := p*a/t
    9 ≤ q → q % 4 = 1 →
    let v := (p^(q/4)*w)
    (∀ s : ℕ, (∀ p : ℕ, p.Prime → p ∣ v^2 → p ≡ 1 [MOD 2^s]) →
          (v^2).divisors.card ≡ 1 [MOD 2^s]) ∧
        (v^2).divisors.card ≡ (if v%8=3 ∨ v%8=5 then 9 else 1) [MOD 16] →
    (p*a%t)*p^(q-1) ≠ a

/-- For p = 3 use the single cofactor condition. -/
lemma ternary (h1 : H1) {e w : ℕ} (hw : 1 < w) (how : Odd w)
    (hc : Nat.Coprime 3 w) (he : 8 ≤ e) (hem : 4 ∣ e) (hr : (let v := (3^(e/4)*w)
      (∀ s : ℕ, (∀ p : ℕ, p.Prime → p ∣ v^2 → p ≡ 1 [MOD 2^s]) →
            (v^2).divisors.card ≡ 1 [MOD 2^s]) ∧
          (v^2).divisors.card ≡ (if v%8=3 ∨ v%8=5 then 9 else 1) [MOD 16]))
    (h : (5*(∑ j ∈ (w^4).divisors, j*j.divisors.card))*(∑ j ∈ (3^e).divisors, j*j.divisors.card)+(3*σ 1 (w^4))*σ 1 (3^e) =
      (8*((w^4)*(w^4).divisors.card))*((3^e)*(3^e).divisors.card)) : False := by
  have hw4 : 1 < w^4 := one_lt_pow₀ hw (by decide)
  have a := wt_lower hw4
  have g := rearrange (by decide : Nat.Prime 3) h
  have lt : 16*((w^4)*(w^4).divisors.card) < 15*(∑ j ∈ (w^4).divisors, j*j.divisors.card) := by
    by_contra! hle
    have bound : 3*(5*(∑ j ∈ (w^4).divisors, j*j.divisors.card)) ≤ (3-1)*(8*((w^4)*(w^4).divisors.card)) := by omega
    have hS : 0 < σ 1 (3^e) := by
      have eq := (geom_pair 3 e (by decide)).1
      have hh : 0 < 3^e := by positivity
      omega
    have := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right (((3^e)*(3^e).divisors.card)) bound)
      (Nat.mul_lt_mul_of_pos_right
        (show (3-1)*(3*σ 1 (w^4)) < 5*(∑ j ∈ (w^4).divisors, j*j.divisors.card) by omega) hS)
    omega
  have bal : (15*(∑ j ∈ (w^4).divisors, j*j.divisors.card)-16*((w^4)*(w^4).divisors.card))*((3^e)*(3^e).divisors.card) =
      (5*(∑ j ∈ (w^4).divisors, j*j.divisors.card)-6*σ 1 (w^4))*σ 1 (3^e) := by
    rw [Nat.sub_mul,Nat.sub_mul]
    rw [show ∀ n : ℕ, 3*(5*n) = 15*n by intro n; omega,
        show ∀ n : ℕ, (3-1)*(8*n) = 16*n by intro n; omega,
        show ∀ n : ℕ, (3-1)*(3*n) = 6*n by intro n; omega] at g
    omega
  obtain ⟨q,r,_⟩ := digit (by decide : Nat.Prime 3) (by decide) (by omega)
    (Nat.sub_pos_of_lt a) (Nat.sub_pos_of_lt lt) bal
  have hlt := strict (by decide : Nat.Prime 3) (by omega) (by omega) h
  have test := h1 w how hw hc hlt lt
  rw [q] at test
  exact test (by omega) (by omega) (by rwa [show (e+1)/4 = e/4 by omega]) r

/-- Use the recovered exponent to exclude a balanced block in each range. -/
lemma exclude_block (h1 : H1) (h2 : H2) {p e w k : ℕ}
    (hp : p.Prime) (op : Odd p) (hw : Odd w) (hc : p.Coprime w)
    (he : 8 ≤ e) (hem : 4 ∣ e) (hk : 1 ≤ k)
    (hr : (let v := (p^(e/4)*w)
      (∀ s : ℕ, (∀ p : ℕ, p.Prime → p ∣ v^2 → p ≡ 1 [MOD 2^s]) →
            (v^2).divisors.card ≡ 1 [MOD 2^s]) ∧
          (v^2).divisors.card ≡ (if v%8=3 ∨ v%8=5 then 9 else 1) [MOD 16])) (casep : p = 3 ∨ 5 ≤ p ∧ ¬9 ∣ w)
    (h : ((2^(k+1)*k+1)*(∑ j ∈ (w^4).divisors, j*j.divisors.card))*(∑ j ∈ (p^e).divisors, j*j.divisors.card)+
      ((2^(k+1)-1)*σ 1 (w^4))*σ 1 (p^e) =
      (((2^(k+1)*k+1)+(2^(k+1)-1))*((w^4)*(w^4).divisors.card))*((p^e)*(p^e).divisors.card)) : False := by
  have hg : 3 ≤ p := by omega
  have hw0 : 0 < w^4 := pow_pos hw.pos _
  have A : ((w^4)*(w^4).divisors.card) ≤ (∑ j ∈ (w^4).divisors, j*j.divisors.card) := by
    have hm : w^4 ∈ (w^4).divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,hw0.ne'⟩
    exact single_le_sum (f := fun d : ℕ ↦ d*d.divisors.card) (fun _ _ ↦ Nat.zero_le _) hm
  have wtpos : 0 < (∑ j ∈ (w^4).divisors, j*j.divisors.card) := by
    by_cases hwa : 1 < w^4
    · have := wt_lower hwa
      omega
    · rw [show w^4 = 1 by omega]
      simp
  have pos : 0 < (2^(k+1)*k+1)*(∑ j ∈ (w^4).divisors, j*j.divisors.card) := Nat.mul_pos (Nat.succ_pos _) wtpos
  have tp : 1 ≤ 2^(k+1) := Nat.one_le_pow _ _ (by decide)
  have tp2 : 2^(k+1) = 2^k*2 := pow_succ _ _
  have odd : Odd (2^(k+1)-1) := Nat.odd_iff.mpr (by omega)
  have ev : Even ((2^(k+1)*k+1)+(2^(k+1)-1)) := by
    exact (show Odd (2^(k+1)*k+1) from ⟨2^k*k,by rw [tp2];ring⟩).add_odd odd
  obtain ⟨neq,pmem,q,r⟩ := recover hp hg (by omega)
    (op.mul (odd.mul (odd_sig w hw))) (ev.mul_right _) h
  have hw1 : 1 < w := by
    by_contra! hn
    have hwpos := hw.pos
    rw [show w=1 by omega] at neq
    simp at neq
  rcases casep with h3 | ⟨h5,hn⟩
  · subst p
    have hk1 := at_three he hk wtpos A _ h
    subst k
    exact ternary h1 hw1 hw hc he hem hr h
  · have hlt : ((w^4)*(w^4).divisors.card) < (∑ j ∈ (w^4).divisors, j*j.divisors.card) :=
      weighted_gt _ (one_lt_pow₀ hw1 (by decide : (4:ℕ) ≠ 0))
    have hstrict := strict hp (by omega) pos h
    have test := h2 w hw hw1 hn k hk (cut hlt hstrict) hstrict neq p pmem h5 hc
    dsimp only at test
    rw [q] at test
    exact test (by omega) (by omega) (by rwa [show (e+1)/4=e/4 by omega]) r

theorem main : H1 → H2 → OMA.R_OeisA245212_conjecture_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 v vo hv nsq hcommon hmod m A F x y k hk sol
  obtain ⟨p,hp,hd,casep⟩ := repeat_prime nsq
  let j := v.factorization p
  let w := v / p^j
  have hj : 2 ≤ j := (hp.pow_dvd_iff_le_factorization (by omega : v ≠ 0)).mp hd
  have hc : p.Coprime w := Nat.coprime_ordCompl hp (by omega)
  have hw : p^j*w=v := Nat.ordProj_mul_ordCompl_eq_self v p
  have dw : w ∣ v := ⟨p^j, by rw [mul_comm,hw]⟩
  have op := vo.of_dvd_nat (dvd_trans (dvd_pow_self p (by decide : (2:ℕ) ≠ 0)) hd)
  have case' : p = 3 ∨ 5 ≤ p ∧ ¬9 ∣ w := by
    rcases casep with h | ⟨h,h9⟩
    · exact Or.inl h
    exact Or.inr ⟨h.resolve_right (by intro h;rw [h] at op;norm_num at op),
      fun hw9 => h9 (dvd_trans hw9 dw)⟩
  have hr : (let v := (p^(j*4/4)*w)
      (∀ s : ℕ, (∀ p : ℕ, p.Prime → p ∣ v^2 → p ≡ 1 [MOD 2^s]) →
            (v^2).divisors.card ≡ 1 [MOD 2^s]) ∧
          (v^2).divisors.card ≡ (if v%8=3 ∨ v%8=5 then 9 else 1) [MOD 16]) := by
    rw [Nat.mul_div_cancel _ (by decide : (0:ℕ)<4),hw]
    exact ⟨hcommon,hmod⟩
  have h := linearise m k (one_lt_pow₀ hv (by decide : (4:ℕ) ≠ 0)) rfl sol
  have hm : m=p^(j*4)*w^4 := by rw [pow_mul,← mul_pow,hw]
  rw [hm] at h
  exact exclude_block h1 h2 hp op (vo.of_dvd_nat dw) hc (by omega) (by omega) hk hr case'
    (peel (hc.pow_right 4) h)
end OMA.R_OeisA245212_conjecture_R1_H2_R2_H1_R1_H2_R2
