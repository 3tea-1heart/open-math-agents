import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1

-- Credit: @ywy0728qq-eng
/-
Let p be an odd prime dividing 1+q^e. Lifting twice in the same
integer q^((p-1)*e)-1 gives the exact identity
    v_p(1+q^e) = v_p(q^(p-1)-1) + v_p(e).
Thus the second copy of p can come from the exponent or from the
Fermat congruence modulo p^2. In the first case one can divide the
exponent by p before testing divisibility. In the second case,
p dividing q+1 already forces its square to divide q+1. Otherwise
e and p-1 have a common factor, excluding all simple sources.

The sets count distinct primes rather than pairs. They can overlap
when a prime is reached from more than one source.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let P := n.primeFactors
    ((P.erase 2).filter (fun p =>
      ∃ q ∈ P, (q = 2 ∨ Odd (n.factorization q)) ∧
        p ∣ n.factorization q ∧ p ∣ 1 + q ^ (n.factorization q / p))).card ≤ A

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let P := n.primeFactors
    ((P.erase 2).filter (fun p =>
      ∃ q ∈ P, q ≠ 2 ∧ Odd (n.factorization q) ∧ p^2 ∣ q+1)).card ≤ B

def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let P := n.primeFactors
    ((P.erase 2).filter (fun p =>
      ∃ q ∈ P, (q = 2 ∨ Odd (n.factorization q)) ∧
        ¬ p ∣ n.factorization q ∧ ¬ p ∣ q+1 ∧ ¬ Nat.Coprime (n.factorization q) (p-1) ∧
        p ∣ 1 + q ^ n.factorization q ∧ p^2 ∣ q^(p-1)-1)).card ≤ C

/-- Compare the two factorizations of the exponent (p-1)*e. -/
theorem valuation {p q e : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hq : 1 < q)
    (he : 0 < e) (hit : p ∣ 1 + q^e) :
    padicValNat p (1 + q^e) = padicValNat p (q^(p-1)-1) + padicValNat p e := by
  let : Fact p.Prime := ⟨hp⟩
  have np : ¬p ∣ q := fun d =>
    hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_left (dvd_pow d he.ne')).mp hit))
  have nz : (q : ZMod p) ≠ 0 := fun h => np ((ZMod.natCast_eq_zero_iff q p).mp h)
  have fl : p ∣ q^(p-1)-1 := by
    have a : ((q^(p-1) : ℕ) : ZMod p) = 1 := by
      rw [Nat.cast_pow]
      exact ZMod.pow_card_sub_one_eq_one nz
    rw [← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff] at a
    exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq a)
  have gt : 1 < q^(p-1) := Nat.one_lt_pow (by have := hp.two_le; omega) hq
  have val := padicValNat.pow_sub_pow (hp.odd_of_ne_two h2) gt fl
    (fun d => np (hp.dvd_of_dvd_pow d)) he.ne'
  rw [one_pow] at val
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two h2
  have kp : 0 < k := by have := hp.two_le; omega
  have kn : ¬p ∣ k := fun h => by have := Nat.le_of_dvd kp h; omega
  let x := q^e
  have xg : 1 < x := Nat.one_lt_pow he.ne' hq
  have hx : p ∣ x+1 := by rw [add_comm]; exact hit
  have xm : ¬p ∣ x-1 := by
    intro h
    have hd : p ∣ 2 := (Nat.dvd_add_left h).mp (by rw [show 2+(x-1)=x+1 by omega]; exact hx)
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have fac : x^2-1 = (x+1)*(x-1) := by simpa using Nat.pow_two_sub_pow_two x 1
  have sq : p ∣ x^2-1 := by rw [fac]; exact dvd_mul_of_dvd_left hx _
  have nx : ¬p ∣ x^2 := fun h => np (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow h))
  have lift := padicValNat.pow_sub_pow (hp.odd_of_ne_two h2)
    (Nat.one_lt_pow (by decide : 2 ≠ 0) xg) sq nx kp.ne'
  have same : (x^2)^k = (q^(p-1))^e := by
    dsimp [x]
    rw [← pow_mul, ← pow_mul, ← pow_mul, show p-1 = 2*k by omega]
    ring_nf
  rw [one_pow, same, val, fac, padicValNat.mul (by omega : x+1 ≠ 0)
    (by omega : x-1 ≠ 0), padicValNat.eq_zero_of_not_dvd xm, padicValNat.eq_zero_of_not_dvd kn,
    add_zero, add_zero] at lift
  rw [add_comm 1]
  exact lift.symm

theorem square_iff {p q e : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hq : 1 < q)
    (he : 0 < e) (hit : p ∣ 1 + q^e) (no : ¬ p ∣ e) :
    p^2 ∣ 1+q^e ↔ p^2 ∣ q^(p-1)-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have gt : 1 < q^(p-1) := Nat.one_lt_pow (by have := hp.two_le; omega) hq
  rw [padicValNat_dvd_iff_le (by omega : 1+q^e ≠ 0),
    padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt gt),
    valuation hp h2 hq he hit, padicValNat.eq_zero_of_not_dvd no, add_zero]

theorem strip {p q e : ℕ} (hp : p.Prime) (hit : p ∣ 1+q^e) (d : p ∣ e) :
    p ∣ 1 + q^(e/p) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff] at hit ⊢
  push_cast at hit ⊢
  have h : (q : ZMod p)^e = (q : ZMod p)^(e/p) := by
    calc
      _ = (q : ZMod p)^(e/p*p) := by rw [Nat.div_mul_cancel d]
      _ = _ := by rw [pow_mul, ZMod.pow_card]
  rw [h] at hit
  exact hit

theorem common_factor {p q e : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (he : 0 < e) (hit : p ∣ 1+q^e) (miss : ¬p ∣ q+1) : ¬ Nat.Coprime e (p-1) := by
  let : Fact p.Prime := ⟨hp⟩
  intro cop
  have odd : Odd e := by
    apply Nat.not_even_iff_odd.mp
    intro ev
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two h2
    have h := Nat.dvd_gcd ev.two_dvd (show 2 ∣ p-1 from ⟨k, by omega⟩)
    rw [cop.gcd_eq_one] at h
    exact (by decide : ¬ (2:ℕ) ∣ 1) h
  have np : ¬p ∣ q := fun d =>
    hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_left (dvd_pow d he.ne')).mp hit))
  have nz : (q : ZMod p) ≠ 0 := fun h => np ((ZMod.natCast_eq_zero_iff q p).mp h)
  have a := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at a
  rw [add_comm] at a
  have ne : (q : ZMod p)^e = -1 := eq_neg_of_add_eq_zero_left a
  have h : orderOf (-(q : ZMod p)) ∣ e := by
    apply orderOf_dvd_of_pow_eq_one
    rw [odd.neg_pow, ne, neg_neg]
  have g := Nat.dvd_gcd h (orderOf_dvd_of_pow_eq_one
    (ZMod.pow_card_sub_one_eq_one (neg_ne_zero.mpr nz)))
  rw [cop.gcd_eq_one] at g
  have z := orderOf_dvd_iff_pow_eq_one.mp g
  rw [pow_one] at z
  apply miss
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [← z, add_neg_cancel]

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨A+B+C, ?_⟩
  intro n hn hfour P F
  let U := (P.erase 2).filter (fun p =>
      ∃ q ∈ P, (q = 2 ∨ Odd (n.factorization q)) ∧
        p ∣ n.factorization q ∧ p ∣ 1 + q ^ (n.factorization q / p))
  let V := (P.erase 2).filter (fun p =>
      ∃ q ∈ P, q ≠ 2 ∧ Odd (n.factorization q) ∧ p^2 ∣ q+1)
  let W := (P.erase 2).filter (fun p =>
      ∃ q ∈ P, (q = 2 ∨ Odd (n.factorization q)) ∧
        ¬ p ∣ n.factorization q ∧ ¬ p ∣ q+1 ∧ ¬ Nat.Coprime (n.factorization q) (p-1) ∧
        p ∣ 1 + q ^ n.factorization q ∧ p^2 ∣ q^(p-1)-1)
  have u : U.card ≤ A := hA n hn hfour
  have v : V.card ≤ B := hB n hn hfour
  have w : W.card ≤ C := hC n hn hfour
  have size : (U ∪ V ∪ W).card ≤ A+B+C :=
    (card_union_le ..).trans
      (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add u v)) w)
  apply le_trans _ size
  apply card_le_card
  intro p h
  obtain ⟨hp, q, hq, src, sq⟩ := mem_filter.mp h
  obtain ⟨h2, pn⟩ := mem_erase.mp hp
  have pp := Nat.prime_of_mem_primeFactors (show p ∈ n.primeFactors from pn)
  have qp := Nat.prime_of_mem_primeFactors (show q ∈ n.primeFactors from hq)
  have ep := qp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hq)
  have hit : p ∣ 1 + q^n.factorization q := (dvd_pow_self p (by decide : 2 ≠ 0)).trans sq
  have kind : q = 2 ∨ Odd (n.factorization q) := src.imp_right Nat.not_even_iff_odd.mp
  by_cases d : p ∣ n.factorization q
  · have pu : p ∈ U := mem_filter.mpr ⟨hp, q, hq, kind, d, strip pp hit d⟩
    exact mem_union_left _ (mem_union_left _ pu)
  have lifted := (square_iff pp h2 qp.one_lt ep hit d).mp sq
  by_cases hq1 : p ∣ q+1
  · have base : p^2 ∣ q+1 := by
      have h1 : p ∣ 1 + q^1 := by rw [pow_one, add_comm]; exact hq1
      have := (square_iff pp h2 qp.one_lt (by decide : 0 < 1) h1
        (fun h => pp.ne_one (Nat.dvd_one.mp h))).mpr lifted
      rwa [pow_one, add_comm] at this
    have ne : q ≠ 2 := by
      intro e
      have lo : 3 ≤ p := by have := pp.two_le; omega
      have := Nat.pow_le_pow_left lo 2
      have := Nat.le_of_dvd (by omega : 0 < q+1) base
      omega
    have pv : p ∈ V := mem_filter.mpr ⟨hp, q, hq, ne, kind.resolve_left ne, base⟩
    exact mem_union_left _ (mem_union_right _ pv)
  · have pw : p ∈ W := mem_filter.mpr
      ⟨hp, q, hq, kind, d, hq1, common_factor pp h2 ep hit hq1, hit, lifted⟩
    exact mem_union_right _ pw

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1
