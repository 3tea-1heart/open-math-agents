import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1_H3_R1

-- Credit: @ywy0728qq-eng
/-
Consider a source q^e with e = d*m, d even, p dividing m and
p dividing q^d+1 just once. Put x = q^d. There must be a prime r
dividing x^p+1 but not x+1. Otherwise lifting at every old odd prime
and checking the valuation at 2 would force x^p+1 to divide p*(x+1).
The order of -x modulo r is exactly p. Thus p divides r-1, and r
is a larger prime of n, itself 1 modulo 4.

Select one such r for each p. H1 bounds pairwise disjoint edges.
H2 bounds edges with the same endpoint. Keeping the least remaining
source and removing all conflicts loses at most B+1 sources per edge.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1

open Finset OMA.R_Erdos1052_erdos_1052_R2

open scoped Classical in
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let P := n.primeFactors
    let E := fun p r : ℕ =>
      p ∈ P ∧ p % 4 = 1 ∧ r ∈ P ∧ r % 4 = 1 ∧ p < r ∧ p ∣ r-1 ∧
      ∃ q ∈ P, q ≠ 2 ∧ ∃ d m : ℕ, 0 < d ∧ Even d ∧ Odd m ∧
        n.factorization q = d*m ∧ p ∣ m ∧ 2*d ∣ p-1 ∧
        orderOf (q : ZMod p) = 2*d ∧ p ∣ q^d+1 ∧ ¬ p^2 ∣ q^d+1 ∧
        r ∣ 1+q^(d*p) ∧ ¬ r ∣ q^d+1 ∧ orderOf (-((q^d : ℕ) : ZMod r)) = p
    ∀ S : Finset ℕ, ∀ f : ℕ → ℕ, (∀ p ∈ S, E p (f p)) →
      Set.InjOn f ↑S → (∀ p ∈ S, f p ∉ S) → S.card ≤ A

open scoped Classical in
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let P := n.primeFactors
    let E := fun p r : ℕ =>
      p ∈ P ∧ p % 4 = 1 ∧ r ∈ P ∧ r % 4 = 1 ∧ p < r ∧ p ∣ r-1 ∧
      ∃ q ∈ P, q ≠ 2 ∧ ∃ d m : ℕ, 0 < d ∧ Even d ∧ Odd m ∧
        n.factorization q = d*m ∧ p ∣ m ∧ 2*d ∣ p-1 ∧
        orderOf (q : ZMod p) = 2*d ∧ p ∣ q^d+1 ∧ ¬ p^2 ∣ q^d+1 ∧
        r ∣ 1+q^(d*p) ∧ ¬ r ∣ q^d+1 ∧ orderOf (-((q^d : ℕ) : ZMod r)) = p
    ∀ r ∈ P, ∀ S : Finset ℕ, (∀ p ∈ S, E p r) → S.card ≤ B

/-- A new prime must enter on raising an odd square to an odd prime power. -/
theorem fresh_prime {p q d : ℕ} (pp : p.Prime) (p2 : p ≠ 2)
    (qp : q.Prime) (q2 : q ≠ 2) (dp : 0 < d) (de : Even d) (hit : p ∣ q^d+1) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ 1+q^(d*p) ∧ ¬ r ∣ q^d+1 := by
  let x := q^d
  have po := pp.odd_of_ne_two p2
  have x3 : 3 ≤ x := by
    have le : q ≤ x := by
      simpa using (Nat.pow_le_pow_right qp.pos dp : q^1 ≤ q^d)
    have := qp.two_le
    omega
  have hi : p ≤ x+1 := Nat.le_of_dvd (by omega : 0 < x+1) hit
  have sq : ∃ a : ℕ, Odd a ∧ x = a^2 := by
    obtain ⟨k, hk⟩ := de
    exact ⟨q^k, (qp.odd_of_ne_two q2).pow, by dsimp [x]; rw [hk, pow_add, pow_two]⟩
  obtain ⟨a, ao, ax⟩ := sq
  have b2 : (x+1).factorization 2 = 1 := by
    rw [ax, add_comm]
    exact OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1.one_add_square_two _ ao
  have a2 : (1+q^(d*p)).factorization 2 = 1 := by
    rw [pow_mul, show q^d = a^2 from ax, ← pow_mul, mul_comm 2 p, pow_mul]
    exact OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1.one_add_square_two _ ao.pow
  by_contra bad
  have div : 1+q^(d*p) ∣ p*(x+1) := by
    apply (Nat.factorization_le_iff_dvd (by omega : 1+q^(d*p) ≠ 0)
      (mul_ne_zero pp.ne_zero (by omega : x+1 ≠ 0))).mp
    intro r
    rw [Nat.factorization_mul pp.ne_zero (by omega : x+1 ≠ 0), Finsupp.add_apply]
    by_cases rt : r = 2
    · rw [rt, a2, b2]
      omega
    by_cases rp : r.Prime
    · by_cases dr : r ∣ 1+q^(d*p)
      · have old : r ∣ q^d+1 := by
          by_contra h
          exact bad ⟨r, rp, rt, dr, h⟩
        have val := OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1_H3_R1.lift_value rp rt old po
        rw [Nat.factorization_def _ rp, Nat.factorization_def _ rp,
          Nat.factorization_def _ rp, val, add_comm (padicValNat r p)]
      · rw [Nat.factorization_eq_zero_of_not_dvd dr]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ rp]
      exact Nat.zero_le _
  have le := Nat.le_of_dvd (mul_pos pp.pos (by omega : 0 < x+1)) div
  rw [pow_mul] at le
  change 1 + x^p ≤ p*(x+1) at le
  have p3 : 3 ≤ p := by have := pp.two_le; omega
  have step := Nat.pow_le_pow_right (by omega : 0 < x) p3
  have mono := Nat.mul_le_mul_right (x+1) hi
  have pos : 0 < x*(x-2)*(x+1) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have aux : x-2+2 = x := by omega
  nlinarith [congrArg (fun t => x*t*(x+1)) aux]

/-- The prime exponent is recovered from the order at the new prime. -/
theorem exact_order {p x r : ℕ} (pp : p.Prime) (po : Odd p) (rp : r.Prime)
    (div : r ∣ 1+x^p) (fresh : ¬ r ∣ x+1) :
    orderOf (-(x : ZMod r)) = p ∧ p ∣ r-1 := by
  let : Fact r.Prime := ⟨rp⟩
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at h
  rw [add_comm] at h
  have pow : (-(x : ZMod r))^p = 1 := by
    rw [po.neg_pow, eq_neg_of_add_eq_zero_left h, neg_neg]
  have ord : orderOf (-(x : ZMod r)) = p := by
    rcases (Nat.dvd_prime pp).mp (orderOf_dvd_of_pow_eq_one pow) with e|e
    · have hh := pow_orderOf_eq_one (-(x : ZMod r))
      rw [e, pow_one] at hh
      apply False.elim
      apply fresh
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [← hh, add_neg_cancel]
    · exact e
  have nz : -(x : ZMod r) ≠ 0 := by
    intro h0
    rw [h0, zero_pow pp.ne_zero] at pow
    exact zero_ne_one pow
  exact ⟨ord, ord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)⟩

/-- Greedy extraction for a map whose edges go strictly upwards. -/
theorem extract_matching (S : Finset ℕ) (f : ℕ → ℕ) (B : ℕ) :
    (∀ p ∈ S, p < f p) →
    (∀ p ∈ S, (S.filter (fun t => f t = f p)).card ≤ B) →
    ∃ D ⊆ S, Set.InjOn f ↑D ∧ (∀ p ∈ D, f p ∉ D) ∧ S.card ≤ D.card * (B+1) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro up cap
    by_cases h : S.Nonempty
    · let a := S.min' h
      have ha : a ∈ S := S.min'_mem h
      let X := insert (f a) (S.filter (fun t => f t = f a))
      have ax : a ∈ X := mem_insert_of_mem (mem_filter.mpr ⟨ha, rfl⟩)
      have xc : X.card ≤ B+1 := (card_insert_le ..).trans (Nat.add_le_add_right (cap a ha) 1)
      have sm : S \ X ⊂ S := (ssubset_iff_of_subset sdiff_subset).mpr
        ⟨a, ha, fun m => (mem_sdiff.mp m).2 ax⟩
      have left : S \ X ⊆ S := sdiff_subset
      have low (p : ℕ) (hp : p ∈ S \ X) :
          ((S \ X).filter (fun t => f t = f p)).card ≤ B := by
        apply le_trans _ (cap p (left hp))
        apply card_le_card
        intro t ht
        exact mem_filter.mpr ⟨left (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩
      obtain ⟨D, ds, inj, away, size⟩ := ih _ sm (fun p hp => up p (left hp)) low
      have sub : D ⊆ S := Subset.trans ds left
      have ad : a ∉ D := fun m => (mem_sdiff.mp (ds m)).2 ax
      have diff (p : ℕ) (hp : p ∈ D) : f p ≠ f a := fun he =>
        (mem_sdiff.mp (ds hp)).2 (mem_insert_of_mem (mem_filter.mpr ⟨sub hp, he⟩))
      refine ⟨insert a D, insert_subset ha sub, ?_, ?_, ?_⟩
      · intro p hp q hq eq
        change p ∈ insert a D at hp
        change q ∈ insert a D at hq
        rcases mem_insert.mp hp with rfl|hp <;> rcases mem_insert.mp hq with rfl|hq
        · rfl
        · exact (diff _ hq eq.symm).elim
        · exact (diff _ hp eq).elim
        · exact inj hp hq eq
      · intro p hp
        rcases mem_insert.mp hp with eq|hp
        · subst p
          exact fun h' => (mem_insert.mp h').elim (ne_of_gt (up a ha))
            (fun m => (mem_sdiff.mp (ds m)).2 (mem_insert_self _ _))
        · have lt : a < f p := lt_of_le_of_lt (S.min'_le _ (sub hp)) (up p (sub hp))
          exact fun h' => (mem_insert.mp h').elim (ne_of_gt lt) (away p hp)
      · have all : S ⊆ (S \ X) ∪ X := by
          intro t ht
          by_cases m : t ∈ X
          · exact mem_union_right _ m
          · exact mem_union_left _ (mem_sdiff.mpr ⟨ht, m⟩)
        have := (card_le_card all).trans (card_union_le ..)
        rw [card_insert_of_notMem ad, Nat.add_mul, one_mul]
        omega
    · have e := not_nonempty_iff_eq_empty.mp h
      subst S
      exact ⟨∅, Subset.rfl, by simp, by simp, by simp⟩

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A*(B+1), ?_⟩
  intro n hn hfour P
  let E := fun p r : ℕ =>
      p ∈ P ∧ p % 4 = 1 ∧ r ∈ P ∧ r % 4 = 1 ∧ p < r ∧ p ∣ r-1 ∧
      ∃ q ∈ P, q ≠ 2 ∧ ∃ d m : ℕ, 0 < d ∧ Even d ∧ Odd m ∧
        n.factorization q = d*m ∧ p ∣ m ∧ 2*d ∣ p-1 ∧
        orderOf (q : ZMod p) = 2*d ∧ p ∣ q^d+1 ∧ ¬ p^2 ∣ q^d+1 ∧
        r ∣ 1+q^(d*p) ∧ ¬ r ∣ q^d+1 ∧ orderOf (-((q^d : ℕ) : ZMod r)) = p
  let S := (P.erase 2).filter (fun (p : ℕ) => p % 4 = 1 ∧ ∃ q ∈ P, q ≠ 2 ∧
        (∃ r ∈ (1 + q ^ n.factorization q).primeFactors, r ≠ 2 ∧ r ≠ p) ∧
        ∃ d m : ℕ, 0 < d ∧ Even d ∧ Odd m ∧ n.factorization q = d*m ∧
          orderOf (q : ZMod p) = 2*d ∧ 2*d ∣ p-1 ∧ p ∣ q^d+1 ∧ ¬ p^2 ∣ q^d+1 ∧
          p ∣ m ∧ 2*p ∣ n.factorization q)
  have force : ∀ p ∈ S, ∃ r, E p r := by
    intro p hp
    obtain ⟨pm, p4, q, hq, q2, _, d, m, dp, de, mo, em, ord, fd, hit, once, mult, _⟩ :=
      mem_filter.mp hp
    obtain ⟨p2, pn⟩ := mem_erase.mp pm
    have pp := Nat.prime_of_mem_primeFactors (show p ∈ n.primeFactors from pn)
    have qp := Nat.prime_of_mem_primeFactors (show q ∈ n.primeFactors from hq)
    obtain ⟨r, rp, r2, div, no⟩ := fresh_prime pp p2 qp q2 dp de hit
    have ed : Even (d*p) := Nat.even_mul.mpr (Or.inl de)
    have r4 := (OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1_H3_R1.first_minus_one rp r2 (Nat.mul_pos dp pp.pos) ed div).1
    have dr : r ∣ 1+(q^d)^p := by rw [← pow_mul]; exact div
    obtain ⟨ro, pr⟩ := exact_order pp (pp.odd_of_ne_two p2) rp dr no
    have lt : p < r := by
      have a := rp.two_le
      have b := Nat.le_of_dvd (by omega : 0 < r-1) pr
      omega
    obtain ⟨k, mk⟩ := mult
    have ko : Odd k := by
      rw [mk] at mo
      exact Nat.not_even_iff_odd.mp
        (fun h => Nat.not_even_iff_odd.mpr mo (Nat.even_mul.mpr (Or.inr h)))
    have full : r ∣ 1 + q^n.factorization q := by
      rw [em, mk, ← mul_assoc, pow_mul]
      exact div.trans (by simpa using (ko.nat_add_dvd_pow_add_pow 1 (q^(d*p))))
    let F := fun t : ℕ => 1+t^n.factorization t
    have prod : (∏ t ∈ P, F t) = 2*n :=
      (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
    have dn : r ∣ 2*n := by
      rw [← prod]
      exact full.trans (dvd_prod_of_mem F hq)
    have nr := (rp.dvd_mul.mp dn).resolve_left
      (fun h => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h))
    have rn : r ∈ P := Nat.mem_primeFactors.mpr ⟨rp, nr, hn.2.ne'⟩
    exact ⟨r, pn, p4, rn, r4, lt, pr, q, hq, q2, d, m, dp, de, mo, em, ⟨k, mk⟩,
      fd, ord, hit, once, div, no, ro⟩
  choose! f hf using force
  have cap (p : ℕ) (hp : p ∈ S) : (S.filter (fun t => f t = f p)).card ≤ B := by
    apply hB n hn hfour (f p) (hf p hp).2.2.1
    intro t ht
    obtain ⟨ts, eq⟩ := mem_filter.mp ht
    rw [← eq]
    exact hf t ts
  obtain ⟨D, ds, inj, away, size⟩ := extract_matching S f B
    (fun p hp => (hf p hp).2.2.2.2.1) cap
  have bound : D.card ≤ A := hA n hn hfour D f (fun p hp => hf p (ds hp)) inj away
  exact size.trans (Nat.mul_le_mul_right _ bound)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
