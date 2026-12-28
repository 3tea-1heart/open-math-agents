import OMAStatements.S_oeis_a398343
import Mathlib.Order.WellQuasiOrder
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.Pi

namespace OMA.S_oeis_a398343

open Finset

open ArithmeticFunction
open scoped zeta

lemma rad_eq {n : ℕ} (hn : n≠0) : rad n = ∏ p ∈ n.primeFactors,p := by
  simp [rad, hn]

lemma rad_mult : IsMultiplicative rad := by
  constructor
  · simp [rad_eq]
  · intro a b hc
    by_cases ha : a=0
    · simp [ha]
    by_cases hb : b=0
    · simp [hb]
    rw [rad_eq (mul_ne_zero ha hb),rad_eq ha,rad_eq hb,Nat.primeFactors_mul ha hb,
      prod_union hc.disjoint_primeFactors]

lemma sumrad (n : ℕ) (hn : n≠0) :
    (∑ d ∈ n.divisors, rad d) = ∏ p ∈ n.primeFactors,(n.factorization p*p+1) := by
  rw [← zeta_mul_apply,(isMultiplicative_zeta.mul rad_mult).multiplicative_factorization _ hn]
  apply prod_congr n.support_factorization
  intro p hp
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  change (ζ*rad) (p^(n.factorization p)) = _
  rw [zeta_mul_apply,Nat.sum_divisors_prime_pow hp',sum_range_succ']
  simp [rad_eq, hp'.ne_zero, Nat.primeFactors_pow_succ,hp'.primeFactors]

def ratio {r : ℕ} (e p : Fin r → ℕ) : ℚ :=
  ∏ i, ((e i:ℚ) + 1/(p i:ℚ))

lemma choices (r m : ℕ) (e : Fin r → ℕ) :
    {p : Fin r → ℕ | (∀ i, 0<p i) ∧ ratio e p = m}.Finite := by
  apply WellQuasiOrderedLE.finite_of_isAntichain
  rintro p ⟨hp,hpe⟩ q ⟨hq,hqe⟩ hpq hle
  have hs : ∃ i, p i < q i := by
    by_contra! hn
    exact hpq (funext fun i => le_antisymm (hle i) (hn i))
  have hlt : ratio e q < ratio e p := by
    unfold ratio
    apply prod_lt_prod
    · intro i _
      have := hq i
      positivity
    · exact fun i _ => add_le_add_right
        (one_div_le_one_div_of_le (by exact_mod_cast hp i) (by exact_mod_cast hle i)) _
    · obtain ⟨i,hi⟩ := hs
      exact ⟨i,mem_univ _,add_lt_add_right
        (one_div_lt_one_div_of_lt (by exact_mod_cast hp i) (by exact_mod_cast hi)) _⟩
  rw [hpe,hqe] at hlt
  exact (lt_irrefl _ hlt)

lemma bounds (n m : ℕ)
    (H : (∏ p ∈ n.primeFactors,(n.factorization p*p+1)) = m*(∏ p ∈ n.primeFactors,p)) :
    n.primeFactors.card ≤ m + m.factorization 2 + 2 ∧
      ∀ p ∈ n.primeFactors, n.factorization p ≤ m := by
  classical
  let S := n.primeFactors
  let e := n.factorization
  have hp (p) (h : p ∈ S) : p.Prime := Nat.prime_of_mem_primeFactors h
  have he (p) (h : p ∈ S) : 1≤e p := by
    change 0<n.factorization p
    exact Finsupp.mem_support_iff.mp (by simpa [S] using h) |> Nat.pos_of_ne_zero
  have hD : 0 < ∏ p ∈ S,p := prod_pos fun p h => (hp p h).pos
  have hN : 0 < ∏ p ∈ S,(e p*p+1) := prod_pos fun _ _ => Nat.succ_pos _
  change (∏ p ∈ S,(e p*p+1)) = m*(∏ p ∈ S,p) at H
  have hm : m≠0 := by intro hm; rw [hm,zero_mul] at H; omega
  have heprod : (∏ p ∈ S,e p) ≤ m := by
    refine Nat.le_of_mul_le_mul_right ?_ hD
    · rw [← prod_mul_distrib,← H]
      exact prod_le_prod' fun _ _ => Nat.le_succ _
  -- All odd primes contribute a two in the combined product.
  let E := ∏ p∈S,e p
  have ep : 0<E := prod_pos he
  have hd : 2^(S.erase 2).card ∣ ∏ p∈S,e p*(e p*p+1) := by
    refine dvd_trans ?_ (prod_dvd_prod_of_subset (S.erase 2) S
      (fun p => e p*(e p*p+1)) (erase_subset ..))
    rw [←prod_const]
    refine prod_dvd_prod_of_dvd _ _ fun p h => ?_
    obtain ⟨hne,hs⟩ := mem_erase.mp h
    have odd := (hp p hs).eq_two_or_odd.resolve_left hne
    rw [Nat.dvd_iff_mod_eq_zero,Nat.mul_mod,Nat.add_mod,Nat.mul_mod (e p) p,odd]
    rcases Nat.mod_two_eq_zero_or_one (e p) with h|h <;> simp [h]
  rw [prod_mul_distrib,H] at hd
  have hh := (Nat.prime_two.pow_dvd_iff_le_factorization
    (mul_ne_zero ep.ne' (mul_ne_zero hm hD.ne'))).mp hd
  rw [Nat.factorization_mul ep.ne' (mul_ne_zero hm hD.ne'),Finsupp.add_apply,
    Nat.factorization_mul hm hD.ne',Finsupp.add_apply] at hh
  have hE : E.factorization 2 ≤ m :=
    Nat.factorization_le_of_le_pow (heprod.trans Nat.lt_two_pow_self.le)
  have hs : Squarefree (∏ p ∈ S,p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p h q k hpq => ?_)
      fun p h => (hp p h).squarefree
    change IsRelPrime p q
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hp p h) (hp q k)).mpr hpq
  have ho := hs.natFactorization_le_one 2
  constructor
  · change S.card ≤ _
    have := card_le_card (show S ⊆ insert 2 (S.erase 2) by
      intro p h
      by_cases e : p=2 <;> simp [e,h])
    rw [card_insert_of_notMem (notMem_erase 2 S)] at this
    omega
  · intro p hp'
    exact (Nat.le_of_dvd ep (dvd_prod_of_mem e hp')).trans heprod

theorem solution : ∀ m : ℕ,
    {k : ℕ | 0<k ∧ (∑ d ∈ k.divisors, rad d) = m * rad k}.Finite := by
  classical
  intro m
  let B := m + m.factorization 2 + 2
  let C (r : Fin (B+1)) (e : Fin r.val → Fin (m+1)) : Set (Fin r.val → ℕ) :=
    {p | (∀ i, 0<p i) ∧ ratio (fun i => (e i).val) p = m}
  let P (r : Fin (B+1)) (e : Fin r.val → Fin (m+1)) (p : Fin r.val → ℕ) :=
    ∏ i, p i ^ (e i).val
  have hU : (⋃ r : Fin (B+1), ⋃ e : Fin r.val → Fin (m+1), P r e '' C r e).Finite := by
    exact Set.finite_iUnion fun r => Set.finite_iUnion fun e =>
      (choices r m (fun i => (e i).val)).image _
  apply hU.subset
  intro n hn
  obtain ⟨hn,h⟩ := hn
  rw [sumrad n hn.ne',rad_eq hn.ne'] at h
  obtain ⟨hc,he⟩ := bounds n m h
  let r : Fin (B+1) := ⟨n.primeFactors.card,by dsimp [B];omega⟩
  let eqv : Fin r.val ≃ n.primeFactors :=
    (Fintype.equivFinOfCardEq (by simp [r] : Fintype.card n.primeFactors = r.val)).symm
  let p : Fin r.val → ℕ := fun i => (eqv i).val
  have hp (i) : p i ∈ n.primeFactors := (eqv i).property
  have hpos (i) : 0<p i := (Nat.prime_of_mem_primeFactors (hp i)).pos
  let e : Fin r.val → Fin (m+1) := fun i => ⟨n.factorization (p i),Nat.lt_succ_of_le (he _ (hp i))⟩
  have hprod (f : ℕ → ℕ) : (∏ i, f (p i)) = ∏ q ∈ n.primeFactors, f q := by
    calc
      _ = ∏ q : n.primeFactors, f q.val := Fintype.prod_equiv eqv _ _ (fun _ => rfl)
      _ = _ := by rw [prod_coe_sort_eq_attach,prod_attach]
  apply Set.mem_iUnion.mpr
  refine ⟨r,Set.mem_iUnion.mpr ⟨e, p,⟨hpos,?_⟩,?_⟩⟩
  · have HN : (∏ i, ((e i).val * p i + 1)) = m*(∏ i,p i) := by
      change (∏ i, (n.factorization (p i)*p i+1)) = _
      rw [hprod (fun q => n.factorization q*q+1),hprod (fun q => q)]
      exact h
    unfold ratio
    have pos (i) : (p i:ℚ) ≠ 0 := by exact_mod_cast (hpos i).ne'
    apply mul_right_cancel₀ (prod_ne_zero_iff.mpr fun i _ => pos i)
    rw [←prod_mul_distrib]
    simp only [add_mul,div_mul_cancel₀ _ (pos _)]
    exact_mod_cast HN
  · change (∏ i, p i ^ n.factorization (p i)) = n
    rw [hprod (fun q => q^n.factorization q)]
    simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn.ne'

end OMA.S_oeis_a398343

theorem OMA.solution : type_of% @OMA.S_oeis_a398343.main :=
  OMA.S_oeis_a398343.solution
