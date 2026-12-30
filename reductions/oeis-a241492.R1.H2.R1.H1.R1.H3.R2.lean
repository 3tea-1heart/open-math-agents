import OMAReductions.R_oeis_a241492_R1_H2_R1_H1_R1

-- Reduction oeis-a241492.R1.H2.R1.H1.R1.H3.R2 of step oeis-a241492.R1.H2.R1.H1.R1.H3
-- Credit: @GTXFerrari
-- Source: Z.-W. Sun, Conjecture 3.1(ii), https://arxiv.org/abs/1405.0290

/-!
# Pair counts in disjoint blocks of sixteen indices

Group the positive indices into successive blocks of sixteen, retaining
only complete blocks below the strict cutoff on products. The two
conjectural estimates concern unordered pairs in a single class at
a time. Both are averages over blocks, with no bound on any one block.

If a product passes the first test but fails the second, its half
power for the second test must be minus one. For block counts a and b
of the two exceptional classes and c good indices, the inequality

  choose(a,2) + 3 choose(b,2) + 9 c ≥ 81

gives at least two good indices per block on average. Disjointness
makes the resulting count a bound on distinct indices.
-/

namespace OMA.R_oeis_a241492_R1_H2_R1_H1_R1_H3_R2

open Finset

/-- Pairs for which both products pass the quadratic equality test. -/
def H1 : Prop :=
  ∀ p q : ℕ, 1000 < p → p.Prime → q.Prime → 2 < q → q^2 ∣ p-1 →
    (∀ r : ℕ, r.Prime → r ∣ p-1 → r=2 ∨ r=q) →
    let W := (range p).filter fun i => (16*i+16)*(16*i+17) < p
    (∑ i ∈ W, ((Icc (16*i+1) (16*i+16)).filter fun k =>
      ((k*(k+1) : ℕ) : ZMod p)^((p-1)/2) = 1).card.choose 2) ≤ 45 * W.card

/-- Pairs for which the two half powers are both negative one. -/
def H2 : Prop :=
  ∀ p q : ℕ, 1000 < p → p.Prime → q.Prime → 2 < q → q^2 ∣ p-1 →
    (∀ r : ℕ, r.Prime → r ∣ p-1 → r=2 ∨ r=q) →
    let W := (range p).filter fun i => (16*i+16)*(16*i+17) < p
    (∑ i ∈ W, ((Icc (16*i+1) (16*i+16)).filter fun k =>
      ((k*(k+1) : ℕ) : ZMod p)^((p-1)/(2*q)) = -1).card.choose 2) ≤ 6 * W.card

lemma pair_floor (a b c : ℕ) (ha : a ≤ 16) (hb : b ≤ 16) (h : 16 ≤ a+b+c) :
    81 ≤ a.choose 2 + 3 * b.choose 2 + 9*c := by
  have h1 : 9*a ≤ a.choose 2 + 45 := by interval_cases a <;> decide
  have h2 : 3*b ≤ b.choose 2 + 6 := by interval_cases b <;> decide
  omega

lemma block_cost (s : Finset ℕ) (hs : s.card = 16) (P Q R : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (h : ∀ x ∈ s, P x ∨ Q x ∨ R x) :
    81 ≤ (s.filter P).card.choose 2 + 3 * (s.filter Q).card.choose 2 +
      9 * (s.filter R).card := by
  have hsub : s ⊆ (s.filter P ∪ s.filter Q) ∪ s.filter R := by
    intro x hx
    simp only [mem_union, mem_filter, hx, true_and]
    exact or_assoc.mpr (h x hx)
  have hu := (card_le_card hsub).trans (card_union_le _ _)
  have hv := card_union_le (s.filter P) (s.filter Q)
  exact pair_floor _ _ _ ((card_filter_le _ _).trans_eq hs)
    ((card_filter_le _ _).trans_eq hs) (by omega)

lemma total_good (W : Finset ℕ) (I : ℕ → Finset ℕ) (P Q R : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (hI : ∀ i ∈ W, (I i).card = 16)
    (hc : ∀ i ∈ W, ∀ x ∈ I i, P x ∨ Q x ∨ R x)
    (hp : (∑ i ∈ W, ((I i).filter P).card.choose 2) ≤ 45 * W.card)
    (hq : (∑ i ∈ W, ((I i).filter Q).card.choose 2) ≤ 6 * W.card) :
    2 * W.card ≤ ∑ i ∈ W, ((I i).filter R).card := by
  have he := Finset.sum_le_sum (s := W) fun i hi =>
    block_cost (I i) (hI i hi) P Q R (hc i hi)
  simp only [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at he
  omega

lemma even_product {p q : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hq : q.Prime)
    (hq2 : 2 < q) (hd : q^2 ∣ p-1) : 2*q ∣ p-1 := by
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
  have h2 : 2 ∣ p-1 := ⟨t, by omega⟩
  have hq' : q ∣ p-1 := dvd_trans (by rw [sq]; exact dvd_mul_right _ _) hd
  have hco : Nat.Coprime q 2 := hq.coprime_iff_not_dvd.mpr
    (fun h => (Nat.not_le_of_gt hq2) (Nat.le_of_dvd (by decide) h))
  exact hco.symm.mul_dvd_of_dvd_of_dvd h2 hq'

lemma cover {p q : ℕ} (hp : p.Prime) (hq : 0 < q) (hd : 2*q ∣ p-1)
    (x : ZMod p) :
    x^((p-1)/2) = 1 ∨ x^((p-1)/(2*q)) = -1 ∨
      (x^((p-1)/2) ≠ 1 ∧ x^((p-1)/q) ≠ 1) := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases h1 : x^((p-1)/2) = 1
  · exact Or.inl h1
  by_cases h2 : x^((p-1)/q) = 1
  · obtain ⟨t, ht⟩ := hd
    have htq : (p-1)/q = t*2 := by
      rw [ht, show 2*q*t = t*2*q by ring, Nat.mul_div_cancel _ hq]
    have ht2 : (p-1)/2 = t*q := by
      rw [ht, show 2*q*t = t*q*2 by ring, Nat.mul_div_cancel _ (by decide)]
    rw [htq, pow_mul] at h2
    rcases sq_eq_one_iff.mp h2 with h | h
    · exact False.elim (h1 (by rw [ht2, pow_mul, h, one_pow]))
    · right
      left
      rwa [ht, Nat.mul_div_cancel_left _ (by positivity)]
  · exact Or.inr (Or.inr ⟨h1,h2⟩)

/-- Disjoint blocks convert the sum into a count of distinct successful indices. -/
lemma distinct_count (p : ℕ) (W : Finset ℕ) (R : ℕ → Prop) [DecidablePred R]
    (hW : ∀ i ∈ W, (16*i+16)*(16*i+17) < p) :
    (∑ i ∈ W, ((Icc (16*i+1) (16*i+16)).filter R).card) ≤
      ((range p).filter fun k => 0 < k ∧ k*(k+1)<p ∧ R k).card := by
  let T := fun i : ℕ => (Icc (16*i+1) (16*i+16)).filter R
  have hdisj : (W : Set ℕ).PairwiseDisjoint T := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hi := mem_Icc.mp (mem_filter.mp hx).1
    have hj := mem_Icc.mp (mem_filter.mp hy).1
    omega
  rw [← Finset.card_biUnion hdisj]
  apply card_le_card
  intro k hk
  obtain ⟨i, hi, hi'⟩ := mem_biUnion.mp hk
  obtain ⟨hk',hr⟩ := mem_filter.mp hi'
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk'
  have hb : k*(k+1) < p := lt_of_le_of_lt
    (Nat.mul_le_mul hu (show k+1 ≤ 16*i+17 by omega)) (hW i hi)
  have hkp : k < p := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) hb
  exact mem_filter.mpr ⟨mem_range.mpr hkp, by omega, hb, hr⟩

lemma many (h₁ : H1) (h₂ : H2) (p q : ℕ) (big : 1000 < p) (hp : p.Prime)
    (hq : q.Prime) (q2 : 2 < q) (hd : q^2 ∣ p-1)
    (hf : ∀ r : ℕ, r.Prime → r ∣ p-1 → r=2 ∨ r=q) :
    2 * ((range p).filter fun i => (16*i+16)*(16*i+17) < p).card ≤
      ((range p).filter fun k => 0 < k ∧ k*(k+1)<p ∧
        ((k*(k+1):ℕ):ZMod p)^((p-1)/2) ≠ 1 ∧
        ((k*(k+1):ℕ):ZMod p)^((p-1)/q) ≠ 1).card := by
  let W := (range p).filter fun i => (16*i+16)*(16*i+17) < p
  let I := fun i : ℕ => Icc (16*i+1) (16*i+16)
  let g := fun k : ℕ => ((k*(k+1):ℕ):ZMod p)
  let P := fun k => (g k)^((p-1)/2) = 1
  let Q := fun k => (g k)^((p-1)/(2*q)) = -1
  let R := fun k => (g k)^((p-1)/2) ≠ 1 ∧ (g k)^((p-1)/q) ≠ 1
  have hdiv := even_product hp (by omega) hq q2 hd
  have hsize : ∀ i ∈ W, (I i).card = 16 := by
    intro i _
    dsimp only [I]
    rw [Nat.card_Icc]
    omega
  have hc : ∀ i ∈ W, ∀ x ∈ I i, P x ∨ Q x ∨ R x :=
    fun _ _ x _ => cover hp hq.pos hdiv (g x)
  exact (total_good W I P Q R hsize hc (h₁ p q big hp hq q2 hd hf)
    (h₂ p q big hp hq q2 hd hf)).trans
      (distinct_count p W R (fun _ hi => (mem_filter.mp hi).2))

theorem main : H1 → H2 → OMA.R_oeis_a241492_R1_H2_R1_H1_R1.H3 := by
  intro h₁ h₂ p q big hp hq q2 hd hf
  have h := many h₁ h₂ p q big hp hq q2 hd hf
  have h0 : 0 ∈ (range p).filter (fun i => (16*i+16)*(16*i+17) < p) :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
  obtain ⟨k,hk⟩ := card_pos.mp (lt_of_lt_of_le
    (Nat.mul_pos (by decide) (card_pos.mpr ⟨0,h0⟩)) h)
  exact ⟨k, (mem_filter.mp hk).2⟩

end OMA.R_oeis_a241492_R1_H2_R1_H1_R1_H3_R2
