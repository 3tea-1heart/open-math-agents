import OMAStatements.S_oeis_a102379_c2
import Mathlib

/-!
* `split` undoes `merge` on partitions into odd parts (`split_merge`), and `merge` of such a partition has distinct parts
  (`merge_nodup`). By Euler's theorem (`Nat.Partition.card_odds_eq_card_distincts`) the two kinds are equally many, so `merge`
  is onto, and it undoes `split` on partitions into distinct parts (`merge_split`).
* A binary partition into odd parts is `1 + ... + 1`, and the only binary partition into distinct parts is its image. For
  `n > 1` these two are exchanged and all others are fixed, so `b n + 2` is the number `B n` of binary partitions (`b_add_two`).
* `B (2 m + 1) = B (2 m)` and `B (2 m + 2) = B (2 m + 1) + B (m + 1)`: take off a part 1, or halve all parts. This gives
  `B (2 n) = 2 a(n) + 2` by the recurrence of `a` (`B_eq`).
-/

open Finset

namespace OMA.S_oeis_a102379_c2

/-! ### Glaisher's bijection -/

private lemma split_add (s t : Multiset ℕ) : split (s + t) = split s + split t := Multiset.add_bind _ _ _

private lemma split_sum {ι : Type*} (S : Finset ι) (f : ι → Multiset ℕ) : split (∑ i ∈ S, f i) = ∑ i ∈ S, split (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, split_add, ih]

private lemma fac {d : ℕ} (hd : Odd d) (i : ℕ) : (2 ^ i * d).factorization 2 = i := by
  have h0 : d ≠ 0 := by rintro rfl; exact absurd hd (by decide)
  have h2 : d.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hd.not_two_dvd_nat
  rw [Nat.factorization_mul (by positivity) h0, Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two]
  simp [h2]

private lemma split_list {d : ℕ} (hd : Odd d) (L : List ℕ) :
    split ((L.map fun i => 2 ^ i * d : List ℕ) : Multiset ℕ) = Multiset.replicate (L.map fun i => 2 ^ i).sum d := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    have e : (((i :: L).map fun i => 2 ^ i * d : List ℕ) : Multiset ℕ) =
        {2 ^ i * d} + ((L.map fun i => 2 ^ i * d : List ℕ) : Multiset ℕ) := by
      rw [List.map_cons, ← Multiset.cons_coe, Multiset.singleton_add]
    rw [e, split_add, ih, List.map_cons, List.sum_cons, Multiset.replicate_add]
    congr 1
    unfold split
    rw [Multiset.singleton_bind, fac hd, Nat.mul_div_cancel_left _ (by positivity)]

private lemma split_merge {s : Multiset ℕ} (h : ∀ x ∈ s, Odd x) : split (merge s) = s := by
  unfold merge
  rw [split_sum]
  conv_rhs => rw [← Multiset.toFinset_sum_count_nsmul_eq s]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [split_list (h d (Multiset.mem_toFinset.1 hd)), Nat.sum_map_two_pow_bitIndices, Multiset.nsmul_singleton]

private lemma merge_nodup {s : Multiset ℕ} (h : ∀ x ∈ s, Odd x) : (merge s).Nodup := by
  have e : merge s = s.dedup.bind fun d => ((s.count d).bitIndices.map fun i => 2 ^ i * d : List ℕ) := rfl
  rw [e, Multiset.nodup_bind]
  constructor
  · intro d hd
    have h0 := h d (Multiset.mem_dedup.1 hd)
    rw [Multiset.coe_nodup]
    refine Nat.bitIndices_nodup.map fun i j hij => ?_
    have := congrArg (fun t => t.factorization 2) hij
    simpa only [fac h0] using this
  · refine Multiset.Nodup.pairwise (fun d hd e he hne => ?_) s.nodup_dedup
    have h0 := h d (Multiset.mem_dedup.1 hd)
    have h1 := h e (Multiset.mem_dedup.1 he)
    refine Multiset.disjoint_left.2 fun {x} hx hx' => hne ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hx)
    obtain ⟨j, -, hj⟩ := List.mem_map.1 (Multiset.mem_coe.1 hx')
    have h2 := congrArg (fun t => t.factorization 2) hj
    simp only [fac h0, fac h1] at h2
    subst h2
    exact (Nat.eq_of_mul_eq_mul_left (by positivity) hj).symm

private lemma merge_sum (s : Multiset ℕ) : (merge s).sum = s.sum := by
  unfold merge
  rw [Finset.sum_multiset_count s, ← Multiset.coe_sumAddMonoidHom, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Multiset.coe_sumAddMonoidHom, Multiset.sum_coe, List.sum_map_mul_right, Nat.sum_map_two_pow_bitIndices, smul_eq_mul]

private lemma merge_pos {s : Multiset ℕ} (h : ∀ x ∈ s, 0 < x) : ∀ x ∈ merge s, 0 < x := by
  intro x hx
  unfold merge at hx
  obtain ⟨d, hd, hx⟩ := Multiset.mem_sum.1 hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hx)
  have := h d (Multiset.mem_toFinset.1 hd)
  positivity

private lemma mem_split {s : Multiset ℕ} {y : ℕ} (h : y ∈ split s) :
    ∃ x ∈ s, y = x / 2 ^ x.factorization 2 := by
  unfold split at h
  obtain ⟨x, hx, hy⟩ := Multiset.mem_bind.1 h
  exact ⟨x, hx, Multiset.eq_of_mem_replicate hy⟩

private lemma split_sum' (s : Multiset ℕ) : (split s).sum = s.sum := by
  unfold split
  rw [Multiset.sum_bind]
  conv_rhs => rw [← Multiset.map_id s]
  congr 1
  refine Multiset.map_congr rfl fun x _ => ?_
  rw [Multiset.sum_replicate, smul_eq_mul, id]
  exact Nat.ordProj_mul_ordCompl_eq_self x 2

private lemma split_pos {s : Multiset ℕ} (h : ∀ x ∈ s, 0 < x) : ∀ y ∈ split s, 0 < y := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_split hy
  exact Nat.ordCompl_pos 2 (h x hx).ne'

private lemma split_odd {s : Multiset ℕ} (h : ∀ x ∈ s, 0 < x) : ∀ y ∈ split s, Odd y := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_split hy
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact Nat.not_dvd_ordCompl Nat.prime_two (h x hx).ne'

private def mergeP {n : ℕ} (p : n.Partition) : n.Partition :=
  ⟨merge p.parts, fun {x} hx => merge_pos (fun _ h => p.parts_pos h) x hx, (merge_sum _).trans p.parts_sum⟩

private def splitP {n : ℕ} (p : n.Partition) : n.Partition :=
  ⟨split p.parts, fun {x} hx => split_pos (fun _ h => p.parts_pos h) x hx, (split_sum' _).trans p.parts_sum⟩

private lemma mem_odds {n : ℕ} {p : n.Partition} : p ∈ Nat.Partition.odds n ↔ ∀ x ∈ p.parts, Odd x := by
  simp [Nat.Partition.odds, Nat.Partition.restricted]

private lemma mem_distincts {n : ℕ} {p : n.Partition} : p ∈ Nat.Partition.distincts n ↔ p.parts.Nodup := by
  simp [Nat.Partition.distincts]

private lemma merge_split {n : ℕ} (p : n.Partition) (h : p.parts.Nodup) : merge (split p.parts) = p.parts := by
  have h1 : Set.SurjOn (mergeP (n := n)) (Nat.Partition.odds n) (Nat.Partition.distincts n) := by
    refine Finset.surjOn_of_injOn_of_card_le _ ?_ ?_ (Nat.Partition.card_odds_eq_card_distincts n).ge
    · intro q hq
      exact mem_distincts.2 (merge_nodup (mem_odds.1 hq))
    · intro q hq r hr hqr
      have := congrArg (fun t : n.Partition => split t.parts) hqr
      refine Nat.Partition.ext ?_
      simpa only [mergeP, split_merge (mem_odds.1 hq), split_merge (mem_odds.1 hr)] using this
  obtain ⟨q, hq, rfl⟩ := h1 (mem_distincts.2 h)
  change merge (split (merge q.parts)) = merge q.parts
  rw [split_merge (mem_odds.1 hq)]

private lemma split_of_odd {s : Multiset ℕ} (h : ∀ x ∈ s, Odd x) : split s = s := by
  unfold split
  conv_rhs => rw [← Multiset.map_id s, ← Multiset.bind_singleton]
  refine Multiset.bind_congr fun x hx => ?_
  rw [Nat.factorization_eq_zero_of_not_dvd (h x hx).not_two_dvd_nat, pow_zero, Nat.div_one, Multiset.replicate_one]
  rfl

private lemma g_odd {s : Multiset ℕ} (h : ∀ x ∈ s, Odd x) : glaisher s = merge s := if_pos h

private lemma g_nodup {n : ℕ} (p : n.Partition) (h : p.parts.Nodup) : glaisher p.parts = split p.parts := by
  by_cases ho : ∀ x ∈ p.parts, Odd x
  · rw [g_odd ho]
    have := merge_split p h
    rw [split_of_odd ho] at this ⊢
    exact this
  · rw [glaisher, if_neg ho, if_pos h]

private lemma g_part {n : ℕ} (p : n.Partition) : ∃ q : n.Partition, q.parts = glaisher p.parts := by
  by_cases ho : ∀ x ∈ p.parts, Odd x
  · exact ⟨mergeP p, (g_odd ho).symm⟩
  · by_cases hn : p.parts.Nodup
    · exact ⟨splitP p, (g_nodup p hn).symm⟩
    · exact ⟨p, by rw [glaisher, if_neg ho, if_neg hn]⟩

private lemma g_g {n : ℕ} (p : n.Partition) : glaisher (glaisher p.parts) = p.parts := by
  by_cases ho : ∀ x ∈ p.parts, Odd x
  · rw [g_odd ho]
    have := g_nodup (mergeP p) (merge_nodup ho)
    exact this.trans (split_merge ho)
  · by_cases hn : p.parts.Nodup
    · rw [g_nodup p hn, g_odd (split_odd fun _ h => p.parts_pos h), merge_split p hn]
    · have : glaisher p.parts = p.parts := by rw [glaisher, if_neg ho, if_neg hn]
      rw [this, this]

private lemma g_iff {n : ℕ} (p : n.Partition) : (∀ x ∈ p.parts, Odd x) ↔ (glaisher p.parts).Nodup := by
  constructor
  · intro ho
    rw [g_odd ho]
    exact merge_nodup ho
  · intro h
    by_contra ho
    by_cases hn : p.parts.Nodup
    · rw [g_nodup p hn] at h
      push Not at ho
      obtain ⟨x, hx, hx'⟩ := ho
      have h1 := (Multiset.nodup_bind.1 h).1 x hx
      have h2 := Multiset.nodup_iff_count_le_one.1 h1 (x / 2 ^ x.factorization 2)
      rw [Multiset.count_replicate_self] at h2
      have h3 : x.factorization 2 = 0 := by
        by_contra h3
        have := Nat.one_lt_two_pow h3
        omega
      rw [Nat.factorization_eq_zero_iff] at h3
      rcases h3 with h3 | h3 | h3
      · exact h3 Nat.prime_two
      · exact h3 (even_iff_two_dvd.1 (Nat.not_odd_iff_even.1 hx'))
      · exact (p.parts_pos hx).ne' h3
    · rw [glaisher, if_neg ho, if_neg hn] at h
      exact hn h

private lemma g_iff' {n : ℕ} (p : n.Partition) : p.parts.Nodup ↔ ∀ x ∈ glaisher p.parts, Odd x := by
  obtain ⟨q, hq⟩ := g_part p
  rw [← hq, g_iff q, hq, g_g]

/-! ### Binary partitions -/

private def Bin (s : Multiset ℕ) : Prop := ∀ x ∈ s, ∃ k, x = 2 ^ k

open Classical in
/-- The number of binary partitions of `n`. -/
private noncomputable def B (n : ℕ) : ℕ := #{p : n.Partition | Bin p.parts}

private lemma bin_odd {n : ℕ} (p : n.Partition) (h : Bin p.parts) (ho : ∀ x ∈ p.parts, Odd x) :
    p.parts = Multiset.replicate n 1 := by
  have h1 : ∀ x ∈ p.parts, x = 1 := by
    intro x hx
    obtain ⟨k, rfl⟩ := h x hx
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rfl
    · exact absurd (ho _ hx) (Nat.not_odd_iff_even.2 ((Nat.even_pow.2 ⟨even_two, hk.ne'⟩)))
  have h2 := Multiset.eq_replicate_card.2 h1
  have h3 := p.parts_sum
  rw [h2, Multiset.sum_replicate, smul_eq_mul, mul_one] at h3
  rw [h2, h3]

private def ones (n : ℕ) : n.Partition :=
  ⟨Multiset.replicate n 1, fun {x} hx => by rw [Multiset.eq_of_mem_replicate hx]; exact one_pos, by simp⟩

private lemma ones_odd (n : ℕ) : ∀ x ∈ (ones n).parts, Odd x := fun x hx => by
  rw [Multiset.eq_of_mem_replicate hx]; exact odd_one

private lemma ones_not_nodup {n : ℕ} (hn : 1 < n) : ¬ (ones n).parts.Nodup := by
  intro h
  have := Multiset.nodup_iff_count_le_one.1 h 1
  rw [ones, Multiset.count_replicate_self] at this
  omega

private lemma bin_split {n : ℕ} (p : n.Partition) (h : Bin p.parts) (hn : p.parts.Nodup) :
    p.parts = merge (ones n).parts := by
  have h1 : splitP p = ones n := by
    refine Nat.Partition.ext (bin_odd _ ?_ (split_odd fun _ h => p.parts_pos h))
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_split hy
    obtain ⟨k, rfl⟩ := h x hx
    refine ⟨0, ?_⟩
    rw [Nat.Prime.factorization_pow Nat.prime_two]
    simp
  rw [← merge_split p hn, ← h1]
  rfl

private lemma bin_merge (n : ℕ) : Bin (mergeP (ones n)).parts := by
  intro x hx
  change x ∈ merge (Multiset.replicate n 1) at hx
  unfold merge at hx
  obtain ⟨d, hd, hx⟩ := Multiset.mem_sum.1 hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hx)
  rw [Multiset.eq_of_mem_replicate (Multiset.mem_toFinset.1 hd)]
  exact ⟨i, mul_one _⟩

private lemma b_add_two {n : ℕ} (hn : 1 < n) : b n + 2 = B n := by
  classical
  have hne : ones n ≠ mergeP (ones n) := by
    intro h
    apply ones_not_nodup hn
    rw [h]
    exact merge_nodup (ones_odd n)
  have hb : b n = #{p : n.Partition | Bin p.parts ∧ glaisher p.parts = p.parts} := by
    unfold b Bin
    rw [Fintype.card_subtype]
    congr
  have hE : ({p : n.Partition | Bin p.parts} : Finset n.Partition) =
      ({p : n.Partition | Bin p.parts ∧ glaisher p.parts = p.parts} : Finset n.Partition) ∪ {ones n, mergeP (ones n)} := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_insert, mem_singleton]
    constructor
    · intro h
      by_cases ho : ∀ x ∈ p.parts, Odd x
      · exact Or.inr (Or.inl (Nat.Partition.ext (bin_odd p h ho)))
      · by_cases hd : p.parts.Nodup
        · exact Or.inr (Or.inr (Nat.Partition.ext (bin_split p h hd)))
        · exact Or.inl ⟨h, by rw [glaisher, if_neg ho, if_neg hd]⟩
    · rintro (h | rfl | rfl)
      · exact h.1
      · intro x hx
        exact ⟨0, Multiset.eq_of_mem_replicate hx⟩
      · exact bin_merge n
  rw [B, hE, Finset.card_union_of_disjoint, Finset.card_pair hne, hb]
  rw [Finset.disjoint_right]
  intro p hp hp'
  have h2 := (Finset.mem_filter.1 hp').2.2
  rcases Finset.mem_insert.1 hp with rfl | hp
  · rw [g_odd (ones_odd n)] at h2
    exact hne (Nat.Partition.ext h2.symm)
  · rw [Finset.mem_singleton.1 hp] at h2
    have h3 : glaisher (merge (ones n).parts) = (ones n).parts := by
      rw [← g_odd (ones_odd n), g_g]
    exact hne (Nat.Partition.ext (h3.symm.trans h2))

private lemma b_one : b 1 = 1 := by
  classical
  unfold b
  rw [Fintype.card_eq_one_iff]
  have h : ∀ p : Nat.Partition 1, (∀ x ∈ p.parts, ∃ k, x = 2 ^ k) ∧ glaisher p.parts = p.parts := by
    intro p
    have hp := Nat.Partition.partition_one_parts p
    have ho : ∀ x ∈ p.parts, Odd x := by rw [hp]; simp
    refine ⟨by rw [hp]; intro x hx; exact ⟨0, by simpa using hx⟩, ?_⟩
    rw [g_nodup p (by rw [hp]; simp), split_of_odd ho]
  exact ⟨⟨default, h _⟩, fun p => Subtype.ext (Subsingleton.elim _ _)⟩

/-! ### The recurrence -/

open Classical in
private lemma B_with (n : ℕ) : #{p : (n + 1).Partition | Bin p.parts ∧ 1 ∈ p.parts} = B n := by
  symm
  unfold B
  refine Finset.card_bij (fun p _ => (⟨1 ::ₘ p.parts, fun {x} hx => ?_, ?_⟩ : (n + 1).Partition)) ?_ ?_ ?_
  · rcases Multiset.mem_cons.1 hx with rfl | hx
    · exact one_pos
    · exact p.parts_pos hx
  · rw [Multiset.sum_cons, p.parts_sum, add_comm]
  · intro p hp
    refine Finset.mem_filter.2 ⟨mem_univ _, fun x hx => ?_, Multiset.mem_cons_self _ _⟩
    rcases Multiset.mem_cons.1 hx with rfl | hx
    · exact ⟨0, rfl⟩
    · exact (Finset.mem_filter.1 hp).2 x hx
  · intro p _ q _ h
    exact Nat.Partition.ext ((Multiset.cons_inj_right 1).1 (congrArg Nat.Partition.parts h))
  · intro q hq
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hq
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem h2
    have hs := q.parts_sum
    rw [ht, Multiset.sum_cons] at hs
    refine ⟨⟨t, fun {x} hx => q.parts_pos (by rw [ht]; exact Multiset.mem_cons_of_mem hx), by omega⟩, ?_, ?_⟩
    · exact Finset.mem_filter.2 ⟨mem_univ _, fun x hx => h1 x (by rw [ht]; exact Multiset.mem_cons_of_mem hx)⟩
    · exact Nat.Partition.ext ht.symm

private lemma bin_even {s : Multiset ℕ} (h : Bin s) (h1 : 1 ∉ s) : (s.map (· / 2)).map (2 * ·) = s := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id s]
  refine Multiset.map_congr rfl fun x hx => ?_
  obtain ⟨k, rfl⟩ := h x hx
  rcases k with _ | k
  · exact absurd hx h1
  · simp only [Function.comp, id, pow_succ]; omega

private lemma sum_two (s : Multiset ℕ) : (s.map (2 * ·)).sum = 2 * s.sum :=
  Multiset.sum_map_mul_left.trans (by rw [Multiset.map_id'])

open Classical in
private lemma B_without_odd (n : ℕ) : #{p : (2 * n + 1).Partition | Bin p.parts ∧ 1 ∉ p.parts} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro p - ⟨h, h1⟩
  have h2 := p.parts_sum
  rw [← bin_even h h1, sum_two] at h2
  omega

open Classical in
private lemma B_without_even (n : ℕ) : #{p : (2 * n).Partition | Bin p.parts ∧ 1 ∉ p.parts} = B n := by
  symm
  unfold B
  refine Finset.card_bij (fun p _ => (⟨p.parts.map (2 * ·), fun {x} hx => ?_, ?_⟩ : (2 * n).Partition)) ?_ ?_ ?_
  · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    have := p.parts_pos hy
    omega
  · rw [sum_two, p.parts_sum]
  · intro p hp
    refine Finset.mem_filter.2 ⟨mem_univ _, fun x hx => ?_, fun hx => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
      obtain ⟨k, rfl⟩ := (Finset.mem_filter.1 hp).2 y hy
      exact ⟨k + 1, by rw [pow_succ, mul_comm]⟩
    · obtain ⟨y, hy, h⟩ := Multiset.mem_map.1 hx
      omega
  · intro p _ q _ h
    exact Nat.Partition.ext (Multiset.map_injective (fun x y h => by simpa using h) (congrArg Nat.Partition.parts h))
  · intro q hq
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hq
    have e := bin_even h1 h2
    have hs := q.parts_sum
    rw [← e, sum_two] at hs
    refine ⟨⟨q.parts.map (· / 2), fun {x} hx => ?_, by omega⟩, ?_, Nat.Partition.ext e⟩
    · have := q.parts_pos (i := 2 * x) (by rw [← e]; exact Multiset.mem_map_of_mem _ hx)
      omega
    · refine Finset.mem_filter.2 ⟨mem_univ _, fun x hx => ?_⟩
      obtain ⟨k, hk⟩ := h1 (2 * x) (by rw [← e]; exact Multiset.mem_map_of_mem _ hx)
      rcases k with _ | k
      · omega
      · exact ⟨k, by rw [pow_succ] at hk; omega⟩

open Classical in
private lemma B_parts (n : ℕ) :
    B n = #{p : n.Partition | Bin p.parts ∧ 1 ∈ p.parts} + #{p : n.Partition | Bin p.parts ∧ 1 ∉ p.parts} := by
  unfold B
  rw [← Finset.card_filter_add_card_filter_not (fun p : n.Partition => 1 ∈ p.parts), Finset.filter_filter,
    Finset.filter_filter]

private lemma B_odd (n : ℕ) : B (2 * n + 1) = B (2 * n) := by
  rw [B_parts, B_with, B_without_odd, add_zero]

private lemma B_even (n : ℕ) : B (2 * (n + 1)) = B (2 * n) + B (n + 1) := by
  rw [B_parts, B_without_even, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, B_with, B_odd]

private lemma B_zero : B 0 = 1 := by
  classical
  unfold B
  rw [Finset.card_eq_one]
  refine ⟨default, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun p _ => Subsingleton.elim _ _⟩⟩
  refine Finset.mem_filter.2 ⟨mem_univ _, fun x hx => ?_⟩
  rw [Nat.Partition.partition_zero_parts] at hx
  exact absurd hx (Multiset.notMem_zero x)

private lemma a_rec {n : ℕ} (h : 1 < n) : a n = a (n - 1) + a (n / 2) + 1 := by
  rw [a, dif_neg (by omega)]

private lemma a_one : a 1 = 0 := by rw [a, dif_pos le_rfl]

private lemma B_eq (n : ℕ) (hn : 0 < n) : B (2 * n) = 2 * a n + 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [B_even]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h1 : B (0 + 1) = B 0 := B_odd 0
      rw [h1, Nat.mul_zero, B_zero, Nat.zero_add, a_one]
    · have h1 := ih m (by omega) hm
      have h2 := ih ((m + 1) / 2) (by omega) (by omega)
      have h3 : B (m + 1) = B (2 * ((m + 1) / 2)) := by
        rcases Nat.even_or_odd' (m + 1) with ⟨c, hc | hc⟩
        · rw [hc]; congr 1; omega
        · rw [hc, B_odd]; congr 1; omega
      rw [h1, h3, h2, a_rec (by omega : 1 < m + 1), Nat.add_sub_cancel]
      ring

end OMA.S_oeis_a102379_c2

open OMA.S_oeis_a102379_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a102379_c2.main := by
  refine ⟨fun n p => ⟨g_part p, g_g p, g_iff p, g_iff' p⟩, b_one, fun n hn => ?_, ?_⟩
  · have h1 := b_add_two (n := 2 * n) (by omega)
    have h2 := b_add_two (n := 2 * n + 1) (by omega)
    rw [B_odd] at h2
    rw [B_eq n (by omega)] at h1 h2
    omega
  · have h1 := a_one
    have h2 : a 2 = 1 := by rw [a_rec (by norm_num)]; norm_num [h1]
    have h3 : a 3 = 2 := by rw [a_rec (by norm_num)]; norm_num [h1, h2]
    have h4 : a 4 = 4 := by rw [a_rec (by norm_num)]; norm_num [h2, h3]
    have h5 : a 5 = 6 := by rw [a_rec (by norm_num)]; norm_num [h2, h4]
    have h6 : a 6 = 9 := by rw [a_rec (by norm_num)]; norm_num [h3, h5]
    have h7 : a 7 = 12 := by rw [a_rec (by norm_num)]; norm_num [h3, h6]
    have h8 : a 8 = 17 := by rw [a_rec (by norm_num)]; norm_num [h4, h7]
    have h9 : a 9 = 22 := by rw [a_rec (by norm_num)]; norm_num [h4, h8]
    have h10 : a 10 = 29 := by rw [a_rec (by norm_num)]; norm_num [h5, h9]
    have h11 : a 11 = 36 := by rw [a_rec (by norm_num)]; norm_num [h5, h10]
    have h12 : a 12 = 46 := by rw [a_rec (by norm_num)]; norm_num [h6, h11]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, Nat.zero_add, Nat.reduceAdd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
