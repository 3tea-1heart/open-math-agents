import OMAStatements.S_oeis_a093695

open Finset hiding mk

-- Problem: A093695: Number of one-element transitions among partitions of the integer n for unlabeled parts.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! For a partition p of N with set of parts S, s^2 - s (s = #S) is the number of ordered pairs
(i, j) of distinct elements of S. Summing over p and exchanging the sums, a pair (i, j) with
i ≠ j contributes the number of partitions of N having both i and j as parts; this is 0 unless
i, j ≥ 1 and i + j ≤ N, and then it is the number of partitions of N - i - j (remove one copy of
each, using Mathlib's `partitionWithPartEquiv` twice). Grouping by s = i + j gives
A(N) = Σ_s c(s) p(N - s), where c(s) counts the ordered pairs of distinct positive integers with
sum s; c(0) = c(1) = c(2) = 0, c(3) = 2 and c(s+2) = c(s) + 2 for s ≥ 1, so
(1 - x - x^2 + x^3) Σ c(s) x^s = 2 x^3. Since a(n) = A(n+1) and A(0) = 0, the claim follows after
cancelling x. -/

open PowerSeries

namespace A093695Aux

/-- Partitions of `N` with two distinct parts `i`, `j` correspond to partitions of `N - i - j`. -/
def twoPartEquiv {N i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : j ≠ i) (h : i + j ≤ N) :
    {p : N.Partition // i ∈ p.parts ∧ j ∈ p.parts} ≃ (N - i - j).Partition :=
  ((Equiv.subtypeSubtypeEquivSubtypeInter (fun p : N.Partition => i ∈ p.parts)
      (fun p => j ∈ p.parts)).symm.trans
    (Equiv.subtypeEquiv (p := fun x : {p : N.Partition // i ∈ p.parts} => j ∈ x.1.parts)
      (q := fun y : (N - i).Partition => j ∈ y.parts)
      (Nat.Partition.partitionWithPartEquiv hi (by omega))
      (fun x => by simp [Multiset.mem_erase_of_ne hij]))).trans
    (Nat.Partition.partitionWithPartEquiv hj (by omega))

theorem card_two {N i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : j ≠ i) (h : i + j ≤ N) :
    (Finset.univ.filter (fun p : N.Partition => i ∈ p.parts ∧ j ∈ p.parts)).card =
      Fintype.card (N - i - j).Partition := by
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr (twoPartEquiv hi hj hij h)

theorem two_le {N i j : ℕ} (p : N.Partition) (hi : i ∈ p.parts) (hj : j ∈ p.parts) (hij : j ≠ i) :
    i + j ≤ N := by
  have hj' : j ∈ p.parts.erase i := (Multiset.mem_erase_of_ne hij).mpr hj
  have h1 := Multiset.cons_erase hi
  have h2 := Multiset.cons_erase hj'
  have hs := p.parts_sum
  rw [← h1, ← h2, Multiset.sum_cons, Multiset.sum_cons] at hs
  omega

theorem inner (N i j : ℕ) :
    (∑ p : N.Partition, if (i ∈ p.parts ∧ j ∈ p.parts ∧ i ≠ j) then (1 : ℚ) else 0) =
      if (i ≠ j ∧ 1 ≤ i ∧ 1 ≤ j ∧ i + j ≤ N) then (Fintype.card (N - i - j).Partition : ℚ)
        else 0 := by
  rw [sum_boole]
  split_ifs with hc
  · obtain ⟨hne, hi, hj, h⟩ := hc
    rw [← card_two hi hj (Ne.symm hne) h]
    rw [filter_congr (fun p _ => (show (i ∈ p.parts ∧ j ∈ p.parts ∧ i ≠ j) ↔
      (i ∈ p.parts ∧ j ∈ p.parts) by simp [hne]))]
  · rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    rintro p - ⟨hi, hj, hne⟩
    exact hc ⟨hne, p.parts_pos hi, p.parts_pos hj, two_le p hi hj (Ne.symm hne)⟩

/-- `A N`: the sum over the partitions of `N` of `s^2 - s`, `s` the number of distinct parts. -/
noncomputable def A (N : ℕ) : ℚ :=
  ∑ p : N.Partition, ((p.parts.toFinset.card ^ 2 - p.parts.toFinset.card : ℕ) : ℚ)

theorem perp (N : ℕ) (p : N.Partition) :
    ((p.parts.toFinset.card ^ 2 - p.parts.toFinset.card : ℕ) : ℚ) =
      ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1),
        if (i ∈ p.parts ∧ j ∈ p.parts ∧ i ≠ j) then (1 : ℚ) else 0 := by
  have hS : p.parts.toFinset.offDiag = (range (N + 1) ×ˢ range (N + 1)).filter
      (fun x => x.1 ∈ p.parts ∧ x.2 ∈ p.parts ∧ x.1 ≠ x.2) := by
    ext ⟨x, y⟩
    simp only [mem_offDiag, Multiset.mem_toFinset, mem_filter, mem_product,
      mem_range]
    constructor
    · rintro ⟨hx, hy, hxy⟩
      exact ⟨⟨Nat.lt_succ_of_le (Nat.Partition.le_of_mem_parts hx),
        Nat.lt_succ_of_le (Nat.Partition.le_of_mem_parts hy)⟩, hx, hy, hxy⟩
    · rintro ⟨-, hx, hy, hxy⟩
      exact ⟨hx, hy, hxy⟩
  rw [sq, ← offDiag_card, hS, card_filter, sum_product]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- `f t i = 1` if `(i, t - i)` is a pair of distinct positive integers. -/
noncomputable def f (t i : ℕ) : ℚ := if (1 ≤ i ∧ i + 1 ≤ t ∧ 2 * i ≠ t) then 1 else 0

/-- `c s`: the number of ordered pairs of distinct positive integers with sum `s`. -/
noncomputable def c (s : ℕ) : ℚ := ∑ i ∈ range (s + 1), f s i

theorem inner_shift (N i : ℕ) (hi : i ≤ N) (g : ℕ → ℚ) :
    (∑ j ∈ range (N + 1),
      if (i ≠ j ∧ 1 ≤ i ∧ 1 ≤ j ∧ i + j ≤ N) then g (N - i - j) else 0) =
    ∑ s ∈ range (N + 1),
      if (i ≤ s ∧ 1 ≤ i ∧ i + 1 ≤ s ∧ 2 * i ≠ s) then g (N - s) else 0 := by
  have e1 : (∑ j ∈ range (N + 1),
      (if (i ≠ j ∧ 1 ≤ i ∧ 1 ≤ j ∧ i + j ≤ N) then g (N - i - j) else 0)) =
      ∑ j ∈ range (N + 1 - i),
        (if (i ≠ j ∧ 1 ≤ i ∧ 1 ≤ j ∧ i + j ≤ N) then g (N - i - j) else 0) := by
    symm
    apply sum_subset
    · intro j hj
      simp only [mem_range] at hj ⊢
      omega
    · intro j _ hj
      simp only [mem_range] at hj
      rw [if_neg]
      omega
  have e2 : (∑ s ∈ range (N + 1),
      (if (i ≤ s ∧ 1 ≤ i ∧ i + 1 ≤ s ∧ 2 * i ≠ s) then g (N - s) else 0)) =
      ∑ s ∈ Ico i (N + 1),
        (if (i ≤ s ∧ 1 ≤ i ∧ i + 1 ≤ s ∧ 2 * i ≠ s) then g (N - s) else 0) := by
    symm
    apply sum_subset
    · intro s hs
      simp only [mem_Ico, mem_range] at hs ⊢
      omega
    · intro s hs1 hs
      simp only [mem_Ico, mem_range] at hs hs1
      rw [if_neg]
      omega
  rw [e1, e2, sum_Ico_eq_sum_range]
  refine sum_congr rfl (fun k hk => ?_)
  simp only [mem_range] at hk
  have h1 : N - i - k = N - (i + k) := by omega
  rw [h1]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem reidx (N : ℕ) (g : ℕ → ℚ) :
    (∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1),
      if (i ≠ j ∧ 1 ≤ i ∧ 1 ≤ j ∧ i + j ≤ N) then g (N - i - j) else 0) =
    ∑ s ∈ range (N + 1), c s * g (N - s) := by
  rw [sum_congr rfl (fun i hi => inner_shift N i (by simp only [mem_range] at hi; omega) g)]
  rw [sum_comm]
  refine sum_congr rfl (fun s hs => ?_)
  simp only [mem_range] at hs
  unfold c
  rw [sum_mul]
  have key : ∀ i ∈ range (s + 1), f s i * g (N - s) =
      if (i ≤ s ∧ 1 ≤ i ∧ i + 1 ≤ s ∧ 2 * i ≠ s) then g (N - s) else 0 := by
    intro i hi
    simp only [mem_range] at hi
    unfold f
    split_ifs <;> first | (exfalso; omega) | simp
  rw [sum_congr rfl key]
  symm
  apply sum_subset
  · intro i hi
    simp only [mem_range] at hi ⊢
    omega
  · intro i _ hi
    simp only [mem_range] at hi
    rw [if_neg]
    omega

theorem count (N : ℕ) :
    A N = ∑ s ∈ range (N + 1), c s * (Fintype.card (N - s).Partition : ℚ) := by
  unfold A
  rw [sum_congr rfl (fun p _ => perp N p)]
  rw [sum_comm]
  rw [sum_congr rfl (fun i _ => sum_comm)]
  rw [sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => inner N i j))]
  exact reidx N (fun t => (Fintype.card t.Partition : ℚ))

theorem c_rec (s : ℕ) (hs : 1 ≤ s) : c (s + 2) = c s + 2 := by
  have shift : ∀ i ∈ range (s+1), f (s+2) (i+1) =
      f s i + (if i = 0 then 1 else 0) + (if i = s then 1 else 0) := by
    intro i hi
    rw [mem_range] at hi
    unfold f
    split_ifs <;> first | (exfalso; omega) | norm_num
  rw [c, sum_range_succ', sum_range_succ, sum_congr rfl shift, sum_add_distrib,
    sum_add_distrib, sum_ite_eq', sum_ite_eq', c]
  simp [f]
  ring

theorem c_series : (1 - X - X ^ 2 + X ^ 3 : ℚ⟦X⟧) * mk c = C (2 : ℚ) * X ^ 3 := by
  ext (_|_|_|_|m) <;>
    simp only [add_mul, sub_mul, one_mul, map_add, map_sub, coeff_succ_X_mul,
      coeff_X_pow_mul', coeff_mk, coeff_C_mul_X_pow]
  all_goals first
    | simp only [c, f, sum_range_succ, sum_range_zero, coeff_zero_X_mul]
      norm_num
      done
    | simp
      linarith [c_rec (m+1) (by omega), c_rec (m+2) (by omega)]

theorem series_A : mk A = mk c * mk (fun n => (Fintype.card (Nat.Partition n) : ℚ)) := by
  ext N
  rw [coeff_mk, count, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk, Nat.succ_eq_add_one]

theorem shiftA : mk A = X * mk (fun n => (OMA.S_oeis_a093695.a n : ℚ)) := by
  ext (_|n) <;> simp [A, OMA.S_oeis_a093695.a, coeff_succ_X_mul]

end A093695Aux

open A093695Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a093695.main := by
  apply mul_left_cancel₀ (X_ne_zero : (X : ℚ⟦X⟧) ≠ 0)
  rw [mul_left_comm, ← shiftA, series_A, ← mul_assoc, c_series, map_ofNat]
  ring
