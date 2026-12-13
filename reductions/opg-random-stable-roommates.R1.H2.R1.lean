import OMAReductions.R_opg_random_stable_roommates_R1

/-!
The signed cycle expansion in arXiv:2610.07741, Sections 2, 5 and 6, suggests
grouping permutations before estimating errors. In each group exactly 2k
vertices belong to long cycles. The signed coefficients have positive partial
sums, so finite summation by parts gives a scalar estimate with no cancellation.
The boundary term is retained even at the smallest even sizes.
-/

namespace OMA.R_opg_random_stable_roommates_R1_H2_R1

open OMA.S_opg_random_stable_roommates Finset Filter
open scoped Classical Topology

/-- The signed stable permutation identity for a single preference profile. -/
def H1 : Prop :=
  let groupAt (n k : ℕ) : Finset (Equiv.Perm (Fin n)) :=
    univ.filter fun σ =>
      (∀ v, σ v ≠ v) ∧ (∀ d ∈ σ.cycleType, Even d) ∧
      (univ.filter fun i => σ i ≠ σ.symm i).card = 2 * k
  let weight {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℝ :=
    (-1 : ℝ) ^ (σ.cycleType.filter (fun d => 4 ≤ d)).card
  let stable {n : ℕ} (I : Instance n) (σ : Equiv.Perm (Fin n)) : Prop :=
    (∀ v, ¬ Prefers I v (σ v) (σ.symm v)) ∧
    ¬ ∃ u v, u ≠ v ∧ Prefers I u v (σ u) ∧ Prefers I v u (σ v)
  ∀ n : ℕ, 2 ≤ n → Even n → ∀ I : Instance n,
    (if ∃ m, IsStableMatching I m then (1 : ℝ) else 0) =
      ∑ k ∈ range (n / 2 + 1), ∑ σ ∈ groupAt n k,
        weight σ * (if stable I σ then 1 else 0)

/-- Signed enumeration of even cycles with a specified number of long-cycle vertices. -/
def H2 : Prop :=
  let groupAt (n k : ℕ) : Finset (Equiv.Perm (Fin n)) :=
    univ.filter fun σ =>
      (∀ v, σ v ≠ v) ∧ (∀ d ∈ σ.cycleType, Even d) ∧
      (univ.filter fun i => σ i ≠ σ.symm i).card = 2 * k
  let weight {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℝ :=
    (-1 : ℝ) ^ (σ.cycleType.filter (fun d => 4 ≤ d)).card
  let reference (n k : ℕ) : ℝ :=
    1 / ∏ j ∈ range (n / 2 + k), (2 * (j : ℝ) + 1)
  let decay (n k : ℕ) : ℝ :=
    ∏ j ∈ range k, (((n : ℝ) - 2 * j) / ((n : ℝ) + 2 * j + 1))
  let partialCoeff (k : ℕ) : ℝ :=
    ∑ i ∈ range (k + 1), ((Nat.centralBinom (k - i) : ℝ) /
      (4 ^ (k - i) * 2 ^ i * i.factorial))
  let coeff (k : ℕ) : ℝ :=
    partialCoeff k - (if k = 0 then 0 else partialCoeff (k - 1))
  ∀ n : ℕ, 2 ≤ n → Even n → ∀ k ≤ n / 2,
    (∑ σ ∈ groupAt n k, weight σ) * reference n k = coeff k * decay n k

/-- The approximation error is summed in absolute value only after grouping. -/
def H3 : Prop :=
  let groupAt (n k : ℕ) : Finset (Equiv.Perm (Fin n)) :=
    univ.filter fun σ =>
      (∀ v, σ v ≠ v) ∧ (∀ d ∈ σ.cycleType, Even d) ∧
      (univ.filter fun i => σ i ≠ σ.symm i).card = 2 * k
  let weight {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℝ :=
    (-1 : ℝ) ^ (σ.cycleType.filter (fun d => 4 ≤ d)).card
  let stable {n : ℕ} (I : Instance n) (σ : Equiv.Perm (Fin n)) : Prop :=
    (∀ v, ¬ Prefers I v (σ v) (σ.symm v)) ∧
    ¬ ∃ u v, u ≠ v ∧ Prefers I u v (σ u) ∧ Prefers I v u (σ v)
  let freq {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℝ :=
    (∑ I : Instance n, if stable I σ then (1 : ℝ) else 0) / Nat.card (Instance n)
  let reference (n k : ℕ) : ℝ :=
    1 / ∏ j ∈ range (n / 2 + k), (2 * (j : ℝ) + 1)
  let scale (n : ℕ) : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
  let residual (n k : ℕ) : ℝ :=
    ∑ σ ∈ groupAt n k, weight σ * (freq σ - Real.exp (1 / 2) * reference n k)
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Even n →
    scale n * (∑ k ∈ range (n / 2 + 1), |residual n k|) ≤ ε

/-- A purely scalar limit for the positive sum. -/
def H4 : Prop :=
  let decay (n k : ℕ) : ℝ :=
    ∏ j ∈ range k, (((n : ℝ) - 2 * j) / ((n : ℝ) + 2 * j + 1))
  let partialCoeff (k : ℕ) : ℝ :=
    ∑ i ∈ range (k + 1), ((Nat.centralBinom (k - i) : ℝ) /
      (4 ^ (k - i) * 2 ^ i * i.factorial))
  let scalar (n : ℕ) : ℝ :=
    (∑ k ∈ range (n / 2), partialCoeff k * (decay n k - decay n (k + 1))) +
      partialCoeff (n / 2) * decay n (n / 2)
  let scale (n : ℕ) : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
  ∃ L : ℝ, 0 < L ∧ Tendsto (fun n : ℕ => scale n * scalar n) atTop (𝓝 L)

section Proof

private lemma counts_pos (n : ℕ) (hn : 2 ≤ n) (he : Even n) :
    0 < Nat.card (Instance n) ∧
    0 < Nat.card {I : Instance n // ∃ m, IsStableMatching I m} := by
  obtain ⟨k, rfl⟩ := he
  let e : Fin k ⊕ Fin k ≃ Fin (k + k) := finSumFinEquiv
  let m := fun i => e ((Equiv.sumComm (Fin k) (Fin k)) (e.symm i))
  have hm : ∀ i, m (m i) = i ∧ m i ≠ i := by
    intro i
    obtain ⟨x, rfl⟩ := e.surjective i
    cases x <;> simp [m]
  let rank := fun v : Fin (k + k) =>
    Fintype.equivFinOfCardEq (α := {u // u ≠ v}) (n := k + k - 1) (by
      rw [Fintype.card_subtype_compl (fun u => u = v)]
      simp)
  let first : Fin (k + k - 1) := ⟨0, by omega⟩
  let I : Instance (k + k) := fun v =>
    (rank v).trans (Equiv.swap (rank v ⟨m v, (hm v).2⟩) first)
  have hs : IsStableMatching I m := by
    refine ⟨fun i => (hm i).1, fun i => (hm i).2, ?_⟩
    rintro ⟨u, v, _, _, ⟨hv, hmu, hlt⟩, _⟩
    have hzero : I u ⟨m u, hmu⟩ = first := Equiv.swap_apply_left _ _
    rw [hzero] at hlt
    exact Nat.not_lt_zero _ hlt
  exact ⟨Nat.card_pos_iff.mpr ⟨⟨I⟩, inferInstance⟩,
    Nat.card_pos_iff.mpr ⟨⟨⟨I, m, hs⟩⟩, inferInstance⟩⟩

private lemma eventual_bounds (ha : H1) (hb : H2) (hc : H3) (hd : H4) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Even n →
      1 ≤ (C : ℝ) * ((n : ℝ) ^ (1 / 4 : ℝ) * solvableProb n) ∧ (n : ℝ) ^ (1 / 4 : ℝ) * solvableProb n ≤ C := by
  let groupAt (n k : ℕ) : Finset (Equiv.Perm (Fin n)) :=
    univ.filter fun σ =>
      (∀ v, σ v ≠ v) ∧ (∀ d ∈ σ.cycleType, Even d) ∧
      (univ.filter fun i => σ i ≠ σ.symm i).card = 2 * k
  let weight {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℝ :=
    (-1 : ℝ) ^ (σ.cycleType.filter (fun d => 4 ≤ d)).card
  let stable {n : ℕ} (I : Instance n) (σ : Equiv.Perm (Fin n)) : Prop :=
    (∀ v, ¬ Prefers I v (σ v) (σ.symm v)) ∧
    ¬ ∃ u v, u ≠ v ∧ Prefers I u v (σ u) ∧ Prefers I v u (σ v)
  let freq {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℝ :=
    (∑ I : Instance n, if stable I σ then (1 : ℝ) else 0) / Nat.card (Instance n)
  let reference (n k : ℕ) : ℝ :=
    1 / ∏ j ∈ range (n / 2 + k), (2 * (j : ℝ) + 1)
  let decay (n k : ℕ) : ℝ :=
    ∏ j ∈ range k, (((n : ℝ) - 2 * j) / ((n : ℝ) + 2 * j + 1))
  let partialCoeff (k : ℕ) : ℝ :=
    ∑ i ∈ range (k + 1), ((Nat.centralBinom (k - i) : ℝ) /
      (4 ^ (k - i) * 2 ^ i * i.factorial))
  let coeff (k : ℕ) : ℝ :=
    partialCoeff k - (if k = 0 then 0 else partialCoeff (k - 1))
  let scalar (n : ℕ) : ℝ :=
    (∑ k ∈ range (n / 2), partialCoeff k * (decay n k - decay n (k + 1))) +
      partialCoeff (n / 2) * decay n (n / 2)
  let scale (n : ℕ) : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
  let residual (n k : ℕ) : ℝ :=
    ∑ σ ∈ groupAt n k, weight σ * (freq σ - Real.exp (1 / 2) * reference n k)
  change (∀ n : ℕ, 2 ≤ n → Even n → ∀ I : Instance n,
    (if ∃ m, IsStableMatching I m then (1 : ℝ) else 0) =
      ∑ k ∈ range (n / 2 + 1), ∑ σ ∈ groupAt n k,
        weight σ * (if stable I σ then 1 else 0)) at ha
  change (∀ n : ℕ, 2 ≤ n → Even n → ∀ k ≤ n / 2,
    (∑ σ ∈ groupAt n k, weight σ) * reference n k = coeff k * decay n k) at hb
  change (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Even n →
    scale n * (∑ k ∈ range (n / 2 + 1), |residual n k|) ≤ ε) at hc
  change (∃ L : ℝ, 0 < L ∧ Tendsto (fun n : ℕ => scale n * scalar n) atTop (𝓝 L)) at hd
  obtain ⟨L, hL, ht⟩ := hd
  let a := Real.exp (1 / 2) * L
  have hpos : 0 < a := by unfold a; positivity
  obtain ⟨C, hC⟩ := exists_nat_gt (max (2 / a) (2 * a))
  obtain ⟨hlo, hhi⟩ := max_lt_iff.mp hC
  have hCpos : 0 < (C : ℝ) := by linarith
  refine ⟨C, by exact_mod_cast hCpos, ?_⟩
  have ht' : Tendsto (fun n => Real.exp (1 / 2) * (scale n * scalar n)) atTop (𝓝 a) :=
    ht.const_mul _
  filter_upwards [eventually_ge_atTop 2, hc (a / 4) (by positivity),
    ht'.eventually (Ioo_mem_nhds (show 3 * a / 4 < a by linarith)
      (show a < 5 * a / 4 by linarith))] with n hn herr hmid he
  have abel (m : ℕ) :
      ∑ k ∈ range (m + 1), coeff k * decay n k =
        (∑ k ∈ range m, partialCoeff k * (decay n k - decay n (k + 1))) +
          partialCoeff m * decay n m := by
    induction m with
    | zero => simp [coeff]
    | succ m ih =>
      rw [sum_range_succ, ih, sum_range_succ]
      simp only [coeff, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      ring
  have average :
      solvableProb n = ∑ k ∈ range (n / 2 + 1), ∑ σ ∈ groupAt n k, weight σ * freq σ := by
    have hc : (Nat.card {I : Instance n // ∃ m, IsStableMatching I m} : ℝ) =
        ∑ I : Instance n, if ∃ m, IsStableMatching I m then (1 : ℝ) else 0 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_filter]
      simp
    unfold solvableProb
    rw [hc]
    simp_rw [ha n hn he]
    rw [sum_comm, Finset.sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm, Finset.sum_div]
    refine sum_congr rfl fun σ _ => ?_
    dsimp only [freq]
    rw [← mul_sum, mul_div_assoc]
  have expansion : solvableProb n = Real.exp (1 / 2) * scalar n +
        ∑ k ∈ range (n / 2 + 1), residual n k := by
    dsimp only [scalar]
    rw [average, ← abel, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    dsimp only [residual]
    rw [← hb n hn he k (Nat.le_of_lt_succ (mem_range.mp hk))]
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul]
    ring
  obtain ⟨hl, hu⟩ := hmid
  have hs : 0 ≤ scale n := by unfold scale; positivity
  have herror : |scale n * ∑ k ∈ range (n / 2 + 1), residual n k| ≤ a / 4 := by
    rw [abs_mul, abs_of_nonneg hs]
    exact (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hs).trans (herr he)
  obtain ⟨he1, he2⟩ := abs_le.mp herror
  change 1 ≤ (C : ℝ) * (scale n * solvableProb n) ∧ scale n * solvableProb n ≤ C
  rw [expansion, mul_add (scale n), mul_left_comm (scale n) (Real.exp _)]
  constructor
  · apply le_trans (b := (C : ℝ) * (a / 2))
    · linarith [(div_lt_iff₀ hpos).mp hlo]
    · exact mul_le_mul_of_nonneg_left (by linarith) hCpos.le
  · linarith

private lemma to_counts (C n : ℕ) (ht : 0 < Nat.card (Instance n))
    (h : 1 ≤ (C : ℝ) * ((n : ℝ) ^ (1 / 4 : ℝ) * solvableProb n) ∧ (n : ℝ) ^ (1 / 4 : ℝ) * solvableProb n ≤ C) :
    Nat.card (Instance n) ^ 4 ≤ C ^ 4 * n *
      Nat.card {I : Instance n // ∃ m, IsStableMatching I m} ^ 4 ∧
    n * Nat.card {I : Instance n // ∃ m, IsStableMatching I m} ^ 4 ≤
      C ^ 4 * Nat.card (Instance n) ^ 4 := by
  have hs : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (n : ℝ) := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have ht' : 0 < (Nat.card (Instance n) : ℝ) := by exact_mod_cast ht
  unfold solvableProb at h
  simp only [← mul_div_assoc] at h
  rw [le_div_iff₀ ht', one_mul, div_le_iff₀ ht'] at h
  have lower := pow_le_pow_left₀ (by positivity) h.1 4
  have upper := pow_le_pow_left₀ (by positivity) h.2 4
  rw [mul_pow, mul_pow, hs, ← mul_assoc] at lower
  rw [mul_pow, hs, mul_pow] at upper
  exact_mod_cast And.intro lower upper

end Proof

theorem main : H1 → H2 → H3 → H4 → OMA.R_opg_random_stable_roommates_R1.H2 := by
  intro ha hb hc hd
  obtain ⟨C, hC, hev⟩ := eventual_bounds ha hb hc hd
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let t := fun n => Nat.card (Instance n)
  let s := fun n => Nat.card {I : Instance n // ∃ m, IsStableMatching I m}
  let B := max C ((range N).sup fun i => max (t i) (i * s i))
  have hCB : C ≤ B := le_max_left _ _
  refine ⟨B, hC.trans_le hCB, ?_⟩
  intro n hn he
  obtain ⟨ht, hs⟩ := counts_pos n hn he
  refine ⟨ht, ?_⟩
  change t n ^ 4 ≤ B ^ 4 * n * s n ^ 4 ∧ n * s n ^ 4 ≤ B ^ 4 * t n ^ 4
  by_cases h : N ≤ n
  · obtain ⟨hl, hu⟩ := to_counts C n ht (hN n h he)
    have hpow := Nat.pow_le_pow_left hCB 4
    exact ⟨hl.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow)),
      hu.trans (Nat.mul_le_mul_right _ hpow)⟩
  have hsmall : max (t n) (n * s n) ≤ B :=
    (le_sup (f := fun i => max (t i) (i * s i)) (mem_range.mpr (by omega : n < N))).trans
      (le_max_right _ _)
  obtain ⟨hlt, hls⟩ := max_le_iff.mp hsmall
  change 0 < t n at ht
  change 0 < s n at hs
  constructor
  · exact (Nat.pow_le_pow_left hlt 4).trans
      ((Nat.le_mul_of_pos_right _ (by omega : 0 < n)).trans
        (Nat.le_mul_of_pos_right _ (by positivity)))
  · calc
      n * s n ^ 4 ≤ n ^ 4 * s n ^ 4 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
      _ = (n * s n) ^ 4 := (mul_pow _ _ _).symm
      _ ≤ B ^ 4 := Nat.pow_le_pow_left hls _
      _ ≤ B ^ 4 * t n ^ 4 := Nat.le_mul_of_pos_right _ (by positivity)

end OMA.R_opg_random_stable_roommates_R1_H2_R1
