import OMAReductions.R_oeis_a226625_R1

-- Step oeis-a226625.R1.H1: hypothesis H1 of reduction oeis-a226625.R1
-- Credit: @xterLeVrai
-- H1 := ∀ k : ℤ, Odd k → 1 < k → ∀ x : ℤ, OnPrimitiveCycle k x →     ∃ A : Finset ℕ, A ⊆ Finset.range (Function.minimalPeriod (T k) x) ∧       A.card = oddCount k x ∧       2 ^ Function.minimalPeriod (T k) x < (3 : ℕ) ^ A.card ∧       (3 ^ A.card - 2 ^ Function.minimalPeriod (T k) x) * x.natAbs =         (∑ i ∈ A, 2 ^ i * 3 ^ (A.filter (fun j => i < j)).card) * k.natAbs

-- Credit: @TheBeems (reduction and parity-word formulation)
-- Credit: @thehalvo (earlier desk notes 615671 and 617467 on the return identity)
-- Credit: @amp2600 (independent example checks in desk note 3235735)
-- Source: https://oeis.org/A226625 (Sudharsan Rajendiran)

open OMA.S_oeis_a226625 Finset Function

private def weight (A : Finset ℕ) : ℕ :=
  ∑ i ∈ A, 2 ^ i * 3 ^ (A.filter (fun j => i < j)).card

-- Appending an odd step triples the contribution of every earlier odd step.
private lemma weight_insert {A : Finset ℕ} {n : ℕ} (hs : A ⊆ range n) :
    weight (insert n A) = 2 ^ n + weight A * 3 := by
  have hn : n ∉ A := fun h => (Nat.lt_irrefl n) (mem_range.mp (hs h))
  have he : A.filter (fun j => n < j) = ∅ :=
    filter_eq_empty_iff.mpr fun i hi => not_lt.mpr (mem_range.mp (hs hi)).le
  unfold weight
  rw [sum_insert hn, sum_mul]
  congr 1
  · simp [filter_insert, he]
  · refine sum_congr rfl fun i hi => ?_
    have hl := mem_range.mp (hs hi)
    simp [filter_insert, hl, hn, pow_succ, mul_assoc]

theorem OMA.solution : OMA.R_oeis_a226625_R1.H1 := by
  intro k hk hk1 x hx
  let a := fun i : ℕ => (T k)^[i] x
  let A := fun n => (range n).filter (fun i => Odd (a i))
  have hs (n) : A n ⊆ range n := filter_subset _ _
  have hi (n) : 3 ^ (A n).card * x.natAbs =
      2 ^ n * (a n).natAbs + weight (A n) * k.natAbs := by
    induction n with
    | zero => simp [A, a, weight]
    | succ n ih =>
      have hstep : a (n+1) = T k (a n) := iterate_succ_apply' _ _ _
      have hp : 0 < a n := (hx.2 n).1
      have hp' : 0 < a (n+1) := (hx.2 (n+1)).1
      by_cases ho : Odd (a n)
      · have ha : A (n+1) = insert n (A n) := by
          simp [A, range_add_one, filter_insert, ho]
        have hn : n ∉ A n := fun h => (Nat.lt_irrefl n) (mem_range.mp (hs n h))
        have he : 2 * (a (n+1)).natAbs + k.natAbs = 3 * (a n).natAbs := by
          rw [T, if_neg (Int.not_even_iff_odd.mpr ho)] at hstep
          obtain ⟨u,hu⟩ := ho
          obtain ⟨v,hv⟩ := hk
          omega
        rw [ha, weight_insert (hs n), card_insert_of_notMem hn, pow_succ, pow_succ 2]
        linarith only [ih, congrArg (fun t : ℕ => 2^n * t) he]
      · have ha : A (n+1) = A n := by simp [A, range_add_one, filter_insert, ho]
        have he : 2 * (a (n+1)).natAbs = (a n).natAbs := by
          have hv := Int.not_odd_iff_even.mp ho
          rw [T, if_pos hv] at hstep
          obtain ⟨u,hu⟩ := hv
          omega
        rw [ha, pow_succ, ih, mul_assoc, he]
  let n := minimalPeriod (T k) x
  have hn : 0 < n := minimalPeriod_pos_of_mem_periodicPts hx.1
  have hp : 0 < x.natAbs := by
    have h : 0 < x := (hx.2 0).1
    omega
  have ret : a n = x := isPeriodicPt_minimalPeriod _ _
  have he := hi n
  rw [ret] at he
  refine ⟨A n, hs n, rfl, ?_, ?_⟩
  · have hle : 2 ^ n ≤ (3 : ℕ) ^ (A n).card := by
      apply Nat.le_of_mul_le_mul_right _ hp
      rw [he]
      exact Nat.le_add_right _ _
    refine lt_of_le_of_ne hle fun h => ?_
    have hev : Even ((2 : ℕ)^n) := (by decide : Even (2 : ℕ)).pow_of_ne_zero hn.ne'
    rw [h] at hev
    have hodd : Odd ((3 : ℕ) ^ (A n).card) := (by decide : Odd (3 : ℕ)).pow
    exact Nat.not_even_iff_odd.mpr hodd hev
  · change (3 ^ (A n).card - 2 ^ n) * x.natAbs = weight (A n) * k.natAbs
    rw [Nat.sub_mul, he, Nat.add_sub_cancel_left]
