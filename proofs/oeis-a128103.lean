import OMAStatements.S_oeis_a128103
import Mathlib

-- Credit: @Volkopat (Eulerian recurrence and coefficient identity)
-- Related submission: @PhantasticUniverse (#187015)
-- Credit: @StarrySky123123 (insertion equivalence, complementation and telescoping)
-- Source: https://oeis.org/A128103 (Ralf Stephan, identity by Peter Bala)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/33113
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/187015

namespace OeisA128103Proof

open Finset

private def eulerian (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => OMA.S_oeis_a128103.rises σ = k).card

private def B (n k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) * (Nat.choose n (k - j) : ℤ) * (j : ℤ) ^ n

private def eulerFormula (n k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 2),
    (-1 : ℤ) ^ (k + 1 - j) * (Nat.choose (n + 1) (k + 1 - j) : ℤ) * (j : ℤ) ^ n

private lemma B_zero (n : ℕ) (hn : 1 ≤ n) : B n 0 = 0 := by
  unfold B
  rw [Finset.sum_range_one]
  simp [zero_pow (by omega : n ≠ 0)]

private lemma eulerFormula_eq_B_sub_B (n k : ℕ) :
    eulerFormula n k = B n (k + 1) - B n k := by
  unfold eulerFormula B
  rw [Finset.sum_range_succ (f := fun j => (-1 : ℤ) ^ (k + 1 - j) * (Nat.choose (n + 1) (k + 1 - j) : ℤ) * (j : ℤ) ^ n)]
  rw [Finset.sum_range_succ (f := fun j => (-1 : ℤ) ^ (k + 1 - j) * (Nat.choose n (k + 1 - j) : ℤ) * (j : ℤ) ^ n)]
  simp only [Nat.sub_self, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : k + 1 - j = (k - j) + 1 := by omega
  rw [hsub, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
  ring

private lemma eulerFormula_zero (n : ℕ) (hn : 1 ≤ n) : eulerFormula n 0 = 1 := by
  unfold eulerFormula
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp [zero_pow (by omega : n ≠ 0)]

private lemma eulerFormula_one (k : ℕ) : eulerFormula 1 k = if k = 0 then 1 else 0 := by
  cases k with
  | zero => exact eulerFormula_zero 1 le_rfl
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    unfold eulerFormula
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hrest : ∑ j ∈ Finset.range k,
        (-1 : ℤ) ^ (k + 1 + 1 - j) * (Nat.choose 2 (k + 1 + 1 - j) : ℤ) * (j : ℤ) ^ 1 = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hjlt : j < k := Finset.mem_range.mp hj
      have hgt : 2 < k + 1 + 1 - j := by omega
      rw [Nat.choose_eq_zero_of_lt hgt]
      simp
    rw [hrest, zero_add]
    have h1 : k + 1 + 1 - k = 2 := by omega
    have h2 : k + 1 + 1 - (k + 1) = 1 := by omega
    have h3 : k + 1 + 1 - (k + 1 + 1) = 0 := by omega
    rw [h1, h2, h3]
    norm_num
    ring

private lemma choose_mul_identity (n k r : ℕ) (hr : 1 ≤ r) :
    ((k + 2 : ℤ) - (r : ℤ)) * (Nat.choose (n + 2) r : ℤ) =
    (k + 2 : ℤ) * (Nat.choose (n + 1) r : ℤ) -
    ((n : ℤ) - (k : ℤ)) * (Nat.choose (n + 1) (r - 1) : ℤ) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨m, rfl⟩
  have h1 : Nat.choose (n + 2) (m + 1) = Nat.choose (n + 1) (m + 1) + Nat.choose (n + 1) m := by
    rw [Nat.choose_succ_succ, add_comm]
  have h2 : (m + 1) * Nat.choose (n + 1) (m + 1) = (n + 1 - m) * Nat.choose (n + 1) m := by
    by_cases hmn : m + 1 ≤ n + 1
    · have h3 := Nat.choose_succ_right_eq (n + 1) m
      linarith
    · have hlt1 : n + 1 < m + 1 := by omega
      rw [Nat.choose_eq_zero_of_lt hlt1, mul_zero]
      by_cases hmn2 : m ≤ n + 1
      · have : n + 1 - m = 0 := by omega
        rw [this, zero_mul]
      · rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
  have h2z : ((m + 1 : ℕ) : ℤ) * (Nat.choose (n + 1) (m + 1) : ℤ) =
      ((n + 1 : ℤ) - (m : ℤ)) * (Nat.choose (n + 1) m : ℤ) := by
    by_cases hmn : m ≤ n + 1
    · have := congrArg (Nat.cast (R := ℤ)) h2
      push_cast [Nat.cast_sub hmn] at this
      exact this
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
      simp
  rw [h1]
  have hsub' : m + 1 - 1 = m := by omega
  rw [hsub']
  push_cast at h2z ⊢
  linarith

private lemma eulerFormula_succ (n k : ℕ) :
    eulerFormula (n + 1) (k + 1) =
    (k + 2 : ℤ) * eulerFormula n (k + 1) + ((n : ℤ) - (k : ℤ)) * eulerFormula n k := by
  unfold eulerFormula
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_range_succ (f := fun j => (-1 : ℤ) ^ (k + 1 + 1 - j) * (Nat.choose (n + 1 + 1) (k + 1 + 1 - j) : ℤ) * (j : ℤ) ^ (n + 1))]
  rw [Finset.sum_range_succ (f := fun j => (k + 2 : ℤ) * ((-1 : ℤ) ^ (k + 1 + 1 - j) * (Nat.choose (n + 1) (k + 1 + 1 - j) : ℤ) * (j : ℤ) ^ n))]
  have htop : (-1 : ℤ) ^ (k + 1 + 1 - (k + 2)) * (Nat.choose (n + 1 + 1) (k + 1 + 1 - (k + 2)) : ℤ) * ((k + 2 : ℕ) : ℤ) ^ (n + 1) =
      (k + 2 : ℤ) * ((-1 : ℤ) ^ (k + 1 + 1 - (k + 2)) * (Nat.choose (n + 1) (k + 1 + 1 - (k + 2)) : ℤ) * ((k + 2 : ℕ) : ℤ) ^ n) := by
    have hz : k + 1 + 1 - (k + 2) = 0 := by omega
    rw [hz, pow_zero, Nat.choose_zero_right, Nat.choose_zero_right, Nat.cast_one, one_mul, one_mul, pow_succ]
    push_cast
    ring
  rw [htop]
  conv_rhs => rw [add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j < k + 2 := Finset.mem_range.mp hj
  have hr1 : 1 ≤ k + 2 - j := by omega
  have hident := choose_mul_identity n k (k + 2 - j) hr1
  have hj_eq : (k + 2 : ℤ) - ((k + 2 - j : ℕ) : ℤ) = (j : ℤ) := by
    have : (k + 2 - j : ℕ) + j = k + 2 := by omega
    have hz := congrArg (Nat.cast (R := ℤ)) this
    push_cast at hz
    linarith
  rw [hj_eq] at hident
  have hr_eq1 : k + 1 + 1 - j = k + 2 - j := by omega
  have hr_eq2 : k + 2 - j - 1 = k + 1 - j := by omega
  rw [hr_eq2] at hident
  rw [hr_eq1, pow_succ (j : ℤ) n]
  have hsign : (-1 : ℤ) ^ (k + 2 - j) = -((-1 : ℤ) ^ (k + 1 - j)) := by
    have : k + 2 - j = (k + 1 - j) + 1 := by omega
    rw [this, pow_succ]
    ring
  calc (-1 : ℤ) ^ (k + 2 - j) * (Nat.choose (n + 1 + 1) (k + 2 - j) : ℤ) * ((j : ℤ) ^ n * (j : ℤ))
      = (-1 : ℤ) ^ (k + 2 - j) * ((j : ℤ) * (Nat.choose (n + 2) (k + 2 - j) : ℤ)) * (j : ℤ) ^ n := by ring
    _ = (-1 : ℤ) ^ (k + 2 - j) * ((k + 2 : ℤ) * (Nat.choose (n + 1) (k + 2 - j) : ℤ) -
          ((n : ℤ) - (k : ℤ)) * (Nat.choose (n + 1) (k + 1 - j) : ℤ)) * (j : ℤ) ^ n := by rw [hident]
    _ = (k + 2 : ℤ) * ((-1 : ℤ) ^ (k + 2 - j) * (Nat.choose (n + 1) (k + 2 - j) : ℤ) * (j : ℤ) ^ n) +
        ((n : ℤ) - (k : ℤ)) * ((-1 : ℤ) ^ (k + 1 - j) * (Nat.choose (n + 1) (k + 1 - j) : ℤ) * (j : ℤ) ^ n) := by
          rw [hsign]; ring

/-! ### Indicator form of `rises` and insertion bijection -/

private def isRise {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  if h : i + 1 < n then if σ ⟨i, by omega⟩ < σ ⟨i + 1, h⟩ then 1 else 0 else 0

private lemma rises_eq_sum_isRise {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    OMA.S_oeis_a128103.rises σ = ∑ i ∈ Finset.range (n - 1), isRise σ i := by
  unfold OMA.S_oeis_a128103.rises
  rw [Finset.card_filter, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  unfold isRise
  have hi : i.1 + 1 < n := by omega
  simp [hi]

private lemma rises_lt {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    OMA.S_oeis_a128103.rises σ < n := by
  unfold OMA.S_oeis_a128103.rises
  calc (Finset.univ.filter fun i : Fin (n - 1) =>
        σ ⟨i.1, by omega⟩ < σ ⟨i.1 + 1, by omega⟩).card
      ≤ (Finset.univ : Finset (Fin (n - 1))).card := Finset.card_filter_le _ _
    _ = n - 1 := by simp
    _ < n := by omega

private lemma rises_le_pred {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    OMA.S_oeis_a128103.rises σ ≤ n - 1 := by
  unfold OMA.S_oeis_a128103.rises
  calc (Finset.univ.filter fun i : Fin (n - 1) =>
        σ ⟨i.1, by omega⟩ < σ ⟨i.1 + 1, by omega⟩).card
      ≤ (Finset.univ : Finset (Fin (n - 1))).card := Finset.card_filter_le _ _
    _ = n - 1 := by simp

/-- View p as the missing argument, and the largest value as the missing image. -/
private def insertPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin (n+1)) :
    Equiv.Perm (Fin (n+1)) :=
  (finSuccEquiv' p).trans ((Equiv.optionCongr σ).trans (finSuccEquiv' (Fin.last n)).symm)

private lemma insertPerm_at_p {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin (n+1)) :
    insertPerm σ p p = Fin.last n := by simp [insertPerm, Equiv.optionCongr_apply]

private lemma insertPerm_skip {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin (n+1)) (j : Fin n) :
    insertPerm σ p (p.succAbove j) = (σ j).castSucc := by simp [insertPerm, Equiv.optionCongr_apply]

private lemma insertPerm_of_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin (n + 1))
    (i : Fin (n + 1)) (hlt : i.1 < p.1) :
    insertPerm σ p i = (σ ⟨i.1, by omega⟩).castSucc := by
  let j : Fin n := ⟨i.1, by omega⟩
  have h : p.succAbove j = i := Fin.succAbove_of_castSucc_lt _ _ hlt
  have hh := insertPerm_skip σ p j
  rwa [h] at hh

private lemma insertPerm_of_gt {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin (n + 1))
    (i : Fin (n + 1)) (hgt : p.1 < i.1) :
    insertPerm σ p i = (σ ⟨i.1 - 1, by omega⟩).castSucc := by
  let j : Fin n := ⟨i.1 - 1, by omega⟩
  have h : p.succAbove j = i := by
    rw [Fin.succAbove_of_le_castSucc p j (Fin.le_def.mpr (by simp [j]; omega))]
    ext
    simp [j]
    omega
  have hh := insertPerm_skip σ p j
  rwa [h] at hh

private lemma insertPerm_bijective (n : ℕ) :
    Function.Bijective (fun x : Equiv.Perm (Fin n) × Fin (n + 1) => insertPerm x.1 x.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [Fintype.card_perm, Nat.factorial_succ, mul_comm]⟩
  intro ⟨σ,p⟩ ⟨τ,q⟩ h
  change insertPerm σ p = insertPerm τ q at h
  have hp : p = q := (insertPerm τ q).injective (by rw [← h, insertPerm_at_p, h, insertPerm_at_p])
  subst q
  have ht : σ = τ := by
    ext1 i
    have e := congrArg (fun f => f (p.succAbove i)) h
    simpa only [insertPerm_skip, Fin.castSucc_inj] using e
  rw [ht]

private lemma rises_insertPerm_zero {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    OMA.S_oeis_a128103.rises (insertPerm σ 0) = OMA.S_oeis_a128103.rises σ := by
  rw [rises_eq_sum_isRise, rises_eq_sum_isRise]
  have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
  rw [hsub, Finset.sum_range_succ']
  have h0 : isRise (insertPerm σ 0) 0 = 0 := by
    unfold isRise
    have hlt : 0 + 1 < n + 1 := by omega
    simp only [hlt, ↓reduceDIte]
    have hval0 : insertPerm σ 0 ⟨0, by omega⟩ = Fin.last n := insertPerm_at_p σ 0
    rw [hval0]
    have hnot : ¬ Fin.last n < insertPerm σ 0 ⟨1, hlt⟩ := not_lt.mpr (Fin.le_last _)
    simp [hnot]
  rw [h0, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j < n - 1 := Finset.mem_range.mp hj
  unfold isRise
  have h1 : j + 1 + 1 < n + 1 := by omega
  have h2 : j + 1 < n := by omega
  simp only [h1, h2, ↓reduceDIte]
  rw [insertPerm_of_gt σ 0 ⟨j + 1, by omega⟩ (by simp),
      insertPerm_of_gt σ 0 ⟨j + 1 + 1, h1⟩ (by simp)]
  simp only [Nat.add_sub_cancel, Fin.castSucc_lt_castSucc_iff]

private lemma rises_insertPerm_last {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    OMA.S_oeis_a128103.rises (insertPerm σ (Fin.last n)) = OMA.S_oeis_a128103.rises σ + 1 := by
  rw [rises_eq_sum_isRise, rises_eq_sum_isRise]
  have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
  rw [hsub, Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hjn : j < n - 1 := Finset.mem_range.mp hj
    unfold isRise
    have h1 : j + 1 < n + 1 := by omega
    have h2 : j + 1 < n := by omega
    simp only [h1, h2, ↓reduceDIte]
    rw [insertPerm_of_lt σ (Fin.last n) ⟨j, by omega⟩ (by simp; omega),
        insertPerm_of_lt σ (Fin.last n) ⟨j + 1, h1⟩ (by simp; omega)]
    simp only [Fin.castSucc_lt_castSucc_iff]
  · unfold isRise
    have h1 : n - 1 + 1 < n + 1 := by omega
    simp only [h1, ↓reduceDIte]
    rw [insertPerm_of_lt σ (Fin.last n) ⟨n - 1, by omega⟩ (by simp; omega)]
    have hlast : (⟨n - 1 + 1, h1⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp; omega)
    rw [hlast, insertPerm_at_p]
    have hlt : (σ ⟨n - 1, by omega⟩).castSucc < Fin.last n := Fin.castSucc_lt_last _
    simp [hlt]

private lemma rises_insertPerm_mid {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n))
    (p : Fin (n + 1)) (hp0 : 0 < p.1) (hpn : p.1 < n) :
    OMA.S_oeis_a128103.rises (insertPerm σ p) + isRise σ (p.1 - 1) =
    OMA.S_oeis_a128103.rises σ + 1 := by
  rw [rises_eq_sum_isRise, rises_eq_sum_isRise]
  set j := p.1 - 1
  have hjlt : j < n - 1 := by omega
  have hsub1 : n + 1 - 1 = n := by omega
  rw [hsub1]
  -- Split range n at j + 2 and range (n - 1) at j + 1
  have hsumL : ∑ i ∈ Finset.range n, isRise (insertPerm σ p) i =
      (∑ i ∈ Finset.range j, isRise (insertPerm σ p) i) +
      isRise (insertPerm σ p) j +
      isRise (insertPerm σ p) (j + 1) +
      (∑ i ∈ Finset.range (n - 2 - j), isRise (insertPerm σ p) (j + 2 + i)) := by
    have hrange : Finset.range n = Finset.range ((j + 2) + (n - 2 - j)) := by congr 1; omega
    rw [hrange, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ]
  have hsumR : ∑ i ∈ Finset.range (n - 1), isRise σ i =
      (∑ i ∈ Finset.range j, isRise σ i) +
      isRise σ j +
      (∑ i ∈ Finset.range (n - 2 - j), isRise σ (j + 1 + i)) := by
    have hrange : Finset.range (n - 1) = Finset.range ((j + 1) + (n - 2 - j)) := by congr 1; omega
    rw [hrange, Finset.sum_range_add, Finset.sum_range_succ]
  rw [hsumL, hsumR]
  have hpre : ∑ i ∈ Finset.range j, isRise (insertPerm σ p) i = ∑ i ∈ Finset.range j, isRise σ i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hij : i < j := Finset.mem_range.mp hi
    unfold isRise
    have h1 : i + 1 < n + 1 := by omega
    have h2 : i + 1 < n := by omega
    simp only [h1, h2, ↓reduceDIte]
    rw [insertPerm_of_lt σ p ⟨i, by omega⟩ (by simp; omega),
        insertPerm_of_lt σ p ⟨i + 1, h1⟩ (by simp; omega)]
    simp only [Fin.castSucc_lt_castSucc_iff]
  have hpost : ∑ i ∈ Finset.range (n - 2 - j), isRise (insertPerm σ p) (j + 2 + i) =
      ∑ i ∈ Finset.range (n - 2 - j), isRise σ (j + 1 + i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have him : i < n - 2 - j := Finset.mem_range.mp hi
    unfold isRise
    have h1 : j + 2 + i + 1 < n + 1 := by omega
    have h2 : j + 1 + i + 1 < n := by omega
    simp only [h1, h2, ↓reduceDIte]
    rw [insertPerm_of_gt σ p ⟨j + 2 + i, by omega⟩ (by simp; omega),
        insertPerm_of_gt σ p ⟨j + 2 + i + 1, h1⟩ (by simp; omega)]
    have heq1 : (⟨j + 2 + i - 1, by omega⟩ : Fin n) = ⟨j + 1 + i, by omega⟩ := Fin.ext (by dsimp; omega)
    have heq2 : (⟨j + 2 + i + 1 - 1, by omega⟩ : Fin n) = ⟨j + 1 + i + 1, h2⟩ := Fin.ext (by dsimp; omega)
    rw [heq1, heq2]
    simp only [Fin.castSucc_lt_castSucc_iff]
  have hmid1 : isRise (insertPerm σ p) j = 1 := by
    unfold isRise
    have h1 : j + 1 < n + 1 := by omega
    simp only [h1, ↓reduceDIte]
    rw [insertPerm_of_lt σ p ⟨j, by omega⟩ (by simp; omega)]
    have hp_eq : (⟨j + 1, h1⟩ : Fin (n + 1)) = p := Fin.ext (by simp; omega)
    rw [hp_eq, insertPerm_at_p]
    have hlt : (σ ⟨j, by omega⟩).castSucc < Fin.last n := Fin.castSucc_lt_last _
    simp [hlt]
  have hmid2 : isRise (insertPerm σ p) (j + 1) = 0 := by
    unfold isRise
    have h1 : j + 1 + 1 < n + 1 := by omega
    simp only [h1, ↓reduceDIte]
    have hp_eq : (⟨j + 1, by omega⟩ : Fin (n + 1)) = p := Fin.ext (by simp; omega)
    rw [hp_eq, insertPerm_at_p]
    have hnot : ¬ Fin.last n < insertPerm σ p ⟨j + 1 + 1, h1⟩ := not_lt.mpr (Fin.le_last _)
    simp [hnot]
  rw [hpre, hpost, hmid1, hmid2]
  omega

private lemma rises_insertPerm_cases {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (p : Fin (n + 1)) :
    OMA.S_oeis_a128103.rises (insertPerm σ p) = OMA.S_oeis_a128103.rises σ ∨
    OMA.S_oeis_a128103.rises (insertPerm σ p) = OMA.S_oeis_a128103.rises σ + 1 := by
  by_cases hp0 : p.1 = 0
  · left; have : p = 0 := Fin.ext hp0; subst this; exact rises_insertPerm_zero hn σ
  · by_cases hpn : p.1 = n
    · right; have : p = Fin.last n := Fin.ext hpn; subst this; exact rises_insertPerm_last hn σ
    · have hm := rises_insertPerm_mid hn σ p (by omega) (by omega)
      have h01 : isRise σ (p.1 - 1) = 0 ∨ isRise σ (p.1 - 1) = 1 := by
        unfold isRise; split_ifs <;> simp
      rcases h01 with h | h <;> omega

private lemma card_pos_same_rises {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun p : Fin (n + 1) =>
      OMA.S_oeis_a128103.rises (insertPerm σ p) = OMA.S_oeis_a128103.rises σ).card =
    OMA.S_oeis_a128103.rises σ + 1 := by
  let g : ℕ → ℕ := fun p =>
    if h : p < n + 1 then
      if OMA.S_oeis_a128103.rises (insertPerm σ ⟨p, h⟩) = OMA.S_oeis_a128103.rises σ then 1 else 0
    else 0
  have hcard : (Finset.univ.filter fun p : Fin (n + 1) =>
      OMA.S_oeis_a128103.rises (insertPerm σ p) = OMA.S_oeis_a128103.rises σ).card =
      ∑ p ∈ Finset.range (n + 1), g p := by
    rw [Finset.card_filter, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro p _
    dsimp only [g]
    rw [dif_pos p.2]
  rw [hcard, Finset.sum_range_succ']
  have hg0 : g 0 = 1 := by
    have h0 : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := rfl
    simp [g, h0, rises_insertPerm_zero hn σ]
  rw [hg0]
  have hn_eq : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hn_eq, Finset.sum_range_succ]
  have hgn : g (n - 1 + 1) = 0 := by
    have hlast : (⟨n - 1 + 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp; omega)
    have hlt : n - 1 + 1 < n + 1 := by omega
    simp only [g, hlt, ↓reduceDIte, hlast, rises_insertPerm_last hn σ]
    simp
  rw [hgn, add_zero, rises_eq_sum_isRise]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j < n - 1 := Finset.mem_range.mp hj
  have hlt : j + 1 < n + 1 := by omega
  simp only [g, hlt, ↓reduceDIte]
  have hm := rises_insertPerm_mid hn σ ⟨j + 1, hlt⟩ (by simp) (by simp; omega)
  simp only [Nat.add_sub_cancel] at hm
  have h01 : isRise σ j = 0 ∨ isRise σ j = 1 := by unfold isRise; split_ifs <;> simp
  rcases h01 with h | h
  · rw [h] at hm ⊢
    have hne : OMA.S_oeis_a128103.rises (insertPerm σ ⟨j + 1, hlt⟩) ≠ OMA.S_oeis_a128103.rises σ := by omega
    simp [hne]
  · rw [h] at hm ⊢
    have heq : OMA.S_oeis_a128103.rises (insertPerm σ ⟨j + 1, hlt⟩) = OMA.S_oeis_a128103.rises σ := by omega
    simp [heq]

private lemma card_pos_inc_rises {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun p : Fin (n + 1) =>
      OMA.S_oeis_a128103.rises (insertPerm σ p) = OMA.S_oeis_a128103.rises σ + 1).card =
    n - OMA.S_oeis_a128103.rises σ := by
  have hcompl : (Finset.univ.filter fun p : Fin (n + 1) =>
      OMA.S_oeis_a128103.rises (insertPerm σ p) = OMA.S_oeis_a128103.rises σ + 1) =
      (Finset.univ.filter fun p : Fin (n + 1) =>
      ¬ (OMA.S_oeis_a128103.rises (insertPerm σ p) = OMA.S_oeis_a128103.rises σ)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases rises_insertPerm_cases hn σ p with h | h <;> omega
  rw [hcompl]
  have htot : (Finset.univ.filter fun p : Fin (n + 1) =>
      OMA.S_oeis_a128103.rises (insertPerm σ p) = OMA.S_oeis_a128103.rises σ).card +
      (Finset.univ.filter fun p : Fin (n + 1) =>
      ¬ (OMA.S_oeis_a128103.rises (insertPerm σ p) = OMA.S_oeis_a128103.rises σ)).card =
      (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p; simp [em]
    · rw [Finset.disjoint_filter]; intro p _ h1 h2; exact h2 h1
  rw [card_pos_same_rises hn σ, Finset.card_univ, Fintype.card_fin] at htot
  omega

private lemma eulerian_one (k : ℕ) : eulerian 1 k = if k = 0 then 1 else 0 := by
  unfold eulerian
  have hr : ∀ σ : Equiv.Perm (Fin 1), OMA.S_oeis_a128103.rises σ = 0 := by
    intro σ
    have := rises_lt le_rfl σ
    omega
  split_ifs with hk
  · subst hk
    simp [hr]
  · apply Finset.card_eq_zero.mpr
    ext σ
    simp [hr, Ne.symm hk]

private lemma eulerian_succ_zero {n : ℕ} (hn : 1 ≤ n) :
    eulerian (n + 1) 0 = eulerian n 0 := by
  unfold eulerian
  let e := Equiv.ofBijective _ (insertPerm_bijective n)
  have h1 : (Finset.univ.filter fun τ : Equiv.Perm (Fin (n + 1)) => OMA.S_oeis_a128103.rises τ = 0).card =
      (Finset.univ.filter fun x : Equiv.Perm (Fin n) × Fin (n + 1) =>
        OMA.S_oeis_a128103.rises (insertPerm x.1 x.2) = 0).card := by
    apply Finset.card_bij (fun τ _ => e.symm τ)
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      have heq : insertPerm (e.symm τ).1 (e.symm τ).2 = τ := e.apply_symm_apply τ
      rw [heq]; exact hτ
    · intro a _ b _ h; exact e.symm.injective h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨e x, by simp [e, hx], e.symm_apply_apply x⟩
  rw [h1, Finset.card_filter, Fintype.sum_prod_type]
  have hinner : ∀ σ : Equiv.Perm (Fin n),
      (∑ p : Fin (n + 1), if OMA.S_oeis_a128103.rises (insertPerm σ p) = 0 then 1 else 0) =
      if OMA.S_oeis_a128103.rises σ = 0 then 1 else 0 := by
    intro σ
    rw [← Finset.card_filter]
    by_cases h0 : OMA.S_oeis_a128103.rises σ = 0
    · rw [if_pos h0]
      have := card_pos_same_rises hn σ
      rw [h0] at this
      exact this
    · rw [if_neg h0]
      apply Finset.card_eq_zero.mpr
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rcases rises_insertPerm_cases hn σ p with h | h <;> omega
  simp_rw [hinner, ← Finset.card_filter]

private lemma eulerian_succ_succ {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    eulerian (n + 1) (k + 1) = (k + 2) * eulerian n (k + 1) + (n - k) * eulerian n k := by
  unfold eulerian
  let e := Equiv.ofBijective _ (insertPerm_bijective n)
  have h1 : (Finset.univ.filter fun τ : Equiv.Perm (Fin (n + 1)) => OMA.S_oeis_a128103.rises τ = k + 1).card =
      (Finset.univ.filter fun x : Equiv.Perm (Fin n) × Fin (n + 1) =>
        OMA.S_oeis_a128103.rises (insertPerm x.1 x.2) = k + 1).card := by
    apply Finset.card_bij (fun τ _ => e.symm τ)
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      have heq : insertPerm (e.symm τ).1 (e.symm τ).2 = τ := e.apply_symm_apply τ
      rw [heq]; exact hτ
    · intro a _ b _ h; exact e.symm.injective h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨e x, by simp [e, hx], e.symm_apply_apply x⟩
  rw [h1, Finset.card_filter, Fintype.sum_prod_type]
  have hinner : ∀ σ : Equiv.Perm (Fin n),
      (∑ p : Fin (n + 1), if OMA.S_oeis_a128103.rises (insertPerm σ p) = k + 1 then 1 else 0) =
      (if OMA.S_oeis_a128103.rises σ = k + 1 then k + 2 else 0) +
      (if OMA.S_oeis_a128103.rises σ = k then n - k else 0) := by
    intro σ
    rw [← Finset.card_filter]
    by_cases h1 : OMA.S_oeis_a128103.rises σ = k + 1
    · have h2 : OMA.S_oeis_a128103.rises σ ≠ k := by omega
      rw [if_pos h1, if_neg h2, add_zero]
      have := card_pos_same_rises hn σ
      rw [h1] at this
      exact this
    · by_cases h2 : OMA.S_oeis_a128103.rises σ = k
      · rw [if_neg h1, if_pos h2, zero_add]
        have := card_pos_inc_rises hn σ
        rw [h2] at this
        exact this
      · rw [if_neg h1, if_neg h2, add_zero]
        apply Finset.card_eq_zero.mpr
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rcases rises_insertPerm_cases hn σ p with h | h <;> omega
  simp_rw [hinner]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma eulerian_eq_zero_of_ge {n k : ℕ} (hn : 1 ≤ n) (hkn : n ≤ k) :
    eulerian n k = 0 := by
  unfold eulerian
  apply Finset.card_eq_zero.mpr
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  have := rises_lt hn σ
  omega

private lemma eulerian_eq_eulerFormula (n : ℕ) (hn : 1 ≤ n) :
    ∀ k : ℕ, (eulerian n k : ℤ) = eulerFormula n k := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro k
      rw [eulerian_one, eulerFormula_one]
      split_ifs <;> simp
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      have ihm := ih hm
      intro k
      cases k with
      | zero =>
        rw [eulerian_succ_zero hm, ihm 0, eulerFormula_zero (m + 1) hm, eulerFormula_zero (m + 2) (by omega)]
      | succ k =>
        rw [eulerian_succ_succ hm k, eulerFormula_succ (m + 1) k]
        push_cast
        rw [ihm (k + 1), ihm k]
        by_cases hkm : k ≤ m + 1
        · rw [Nat.cast_sub hkm]
          push_cast
          ring
        · have hz : eulerian (m + 1) k = 0 := eulerian_eq_zero_of_ge hm (by omega)
          have hfz : eulerFormula (m + 1) k = 0 := by
            rw [← ihm k, hz, Nat.cast_zero]
          rw [hfz, mul_zero, mul_zero]

private lemma rhs_eq_alt_B (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ (n + j) * (Nat.choose n (k - j) : ℤ) * (j : ℤ) ^ n) =
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n + k) * B n k := by
  apply Finset.sum_congr rfl
  intro k _
  unfold B
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsign : (-1 : ℤ) ^ (n + k) * (-1 : ℤ) ^ (k - j) = (-1 : ℤ) ^ (n + j) := by
    rw [← pow_add]
    have heq : n + k + (k - j) = (n + j) + 2 * (k - j) := by omega
    rw [heq, pow_add, pow_mul]
    norm_num
  calc (-1 : ℤ) ^ (n + j) * (Nat.choose n (k - j) : ℤ) * (j : ℤ) ^ n
      = ((-1 : ℤ) ^ (n + k) * (-1 : ℤ) ^ (k - j)) * (Nat.choose n (k - j) : ℤ) * (j : ℤ) ^ n := by
        rw [hsign]
    _ = (-1 : ℤ) ^ (n + k) * ((-1 : ℤ) ^ (k - j) * (Nat.choose n (k - j) : ℤ) * (j : ℤ) ^ n) := by ring

open OMA.S_oeis_a128103

/-- Complementing every value exchanges rises with descents at the same positions. -/
private lemma complement {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    rises (σ.trans Fin.revPerm) + rises σ = n-1 := by
  rw [rises_eq_sum_isRise,rises_eq_sum_isRise,← Finset.sum_add_distrib]
  have h : ∀ i ∈ range (n-1), isRise (σ.trans Fin.revPerm) i + isRise σ i = 1 := by
    intro i hi
    have hi' : i+1<n := by rw [mem_range] at hi; omega
    have hne : (σ ⟨i, by omega⟩).val ≠ (σ ⟨i+1,hi'⟩).val := by
      intro he
      have hh := σ.injective (Fin.ext he)
      exact (show i ≠ i+1 by omega) (congrArg Fin.val hh)
    simp only [isRise,hi',↓reduceDIte,Equiv.trans_apply,Fin.revPerm_apply,Fin.lt_def,Fin.val_rev]
    split_ifs <;> omega
  rw [sum_congr rfl h]
  simp

/-- Complementation handles both lengths at once. Partition the result by ascent count. -/
private lemma select (n : ℕ) (hn : 1 ≤ n) :
    a n = ∑ k ∈ range n, if (n+k)%2=1 then eulerian n k else 0 := by
  unfold eulerian
  rw [← sum_filter, sum_card_fiberwise_eq_card_filter]
  unfold a
  apply card_bij (fun σ _ => σ.trans Fin.revPerm)
  · intro σ h
    simp only [mem_filter,mem_univ,true_and,mem_range,Nat.even_iff] at h ⊢
    exact ⟨rises_lt hn _, by have := complement σ; omega⟩
  · intro σ _ τ _ h
    ext1 i
    have h' := congrArg (fun e => e i) h
    exact Fin.revPerm.injective h'
  · intro τ h
    refine ⟨τ.trans Fin.revPerm, ?_, ?_⟩
    · simp only [mem_filter,mem_univ,true_and,mem_range,Nat.even_iff] at h ⊢
      have := complement τ
      omega
    · ext i
      simp

/-- A partial alternating sum has a single endpoint correction. -/
private lemma telescope (n : ℕ) (f : ℕ → ℤ) (h : f 0 = 0) (m : ℕ) :
    (∑ k ∈ range m, if (n+k)%2=1 then f (k+1)-f k else 0) =
      (∑ k ∈ range m, (-1 : ℤ)^(n+k)*f k) + if (n+m)%2=0 then f m else 0 := by
  induction m with
  | zero => simp [h]
  | succ m ih =>
    rw [sum_range_succ,sum_range_succ,ih]
    rcases Nat.even_or_odd (n+m) with he|ho
    · have := Nat.even_iff.mp he
      rw [he.neg_one_pow, if_neg (by omega : (n+m)%2 ≠ 1), if_pos this,
        if_neg (by omega : (n+(m+1))%2 ≠ 0)]
      ring
    · have := Nat.odd_iff.mp ho
      rw [ho.neg_one_pow, if_pos this, if_neg (by omega : (n+m)%2 ≠ 0),
        if_pos (by omega : (n+(m+1))%2 = 0)]
      ring

end OeisA128103Proof

open OeisA128103Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a128103.main := by
  intro n
  rw [rhs_eq_alt_B]
  by_cases hn : n=0
  · subst n
    simp only [OMA.S_oeis_a128103.a, OMA.S_oeis_a128103.rises, B]
    decide
  have hp : 1 ≤ n := by omega
  rw [select n hp, Finset.sum_range_succ,
    show (-1 : ℤ)^(n+n) = 1 by rw [← two_mul,pow_mul]; norm_num, one_mul]
  push_cast
  have ht := telescope n (B n) (B_zero n hp) n
  rw [if_pos (by omega : (n+n)%2=0)] at ht
  rw [← ht]
  apply Finset.sum_congr rfl
  intro i _
  rw [eulerian_eq_eulerFormula n hp i, eulerFormula_eq_B_sub_B]
