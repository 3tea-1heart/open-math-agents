import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R1_H1_R1
import Mathlib

/-
A binary two-distance code and a completion problem for three rows.
A parity check bit makes all distances equal. Prepend one constant sign.
Column sign changes preserve all row inner products. Since the row count
is odd, we can thereby put every column sum in the same class modulo four.
The missing rows can then be stacked without any alteration of the old rows.
-/

-- Credit: @iKzN
namespace OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H1_R1_H1_R2

open WeighingMatrix
open Matrix Finset

private theorem append_check {r l m : ℕ} (c : Fin r → Fin l → Bool)
    (hc : ∀ i j, i ≠ j →
      #{x | c i x ≠ c j x} = 2 * m - 1 ∨ #{x | c i x ≠ c j x} = 2 * m) :
    ∃ b : Fin r → Fin (l + 1) → Bool, ∀ i j, i ≠ j → #{x | b i x ≠ b j x} = 2 * m := by
  let wt (i) := ∑ x, if c i x then 1 else (0 : ℕ)
  let bit (i) := decide (wt i % 2 = 1)
  let b (i) : Fin (l + 1) → Bool := Fin.cons (bit i) (c i)
  refine ⟨b, ?_⟩
  intro i j h
  have count {d : ℕ} (p : Fin d → Prop) [DecidablePred p] :
      #{x | p x} = ∑ x, if p x then 1 else (0 : ℕ) := by
    simp only [Finset.sum_boole, Nat.cast_id]
  have check : #{x | c i x ≠ c j x} +
      2 * (∑ x, if c i x && c j x then 1 else 0) = wt i + wt j := by
    unfold wt
    rw [count, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    cases c i x <;> cases c j x <;> decide
  have eq : #{x | b i x ≠ b j x} = (if bit i ≠ bit j then 1 else 0) +
      #{x | c i x ≠ c j x} := by
    rw [count, Fin.sum_univ_succ]
    simp only [b, Fin.cons_zero, Fin.cons_succ, Finset.sum_boole, Nat.cast_id]
  specialize hc i j h
  rw [eq]
  unfold bit
  split <;> rename_i hh <;> simp only [ne_eq, decide_eq_decide, not_iff] at hh <;> omega

private theorem code_rows {r l n : ℕ} (hn : l + 1 = n) (m : ℕ) (hm : n = 4 * m)
    (c : Fin r → Fin l → Bool) (hc : ∀ i j, i ≠ j → #{x | c i x ≠ c j x} = 2 * m) :
    ∃ A : Matrix (Fin r) (Fin n) ℤ, (∀ i j, A i j = 1 ∨ A i j = -1) ∧
      A * Aᵀ = (n : ℤ) • 1 := by
  subst n
  let A : Matrix (Fin r) (Fin (l + 1)) ℤ :=
    fun i => Fin.cons 1 (fun x => if c i x then 1 else -1)
  have hs : ∀ i j, A i j = 1 ∨ A i j = -1 := by
    intro i j
    refine Fin.cases ?_ (fun x => ?_) j
    · simp [A]
    · cases h : c i x <;> simp [A, h]
  refine ⟨A, hs, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    have e (x) : A i x * A i x = 1 := by rcases hs i x with hx | hx <;> simp [hx]
    simp [e]
  rw [if_neg h, mul_zero, Fin.sum_univ_succ]
  have e (x : Fin l) : A i x.succ * A j x.succ = 1 - 2 * (if c i x ≠ c j x then 1 else 0) := by
    cases a : c i x <;> cases b : c j x <;> norm_num [A, a, b]
  have eq : (∑ x : Fin l, if c i x ≠ c j x then (1 : ℤ) else 0) = (2 * m : ℕ) := by
    rw [← sum_filter, sum_const, hc i j h]
    simp
  simp only [e, sum_sub_distrib, ← Finset.mul_sum, eq, show A i 0 = 1 by simp [A],
    show A j 0 = 1 by simp [A], sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  omega

private theorem normalize {r n : ℕ} (hr : r % 2 = 1)
    (A : Matrix (Fin r) (Fin n) ℤ) (hs : ∀ i j, A i j = 1 ∨ A i j = -1)
    (ha : A * Aᵀ = (n : ℤ) • 1) :
    ∃ U : Matrix (Fin r) (Fin n) ℤ, (∀ i j, U i j = 1 ∨ U i j = -1) ∧
      U * Uᵀ = (n : ℤ) • 1 ∧ (∀ j, (∑ i, U i j) % 4 = 1) := by
  have pick (j : Fin n) : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (∑ i, A i j * s) % 4 = 1 := by
    have h : ∑ i, A i j = ∑ i, (1 + 2 * ((A i j - 1) / 2)) := by
      apply sum_congr rfl
      intro i _
      rcases hs i j with hi | hi <;> norm_num [hi]
    rw [sum_add_distrib, ← Finset.mul_sum] at h
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    by_cases h1 : (∑ i, A i j) % 4 = 1
    · exact ⟨1, Or.inl rfl, by simpa only [mul_one]⟩
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [← Finset.sum_mul]
      omega
  choose s hsign hmod using pick
  let U : Matrix (Fin r) (Fin n) ℤ := fun i j => A i j * s j
  refine ⟨U, ?_, ?_, hmod⟩
  · intro i j
    rcases hs i j with h | h <;> rcases hsign j with g | g <;> simp [U, h, g]
  · rw [← ha]
    ext i j
    simp only [Matrix.mul_apply, transpose_apply]
    apply sum_congr rfl
    intro k _
    rcases hsign k with h | h <;> simp [U, h]

private theorem stack {r n : ℕ} (h : r + 3 = n)
    (A : Matrix (Fin r) (Fin n) ℤ) (B : Matrix (Fin 3) (Fin n) ℤ)
    (sa : ∀ i j, A i j = 1 ∨ A i j = -1) (sb : ∀ i j, B i j = 1 ∨ B i j = -1)
    (aa : A * Aᵀ = (n : ℤ) • 1) (ab : A * Bᵀ = 0) (bb : B * Bᵀ = (n : ℤ) • 1) :
    ∃ W, IsWeighingMatrix (n := n) n W := by
  let e : Fin n ≃ (Fin r ⊕ Fin 3) := Fintype.equivOfCardEq (by simp [h])
  let W := fromRows A B
  have ba : B * Aᵀ = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using congrArg transpose ab
  have hw : W * Wᵀ = (n : ℤ) • 1 := by
    unfold W
    rw [transpose_fromRows, fromRows_mul_fromCols, aa, ab, ba, bb]
    rw [← fromBlocks_one, fromBlocks_smul, smul_zero, smul_zero]
  have hs (i) (j) : W i j = 1 ∨ W i j = -1 := by
    cases i with
    | inl a => exact sa a j
    | inr b => exact sb b j
  refine ⟨W.submatrix e id, fun i j => ?_, ?_⟩
  · rcases hs (e i) j with h1 | h1
    · exact Or.inr (Or.inr h1)
    · exact Or.inl h1
  · ext i j
    have hh := congrFun (congrFun hw (e i)) (e j)
    simpa only [mul_apply, transpose_apply, submatrix_apply, id_eq, Matrix.smul_apply,
      Matrix.one_apply, e.injective.eq_iff] using hh

/-- Complete three missing rows, with column signs fixed by an odd sum mod 4. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    ∀ A : Matrix (Fin (4 * m - 3)) (Fin (4 * m)) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) →
      A * Aᵀ = ((4 * m : ℕ) : ℤ) • 1 →
      (∀ j, (∑ i, A i j) % 4 = 1) →
      ∃ B : Matrix (Fin 3) (Fin (4 * m)) ℤ,
        (∀ i j, B i j = 1 ∨ B i j = -1) ∧ A * Bᵀ = 0 ∧
        B * Bᵀ = ((4 * m : ℕ) : ℤ) • 1

/-- Find only 4m - 3 binary words with two allowed distances on 4m - 2 coordinates. -/
def H2 : Prop :=
  ∀ m : ℕ, 7 < m → m % 2 = 1 →
    ∃ c : Fin (4 * m - 3) → Fin (4 * m - 2) → Bool,
      ∀ i j, i ≠ j →
        #{x | c i x ≠ c j x} = 2 * m - 1 ∨ #{x | c i x ≠ c j x} = 2 * m

theorem main : H1 → H2 → OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H1_R1.H1 := by
  intro completion codes m hm hodd
  obtain ⟨c, hc⟩ := codes m hm hodd
  obtain ⟨d, hd⟩ := append_check c hc
  obtain ⟨A, sa, ha⟩ := code_rows (n := 4 * m) (by omega) m rfl d hd
  obtain ⟨U, su, hu, hcol⟩ := normalize (by omega) A sa ha
  obtain ⟨B, sb, hb, hbb⟩ := completion m (by omega) U su hu hcol
  exact stack (by omega) U B su sb hu hb hbb

end OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H1_R1_H1_R2
