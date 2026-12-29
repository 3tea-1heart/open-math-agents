import OMAStatements.S_oeis_a393857
import Mathlib.Algebra.BigOperators.ModEq
open OMA.S_oeis_a393857 Finset

variable {a : ℕ → ℤ}

lemma diagonal (k m : ℕ) (l : m ≤ k) :
    powSeq (innerSeq a) k m = if m=k then 1 else 0 := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [powSeq]
    cases m with
    | zero => simp [innerSeq]
    | succ m =>
      rw [sum_eq_single_of_mem 1 (by simp),show innerSeq a 1=1 by rfl,one_mul,
        Nat.add_sub_cancel,ih _ (by omega)]
      · simp
      intro i hi e
      rw [mem_range] at hi
      by_cases t : i=0
      · simp [t,innerSeq]
      rw [ih _ (by omega),if_neg (by omega),mul_zero]

-- Modulo 6 the inner series behaves like x/(1+x). Multiplication
-- by 1+x turns a power into x times the preceding power.
lemma consecutive (n : ℕ) (h : ∀ i, 1 ≤ i → i ≤ n → a i ≡ 1 [ZMOD 6]) (i : ℕ)
    (l : i ≤ n) : innerSeq a (i+1) + innerSeq a i ≡ (if i=0 then 1 else 0) [ZMOD 6] := by
  rcases i with _|_|i
  · rfl
  · simp [innerSeq]
    have e := h 1 le_rfl l
    unfold Int.ModEq at *
    omega
  rw [innerSeq,innerSeq,if_neg (by omega)]
  refine (((h (i+2) (by omega) l).mul_left _).add
    ((h (i+1) (by omega) (by omega)).mul_left _)).trans ?_
  rw [pow_succ,mul_one,mul_one]
  unfold Int.ModEq
  omega

lemma lower (n : ℕ) (h : ∀ i, 1 ≤ i → i ≤ n → a i ≡ 1 [ZMOD 6]) (k : ℕ) (l : k < n) :
    a (k+1)*powSeq (innerSeq a) (k+1) (n+1) ≡
    powSeq (innerSeq a) k n - powSeq (innerSeq a) (k+1) n [ZMOD 6] := by
  let g := innerSeq a
  have v : ∑ i ∈ range (n+1), (g (i+1)+g i)*powSeq g k (n-i) ≡ powSeq g k n [ZMOD 6] := by
    have e := Int.ModEq.sum (s:=range (n+1)) (fun i hi =>
      (consecutive n h i (by rw [mem_range] at hi;omega)).mul_right (powSeq g k (n-i)))
    simpa [ite_mul] using e
  have u : powSeq g (k+1) (n+1) + powSeq g (k+1) n ≡ powSeq g k n [ZMOD 6] := by
    rw [powSeq,powSeq,sum_range_succ',show g 0 = 0 by rfl,zero_mul,add_zero]
    simp only [Nat.add_sub_add_right,← sum_add_distrib,← add_mul]
    exact v
  refine ((h _ (by omega) (by omega : k+1 ≤ n)).mul_right _).trans ?_
  rw [one_mul]
  simpa [g] using u.sub_right (powSeq g (k+1) n)

theorem OMA.solution : type_of% @OMA.S_oeis_a393857.main := by
  intro a a₀ h n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l
    cases n with
    | zero => omega
    | succ n =>
      have e := h (n+1)
      rw [comp,sum_range_succ,diagonal _ _ le_rfl,if_pos rfl,mul_one,
        sum_range_succ' _ n,a₀,zero_mul,add_zero] at e
      have u := Int.ModEq.sum (s:=range n) (fun k hk =>
        lower (a:=a) n (fun i h t => ih i (by omega) h) k (mem_range.mp hk))
      rw [sum_range_sub' (fun k => powSeq (innerSeq a) k n),powSeq,diagonal _ _ le_rfl,if_pos rfl] at u
      unfold Int.ModEq at u ⊢
      by_cases b : n=0 <;> simp [b] at e u ⊢ <;> omega
