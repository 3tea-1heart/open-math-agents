import OMAStatements.S_oeis_a306810
-- Credit: @caa1982 (related positive transform A306809)
-- Source: https://oeis.org/A306809
open Finset

open OMA.S_oeis_a306810

namespace P306810

def T (f : ℕ → ℤ) (n : ℕ) : ℤ := ∑ k ∈ range (n + 1), (n.choose k : ℤ) * f k

lemma pascal (f : ℕ → ℤ) (n : ℕ) : T f (n + 1) = T f n + T (fun k => f (k + 1)) n := by
  simpa [T] using sum_choose_succ_mul (fun i _ => f i) n

lemma T_neg (f : ℕ → ℤ) (n : ℕ) : T (fun k => -f k) n = -T f n := by
  simp [T, sum_neg_distrib]

def A : ℕ → ℕ → ℤ
  | 0, n => a n
  | j + 1, n => A j (n + 1) + A j n

lemma A_eq : ∀ j n, A j n = (-1) ^ n * T (fun k => (-1) ^ k * (b (k + j) : ℤ)) n
  | 0, n => by
    simp only [A, a, T, add_zero, mul_sum]
    apply sum_congr rfl
    intro k _
    rw [pow_add]; ring
  | j + 1, n => by
    rw [A, A_eq j, A_eq j, pascal]
    have : (fun k => (-1 : ℤ) ^ (k + 1) * (b (k + 1 + j) : ℤ)) =
        fun k => -((-1) ^ k * (b (k + (j + 1)) : ℤ)) := by
      funext k; rw [show k + 1 + j = k + (j + 1) by omega, pow_succ]; ring
    rw [this, T_neg, pow_succ]
    ring

end P306810

open P306810 in
theorem OMA.solution : type_of% @OMA.S_oeis_a306810.main := by
  rintro (_|_|_|_|_|_|_|m) h <;> try omega
  have e k : (b (k + 7) : ℤ) = 2 * b (k + 4) - b (k + 1) := by grind [b]
  have q : A 7 m = 2 * A 4 m - A 1 m := by
    simp [A_eq,T,e,mul_sub,mul_sum,mul_left_comm]
  simp [A,Nat.add_assoc,Nat.reduceSubDiff] at q ⊢
  linear_combination q
