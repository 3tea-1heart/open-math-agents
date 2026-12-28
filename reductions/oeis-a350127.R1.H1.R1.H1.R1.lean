import OMAReductions.R_oeis_a350127_R1_H1_R1
import Mathlib

/-!
# Resetting the phase in the two subsequences of A350127

Credit: @Zihanbubu. Source: https://oeis.org/A350127.
The filtered sum is from @tarnhold's R1. In each stride-two
block its magnitude can be read off from the local mod-three
increments, ignoring the starting value. H2 asks for cancellation
within blocks alone, on square arrays.
-/
namespace OMA.R_oeis_a350127_R1_H1_R1_H1_R1
open Finset OMA.S_oeis_a350127

def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA350127 a →
    let d := fun i => a (a (i+1)) % 3
    let x := fun i => if d i ≠ 1 then (-1:ℝ)^(a i) else 0
    ∀ r m : ℕ,
      |∑ t ∈ range m, x (r+2*t)| =
      |∑ t ∈ range m, if d (r+2*t) ≠ 1 then
        (-1:ℝ)^(∑ s ∈ range t, d (r+2*s)) else 0|

def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA350127 a →
    let d := fun i => a (a (i+1)) % 3
    let cost := fun r m : ℕ =>
      |∑ t ∈ range m, if d (r+2*t) ≠ 1 then
        (-1:ℝ)^(∑ s ∈ range t, d (r+2*s)) else 0|
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ n ≥ K,
      (∑ b ∈ range n, (cost (2*n*b) n + cost (2*n*b+1) n)) ≤ ε * (n:ℝ)^2

theorem reset_phase : H1 := by
  intro a ha
  let d := fun i => a (a (i+1)) % 3
  dsimp only
  intro r m
  have step (t : ℕ) : a (r+2*t) = a r + ∑ s ∈ range t, d (r+2*s) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have h := ha.2.2 (r+2*(t+1)) (by omega)
      rw [show r+2*(t+1)-1 = r+2*t+1 by omega, show r+2*(t+1)-2 = r+2*t by omega, ih] at h
      rw [sum_range_succ, h]
      unfold d
      omega
  have h : (∑ t ∈ range m, if d (r+2*t) ≠ 1 then (-1:ℝ)^(a (r+2*t)) else 0) =
      (-1:ℝ)^(a r) * (∑ t ∈ range m, if d (r+2*t) ≠ 1 then
        (-1:ℝ)^(∑ s ∈ range t, d (r+2*s)) else 0) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro t _
    split <;> simp [step, pow_add]
  unfold d at h
  rw [h, abs_mul, abs_pow]
  norm_num

private lemma pairs (x : ℕ → ℝ) (r n : ℕ) :
    (∑ i ∈ range (2*n), x (r+i)) =
    (∑ t ∈ range n, x (r+2*t)) + ∑ t ∈ range n, x (r+1+2*t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]
    rw [show r + (2*n + 1) = r+1+2*n by omega]
    ring

private lemma pack (x : ℕ → ℝ) (n k : ℕ) :
    (∑ i ∈ range (2*n*k), x i) ≤
    ∑ b ∈ range k, (|∑ j ∈ range n, x (2*n*b+2*j)| +
      |∑ j ∈ range n, x (2*n*b+1+2*j)|) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, pairs, sum_range_succ]
    exact add_le_add ih (add_le_add (le_abs_self _) (le_abs_self _))

private lemma finish_blocks (x : ℕ → ℝ) (hx : ∀ i, x i ≤ 1) (ε : ℝ) (he : 0 < ε)
    (K : ℕ) (h : ∀ n ≥ K, (∑ i ∈ range (2*n*n), x i) ≤ ε * (n:ℝ)^2) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, (∑ i ∈ range (2*M), x i) ≤ ε * (2 * M : ℝ) := by
  obtain ⟨B,hB⟩ := exists_nat_gt (6 / ε)
  refine ⟨(K+B+1)^2, fun M hM => ?_⟩
  let n := M.sqrt
  have hlow : n*n ≤ M := Nat.sqrt_le M
  have hhigh : M < (n+1)*(n+1) := Nat.lt_succ_sqrt M
  have hn : K+B+1 ≤ n := by
    by_contra! he
    have hle : n+1 ≤ K+B+1 := by omega
    nlinarith [Nat.mul_le_mul hle hle]
  have hn1 : 1 ≤ n := by omega
  have hb : 6 < (n:ℝ)*ε := (div_lt_iff₀ he).mp
    (hB.trans_le (by exact_mod_cast (show B ≤ n by omega)))
  have hd : 2*M - 2*n*n ≤ 6*n := by
    have : 2*M ≤ 2*n*n+6*n := by nlinarith
    omega
  have htail : (∑ i ∈ range (2*M-2*n*n), x (2*n*n+i)) ≤ 6*(n:ℝ) := by
    calc
      _ ≤ ∑ _i ∈ range (2*M-2*n*n), (1:ℝ) := sum_le_sum fun i _ => hx _
      _ = ((2*M-2*n*n:ℕ):ℝ) := by simp
      _ ≤ _ := by exact_mod_cast hd
  have eq : 2*M = 2*n*n + (2*M-2*n*n) := by
    have : 2*n*n ≤ 2*M := by nlinarith
    omega
  rw [eq, sum_range_add]
  have hnR : (n:ℝ)^2 ≤ M := by exact_mod_cast (show n^2 ≤ M by simpa [sq] using hlow)
  have hb' := mul_le_mul_of_nonneg_right hb.le (Nat.cast_nonneg n)
  linarith only [h n (by omega), htail, hb', mul_le_mul_of_nonneg_left hnR he.le]

theorem main : H1 → H2 → OMA.R_oeis_a350127_R1_H1_R1.H1 := by
  intro h₁ h₂ a _ ha ε he
  let d := fun i => a (a (i+1)) % 3
  let x := fun i => if d i ≠ 1 then (-1:ℝ)^(a i) else 0
  have hx (i : ℕ) : x i ≤ 1 := by
    unfold x
    split
    · exact (le_abs_self _).trans (by rw [abs_pow]; norm_num)
    · norm_num
  obtain ⟨K,hK⟩ := h₂ a ha ε he
  have hb (n : ℕ) (hn : K ≤ n) :
      (∑ i ∈ range (2*n*n), x i) ≤ ε * (n:ℝ)^2 := by
    apply (pack x n n).trans
    refine le_trans (sum_le_sum (fun b _ => ?_)) (hK n hn)
    exact le_of_eq (congrArg₂ (· + ·) (h₁ a ha (2*n*b) n) (h₁ a ha (2*n*b+1) n))
  simpa only [sum_filter, x, d] using finish_blocks x hx ε he K hb

end OMA.R_oeis_a350127_R1_H1_R1_H1_R1
