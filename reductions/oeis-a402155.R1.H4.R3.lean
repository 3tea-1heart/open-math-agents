import OMAReductions.R_oeis_a402155_R1
import Mathlib

/-!
# Three integer minima for the fixed-target problem

Credit: @Magicalliuning (Liuning Peng), with OpenAI Codex (GPT-6).
Source: Alper Ferudun, https://oeis.org/A402155/a402155.txt, especially §3.7.
Uses Ho2ru's minimization principle from the parent board, note 2743439,
and @kamn's last-exit argument and dipole comparison, PR 188176.
Lean proofs and reproduction for the rooted energy bound and the equivalence:
https://github.com/Magicalliuning/math-research-supplements/tree/7d6ca20d1d26cedf69263d44ee836a964da43465/increments/rotor

A compact integer current K has divergence n at (0,1) and zero at other
positive heights. The indices (true,x,y) and (false,x,y) name a south
edge from (x+1,y+1) and an east edge from (x,y+1), respectively.
P minimizes a biased quadratic energy after adding w to K. M is the
change for a unit perturbation of the absorbing edge at the given site.

H1 compares this change with twice the true count with error at most 1.
H2 controls the difference of the errors at fixed terminals. H3 is open.
It involves just three minima at a single value of n, with no walkers,
real parameters, time doubling or prescribed support radius.
-/

namespace OMA.R_oeis_a402155_R1_H4_R3
open OMA.S_oeis_a402155

def H1 : Prop :=
  let P (n : ℕ) (w : Bool × ℤ × ℤ → ℤ) :=
    sInf {p : ℤ | ∃ K : Bool × ℤ × ℤ → ℤ,
      ((∃ S : Finset (Bool × ℤ × ℤ), ∀ e, K e ≠ 0 → e ∈ S ∧ 0 ≤ e.2.2) ∧
       ∀ x y : ℤ, 0 ≤ y →
        K (false,x+1,y) - K (false,x,y) + K (true,x,y) - K (true,x,y+1) =
          if x = -1 ∧ y = 0 then (n:ℤ) else 0) ∧
      (∑ᶠ e, ((K e + w e)^2 - (if e.1 then 0 else 1)*(K e + w e))) = p}
  let M (n : ℕ) (m : ℤ) := P n (fun e => if e = (true,m-1,0) then 1 else 0) - P n 0
  ∀ (n : ℕ) (m : ℤ), |M n m - 2*(c n m:ℤ)| ≤ 1

def H2 : Prop :=
  let P (n : ℕ) (w : Bool × ℤ × ℤ → ℤ) :=
    sInf {p : ℤ | ∃ K : Bool × ℤ × ℤ → ℤ,
      ((∃ S : Finset (Bool × ℤ × ℤ), ∀ e, K e ≠ 0 → e ∈ S ∧ 0 ≤ e.2.2) ∧
       ∀ x y : ℤ, 0 ≤ y →
        K (false,x+1,y) - K (false,x,y) + K (true,x,y) - K (true,x,y+1) =
          if x = -1 ∧ y = 0 then (n:ℤ) else 0) ∧
      (∑ᶠ e, ((K e + w e)^2 - (if e.1 then 0 else 1)*(K e + w e))) = p}
  let M (n : ℕ) (m : ℤ) := P n (fun e => if e = (true,m-1,0) then 1 else 0) - P n 0
  ∀ m : ℤ, ∃ C : ℝ, ∀ n : ℕ,
    |2*(M n m:ℝ) - M n 0 - M n 1 - n*(4*q m - 1)| ≤ C

def H3 : Prop :=
  let P (n : ℕ) (w : Bool × ℤ × ℤ → ℤ) :=
    sInf {p : ℤ | ∃ K : Bool × ℤ × ℤ → ℤ,
      ((∃ S : Finset (Bool × ℤ × ℤ), ∀ e, K e ≠ 0 → e ∈ S ∧ 0 ≤ e.2.2) ∧
       ∀ x y : ℤ, 0 ≤ y →
        K (false,x+1,y) - K (false,x,y) + K (true,x,y) - K (true,x,y+1) =
          if x = -1 ∧ y = 0 then (n:ℤ) else 0) ∧
      (∑ᶠ e, ((K e + w e)^2 - (if e.1 then 0 else 1)*(K e + w e))) = p}
  let M (n : ℕ) (m : ℤ) := P n (fun e => if e = (true,m-1,0) then 1 else 0) - P n 0
  ∃ B : ℤ, ∀ n : ℕ, |M n 0 + M n 1 - n| ≤ B

lemma combine (M : ℕ → ℤ → ℤ)
    (a : ∀ (n : ℕ) (m : ℤ), |M n m - 2*(c n m:ℤ)| ≤ 1)
    (d : ∀ m : ℤ, ∃ C : ℝ, ∀ n : ℕ,
       |2*(M n m:ℝ) - M n 0 - M n 1 - n*(4*q m - 1)| ≤ C)
    (b : ∃ B : ℤ, ∀ n : ℕ, |M n 0 + M n 1 - n| ≤ B) :
    OMA.R_oeis_a402155_R1.H4 := by
  obtain ⟨B,hB⟩ := b
  intro m
  obtain ⟨C,hC⟩ := d m
  refine ⟨(C+B+2)/4,fun n => ?_⟩
  have x : |(M n m:ℝ) - 2*(c n m:ℝ)| ≤ 1 := by exact_mod_cast a n m
  have y : |(M n 0:ℝ) + M n 1 - n| ≤ (B:ℝ) := by exact_mod_cast hB n
  have z := hC n
  rw [abs_le] at x y z ⊢
  constructor <;> linarith

theorem main : H1 → H2 → H3 → OMA.R_oeis_a402155_R1.H4 := by
  intro a d b
  exact combine _ a d b

end OMA.R_oeis_a402155_R1_H4_R3
