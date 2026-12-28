import OMAStatements.S_oeis_a165463
import Mathlib.Tactic.NormNum.LegendreSymbol

namespace R
open Finset

def f (N i : ℕ) : ℤ := jacobiSym i (12 * N + 7)

def J (n r : ℕ) : ℤ := ∑ i ∈ range (r+1), f n i

-- Split the same number of blocks into pairs and triples.
theorem slices (g : ℕ → ℤ) (k : ℕ) :
    (∑ i ∈ range (2*k+1), g i) =
      (∑ t ∈ range (k+1), g (2*t)) + ∑ t ∈ range k, g (2*t+1) ∧
    (∑ i ∈ range (3*k+1), g i) =
      (∑ t ∈ range (k+1), g (3*t)) + (∑ t ∈ range k, g (3*t+1)) +
      ∑ t ∈ range k, g (3*t+2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a (m : ℕ) : m+2=m+1+1 := rfl
    have b (m : ℕ) : m+3=m+1+1+1 := rfl
    simp only [Nat.mul_succ,b,a,sum_range_succ] at ih ⊢
    constructor <;> omega

theorem f2 (N t : ℕ) : f N (2 * t) = jacobiSym 2 (12 * N + 7) * f N t := by
  unfold f; push_cast; exact jacobiSym.mul_left _ _ _

theorem f3 (N t : ℕ) : f N (3 * t) = -f N t := by
  unfold f; push_cast
  rw [jacobiSym.mul_left, jacobiSym.mod_right 3 (b := 12 * N + 7) ⟨6 * N + 3, by ring⟩,
    show 4 * (3 : ℤ).natAbs = 12 from rfl, show (12 * N + 7) % 12 = 7 by omega]
  norm_num

theorem f_neg (N a b : ℕ) (h : a + b = 12 * N + 7) : f N a = -f N b := by
  unfold f
  have hm : (a : ℤ) % ((12 * N + 7 : ℕ) : ℤ) = (-(b : ℤ)) % ((12 * N + 7 : ℕ) : ℤ) := by
    rw [show (a : ℤ) = -b + ((12 * N + 7 : ℕ) : ℤ) by push_cast; omega, Int.add_emod_right]
  rw [jacobiSym.mod_left' hm, jacobiSym.neg _ (b := 12 * N + 7) ⟨6 * N + 3, by ring⟩,
    ZMod.χ₄_nat_three_mod_four (n := 12 * N + 7) (by omega)]
  ring

theorem f_per (N a b : ℕ) (h : a + (12 * N + 7) = b) : f N b = f N a := by
  unfold f
  exact jacobiSym.mod_left' (by rw [show (b : ℤ) = a + ((12 * N + 7 : ℕ) : ℤ) by push_cast; omega,
    Int.add_emod_right])

theorem c2 (N : ℕ) : jacobiSym 2 (12 * N + 7) = if N % 2 = 0 then 1 else -1 := by
  rw [jacobiSym.at_two (b := 12 * N + 7) ⟨6 * N + 3, by ring⟩, ZMod.χ₈_nat_eq_if_mod_eight]
  split_ifs <;> omega

theorem bridge (n : ℕ) :
    (n%2 = 0 → J n (4*n+2) = 2*J n (2*n+1) ∧ J n (6*n+3) = J n (2*n+1)) ∧
    (n%2 = 1 → J n (4*n+2) = -2*J n (2*n+1) ∧ J n (6*n+3) = -3*J n (2*n+1)) := by
  rw [show 4*n+2=2*(2*n+1) by omega, show 6*n+3=3*(2*n+1) by omega]
  generalize hk : 2*n+1 = k
  have ab := sum_range_add (f n) (k+1) k
  have bc := sum_range_add (f n) (2*k+1) k
  rw [show k+1+k=2*k+1 by omega] at ab
  rw [show 2*k+1+k=3*k+1 by omega] at bc
  -- In the odd and 1 mod 3 classes reflect the index, then use antisymmetry.
  have a : ∀ t ∈ range k, f n (2*(k-1-t)+1) = -f n (2*(2*k+1+t)) := by
    intro t ht
    rw [mem_range] at ht
    exact f_neg _ _ _ (by omega)
  have b : ∀ t ∈ range k, f n (3*(k-1-t)+1) = -f n (3*(k+1+t)) := by
    intro t ht
    rw [mem_range] at ht
    exact f_neg _ _ _ (by omega)
  have c (t : ℕ) : f n (3*t+2) = f n (3*(2*k+1+t)) := (f_per _ _ _ (by omega)).symm
  obtain ⟨u,v⟩ := slices (f n) k
  rw [← sum_range_reflect (fun t => f n (2*t+1)) k,sum_congr rfl a] at u
  rw [← sum_range_reflect (fun t => f n (3*t+1)) k,sum_congr rfl b] at v
  simp only [f2,c2,sum_neg_distrib,← mul_sum] at u
  simp only [c,f3,neg_neg,sum_neg_distrib] at v
  unfold J
  constructor <;> intro h
  · rw [if_pos h,one_mul,one_mul] at u
    omega
  · rw [if_neg (by omega),neg_one_mul,neg_one_mul] at u
    omega

theorem ev (N : ℕ) (h : N % 2 = 0) : J N (4*N+2) = 2 * J N (2*N+1) ∧ J N (6*N+3) = J N (2*N+1) := (bridge N).1 h

theorem od (N : ℕ) (h : N % 2 = 1) : J N (4*N+2) = -2 * J N (2*N+1) ∧ J N (6*N+3) = -3 * J N (2*N+1) := (bridge N).2 h

theorem zi (n : ℕ) : J n (4*n+2) = 0 ↔ J n (6*n+3) = 0 := by
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · have := ev n h
    omega
  · have := od n h
    omega

theorem e6 (n : ℕ) :
    ∑ i ∈ range (2 * (3 * n + 1) + 2), jacobiSym i (4 * (3 * n + 1) + 3) = J n (6*n+3) := by
  rw [show 2 * (3 * n + 1) + 2 = 6 * n + 4 by ring, show 4 * (3 * n + 1) + 3 = 12 * n + 7 by ring]
  rfl

end R

open OMA.S_oeis_a165463 R in
theorem OMA.solution : type_of% @OMA.S_oeis_a165463.main := by
  have z : ∀ n, a165460 n = 0 ↔ a165601 (3 * n + 1) = 0 := fun n => by
    rw [a165601, e6, show a165460 = (fun n => J n (4*n+2)) from rfl]
    exact zi n
  unfold IsInA165463 IsInA165603
  have f : ∀ m : ℕ, (∃ n, m = 12 * n + 7 ∧ a165460 n = 0) → ∃ k, m = 4 * k + 3 ∧ a165601 k = 0 := by
    rintro m ⟨n, rfl, h⟩
    exact ⟨3 * n + 1, by ring, (z n).1 h⟩
  refine ⟨f, fun m => ⟨fun h => ⟨f m h, ?_⟩, ?_⟩⟩
  · obtain ⟨n, rfl, -⟩ := h
    omega
  · rintro ⟨⟨k, rfl, h⟩, hm⟩
    exact ⟨k / 3, by omega, (z _).2 (by rwa [show 3 * (k / 3) + 1 = k by omega])⟩
