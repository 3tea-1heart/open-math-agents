import OMAReductions.R_oeis_a238695_R1_H3_R2

/-!
For the first test of winsid96's reduction of OEIS A238695, count starts
in the Nth partial product by how long they wait for a 1. The first N
positions are possible starts, and the search can extend past position N.

W k consists of starts that miss the first k chances. T k counts starts
that hit at the next chance. We separate a bound on consecutive counts
from the possibility of a positive fraction waiting arbitrarily long.
-/

namespace OMA.R_oeis_a238695_R1_H3_R2_H1_R1

open Filter Finset

/-- At each fixed delay, the next count is at most nine tenths of the
current one, up to sublinear error. -/
def H1 : Prop :=
  let a := fun N i : ℕ =>
    ((∏ j ∈ range N, (j.factorial + 1)) * 10 ^ (i+1) / (∏ j ∈ range N, j.factorial)) % 10
  let W := fun (k N : ℕ) => (range N).filter fun i => ∀ j < k, a N (i+j) ≠ 1
  let T := fun k N => ((W k N).filter fun i => a N (i+k) = 1).card
  ∀ k b : ℕ, 0 < b → ∀ᶠ N in atTop, b * (10 * T (k+1) N) ≤ b * (9 * T k N) + N

/-- An arbitrarily small proportion of starts can be left waiting by
choosing a sufficiently long fixed window, uniformly for large rows. -/
def H2 : Prop :=
  let a := fun N i : ℕ =>
    ((∏ j ∈ range N, (j.factorial + 1)) * 10 ^ (i+1) / (∏ j ∈ range N, j.factorial)) % 10
  let W := fun (k N : ℕ) => (range N).filter fun i => ∀ j < k, a N (i+j) ≠ 1
  ∀ b : ℕ, 0 < b → ∃ L : ℕ, ∀ᶠ N in atTop, b * (W L N).card ≤ N

theorem telescope (T W : ℕ → ℕ → ℕ)
    (part : ∀ k N, T k N + W (k+1) N = W k N)
    (step : ∀ k b : ℕ, 0 < b → ∀ᶠ N in atTop, b * (10 * T (k+1) N) ≤ b * (9 * T k N) + N)
    (b : ℕ) (hb : 0 < b) (L : ℕ) :
    ∀ᶠ N in atTop, b * W 0 N + b * (10 * T L N) ≤
      b * W L N + b * (10 * T 0 N) + L * N := by
  induction L with
  | zero => exact Eventually.of_forall fun N => by simp
  | succ k ih =>
    filter_upwards [ih, step k b hb] with N prev next
    have eq := congrArg (fun x : ℕ => b * x) (part k N)
    linarith only [prev, next, eq]

theorem density (T W : ℕ → ℕ → ℕ)
    (start : ∀ N, W 0 N = N)
    (part : ∀ k N, T k N + W (k+1) N = W k N)
    (step : ∀ k b : ℕ, 0 < b → ∀ᶠ N in atTop, b * (10 * T (k+1) N) ≤ b * (9 * T k N) + N)
    (tail : ∀ b : ℕ, 0 < b → ∃ L : ℕ, ∀ᶠ N in atTop, b * W L N ≤ N)
    (b : ℕ) (hb : 0 < b) :
    ∀ᶠ N in atTop, b * N ≤ b * (10 * T 0 N) + N := by
  obtain ⟨L, hL⟩ := tail (2*b) (by positivity)
  -- Split the error allowance between the tail and the L local estimates.
  filter_upwards [hL, telescope T W part step (2*b*(L+1)) (by positivity) L] with N ht hs
  rw [start] at hs
  by_contra! h
  have bad := Nat.mul_lt_mul_of_pos_left h (show 0 < 2*(L+1) by positivity)
  have cut := Nat.mul_le_mul_right (L+1) ht
  linarith only [hs, bad, cut, Nat.zero_le (2*b*(L+1)*(10*T L N)), Nat.zero_le N]

theorem main : H1 → H2 → OMA.R_oeis_a238695_R1_H3_R2.H1 := by
  intro step tail
  let a := fun N i : ℕ =>
    ((∏ j ∈ range N, (j.factorial + 1)) * 10 ^ (i+1) / (∏ j ∈ range N, j.factorial)) % 10
  let W := fun (k N : ℕ) => (range N).filter fun i => ∀ j < k, a N (i+j) ≠ 1
  let T := fun k N => ((W k N).filter fun i => a N (i+k) = 1).card
  have start (N : ℕ) : (W 0 N).card = N := by simp [W]
  have part (k N : ℕ) : T k N + (W (k+1) N).card = (W k N).card := by
    have e : W (k+1) N = (W k N).filter fun i => a N (i+k) ≠ 1 := by
      ext i
      simp only [W, mem_filter, Nat.forall_lt_succ_right, and_assoc]
    rw [e]
    exact card_filter_add_card_filter_not (s := W k N) (fun i => a N (i+k) = 1)
  have hit (N : ℕ) : T 0 N =
      ((range N).filter fun i => ∀ j : Fin 1, a N (i+j.val) = 1).card := by
    simp [T, W]
  intro b hb
  filter_upwards [density T (fun k N => (W k N).card) start part step tail b hb] with N h
  rw [hit] at h
  exact h

end OMA.R_oeis_a238695_R1_H3_R2_H1_R1
