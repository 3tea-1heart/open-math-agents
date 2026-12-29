import OMAReductions.R_OeisA223086_conjecture_R3

-- Reduction OeisA223086.conjecture.R3.H2.R1 of step OeisA223086.conjecture.R3.H2
-- Credit: @dchaplinsky

namespace OMA.R_OeisA223086_conjecture_R3_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/279763
-- Credit: @Antamansid for the prefix criterion with prescribed spacing.
open Finset OeisA223086

/-- The imbalance in a block counts odd minus even inputs.
Eventually the mean square imbalance on blocks of length 32 is at most 40,
when stopping after an even number of blocks. -/
def H1 : Prop :=
  let b185 (x k : ℕ) := ∑ i ∈ range k, (step^[i] x)%2
  let z185 (i : ℕ) : ℤ := 2 * (b185 (step^[32*i] 64) 32 : ℤ) - 32
  ∃ K : ℕ, ∀ n : ℕ, K ≤ n → ∑ i ∈ range (2*n), (z185 i)^2 ≤ 80*(n:ℤ)

/-- On arbitrarily long prefixes, the mean product of the two imbalances
in a pair of successive blocks is at most 16. Use disjoint pairs. -/
def H2 : Prop :=
  let b185 (x k : ℕ) := ∑ i ∈ range k, (step^[i] x)%2
  let z185 (i : ℕ) : ℤ := 2 * (b185 (step^[32*i] 64) 32 : ℤ) - 32
  ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧
    ∑ i ∈ range n, z185 (2*i) * z185 (2*i+1) ≤ 16*(n:ℤ)

theorem momPair185 (f : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ range (2*n), f i) = ∑ i ∈ range n, (f (2*i) + f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

theorem momEstimate185 (f : ℕ → ℤ) (n : ℕ)
    (bound : ∑ i ∈ range (2*n), (f i)^2 ≤ 80*(n:ℤ))
    (cross : ∑ i ∈ range n, f (2*i) * f (2*i+1) ≤ 16*(n:ℤ)) :
    125 * (∑ i ∈ range (2*n), f i) ≤ 1328*(n:ℤ) := by
  have sq : (∑ i ∈ range n, (f (2*i) + f (2*i+1))^2) ≤ 112*(n:ℤ) := by
    calc
      _ = (∑ i ∈ range (2*n), (f i)^2) + 2 * ∑ i ∈ range n, f (2*i) * f (2*i+1) := by
        rw [momPair185, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        ring
      _ ≤ _ := by linarith
  have cs : (∑ i ∈ range (2*n), f i)^2 ≤ (n:ℤ)*(112*n) := by
    rw [momPair185]
    refine le_trans sq_sum_le_card_mul_sum_sq ?_
    rw [card_range]
    exact mul_le_mul_of_nonneg_left sq (by positivity)
  have scales : (125 * ∑ i ∈ range (2*n), f i)^2 ≤ (1328*(n:ℤ))^2 := by
    nlinarith only [cs, sq_nonneg (n:ℤ)]
  exact le_of_sq_le_sq scales (by positivity)

theorem momBlock185 (x k m : ℕ) :
    let b185 (x k : ℕ) := ∑ i ∈ range k, (step^[i] x)%2
    (∑ i ∈ range m, (2 * (b185 (step^[k*i] x) k : ℤ) - k)) =
      2 * (b185 x (k*m) : ℤ) - k*m := by
  intro b185
  induction m with
  | zero => simp [b185]
  | succ m ih =>
    have nextBlock : b185 x (k*m + k) =
        b185 x (k*m) + b185 (step^[k*m] x) k := by
      unfold b185
      rw [sum_range_add]
      refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
      rw [Nat.add_comm (k*m), Function.iterate_add_apply]
    rw [sum_range_succ, ih, Nat.mul_succ, nextBlock, Nat.cast_add, Nat.cast_succ]
    ring

-- Rounding N down to a multiple of any d ≤ D loses fewer than D steps.
theorem finiteCover185 (x N D : ℕ) (_hD : 0 < D) (hN : D < N)
    :
    let b185 (x k : ℕ) := ∑ i ∈ range k, (step^[i] x)%2
    1000*b185 x N < 584*(N-D) →
    ∀ d : ℕ, 1 ≤ d → d ≤ D →
      ∃ t : ℕ, 0 < t ∧ N-D < d*t ∧ d*t ≤ N ∧ 1000*b185 x (d*t) < 584*(d*t) := by
  intro b185 low d hd leD
  have lower : N-D < d*(N/d) := by
    have := Nat.mod_add_div N d
    have := Nat.mod_lt N hd
    omega
  have upper : d*(N/d) ≤ N := Nat.mul_div_le N d
  have mono : b185 x (d*(N/d)) ≤ b185 x N := by
    exact sum_le_sum_of_subset_of_nonneg (range_mono upper) fun _ _ _ => Nat.zero_le _
  exact ⟨N/d, Nat.div_pos (leD.trans hN.le) hd, lower, upper, by omega⟩

theorem main : H1 → H2 → OMA.R_OeisA223086_conjecture_R3.H2 := by
  intro h1 h2 d hd
  let b185 (x k : ℕ) := ∑ i ∈ range k, (step^[i] x)%2
  let z185 (i : ℕ) : ℤ := 2 * (b185 (step^[32*i] 64) 32 : ℤ) - 32
  obtain ⟨K,hK⟩ := h1
  obtain ⟨n,hn,hc⟩ := h2 (max (10*d) K)
  have hn' := (le_max_left _ _).trans hn
  have h := momEstimate185 z185 n (hK n ((le_max_right _ _).trans hn)) hc
  have blocks (m : ℕ) :
      (∑ i ∈ range m, z185 i) = 2 * (b185 64 (32*m) : ℤ) - 32*m :=
    momBlock185 64 32 m
  rw [blocks, show 32*(2*n)=64*n by ring] at h
  have low : 1000*b185 64 (64*n) ≤ 583*(64*n) := by omega
  have cut : 1000*b185 64 (64*n) < 584*(64*n-d) := by omega
  obtain ⟨t,ht,_,_,good⟩ :=
    finiteCover185 64 (64*n) d (by omega) (by omega) cut d (by omega) le_rfl
  exact ⟨t,ht,Or.inl good⟩

end OMA.R_OeisA223086_conjecture_R3_H2_R1
