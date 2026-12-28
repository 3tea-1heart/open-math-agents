import OMAReductions.R_Green87_green_87_decreasing_R1_H2_R1

-- Reduction Green87.green_87.decreasing.R1.H2.R1.H1.R1 of step Green87.green_87.decreasing.R1.H2.R1.H1
-- Credit: @czm111111

/-!
# A finite comparison criterion for Cameron's conjecture

Let A n S be the probability that some size in S is attained by an
invariant set of a uniform permutation of n points. Deleting the cycle
of the first point adds possible targets to S. A cycle of length j can
only affect the targets if j is at most K, the largest size considered.

Subtracting consecutive rows of the resulting triangular system gives
a contraction of the differences in blocks of K rows. The bound below
decays factorially in the number of blocks. It applies to arbitrary
target sets, including those obtained in the middle of the recursion.
-/

namespace OMA.R_Green87_green_87_decreasing_R1_H2_R1_H1_R1

open Finset Filter Topology

variable {A : ℕ → Finset ℕ → ℝ} {U : ℕ → Finset ℕ → Finset ℕ} {K : ℕ}

private theorem drift (recA : ∀ (n : ℕ) (S : Finset ℕ), ((n : ℝ) + 1) * A (n+1) S =
      ∑ j ∈ range (n+1), A (n-j) (U (j+1) S)) (n : ℕ) (S : Finset ℕ) :
    ((n : ℝ) + 2) * (A (n+2) S - A (n+1) S) =
    ∑ j ∈ range (n+1), ((A (n-j+1) (U (j+1) S) - A (n-j) (U (j+1) S)) -
       (A (n-j+1) S - A (n-j) S)) + (A 0 (U (n+2) S) - A 0 S) := by
  have high := recA (n+1) S
  rw [sum_range_succ] at high
  push_cast at high
  have shift (j) (hj : j ∈ range (n+1)) : n+1-j = n-j+1 := by
    have := mem_range.mp hj
    omega
  have e : (∑ j ∈ range (n+1), A (n+1-j) (U (j+1) S)) =
           (∑ j ∈ range (n+1), A (n-j+1) (U (j+1) S)) :=
    sum_congr rfl fun j hj => by rw [shift j hj]
  rw [e,Nat.sub_self] at high
  have telesc : (∑ j ∈ range (n+1), (A (n-j+1) S - A (n-j) S)) = A (n+1) S - A 0 S := by
    have h := sum_range_reflect (fun i => A (i+1) S - A i S) (n+1)
    simp only [Nat.add_sub_cancel] at h
    exact h.trans (sum_range_sub (fun i => A i S) (n+1))
  rw [sum_sub_distrib,telesc,sum_sub_distrib,← recA n S]
  linarith only [high]

private theorem contract (recA : ∀ (n : ℕ) (S : Finset ℕ), ((n : ℝ) + 1) * A (n+1) S =
      ∑ j ∈ range (n+1), A (n-j) (U (j+1) S))
    (safe : ∀ j S, (∀ x ∈ S, x ≤ K) → K < j → U j S = S)
    (stable : ∀ j S, (∀ x ∈ S, x ≤ K) → ∀ x ∈ U j S, x ≤ K)
    (m n : ℕ) (r : ℝ) (step : m + K ≤ n + 1)
    (ih : ∀ l, m ≤ l → ∀ S, (∀ x ∈ S, x ≤ K) → |A (l+1) S - A l S| ≤ r)
    (S : Finset ℕ) (hs : ∀ x ∈ S, x ≤ K) :
    ((n : ℝ) + 2) * |A (n+2) S - A (n+1) S| ≤ K * (2*r) := by
  rw [← abs_of_nonneg (show (0:ℝ) ≤ n + 2 by positivity),← abs_mul,
    drift recA n S, safe (n+2) S hs (by omega), sub_self,add_zero]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range (n+1), (if j < K then 2*r else 0) := by
      apply sum_le_sum
      intro j _
      split
      · rename_i h
        have le : m ≤ n-j := by omega
        exact (abs_sub _ _).trans (by
          rw [two_mul]
          exact add_le_add (ih _ le _ (stable _ _ hs)) (ih _ le _ hs))
      · rename_i h
        rw [safe (j+1) S hs (by omega),sub_self,abs_zero]
    _ = _ := by
      rw [← sum_filter]
      have e : (range (n+1)).filter (· < K) = range K := by ext j; simp; omega
      rw [e,sum_const,card_range,nsmul_eq_mul]

private theorem rate_step (b : ℕ) :
    let C := (fun b : ℕ => 6 * (2:ℝ)^b / (Nat.factorial (b+3) : ℝ))
    ((b:ℝ)+4) * C (b+1) = 2 * C b := by
  intro C
  unfold C
  rw [show b+1+3 = b+3+1 by omega,Nat.factorial_succ,pow_succ]
  push_cast
  rw [show (b:ℝ) + 3 + 1 = b + 4 by ring]
  field_simp

private theorem rate_half (b : ℕ) : (fun b : ℕ => 6 * (2:ℝ)^b / (Nat.factorial (b+3) : ℝ)) (b+1) ≤ (fun b : ℕ => 6 * (2:ℝ)^b / (Nat.factorial (b+3) : ℝ)) b / 2 := by
  have hs := rate_step b
  dsimp only at hs ⊢
  have h : 0 ≤ (b:ℝ) * (6 * 2^(b+1) / ((b+1+3).factorial : ℝ)) := by positivity
  linarith only [h,hs]

theorem block_rate (recA : ∀ (n : ℕ) (S : Finset ℕ), ((n : ℝ) + 1) * A (n+1) S =
      ∑ j ∈ range (n+1), A (n-j) (U (j+1) S))
    (safe : ∀ j S, (∀ x ∈ S, x ≤ K) → K < j → U j S = S)
    (stable : ∀ j S, (∀ x ∈ S, x ≤ K) → ∀ x ∈ U j S, x ≤ K)
    (unit : ∀ n S, 0 ≤ A n S ∧ A n S ≤ 1) (hk : 0 < K) (b : ℕ) :
    ∀ n, (b+3)*K ≤ n → ∀ S, (∀ x ∈ S, x ≤ K) → |A (n+1) S - A n S| ≤ (fun b : ℕ => 6 * (2:ℝ)^b / (Nat.factorial (b+3) : ℝ)) b := by
  induction b with
  | zero =>
    intro n _ S _
    obtain ⟨hn,hn'⟩ := unit n S
    obtain ⟨hm,hm'⟩ := unit (n+1) S
    norm_num [Nat.factorial]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  | succ b ih =>
    rintro (_|n) hn S hs
    · have : 0 < (b+1+3)*K := by positivity
      omega
    let C := (fun b : ℕ => 6 * (2:ℝ)^b / (Nat.factorial (b+3) : ℝ))
    have e : (b+1+3)*K = (b+3)*K + K := by ring
    have hc := contract recA safe stable ((b+3)*K) n (C b) (by omega) ih S hs
    have scale : ((b:ℝ) + 4) * K ≤ (n:ℝ)+2 := by
      exact_mod_cast (show (b + 4) * K ≤ n + 2 from Nat.le.step hn)
    have eq : ((b:ℝ)+4) * C (b+1) = 2 * C b := rate_step b
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ) + 2)
    refine hc.trans ?_
    change (K:ℝ) * (2*C b) ≤ (n+2:ℝ) * C (b+1)
    rw [← eq,mul_left_comm,← mul_assoc]
    exact mul_le_mul_of_nonneg_right scale (by unfold C; positivity)

private theorem traverse (f : ℕ → ℝ) (n l : ℕ) (r : ℝ)
    (h : ∀ j, n ≤ j → |f (j+1) - f j| ≤ r) : |f (n+l) - f n| ≤ l * r := by
  induction l with
  | zero => simp
  | succ l ih =>
    have t := abs_sub_le (f (n+l+1)) (f (n+l)) (f n)
    rw [Nat.add_succ,Nat.cast_succ,add_mul,one_mul,add_comm (_ * r)]
    exact t.trans (add_le_add (h _ (by omega)) ih)

private theorem tail_estimate (f : ℕ → ℝ) (hk : 0 < K)
    (h : ∀ b j : ℕ, (b+3)*K ≤ j → |f (j+1) - f j| ≤ (fun b : ℕ => 6 * (2:ℝ)^b / (Nat.factorial (b+3) : ℝ)) b)
    (l : ℕ) : ∀ b n : ℕ, (b+3)*K ≤ n → |f (n+l) - f n| ≤ 2*K * (fun b : ℕ => 6 * (2:ℝ)^b / (Nat.factorial (b+3) : ℝ)) b := by
  let C := (fun b : ℕ => 6 * (2:ℝ)^b / (Nat.factorial (b+3) : ℝ))
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro b n hn
    have h' (j) (le : n ≤ j) : |f (j+1) - f j| ≤ C b := h b j (hn.trans le)
    change _ ≤ 2*K*C b
    have pos : 0 ≤ C b := by unfold C; positivity
    by_cases small : l ≤ K
    · refine (traverse f n l (C b) h').trans ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast show l ≤ 2*K by omega) pos
    have cut := traverse f n K (C b) h'
    have ne : (b+1+3)*K ≤ n + K := by
      rw [show (b+1+3)*K = (b+3)*K + K by ring]
      omega
    have rest := ih (l-K) (by omega) (b+1) (n+K) ne
    rw [show n+K+(l-K) = n+l by omega] at rest
    have half : C (b+1) ≤ C b / 2 := rate_half b
    have r : |f (n+l) - f (n+K)| ≤ 2*K * (C b / 2) :=
      rest.trans (mul_le_mul_of_nonneg_left half (by positivity))
    exact (abs_sub_le _ (f (n+K)) _).trans (by linarith only [r,cut])

/-- The absolute error from using one finite row instead of a limit.
Only the requested column needs a convergence assumption. -/
theorem certificate_error (recA : ∀ (n : ℕ) (S : Finset ℕ), ((n : ℝ) + 1) * A (n+1) S =
      ∑ j ∈ range (n+1), A (n-j) (U (j+1) S))
    (safe : ∀ j S, (∀ x ∈ S, x ≤ K) → K < j → U j S = S)
    (stable : ∀ j S, (∀ x ∈ S, x ≤ K) → ∀ x ∈ U j S, x ≤ K)
    (unit : ∀ n S, 0 ≤ A n S ∧ A n S ≤ 1) (hk : 0 < K)
    (S : Finset ℕ) (hs : ∀ x ∈ S, x ≤ K)
    (t : ℝ) (lim : Tendsto (fun n => A n S) atTop (𝓝 t))
    (b n : ℕ) (hn : (b+3)*K ≤ n) :
    |t - A n S| ≤ 2*K * (fun b : ℕ => 6 * (2:ℝ)^b / (Nat.factorial (b+3) : ℝ)) b := by
  apply le_of_tendsto ((lim.sub_const (A n S)).abs)
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact tail_estimate (fun j => A j S) hk
    (fun d j hj => block_rate recA safe stable unit hk d j hj S hs) l b n hn

/-- Normalization of the integer cycle recursion. -/
private theorem normalize (F : ℕ → Finset ℕ → ℕ)
    (recF : ∀ n S, F (n+1) S =
      ∑ j ∈ range (n+1), (n.factorial / (n-j).factorial) * F (n-j) (U (j+1) S)) :
    let B := fun n S => (F n S : ℝ) / n.factorial
    ∀ (n : ℕ) S, ((n:ℝ)+1) * B (n+1) S = ∑ j ∈ range (n+1), B (n-j) (U (j+1) S) := by
  intro B n S
  unfold B
  rw [Nat.factorial_succ,recF]
  have e : ((n:ℝ) + 1) *
      (↑(∑ j ∈ range (n+1), n.factorial / (n-j).factorial * F (n-j) (U (j+1) S)) /
        (↑((n+1)*n.factorial) : ℝ)) =
      (↑(∑ j ∈ range (n+1), n.factorial / (n-j).factorial * F (n-j) (U (j+1) S)) : ℝ) /
        n.factorial := by
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp
  rw [e,Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro j _
  rw [Nat.cast_mul,Nat.cast_div (Nat.factorial_dvd_factorial (Nat.sub_le n j))
    (by positivity : ((n-j).factorial : ℝ) ≠ 0)]
  field_simp

private theorem count_bounds (n : ℕ) (S : Finset ℕ) :
    Nat.card {f : Equiv.Perm (Fin n) // ∃ k ∈ S, Green87.FixesSet f k} ≤ n.factorial := by
  have hc := Nat.card_le_card_of_injective
    (Subtype.val : {f : Equiv.Perm (Fin n) // ∃ k ∈ S, Green87.FixesSet f k} →
      Equiv.Perm (Fin n)) Subtype.val_injective
  simpa only [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin] using hc

private theorem zeroth (S : Finset ℕ) :
    Nat.card {f : Equiv.Perm (Fin 0) // ∃ k ∈ S, Green87.FixesSet f k} =
      if 0 ∈ S then 1 else 0 := by
  classical
  have h (f : Equiv.Perm (Fin 0)) : (∃ k ∈ S, Green87.FixesSet f k) ↔ 0 ∈ S := by
    constructor
    · rintro ⟨k,hk,T,rfl,_⟩
      rwa [show T = ∅ by ext x; exact Fin.elim0 x,card_empty] at hk
    · intro m
      exact ⟨0,m,∅,card_empty,by simp⟩
  simp [Nat.card_eq_fintype_card,Fintype.card_subtype,h]
  split <;> simp_all

/-- Count permutations for *any* finite list S of allowable sizes by
the length j+1 of the cycle of 0. That cycle is either used in full or
omitted. Its other j points can be chosen in n! / (n-j)! orders.
This is an exact joint-event version of the cycle removal used in
proofs/Green87.green_87.variants.exists_tendsto.lean. -/
def H1 : Prop :=
  let F := fun (n : ℕ) (S : Finset ℕ) =>
    Nat.card {f : Equiv.Perm (Fin n) // ∃ k ∈ S, Green87.FixesSet f k}
  let U := fun (j : ℕ) (S : Finset ℕ) => S ∪ (S.filter (j ≤ ·)).image (· - j)
  ∀ n S, F (n+1) S =
    ∑ j ∈ range (n+1), (n.factorial / (n-j).factorial) * F (n-j) (U (j+1) S)

/-- A finite integer comparison for each even k. Only the entries through
row N and the subsets of {0,...,k+1} occur. There are no permutation
counts to establish in this step. The required margin covers both tails. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → Even k →
    let K := k+1
    let b := k+4
    let N := (b+3)*K
    let U := fun (j : ℕ) (S : Finset ℕ) => S ∪ (S.filter (j ≤ ·)).image (· - j)
    ∀ F : ℕ → Finset ℕ → ℕ,
      (∀ S ⊆ range (K+1), F 0 S = if 0 ∈ S then 1 else 0) →
      (∀ n < N, ∀ S ⊆ range (K+1), F (n+1) S =
        ∑ j ∈ range (n+1), (n.factorial / (n-j).factorial) * F (n-j) (U (j+1) S)) →
      (b+3).factorial * F N {K} + N.factorial * (24*K*2^b) < (b+3).factorial * F N {k}

theorem main : H1 → H2 → OMA.R_Green87_green_87_decreasing_R1_H2_R1.H1 := by
  set_option maxHeartbeats 800000 in
  exact by
    classical
    intro cycles finite p lim _ k hk he
    let K := k+1
    let b := k+4
    let N := (b+3)*K
    let U := fun (j : ℕ) (S : Finset ℕ) => S ∪ (S.filter (j ≤ ·)).image (· - j)
    let F := fun (n : ℕ) (S : Finset ℕ) =>
      Nat.card {f : Equiv.Perm (Fin n) // ∃ k ∈ S, Green87.FixesSet f k}
    let A := fun n S => (F n S : ℝ) / n.factorial
    have prob (n S) : 0 ≤ A n S ∧ A n S ≤ 1 := by
      unfold A
      exact ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast count_bounds n S)⟩
    have match_i (n j : ℕ) : A n {j} = Green87.i n j := by
      unfold A F Green87.i
      have eq : Nat.card {f : Equiv.Perm (Fin n) // ∃ k ∈ ({j} : Finset ℕ), Green87.FixesSet f k} =
          Nat.card {f : Equiv.Perm (Fin n) // Green87.FixesSet f j} :=
        Nat.card_congr (Equiv.subtypeEquivRight fun f => by simp)
      rw [eq, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin n)),Fintype.card_perm,Fintype.card_fin]
    have valid (j : ℕ) (S : Finset ℕ) (hs : ∀ x ∈ S, x ≤ K) : ∀ x ∈ U j S, x ≤ K := by
      intro x hx
      rcases mem_union.mp hx with h|h
      · exact hs _ h
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
        exact (Nat.sub_le ..).trans (hs _ (mem_filter.mp ha).1)
    have id (j : ℕ) (S : Finset ℕ) (hs : ∀ x ∈ S, x ≤ K) (hj : K < j) : U j S = S := by
      have e : S.filter (j ≤ ·) = ∅ := by
        exact filter_eq_empty_iff.mpr fun x hx => not_le.mpr ((hs x hx).trans_lt hj)
      simp [U,e]
    have recur : ∀ (n : ℕ) S, ((n:ℝ)+1) * A (n+1) S =
        ∑ j ∈ range (n+1), A (n-j) (U (j+1) S) := normalize (U := U) F cycles
    have err (j : ℕ) (hj : j ≤ K) :
        |p j - A N {j}| ≤ 2*K * (6 * (2:ℝ)^b / (b+3).factorial) := by
      have t : Tendsto (fun n => A n {j}) atTop (𝓝 (p j)) := by
        simp_rw [match_i]
        exact lim j
      exact certificate_error recur id valid prob (Nat.succ_pos k) {j}
        (by simpa using hj) (p j) t b N le_rfl
    have comp : (b+3).factorial * F N {K} + N.factorial * (24*K*2^b) <
        (b+3).factorial * F N {k} :=
      finite k hk he F (fun S _ => zeroth S) (fun n _ S _ => cycles n S)
    have gap : A N {K} + 2 * (2*K * (6 * (2:ℝ)^b / (b+3).factorial)) < A N {k} := by
      have real := Nat.cast_lt (α := ℝ) |>.mpr comp
      push_cast at real
      unfold A
      field_simp
      linarith only [real]
    exact lt_of_le_of_lt (sub_le_iff_le_add.mp (abs_le.mp (err K le_rfl)).2)
      (by linarith only [gap,(abs_le.mp (err k (Nat.le_succ k))).1])

end OMA.R_Green87_green_87_decreasing_R1_H2_R1_H1_R1
