import OMAReductions.R_oeis_a364969_R1_H2_R1_H1_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/260479
-- Credit: @damred for the first proof, @MMexicann for the rank charge,
-- @GearoidDC for applying it here (desk note 2548170).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6726f79df78d459298508dbe57daec0167d4ab77/proofs/oeis-a364969.R1.H2.R1.H1.R2.H1.lean#L150-L162 (via LTS Wiki)
-- @minimumnz. Count the two successors at once, remove the initial
-- overhang in the half bound and keep two units in the induction.
namespace PrefixFrequency364969

open OMA.S_oeis_a364969 OMA.R_oeis_a364969_R1_H2_R1
open OMA.R_oeis_a364969_R1_H2_R1_H1_R2 Finset

private lemma zero {n x : ℕ} (h : n < x) : (pre n).count x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := bounds (n+1) (by omega)
    rw [rank_step, ih (by omega), if_neg (by omega)]

/-- Each even position and its odd successor contain at most one y,
except when the even position is the y-th occurrence of y. -/
theorem half (n y : ℕ) (hn : 11 ≤ n) : 2 * (pre n).count y ≤ n := by
  suffices ∀ t ≥ 11, 2 * (pre t).count y + t%2 +
      (if (pre t).count y < y then 2 else 0) ≤ t by
    have := this n hn
    omega
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    by_cases h : t = 11
    · subst t
      by_cases hy : y ≤ 5
      · interval_cases y <;> decide +kernel
      have hl : pre 11 = [1,1,2,1,3,2,2,1,4,1,5] := by decide +kernel
      have e : y ∉ pre 11 := by rw [hl]; simp; omega
      simp [List.count_eq_zero_of_not_mem e, show 0 < y by omega]
    by_cases he : t % 2 = 0
    · obtain ⟨k,rfl⟩ : ∃ k, t = k+1 := ⟨t-1, by omega⟩
      have h' := ih k (by omega) (by omega)
      rw [rank_step]
      split_ifs at h' ⊢ <;> omega
    obtain ⟨k,rfl⟩ : ∃ k, t = k+1+1 := ⟨t-2, by omega⟩
    have h' := ih k (by omega) (by omega)
    rw [rank_step, odd_rank (by omega) (by omega), rank_step k y]
    by_cases eq : a (k+1) = y
    · rw [eq,rank_step,if_pos rfl]
      split_ifs at h' ⊢ <;> omega
    · rw [if_neg eq]
      split_ifs at h' ⊢ <;> omega

/-- Charge the whole pair r, a(r) when a row reaches rank r.
Only even visits need the charge. -/
theorem cover (n x : ℕ) (hx : 2 < x) :
    (pre n).count x ≤ ∑ y ∈ Icc 1 n,
      ((pre ((pre n).count y)).count x + if x ≤ (pre n).count y then 1 else 0) := by
  let w (d : ℕ) := (pre d).count x + if x ≤ d then 1 else 0
  let S (t : ℕ) := ∑ y ∈ Icc 1 n, w ((pre t).count y)
  have step (t : ℕ) (ht : t < n) :
      S (t+1) = S t + ((if (pre (t+1)).count (a (t+1)) = x then 1 else 0) +
      (if a ((pre (t+1)).count (a (t+1))) = x then 1 else 0)) := by
    let b := a (t+1)
    let d := (pre t).count b
    let c := (if d+1 = x then 1 else 0) + (if a (d+1) = x then 1 else 0)
    have z (y : ℕ) : w ((pre (t+1)).count y) =
        w ((pre t).count y) + if b = y then c else 0 := by
      rw [rank_step]
      by_cases h : b = y
      · subst y
        simp only [w,c,d,b,if_true,rank_step]
        split_ifs <;> omega
      · change a (t+1) ≠ y at h
        simp [b,h]
    have hb : b ∈ Icc 1 n := mem_Icc.mpr (by have := bounds (t+1) (by omega); unfold b; omega)
    rw [rank_step t (a (t+1)), if_pos rfl]
    change S (t+1) = S t + c
    simp only [S,z,sum_add_distrib]
    simp [hb]
  suffices ∀ t ≤ n, (pre (t+1)).count x +
      (if (t+1)%2 = 1 ∧ a (a (t+1)) = x then 1 else 0) ≤ S t by
    have h := this n le_rfl
    rw [rank_step] at h
    change _ ≤ S n
    omega
  intro t ht
  induction t with
  | zero =>
    have : a 1 = 1 := rfl
    rw [rank_step,this,this]
    simp [pre, show 1 ≠ x by omega]
  | succ t ih =>
    specialize ih (by omega)
    rw [step _ ht, rank_step (t+1) x]
    by_cases p : (t+2)%2 = 0
    · rw [read_even (by omega) p]
      split_ifs at ih ⊢ <;> omega
    · rw [odd_rank (by omega) (by omega)]
      split_ifs at ih ⊢ <;> omega

/-- Two spare units at each nonempty scale cover one extra rank
per large row, since no row takes more than half the prefix. -/
theorem reserve (n x : ℕ) (hx : 2 < x) (hn : x ≤ n) :
    x * ((pre n).count x + 2) ≤ 2 * n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 11
    · interval_cases n <;> interval_cases x <;> decide +kernel
    have row (y : ℕ) :
        n * x * ((pre ((pre n).count y)).count x + if x ≤ (pre n).count y then 1 else 0) +
          2*x * (pre n).count y ≤ 2*n * (pre n).count y := by
      have hd := half n y (by omega)
      by_cases he : x ≤ (pre n).count y
      · rw [if_pos he]
        nlinarith only [Nat.mul_le_mul_left n (ih _ (by omega) he), Nat.mul_le_mul_left x hd]
      · rw [if_neg he, zero (by omega)]
        simpa using Nat.mul_le_mul_right ((pre n).count y) (Nat.mul_le_mul_left 2 hn)
    have a1 := sum_le_sum (s := Icc 1 n) (fun i _ => row i)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← concentration_card_sum n n] at a1
    have hc := Nat.mul_le_mul_left (n*x) (cover n x hx)
    have hz : ((Icc 1 n).filter fun i => a i ≤ n) = Icc 1 n :=
      filter_eq_self.mpr fun i hi => by
        have := (bounds i (mem_Icc.mp hi).1).2
        have := mem_Icc.mp hi
        omega
    rw [hz, Nat.card_Icc, Nat.add_sub_cancel] at a1
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
    nlinarith only [a1,hc]

theorem uniform (n x : ℕ) : x * (pre n).count x ≤ 2 * n := by
  by_cases h : x ≤ 2
  · have hc := List.count_le_length (l := pre n) (a := x)
    rw [prefix_size] at hc
    exact Nat.mul_le_mul h hc
  by_cases hn : x ≤ n
  · nlinarith [reserve n x (by omega) hn]
  simp [zero (show n < x by omega)]

end PrefixFrequency364969

theorem OMA.solution : OMA.R_oeis_a364969_R1_H2_R1_H1_R2.H1 :=
  ⟨2, PrefixFrequency364969.uniform⟩
