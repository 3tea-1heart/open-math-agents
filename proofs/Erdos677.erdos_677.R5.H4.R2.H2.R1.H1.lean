import OMAReductions.R_Erdos677_erdos_677_R5_H4_R2_H2_R1

-- Credit: @cubeysoft (AI-assisted)
-- For each m, a block of length 14 already fails to divide lcm(1,...,m).
-- Check shorter blocks against all disjoint earlier blocks only when necessary.

namespace Blocks677
open Finset

def block (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => Nat.lcm (block n k) (n + k + 1)

def below (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => f i && below f i

def row (m : ℕ) : Bool :=
  below (fun i =>
    let k := i+1
    let b := block m k
    block 0 m % b != 0 ||
      (decide (k < 14) && below (fun n => b != block n k) (m+1-k))) 14

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem table : below row 301 = true := by decide +kernel

-- Adapted from the zero-start recurrence in the companion proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos677.erdos_677.R5.H3.lean#L22-L36
lemma block_eq (n k : ℕ) : block n k = lcmInterval n k := by
  induction k with
  | zero => simp [block, lcmInterval]
  | succ k ih =>
    rw [block, ih]
    unfold lcmInterval
    have hs : Ioc n (n + (k + 1)) = insert (n + k + 1) (Ioc n (n + k)) := by
      ext x
      simp only [mem_Ioc, mem_insert]
      omega
    rw [hs, Finset.lcm_insert, id_eq, Nat.lcm_comm]
    exact Nat.dvd_antisymm
      (Nat.lcm_dvd (dvd_lcm_left _ _) (dvd_lcm_right _ _))
      (lcm_dvd (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _))

lemma at_index {f : ℕ → Bool} {r i : ℕ} (h : below f r = true) (hi : i < r) :
    f i = true := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [below, Bool.and_eq_true_iff] at h
    obtain hlt | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)
    · exact ih h.2 hlt
    · exact h.1

-- Truncate the second block. Its LCM divides the common value,
-- which in turn divides the LCM of the prefix ending at m.
theorem disjoint {m n k : ℕ} (hm : m ≤ 300) (hk : 0 < k) (hgap : n + k ≤ m) :
    lcmInterval m k ≠ lcmInterval n k := by
  intro he
  let t := min k 14
  have ht : 0 < t := by omega
  have hd : block m t ∣ block 0 m := by
    rw [block_eq, block_eq]
    have sub : lcmInterval m t ∣ lcmInterval m k := by
      apply Finset.lcm_mono
      intro x hx
      rw [mem_Ioc] at hx ⊢
      omega
    rw [he] at sub
    refine dvd_trans sub ?_
    apply Finset.lcm_mono
    intro x hx
    rw [mem_Ioc] at hx ⊢
    omega
  have hr := at_index table (show m < 301 by omega)
  unfold row at hr
  have h := at_index hr (show t - 1 < 14 by omega)
  dsimp only at h
  rw [Nat.sub_add_cancel ht, Bool.or_eq_true_iff] at h
  rcases h with h | h
  · exact (bne_iff_ne.mp h) (Nat.dvd_iff_mod_eq_zero.mp hd)
  · obtain ⟨hsmall, hcheck⟩ := Bool.and_eq_true_iff.mp h
    have : t < 14 := of_decide_eq_true hsmall
    have htk : t = k := by omega
    have hn := at_index hcheck (show n < m + 1 - t by omega)
    exact (bne_iff_ne.mp hn) (by rw [block_eq, block_eq, htk, he])

end Blocks677

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R5_H4_R2_H2_R1.H1 := by
  intro m n k hm hk hgap _ _ _ _ _
  exact Blocks677.disjoint hm hk (by omega)
