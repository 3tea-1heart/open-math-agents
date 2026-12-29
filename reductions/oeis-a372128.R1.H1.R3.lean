import OMAReductions.R_oeis_a372128_R1

-- Reduction oeis-a372128.R1.H1.R3 of step oeis-a372128.R1.H1
-- Credit: @Cube-Oakley

/-!
Let R be a power of two first seen at position 2n. Look at just the
even positions from 2n through 4n-2. If a two-bit m ≤ n is absent through
position 4n+1 and a(4n) ≥ m, one of these positions must contain R+m.
The exclusion of the odd positions uses the much earlier
occurrence of each individual bit of m. No assumptions on the smaller
gaps of the sequence are needed.

The two remaining questions concern the size of one child of R and
which positive differences occur between even positions. Both are open.
The small cases are proved below by replaying the greedy rule.
-/

namespace OMA.R_oeis_a372128_R1_H1_R3
open OMA.S_oeis_a372128 OMA.R_oeis_a372128_R1

/-- A linear lower bound at the steps whose parent is a power of two. -/
def H1 : Prop :=
  ∀ t n : ℕ, 128 < n → a (2*n) = 2^t → n ≤ a (4*n)

/-- For each non-power d above 128, some power R appears at a position
at least 2d and R+d is absent from the early left children in that row. -/
def H2 : Prop :=
  ∀ s d : ℕ, 7 ≤ s → 2^s < d → d < 2^(s+1) →
    ∃ t n : ℕ, d ≤ n ∧ a (2*n) = 2^t ∧
      ∀ j, n ≤ j → j < 2*n → a (2*j) ≠ 2^t + d

theorem before_open {t k : ℕ} (op : a (2*k+2) = 2^t) :
    ∀ y ∈ terms k, y < 2^t := by
  intro y hy
  by_contra! large
  obtain ⟨i, hi, he⟩ := history_mem.mp (power_mem_of_large ⟨y, hy, large⟩)
  have := seq_injective (Nat.succ_pos i) (Nat.succ_pos _) (he.trans op.symm)
  omega

theorem previous_pair {b k n y : ℕ} (hk : k ≤ n) (lo : ∀ z ∈ terms k, z < b)
    (hy : b ≤ y) (mem : y ∈ terms n) :
    ∃ j, k ≤ j ∧ j < n ∧ (a (2*j+2) = y ∨ a (2*j+3) = y) := by
  induction n, hk using Nat.le_induction with
  | base => exact False.elim ((not_lt_of_ge hy) (lo y mem))
  | succ n hn ih =>
    have step : terms (n+1) = a (2*n+3) :: a (2*n+2) :: terms n := by
      rw [right_value, left_value, ← parent_eq_value]
      rfl
    rw [step, List.mem_cons, List.mem_cons] at mem
    rcases mem with h | h | old
    · exact ⟨n, hn, by omega, Or.inr h.symm⟩
    · exact ⟨n, hn, by omega, Or.inl h.symm⟩
    obtain ⟨j, hj, hj', e⟩ := ih old
    exact ⟨j, hj, by omega, e⟩

theorem no_early_right {r s t k j : ℕ} (hrs : r < s) (hst : s < t)
    (op : a (2*k+2) = 2^t) (delay : 2^s ≤ k)
    (gap : 2^r+2^s ∉ terms k) (hj : k ≤ j) (early : j < 2*k+1) :
    a (2*j+3) ≠ 2^t + (2^r+2^s) := by
  intro hit
  have small : (2:ℕ)^r < 2^s := Nat.pow_lt_pow_right (by decide) hrs
  have size : (2:ℕ)^r+2^s < 2^t := by
    have h : (2:ℕ)^(s+1) ≤ 2^t := Nat.pow_le_pow_right (by decide) hst
    rw [pow_succ] at h
    omega
  have old : a (j+1) ∈ terms k := history_mem.mpr ⟨j, early, rfl⟩
  have low := before_open op _ old
  have joined := congrArg (fun z : ℕ => z % 2^t) hit
  rw [right_value, Nat.or_comm, Nat.or_mod_two_pow, Nat.mod_eq_of_lt low,
    Nat.add_mod_left, Nat.mod_eq_of_lt size, ← Nat.or_two_pow_eq_add_of_lt small] at joined
  have ne : a (j+1) ≠ 2^r ||| 2^s := by
    rw [Nat.or_two_pow_eq_add_of_lt small]
    exact fun eq => gap (eq ▸ old)
  have late (u : ℕ) (bound : (2:ℕ)^u ≤ k) : a (j+1) ≠ 2^u := by
    intro e
    obtain ⟨i, hi, hle, he⟩ := dyadic_coverage u
    have := seq_injective (Nat.succ_pos j) hi (e.trans he.symm)
    omega
  exact (operand_two_bits hrs (seq_pos _ (Nat.succ_pos j)) ne joined).elim
    (late r (by omega)) (late s delay)

theorem early_left {r s t k : ℕ} (hrs : r < s) (hst : s < t)
    (op : a (2*k+2) = 2^t) (delay : 2^s ≤ k)
    (big : 2^r+2^s ≤ a (2*(2*k+1)+2))
    (gap : 2^r+2^s ∉ terms (2*k+2)) :
    ∃ j, k ≤ j ∧ j < 2*k+1 ∧ a (2*j+2) = 2^t + (2^r+2^s) := by
  have small : (2:ℕ)^r < 2^s := Nat.pow_lt_pow_right (by decide) hrs
  have size : (2:ℕ)^r+2^s < 2^t := by
    have h : (2:ℕ)^(s+1) ≤ 2^t := Nat.pow_le_pow_right (by decide) hst
    rw [pow_succ] at h
    omega
  have absent (i : ℕ) (hi : i ≤ 2*k+2) : 2^r+2^s ∉ terms i :=
    fun h => gap (history_mono hi h)
  have mem : 2^t + (2^r+2^s) ∈ terms (2*k+1) := by
    by_contra fresh
    have hx := parent_mem (2*k+1)
    have least := (pick_least hx ((history_valid _).2 _ hx)).2
    have eq : (2^r+2^s ||| 2^t : ℕ) = 2^t + (2^r+2^s) := by
      rw [Nat.or_two_pow_eq_add_of_lt size, Nat.add_comm]
    have le : a (2*(2*k+1)+2) ≤ 2^r+2^s := by
      rw [left_value]
      apply least
      rw [parent_eq_value, show 2*k+1+1 = 2*k+2 by omega, op]
      exact ⟨by positivity, absent _ (by omega), by rw [eq]; exact fresh, by rw [eq]; omega⟩
    exact gap (history_mem.mpr ⟨2*(2*k+1)+1, by omega, le.antisymm big⟩)
  obtain ⟨j, hj, hj', e⟩ := previous_pair (y := 2^t + (2^r+2^s))
    (n := 2*k+1) (by omega) (before_open op) (Nat.le_add_right _ _) mem
  exact ⟨j, hj, hj', e.resolve_right (no_early_right hrs hst op delay (absent k (by omega)) hj hj')⟩

/-- A finite certificate at a single power. This proves a deadline as well as coverage. -/
theorem cover_before {r s t n : ℕ} (hrs : r < s) (large : 2^r+2^s ≤ n)
    (op : a (2*n) = 2^t) (child : n ≤ a (4*n))
    (avoid : ∀ j, n ≤ j → j < 2*n → a (2*j) ≠ 2^t + (2^r+2^s)) :
    2^r+2^s ∈ terms (2*n) := by
  have pos : 0 < (2:ℕ)^r := by positivity
  have top : 0 < (2:ℕ)^s := by positivity
  have hst : s < t := by
    obtain ⟨i, hi, hle, e⟩ := dyadic_coverage t
    have := seq_injective (show 1 ≤ 2*n by omega) hi (op.trans e.symm)
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h
    omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.mul_succ] at op ⊢
  by_contra gap
  have big : (2:ℕ)^r+2^s ≤ a (2*(2*k+1)+2) := by
    rw [show 2*(2*k+1)+2 = 4*(k+1) by omega]
    exact large.trans child
  obtain ⟨j, lo, hi, e⟩ := early_left hrs hst op (by omega) big gap
  exact avoid (j+1) (by omega) (by omega) (by rw [Nat.mul_succ]; exact e)

/-- Replay candidate left labels. A rejected label leaves the history unchanged. -/
theorem checked_path (vs : List ℕ) (k : ℕ) :
    ∃ j, vs.foldl (fun l v =>
      let x := l.reverse.getD (l.length / 2) 0
      let good := fun u : ℕ => 0 < u ∧ u ∉ l ∧ (u ||| x) ∉ l ∧ (u ||| x) ≠ u
      if good v ∧ (∀ u < v, ¬good u) then (v ||| x) :: v :: l else l) (terms k) = terms j := by
  induction vs generalizing k with
  | nil => exact ⟨k, rfl⟩
  | cons v vs ih =>
    rw [List.foldl_cons]
    have len : (terms k).length / 2 = k := by rw [history_length]; omega
    dsimp only
    rw [len]
    split
    · next hv =>
      have hx := parent_mem k
      have least := pick_least hx ((history_valid k).2 _ hx)
      have eq : v = pick (terms k) ((terms k).reverse.getD k 0) := by
        exact Nat.le_antisymm (le_of_not_gt fun h => hv.2 _ h least.1) (least.2 hv.1)
      rw [eq]
      exact ih (k+1)
    · exact ih k

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem small_pairs (r s : ℕ) (hrs : r < s) (hs : s ≤ 6) :
    ∃ j, 2^r+2^s ∈ terms j := by
  obtain ⟨j, hj⟩ := checked_path
    [2,4,5,8,9,16,17,18,10,19,20,13,32,24,33,28,34,35,36,40,37,38,64,39,41,65,66,44,48,50,
     72,42,68,67,70,69,71,73,74,75,80,81,128,82,129,22,130,
     131,132,84,133,49,56,76,134,88,136,83,137,90,138,85,135,96] 0
  refine ⟨j, ?_⟩
  rw [← hj]
  revert r
  have limit : s < 7 := by omega
  clear hs
  revert s
  decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a372128_R1.H1 := by
  intro bound distances r s hrs skip
  have smaller : (2:ℕ)^r < 2^s := Nat.pow_lt_pow_right (by decide) hrs
  have pos : 0 < (2:ℕ)^r := by positivity
  have found : ∃ j, 2^r+2^s ∈ terms j := by
    by_cases small : s ≤ 6
    · exact small_pairs r s hrs small
    have hs : 7 ≤ s := by omega
    obtain ⟨t, n, large, op, avoid⟩ := distances s (2^r+2^s) hs
      (by omega) (by rw [pow_succ]; omega)
    have floor : 128 ≤ (2:ℕ)^s := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hs
    exact ⟨2*n, cover_before hrs large op (bound t n (by omega) op) avoid⟩
  obtain ⟨j, mem⟩ := found
  have lo : ∀ z ∈ terms 0, z < 2 := by simp [terms]
  obtain ⟨i, _, _, hit⟩ := previous_pair (k := 0) (n := j) (y := 2^r+2^s)
    (Nat.zero_le _) lo (by omega) mem
  rcases hit with left | right
  · exact ⟨i, left⟩
  · obtain ⟨hp, hq⟩ := (right_two_bits_iff hrs).mp right
    exact False.elim (skip i hp hq)

end OMA.R_oeis_a372128_R1_H1_R3
