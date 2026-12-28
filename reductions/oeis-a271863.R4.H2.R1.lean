import OMAReductions.R_oeis_a271863_R4

-- Reduction oeis-a271863.R4.H2.R1 of step oeis-a271863.R4.H2
-- Credit: @czm111111

namespace OMA.R_oeis_a271863_R4_H2_R1

/-!
Let K(k) be the largest excess a(j) - j before k, and let C(k,x) pull a
positive position x back through the row of length k. We prove that every
positive orbit must eventually stay strictly below K at checkpoints.
Thus a possible step is an edge x ↦ C(k,x) with both endpoints in [1,K(k)).

On blocks of s² consecutive rows starting after row s², compare two
statistics of these finite edge sets. Some rows force a loss of at least
s on every edge. Count them. Other rows can contribute a gain, which we
bound by the largest positive gain in the row, regardless of compatibility
with the preceding or following edge. These two statistics use only the
widths, with no quantification over orbits or missing labels.

The unconditional budget inequality below shows that gains plus the
terminal position must pay for all forced losses in the block. The two
estimates are conjectural. Together they rule out every positive orbit,
even without appealing to the square-root bound in the parent step.

The row pullback adapts @mattdax's note 3215041. Notes 3215582 and 3217800
motivate allowing arbitrary changes of column, including gains.
-/

open Finset OMA.S_oeis_a271863 OMA.R_oeis_a271863_R4

/-- At arbitrarily large scales, at least half the rows in the block
force a loss of s or more on every edge. -/
def H1 : Prop :=
  let K := fun k : ℕ => (range k).sup (fun j => a j - j)
  ∀ C : ℕ → ℕ → ℕ, (∀ x, C 0 x = x) →
    (∀ j x, C (j+1) x = if C j x < a j then a j - C j x else C j x + 1) →
    ∀ n : ℕ, ∃ s ≥ n, ∃ S : Finset ℕ, S ⊆ range (s^2) ∧ s^2 ≤ 2*S.card ∧
      ∀ i ∈ S,
        let k := s^2 + i + 1
        ∀ x : ℕ, 0 < x → x < K k → C k x < K k → C k x + s ≤ x

/-- At all sufficiently large scales, the sum of the largest positive
gains per row is at most one third of s³. Empty rows contribute zero. -/
def H2 : Prop :=
  let K := fun k : ℕ => (range k).sup (fun j => a j - j)
  ∀ C : ℕ → ℕ → ℕ, (∀ x, C 0 x = x) →
    (∀ j x, C (j+1) x = if C j x < a j then a j - C j x else C j x + 1) →
    ∃ n : ℕ, ∀ s ≥ n,
      3 * (∑ i ∈ range (s^2),
        let k := s^2 + i + 1
        (Ico 1 (K k)).sup fun x =>
          if C k x < K k then C k x - x else 0) ≤ s^3

variable {C : ℕ → ℕ → ℕ} {T K b : ℕ → ℕ}

-- uses note #3215041
lemma pullback (t : ∀ r, T r = r*(r+1)/2) (z : ∀ x, C 0 x = x)
    (step : ∀ j x, C (j+1) x = if C j x < a j then a j - C j x else C j x + 1)
    {d : ℕ → ℕ} (pos : ∀ n, 0 < d n) (run : ∀ n, d (n+1) =
      if d n ≤ a (reversalIndex n) then a (reversalIndex n) - d n else d n - 1)
    (r : ℕ) : C (r+1) (d (T (r+1))) = d (T r) := by
  have back : ∀ j ≤ r+1, C j (d (T (r+1))) = d (T (r+1) - j) := by
    intro j hj
    induction j with
    | zero => rw [z, Nat.sub_zero]
    | succ j ih =>
      let n := T (r+1) - (j+1)
      have h : T (r+1) - j = n+1 := by unfold n; rw [T_step t]; omega
      have ix : reversalIndex n = j := row_index t (by omega)
      rw [step, ih (by omega), h, run, ix]
      show _ = d n
      have := pos n
      split_ifs <;> omega
  rw [back (r+1) le_rfl, show T (r+1) - (r+1) = T r by rw [T_step t]; omega]

/-- An overshoot at k requires the preceding position to be at least
k+1. Hence after b(0) steps the starting value can be discarded entirely. -/
lemma cutoff (hle : ∀ r, K r ≤ r)
    (escape : ∀ r, K (r+1) ≤ b (r+1) → b r = r+1 + b (r+1))
    (pos : ∀ r, 0 < b r) : ∀ r, b 0 < r → b r < K r := by
  have bound : ∀ r, b r ≤ max (b 0) r := by
    intro r
    induction r with
    | zero => exact le_max_left _ _
    | succ r ih =>
      by_cases h : K (r+1) ≤ b (r+1)
      · have := escape r h
        omega
      · have := hle (r+1)
        omega
  rintro (_|r) hr
  · omega
  by_contra! h
  have := escape r h
  have := bound r
  have := pos (r+1)
  omega

lemma envelope (hK : ∀ k, K k = (range k).sup (fun j => a j - j)) :
    Monotone K ∧ ∀ k, K k ≤ k := by
  constructor
  · intro i j h
    rw [hK, hK]
    exact Finset.sup_mono (range_mono h)
  intro k
  rw [hK]
  apply Finset.sup_le
  intro j hj
  have := mem_range.mp hj
  have h := linear j j
  change a j ≤ max (j+1) (2*j+1) at h
  omega

lemma escape_at_top (z : ∀ x, C 0 x = x)
    (step : ∀ j x, C (j+1) x = if C j x < a j then a j - C j x else C j x + 1)
    (hK : ∀ k, K k = (range k).sup (fun j => a j - j))
    (path : ∀ r, C (r+1) (b (r+1)) = b r)
    (r : ℕ) (hi : K (r+1) ≤ b (r+1)) : b r = r+1 + b (r+1) := by
  rw [← path r]
  apply col_high z step
  intro j hj
  have hk : a j - j ≤ K (r+1) := by
    rw [hK]
    exact Finset.le_sup (f := fun i => a i - i) (mem_range.mpr hj)
  omega

lemma budget (p g : ℕ → ℕ) (S : Finset ℕ) (s n : ℕ)
    (h : ∀ i < n, p i + (if i ∈ S then s else 0) ≤ p (i+1) + g i) :
    p 0 + (∑ i ∈ range n, if i ∈ S then s else 0) ≤ p n + ∑ i ∈ range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    have := ih (fun i hi => h i (by omega))
    have := h n (by omega)
    omega

/-- A block estimate valid for an arbitrary sequence of column maps.
Only membership of the chosen edges, not their origin in a recurrence,
is used here. -/
lemma block_bound (k : ℕ → ℕ) (p : ℕ → ℕ) (S : Finset ℕ) (s n : ℕ)
    (hs : S ⊆ range n)
    (edges : ∀ i < n, p (i+1) ∈ Ico 1 (K (k i)) ∧ p i < K (k i) ∧
      C (k i) (p (i+1)) = p i)
    (drop : ∀ i ∈ S, ∀ x : ℕ, 0 < x → x < K (k i) → C (k i) x < K (k i) →
      C (k i) x + s ≤ x) :
    p 0 + S.card * s ≤ p n + ∑ i ∈ range n, (Ico 1 (K (k i))).sup fun x =>
      if C (k i) x < K (k i) then C (k i) x - x else 0 := by
  let g := fun i => (Ico 1 (K (k i))).sup fun x =>
    if C (k i) x < K (k i) then C (k i) x - x else 0
  have step : ∀ i < n, p i + (if i ∈ S then s else 0) ≤ p (i+1) + g i := by
    intro i hi
    obtain ⟨hm, hp, eq⟩ := edges i hi
    by_cases h : i ∈ S
    · obtain ⟨hx, hy⟩ := mem_Ico.mp hm
      have d := drop i h (p (i+1)) hx hy (eq.trans_lt hp)
      rw [eq] at d
      rw [if_pos h]
      exact d.trans (Nat.le_add_right _ _)
    · have gain := Finset.le_sup
        (f := fun x => if C (k i) x < K (k i) then C (k i) x - x else 0) hm
      change (if C (k i) (p (i+1)) < K (k i) then
        C (k i) (p (i+1)) - p (i+1) else 0) ≤ g i at gain
      rw [eq, if_pos hp] at gain
      rw [if_neg h]
      omega
  have h := budget p g S s n step
  rw [sum_ite_mem (range n) S (fun _ => s), inter_eq_right.mpr hs,
    sum_const, smul_eq_mul] at h
  exact h

lemma cost_gap {s m c u : ℕ} (hs : 12 < s) (hm : s^2 ≤ 2*m)
    (hc : 3*c ≤ s^3) (hu : u ≤ s^2 + s^2) (h : m*s ≤ u + c) : False := by
  have h1 := Nat.mul_le_mul_right s hm
  have h2 := Nat.mul_lt_mul_of_pos_right hs (show 0 < s^2 by positivity)
  nlinarith only [h1, h2, hc, hu, h]

lemma no_path (losses : H1) (gains : H2) (z : ∀ x, C 0 x = x)
    (step : ∀ j x, C (j+1) x = if C j x < a j then a j - C j x else C j x + 1)
    {d : ℕ → ℕ} (pos : ∀ n, 0 < d n) (run : ∀ n, d (n+1) =
      if d n ≤ a (reversalIndex n) then a (reversalIndex n) - d n else d n - 1) :
    False := by
  let T := fun r : ℕ => r*(r+1)/2
  let b := fun r => d (T r)
  let K := fun k : ℕ => (range k).sup (fun j => a j - j)
  have hp : ∀ r, 0 < b r := fun r => pos (T r)
  have path : ∀ r, C (r+1) (b (r+1)) = b r :=
    pullback (T := T) (fun _ => rfl) z step pos run
  obtain ⟨mono, bound⟩ := envelope (K := K) (fun _ => rfl)
  have small := cutoff bound (escape_at_top z step (fun _ => rfl) path) hp
  obtain ⟨n, hn⟩ := gains C z step
  obtain ⟨s, hs, S, sub, many, drop⟩ := losses C z step (n + b 0 + 13)
  have big : b 0 < s^2 := by
    have := Nat.le_self_pow (n := 2) (by decide) s
    omega
  have edges : ∀ i < s^2, b (s^2 + (i+1)) ∈ Ico 1 (K (s^2+i+1)) ∧
      b (s^2+i) < K (s^2+i+1) ∧ C (s^2+i+1) (b (s^2 + (i+1))) = b (s^2+i) := by
    intro i _
    exact ⟨mem_Ico.mpr ⟨hp _, small _ (by omega)⟩,
      (small _ (by omega)).trans_le (mono (Nat.le_succ _)), path _⟩
  have h := block_bound (K := K) (C := C) (fun i => s^2 + i + 1)
    (fun i => b (s^2+i)) S s _ sub edges drop
  have last := (small (s^2+s^2) (by omega)).le.trans (bound _)
  exact cost_gap (by omega) many (hn s (by omega)) last
    ((Nat.le_add_left _ _).trans h)

theorem main : H1 → H2 → OMA.R_oeis_a271863_R4.H2 := by
  intro losses gains _ d pos run
  let C := fun k x : ℕ => Nat.rec (motive := fun _ => ℕ) x
    (fun j y => if y < a j then a j - y else y + 1) k
  exact (no_path (C := C) losses gains (fun _ => rfl) (fun _ _ => rfl) pos run).elim

end OMA.R_oeis_a271863_R4_H2_R1
