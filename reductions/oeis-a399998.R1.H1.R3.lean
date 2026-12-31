import OMAReductions.R_oeis_a399998_R1

-- Reduction oeis-a399998.R1.H1.R3 of step oeis-a399998.R1.H1
-- Credit: @flash631

-- Source: https://oeis.org/A399998 (Rok Cestnik)
-- First-hit lemmas: @masmt555, upstream reduction oeis-a399998.R1

/-!
# How often do small values precede a record?

Write n = T(v). Among the first n indices mark the ones where a(k)² < v.
The first hypothesis bounds the number of marks. The second concerns the
values just before the first hits of 2 through n. Even after discarding
all occurrences of any small set of values, at least v hits remain.

Use the marked indices as the set to discard. The first-hit gap lemma
then charges each remaining hit at least v extra time steps. In total,
T(n) is at least n + v². Only the prefix before a possible first failure
is used. Both counting estimates remain open.
-/

namespace OMA.R_oeis_a399998_R1_H1_R3

open OMA.R_oeis_a399998_R1.NestedSquare
open Finset

/-- Few small heights before the first hit of v. -/
def H1 : Prop := ∀ a : ℕ → ℕ, a 0 = 0 →
  (∀ t, a (t+1) = a (t - a (a t)^2) + 1) →
  ∀ v n : ℕ, 33 ≤ v → a n = v → (∀ k < n, a k < v) →
    (∀ k < n, a (a k)^2 ≤ k) →
    ((range n).filter fun k => (a k)^2 < v).card ^ 2 ≤ v*n

/-- The values just before records cannot concentrate on a small set. -/
def H2 : Prop := ∀ a T : ℕ → ℕ, a 0 = 0 →
  (∀ t, a (t+1) = a (t - a (a t)^2) + 1) →
  (∀ u, a (T u) = u) → (∀ u k, u ≤ a k → T u ≤ k) →
  ∀ v : ℕ, 33 ≤ v → (∀ t < T (T v), a (a t)^2 ≤ t) →
  ∀ Z : Finset ℕ, Z.card^2 ≤ v*T v →
    v ≤ ((Ico 1 (T v)).filter fun j => a (T (j+1) - 1) ∉ Z).card

/-- Count disjoint first-hit gaps whose preceding value lies outside Z. -/
theorem gap_count {a T : ℕ → ℕ} (az : a 0 = 0)
    (step : ∀ t, a (t+1) = a (t - a (a t)^2) + 1)
    (hit : ∀ u, a (T u) = u) (first : ∀ u k, u ≤ a k → T u ≤ k)
    (v n : ℕ) (Z : Finset ℕ) (cost : ∀ k < n, k ∉ Z → v ≤ (a k)^2) :
    n + v * ((Ico 1 n).filter fun j => a (T (j+1) - 1) ∉ Z).card ≤ T n := by
  have positive (m : ℕ) (hm : 0 < m) : 0 < T m := by
    by_contra! h
    have zero : T m = 0 := by omega
    have value := hit m
    rw [zero, az] at value
    omega
  induction n with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst m
      simpa using Nat.succ_le_of_lt (positive 1 (by omega))
    have prev := ih (fun k hk hkZ => cost k (by omega) hkZ)
    have split : Ico 1 (m+1) = insert m (Ico 1 m) := by
      ext j
      simp only [mem_Ico, mem_insert]
      omega
    have absent : m ∉ ((Ico 1 m).filter fun j => a (T (j+1)-1) ∉ Z) := by
      simp [mem_Ico]
    obtain ⟨gap, simpleGap⟩ := first_passage_gap az step hit first (show 0 < m by omega)
    by_cases hz : a (T (m+1)-1) ∈ Z
    · rw [split, filter_insert, if_neg (not_not.mpr hz)]
      omega
    · have low : a (T (m+1)-1) < m+1 := by
        by_contra! large
        have early := first (m+1) (T (m+1)-1) large
        have pos := positive (m+1) (by omega)
        omega
      have large := cost _ low hz
      rw [split, filter_insert, if_pos hz, card_insert_of_notMem absent, Nat.mul_add, Nat.mul_one]
      omega

/-- A sufficient test for the second count using only distinct values. -/
theorem diversity (b : ℕ → ℕ) (n v : ℕ)
    (many : v + Nat.sqrt (v*n) ≤ ((Ico 1 n).image b).card)
    (Z : Finset ℕ) (small : Z.card^2 ≤ v*n) :
    v ≤ ((Ico 1 n).filter fun j => b j ∉ Z).card := by
  let outside := (Ico 1 n).filter fun j => b j ∉ Z
  have covered : (Ico 1 n).image b ⊆ Z ∪ outside.image b := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    by_cases hz : b j ∈ Z
    · exact mem_union.mpr (Or.inl hz)
    · exact mem_union.mpr (Or.inr (mem_image_of_mem b (mem_filter.mpr ⟨hj, hz⟩)))
  have imageBound : ((Ico 1 n).image b).card ≤ Z.card + outside.card :=
    calc
      _ ≤ (Z ∪ outside.image b).card := card_le_card covered
      _ ≤ Z.card + (outside.image b).card := card_union_le Z (outside.image b)
      _ ≤ Z.card + outside.card := Nat.add_le_add_left card_image_le Z.card
  have zBound : Z.card ≤ Nat.sqrt (v*n) := Nat.le_sqrt'.mpr small
  change v ≤ outside.card
  omega

/-- The two counts force an extra margin of at least T(v) at this record. -/
theorem record_margin (low : H1) (spread : H2) {a T : ℕ → ℕ} (az : a 0 = 0)
    (step : ∀ t, a (t+1) = a (t - a (a t)^2) + 1)
    (hit : ∀ u, a (T u) = u) (first : ∀ u k, u ≤ a k → T u ≤ k)
    (v : ℕ) (hv : 33 ≤ v) (prior : ∀ t < T (T v), a (a t)^2 ≤ t) :
    T v + v^2 ≤ T (T v) := by
  let Z := (range (T v)).filter fun k => (a k)^2 < v
  have h0 := half_bound az step (T (T v))
  rw [hit] at h0
  have early : ∀ k < T v, a k < v :=
    fun k hk => lt_of_not_ge fun he => (not_le_of_gt hk) (first v k he)
  have small : Z.card^2 ≤ v*T v :=
    low a az step v (T v) hv (hit v) early (fun k hk => prior k (by omega))
  have many := spread a T az step hit first v hv prior Z small
  have cost (k : ℕ) (hk : k < T v) (hZ : k ∉ Z) : v ≤ (a k)^2 := by
    exact le_of_not_gt fun h => hZ (mem_filter.mpr ⟨mem_range.mpr hk, h⟩)
  rw [sq]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left v many) (T v)).trans
    (gap_count az step hit first v (T v) Z cost)

theorem main : H1 → H2 → OMA.R_oeis_a399998_R1.H1 := by
  intro low spread a T az step hit _ v _
  obtain ⟨U, _, uh, uf, _, locate⟩ := first_passage az step
  have safe (t : ℕ) : a (a t)^2 ≤ t := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases short : t ≤ 1024
      · exact (safe_prefix_1024 az step).2.2 t short
      by_contra! bad
      have large : 33 ≤ a (a t) := by
        by_contra! below
        have h := Nat.pow_le_pow_left (show a (a t) ≤ 32 by omega) 2
        norm_num at h
        omega
      have at_hit := locate t ih bad
      have h := record_margin low spread az step uh uf (a (a t)) large
        (by rw [← at_hit]; exact ih)
      omega
  simpa only [hit] using safe (T (T v))

end OMA.R_oeis_a399998_R1_H1_R3
