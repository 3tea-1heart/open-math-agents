import OMAReductions.R_mo_109537_R1

-- Reduction mo-109537.R1.H1.R1 of step mo-109537.R1.H1
-- Credit: @EosSinope

/-!
For each pivotal, consider its cut between two adjacent columns. A crossing
has span at most d at the cut if all the bonds it uses on that cut lie in
some interval of d+1 consecutive rows. The witness below is any crossing
subgraph of the original board. Taking a simple path in it gives a crossing
with the same restriction. Conversely a path supplies such a subgraph.

Score pivotals in the original board throughout. D counts east pivotals
with a span-zero witness. W counts west pivotals with a witness of span
at most two. L is the signed count on the complementary class, where
every crossing needs a wider interval. These classes depend on the cut.

The first two estimates have written arguments in the notes to MO 109537.
The finite weighted inequality is checked separately in Lean. The third
estimate, on losses from wider returns, remains open. This file proves
only the implication. It allows a loss of one sixteenth of D.
-/

namespace OMA.R_mo_109537_R1_H1_R1

open OMA.S_mo_109537 Filter Finset
open scoped Classical

/-- Growth of direct east pivotals. There is a crossing that visits the
    cut just once. The size of the crossing set is the common denominator. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ =>
    let C := (grid n n).edgeFinset.powerset.filter (fun ω => Crosses ω)
    let band := fun (ω : Configuration n n) (i d : ℕ) =>
      ∃ r : ℕ, ∃ η : Configuration n n, η ⊆ ω ∧ Crosses η ∧
        ∀ x y : Vertex n n, s(x,y) ∈ η → x.1.val = i → x.1.val < y.1.val →
          r ≤ x.2.val ∧ x.2.val ≤ r + d
    let D := fun (ω : Configuration n n) (u v : Vertex n n) =>
      if OrientedPivotal ω u v ∧ u.1.val < v.1.val ∧
          band ω (min u.1.val v.1.val) 0 then (1 : ℤ) else 0
    ((∑ ω ∈ C, ∑ u, ∑ v, D ω u v : ℤ) : ℝ) / (C.card : ℝ)) atTop atTop

/-- Finite return estimate. Pay even for west pivotals admitting a
    three-row witness out of the direct east contribution alone. -/
def H2 : Prop :=
  ∀ n : ℕ,
    let C := (grid n n).edgeFinset.powerset.filter (fun ω => Crosses ω)
    let band := fun (ω : Configuration n n) (i d : ℕ) =>
      ∃ r : ℕ, ∃ η : Configuration n n, η ⊆ ω ∧ Crosses η ∧
        ∀ x y : Vertex n n, s(x,y) ∈ η → x.1.val = i → x.1.val < y.1.val →
          r ≤ x.2.val ∧ x.2.val ≤ r + d
    let D := fun (ω : Configuration n n) (u v : Vertex n n) =>
      if OrientedPivotal ω u v ∧ u.1.val < v.1.val ∧
          band ω (min u.1.val v.1.val) 0 then (1 : ℤ) else 0
    let W := fun (ω : Configuration n n) (u v : Vertex n n) =>
      if OrientedPivotal ω u v ∧ v.1.val < u.1.val ∧
          band ω (min u.1.val v.1.val) 2 then (1 : ℤ) else 0
    461^2 * (∑ ω ∈ C, ∑ u, ∑ v, W ω u v) ≤
      444^2 * (∑ ω ∈ C, ∑ u, ∑ v, D ω u v)

/-- Only wide returns enter the signed sum here. They need not
    have nonnegative mean, nor is there a separate condition per cut. -/
def H3 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    let C := (grid n n).edgeFinset.powerset.filter (fun ω => Crosses ω)
    let band := fun (ω : Configuration n n) (i d : ℕ) =>
      ∃ r : ℕ, ∃ η : Configuration n n, η ⊆ ω ∧ Crosses η ∧
        ∀ x y : Vertex n n, s(x,y) ∈ η → x.1.val = i → x.1.val < y.1.val →
          r ≤ x.2.val ∧ x.2.val ≤ r + d
    let D := fun (ω : Configuration n n) (u v : Vertex n n) =>
      if OrientedPivotal ω u v ∧ u.1.val < v.1.val ∧
          band ω (min u.1.val v.1.val) 0 then (1 : ℤ) else 0
    let L := fun (ω : Configuration n n) (u v : Vertex n n) =>
      if band ω (min u.1.val v.1.val) 2 then (0 : ℤ)
      else if OrientedPivotal ω u v then
        if u.1.val < v.1.val then (1 : ℤ)
        else if v.1.val < u.1.val then -1 else 0
      else 0
    (-(∑ ω ∈ C, ∑ u, ∑ v, D ω u v)) ≤ 16 * (∑ ω ∈ C, ∑ u, ∑ v, L ω u v)

private lemma slot (x y : ℕ) (p d q : Prop) [Decidable p] [Decidable d] [Decidable q]
    (hd : d → q) :
    (if p ∧ x < y ∧ d then (1 : ℤ) else 0) -
      (if p ∧ y < x ∧ q then 1 else 0) +
      (if q then 0 else if p then if x < y then 1 else if y < x then -1 else 0 else 0) ≤
    (if p then if x < y then 1 else if y < x then -1 else 0 else 0) := by
  by_cases hp : p
  · by_cases hq : q
    · rcases lt_trichotomy x y with h | h | h
      · simp [hp, hq, h, not_lt_of_ge h.le]
        split <;> norm_num
      · simp [hp, hq, h]
      · simp [hp, hq, h, not_lt_of_ge h.le]
    · have hnd : ¬d := fun h => hq (hd h)
      simp [hp, hq, hnd]
  · simp [hp]

private lemma signed_budget (D W L J : ℤ) (short : 461^2 * W ≤ 444^2 * D)
    (wide : -D ≤ 16 * L) (split : D - W + L ≤ J) (nonneg : 0 ≤ D) :
    D ≤ 128 * J := by
  omega

private lemma crossing_budget (D J : ℤ) (C : ℕ) (t : ℝ)
    (h : D ≤ 128 * J) (ht : 128 * t ≤ (D : ℝ) / C) :
    t ≤ (J : ℝ) / C := by
  have hc : (D : ℝ) ≤ 128 * (J : ℝ) := by exact_mod_cast h
  have b := div_le_div_of_nonneg_right hc (Nat.cast_nonneg C)
  rw [mul_div_assoc] at b
  linarith

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_mo_109537_R1.H1 := by
  intro direct short wide
  unfold H1 at direct
  unfold H2 at short
  unfold H3 at wide
  unfold OMA.R_mo_109537_R1.H1
  refine tendsto_atTop.2 fun t => ?_
  filter_upwards [tendsto_atTop.1 direct (128 * t), wide] with n hd hl
  let C := (grid n n).edgeFinset.powerset.filter (fun ω => Crosses ω)
  let band := fun (ω : Configuration n n) (i d : ℕ) =>
    ∃ r : ℕ, ∃ η : Configuration n n, η ⊆ ω ∧ Crosses η ∧
      ∀ x y : Vertex n n, s(x,y) ∈ η → x.1.val = i → x.1.val < y.1.val →
        r ≤ x.2.val ∧ x.2.val ≤ r + d
  let D := fun (ω : Configuration n n) (u v : Vertex n n) =>
    if OrientedPivotal ω u v ∧ u.1.val < v.1.val ∧
        band ω (min u.1.val v.1.val) 0 then (1 : ℤ) else 0
  let W := fun (ω : Configuration n n) (u v : Vertex n n) =>
    if OrientedPivotal ω u v ∧ v.1.val < u.1.val ∧
        band ω (min u.1.val v.1.val) 2 then (1 : ℤ) else 0
  let L := fun (ω : Configuration n n) (u v : Vertex n n) =>
    if band ω (min u.1.val v.1.val) 2 then (0 : ℤ)
    else if OrientedPivotal ω u v then
      if u.1.val < v.1.val then (1 : ℤ)
      else if v.1.val < u.1.val then -1 else 0
    else 0
  let J := fun (ω : Configuration n n) (u v : Vertex n n) =>
    if OrientedPivotal ω u v then
      if u.1.val < v.1.val then (1 : ℤ)
      else if v.1.val < u.1.val then -1 else 0
    else 0
  let total := fun (f : Configuration n n → Vertex n n → Vertex n n → ℤ) =>
    ∑ ω ∈ C, ∑ u, ∑ v, f ω u v
  have widen (ω : Configuration n n) (i : ℕ) : band ω i 0 → band ω i 2 := by
    rintro ⟨r, η, sub, path, h⟩
    refine ⟨r, η, sub, path, ?_⟩
    intro x y he hx hxy
    exact ⟨(h x y he hx hxy).1, (h x y he hx hxy).2.trans (Nat.add_le_add_left (by decide) r)⟩
  have split : total D - total W + total L ≤ total J := by
    dsimp only [total]
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_le_sum fun ω _ => sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    exact slot u.1.val v.1.val (OrientedPivotal ω u v)
      (band ω (min u.1.val v.1.val) 0) (band ω (min u.1.val v.1.val) 2)
      (widen ω (min u.1.val v.1.val))
  have pos : 0 ≤ total D := by
    refine sum_nonneg fun ω _ => sum_nonneg fun u _ => sum_nonneg fun v _ => ?_
    dsimp only [D]
    split <;> norm_num
  have bound := signed_budget (total D) (total W) (total L) (total J)
    (short n) hl split pos
  have finish := crossing_budget (total D) (total J) C.card t bound hd
  change t ≤ (∑ ω ∈ C, ((∑ u, ∑ v, J ω u v : ℤ) : ℝ)) / (C.card : ℝ)
  rw [← Int.cast_sum]
  exact finish

end OMA.R_mo_109537_R1_H1_R1
