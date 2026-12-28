import OMAReductions.R_Mathoverflow34145_rectangles_pack_unit_square_R2

-- Reduction Mathoverflow34145.rectangles_pack_unit_square.R2.H1.R1 of step Mathoverflow34145.rectangles_pack_unit_square.R2.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R2_H1_R1

/-
Finite reciprocal rectangles via two local estimates on a rational sequence

Write p i = 1/(i+1). A free box is recorded by its two lengths in increasing
order. Pick the lexicographically least pair (a,b) with a ≥ p i. Place the
long edge p i across a and the short edge p (i+1) along b. Keep the two
remaining boxes, sorting their dimensions again. This is a version of the
guillotine rule of Paulhus, as surveyed in Kislovskiy, Lerner and Senkevich,
arXiv 2412.17151, section 1. We require both sides to be at least p i.

The sequence in each hypothesis is total. On an empty selection we keep
the list and assign zero residuals. The proof below shows that, subject to
the two estimates, an empty selection never occurs. A successful finite
history has the prescribed dimensions by the lemma canonical.

After n cuts the unoccupied area is p n. To find a new box it suffices to
show that the area in boxes of width less than p n is strictly smaller.
Each such box has been untouched since its birth, because the thresholds
decrease. The exact identity locked_area counts the two kinds of boxes
separately, including all ties at the correct endpoints.

At each n = r * 2^e with 48 ≤ r < 96 and e ≥ 5 we ask only about residual
widths in [p (8*n), p n). Both estimates are purely arithmetic. For a fixed
prefix, repeat them at n, 8*n, 64*n, ... . Discarding contributions from
later indices is valid by nonnegativity. Telescoping bounds the full cost
by (1/6 + 3/4) * p n. The proof uses only finitely many bands for each prefix.

Between checkpoints, a step adds at most 3 * (p n)^2 to the cost and consumes
at most (p n)^2 in area. Checkpoints are close enough that the remaining
1/12 margin suffices. An integer certificate handles the initial 1536 cuts.
The geometric construction works inside the unit square itself.

Two observations for studying the open inequalities. For H1, any term
counted necessarily satisfies (i+1)*(i+2) > n+1, since b ≥ p i implies
b - p (i+1) ≥ p i * p (i+1). The default choice contributes zero.
For H2, group consecutive contributing indices with the same a. If
d i = a - p i, the following identity telescopes on each such interval.
  2*d i*p (i+1) + (d i)^2 + p i*(p (i+1))^2
      = (i+1)*(d (i+1))^2 - i*(d i)^2
Subtracting lower bounds for both positive corrections then gives
an upper bound in terms of the two endpoints. Uniform control of the
sums over all these intervals is still needed.
-/

/-- Bound the long-side residuals. In a gap with sides a ≤ b, the main
remainder has area a * (b - p (i+1)). Replacing a by b removes the
dependence of this estimate on the shorter side. -/
def H1 : Prop :=
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    ∀ r e : ℕ, 48 ≤ r → r < 96 → 5 ≤ e →
    let n := r * 2^e
    let b : ℕ → ℚ := fun i => (cut i).2
    let long : ℕ → ℚ := fun i => if p (n*8) ≤ b i - p (i+1) ∧ b i - p (i+1) < p n
      then b i * (b i - p (i+1)) else 0
    (∑ i ∈ Finset.range n, long i) ≤ (1 / 6) * (p n - p (n*8))

/-- Bound the short-side residuals. The other side of each such remainder
has length p (i+1), so this cost uses only the shorter side a of the gap. -/
def H2 : Prop :=
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    ∀ r e : ℕ, 48 ≤ r → r < 96 → 5 ≤ e →
    let n := r * 2^e
    let a : ℕ → ℚ := fun i => (cut i).1
    let side : ℕ → ℚ := fun i => if p (n*8) ≤ a i - p i ∧ a i - p i < p n
      then (a i - p i) * p (i+1) else 0
    (∑ i ∈ Finset.range n, side i) ≤ (3 / 4) * (p n - p (n*8))

lemma ordered_product (x y : ℚ) : min x y * max x y = x * y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, mul_comm]

lemma cut_area (a b x y : ℚ) :
    min a (b-y) * max a (b-y) + min (a-x) y * max (a-x) y + x*y = a*b := by
  rw [ordered_product, ordered_product]
  ring

lemma harmonic (i : ℕ) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    0 < p (i+1) ∧ p (i+1) ≤ p i ∧ p i - p i * p (i+1) = p (i+1) := by
  intro p
  dsimp [p]
  push_cast
  refine ⟨by positivity, one_div_le_one_div_of_le (by positivity) (by linarith), ?_⟩
  field_simp
  ring

/-- Run records the successive normalized lengths, retaining multiplicities.
Each cut removes exactly the difference between successive thresholds. -/
lemma free_area (n : ℕ) (a b : ℕ → ℚ) (G : ℕ → Multiset (ℚ × ℚ)) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let Run : ℕ → (ℕ → ℚ) → (ℕ → ℚ) → (ℕ → Multiset (ℚ × ℚ)) → Prop :=
      fun n a b G => G 0 = {(1, 1)} ∧ ∀ i < n,
        p i ≤ a i ∧ a i ≤ b i ∧
        (∀ z ∈ G i, p i ≤ z.1 → a i < z.1 ∨ a i = z.1 ∧ b i ≤ z.2) ∧
        ∃ t, G i = (a i, b i) ::ₘ t ∧
          G (i+1) = box (a i) (b i - p (i+1)) ::ₘ box (a i - p i) (p (i+1)) ::ₘ t
    let ar : ℚ × ℚ → ℚ := fun z => z.1 * z.2
    Run n a b G → ((G n).map ar).sum = p n := by
  rintro p box Run ar ⟨h0, h⟩
  have aux : ∀ j ≤ n, ((G j).map ar).sum = p j := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [h0]
      norm_num [ar, p]
    | succ j ih =>
      intro hj
      obtain ⟨_, _, _, t, hpre, hpost⟩ := h j hj
      have hsum := ih (by omega)
      rw [hpre, Multiset.map_cons, Multiset.sum_cons] at hsum
      rw [hpost, Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
      have hrec : p j - p j * p (j+1) = p (j+1) := (harmonic j).2.2
      change a j * b j + (t.map ar).sum = p j at hsum
      have hcut : ar (box (a j) (b j - p (j+1))) + ar (box (a j - p j) (p (j+1))) +
          p j * p (j+1) = a j * b j := cut_area _ _ _ _
      linarith only [hcut, hrec, hsum]
  exact aux n le_rfl

/-- Fix the final threshold first. No gap removed during this history was
narrower than that threshold. Only the two children can add to the sum. -/
lemma locked_area (n : ℕ) (a b : ℕ → ℚ) (G : ℕ → Multiset (ℚ × ℚ)) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let Run : ℕ → (ℕ → ℚ) → (ℕ → ℚ) → (ℕ → Multiset (ℚ × ℚ)) → Prop :=
      fun n a b G => G 0 = {(1, 1)} ∧ ∀ i < n,
        p i ≤ a i ∧ a i ≤ b i ∧
        (∀ z ∈ G i, p i ≤ z.1 → a i < z.1 ∨ a i = z.1 ∧ b i ≤ z.2) ∧
        ∃ t, G i = (a i, b i) ::ₘ t ∧
          G (i+1) = box (a i) (b i - p (i+1)) ::ₘ box (a i - p i) (p (i+1)) ::ₘ t
    let locked : ℚ → ℚ × ℚ → ℚ := fun u z => if z.1 < u then z.1 * z.2 else 0
    let main : ℕ → ℚ := fun i => if b i - p (i+1) < p n then a i * (b i - p (i+1)) else 0
    let side : ℕ → ℚ := fun i => if a i - p i < p n then (a i - p i) * p (i+1) else 0
    Run n a b G → ((G n).map (locked (p n))).sum =
      (∑ i ∈ Finset.range n, main i) + (∑ i ∈ Finset.range n, side i) := by
  rintro p box Run locked main side ⟨h0, h⟩
  have aux : ∀ j ≤ n, ((G j).map (locked (p n))).sum =
      (∑ i ∈ Finset.range j, main i) + (∑ i ∈ Finset.range j, side i) := by
    intro j
    induction j with
    | zero =>
      intro _
      have hle : p n ≤ 1 := by
        exact (div_le_one (by positivity : 0 < (n : ℚ) + 1)).mpr (by simp)
      rw [h0]
      simp [locked, not_lt_of_ge hle]
    | succ j ih =>
      intro hj
      obtain ⟨hfit, _, _, t, hpre, hpost⟩ := h j hj
      have hsum := ih (by omega)
      have hq : p n ≤ p (j+1) :=
        one_div_le_one_div_of_le (by positivity : 0 < ((j+1 : ℕ) : ℚ) + 1)
          (add_le_add_left (by exact_mod_cast hj) 1)
      have ha : p n ≤ a j := hq.trans (((harmonic j).2.1).trans hfit)
      have hchosen : locked (p n) (a j, b j) = 0 := if_neg (not_lt.mpr ha)
      have hmain : locked (p n) (box (a j) (b j - p (j+1))) = main j := by
        simp only [locked, box, main, min_lt_iff, ordered_product, not_lt.mpr ha, false_or]
      have hside : locked (p n) (box (a j - p j) (p (j+1))) = side j := by
        simp only [locked, box, side, min_lt_iff, ordered_product, not_lt.mpr hq, or_false]
      rw [hpre, Multiset.map_cons, Multiset.sum_cons, hchosen, zero_add] at hsum
      rw [hpost, Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons,
          hmain, hside, hsum, Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  exact aux n le_rfl

/-- If every short side failed the fit test, all of the free area would
appear on the left of the strict inequality. -/
lemma ready (n : ℕ) (a b : ℕ → ℚ) (G : ℕ → Multiset (ℚ × ℚ)) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let Run : ℕ → (ℕ → ℚ) → (ℕ → ℚ) → (ℕ → Multiset (ℚ × ℚ)) → Prop :=
      fun n a b G => G 0 = {(1, 1)} ∧ ∀ i < n,
        p i ≤ a i ∧ a i ≤ b i ∧
        (∀ z ∈ G i, p i ≤ z.1 → a i < z.1 ∨ a i = z.1 ∧ b i ≤ z.2) ∧
        ∃ t, G i = (a i, b i) ::ₘ t ∧
          G (i+1) = box (a i) (b i - p (i+1)) ::ₘ box (a i - p i) (p (i+1)) ::ₘ t
    let main : ℕ → ℚ := fun i => if b i - p (i+1) < p n then a i * (b i - p (i+1)) else 0
    let side : ℕ → ℚ := fun i => if a i - p i < p n then (a i - p i) * p (i+1) else 0
    Run n a b G →
    (∑ i ∈ Finset.range n, main i) + (∑ i ∈ Finset.range n, side i) < p n →
    ∃ z ∈ G n, p n ≤ z.1 := by
  intro p box Run main side hrun hlt
  let ar : ℚ × ℚ → ℚ := fun z => z.1 * z.2
  let f : ℚ × ℚ → ℚ := fun z => if z.1 < p n then z.1 * z.2 else 0
  have heq : ((G n).map f).sum =
      (∑ i ∈ Finset.range n, main i) + (∑ i ∈ Finset.range n, side i) :=
    locked_area n a b G hrun
  by_contra! hall
  have he : (G n).map f = (G n).map ar := by
    refine Multiset.map_congr rfl ?_
    intro z hz
    exact if_pos (hall z hz)
  rw [he, show ((G n).map ar).sum = p n from free_area n a b G hrun] at heq
  exact (ne_of_lt hlt) heq.symm

/-- Minimize first the short side, then the long side, among eligible pairs. -/
lemma least_pair (u : ℚ) (s : Multiset (ℚ × ℚ)) (h : ∃ z ∈ s, u ≤ z.1) :
    ∃ z ∈ s, u ≤ z.1 ∧ ∀ w ∈ s, u ≤ w.1 → z.1 < w.1 ∨ z.1 = w.1 ∧ z.2 ≤ w.2 := by
  let t := s.filter (fun z => u ≤ z.1)
  obtain ⟨z, hz, huz⟩ := h
  have ht : t ≠ 0 := by
    have hm : z ∈ t := Multiset.mem_filter.mpr ⟨hz, huz⟩
    intro he
    simp [he] at hm
  obtain ⟨x, hx, hmin⟩ := Multiset.exists_min_image Prod.fst ht
  let v := t.filter (fun z => z.1 = x.1)
  have hv : v ≠ 0 := by
    have hm : x ∈ v := Multiset.mem_filter.mpr ⟨hx, rfl⟩
    intro he
    simp [he] at hm
  obtain ⟨y, hy, hleast⟩ := Multiset.exists_min_image Prod.snd hv
  obtain ⟨hyt, hyx⟩ := Multiset.mem_filter.mp hy
  obtain ⟨hys, huy⟩ := Multiset.mem_filter.mp hyt
  refine ⟨y, hys, huy, ?_⟩
  intro w hw huw
  have hwt : w ∈ t := Multiset.mem_filter.mpr ⟨hw, huw⟩
  have hle : y.1 ≤ w.1 := by rw [hyx]; exact hmin w hwt
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, hleast w (Multiset.mem_filter.mpr ⟨hwt, heq.symm.trans hyx⟩)⟩

lemma normalized (n : ℕ) (a b : ℕ → ℚ) (G : ℕ → Multiset (ℚ × ℚ)) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let Run : ℕ → (ℕ → ℚ) → (ℕ → ℚ) → (ℕ → Multiset (ℚ × ℚ)) → Prop :=
      fun n a b G => G 0 = {(1, 1)} ∧ ∀ i < n,
        p i ≤ a i ∧ a i ≤ b i ∧
        (∀ z ∈ G i, p i ≤ z.1 → a i < z.1 ∨ a i = z.1 ∧ b i ≤ z.2) ∧
        ∃ t, G i = (a i, b i) ::ₘ t ∧
          G (i+1) = box (a i) (b i - p (i+1)) ::ₘ box (a i - p i) (p (i+1)) ::ₘ t
    Run n a b G → ∀ z ∈ G n, z.1 ≤ z.2 := by
  rintro p box Run ⟨h0,h⟩
  have aux : ∀ j ≤ n, ∀ z ∈ G j, z.1 ≤ z.2 := by
    intro j
    induction j with
    | zero =>
      intro _ z hz
      rw [h0, Multiset.mem_singleton] at hz
      rw [hz]
    | succ j ih =>
      intro hj z hz
      obtain ⟨_, _, _, t, hpre, hpost⟩ := h j hj
      rw [hpost, Multiset.mem_cons, Multiset.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · exact min_le_max
      · exact min_le_max
      · exact ih (by omega) z (by rw [hpre]; exact Multiset.mem_cons.mpr (.inr hz))
  exact aux n le_rfl

lemma append_run (n : ℕ) (a b : ℕ → ℚ) (G : ℕ → Multiset (ℚ × ℚ)) (z : ℚ × ℚ) (t : Multiset (ℚ × ℚ)) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let Run : ℕ → (ℕ → ℚ) → (ℕ → ℚ) → (ℕ → Multiset (ℚ × ℚ)) → Prop :=
      fun n a b G => G 0 = {(1, 1)} ∧ ∀ i < n,
        p i ≤ a i ∧ a i ≤ b i ∧
        (∀ z ∈ G i, p i ≤ z.1 → a i < z.1 ∨ a i = z.1 ∧ b i ≤ z.2) ∧
        ∃ t, G i = (a i, b i) ::ₘ t ∧
          G (i+1) = box (a i) (b i - p (i+1)) ::ₘ box (a i - p i) (p (i+1)) ::ₘ t
    Run n a b G → G n = z ::ₘ t → p n ≤ z.1 → z.1 ≤ z.2 →
    (∀ w ∈ G n, p n ≤ w.1 → z.1 < w.1 ∨ z.1 = w.1 ∧ z.2 ≤ w.2) →
    ∃ a' b' G', Run (n+1) a' b' G' ∧ G' (n+1) =
      box z.1 (z.2 - p (n+1)) ::ₘ box (z.1 - p n) (p (n+1)) ::ₘ t := by
  intro p box Run hrun ht hfit hzle hleast
  let gs := box z.1 (z.2 - p (n+1)) ::ₘ box (z.1 - p n) (p (n+1)) ::ₘ t
  refine ⟨Function.update a n z.1, Function.update b n z.2, Function.update G (n+1) gs, ⟨?_, ?_⟩, Function.update_self _ _ _⟩
  · rw [Function.update_of_ne (by omega : 0 ≠ n+1)]
    exact hrun.1
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · rw [Function.update_of_ne hlt.ne, Function.update_of_ne hlt.ne,
        Function.update_of_ne hi.ne, Function.update_of_ne (by omega : i + 1 ≠ n + 1)]
      exact hrun.2 i hlt
    · rw [Function.update_self, Function.update_self, Function.update_of_ne hi.ne, Function.update_self]
      exact ⟨hfit, hzle, hleast, t, ht, rfl⟩

lemma next_run (n : ℕ) (a b : ℕ → ℚ) (G : ℕ → Multiset (ℚ × ℚ)) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let Run : ℕ → (ℕ → ℚ) → (ℕ → ℚ) → (ℕ → Multiset (ℚ × ℚ)) → Prop :=
      fun n a b G => G 0 = {(1, 1)} ∧ ∀ i < n,
        p i ≤ a i ∧ a i ≤ b i ∧
        (∀ z ∈ G i, p i ≤ z.1 → a i < z.1 ∨ a i = z.1 ∧ b i ≤ z.2) ∧
        ∃ t, G i = (a i, b i) ::ₘ t ∧
          G (i+1) = box (a i) (b i - p (i+1)) ::ₘ box (a i - p i) (p (i+1)) ::ₘ t
    Run n a b G → (∃ z ∈ G n, p n ≤ z.1) →
    ∃ a' b' G', Run (n+1) a' b' G' := by
  intro p box Run hrun hready
  obtain ⟨z,hz,hfit,hleast⟩ := least_pair _ _ hready
  have hzle := normalized n a b G hrun z hz
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hz
  obtain ⟨a', b', G', h', _⟩ := append_run n a b G z t hrun ht hfit hzle hleast
  exact ⟨a', b', G', h'⟩

/-- Remove a specified frame from the family of free frames. -/
lemma multiset_pairs {α : Type} (r : α → α → Prop) (sym : ∀ {x y}, r x y → r y x)
    (x : α) (s : Multiset α) :
    (x ::ₘ s).Pairwise r ↔ (∀ y ∈ s, r x y) ∧ s.Pairwise r := by
  constructor
  · rintro ⟨l,he,h⟩
    have hp : l.Perm (x :: s.toList) := Multiset.coe_eq_coe.mp (by
      rw [← he]
      change x ::ₘ s = x ::ₘ (↑s.toList : Multiset α)
      rw [Multiset.coe_toList])
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp ((hp.pairwise_iff sym).mp h)
    exact ⟨fun y hy => h1 y (by simpa using hy), s.toList, (Multiset.coe_toList s).symm, h2⟩
  · rintro ⟨h, l, rfl, hl⟩
    exact ⟨x :: l, rfl, List.pairwise_cons.mpr ⟨fun y hy => h y (Multiset.mem_coe.mpr hy), hl⟩⟩

lemma sub_trans (a b c : ((ℚ × ℚ) × (ℚ × ℚ))) :
    let sub : ((ℚ × ℚ) × (ℚ × ℚ)) → ((ℚ × ℚ) × (ℚ × ℚ)) → Prop := fun c d =>
      d.1.1 ≤ c.1.1 ∧ d.1.2 ≤ c.1.2 ∧
      c.1.1 + c.2.1 ≤ d.1.1 + d.2.1 ∧ c.1.2 + c.2.2 ≤ d.1.2 + d.2.2
    sub a b → sub b c → sub a c := by
  rintro sub ⟨h1,h2,h3,h4⟩ ⟨g1,g2,g3,g4⟩
  exact ⟨g1.trans h1, g2.trans h2, h3.trans g3, h4.trans g4⟩

lemma swap_sep {a b : ((ℚ × ℚ) × (ℚ × ℚ))} :
    let sep : ((ℚ × ℚ) × (ℚ × ℚ)) → ((ℚ × ℚ) × (ℚ × ℚ)) → Prop := fun c d =>
      c.1.1 + c.2.1 ≤ d.1.1 ∨ d.1.1 + d.2.1 ≤ c.1.1 ∨
      c.1.2 + c.2.2 ≤ d.1.2 ∨ d.1.2 + d.2.2 ≤ c.1.2
    sep a b → sep b a := by
  rintro sep (h | h | h | h)
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr (.inr h))
  · exact .inr (.inr (.inl h))

lemma sub_sep (a b c : ((ℚ × ℚ) × (ℚ × ℚ))) :
    let sub : ((ℚ × ℚ) × (ℚ × ℚ)) → ((ℚ × ℚ) × (ℚ × ℚ)) → Prop := fun c d =>
      d.1.1 ≤ c.1.1 ∧ d.1.2 ≤ c.1.2 ∧
      c.1.1 + c.2.1 ≤ d.1.1 + d.2.1 ∧ c.1.2 + c.2.2 ≤ d.1.2 + d.2.2
    let sep : ((ℚ × ℚ) × (ℚ × ℚ)) → ((ℚ × ℚ) × (ℚ × ℚ)) → Prop := fun c d =>
      c.1.1 + c.2.1 ≤ d.1.1 ∨ d.1.1 + d.2.1 ≤ c.1.1 ∨
      c.1.2 + c.2.2 ≤ d.1.2 ∨ d.1.2 + d.2.2 ≤ c.1.2
    sub a b → sep b c → sep a c := by
  rintro sub sep ⟨h1,h2,h3,h4⟩ (h | h | h | h)
  · exact .inl (h3.trans h)
  · exact .inr (.inl (h.trans h1))
  · exact .inr (.inr (.inl (h4.trans h)))
  · exact .inr (.inr (.inr (h.trans h2)))

/-- A frame is given by a lower left corner and its actual width and height.
The first two output frames after the tile account for the full remainder,
also when a leftover width is zero. -/
lemma corner_cut (f : ((ℚ × ℚ) × (ℚ × ℚ))) (a b u v : ℚ) :
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let sub : ((ℚ × ℚ) × (ℚ × ℚ)) → ((ℚ × ℚ) × (ℚ × ℚ)) → Prop := fun c d =>
      d.1.1 ≤ c.1.1 ∧ d.1.2 ≤ c.1.2 ∧
      c.1.1 + c.2.1 ≤ d.1.1 + d.2.1 ∧ c.1.2 + c.2.2 ≤ d.1.2 + d.2.2
    let sep : ((ℚ × ℚ) × (ℚ × ℚ)) → ((ℚ × ℚ) × (ℚ × ℚ)) → Prop := fun c d =>
      c.1.1 + c.2.1 ≤ d.1.1 ∨ d.1.1 + d.2.1 ≤ c.1.1 ∨
      c.1.2 + c.2.2 ≤ d.1.2 ∨ d.1.2 + d.2.2 ≤ c.1.2
    let shape : ((ℚ × ℚ) × (ℚ × ℚ)) → (ℚ × ℚ) := fun c => box c.2.1 c.2.2
    shape f = (a,b) → 0 ≤ v → v ≤ u → u ≤ a →
    ∃ c g d, sub c f ∧ sub g f ∧ sub d f ∧ sep c g ∧ sep c d ∧ sep g d ∧
      (c.2 = (u,v) ∨ c.2 = (v,u)) ∧ shape g = box a (b-v) ∧ shape d = box (a-u) v := by
  intro box sub sep shape hs hv hvu hua
  rcases f with ⟨⟨x,y⟩,⟨w,h⟩⟩
  rcases le_total w h with hwh | hhw
  · simp only [shape, box, min_eq_left hwh, max_eq_right hwh, Prod.mk.injEq] at hs
    obtain ⟨rfl,rfl⟩ := hs
    refine ⟨((x,y),(u,v)), ((x,y+v),(w,h-v)), ((x+u,y),(w-u,v)), ?_, ?_, ?_,
      .inr (.inr (.inl le_rfl)), .inl le_rfl, .inr (.inr (.inr le_rfl)), .inl rfl, rfl, rfl⟩
    all_goals dsimp [sub]; refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · simp only [shape, box, min_eq_right hhw, max_eq_left hhw, Prod.mk.injEq] at hs
    obtain ⟨rfl,rfl⟩ := hs
    refine ⟨((x,y),(v,u)), ((x+v,y),(w-v,h)), ((x,y+u),(v,h-u)), ?_, ?_, ?_,
      .inl le_rfl, .inr (.inr (.inl le_rfl)), .inr (.inl le_rfl), .inr rfl, ?_, ?_⟩
    · dsimp [sub]; refine ⟨?_,?_,?_,?_⟩ <;> linarith
    · dsimp [sub]; refine ⟨?_,?_,?_,?_⟩ <;> linarith
    · dsimp [sub]; refine ⟨?_,?_,?_,?_⟩ <;> linarith
    · dsimp [shape,box]; rw [min_comm (w-v) h, max_comm (w-v) h]
    · dsimp [shape,box]; rw [min_comm v (h-u), max_comm v (h-u)]

/-- Extend the coordinate witnesses and preserve all three types of
separation, between tiles, between free frames, and between the two families. -/
lemma realize_cut (n : ℕ) (a b : ℚ) (t : Multiset (ℚ × ℚ)) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let sub : ((ℚ × ℚ) × (ℚ × ℚ)) → ((ℚ × ℚ) × (ℚ × ℚ)) → Prop := fun c d =>
      d.1.1 ≤ c.1.1 ∧ d.1.2 ≤ c.1.2 ∧
      c.1.1 + c.2.1 ≤ d.1.1 + d.2.1 ∧ c.1.2 + c.2.2 ≤ d.1.2 + d.2.2
    let sep : ((ℚ × ℚ) × (ℚ × ℚ)) → ((ℚ × ℚ) × (ℚ × ℚ)) → Prop := fun c d =>
      c.1.1 + c.2.1 ≤ d.1.1 ∨ d.1.1 + d.2.1 ≤ c.1.1 ∨
      c.1.2 + c.2.2 ≤ d.1.2 ∨ d.1.2 + d.2.2 ≤ c.1.2
    let shape : ((ℚ × ℚ) × (ℚ × ℚ)) → (ℚ × ℚ) := fun c => box c.2.1 c.2.2
    let square : ((ℚ × ℚ) × (ℚ × ℚ)) := ((0, 0), (1, 1))
    let Fits : ℕ → Multiset (ℚ × ℚ) → Prop := fun j S =>
      ∃ (C : ℕ → ((ℚ × ℚ) × (ℚ × ℚ))) (F : Multiset ((ℚ × ℚ) × (ℚ × ℚ))),
        F.map shape = S ∧
        (∀ i < j, sub (C i) square ∧ ((C i).2 = (p i, p (i+1)) ∨ (C i).2 = (p (i+1), p i))) ∧
        (∀ i < j, ∀ k < j, i ≠ k → sep (C i) (C k)) ∧
        (∀ f ∈ F, sub f square ∧ ∀ i < j, sep (C i) f) ∧
        F.Pairwise sep
    p n ≤ a → Fits n ((a,b) ::ₘ t) →
    Fits (n+1) (box a (b - p (n+1)) ::ₘ box (a - p n) (p (n+1)) ::ₘ t) := by
  rintro p box sub sep shape square Fits ha ⟨C,F,hmap,hC,hCC,hF,hFF⟩
  obtain ⟨f,hf,hshape,ht⟩ := (Multiset.map_eq_cons shape F t (a,b)).mpr hmap
  let R := F.erase f
  have hFR : f ::ₘ R = F := Multiset.cons_erase hf
  have hs : ∀ {x y}, sep x y → sep y x := fun {_ _} h => swap_sep h
  have hh : ∀ x y z, sub x y → sep y z → sep x z := sub_sep
  have hit : ∀ x y z, sub x y → sub y z → sub x z := sub_trans
  have hpair : (∀ r ∈ R, sep f r) ∧ R.Pairwise sep :=
    (multiset_pairs sep hs f R).mp (by rw [hFR]; exact hFF)
  have hr : ∀ r ∈ R, r ∈ F := fun r h => by
    rw [← hFR]
    exact Multiset.mem_cons.mpr (.inr h)
  obtain ⟨hf0,hcf⟩ := hF f hf
  obtain ⟨hpos,hle,_⟩ := harmonic n
  obtain ⟨c,g,d,hc,hg,hd,hcg,hcd,hgd,hsize,hgsize,hdsize⟩ :=
    corner_cut f a b (p n) (p (n+1)) hshape hpos.le hle ha
  have old : ∀ x, sub x f → ∀ i < n, sep (C i) x := fun x h i hi =>
    hs (hh x f (C i) h (hs (hcf i hi)))
  have rem : ∀ x, sub x f → ∀ r ∈ R, sep x r :=
    fun x h r hr' => hh x f r h (hpair.1 r hr')
  refine ⟨Function.update C n c, g ::ₘ d ::ₘ R, ?_, ?_, ?_, ?_, ?_⟩
  · change shape g = box a (b - p (n+1)) at hgsize
    change shape d = box (a - p n) (p (n+1)) at hdsize
    rw [Multiset.map_cons, Multiset.map_cons, hgsize, hdsize, show R.map shape = t from ht]
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · rw [Function.update_of_ne hlt.ne]
      exact hC i hlt
    · rw [Function.update_self]
      exact ⟨hit _ _ _ hc hf0, hsize⟩
  · intro i hi j hj hij
    by_cases hin : i = n
    · subst i
      have hjn : j < n := by omega
      rw [Function.update_self, Function.update_of_ne hjn.ne]
      exact hs (old _ hc _ hjn)
    · rw [Function.update_of_ne hin]
      by_cases hjn : j = n
      · subst j
        rw [Function.update_self]
        exact old _ hc i (by omega)
      · rw [Function.update_of_ne hjn]
        exact hCC i (by omega) j (by omega) hij
  · intro r hr'
    have h : sub r square ∧ (∀ i < n, sep (C i) r) ∧ sep c r := by
      rw [Multiset.mem_cons, Multiset.mem_cons] at hr'
      rcases hr' with rfl | rfl | hrr
      · exact ⟨hit _ _ _ hg hf0, old _ hg, hcg⟩
      · exact ⟨hit _ _ _ hd hf0, old _ hd, hcd⟩
      · obtain ⟨hr0,hcr⟩ := hF r (hr _ hrr)
        exact ⟨hr0,hcr,rem _ hc r hrr⟩
    refine ⟨h.1, ?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · rw [Function.update_of_ne hlt.ne]
      exact h.2.1 i hlt
    · rw [Function.update_self]
      exact h.2.2
  · refine (multiset_pairs sep hs _ _).mpr ⟨?_, (multiset_pairs sep hs _ _).mpr
      ⟨rem _ hd, hpair.2⟩⟩
    intro r hr'
    rcases Multiset.mem_cons.mp hr' with rfl | hrr
    · exact hgd
    · exact rem _ hg _ hrr

lemma realize (n : ℕ) (a b : ℕ → ℚ) (G : ℕ → Multiset (ℚ × ℚ)) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let Run : ℕ → (ℕ → ℚ) → (ℕ → ℚ) → (ℕ → Multiset (ℚ × ℚ)) → Prop :=
      fun n a b G => G 0 = {(1, 1)} ∧ ∀ i < n,
        p i ≤ a i ∧ a i ≤ b i ∧
        (∀ z ∈ G i, p i ≤ z.1 → a i < z.1 ∨ a i = z.1 ∧ b i ≤ z.2) ∧
        ∃ t, G i = (a i, b i) ::ₘ t ∧
          G (i+1) = box (a i) (b i - p (i+1)) ::ₘ box (a i - p i) (p (i+1)) ::ₘ t
    let sub : ((ℚ × ℚ) × (ℚ × ℚ)) → ((ℚ × ℚ) × (ℚ × ℚ)) → Prop := fun c d =>
      d.1.1 ≤ c.1.1 ∧ d.1.2 ≤ c.1.2 ∧
      c.1.1 + c.2.1 ≤ d.1.1 + d.2.1 ∧ c.1.2 + c.2.2 ≤ d.1.2 + d.2.2
    let sep : ((ℚ × ℚ) × (ℚ × ℚ)) → ((ℚ × ℚ) × (ℚ × ℚ)) → Prop := fun c d =>
      c.1.1 + c.2.1 ≤ d.1.1 ∨ d.1.1 + d.2.1 ≤ c.1.1 ∨
      c.1.2 + c.2.2 ≤ d.1.2 ∨ d.1.2 + d.2.2 ≤ c.1.2
    let shape : ((ℚ × ℚ) × (ℚ × ℚ)) → (ℚ × ℚ) := fun c => box c.2.1 c.2.2
    let square : ((ℚ × ℚ) × (ℚ × ℚ)) := ((0, 0), (1, 1))
    let Fits : ℕ → Multiset (ℚ × ℚ) → Prop := fun j S =>
      ∃ (C : ℕ → ((ℚ × ℚ) × (ℚ × ℚ))) (F : Multiset ((ℚ × ℚ) × (ℚ × ℚ))),
        F.map shape = S ∧
        (∀ i < j, sub (C i) square ∧ ((C i).2 = (p i, p (i+1)) ∨ (C i).2 = (p (i+1), p i))) ∧
        (∀ i < j, ∀ k < j, i ≠ k → sep (C i) (C k)) ∧
        (∀ f ∈ F, sub f square ∧ ∀ i < j, sep (C i) f) ∧
        F.Pairwise sep
    Run n a b G → Fits n (G n) := by
  rintro p box Run sub sep shape square Fits ⟨h0,h⟩
  have aux : ∀ j ≤ n, Fits j (G j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [h0]
      refine ⟨fun _ => square, {square}, ?_, ?_, ?_, ?_, ?_⟩
      · simp [square, shape, box]
      · intro i hi; omega
      · intro i hi; omega
      · intro f hf
        rw [Multiset.mem_singleton] at hf
        subst f
        exact ⟨⟨le_rfl,le_rfl,le_rfl,le_rfl⟩, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
      · exact ⟨[square], rfl, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨hfit, _, _, t, hpre, hpost⟩ := h j hj
      have hprev := ih (by omega)
      rw [hpre] at hprev
      rw [hpost]
      exact realize_cut j (a j) (b j) t hfit hprev
  exact aux n le_rfl

/-- Recover the prescribed Boolean orientation and cast the rational
coordinate inequalities to real inequalities. -/
lemma pack_prefix (k : ℕ) (a b : ℕ → ℚ) (G : ℕ → Multiset (ℚ × ℚ))
    (s : ℝ) (hle : 1 ≤ s) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let Run : ℕ → (ℕ → ℚ) → (ℕ → ℚ) → (ℕ → Multiset (ℚ × ℚ)) → Prop :=
      fun n a b G => G 0 = {(1, 1)} ∧ ∀ i < n,
        p i ≤ a i ∧ a i ≤ b i ∧
        (∀ z ∈ G i, p i ≤ z.1 → a i < z.1 ∨ a i = z.1 ∧ b i ≤ z.2) ∧
        ∃ t, G i = (a i, b i) ::ₘ t ∧
          G (i+1) = box (a i) (b i - p (i+1)) ::ₘ box (a i - p i) (p (i+1)) ::ₘ t
    Run k a b G →
    ∃ (x y : ℕ → ℝ) (r : ℕ → Bool),
      (∀ n : ℕ, n < k →
        0 ≤ x n ∧ x n + (if r n then 1 / ((n : ℝ) + 2) else 1 / ((n : ℝ) + 1)) ≤ s ∧
        0 ≤ y n ∧ y n + (if r n then 1 / ((n : ℝ) + 1) else 1 / ((n : ℝ) + 2)) ≤ s) ∧
      (∀ m n : ℕ, m < k → n < k → m ≠ n →
        x m + (if r m then 1 / ((m : ℝ) + 2) else 1 / ((m : ℝ) + 1)) ≤ x n ∨
        x n + (if r n then 1 / ((n : ℝ) + 2) else 1 / ((n : ℝ) + 1)) ≤ x m ∨
        y m + (if r m then 1 / ((m : ℝ) + 1) else 1 / ((m : ℝ) + 2)) ≤ y n ∨
        y n + (if r n then 1 / ((n : ℝ) + 1) else 1 / ((n : ℝ) + 2)) ≤ y m) := by
  intro p box Run hrun
  obtain ⟨C, F, _, hC, hCC, _, _⟩ := realize k a b G hrun
  let x : ℕ → ℝ := fun i => ((C i).1.1 : ℝ)
  let y : ℕ → ℝ := fun i => ((C i).1.2 : ℝ)
  let r : ℕ → Bool := fun i => if (C i).2 = (p i, p (i+1)) then false else true
  have dims : ∀ i < k,
      (if r i then 1 / ((i : ℝ) + 2) else 1 / ((i : ℝ) + 1)) = ((C i).2.1 : ℝ) ∧
      (if r i then 1 / ((i : ℝ) + 1) else 1 / ((i : ℝ) + 2)) = ((C i).2.2 : ℝ) := by
    intro i hi
    have cp : (p i : ℝ) = 1 / ((i : ℝ) + 1) := by simp [p]
    have cq : (p (i+1) : ℝ) = 1 / ((i : ℝ) + 2) := by
      simp [p, add_assoc, one_add_one_eq_two]
    by_cases h : (C i).2 = (p i, p (i+1))
    · simp [r, h, cp, cq]
    · have h' : (C i).2 = (p (i+1), p i) := (hC i hi).2.resolve_left h
      have rt : r i = true := if_neg h
      simp [rt, h', cp, cq]
  refine ⟨x, y, r, ?_, ?_⟩
  · intro i hi
    rw [(dims i hi).1, (dims i hi).2]
    obtain ⟨h1,h2,h3,h4⟩ := (hC i hi).1
    change 0 ≤ (C i).1.1 at h1
    change 0 ≤ (C i).1.2 at h2
    change (C i).1.1 + (C i).2.1 ≤ 0 + 1 at h3
    change (C i).1.2 + (C i).2.2 ≤ 0 + 1 at h4
    rw [zero_add] at h3 h4
    dsimp [x,y]
    exact ⟨by exact_mod_cast h1, le_trans (by exact_mod_cast h3) hle,
      by exact_mod_cast h2, le_trans (by exact_mod_cast h4) hle⟩
  · intro i j hi hj hij
    rw [(dims i hi).1, (dims j hj).1, (dims i hi).2, (dims j hj).2]
    dsimp [x,y]
    exact_mod_cast hCC i hi j hj hij

/-- For a certificate of length N on an integer grid of side D, keep
a separate multiset of frames whose minimum side times N is less than D.
These frames cannot be selected during any of the first N cuts. -/
lemma keep_one (D N : ℕ) (z : ℕ × ℕ) (S : List (ℕ × ℕ)) (R : Multiset (ℕ × ℕ))
    (hR : ∀ w ∈ R, w.1 * N < D) :
    let keep : (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) := fun z L =>
      if z.1 * N < D then L else z :: L
    ∃ R' : Multiset (ℕ × ℕ), (∀ w ∈ R', w.1 * N < D) ∧
      ↑(keep z S) + R' = z ::ₘ (↑S + R) := by
  intro keep
  by_cases h : z.1 * N < D
  · refine ⟨z ::ₘ R, ?_, ?_⟩
    · intro w hw
      rcases Multiset.mem_cons.mp hw with rfl | hw'
      · exact h
      · exact hR w hw'
    · dsimp only [keep]
      rw [if_pos h, Multiset.add_cons]
  · refine ⟨R, hR, ?_⟩
    dsimp only [keep]
    rw [if_neg h]
    exact Multiset.cons_add z (↑S) R

lemma grid_width (D n u : ℕ) (hD : 0 < D) (hu : u * (n+1) = D) :
    (u : ℚ) / D = 1 / ((n : ℚ) + 1) := by
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [one_mul]
  exact_mod_cast hu

/-- Lift a verified integer transition to a rational transition.
The small frames omitted by the computation stay in the rational history. -/
lemma grid_step (D N n u v : ℕ) (hn : n+1 ≤ N) (z : ℕ × ℕ) (S : List (ℕ × ℕ))
    (hD : 0 < D) (hu : u * (n+1) = D) (hv : v * (n+2) = D) (hvu : v ≤ u)
    (hfit : u ≤ z.1) (hz : z.1 ≤ z.2) (hmem : z ∈ S)
    (hmin : ∀ w ∈ S, w.1 < u ∨ z.1 < w.1 ∨ z.1 = w.1 ∧ z.2 ≤ w.2) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let Run : ℕ → (ℕ → ℚ) → (ℕ → ℚ) → (ℕ → Multiset (ℚ × ℚ)) → Prop :=
      fun n a b G => G 0 = {(1, 1)} ∧ ∀ i < n,
        p i ≤ a i ∧ a i ≤ b i ∧
        (∀ z ∈ G i, p i ≤ z.1 → a i < z.1 ∨ a i = z.1 ∧ b i ≤ z.2) ∧
        ∃ t, G i = (a i, b i) ::ₘ t ∧
          G (i+1) = box (a i) (b i - p (i+1)) ::ₘ box (a i - p i) (p (i+1)) ::ₘ t
    let nb : ℕ → ℕ → ℕ × ℕ := fun x y => (min x y, max x y)
    let s : ℕ → ℚ := fun x => (x : ℚ) / D
    let asPair : (ℕ × ℕ) → (ℚ × ℚ) := fun z => (s z.1, s z.2)
    let keep : (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) := fun z L =>
      if z.1 * N < D then L else z :: L
    let Reach : ℕ → List (ℕ × ℕ) → Prop := fun j S =>
      ∃ a b G, ∃ R : Multiset (ℕ × ℕ), Run j a b G ∧
        (∀ w ∈ R, w.1 * N < D) ∧ G j = Multiset.map asPair (↑S + R)
    Reach n S → Reach (n+1) (keep (nb z.1 (z.2-v)) (keep (nb (z.1-u) v) (@List.erase _ instBEqOfDecidableEq S z))) := by
  rintro p box Run nb s asPair keep Reach ⟨a,b,G,R,hrun,hR,hG⟩
  have hpos : (0 : ℚ) < D := by exact_mod_cast hD
  have scale_le : ∀ x y, s x ≤ s y ↔ x ≤ y := by
    intro x y
    exact (div_le_div_iff_of_pos_right hpos).trans Nat.cast_le
  have scale_lt : ∀ x y, s x < s y ↔ x < y := by
    intro x y
    exact (div_lt_div_iff_of_pos_right hpos).trans Nat.cast_lt
  have hs : ∀ x y, y ≤ x → s (x-y) = s x - s y := by
    intro x y hy
    dsimp [s]
    rw [Nat.cast_sub hy, sub_div]
  have hbox : ∀ x y, asPair (nb x y) = box (s x) (s y) := by
    intro x y
    dsimp [asPair, nb, box, s]
    rw [Nat.cast_min, Nat.cast_max, min_div_div_right hpos.le, max_div_div_right hpos.le]
  have hp : s u = p n := grid_width D n u hD hu
  have hq : s v = p (n+1) := grid_width D (n+1) v hD hv
  let T := @List.erase _ instBEqOfDecidableEq S z
  let t := Multiset.map asPair (↑T + R)
  have hsp : G n = asPair z ::ₘ t := by
    have hz' : z ∈ (↑S : Multiset (ℕ × ℕ)) := Multiset.mem_coe.mpr hmem
    have hd := Multiset.cons_erase hz'
    rw [Multiset.coe_erase] at hd
    rw [hG, ← hd, Multiset.cons_add, Multiset.map_cons]
  have hleast : ∀ w ∈ G n, p n ≤ w.1 →
      (asPair z).1 < w.1 ∨ (asPair z).1 = w.1 ∧ (asPair z).2 ≤ w.2 := by
    rw [hG, ← hp]
    intro w hw hwfit
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hw
    have hu' : u ≤ x.1 := (scale_le _ _).mp hwfit
    have hx' : x ∈ (↑S : Multiset (ℕ × ℕ)) := by
      rcases Multiset.mem_add.mp hx with h | h
      · exact h
      · exact False.elim ((hR x h).not_ge (hu.ge.trans (Nat.mul_le_mul hu' hn)))
    rcases hmin x (Multiset.mem_coe.mp hx') with h | h | ⟨h,h'⟩
    · exact False.elim (hu'.not_gt h)
    · exact .inl ((scale_lt _ _).mpr h)
    · exact .inr ⟨congrArg s h, (scale_le _ _).mpr h'⟩
  obtain ⟨a',b',G',hr',he⟩ := append_run n a b G (asPair z) t hrun hsp
    (le_trans hp.ge ((scale_le _ _).mpr hfit)) ((scale_le _ _).mpr hz) hleast
  obtain ⟨R₁,hR₁,h₁⟩ := keep_one D N (nb (z.1-u) v) T R hR
  obtain ⟨R₂,hR₂,h₂⟩ := keep_one D N (nb z.1 (z.2-v)) (keep (nb (z.1-u) v) T) R₁ hR₁
  change (↑(keep (nb (z.1-u) v) T) + R₁) = _ at h₁
  change (↑(keep (nb z.1 (z.2-v)) (keep (nb (z.1-u) v) T)) + R₂) =
    nb z.1 (z.2-v) ::ₘ (↑(keep (nb (z.1-u) v) T) + R₁) at h₂
  refine ⟨a', b', G', R₂, hr', hR₂, ?_⟩
  rw [h₂,h₁,Multiset.map_cons,Multiset.map_cons,hbox,hbox,hs _ _ (hvu.trans (hfit.trans hz)),
    hs _ _ hfit,hp,hq]
  exact he

/-- Each entry specifies a zero-based position in the current list. Check
exact division, fit and minimality before accepting the two computed pieces. -/
lemma grid_run (D N : ℕ) (hD : 0 < D) (cert : List ℕ) (hlen : cert.length ≤ N) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let Run : ℕ → (ℕ → ℚ) → (ℕ → ℚ) → (ℕ → Multiset (ℚ × ℚ)) → Prop :=
      fun n a b G => G 0 = {(1, 1)} ∧ ∀ i < n,
        p i ≤ a i ∧ a i ≤ b i ∧
        (∀ z ∈ G i, p i ≤ z.1 → a i < z.1 ∨ a i = z.1 ∧ b i ≤ z.2) ∧
        ∃ t, G i = (a i, b i) ::ₘ t ∧
          G (i+1) = box (a i) (b i - p (i+1)) ::ₘ box (a i - p i) (p (i+1)) ::ₘ t
    let nb : ℕ → ℕ → ℕ × ℕ := fun x y => (min x y, max x y)
    let keep : (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) := fun z L =>
      if z.1 * N < D then L else z :: L
    let tick : (Bool × ℕ × List (ℕ × ℕ)) → ℕ → (Bool × ℕ × List (ℕ × ℕ)) :=
      fun state pos =>
        let n := state.2.1
        let S := state.2.2
        let z := (S[pos]?).getD (0,0)
        let u := D / (n+1)
        let v := D / (n+2)
        let ok := state.1 && decide (u * (n+1) = D) && decide (v * (n+2) = D) &&
          decide (v ≤ u) && decide (u ≤ z.1) && decide (z.1 ≤ z.2) && S.contains z &&
          S.all (fun w => decide (w.1 < u ∨ z.1 < w.1 ∨ z.1 = w.1 ∧ z.2 ≤ w.2))
        (ok, n+1, keep (nb z.1 (z.2-v)) (keep (nb (z.1-u) v)
          (@List.erase _ instBEqOfDecidableEq S z)))
    (cert.foldl tick (true, 0, [(D,D)])).1 = true →
    ∃ a b G, Run cert.length a b G := by
  intro p box Run nb keep tick
  let s : ℕ → ℚ := fun x => (x : ℚ) / D
  let asPair : (ℕ × ℕ) → (ℚ × ℚ) := fun z => (s z.1, s z.2)
  let Reach : ℕ → List (ℕ × ℕ) → Prop := fun j S =>
      ∃ a b G, ∃ R : Multiset (ℕ × ℕ), Run j a b G ∧
        (∀ w ∈ R, w.1 * N < D) ∧ G j = Multiset.map asPair (↑S + R)
  let start : Bool × ℕ × List (ℕ × ℕ) := (true, 0, [(D,D)])
  have count : ∀ l : List ℕ, (l.foldl tick start).2.1 = l.length := by
    intro l
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l pos ih =>
      rw [List.foldl_append, List.length_append]
      change (l.foldl tick start).2.1 + 1 = l.length + 1
      exact congrArg Nat.succ ih
  have step : ∀ (acc : Bool × ℕ × List (ℕ × ℕ)) (pos : ℕ),
      acc.2.1 + 1 ≤ N → (acc.1 = true → Reach acc.2.1 acc.2.2) →
      (tick acc pos).1 = true → Reach (tick acc pos).2.1 (tick acc pos).2.2 := by
    rintro ⟨b,n,S⟩ pos hn ih
    let z := (S[pos]?).getD (0,0)
    let u := D / (n+1)
    let v := D / (n+2)
    dsimp only [tick]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.all_eq_true]
    rintro ⟨⟨⟨⟨⟨⟨⟨hb,hu⟩,hv⟩,hvu⟩,hfit⟩,hz⟩,hmem⟩,hmin⟩
    exact grid_step D N n u v hn z S hD hu hv hvu hfit hz hmem hmin (ih hb)
  have valid : ∀ l : List ℕ, l.length ≤ N → (l.foldl tick start).1 = true →
      Reach (l.foldl tick start).2.1 (l.foldl tick start).2.2 := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _ _
      change Reach 0 [(D,D)]
      refine ⟨fun _ => 0, fun _ => 0, fun _ => {(1,1)}, 0, ⟨rfl, ?_⟩, by simp, ?_⟩
      · intro i hi; omega
      · have hne : (D : ℚ) ≠ 0 := by positivity
        simp [asPair, s, hne]
    | append_singleton l pos ih =>
      intro hl
      rw [List.length_append, List.length_singleton] at hl
      rw [List.foldl_append]
      exact step _ pos (by rw [count]; exact hl) (ih (by omega))
  intro hok
  have h := valid cert hlen hok
  rw [count cert] at h
  obtain ⟨a,b,G,_,hrun,_⟩ := h
  exact ⟨a,b,G,hrun⟩

-- The grid denominator is a common multiple of 1 through 1537.
-- The kernel checks the divisions as part of the fold.
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 15000 in
lemma check_seed :
    let D : ℕ := 104374286823136217652449079400688020170171295235660557427266610007269613183695775873507614824259212568117812398440155187892427294342237831644132917368568504346899707721677437489697782415231494278939742137312546491035455565397519793608525067536810825050855114358939055832202900513257171818825714673129445459895267427119765947326069754660502539508744951512929572841531871979821474765391717082372318657422624751151640871763373219994675969937701124617629050961001877581781352314935195119022252547663240104399656955372792554231620137328675825798460900645085227185467351784820294320350053837629584701771317070532293327121751609539038135886840438072539872429782189160320000
    let N : ℕ := 1536
    let nb : ℕ → ℕ → ℕ × ℕ := fun x y => (min x y, max x y)
    let keep : (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) := fun z L =>
      if z.1 * N < D then L else z :: L
    let tick : (Bool × ℕ × List (ℕ × ℕ)) → ℕ → (Bool × ℕ × List (ℕ × ℕ)) :=
      fun state pos =>
        let n := state.2.1
        let S := state.2.2
        let z := (S[pos]?).getD (0,0)
        let u := D / (n+1)
        let v := D / (n+2)
        let ok := state.1 && decide (u * (n+1) = D) && decide (v * (n+2) = D) &&
          decide (v ≤ u) && decide (u ≤ z.1) && decide (z.1 ≤ z.2) && S.contains z &&
          S.all (fun w => decide (w.1 < u ∨ z.1 < w.1 ∨ z.1 = w.1 ∧ z.2 ≤ w.2))
        (ok, n+1, keep (nb z.1 (z.2-v)) (keep (nb (z.1-u) v)
          (@List.erase _ instBEqOfDecidableEq S z)))
    let cert : List ℕ := [0,0,0,0,0,2,3,0,3,1,5,0,3,1,1,1,1,1,2,7,
      8,0,2,8,13,0,0,6,1,14,1,8,1,3,1,0,3,4,1,0,
      20,10,0,22,0,0,26,16,13,18,18,5,0,22,0,10,16,4,25,0,
      9,2,12,1,0,21,0,31,0,31,0,29,1,0,0,0,1,1,2,40,
      0,4,37,0,7,1,3,0,11,11,40,14,1,0,0,11,0,0,0,0,
      36,0,20,1,0,43,0,1,0,51,0,0,0,0,0,26,41,0,1,35,
      0,3,31,1,0,8,0,12,1,0,38,0,1,0,0,0,9,1,0,3,
      1,0,0,0,0,0,0,0,0,1,0,0,42,33,1,2,10,1,0,0,
      0,4,1,0,0,0,0,0,32,0,54,0,0,0,0,32,0,6,2,57,
      30,0,44,0,0,43,0,0,37,0,14,4,23,1,0,0,0,0,0,0,
      6,10,1,0,0,0,0,0,0,0,0,0,48,0,0,46,0,0,49,2,
      0,0,0,46,0,0,9,5,1,0,0,10,1,0,0,0,0,0,0,39,
      0,30,0,3,1,0,0,20,1,0,0,0,0,0,0,0,2,1,0,0,
      0,0,0,0,0,0,41,0,6,1,1,0,2,1,0,0,0,0,0,0,
      0,0,0,0,1,1,0,0,0,0,37,0,0,1,0,0,0,0,0,3,
      2,1,0,0,0,0,47,0,0,0,36,0,0,49,0,0,0,3,0,0,
      0,0,0,26,0,0,4,1,0,0,39,0,0,1,0,0,0,0,0,0,
      0,0,2,1,0,0,0,0,0,0,0,21,0,17,40,0,0,2,0,0,
      0,3,1,0,0,0,0,42,0,0,22,2,0,4,0,0,0,0,0,30,
      0,4,1,0,0,0,0,15,1,0,0,19,1,0,54,61,0,15,46,0,
      0,0,1,0,0,0,0,49,0,0,0,1,0,0,0,47,0,0,0,1,
      0,0,0,0,0,23,5,0,0,0,0,0,2,0,5,0,0,23,46,44,
      0,0,1,14,0,0,11,1,0,0,0,0,0,0,0,0,0,0,0,0,
      0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,
      0,10,7,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,
      0,57,0,0,0,0,0,0,0,0,0,59,0,16,1,0,0,25,1,0,
      0,0,0,0,0,0,0,10,18,52,0,0,37,0,1,0,0,0,4,7,
      0,0,8,0,0,0,0,0,0,0,0,9,1,0,0,2,0,0,5,0,
      0,0,32,0,1,0,0,0,0,0,0,0,1,1,15,42,0,0,0,2,
      12,35,0,16,1,1,0,0,0,0,45,0,0,0,0,41,0,0,0,1,
      23,1,0,0,54,0,0,0,0,0,0,0,0,0,0,11,0,0,0,1,
      17,1,0,0,0,0,7,1,0,0,0,27,0,0,0,0,0,14,0,0,
      0,0,33,0,0,1,0,0,0,0,1,1,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,20,23,2,0,0,2,1,0,0,0,0,0,0,26,
      0,0,48,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,13,0,1,1,0,0,0,0,0,19,1,43,0,0,0,0,0,0,
      0,0,0,0,0,0,0,48,0,0,0,0,0,0,6,0,0,0,0,0,
      0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,1,0,0,0,0,0,45,0,0,46,0,13,
      7,0,0,34,0,0,0,1,0,0,0,0,0,0,12,0,0,0,2,0,
      0,0,33,0,0,0,0,0,0,3,24,0,0,0,0,0,0,0,0,40,
      0,0,0,0,0,0,0,0,1,0,0,0,0,4,1,0,0,0,0,0,
      0,0,0,0,0,28,0,0,0,0,0,21,0,0,0,0,36,0,0,0,
      0,0,0,0,0,0,0,1,0,16,1,0,0,0,0,0,0,3,0,0,
      0,0,0,0,0,0,0,9,0,2,1,0,0,0,0,0,0,0,0,0,
      4,0,0,0,0,0,0,0,0,0,0,0,1,0,34,0,0,0,0,0,
      0,1,0,0,0,0,0,0,0,0,0,0,0,0,36,0,0,0,0,0,
      0,37,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,
      0,0,5,0,1,0,0,0,0,2,1,0,0,0,0,0,25,0,0,0,
      0,0,12,1,0,0,0,0,0,0,0,0,0,0,23,0,0,0,1,1,
      0,0,0,0,0,31,0,0,0,0,0,0,1,0,0,0,0,0,31,0,
      0,0,0,0,0,28,0,8,0,0,1,28,0,0,0,27,0,0,0,1,
      0,2,0,0,0,13,1,0,0,15,1,6,1,17,1,0,0,0,31,0,
      0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,3,2,1,0,0,24,27,0,16,0,0,0,0,1,0,0,
      0,0,0,0,0,0,0,0,0,28,0,0,0,0,0,0,12,2,0,0,
      0,0,0,0,4,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,
      15,0,0,0,0,0,0,1,0,0,0,0,0,0,10,0,0,0,0,0,
      0,0,0,0,0,0,0,0,2,14,0,0,0,0,1,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,16,20,
      0,0,0,0,0,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,19,8,0,0,0,9,0,0,0,0,0,1,0,0,0,17,
      0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,2,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,13,0,0,0,0,0,0,0,0,
      2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,6,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,11,0,0,0,0,0,1,0,0,0,0,0,0,0,
      0,0,0,0,0,3,0,0,2,0,0,0,0,0,0,0,0,0,1,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,
      0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,
      0,0,0,0,0,7,0,6,0,0,0,0,0,1,0,0,0,0,0,4,
      0,0,3,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,
      0,1,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,1,0,0,2,0,0,0]
    (cert.foldl tick (true, 0, [(D,D)])).1 = true := by
  decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
lemma seed :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let Run : ℕ → (ℕ → ℚ) → (ℕ → ℚ) → (ℕ → Multiset (ℚ × ℚ)) → Prop :=
      fun n a b G => G 0 = {(1, 1)} ∧ ∀ i < n,
        p i ≤ a i ∧ a i ≤ b i ∧
        (∀ z ∈ G i, p i ≤ z.1 → a i < z.1 ∨ a i = z.1 ∧ b i ≤ z.2) ∧
        ∃ t, G i = (a i, b i) ::ₘ t ∧
          G (i+1) = box (a i) (b i - p (i+1)) ::ₘ box (a i - p i) (p (i+1)) ::ₘ t
    ∃ a b G, Run 1536 a b G := by
  intro p box Run
  let D : ℕ := 104374286823136217652449079400688020170171295235660557427266610007269613183695775873507614824259212568117812398440155187892427294342237831644132917368568504346899707721677437489697782415231494278939742137312546491035455565397519793608525067536810825050855114358939055832202900513257171818825714673129445459895267427119765947326069754660502539508744951512929572841531871979821474765391717082372318657422624751151640871763373219994675969937701124617629050961001877581781352314935195119022252547663240104399656955372792554231620137328675825798460900645085227185467351784820294320350053837629584701771317070532293327121751609539038135886840438072539872429782189160320000
  let N : ℕ := 1536
  let cert : List ℕ := [0,0,0,0,0,2,3,0,3,1,5,0,3,1,1,1,1,1,2,7,
      8,0,2,8,13,0,0,6,1,14,1,8,1,3,1,0,3,4,1,0,
      20,10,0,22,0,0,26,16,13,18,18,5,0,22,0,10,16,4,25,0,
      9,2,12,1,0,21,0,31,0,31,0,29,1,0,0,0,1,1,2,40,
      0,4,37,0,7,1,3,0,11,11,40,14,1,0,0,11,0,0,0,0,
      36,0,20,1,0,43,0,1,0,51,0,0,0,0,0,26,41,0,1,35,
      0,3,31,1,0,8,0,12,1,0,38,0,1,0,0,0,9,1,0,3,
      1,0,0,0,0,0,0,0,0,1,0,0,42,33,1,2,10,1,0,0,
      0,4,1,0,0,0,0,0,32,0,54,0,0,0,0,32,0,6,2,57,
      30,0,44,0,0,43,0,0,37,0,14,4,23,1,0,0,0,0,0,0,
      6,10,1,0,0,0,0,0,0,0,0,0,48,0,0,46,0,0,49,2,
      0,0,0,46,0,0,9,5,1,0,0,10,1,0,0,0,0,0,0,39,
      0,30,0,3,1,0,0,20,1,0,0,0,0,0,0,0,2,1,0,0,
      0,0,0,0,0,0,41,0,6,1,1,0,2,1,0,0,0,0,0,0,
      0,0,0,0,1,1,0,0,0,0,37,0,0,1,0,0,0,0,0,3,
      2,1,0,0,0,0,47,0,0,0,36,0,0,49,0,0,0,3,0,0,
      0,0,0,26,0,0,4,1,0,0,39,0,0,1,0,0,0,0,0,0,
      0,0,2,1,0,0,0,0,0,0,0,21,0,17,40,0,0,2,0,0,
      0,3,1,0,0,0,0,42,0,0,22,2,0,4,0,0,0,0,0,30,
      0,4,1,0,0,0,0,15,1,0,0,19,1,0,54,61,0,15,46,0,
      0,0,1,0,0,0,0,49,0,0,0,1,0,0,0,47,0,0,0,1,
      0,0,0,0,0,23,5,0,0,0,0,0,2,0,5,0,0,23,46,44,
      0,0,1,14,0,0,11,1,0,0,0,0,0,0,0,0,0,0,0,0,
      0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,
      0,10,7,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,
      0,57,0,0,0,0,0,0,0,0,0,59,0,16,1,0,0,25,1,0,
      0,0,0,0,0,0,0,10,18,52,0,0,37,0,1,0,0,0,4,7,
      0,0,8,0,0,0,0,0,0,0,0,9,1,0,0,2,0,0,5,0,
      0,0,32,0,1,0,0,0,0,0,0,0,1,1,15,42,0,0,0,2,
      12,35,0,16,1,1,0,0,0,0,45,0,0,0,0,41,0,0,0,1,
      23,1,0,0,54,0,0,0,0,0,0,0,0,0,0,11,0,0,0,1,
      17,1,0,0,0,0,7,1,0,0,0,27,0,0,0,0,0,14,0,0,
      0,0,33,0,0,1,0,0,0,0,1,1,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,20,23,2,0,0,2,1,0,0,0,0,0,0,26,
      0,0,48,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,13,0,1,1,0,0,0,0,0,19,1,43,0,0,0,0,0,0,
      0,0,0,0,0,0,0,48,0,0,0,0,0,0,6,0,0,0,0,0,
      0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,1,0,0,0,0,0,45,0,0,46,0,13,
      7,0,0,34,0,0,0,1,0,0,0,0,0,0,12,0,0,0,2,0,
      0,0,33,0,0,0,0,0,0,3,24,0,0,0,0,0,0,0,0,40,
      0,0,0,0,0,0,0,0,1,0,0,0,0,4,1,0,0,0,0,0,
      0,0,0,0,0,28,0,0,0,0,0,21,0,0,0,0,36,0,0,0,
      0,0,0,0,0,0,0,1,0,16,1,0,0,0,0,0,0,3,0,0,
      0,0,0,0,0,0,0,9,0,2,1,0,0,0,0,0,0,0,0,0,
      4,0,0,0,0,0,0,0,0,0,0,0,1,0,34,0,0,0,0,0,
      0,1,0,0,0,0,0,0,0,0,0,0,0,0,36,0,0,0,0,0,
      0,37,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,
      0,0,5,0,1,0,0,0,0,2,1,0,0,0,0,0,25,0,0,0,
      0,0,12,1,0,0,0,0,0,0,0,0,0,0,23,0,0,0,1,1,
      0,0,0,0,0,31,0,0,0,0,0,0,1,0,0,0,0,0,31,0,
      0,0,0,0,0,28,0,8,0,0,1,28,0,0,0,27,0,0,0,1,
      0,2,0,0,0,13,1,0,0,15,1,6,1,17,1,0,0,0,31,0,
      0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,3,2,1,0,0,24,27,0,16,0,0,0,0,1,0,0,
      0,0,0,0,0,0,0,0,0,28,0,0,0,0,0,0,12,2,0,0,
      0,0,0,0,4,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,
      15,0,0,0,0,0,0,1,0,0,0,0,0,0,10,0,0,0,0,0,
      0,0,0,0,0,0,0,0,2,14,0,0,0,0,1,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,16,20,
      0,0,0,0,0,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,19,8,0,0,0,9,0,0,0,0,0,1,0,0,0,17,
      0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,2,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,13,0,0,0,0,0,0,0,0,
      2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,6,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,11,0,0,0,0,0,1,0,0,0,0,0,0,0,
      0,0,0,0,0,3,0,0,2,0,0,0,0,0,0,0,0,0,1,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,
      0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,
      0,0,0,0,0,7,0,6,0,0,0,0,0,1,0,0,0,0,0,4,
      0,0,3,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,
      0,1,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,1,0,0,2,0,0,0]
  have hlen : cert.length = 1536 := by decide +kernel
  rw [← hlen]
  exact grid_run D N (by decide) cert hlen.le check_seed

/-- Unconditionally, every prefix of length at most 1536 fits in a square
of any side s ≥ 1. In particular one may take s = 1. -/
lemma pack_small (k : ℕ) (hk : k ≤ 1536) (s : ℝ) (hs : 1 ≤ s) :
    ∃ (x y : ℕ → ℝ) (r : ℕ → Bool),
      (∀ n : ℕ, n < k →
        0 ≤ x n ∧ x n + (if r n then 1 / ((n : ℝ) + 2) else 1 / ((n : ℝ) + 1)) ≤ s ∧
        0 ≤ y n ∧ y n + (if r n then 1 / ((n : ℝ) + 1) else 1 / ((n : ℝ) + 2)) ≤ s) ∧
      (∀ m n : ℕ, m < k → n < k → m ≠ n →
        x m + (if r m then 1 / ((m : ℝ) + 2) else 1 / ((m : ℝ) + 1)) ≤ x n ∨
        x n + (if r n then 1 / ((n : ℝ) + 2) else 1 / ((n : ℝ) + 1)) ≤ x m ∨
        y m + (if r m then 1 / ((m : ℝ) + 1) else 1 / ((m : ℝ) + 2)) ≤ y n ∨
        y n + (if r n then 1 / ((n : ℝ) + 1) else 1 / ((n : ℝ) + 2)) ≤ y m) := by
  obtain ⟨a,b,G,hr⟩ := seed
  exact pack_prefix k a b G s hs ⟨hr.1,fun i hi => hr.2 i (hi.trans_le hk)⟩

/-- Round down to a checkpoint at most one block away. -/
lemma checkpoint (n : ℕ) (hn : 1536 ≤ n) :
    ∃ m : ℕ, 1536 ≤ m ∧ m ≤ n ∧ 48 * (n-m+1) ≤ m ∧
      ∃ r e : ℕ, 48 ≤ r ∧ r < 96 ∧ 5 ≤ e ∧ m = r * 2^e := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n < 3072
    · refine ⟨n/32*32, by omega, by omega, by omega, n/32, 5, by omega, by omega, by omega, rfl⟩
    · obtain ⟨m,hm,hle,hgap,r,e,hlo,hhi,he,h⟩ := ih (n/2) (by omega) (by omega)
      refine ⟨m*2, by omega, by omega, by omega, r, e+1, hlo, hhi, by omega, ?_⟩
      rw [h,pow_succ,mul_assoc]

lemma price_mono {m n : ℕ} (h : m ≤ n) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    p n ≤ p m := by
  intro p
  exact one_div_le_one_div_of_le (by positivity : 0 < (m : ℚ)+1)
    (add_le_add_left (by exact_mod_cast h) 1)

lemma checkpoint_margin (m n : ℕ) (hmn : m ≤ n) (hgap : 48 * (n-m+1) ≤ m) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    p m / 6 + 3 * p m / 4 + ((n-m : ℕ) : ℚ) * (3 * p m^2) < p n := by
  intro p
  have hm : 0 < p m := by dsimp [p]; positivity
  have hstep : p m - p n = ((n-m : ℕ) : ℚ) * (p m * p n) := by
    dsimp [p]
    rw [Nat.cast_sub hmn]
    field_simp
    ring
  have hmono : p n ≤ p m := price_mono hmn
  have hsmall : 48 * ((n-m : ℕ) : ℚ) * p m < 1 := by
    have h : 48 * (n-m) < m+1 := by omega
    dsimp [p]
    rw [← mul_div_assoc, mul_one, div_lt_one (by positivity)]
    exact_mod_cast h
  have hlt := mul_lt_mul_of_pos_right hsmall hm
  have hle := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono hm.le)
    (by positivity : (0 : ℚ) ≤ ((n-m : ℕ) : ℚ))
  linarith only [hstep,hlt,hle]

lemma old_cost (a b : ℕ → ℚ) (m n i : ℕ) (hmn : m ≤ n) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let debt : ℕ → ℕ → ℚ := fun m i =>
      (if b i - p (i+1) < p m then b i * (b i - p (i+1)) else 0) +
      (if a i - p i < p m then (a i - p i) * p (i+1) else 0)
    p i ≤ a i → a i ≤ b i → debt n i ≤ debt m i := by
  intro p debt ha hb
  have hv : p n ≤ p m := price_mono hmn
  have hq : 0 < p (i+1) := (harmonic i).1
  have hu : p (i+1) ≤ p i := (harmonic i).2.1
  have h1 : 0 ≤ b i * (b i - p (i+1)) :=
    mul_nonneg (by linarith) (by linarith)
  have h2 := mul_nonneg (sub_nonneg.mpr ha) hq.le
  dsimp only [debt]
  apply add_le_add
  · split_ifs with h h' h'
    · exact le_rfl
    · exact False.elim (h' (h.trans_le hv))
    · exact h1
    · exact le_rfl
  · split_ifs with h h' h'
    · exact le_rfl
    · exact False.elim (h' (h.trans_le hv))
    · exact h2
    · exact le_rfl

/-- If a main remainder contributes, b is less than twice the old threshold.
The two costs are therefore bounded by two squares and one square. -/
lemma fresh_cost (a b : ℕ → ℚ) (m n i : ℕ) (hmn : m ≤ n) (hi : m ≤ i) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let debt : ℕ → ℕ → ℚ := fun m i =>
      (if b i - p (i+1) < p m then b i * (b i - p (i+1)) else 0) +
      (if a i - p i < p m then (a i - p i) * p (i+1) else 0)
    p i ≤ a i → a i ≤ b i → debt n i ≤ 3 * p m ^ 2 := by
  intro p debt ha hb
  have hv : p n ≤ p m := price_mono hmn
  have hq : 0 < p (i+1) := (harmonic i).1
  have hu : p (i+1) ≤ p i := (harmonic i).2.1
  have hw : p i ≤ p m := price_mono hi
  have hm : 0 ≤ p m := (hq.le.trans hu).trans hw
  dsimp only [debt]
  rw [show 3 * p m ^ 2 = (2 * p m) * p m + p m * p m by ring]
  apply add_le_add
  · split
    · exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    · exact mul_nonneg (by positivity) hm
  · split
    · exact mul_le_mul (by linarith) (hu.trans hw) hq.le hm
    · exact mul_nonneg hm hm

lemma transfer (n : ℕ) (a b : ℕ → ℚ) (G : ℕ → Multiset (ℚ × ℚ)) (m : ℕ) (hmn : m ≤ n) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let Run : ℕ → (ℕ → ℚ) → (ℕ → ℚ) → (ℕ → Multiset (ℚ × ℚ)) → Prop :=
      fun n a b G => G 0 = {(1, 1)} ∧ ∀ i < n,
        p i ≤ a i ∧ a i ≤ b i ∧
        (∀ z ∈ G i, p i ≤ z.1 → a i < z.1 ∨ a i = z.1 ∧ b i ≤ z.2) ∧
        ∃ t, G i = (a i, b i) ::ₘ t ∧
          G (i+1) = box (a i) (b i - p (i+1)) ::ₘ box (a i - p i) (p (i+1)) ::ₘ t
    let debt : ℕ → ℕ → ℚ := fun m i =>
      (if b i - p (i+1) < p m then b i * (b i - p (i+1)) else 0) +
      (if a i - p i < p m then (a i - p i) * p (i+1) else 0)
    Run n a b G →
    (∑ i ∈ Finset.range n, debt n i) ≤
      (∑ i ∈ Finset.range m, debt m i) + ((n-m : ℕ) : ℚ) * (3 * p m^2) := by
  intro p box Run debt hrun
  have hsplit : (∑ i ∈ Finset.range n, debt n i) =
      (∑ i ∈ Finset.range m, debt n i) + ∑ j ∈ Finset.range (n-m), debt n (m+j) := by
    simpa only [Nat.add_sub_of_le hmn] using Finset.sum_range_add (debt n) m (n-m)
  rw [hsplit]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro i hi
    have hi' := (Finset.mem_range.mp hi).trans_le hmn
    obtain ⟨ha,hb,_⟩ := hrun.2 i hi'
    exact old_cost a b m n i hmn ha hb
  · have hh : (∑ j ∈ Finset.range (n-m), (3 * p m^2)) = ((n-m : ℕ) : ℚ) * (3 * p m^2) := by
      simp
    rw [← hh]
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    obtain ⟨ha,hb,_⟩ := hrun.2 (m+j) (by omega)
    exact fresh_cost a b m n (m+j) hmn (by omega) ha hb

lemma best_eq (i : ℕ) (L : List (ℚ × ℚ)) (z : ℚ × ℚ) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    z ∈ L → p i ≤ z.1 →
    (∀ w ∈ L, p i ≤ w.1 → z.1 < w.1 ∨ z.1 = w.1 ∧ z.2 ≤ w.2) →
    best i L = some z := by
  intro p best hz hfit hleast
  refine List.argmin_eq_some_iff.mpr ⟨List.mem_filter.mpr ⟨hz, decide_eq_true hfit⟩, ?_, ?_⟩
  · intro w hw
    obtain ⟨hw, hwe⟩ := List.mem_filter.mp hw
    exact Prod.Lex.toLex_le_toLex.mpr (hleast w hw (of_decide_eq_true hwe))
  · intro w hw hwz
    obtain ⟨hw, hwe⟩ := List.mem_filter.mp hw
    have hzw : toLex z ≤ toLex w :=
      Prod.Lex.toLex_le_toLex.mpr (hleast w hw (of_decide_eq_true hwe))
    have he : z = w := toLex.injective (le_antisymm hzw hwz)
    rw [he]

/-- Positions of equal pairs in a list do not affect the normalized history. -/
lemma canonical (n : ℕ) (a b : ℕ → ℚ) (G : ℕ → Multiset (ℚ × ℚ)) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let Run : ℕ → (ℕ → ℚ) → (ℕ → ℚ) → (ℕ → Multiset (ℚ × ℚ)) → Prop :=
      fun n a b G => G 0 = {(1, 1)} ∧ ∀ i < n,
        p i ≤ a i ∧ a i ≤ b i ∧
        (∀ z ∈ G i, p i ≤ z.1 → a i < z.1 ∨ a i = z.1 ∧ b i ≤ z.2) ∧
        ∃ t, G i = (a i, b i) ::ₘ t ∧
          G (i+1) = box (a i) (b i - p (i+1)) ::ₘ box (a i - p i) (p (i+1)) ::ₘ t
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    Run n a b G → ∀ i < n, cut i = (a i, b i) := by
  intro p box Run best gaps cut hrun
  have choice : ∀ i < n, (↑(gaps i) : Multiset (ℚ × ℚ)) = G i →
      best i (gaps i) = some (a i, b i) := by
    intro i hi he
    obtain ⟨hfit, _, hleast, t, hpre, _⟩ := hrun.2 i hi
    apply best_eq i (gaps i) (a i, b i) _ hfit
    · intro w hw
      exact hleast w (he ▸ Multiset.mem_coe.mpr hw)
    · apply Multiset.mem_coe.mp
      rw [he, hpre]
      exact Multiset.mem_cons_self _ _
  have eq : ∀ i ≤ n, (↑(gaps i) : Multiset (ℚ × ℚ)) = G i := by
    intro i
    induction i with
    | zero =>
      intro _
      exact hrun.1.symm
    | succ j ih =>
      intro hj
      have he := ih (by omega)
      have hb := choice j hj he
      obtain ⟨_, _, _, t, hpre, hpost⟩ := hrun.2 j hj
      have herase : (↑(@List.erase _ instBEqOfDecidableEq (gaps j) (a j, b j)) :
          Multiset (ℚ × ℚ)) = t := by
        rw [← Multiset.coe_erase, he, hpre, Multiset.erase_cons_head]
      have hstep : gaps (j+1) = (best j (gaps j)).elim (gaps j) (fun z =>
          box z.1 (z.2 - p (j+1)) :: box (z.1 - p j) (p (j+1)) ::
          @List.erase _ instBEqOfDecidableEq (gaps j) z) := rfl
      rw [hstep, hb, hpost]
      exact congrArg (fun s => box (a j) (b j - p (j+1)) ::ₘ
        box (a j - p j) (p (j+1)) ::ₘ s) herase
  intro i hi
  dsimp only [cut]
  rw [choice i hi (eq i hi.le)]
  rfl

lemma eventually_small (x : ℕ → ℚ) (n : ℕ) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    ∃ k : ℕ, ∀ i < n, 0 < x i → p k ≤ x i := by
  intro p
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨u,hu⟩ := exists_nat_ge (1 / x n)
    refine ⟨max k u, ?_⟩
    intro i hi hx
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact le_trans (price_mono (le_max_left k u)) (hk i hlt hx)
    · have hu' : (u : ℚ) ≤ ↑(max k u) := by exact_mod_cast le_max_right k u
      have hh : 1 / x i ≤ ↑(max k u) + (1 : ℚ) := by linarith
      rw [div_le_iff₀ hx] at hh
      apply (div_le_iff₀ (by positivity : (0 : ℚ) < ↑(max k u)+1)).mpr
      rw [mul_comm]
      exact hh

/-- For each fixed prefix, only finitely many positive widths occur.
Sum the band estimates until all those widths exceed or equal the cutoff. -/
lemma band_bound (n : ℕ) (hn : 0 < n) (x w : ℕ → ℚ) (B : ℚ) (hB : 0 ≤ B)
    (hpos : ∀ i, 0 < x i → 0 ≤ w i) (hzero : ∀ i < n, x i ≤ 0 → w i ≤ 0) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    (∀ j : ℕ, let m := n * 8^j
      (∑ i ∈ Finset.range m, if p (m*8) ≤ x i ∧ x i < p m then w i else 0) ≤
        B * (p m - p (m*8))) →
    (∑ i ∈ Finset.range n, if x i < p n then w i else 0) ≤ B * p n := by
  intro p h
  let F : ℕ → ℚ := fun m => ∑ i ∈ Finset.range n, if x i < p m then w i else 0
  have pass : ∀ j : ℕ, let m := n * 8^j
      F m - F (m*8) ≤ B * (p m - p (m*8)) := by
    intro j m
    have hn' : n ≤ m := Nat.le_mul_of_pos_right _ (by positivity)
    have hmono : p (m*8) ≤ p m := price_mono (by omega)
    let D := fun i => if p (m*8) ≤ x i ∧ x i < p m then w i else 0
    have hd : F m - F (m*8) = ∑ i ∈ Finset.range n, D i := by
      unfold F
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [D]
      rcases lt_or_ge (x i) (p (m*8)) with hlt | hge
      · simp [hlt, hlt.trans_le hmono, hlt.not_ge]
      · simp [hge, hge.not_gt]
    rw [hd]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn') ?_) (h j)
    intro i _ _
    dsimp only [D]
    split
    · next hb => exact hpos i (lt_of_lt_of_le (by dsimp [p]; positivity) hb.1)
    · exact le_rfl
  have bound : ∀ j : ℕ, F n - F (n * 8^j) ≤ B * (p n - p (n * 8^j)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← mul_assoc]
      have hh : F (n * 8^j) - F (n * 8^j * 8) ≤
          B * (p (n * 8^j) - p (n * 8^j * 8)) := pass j
      linarith only [hh,ih]
  obtain ⟨k,hk⟩ := eventually_small x n
  have hk' : k ≤ n * 8^k := by
    have h1 : k < 2^k := Nat.lt_two_pow_self
    have h2 : (2 : ℕ)^k ≤ 8^k := Nat.pow_le_pow_left (by omega) k
    exact le_trans (h1.le.trans h2) (Nat.le_mul_of_pos_left _ hn)
  have hlast : F (n * 8^k) ≤ 0 := by
    refine Finset.sum_nonpos ?_
    intro i hi
    have hi' := Finset.mem_range.mp hi
    split
    · next hx =>
        apply hzero i hi'
        by_contra! hp
        exact hx.not_ge (le_trans (price_mono hk') (hk i hi' hp))
    · exact le_rfl
  have hfin : 0 ≤ p (n * 8^k) := by dsimp [p]; positivity
  change F n ≤ B * p n
  linarith only [bound k,hlast,mul_nonneg hB hfin]

/-- Multiplication by eight preserves the checkpoint family. -/
lemma estimate (n : ℕ) (a b : ℕ → ℚ) (G : ℕ → Multiset (ℚ × ℚ)) (h₁ : H1) (h₂ : H2) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let Run : ℕ → (ℕ → ℚ) → (ℕ → ℚ) → (ℕ → Multiset (ℚ × ℚ)) → Prop :=
      fun n a b G => G 0 = {(1, 1)} ∧ ∀ i < n,
        p i ≤ a i ∧ a i ≤ b i ∧
        (∀ z ∈ G i, p i ≤ z.1 → a i < z.1 ∨ a i = z.1 ∧ b i ≤ z.2) ∧
        ∃ t, G i = (a i, b i) ::ₘ t ∧
          G (i+1) = box (a i) (b i - p (i+1)) ::ₘ box (a i - p i) (p (i+1)) ::ₘ t
    let debt : ℕ → ℕ → ℚ := fun m i =>
      (if b i - p (i+1) < p m then b i * (b i - p (i+1)) else 0) +
      (if a i - p i < p m then (a i - p i) * p (i+1) else 0)
    Run n a b G → (∃ r e : ℕ, 48 ≤ r ∧ r < 96 ∧ 5 ≤ e ∧ n = r * 2^e) →
    (∑ i ∈ Finset.range n, debt n i) ≤ p n / 6 + 3 * p n / 4 := by
  rintro p box Run debt hrun ⟨r,e,hr,hr',he,rfl⟩
  let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
  let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
  let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
  have hc : ∀ i < r * 2^e, cut i = (a i, b i) := canonical _ a b G hrun
  let paid : ℕ → ℚ := fun i =>
    (if (cut i).2 - p (i+1) < p (r * 2^e) then (cut i).2 * ((cut i).2 - p (i+1)) else 0) +
    (if (cut i).1 - p i < p (r * 2^e) then ((cut i).1 - p i) * p (i+1) else 0)
  have heq : (∑ i ∈ Finset.range (r * 2^e), debt (r * 2^e) i) =
      ∑ i ∈ Finset.range (r * 2^e), paid i := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only [paid]
    rw [hc i (Finset.mem_range.mp hi)]
  rw [heq]
  dsimp only [paid]
  rw [Finset.sum_add_distrib]
  have hn : 0 < r * 2^e := Nat.mul_pos (by omega) (by positivity)
  have hm : ∀ j : ℕ, r * 2^e * 8^j = r * 2^(e+3*j) := by
    intro j
    rw [pow_add, pow_mul, ← mul_assoc, show (2 : ℕ)^3 = 8 by decide]
  have hq : ∀ i, 0 < p (i+1) := fun i => (harmonic i).1
  apply add_le_add
  · rw [show p (r * 2^e) / 6 = 1 / 6 * p (r * 2^e) by ring]
    apply band_bound _ hn (fun i => (cut i).2 - p (i+1))
      (fun i => (cut i).2 * ((cut i).2 - p (i+1))) (1/6) (by norm_num)
    · intro i h
      exact mul_nonneg (le_trans (hq i).le (sub_pos.mp h).le) h.le
    · intro i hi h
      rw [hc i hi] at h ⊢
      obtain ⟨ha,hb,_⟩ := hrun.2 i hi
      have hv : p (i+1) ≤ p i := (harmonic i).2.1
      exact mul_nonpos_of_nonneg_of_nonpos ((((hq i).le.trans hv).trans ha).trans hb) h
    · intro j
      rw [hm]
      exact h₁ r (e+3*j) hr hr' (by omega)
  · rw [show 3 * p (r * 2^e) / 4 = 3 / 4 * p (r * 2^e) by ring]
    apply band_bound _ hn (fun i => (cut i).1 - p i)
      (fun i => ((cut i).1 - p i) * p (i+1)) (3/4) (by norm_num)
    · intro i h
      exact mul_nonneg h.le (hq i).le
    · intro i _ h
      exact mul_nonpos_of_nonpos_of_nonneg h (hq i).le
    · intro j
      rw [hm]
      exact h₂ r (e+3*j) hr hr' (by omega)

lemma bound_long (n : ℕ) (a b : ℕ → ℚ) (G : ℕ → Multiset (ℚ × ℚ)) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let Run : ℕ → (ℕ → ℚ) → (ℕ → ℚ) → (ℕ → Multiset (ℚ × ℚ)) → Prop :=
      fun n a b G => G 0 = {(1, 1)} ∧ ∀ i < n,
        p i ≤ a i ∧ a i ≤ b i ∧
        (∀ z ∈ G i, p i ≤ z.1 → a i < z.1 ∨ a i = z.1 ∧ b i ≤ z.2) ∧
        ∃ t, G i = (a i, b i) ::ₘ t ∧
          G (i+1) = box (a i) (b i - p (i+1)) ::ₘ box (a i - p i) (p (i+1)) ::ₘ t
    let main : ℕ → ℚ := fun i => if b i - p (i+1) < p n then a i * (b i - p (i+1)) else 0
    let long : ℕ → ℚ := fun i => if b i - p (i+1) < p n then b i * (b i - p (i+1)) else 0
    Run n a b G →
    (∑ i ∈ Finset.range n, main i) ≤ (∑ i ∈ Finset.range n, long i) := by
  intro p box Run main long hrun
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨hfit, hle, _, _⟩ := hrun.2 i (Finset.mem_range.mp hi)
  have hv : p (i+1) ≤ p i := (harmonic i).2.1
  have hn := sub_nonneg.mpr (hv.trans (hfit.trans hle))
  dsimp only [main, long]
  split
  · exact mul_le_mul_of_nonneg_right hle hn
  · exact le_rfl

lemma continue_run (n : ℕ) (a b : ℕ → ℚ) (G : ℕ → Multiset (ℚ × ℚ)) (h₁ : H1) (h₂ : H2) (hn : 1536 ≤ n) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let Run : ℕ → (ℕ → ℚ) → (ℕ → ℚ) → (ℕ → Multiset (ℚ × ℚ)) → Prop :=
      fun n a b G => G 0 = {(1, 1)} ∧ ∀ i < n,
        p i ≤ a i ∧ a i ≤ b i ∧
        (∀ z ∈ G i, p i ≤ z.1 → a i < z.1 ∨ a i = z.1 ∧ b i ≤ z.2) ∧
        ∃ t, G i = (a i, b i) ::ₘ t ∧
          G (i+1) = box (a i) (b i - p (i+1)) ::ₘ box (a i - p i) (p (i+1)) ::ₘ t
    Run n a b G → ∃ a' b' G', Run (n+1) a' b' G' := by
  intro p box Run hrun
  apply next_run n a b G hrun
  apply ready n a b G hrun
  let debt : ℕ → ℕ → ℚ := fun m i =>
      (if b i - p (i+1) < p m then b i * (b i - p (i+1)) else 0) +
      (if a i - p i < p m then (a i - p i) * p (i+1) else 0)
  obtain ⟨m,hm,hmn,hgap,hscale⟩ := checkpoint n hn
  have hpre : Run m a b G := ⟨hrun.1, fun i hi => hrun.2 i (hi.trans_le hmn)⟩
  have hsum : (∑ i ∈ Finset.range m, debt m i) ≤ p m / 6 + 3 * p m / 4 :=
    estimate m a b G h₁ h₂ hpre hscale
  have htr : (∑ i ∈ Finset.range n, debt n i) ≤
      (∑ i ∈ Finset.range m, debt m i) + ((n-m : ℕ) : ℚ) * (3 * p m^2) :=
    transfer n a b G m hmn hrun
  refine lt_of_le_of_lt ?_ (lt_of_le_of_lt (htr.trans (add_le_add_left hsum _))
    (checkpoint_margin m n hmn hgap))
  dsimp only [debt]
  rw [Finset.sum_add_distrib]
  exact add_le_add_left (bound_long n a b G hrun) _

/-- Extend the verified seed one cut at a time. -/
lemma long_runs (h₁ : H1) (h₂ : H2) (k : ℕ) (hk : 1536 ≤ k) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let Run : ℕ → (ℕ → ℚ) → (ℕ → ℚ) → (ℕ → Multiset (ℚ × ℚ)) → Prop :=
      fun n a b G => G 0 = {(1, 1)} ∧ ∀ i < n,
        p i ≤ a i ∧ a i ≤ b i ∧
        (∀ z ∈ G i, p i ≤ z.1 → a i < z.1 ∨ a i = z.1 ∧ b i ≤ z.2) ∧
        ∃ t, G i = (a i, b i) ::ₘ t ∧
          G (i+1) = box (a i) (b i - p (i+1)) ::ₘ box (a i - p i) (p (i+1)) ::ₘ t
    ∃ a b G, Run k a b G := by
  intro p box Run
  induction k, hk using Nat.le_induction with
  | base => exact seed
  | succ j hj ih =>
    obtain ⟨a,b,G,hr⟩ := ih
    exact continue_run j a b G h₁ h₂ hj hr

theorem main : H1 → H2 → OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R2.H1 := by
  intro h₁ h₂ k _
  have hs : (1 : ℝ) ≤ 1 + 1 / (k : ℝ) := le_add_of_nonneg_right (by positivity)
  rcases le_total k 1536 with hk | hk
  · exact pack_small k hk _ hs
  · obtain ⟨a,b,G,hr⟩ := long_runs h₁ h₂ k hk
    exact pack_prefix k a b G _ hs hr

end OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R2_H1_R1
