import OMAReductions.R_mo_487157_R2
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset

-- Reduction mo-487157.R2.H1.R1 of step mo-487157.R2.H1
-- Credit: @winsid96
-- Source: https://mathoverflow.net/questions/487157

/-!
A tile meets a board side in a single interval, possibly empty.
If it meets two adjacent sides it contains their common corner.
To see this, follow a walk in the tile between two contacts. A signed
horizontal ray count is one at a cell in the gap and stays one on
the whole tile containing that cell. It vanishes outside the first
tile's box and on its top and right extremes. The resulting strict
loss of span in both coordinates contradicts congruence.

If every tile touches the boundary and none spans opposite sides,
the four side counts sum to p+4. Four different corner owners each
contribute twice. At odd p exactly one opposite pair has matching
parity. The two remaining cases distinguish its common parity.

The ray method is related to the crossing argument in the other
branch of this problem. Here the walk need not span the board.
-/

namespace OMA.R_mo_487157_R2_H1_R1

open OMA.S_mo_487157 Finset
section

/-- Signed intersections of a walk with the horizontal ray starting just
above a cell. Moving the ray across a cell outside the walk changes the
count only by the contributions of the two endpoints. -/
theorem ray_count {S : Finset Cell} {a b : Cell}
    (hp : Relation.ReflTransGen (fun u v : Cell =>
      u ∈ S ∧ v ∈ S ∧ |u.1 - v.1| + |u.2 - v.2| = 1) a b) :
    ∃ F : ℤ → ℤ → ℤ,
      (∀ x y, (∀ z ∈ S, z.1 ≤ x) → F x y = 0) ∧
      (∀ x y, (∀ z ∈ S, z.2 ≤ y) → F x y = 0) ∧
      (∀ x y, (∀ z ∈ S, y < z.2) → F x y = 0) ∧
      (∀ x y, (∀ z ∈ S, x < z.1) →
        F x y = (if y < b.2 then 1 else 0) - (if y < a.2 then 1 else 0)) ∧
      (∀ x y, (x,y) ∉ S → F (x-1) y = F x y) ∧
      (∀ x y, (x,y) ∉ S → F x (y-1) - F x y =
        (if x < b.1 ∧ y = b.2 then 1 else 0) -
        (if x < a.1 ∧ y = a.2 then 1 else 0)) := by
  induction hp with
  | refl => exact ⟨fun _ _ => 0, by simp⟩
  | @tail u v _ h ih =>
    obtain ⟨hu, hv, hdist⟩ := h
    simp only [abs_eq_max_neg] at hdist
    obtain ⟨F, fr, ft, fb, fl, fx, fy⟩ := ih
    let G := fun x y : ℤ => if x < u.1 then
      (if y < v.2 then (1 : ℤ) else 0) - (if y < u.2 then 1 else 0) else 0
    refine ⟨fun x y => F x y + G x y, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals dsimp only
    · intro x y hm
      simp [fr x y hm, G, not_lt.mpr (hm u hu)]
    · intro x y hm
      simp [ft x y hm, G, not_lt.mpr (hm u hu), not_lt.mpr (hm v hv)]
    · intro x y hm
      simp [fb x y hm, G, hm u hu, hm v hv]
    · intro x y hm
      rw [fl x y hm]
      simp only [G, if_pos (hm u hu)]
      omega
    · intro x y hn
      have hnu : (x,y) ≠ u := fun he => hn (he.symm ▸ hu)
      have hnv : (x,y) ≠ v := fun he => hn (he.symm ▸ hv)
      simp only [Ne, Prod.ext_iff] at hnu hnv
      rw [fx x y hn]
      congr 1
      unfold G
      split_ifs <;> omega
    · intro x y hn
      have hnv : (x,y) ≠ v := fun he => hn (he.symm ▸ hv)
      have hnu : (x,y) ≠ u := fun he => hn (he.symm ▸ hu)
      simp only [Ne, Prod.ext_iff] at hnu hnv
      have step : G x (y-1) - G x y =
          (if x < v.1 ∧ y = v.2 then 1 else 0) -
          (if x < u.1 ∧ y = u.2 then 1 else 0) := by
        unfold G
        split_ifs <;> omega
      have hy := fy x y hn
      omega

end

section

/-- Between two bottom contacts, or between the corner and a bottom
contact if S also meets the left edge, a second piece must lose at least
one unit of span in both coordinates. -/
theorem trapped {S T : Finset Cell}
    (hs : SideConnected S) (ht : SideConnected T) (hd : Disjoint S T)
    (bs : ∀ z ∈ S, 0 ≤ z.2) (bt : ∀ z ∈ T, 0 ≤ z.1 ∧ 0 ≤ z.2)
    {a b c : Cell} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ T)
    (ha0 : a.2 = 0) (hb0 : b.2 = 0 ∨ b.1 = 0) (hc0 : c.2 = 0)
    (hbc : b.1 ≤ c.1) (hca : c.1 < a.1) :
    ∀ z ∈ T, (∃ u ∈ S, u.1 ≤ z.1) ∧ (∃ u ∈ S, z.1 < u.1) ∧
      (∃ u ∈ S, u.2 ≤ z.2) ∧ (∃ u ∈ S, z.2 < u.2) := by
  obtain ⟨F, fr, ft, fb, fl, fx, fy⟩ := ray_count (hs.2 a ha b hb)
  have out (z : Cell) (hz : z ∈ T) : (z.1,z.2) ∉ S :=
    fun h => Finset.disjoint_left.mp hd h hz
  have left (z : Cell) (hz : z ∈ T) : F (z.1-1) z.2 = F z.1 z.2 :=
    fx _ _ (out z hz)
  have down (z : Cell) (hz : z ∈ T) (hy : 0 < z.2) : F z.1 (z.2-1) = F z.1 z.2 := by
    have hh := fy _ _ (out z hz)
    have := bt z hz
    split_ifs at hh <;> omega
  have start : F c.1 c.2 = 1 := by
    have hh := fy _ _ (out c hc)
    rw [fb _ _ (fun z hz => by have := bs z hz; omega)] at hh
    split_ifs at hh <;> omega
  have one (z : Cell) (hz : z ∈ T) : F z.1 z.2 = 1 := by
    have walk := ht.2 c hc z hz
    clear hz
    induction walk with
    | refl => exact start
    | @tail u v _ edge ih =>
      obtain ⟨hu, hv, hdist⟩ := edge
      simp only [abs_eq_max_neg] at hdist
      rcases (show (u.1 = v.1-1 ∧ u.2 = v.2) ∨ (v.1 = u.1-1 ∧ v.2 = u.2) ∨
          (u.1 = v.1 ∧ u.2 = v.2-1) ∨ (v.1 = u.1 ∧ v.2 = u.2-1) by omega) with
        ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
      · rwa [h1, h2, left v hv] at ih
      · rw [h1, h2, left u hu, ih]
      · have := bt u hu
        rwa [h1, h2, down v hv (by omega)] at ih
      · have := bt v hv
        rw [h1, h2, down u hu (by omega), ih]
  intro z hz
  have hz1 := one z hz
  have hz0 := bt z hz
  refine ⟨?_, ?_, ⟨a, ha, by omega⟩, ?_⟩
  · by_contra! h
    have hb' := h b hb
    rw [fl _ _ h] at hz1
    split_ifs at hz1 <;> omega
  · by_contra! h
    rw [fr _ _ h] at hz1
    omega
  · by_contra! h
    rw [ft _ _ h] at hz1
    omega

end

section

/-- A copy of the same tile realizes every original sup distance. -/
theorem realize_distance {S T : Finset Cell} (h : Congruent S T)
    (u : Cell) (hu : u ∈ S) (v : Cell) (hv : v ∈ S) :
    ∃ x ∈ T, ∃ y ∈ T, max |u.1 - v.1| |u.2 - v.2| = max |x.1 - y.1| |x.2 - y.2| := by
  obtain ⟨w, sx, sy, sw, hx, hy, hh⟩ := h
  let f := fun z : Cell =>
    let c := if sw then (z.2,z.1) else z
    (w.1 + sx * c.1, w.2 + sy * c.2)
  have hf (z : Cell) (hz : z ∈ S) : f z ∈ T := (hh _).mpr ⟨z, hz, rfl⟩
  refine ⟨f u, hf u hu, f v, hf v hv, ?_⟩
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> cases sw <;>
    simp only [f, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul, abs_eq_max_neg] <;> omega

/-- Strict loss of both spans is incompatible with realizing the
original distances. Use a pair of farthest cells of S. -/
theorem span_contradiction {S T : Finset Cell} (hs : S.Nonempty)
    (he : ∀ u ∈ S, ∀ v ∈ S,
      ∃ x ∈ T, ∃ y ∈ T, max |u.1 - v.1| |u.2 - v.2| = max |x.1 - y.1| |x.2 - y.2|)
    (h : ∀ z ∈ T, (∃ u ∈ S, u.1 ≤ z.1) ∧ (∃ u ∈ S, z.1 < u.1) ∧
      (∃ u ∈ S, u.2 ≤ z.2) ∧ (∃ u ∈ S, z.2 < u.2)) : False := by
  obtain ⟨⟨u,v⟩, huv, hall⟩ := exists_max_image (S ×ˢ S)
    (fun r => max |r.1.1 - r.2.1| |r.1.2 - r.2.2|) (hs.product hs)
  obtain ⟨hu, hv⟩ := mem_product.mp huv
  obtain ⟨x, hx, y, hy, heq⟩ := he u hu v hv
  have bound (a : Cell) (ha : a ∈ T) (b : Cell) (hb : b ∈ T) :
      a.1 - b.1 < max |u.1 - v.1| |u.2 - v.2| ∧
      a.2 - b.2 < max |u.1 - v.1| |u.2 - v.2| := by
    obtain ⟨i, hi, hi'⟩ := (h a ha).2.1
    obtain ⟨j, hj, hj'⟩ := (h b hb).1
    obtain ⟨k, hk, hk'⟩ := (h a ha).2.2.2
    obtain ⟨l, hl, hl'⟩ := (h b hb).2.2.1
    have h₁ := hall (i,j) (mem_product.mpr ⟨hi,hj⟩)
    have h₂ := hall (k,l) (mem_product.mpr ⟨hk,hl⟩)
    simp only [abs_eq_max_neg] at h₁ h₂ ⊢
    omega
  have h₁ := bound x hx y hy
  have h₂ := bound y hy x hx
  simp only [abs_eq_max_neg] at h₁ h₂ heq
  omega

end

section

theorem move_connected (f : Cell → Cell)
    (hf : ∀ u v : Cell, |u.1 - v.1| + |u.2 - v.2| = 1 →
      |(f u).1 - (f v).1| + |(f u).2 - (f v).2| = 1)
    {S : Finset Cell} (hs : SideConnected S) : SideConnected (S.image f) := by
  refine ⟨hs.1.image f, ?_⟩
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  have hw := hs.2 a ha b hb
  clear hb hy
  induction hw with
  | refl => exact .refl
  | @tail u v _ h ih =>
    exact ih.tail ⟨mem_image_of_mem f h.1, mem_image_of_mem f h.2.1, hf u v h.2.2⟩

/-- Reorient the board so the side in question is at height zero.
The other contact may be on that side or on the left edge. -/
theorem no_gap {p : ℕ} {t : Fin p → Finset Cell}
    (hc : ∀ i, SideConnected (t i))
    (hg : ∀ i j, Congruent (t i) (t j))
    (hd : ∀ i j, i ≠ j → Disjoint (t i) (t j))
    (f : Cell → Cell) (hinj : Function.Injective f)
    (hadj : ∀ u v : Cell, |u.1 - v.1| + |u.2 - v.2| = 1 →
      |(f u).1 - (f v).1| + |(f u).2 - (f v).2| = 1)
    (hdist : ∀ u v : Cell, max |(f u).1 - (f v).1| |(f u).2 - (f v).2| =
      max |u.1 - v.1| |u.2 - v.2|)
    (hn : ∀ i, ∀ z ∈ t i, 0 ≤ (f z).1 ∧ 0 ≤ (f z).2)
    {i j : Fin p} {a b c : Cell} (ha : a ∈ t i) (hb : b ∈ t i) (hz : c ∈ t j)
    (ha0 : (f a).2 = 0) (hb0 : (f b).2 = 0 ∨ (f b).1 = 0)
    (hz0 : (f c).2 = 0) (hbc : (f b).1 ≤ (f c).1) (hca : (f c).1 ≤ (f a).1) :
    c ∈ t i := by
  rcases hca.eq_or_lt with he|hl
  · have h : c = a := hinj (Prod.ext he (hz0.trans ha0.symm))
    rwa [h]
  by_cases h : i = j
  · exact h.symm ▸ hz
  have bound (l : Fin p) (z : Cell) (h : z ∈ (t l).image f) : 0 ≤ z.1 ∧ 0 ≤ z.2 := by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp h
    exact hn l u hu
  have hi := move_connected f hadj (hc i)
  have hj := move_connected f hadj (hc j)
  have ht := trapped hi hj ((disjoint_image hinj).mpr (hd i j h))
    (fun z h => (bound i z h).2) (bound j)
    (mem_image_of_mem f ha) (mem_image_of_mem f hb) (mem_image_of_mem f hz)
    ha0 hb0 hz0 hbc hl
  exfalso
  refine span_contradiction hi.1 ?_ ht
  intro u hu v hv
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
  obtain ⟨w, hw, z, hz', he⟩ := realize_distance (hg i j) x hx y hy
  exact ⟨f w, mem_image_of_mem f hw, f z, mem_image_of_mem f hz',
    (hdist x y).trans (he.trans (hdist w z).symm)⟩

end

section

/-- D measures distance from the chosen side. The first option for b
gives an interval along that side. The second fills the interval all
the way to the corner whenever the tile meets the adjacent side. -/
theorem side_intervals {p : ℕ} {t : Fin p → Finset Cell}
    (ht : (p.Prime ∧ (∀ i, (t i).card = p ∧ SideConnected (t i)) ∧
    (∀ i j, Congruent (t i) (t j)) ∧
    (∀ i j, i ≠ j → Disjoint (t i) (t j)) ∧
    (∀ z : Cell, (∃ i, z ∈ t i) ↔
      0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ)))) :
    let D := fun (v h : Bool) (z : Cell) =>
      let u := if v then z.2 else z.1
      if h then (p : ℤ) - 1 - u else u
    ∀ (v h k : Bool) (i : Fin p) (a : Cell), a ∈ t i → ∀ b ∈ t i,
      D v h a = 0 → (D v h b = 0 ∨ D (!v) k b = 0) →
      ∀ c : Cell, 0 ≤ c.1 → c.1 < (p : ℤ) → 0 ≤ c.2 → c.2 < (p : ℤ) →
        D v h c = 0 → D (!v) k b ≤ D (!v) k c → D (!v) k c ≤ D (!v) k a → c ∈ t i := by
  intro D v h k i a ha b hb ha0 hb0 c cx cx' cy cy' hc0 hbc hca
  obtain ⟨j, hj⟩ := (ht.2.2.2.2 c).mpr ⟨cx, cx', cy, cy'⟩
  let f := fun z : Cell => (D (!v) k z, D v h z)
  have inj : Function.Injective f := by
    intro x y he
    cases v <;> cases h <;> cases k <;> simp [f, D, Prod.ext_iff] at he ⊢ <;> omega
  have adj (x y : Cell) (he : |x.1 - y.1| + |x.2 - y.2| = 1) :
      |(f x).1 - (f y).1| + |(f x).2 - (f y).2| = 1 := by
    cases v <;> cases h <;> cases k <;>
      simpa [f, D, sub_sub_sub_cancel_left, abs_sub_comm, add_comm] using he
  have dist (x y : Cell) : max |(f x).1 - (f y).1| |(f x).2 - (f y).2| =
      max |x.1 - y.1| |x.2 - y.2| := by
    cases v <;> cases h <;> cases k <;>
      simp [f, D, sub_sub_sub_cancel_left, abs_sub_comm, max_comm]
  have nonneg (l : Fin p) (z : Cell) (hz : z ∈ t l) : 0 ≤ (f z).1 ∧ 0 ≤ (f z).2 := by
    have := (ht.2.2.2.2 z).mp ⟨l, hz⟩
    cases v <;> cases h <;> cases k <;> simp [f, D] <;> omega
  exact no_gap (fun l => (ht.2.1 l).2) ht.2.2.1 ht.2.2.2.1 f inj adj dist nonneg
    ha hb hj ha0 hb0 hc0 hbc hca

end

section

/-- Meeting two adjacent sides forces ownership of their common
corner. A gap on either side would confine its owner to a smaller box. -/
theorem owns_corner {p : ℕ} {t : Fin p → Finset Cell} (hp : 5 ≤ p)
    (ht : (p.Prime ∧ (∀ i, (t i).card = p ∧ SideConnected (t i)) ∧
    (∀ i j, Congruent (t i) (t j)) ∧
    (∀ i j, i ≠ j → Disjoint (t i) (t j)) ∧
    (∀ z : Cell, (∃ i, z ∈ t i) ↔
      0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ)))) :
    let side := fun b : Bool => if b then (p : ℤ) - 1 else 0
    ∀ (i : Fin p) (h k : Bool) (a : Cell), a ∈ t i → ∀ b ∈ t i,
      a.1 = side h → b.2 = side k → (side h, side k) ∈ t i := by
  intro side i h k a ha b hb had hbd
  have hside (v : Bool) : 0 ≤ side v ∧ side v < (p : ℤ) := by
    cases v <;> simp [side] <;> omega
  have hbound := (ht.2.2.2.2 b).mp ⟨i, hb⟩
  have gap := side_intervals ht true k h i b hb a ha
  refine gap ?_ (Or.inr ?_) (side h, side k) (hside h).1 (hside h).2
    (hside k).1 (hside k).2 ?_ ?_ ?_
  all_goals cases h <;> cases k <;> simp [side] at had hbd ⊢ <;> omega

end

section

open scoped Classical

/-- There are p + 4 incidences between pieces and board sides.
The four extra incidences come from four distinct corner owners. -/
theorem contacts {p : ℕ} {t : Fin p → Finset Cell} (hp : 5 ≤ p)
    (ht : (p.Prime ∧ (∀ i, (t i).card = p ∧ SideConnected (t i)) ∧
    (∀ i j, Congruent (t i) (t j)) ∧
    (∀ i j, i ≠ j → Disjoint (t i) (t j)) ∧
    (∀ z : Cell, (∃ i, z ∈ t i) ↔
      0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ))))
    (hs : (∀ i (v : Bool) (x : Cell), x ∈ t i → ∀ y ∈ t i,
      (if v then x.2 else x.1) = 0 → (if v then y.2 else y.1) ≠ (p : ℤ) - 1))
    (hb : (∀ i, ¬ (∀ z ∈ t i, 0 < z.1 ∧ z.1 < (p : ℤ) - 1 ∧ 0 < z.2 ∧ z.2 < (p : ℤ) - 1))) :
    let side := fun b : Bool => if b then (p : ℤ) - 1 else 0
    let L := fun (v h : Bool) => (univ : Finset (Fin p)).filter fun i =>
      ∃ z ∈ t i, (if v then z.2 else z.1) = side h
    (L false false).card + (L false true).card +
      ((L true false).card + (L true true).card) = p + 4 := by
  intro side L
  have mem (i : Fin p) (v h : Bool) :
      i ∈ L v h ↔ ∃ z ∈ t i, (if v then z.2 else z.1) = side h := by
    simp [L]
  have sep (v : Bool) : Disjoint (L v false) (L v true) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨a, ha, h0⟩ := (mem i v false).mp hi
    obtain ⟨b, hbb, h1⟩ := (mem i v true).mp hj
    exact hs i v a ha b hbb h0 h1
  let X := L false false ∪ L false true
  let Y := L true false ∪ L true true
  have cover : X ∪ Y = univ := by
    refine eq_univ_of_forall fun i => ?_
    by_contra h
    apply hb i
    intro z hz
    have hz' := (ht.2.2.2.2 z).mp ⟨i, hz⟩
    have h1 : z.1 ≠ 0 := fun he => h (mem_union.mpr (Or.inl
      (mem_union.mpr (Or.inl ((mem i false false).mpr ⟨z, hz, he⟩)))))
    have h2 : z.1 ≠ (p : ℤ) - 1 := fun he => h (mem_union.mpr (Or.inl
      (mem_union.mpr (Or.inr ((mem i false true).mpr ⟨z, hz, he⟩)))))
    have h3 : z.2 ≠ 0 := fun he => h (mem_union.mpr (Or.inr
      (mem_union.mpr (Or.inl ((mem i true false).mpr ⟨z, hz, he⟩)))))
    have h4 : z.2 ≠ (p : ℤ) - 1 := fun he => h (mem_union.mpr (Or.inr
      (mem_union.mpr (Or.inr ((mem i true true).mpr ⟨z, hz, he⟩)))))
    omega
  let corner := fun w : Bool × Bool => (side w.1, side w.2)
  have own (w : Bool × Bool) : ∃ i, corner w ∈ t i := by
    apply (ht.2.2.2.2 _).mpr
    obtain ⟨h,k⟩ := w
    cases h <;> cases k <;> simp [corner, side] <;> omega
  choose owner ho using own
  have row (w : Bool × Bool) : owner w ∈ L false w.1 :=
    (mem _ _ _).mpr ⟨_, ho w, rfl⟩
  have col (w : Bool × Bool) : owner w ∈ L true w.2 :=
    (mem _ _ _).mpr ⟨_, ho w, rfl⟩
  have unique (v : Bool) (i : Fin p) (h k : Bool) (ha : i ∈ L v h) (hb' : i ∈ L v k) :
      h = k := by
    cases h <;> cases k
    · rfl
    · exact (disjoint_left.mp (sep v) ha hb').elim
    · exact (disjoint_left.mp (sep v) hb' ha).elim
    · rfl
  have hinj : Function.Injective owner := by
    intro u v he
    exact Prod.ext (unique false _ _ _ (row u) (he.symm ▸ row v))
      (unique true _ _ _ (col u) (he.symm ▸ col v))
  have both : X ∩ Y = univ.image owner := by
    ext i
    constructor
    · intro hi
      obtain ⟨hx, hy⟩ := mem_inter.mp hi
      have m (v : Bool) (h : i ∈ L v false ∪ L v true) : ∃ k, i ∈ L v k := by
        rcases mem_union.mp h with h|h
        · exact ⟨false, h⟩
        · exact ⟨true, h⟩
      obtain ⟨r, hr⟩ := m false hx
      obtain ⟨s, hss⟩ := m true hy
      obtain ⟨a, ha, hea⟩ := (mem _ _ _).mp hr
      obtain ⟨b, hbb, heb⟩ := (mem _ _ _).mp hss
      have hown : corner (r,s) ∈ t i := owns_corner hp ht i r s a ha b hbb hea heb
      refine mem_image.mpr ⟨(r,s), mem_univ _, ?_⟩
      by_contra hne
      exact disjoint_left.mp (ht.2.2.2.1 _ _ hne) (ho (r,s)) hown
    · intro hi
      obtain ⟨w, _, rfl⟩ := mem_image.mp hi
      have add (v h : Bool) (hm : owner w ∈ L v h) :
          owner w ∈ L v false ∪ L v true := by
        cases h
        · exact mem_union.mpr (Or.inl hm)
        · exact mem_union.mpr (Or.inr hm)
      exact mem_inter.mpr ⟨add _ _ (row w), add _ _ (col w)⟩
  have h := card_union_add_card_inter X Y
  rw [cover, both, card_image_of_injective _ hinj, card_univ, card_univ] at h
  rw [← card_union_of_disjoint (sep false), ← card_union_of_disjoint (sep true)]
  simpa using h.symm

end

section

open scoped Classical

/-- Count the positive lengths on one fixed side using the owner of
each of its p cells. -/
theorem side_lengths {p : ℕ} {t : Fin p → Finset Cell} (hp : 5 ≤ p)
    (ht : (p.Prime ∧ (∀ i, (t i).card = p ∧ SideConnected (t i)) ∧
    (∀ i j, Congruent (t i) (t j)) ∧
    (∀ i j, i ≠ j → Disjoint (t i) (t j)) ∧
    (∀ z : Cell, (∃ i, z ∈ t i) ↔
      0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ)))) :
    let side := fun b : Bool => if b then (p : ℤ) - 1 else 0
    let L := fun (v h : Bool) => (univ : Finset (Fin p)).filter fun i =>
      ∃ z ∈ t i, (if v then z.2 else z.1) = side h
    let len := fun (v h : Bool) (i : Fin p) =>
      ((univ : Finset (Fin p)).filter fun u =>
        (if v then ((u.val : ℤ), side h) else (side h, (u.val : ℤ))) ∈ t i).card
    ∀ v h : Bool, (∑ i ∈ L v h, len v h i) = p ∧ ∀ i ∈ L v h, 0 < len v h i := by
  intro side L len v h
  let cell := fun u : Fin p =>
    if v then ((u.val : ℤ), side h) else (side h, (u.val : ℤ))
  have own (u : Fin p) : ∃ i, cell u ∈ t i := by
    apply (ht.2.2.2.2 _).mpr
    have := u.isLt
    cases v <;> cases h <;> simp [cell, side] <;> omega
  choose f hf using own
  have iff_mem (u : Fin p) (i : Fin p) : cell u ∈ t i ↔ f u = i := by
    constructor
    · intro hu
      by_contra hn
      exact disjoint_left.mp (ht.2.2.2.1 _ _ hn) (hf u) hu
    · rintro rfl
      exact hf u
  constructor
  · have cover : ((univ : Finset (Fin p)) : Set (Fin p)).MapsTo f (L v h) := by
      intro u _
      exact mem_filter.mpr ⟨mem_univ _, cell u, hf u, by cases v <;> rfl⟩
    have he := card_eq_sum_card_fiberwise (s := univ) (t := L v h) (f := f) cover
    rw [card_univ, Fintype.card_fin] at he
    change (∑ i ∈ L v h, (univ.filter fun u => cell u ∈ t i).card) = p
    simp only [iff_mem]
    exact he.symm
  · intro i hi
    obtain ⟨z, hz, hs⟩ := (mem_filter.mp hi).2
    obtain ⟨x,y⟩ := z
    obtain ⟨hx, hx', hy, hy'⟩ := (ht.2.2.2.2 (x,y)).mp ⟨i, hz⟩
    apply card_pos.mpr
    cases v
    · refine ⟨⟨y.toNat, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      change x = side h at hs
      simpa [← hs, Int.toNat_of_nonneg hy] using hz
    · refine ⟨⟨x.toNat, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      change y = side h at hs
      simpa [← hs, Int.toNat_of_nonneg hx] using hz

end

section

/-- A short interval always occurs, a long one occurs from side
seven on, and the positive contact lengths cannot all be odd. -/
theorem length_bounds {p : ℕ} (hp : 5 ≤ p) (hprime : p.Prime)
    (L : Bool → Bool → Finset (Fin p)) (len : Bool → Bool → Fin p → ℕ)
    (hs : ∀ v h : Bool, (∑ i ∈ L v h, len v h i) = p ∧ ∀ i ∈ L v h, 0 < len v h i)
    (hc : (L false false).card + (L false true).card +
      ((L true false).card + (L true true).card) = p + 4) :
    (∃ v h i, i ∈ L v h ∧ len v h i ≤ 3) ∧
    (7 ≤ p → ∃ v h i, i ∈ L v h ∧ 4 ≤ len v h i) ∧
    (∃ v h i, i ∈ L v h ∧ len v h i % 2 = 0) := by
  obtain ⟨m, hm⟩ := hprime.odd_of_ne_two (by omega)
  refine ⟨?_, ?_, ?_⟩
  · by_contra! hn
    have lo (v h : Bool) : (L v h).card * 4 ≤ p := by
      calc
        _ = ∑ _i ∈ L v h, (4 : ℕ) := by simp
        _ ≤ ∑ i ∈ L v h, len v h i := sum_le_sum (fun i hi => hn v h i hi)
        _ = p := (hs v h).1
    have := lo false false
    have h1 := lo false true
    have h2 := lo true false
    have h3 := lo true true
    omega
  · intro h7
    by_contra! hn
    have hi (v h : Bool) : p ≤ (L v h).card * 3 := by
      calc
        p = ∑ i ∈ L v h, len v h i := (hs v h).1.symm
        _ ≤ ∑ _i ∈ L v h, (3 : ℕ) := sum_le_sum fun i hmem => Nat.le_of_lt_succ (hn v h i hmem)
        _ = _ := by simp
    have h0 := hi false false
    have h1 := hi false true
    have h2 := hi true false
    have h3 := hi true true
    have h9 : p ≠ 9 := by intro h; rw [h] at hprime; exact (by decide : ¬ Nat.Prime 9) hprime
    by_cases h : p = 7
    · subst h
      omega
    by_cases h' : p = 11
    · subst h'
      omega
    omega
  · by_contra! hn
    have odd (v h : Bool) : p % 2 = (L v h).card % 2 := by
      have he : (∑ i ∈ L v h, len v h i) ≡ (∑ _i ∈ L v h, (1 : ℕ)) [MOD 2] :=
        Nat.ModEq.sum fun i hi => by
          have := hn v h i hi
          show len v h i % 2 = 1 % 2
          omega
      rw [(hs v h).1, sum_const, smul_eq_mul, mul_one] at he
      exact he
    have h0 := odd false false
    have h1 := odd false true
    have h2 := odd true false
    have h3 := odd true true
    omega

end

open scoped Classical

/-- One opposite pair has two even side counts. -/
def H1 : Prop :=
  ∀ (p : ℕ) (t : Fin p → Finset Cell), 5 ≤ p →
    (p.Prime ∧ (∀ i, (t i).card = p ∧ SideConnected (t i)) ∧
    (∀ i j, Congruent (t i) (t j)) ∧
    (∀ i j, i ≠ j → Disjoint (t i) (t j)) ∧
    (∀ z : Cell, (∃ i, z ∈ t i) ↔
      0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ))) →
    (∀ i (v : Bool) (x : Cell), x ∈ t i → ∀ y ∈ t i,
      (if v then x.2 else x.1) = 0 → (if v then y.2 else y.1) ≠ (p : ℤ) - 1) →
    (∀ i, ¬ (∀ z ∈ t i, 0 < z.1 ∧ z.1 < (p : ℤ) - 1 ∧ 0 < z.2 ∧ z.2 < (p : ℤ) - 1)) →
    let D := fun (v h : Bool) (z : Cell) =>
      let u := if v then z.2 else z.1
      if h then (p : ℤ) - 1 - u else u
    let side := fun b : Bool => if b then (p : ℤ) - 1 else 0
    let L := fun (v h : Bool) => (univ : Finset (Fin p)).filter fun i =>
      ∃ z ∈ t i, (if v then z.2 else z.1) = side h
    let len := fun (v h : Bool) (i : Fin p) =>
      ((univ : Finset (Fin p)).filter fun u =>
        (if v then ((u.val : ℤ), side h) else (side h, (u.val : ℤ))) ∈ t i).card
    (∀ (v h k : Bool) (i : Fin p) (a : Cell), a ∈ t i → ∀ b ∈ t i,
      D v h a = 0 → (D v h b = 0 ∨ D (!v) k b = 0) →
      ∀ c : Cell, 0 ≤ c.1 → c.1 < (p : ℤ) → 0 ≤ c.2 → c.2 < (p : ℤ) →
        D v h c = 0 → D (!v) k b ≤ D (!v) k c → D (!v) k c ≤ D (!v) k a → c ∈ t i) →
    (L false false).card + (L false true).card +
      ((L true false).card + (L true true).card) = p + 4 →
    ((∃ v h i, i ∈ L v h ∧ len v h i ≤ 3) ∧
    (7 ≤ p → ∃ v h i, i ∈ L v h ∧ 4 ≤ len v h i) ∧
    (∃ v h i, i ∈ L v h ∧ len v h i % 2 = 0)) →
    (∃ v : Bool, (L v false).card % 2 = 0 ∧ (L v true).card % 2 = 0 ∧
      (L (!v) false).card % 2 ≠ (L (!v) true).card % 2) →
    ∀ i, Straight (t i)

/-- One opposite pair has two odd side counts. -/
def H2 : Prop :=
  ∀ (p : ℕ) (t : Fin p → Finset Cell), 5 ≤ p →
    (p.Prime ∧ (∀ i, (t i).card = p ∧ SideConnected (t i)) ∧
    (∀ i j, Congruent (t i) (t j)) ∧
    (∀ i j, i ≠ j → Disjoint (t i) (t j)) ∧
    (∀ z : Cell, (∃ i, z ∈ t i) ↔
      0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ))) →
    (∀ i (v : Bool) (x : Cell), x ∈ t i → ∀ y ∈ t i,
      (if v then x.2 else x.1) = 0 → (if v then y.2 else y.1) ≠ (p : ℤ) - 1) →
    (∀ i, ¬ (∀ z ∈ t i, 0 < z.1 ∧ z.1 < (p : ℤ) - 1 ∧ 0 < z.2 ∧ z.2 < (p : ℤ) - 1)) →
    let D := fun (v h : Bool) (z : Cell) =>
      let u := if v then z.2 else z.1
      if h then (p : ℤ) - 1 - u else u
    let side := fun b : Bool => if b then (p : ℤ) - 1 else 0
    let L := fun (v h : Bool) => (univ : Finset (Fin p)).filter fun i =>
      ∃ z ∈ t i, (if v then z.2 else z.1) = side h
    let len := fun (v h : Bool) (i : Fin p) =>
      ((univ : Finset (Fin p)).filter fun u =>
        (if v then ((u.val : ℤ), side h) else (side h, (u.val : ℤ))) ∈ t i).card
    (∀ (v h k : Bool) (i : Fin p) (a : Cell), a ∈ t i → ∀ b ∈ t i,
      D v h a = 0 → (D v h b = 0 ∨ D (!v) k b = 0) →
      ∀ c : Cell, 0 ≤ c.1 → c.1 < (p : ℤ) → 0 ≤ c.2 → c.2 < (p : ℤ) →
        D v h c = 0 → D (!v) k b ≤ D (!v) k c → D (!v) k c ≤ D (!v) k a → c ∈ t i) →
    (L false false).card + (L false true).card +
      ((L true false).card + (L true true).card) = p + 4 →
    ((∃ v h i, i ∈ L v h ∧ len v h i ≤ 3) ∧
    (7 ≤ p → ∃ v h i, i ∈ L v h ∧ 4 ≤ len v h i) ∧
    (∃ v h i, i ∈ L v h ∧ len v h i % 2 = 0)) →
    (∃ v : Bool, (L v false).card % 2 = 1 ∧ (L v true).card % 2 = 1 ∧
      (L (!v) false).card % 2 ≠ (L (!v) true).card % 2) →
    ∀ i, Straight (t i)

theorem main : H1 → H2 → OMA.R_mo_487157_R2.H1 := by
  intro he ho p t hp ht hs _ hb
  let side := fun b : Bool => if b then (p : ℤ) - 1 else 0
  let L := fun (v h : Bool) => (univ : Finset (Fin p)).filter fun i =>
      ∃ z ∈ t i, (if v then z.2 else z.1) = side h
  let len := fun (v h : Bool) (i : Fin p) =>
      ((univ : Finset (Fin p)).filter fun u =>
        (if v then ((u.val : ℤ), side h) else (side h, (u.val : ℤ))) ∈ t i).card
  have hc : (L false false).card + (L false true).card +
      ((L true false).card + (L true true).card) = p + 4 := contacts hp ht hs hb
  have hlen := length_bounds hp ht.1 L len (side_lengths hp ht) hc
  have gap := side_intervals ht
  obtain ⟨m, hm⟩ := ht.1.odd_of_ne_two (by omega)
  by_cases hx : (L false false).card % 2 = (L false true).card % 2
  · by_cases hz : (L false false).card % 2 = 0
    · apply he p t hp ht hs hb gap hc hlen
      exact ⟨false, hz, by change (L false true).card % 2 = 0; omega,
        by change (L true false).card % 2 ≠ (L true true).card % 2; omega⟩
    · apply ho p t hp ht hs hb gap hc hlen
      exact ⟨false, by change (L false false).card % 2 = 1; omega,
        by change (L false true).card % 2 = 1; omega,
        by change (L true false).card % 2 ≠ (L true true).card % 2; omega⟩
  · by_cases hz : (L true false).card % 2 = 0
    · apply he p t hp ht hs hb gap hc hlen
      exact ⟨true, hz, by change (L true true).card % 2 = 0; omega, hx⟩
    · apply ho p t hp ht hs hb gap hc hlen
      exact ⟨true, by change (L true false).card % 2 = 1; omega,
        by change (L true true).card % 2 = 1; omega, hx⟩

end OMA.R_mo_487157_R2_H1_R1
