import OMAReductions.R_opg_domination_in_plane_triangulations_R1

-- Reduction opg-domination-in-plane-triangulations.R1.H1.R2
-- Credit: @kumagi
-- Source: King and Pelsmajer, Theorem 2, https://arxiv.org/abs/0806.2421
-- See also Liu and Pelsmajer, https://arxiv.org/abs/1006.1879, Lemmas 23-26.

/-!
# Domination from bounded patches

It suffices to control patches of radius 400 about all but 1/76 of
the vertices. At a good center we allow a local family of patterns, each
meeting every interior closed star, with each vertex used by at most one
fifth of the patterns. Different patches need no compatibility.

In any residual vertex set we can find a patch with a thin outer layer.
We pay for that layer in full and restrict one cheap pattern to the patch.
The induction treats the complement of the residual set as already chosen.
The layer ensures that this convention is sound when the pieces are joined.
A layer costing at most 1/25 of a piece gives a total cost of at most
1/5 + 1/25 = 6/25 on good vertices. Paying one per exception then gives
25 |D| ≤ 6 |V| + 19 |B|, hence the target when 76 |B| ≤ |V|.

The geometry needed is local. In triangular cylinder coordinates one may
change the height origin independently in each row to make the two steps
from row a to row a+1 have height changes 0 and -1 except at the seam.
The five-color construction accommodates any resulting seam shift.
The remaining inputs are a degree sum bound (H2) and a fixed-scale chart
existence theorem (H3). Neither requires a choice of dominating vertices.
-/

namespace OMA.R_opg_domination_in_plane_triangulations_R1_H1_R2

open OMA.S_opg_domination_in_plane_triangulations Finset

variable {V : Type} {G : SimpleGraph V}

/-- The sizes can be taken after intersection with an arbitrary residual set. -/
theorem thin_layer (s : ℕ → ℕ) (h0 : 1 ≤ s 0) (hl : s 400 ≤ 10000000) :
    ∃ i < 400, 25 * s (i + 1) ≤ 25 * s i + s (i + 1) := by
  by_contra! hb
  have grow (i : ℕ) (hi : i ≤ 400) : 25 ^ i ≤ 24 ^ i * s i := by
    induction i with
    | zero => simpa using h0
    | succ i ih =>
      have hi' : i < 400 := by omega
      have hs := hb i hi'
      rw [pow_succ, pow_succ, mul_assoc]
      calc
        _ ≤ (24 ^ i * s i) * 25 := Nat.mul_le_mul_right _ (ih hi'.le)
        _ = 24 ^ i * (s i * 25) := mul_assoc _ _ _
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hn : 24 ^ 400 * 10000000 < (25 : ℕ) ^ 400 := by decide +kernel
  exact hn.not_ge ((grow 400 le_rfl).trans (Nat.mul_le_mul_left _ hl))

/-- Double count pattern incidences on an arbitrary set. -/
theorem cheap_pattern (L : Finset V) {k : ℕ} (hk : 0 < k) (A : V → Finset (Fin k))
    (ha : ∀ v ∈ L, 5 * (A v).card ≤ k) :
    ∃ j : Fin k, 5 * (L.filter fun v => j ∈ A v).card ≤ L.card := by
  by_contra! hb
  have : NeZero k := ⟨hk.ne'⟩
  have hlt := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (Fin k)).Nonempty)
    (fun j _ => hb j)
  simp only [Finset.card_filter, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    ← mul_sum] at hlt
  rw [sum_comm, mul_sum] at hlt
  have hub : (∑ v ∈ L, 5 * ∑ j : Fin k, if j ∈ A v then (1 : ℕ) else 0) ≤
      ∑ _v ∈ L, k := by
    apply sum_le_sum
    intro v hv
    simpa [← Finset.card_filter] using ha v hv
  rw [sum_const, smul_eq_mul, mul_comm] at hub
  exact hlt.not_ge hub

/-- Produce a nonempty piece L and its chosen vertices D. Each vertex of L
incident to the remainder is chosen. Centers outside U may be used freely. -/
theorem peel {U : Finset V} {x : V} (hx : x ∈ U)
    (patch : ∃ P : ℕ → Finset V, x ∈ P 0 ∧ (P 400).card ≤ 10000000 ∧
      (∀ i < 400, ∀ v ∈ P i, ∀ u, u = v ∨ G.Adj u v → u ∈ P (i + 1)) ∧
      ∃ k : ℕ, 0 < k ∧ ∃ A : V → Finset (Fin k),
        (∀ v ∈ P 400, 5 * (A v).card ≤ k) ∧
        ∀ v ∈ P 399, ∀ j : Fin k, ∃ u, (u = v ∨ G.Adj u v) ∧ j ∈ A u) :
    ∃ L D : Finset V, L ⊆ U ∧ L.Nonempty ∧ 25 * D.card ≤ 6 * L.card ∧
      (∀ v ∈ L, ∃ u, (u ∈ D ∨ u ∉ U) ∧ (u = v ∨ G.Adj u v)) ∧
      (∀ u ∈ L, ∀ v ∈ U, v ∉ L → G.Adj u v → u ∈ D) := by
  classical
  obtain ⟨P, hx0, hsize, hstep, k, hk, A, ha, hcover⟩ := patch
  have hm : MonotoneOn P (Set.Iic 400) := by
    intro a _ b hb hab
    change b ≤ 400 at hb
    induction b, hab using Nat.le_induction with
    | base => exact Subset.rfl
    | succ b _ ih =>
      exact fun v hv => hstep b hb v (ih (by omega) hv) v (.inl rfl)
  have mono (i j : ℕ) (h : i ≤ j) (hj : j ≤ 400) : P i ⊆ P j :=
    hm (h.trans hj) hj h
  obtain ⟨i, hi, hthin⟩ := thin_layer (fun i => (U ∩ P i).card)
    (card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, hx0⟩⟩)
    ((card_le_card inter_subset_right).trans hsize)
  let L := U ∩ P (i + 1)
  let I := U ∩ P i
  have hIL : I ⊆ L := inter_subset_inter_left (mono i (i + 1) (by omega) hi)
  have hLU : L ⊆ U := inter_subset_left
  obtain ⟨j, hj⟩ := cheap_pattern L hk A
    (fun v hv => ha v (mono (i + 1) 400 hi le_rfl (mem_inter.mp hv).2))
  let C := L.filter fun v => j ∈ A v
  refine ⟨L, (L \ I) ∪ C, hLU, ⟨x, mem_inter.mpr ⟨hx, mono 0 (i + 1)
    (Nat.zero_le _) hi hx0⟩⟩, ?_, ?_, ?_⟩
  · have hb := card_union_le (L \ I) C
    rw [card_sdiff_of_subset hIL] at hb
    change 25 * L.card ≤ 25 * I.card + L.card at hthin
    change 5 * C.card ≤ L.card at hj
    omega
  · intro v hv
    by_cases hvI : v ∈ I
    · have hvi := (mem_inter.mp hvI).2
      obtain ⟨u, hu, hj⟩ := hcover v (mono i 399 (by omega) (by decide) hvi) j
      refine ⟨u, ?_, hu⟩
      by_cases huU : u ∈ U
      · have huL : u ∈ L := mem_inter.mpr ⟨huU, hstep i hi v hvi u hu⟩
        exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨huL, hj⟩))
      · exact Or.inr huU
    · exact ⟨v, .inl (mem_union_left _ (mem_sdiff.mpr ⟨hv, hvI⟩)), .inl rfl⟩
  · intro u hu v hv hvL hadj
    refine mem_union_left _ (mem_sdiff.mpr ⟨hu, fun huI => hvL ?_⟩)
    exact mem_inter.mpr ⟨hv, hstep i hi u (mem_inter.mp huI).2 v (.inr hadj.symm)⟩

/-- Assembly for an arbitrary finite graph with exceptional set B. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (B : Finset V),
    (∀ x ∉ B, ∃ P : ℕ → Finset V, x ∈ P 0 ∧ (P 400).card ≤ 10000000 ∧
      (∀ i < 400, ∀ v ∈ P i, ∀ u, u = v ∨ G.Adj u v → u ∈ P (i + 1)) ∧
      ∃ k : ℕ, 0 < k ∧ ∃ A : V → Finset (Fin k),
        (∀ v ∈ P 400, 5 * (A v).card ≤ k) ∧
        ∀ v ∈ P 399, ∀ j : Fin k, ∃ u, (u = v ∨ G.Adj u v) ∧ j ∈ A u) →
    ∃ D : Finset V, IsDominatingSet G D ∧
      25 * D.card ≤ 6 * Fintype.card V + 19 * B.card

theorem H1_holds : H1 := by
  classical
  intro V _ G B good
  have aux (U : Finset V) (hu : ∀ x ∈ U, x ∉ B) :
      ∃ D : Finset V, 25 * D.card ≤ 6 * U.card ∧
        ∀ v ∈ U, ∃ u, (u ∈ D ∨ u ∉ U) ∧ (u = v ∨ G.Adj u v) := by
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · exact ⟨∅, by simp⟩
      obtain ⟨L, D, hl, hne, hd, hdom, hrim⟩ := peel hx (good x (hu x hx))
      obtain ⟨E, he, hedom⟩ := ih (U \ L) (sdiff_ssubset hl hne)
        (fun y hy => hu y (mem_sdiff.mp hy).1)
      refine ⟨D ∪ E, ?_, ?_⟩
      · have hc := card_union_le D E
        have hle := card_le_card hl
        rw [card_sdiff_of_subset hl] at he
        omega
      intro v hv
      by_cases vl : v ∈ L
      · obtain ⟨u, hu, hm⟩ := hdom v vl
        exact ⟨u, hu.imp_left (mem_union_left _), hm⟩
      obtain ⟨u, hu, hm⟩ := hedom v (mem_sdiff.mpr ⟨hv, vl⟩)
      refine ⟨u, ?_, hm⟩
      rcases hu with h | h
      · exact .inl (mem_union_right _ h)
      by_cases huU : u ∈ U
      · have hul : u ∈ L := Classical.byContradiction fun hn => h (mem_sdiff.mpr ⟨huU, hn⟩)
        rcases hm with rfl | ha
        · exact (vl hul).elim
        · exact .inl (mem_union_left _ (hrim u hul v hv vl ha))
      · exact .inr huU
  obtain ⟨D, hD, hdom⟩ := aux (univ \ B) (fun _ h => (mem_sdiff.mp h).2)
  refine ⟨B ∪ D, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ B
    · exact .inl (mem_union_left _ hv)
    obtain ⟨u, hu, hm⟩ := hdom v (mem_sdiff.mpr ⟨mem_univ _, hv⟩)
    have hu' : u ∈ B ∪ D := by
      rcases hu with h | h
      · exact mem_union_right _ h
      · exact mem_union_left _ (by simpa using h)
    rcases hm with rfl | ha
    · exact .inl hu'
    · exact .inr ⟨u, hu', ha⟩
  · have hu := card_union_le B D
    have hb := B.card_le_univ
    rw [card_sdiff_of_subset (subset_univ _), card_univ] at hD
    omega

/-- Match any seam shift by w steps of length two or three modulo five. -/
lemma phases {w : ℕ} (hw : 4 ≤ w) (z : ℤ) :
    ∃ f : ℕ → ZMod 5, ∀ a < w,
      ∃ d : ℤ, (d = 0 ∨ d = 1) ∧
        f (if a + 1 = w then 0 else a + 1) +
          ((if a + 1 = w then z else 0 : ℤ) : ZMod 5) - d = f a + 2 := by
  let r := ((z : ZMod 5) - 2 * (w : ZMod 5)).val
  have hr : r ≤ w := by have := ZMod.val_lt ((z : ZMod 5) - 2 * (w : ZMod 5)); unfold r; omega
  let f (a : ℕ) : ZMod 5 := 2 * a + (min a r : ℕ)
  have fend : f w = (z : ZMod 5) := by
    dsimp [f]
    rw [min_eq_right hr]
    unfold r
    rw [ZMod.natCast_zmod_val]
    ring
  refine ⟨f, fun a ha => ?_⟩
  have he : f (if a + 1 = w then 0 else a + 1) +
      ((if a + 1 = w then z else 0 : ℤ) : ZMod 5) = f (a + 1) := by
    by_cases h : a + 1 = w
    · rw [if_pos h, if_pos h, h, fend]
      simp [f]
    · simp [h]
  by_cases h : a < r
  · refine ⟨1, .inr rfl, ?_⟩
    rw [he]
    simp [f, min_eq_left h.le, min_eq_left (show a + 1 ≤ r from h)]
    ring
  · refine ⟨0, .inl rfl, ?_⟩
    rw [he]
    simp [f, min_eq_right (le_of_not_gt h), min_eq_right (show r ≤ a + 1 by omega)]
    ring

lemma of_coloring {W : Finset V} {α : Type} [Fintype α] (c : V → α)
    (hk : 5 ≤ Fintype.card α)
    (hc : ∀ v ∈ W, ∀ j : α, ∃ u, (u = v ∨ G.Adj u v) ∧ c u = j) :
    ∃ k : ℕ, 0 < k ∧ ∃ A : V → Finset (Fin k),
      (∀ v : V, 5 * (A v).card ≤ k) ∧
      ∀ v ∈ W, ∀ j : Fin k, ∃ u, (u = v ∨ G.Adj u v) ∧ j ∈ A u := by
  let e := Fintype.equivFin α
  refine ⟨Fintype.card α, by omega, fun u => {e (c u)}, fun v => by simpa using hk, ?_⟩
  intro v hv j
  obtain ⟨u, hu, he⟩ := hc v hv (e.symm j)
  exact ⟨u, hu, by simp [he]⟩

/-- A chart need only lift the six neighbors at vertices of W. Its coordinates
may repeat. At width three the row and parity give six colors. At every
larger width the phases give five colors, for any twist z. -/
theorem cylinder_patterns {W : Finset V} {w : ℕ} (hw : 3 ≤ w) (z : ℤ)
    (row : V → ℕ) (ht : V → ℤ) (hr : ∀ v, row v < w)
    (star : ∀ v ∈ W,
      (∀ d : ℤ, d = 1 ∨ d = -1 → ∃ u, G.Adj u v ∧ row u = row v ∧ ht u = ht v + d) ∧
      ∀ a < w, let b := if a + 1 = w then 0 else a + 1
               let t := if a + 1 = w then z else 0
               (row v = a → ∀ d : ℤ, d = 0 ∨ d = 1 →
                 ∃ u, G.Adj u v ∧ row u = b ∧ ht u = ht v + t - d) ∧
               (row v = b → ∀ d : ℤ, d = 0 ∨ d = 1 →
                 ∃ u, G.Adj u v ∧ row u = a ∧ ht u = ht v - t + d)) :
    ∃ k : ℕ, 0 < k ∧ ∃ A : V → Finset (Fin k),
      (∀ v : V, 5 * (A v).card ≤ k) ∧
      ∀ v ∈ W, ∀ j : Fin k, ∃ u, (u = v ∨ G.Adj u v) ∧ j ∈ A u := by
  have prev (v : V) : ∃ a < w, row v = (if a + 1 = w then 0 else a + 1) := by
    have := hr v
    by_cases h : row v = 0
    · exact ⟨w - 1, by omega, by rw [if_pos (by omega)]; exact h⟩
    · exact ⟨row v - 1, by omega, by rw [if_neg (by omega)]; omega⟩
  by_cases h3 : w = 3
  · subst w
    let c (v : V) : Fin 3 × ZMod 2 := (⟨row v, hr v⟩, ht v)
    apply of_coloring c (by decide)
    intro v hv j
    obtain ⟨hs, h⟩ := star v hv
    obtain ⟨a, ha, hp⟩ := prev v
    have hv3 := hr v
    have cover (b : ℕ) (q : ℤ) (f : ℤ → ℤ)
        (hf : (f 0 : ZMod 2) = q ∧ (f 1 : ZMod 2) = q + 1)
        (lift : ∀ d : ℤ, d = 0 ∨ d = 1 →
          ∃ u, (u = v ∨ G.Adj u v) ∧ row u = b ∧ ht u = f d)
        (hb : j.1.val = b) :
        ∃ u, (u = v ∨ G.Adj u v) ∧ c u = j := by
      have hj : ∃ d : ℤ, (d = 0 ∨ d = 1) ∧ (f d : ZMod 2) = j.2 := by
        rcases (by decide : ∀ x y : ZMod 2, x = y ∨ x + 1 = y) q j.2 with h0 | h1
        · exact ⟨0, .inl rfl, hf.1.trans h0⟩
        · exact ⟨1, .inr rfl, hf.2.trans h1⟩
      obtain ⟨d, hd, he⟩ := hj
      obtain ⟨u, hu, hb', ht'⟩ := lift d hd
      exact ⟨u, hu, Prod.ext (Fin.ext (hb'.trans hb.symm)) (by show (ht u : ZMod 2) = _; rw [ht']; exact he)⟩
    by_cases hj : j.1.val = row v
    · refine cover _ (ht v) (fun d => ht v + d) (by simp) ?_ hj
      rintro d (rfl | rfl)
      · exact ⟨v, .inl rfl, rfl, by simp⟩
      · obtain ⟨u, hu, hr', ht'⟩ := hs 1 (.inl rfl)
        exact ⟨u, .inr hu, hr', ht'⟩
    by_cases hj' : j.1.val = a
    · let q := ht v - (if a + 1 = 3 then z else 0)
      refine cover _ q (fun d => q + d) (by simp) ?_ hj'
      intro d hd
      obtain ⟨u, hu, hr', ht'⟩ := (h a ha).2 hp d hd
      exact ⟨u, .inr hu, hr', ht'⟩
    · let q := ht v + (if row v + 1 = 3 then z else 0)
      have hb : j.1.val = (if row v + 1 = 3 then 0 else row v + 1) := by
        split_ifs at hp ⊢ <;> omega
      refine cover _ q (fun d => q - d) ?_ ?_ hb
      · have he : (-1 : ZMod 2) = 1 := by decide
        simp [sub_eq_add_neg, he]
      · intro d hd
        obtain ⟨u, hu, hr', ht'⟩ := (h _ hv3).1 rfl d hd
        exact ⟨u, .inr hu, hr', ht'⟩
  · obtain ⟨f, hf⟩ := phases (show 4 ≤ w by omega) z
    let c (v : V) : ZMod 5 := ht v + f (row v)
    apply of_coloring c (by decide)
    intro v hv j
    obtain ⟨hs, h⟩ := star v hv
    have up (d : ℤ) (hd : d = 1 ∨ d = -1) :
        ∃ u, G.Adj u v ∧ c u = c v + d := by
      obtain ⟨u, hu, hr', ht'⟩ := hs d hd
      exact ⟨u, hu, by dsimp [c]; rw [ht', hr', Int.cast_add]; abel⟩
    have all : ∀ x y : ZMod 5, x = y ∨ x + 1 = y ∨ x - 1 = y ∨
        x + 2 = y ∨ x - 2 = y := by decide
    rcases all (c v) j with h0 | h1 | h2 | h3 | h4
    · exact ⟨v, .inl rfl, h0⟩
    · obtain ⟨u, hu, he⟩ := up 1 (.inl rfl)
      exact ⟨u, .inr hu, he.trans (by simpa using h1)⟩
    · obtain ⟨u, hu, he⟩ := up (-1) (.inr rfl)
      exact ⟨u, .inr hu, he.trans (by simpa [sub_eq_add_neg] using h2)⟩
    · obtain ⟨d, hd, he⟩ := hf _ (hr v)
      obtain ⟨u, hu, hr', ht'⟩ := (h _ (hr v)).1 rfl d hd
      refine ⟨u, .inr hu, Eq.trans ?_ h3⟩
      dsimp [c]
      rw [ht', hr', Int.cast_sub, Int.cast_add]
      linear_combination he
    · obtain ⟨a, ha, hp⟩ := prev v
      obtain ⟨d, hd, he⟩ := hf a ha
      obtain ⟨u, hu, hr', ht'⟩ := (h a ha).2 hp d hd
      refine ⟨u, .inr hu, Eq.trans ?_ h4⟩
      dsimp [c]
      rw [ht', hr', Int.cast_add, Int.cast_sub, hp]
      linear_combination -he

/-- The degree-sum consequence of Euler's formula is isolated here. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    3 ≤ Fintype.card V → IsTriangulation G →
      6 * Fintype.card V ≤ (∑ v : V, (G.neighborSet v).ncard) + 12

/-- The degree deficit bounds the number of defects and a walk expansion
bounds the number of potential centers close to them. -/
lemma far_from_defects [Fintype V] (R : ℕ)
    (hd : ∀ v, (G.neighborSet v).ncard ≤ 6)
    (hs : 6 * Fintype.card V ≤ (∑ v : V, (G.neighborSet v).ncard) + 12) :
    ∃ B : Finset V, B.card ≤ 12 * 7 ^ R ∧
      ∀ x ∉ B, ∀ y, ∀ p : G.Walk x y, p.length ≤ R → (G.neighborSet y).ncard = 6 := by
  classical
  let d (v : V) := (G.neighborSet v).ncard
  induction R with
  | zero =>
    let B := univ.filter fun v => d v < 6
    have hsum : (∑ v, (d v + if d v < 6 then 1 else 0)) ≤ ∑ _v : V, 6 := by
      apply sum_le_sum
      intro v _
      have hv : d v ≤ 6 := hd v
      split <;> omega
    rw [sum_add_distrib, sum_boole, Nat.cast_id, sum_const, card_univ, smul_eq_mul] at hsum
    change (∑ v, d v) + B.card ≤ Fintype.card V * 6 at hsum
    change 6 * Fintype.card V ≤ (∑ v, d v) + 12 at hs
    refine ⟨B, by simp only [pow_zero, mul_one]; omega, ?_⟩
    intro x hx y p hp
    cases p with
    | nil =>
      have h : ¬d x < 6 := fun hc => hx (mem_filter.mpr ⟨mem_univ _, hc⟩)
      exact le_antisymm (hd x) (le_of_not_gt h)
    | cons h p => simp at hp
  | succ R ih =>
    obtain ⟨B, hb, hfar⟩ := ih
    let N (v : V) := (G.neighborSet v).toFinset
    have hn (v : V) : (N v).card ≤ 6 := by
      simpa [N, Set.ncard_eq_toFinset_card'] using hd v
    refine ⟨B ∪ B.biUnion N, ?_, ?_⟩
    · have hm : (B.biUnion N).card ≤ B.card * 6 := calc
        _ ≤ ∑ v ∈ B, (N v).card := card_biUnion_le
        _ ≤ ∑ _v ∈ B, 6 := sum_le_sum (fun v _ => hn v)
        _ = _ := by rw [sum_const, smul_eq_mul]
      have hu := card_union_le B (B.biUnion N)
      rw [pow_succ, ← mul_assoc]
      omega
    intro x hx y p hp
    cases p with
    | nil => exact hfar x (fun h => hx (mem_union_left _ h)) x .nil (Nat.zero_le _)
    | @cons x u y h p =>
      have hu : u ∉ B := by
        intro hu
        exact hx (mem_union_right _ (mem_biUnion.mpr
          ⟨u, hu, Set.mem_toFinset.mpr h.symm⟩))
      exact hfar u hu y p (by simpa using hp)

/-- Fixed-scale geometry, with no domination or global size requirement.
The sets P can be the nested graph balls. Each row has its own height
origin, so the net twist z occurs at the seam only. A triangular lattice
patch also fits by placing the seam beyond its rows. -/
def H3 : Prop :=
  ∃ R : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsTriangulation G → (∀ v, (G.neighborSet v).ncard ≤ 6) →
    ∀ x, (∀ y, ∀ p : G.Walk x y, p.length ≤ R → (G.neighborSet y).ncard = 6) →
    ∃ P : ℕ → Finset V, x ∈ P 0 ∧ (P 400).card ≤ 10000000 ∧
      (∀ i < 400, ∀ v ∈ P i, ∀ u, u = v ∨ G.Adj u v → u ∈ P (i + 1)) ∧
      ∃ w : ℕ, 3 ≤ w ∧ ∃ (z : ℤ) (row : V → ℕ) (ht : V → ℤ),
        (∀ v, row v < w) ∧
        ∀ v ∈ P 399,
          (∀ d : ℤ, d = 1 ∨ d = -1 → ∃ u, G.Adj u v ∧ row u = row v ∧ ht u = ht v + d) ∧
          ∀ a < w, let b := if a + 1 = w then 0 else a + 1
                   let t := if a + 1 = w then z else 0
                   (row v = a → ∀ d : ℤ, d = 0 ∨ d = 1 →
                     ∃ u, G.Adj u v ∧ row u = b ∧ ht u = ht v + t - d) ∧
                   (row v = b → ∀ d : ℤ, d = 0 ∨ d = 1 →
                     ∃ u, G.Adj u v ∧ row u = a ∧ ht u = ht v - t + d)

theorem main : H1 → H2 → H3 → OMA.R_opg_domination_in_plane_triangulations_R1.H1 := by
  rintro assemble euler ⟨R, geom⟩
  refine ⟨max 3 (76 * (12 * 7 ^ R)), ?_⟩
  intro V _ G hn ht hd
  obtain ⟨hn3, hnR⟩ := max_le_iff.mp hn
  obtain ⟨B, hb, far⟩ := far_from_defects R hd (euler V G hn3 ht)
  obtain ⟨D, hdom, hsize⟩ := assemble V G B (by
    intro x hx
    obtain ⟨P, hp, hs, hstep, w, hw, z, row, height, hr, star⟩ := geom V G ht hd x (far x hx)
    obtain ⟨k, hk, A, ha, hc⟩ := cylinder_patterns hw z row height hr star
    exact ⟨P, hp, hs, hstep, k, hk, A, fun v _ => ha v, hc⟩)
  exact ⟨D, hdom, by omega⟩

end OMA.R_opg_domination_in_plane_triangulations_R1_H1_R2
