import FormalConjectures.ErdosProblems.«61»
import Mathlib
-- SPDX-License-Identifier: Apache-2.0
-- Problem: Erdős Problem 61 -- Erdős–Hajnal Conjecture
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/61.lean:49
-- Credit: @EugeneDraitsev (Lean 4.33.1 port and eventual-bound argument)
-- Based on Dai, Ma, Wang and Zhao, https://hexagonmath.org/abs/2612.09547v1 (2026-12-27).
-- The EHS construction through EHS.examples is adapted from @quietsmile's Lean formalization,
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/8731c71ff71ca0923d2e0862d16cf6ba0df9656d
-- lean/Conjectures/Cuts/Refute5f84b2d09bb35a7fafda6a56.lean, Apache License 2.0.
-- Modified to target the pinned Mathlib and to exhibit arbitrarily large counterexamples
-- using the exact induced-subgraph and finite maximum definitions of the upstream question.

/-!
# A refutation of Erdős problem 61

This proof uses the construction of Tianyue Dai, Jie Ma, Yanmohan Wang
and Ziyuan Zhao in *Counterexamples to the Erdős–Hajnal conjecture*
(https://hexagonmath.org/pdf/2612.09547v1). We give an independent
formalization for the qualitative question. A fixed graph built from
four terminals will suffice.

For any k ≥ 3 we get an example on m^k vertices for some m > 1, with
no homogeneous set of size m^14. Thus we can fix the grid dimensions
before choosing the alphabet. The proof uses a separate table for
every coordinate set, five lanes per block, and normalization by one
entry. The finite counting lemma EHS.escape does both probabilistic
steps by an injection between finite types.
-/

/-
The agreement sets and the auxiliary graph, following the construction of
Dai, Ma, Wang and Zhao in *Counterexamples to the Erdős–Hajnal conjecture*.
We use all levels from zero to a fixed cutoff. The relation below consists
of the missing edges and excludes the diagonal.
-/

noncomputable section
open Finset
open scoped Classical

namespace EHS

variable {D M Q Z : Type} [Fintype D] [AddCommGroup Z]

abbrev Table (D M Q : Type) := Finset D → D → M → Q

def agree (x y : D → M) : Finset D := univ.filter fun i => x i = y i

@[simp] lemma mem_agree {x y : D → M} {i : D} : i ∈ agree x y ↔ x i = y i := by
  simp [agree]

lemma agree_comm (x y : D → M) : agree x y = agree y x := by
  ext i
  simp [eq_comm]

def row (F : Table D M Q) (S : Finset D) (x : D → M) := fun i => F S i (x i)

def lower (F : Table D M Q) (S : Finset D) (x y : D → M) : Prop :=
  ∀ R ⊂ S, row F R x = row F R y

def jump (e : Q → Z) (S : Finset D) (u v : D → Q) : Prop :=
  ∃ w : Z, w ≠ 0 ∧ ∀ i ∉ S, e (v i) = e (u i) + w

def gap (e : Q → Z) (F : Table D M Q) (p : ℕ) (x y : D → M) : Prop :=
  ∃ S : Finset D, S.card ≤ p ∧ S ⊆ agree x y ∧ lower F S x y ∧
    jump e S (row F S x) (row F S y)

variable {e : Q → Z} {F : Table D M Q} {p : ℕ} {x y z : D → M} {S : Finset D}

lemma row_eq_on (F : Table D M Q) (S : Finset D) {i : D} (hi : i ∈ agree x y) :
    row F S x i = row F S y i := by
  simp only [row, mem_agree.mp hi]

lemma jump.exact (hj : jump e S (row F S x) (row F S y)) (hs : S ⊆ agree x y) :
    agree x y = S := by
  obtain ⟨w, hw, he⟩ := hj
  refine Subset.antisymm (fun i hi => ?_) hs
  by_contra h
  have hk := he i h
  rw [row_eq_on F S hi] at hk
  exact hw (add_left_cancel (hk.symm.trans (add_zero _).symm))

lemma gap.data (g : gap e F p x y) :
    (agree x y).card ≤ p ∧ lower F (agree x y) x y ∧
      jump e (agree x y) (row F (agree x y) x) (row F (agree x y) y) := by
  obtain ⟨S, hS, hs, hl, hj⟩ := g
  rw [hj.exact hs]
  exact ⟨hS, hl, hj⟩

lemma gap.swap (g : gap e F p x y) : gap e F p y x := by
  obtain ⟨S, hS, hs, hl, w, hw, he⟩ := g
  rw [agree_comm] at hs
  refine ⟨S, hS, hs, fun R hr => (hl R hr).symm, -w, neg_ne_zero.mpr hw, ?_⟩
  intro i hi
  rw [he i hi, add_neg_cancel_right]

lemma outside (hp : p < Fintype.card D) (hS : S.card ≤ p) : ∃ i, i ∉ S := by
  by_contra! h
  have h' : S = univ := eq_univ_of_forall h
  rw [h', card_univ] at hS
  exact hp.not_ge hS

lemma gap.diff (hp : p < Fintype.card D) (g : gap e F p x y) :
    row F (agree x y) x ≠ row F (agree x y) y := by
  obtain ⟨hs, _, w, hw, he⟩ := g.data
  obtain ⟨i, hi⟩ := outside hp hs
  intro h
  have hk := he i hi
  rw [h] at hk
  exact hw (add_left_cancel (hk.symm.trans (add_zero _).symm))

lemma no_self (hp : p < Fintype.card D) (e : Q → Z) (F : Table D M Q) (x : D → M) :
    ¬ gap e F p x x := fun g => g.diff hp rfl

/-- Comparing two shifts at a fixed vertex. -/
lemma slide (hp : p < Fintype.card D) (he : Function.Injective e)
    (gy : gap e F p x y) (gz : gap e F p x z) (a : ¬gap e F p y z)
    (h : agree x y ⊆ agree x z) :
    agree x y = agree x z ∧ row F (agree x y) y = row F (agree x y) z := by
  obtain ⟨hs, ly, u, hu, hy⟩ := gy.data
  obtain ⟨_, lz, gz'⟩ := gz.data
  have lo : lower F (agree x y) y z := by
    intro R hR
    exact (ly R hR).symm.trans (lz R ⟨hR.1.trans h, fun hr => hR.2 (h.trans hr)⟩)
  have sub : agree x y ⊆ agree y z := by
    intro i hi
    exact mem_agree.mpr ((mem_agree.mp hi).symm.trans (mem_agree.mp (h hi)))
  obtain ⟨v, hv⟩ : ∃ v : Z, ∀ i ∉ agree x y,
      e (row F (agree x y) z i) = e (row F (agree x y) x i) + v := by
    by_cases ht : agree x y = agree x z
    · rw [ht]
      exact ⟨gz'.choose, gz'.choose_spec.2⟩
    · refine ⟨0, fun i _ => ?_⟩
      rw [lz _ (Finset.ssubset_iff_subset_ne.mpr ⟨h, ht⟩), add_zero]
  have hsame : v = u := by
    by_contra hne
    refine a ⟨_, hs, sub, lo, v - u, sub_ne_zero.mpr hne, ?_⟩
    intro i hi
    rw [hv i hi, hy i hi]
    abel
  have heq : agree x y = agree x z := by
    by_contra hne
    have equal := lz _ (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne⟩)
    obtain ⟨i, hi⟩ := outside hp hs
    have hc := hv i hi
    rw [equal, hsame] at hc
    exact hu (add_left_cancel (hc.symm.trans (add_zero _).symm))
  refine ⟨heq, funext fun i => ?_⟩
  by_cases hi : i ∈ agree x y
  · exact row_eq_on _ _ (sub hi)
  · apply he
    rw [hy i hi, hv i hi, hsame]

end EHS
end

/-
On the selected set of vertices, the two agreement sets at the apex
of an independent triangle are always comparable. Here we use only this
local property to bound independent sets, with repetitions allowed in
the original labelling.
-/

noncomputable section
open Finset
open scoped Classical

namespace EHS

variable {D M Q Z X : Type} [Fintype D] [AddCommGroup Z]

def coherent (e : Q → Z) (F : Table D M Q) (p : ℕ) (V : Finset (D → M)) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, gap e F p y z →
    agree x y ⊆ agree x z ∨ agree x z ⊆ agree x y

variable {e : Q → Z} {F : Table D M Q} {p : ℕ} {V : Finset (D → M)}

lemma least_shared (hc : coherent e F p V) (f : X → D → M) (hf : ∀ i, f i ∈ V)
    (A : Finset X) (hA : 1 < A.card)
    (ha : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → gap e F p (f i) (f j)) :
    ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ ∀ u ∈ A, ∀ v ∈ A,
      agree (f i) (f j) ⊆ agree (f u) (f v) := by
  obtain ⟨i, hi, j, hj, hne⟩ := Finset.one_lt_card.mp hA
  obtain ⟨⟨r,s⟩, hmem, hmin⟩ :=
    exists_min_image A.offDiag (fun x => (agree (f x.1) (f x.2)).card)
      ⟨(i,j), mem_offDiag.mpr ⟨hi,hj,hne⟩⟩
  obtain ⟨hr, hs, hne'⟩ := mem_offDiag.mp hmem
  refine ⟨r, hr, s, hs, hne', ?_⟩
  have key : ∀ u ∈ A, agree (f r) (f s) ⊆ agree (f r) (f u) := by
    intro u hu
    by_cases hur : r = u
    · subst u
      exact fun _ _ => mem_agree.mpr rfl
    by_cases hsu : s = u
    · subst u
      exact Subset.rfl
    rcases hc _ (hf r) _ (hf s) _ (hf u) (ha _ hs _ hu hsu) with h | h
    · exact h
    · have hk := hmin (r,u) (mem_offDiag.mpr ⟨hr,hu,hur⟩)
      exact (eq_of_subset_of_card_le h hk).symm.subset
  intro u hu v hv k hk
  exact mem_agree.mpr ((mem_agree.mp (key u hu hk)).symm.trans (mem_agree.mp (key v hv hk)))

lemma independent_size [Fintype Q] [Nonempty Q] (hp : p < Fintype.card D)
    (hc : coherent e F p V) (f : X → D → M) (hf : ∀ i, f i ∈ V)
    (l b : ℕ) (hl : p < b + l)
    (A : Finset X) (ha : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      gap e F p (f i) (f j) ∧ b ≤ (agree (f i) (f j)).card) :
    A.card ≤ Fintype.card Q ^ l := by
  induction l generalizing b A with
  | zero =>
    rw [pow_zero]
    by_contra! ht
    obtain ⟨i, hi, j, hj, hne⟩ := Finset.one_lt_card.mp ht
    obtain ⟨g,hb⟩ := ha i hi j hj hne
    have := hb.trans g.data.1
    omega
  | succ l ih =>
    by_cases ht : A.card ≤ 1
    · exact ht.trans (Nat.one_le_pow _ _ Fintype.card_pos)
    obtain ⟨i, hi, j, hj, hij, hmin⟩ :=
      least_shared hc f hf A (lt_of_not_ge ht) (fun u hu v hv h => (ha u hu v hv h).1)
    obtain ⟨g, hb⟩ := ha i hi j hj hij
    obtain ⟨k, hk⟩ := outside hp g.data.1
    let S := agree (f i) (f j)
    let color (u : X) := row F S (f u) k
    rw [pow_succ, ← card_univ]
    apply card_le_mul_card_image_of_maps_to (f := color) (fun u _ => mem_univ _)
    intro q _
    apply ih (b+1) (by omega)
    intro u hu v hv huv
    obtain ⟨hu', hue⟩ := mem_filter.mp hu
    obtain ⟨hv', hve⟩ := mem_filter.mp hv
    have gv := (ha u hu' v hv' huv).1
    refine ⟨gv, Nat.succ_le_of_lt (hb.trans_lt (card_lt_card ?_))⟩
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hmin u hu' v hv', ?_⟩
    intro heq
    obtain ⟨w, hw, hw'⟩ := gv.data.2.2
    rw [← heq] at hw'
    have h := hw' k hk
    have he : row F S (f u) k = row F S (f v) k := hue.trans hve.symm
    rw [he] at h
    exact hw (add_left_cancel (h.symm.trans (add_zero _).symm))

end EHS
end

/-
A fixed forbidden graph. We take four terminals with a separate intervening
vertex for each ordered pair. For any of the terminals, the other three
can be compared in all orders using the intervening vertices.
-/

noncomputable section
open Finset
open scoped Classical

namespace EHS

variable {D M Q Z X : Type} [Fintype D] [AddCommGroup Z]

def connect (e : Q → Z) (F : Table D M Q) (p : ℕ) (V : Finset (D → M))
    (a b x y : D → M) : Prop :=
  ∃ z ∈ V, gap e F p a z ∧ gap e F p b z ∧ ¬gap e F p x z ∧ ¬gap e F p z y

variable {e : Q → Z} {F : Table D M Q} {p : ℕ} {V : Finset (D → M)}
  {a b x y : D → M}

def sameOrder (T A B : Finset D) : Prop :=
  (A ⊆ T ↔ B ⊆ T) ∧ (T ⊆ A ↔ T ⊆ B)

lemma one_step (hp : p < Fintype.card D) (he : Function.Injective e)
    (hc : coherent e F p V) (ha : a ∈ V) (hb : b ∈ V) (hx : x ∈ V) (hy : y ∈ V)
    (hax : gap e F p a x) (hay : gap e F p a y)
    (hbx : gap e F p b x) (hby : gap e F p b y) (hn : ¬gap e F p x y) :
    sameOrder (agree a b) (agree a x) (agree a y) ∧
    (agree a x = agree a b → agree a y = agree a b ∧
      row F (agree a b) x = row F (agree a b) y) := by
  have fwd := slide hp he hax hay hn
  have bwd := slide hp he hay hax (fun h => hn h.swap)
  have so : sameOrder (agree a b) (agree a x) (agree a y) := by
    rcases hc a ha b hb x hx hbx with h | h <;>
      rcases hc a ha b hb y hy hby with t | t
    · refine ⟨⟨fun h' => ?_, fun t' => ?_⟩, iff_of_true h t⟩
      · exact (fwd (h'.trans t)).1.symm.subset.trans h'
      · exact (bwd (t'.trans h)).1.symm.subset.trans t'
    · rw [(bwd (t.trans h)).1]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · rw [(fwd (h.trans t)).1]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · refine ⟨iff_of_true h t, ⟨fun h' => ?_, fun t' => ?_⟩⟩
      · exact h'.trans (bwd (t.trans h')).1.symm.subset
      · exact t'.trans (fwd (h.trans t')).1.symm.subset
  refine ⟨so, fun ht => ?_⟩
  have hxy := fwd (ht.subset.trans (so.2.mp ht.symm.subset))
  exact ⟨hxy.1.symm.trans ht, ht ▸ hxy.2⟩

lemma two_steps (hp : p < Fintype.card D) (he : Function.Injective e)
    (hc : coherent e F p V) (ha : a ∈ V) (hb : b ∈ V) (hx : x ∈ V) (hy : y ∈ V)
    (hax : gap e F p a x) (hay : gap e F p a y)
    (hbx : gap e F p b x) (hby : gap e F p b y) (hn : connect e F p V a b x y) :
    sameOrder (agree a b) (agree a x) (agree a y) ∧
    (agree a x = agree a b → row F (agree a b) x = row F (agree a b) y) := by
  obtain ⟨z, hz, haz, hbz, hxz, hzy⟩ := hn
  obtain ⟨l, fl⟩ := one_step hp he hc ha hb hx hz hax haz hbx hbz hxz
  obtain ⟨r, fr⟩ := one_step hp he hc ha hb hz hy haz hay hbz hby hzy
  refine ⟨⟨l.1.trans r.1, l.2.trans r.2⟩, fun h => ?_⟩
  exact (fl h).2.trans (fr (fl h).1).2

omit [Fintype D] in
lemma triple_order {A B C : Finset D} (ab : A ⊆ B ∨ B ⊆ A)
    (f : sameOrder A B C) (g : sameOrder B A C) (h : sameOrder C A B) :
    A = B := by
  rcases ab with t | t
  · exact Subset.antisymm t (f.1.mpr (h.2.mpr (g.1.mp t)))
  · exact Subset.antisymm (g.1.mpr (h.2.mp (f.1.mp t))) t

lemma no_frame (hp : p < Fintype.card D) (he : Function.Injective e)
    (hc : coherent e F p V) (v : Fin 4 → D → M) (hv : ∀ i, v i ∈ V)
    (hg : ∀ i j, i ≠ j → gap e F p (v i) (v j))
    (hc' : ∀ a b x y, a ≠ x → a ≠ y → b ≠ x → b ≠ y →
      connect e F p V (v a) (v b) (v x) (v y)) : False := by
  have step (a b x y : Fin 4) (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (by' : b ≠ y) :=
    two_steps hp he hc (hv a) (hv b) (hv x) (hv y)
      (hg a x ax) (hg a y ay) (hg b x bx) (hg b y by') (hc' a b x y ax ay bx by')
  have eqs (a b x y : Fin 4) (ab : a ≠ b) (ax : a ≠ x) (ay : a ≠ y)
      (bx : b ≠ x) (by' : b ≠ y) (xy : x ≠ y) : agree (v a) (v b) = agree (v a) (v x) :=
    triple_order (hc _ (hv a) _ (hv b) _ (hv x) (hg _ _ bx))
      (step a b x y ax ay bx by').1 (step a x b y ab ay bx.symm xy).1
      (step a y b x ab ax by'.symm xy.symm).1
  have h1 := eqs 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := eqs 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 := (step 0 1 2 3 (by decide) (by decide) (by decide) (by decide)).2 h1.symm
  rw [h1, agree_comm, h2] at h3
  exact (hg 2 3 (by decide)).diff hp h3

abbrev Pins := Fin 4 ⊕ Fin 4 × Fin 4

def link : Pins → Pins → Prop
  | .inl i, .inr (j,k) => i = j ∨ i = k
  | .inr (j,k), .inl i => i = j ∨ i = k
  | _, _ => False

def obstruction : SimpleGraph Pins where
  Adj := link
  symm := by
    constructor
    intro i j
    cases i <;> cases j <;> simp [link]
  loopless := by
    constructor
    intro i
    cases i <;> simp [link]

def forbidden : SimpleGraph (Fin (Fintype.card Pins)) :=
  obstruction.comap (Fintype.equivFin Pins).symm

def graph (e : Q → Z) (F : Table D M Q) (p : ℕ) (f : X → D → M) : SimpleGraph X where
  Adj i j := i ≠ j ∧ ¬ gap e F p (f i) (f j)
  symm := by
    constructor
    rintro x y ⟨hne,h⟩
    exact ⟨hne.symm, fun g => h g.swap⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma avoids (hp : p < Fintype.card D) (he : Function.Injective e)
    (hc : coherent e F p V) (f : X → D → M) (hf : ∀ i, f i ∈ V) :
    ¬Nonempty (forbidden ↪g graph e F p f) := by
  rintro ⟨g⟩
  let b := Fintype.equivFin Pins
  let t (i : Pins) := g (b i)
  have adj (i j : Pins) :
      (t i ≠ t j ∧ ¬gap e F p (f (t i)) (f (t j))) ↔ link i j := by
    change (graph e F p f).Adj (g (b i)) (g (b j)) ↔ _
    rw [g.map_rel_iff]
    change link (b.symm (b i)) (b.symm (b j)) ↔ _
    simp
  have missing (i j : Pins) (hne : i ≠ j) (h : ¬link i j) :
      gap e F p (f (t i)) (f (t j)) := by
    by_contra hg
    exact h ((adj i j).mp ⟨fun heq => hne (b.injective (g.injective heq)), hg⟩)
  refine no_frame hp he hc (fun i => f (t (.inl i))) (fun _ => hf _)
    (fun i j hn => missing _ _ (by simp [hn]) (by simp [link])) ?_
  intro a b' x y ax ay bx by'
  let m : Pins := .inr (x,y)
  exact ⟨f (t m), hf _, missing _ _ (by simp [m]) (by simp [m, link, ax, ay]),
    missing _ _ (by simp [m]) (by simp [m, link, bx, by']),
    ((adj (.inl x) m).mpr (by simp [m, link])).2,
    ((adj m (.inl y)).mpr (by simp [m, link])).2⟩

end EHS
end

/- Some finite counting tools for restrictions, projections and partitions. -/

noncomputable section
open Finset
open scoped Classical
namespace EHS

variable {X Y D M : Type}

lemma thin [DecidableEq Y] (s : Finset X) (f : X → Y) :
    ∃ t ⊆ s, s.card ≤ t.card * (s.image f).card ∧
      ∀ x ∈ t, ∀ y ∈ t, f x = f y := by
  rcases s.eq_empty_or_nonempty with h|h
  · subst s
    exact ⟨∅, Subset.rfl, by simp⟩
  obtain ⟨y, _, hy⟩ := exists_max_image (s.image f)
    (fun z => (s.filter fun x => f x = z).card) (h.image f)
  refine ⟨s.filter (fun x => f x = y), filter_subset _ _, card_le_mul_card_image _ _ hy, ?_⟩
  intro u hu v hv
  exact (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm

lemma thick [Fintype Y] (s : Finset X) (f : X → Y) :
    ∃ t ⊆ s, s.card ≤ t.card * Fintype.card Y ∧ ∀ x ∈ t, ∀ y ∈ t, f x = f y := by
  obtain ⟨t, ht, hc, hf⟩ := thin s f
  exact ⟨t, ht, hc.trans (Nat.mul_le_mul_left _ (card_le_univ _)), hf⟩

lemma by_code [DecidableEq Y] {A : Type} [Fintype A] (s : Finset X)
    (f : X → Y) (code : X → A)
    (h : ∀ x ∈ s, ∀ y ∈ s, code x = code y → f x = f y) :
    (s.image f).card ≤ Fintype.card A := by
  have hu : ∀ y : ↥(s.image f), ∃ x ∈ s, f x = y.val := fun y => mem_image.mp y.property
  choose g hg he using hu
  rw [← Fintype.card_coe]
  apply Fintype.card_le_of_injective (fun y => code (g y))
  intro y y' eq
  exact Subtype.ext ((he y).symm.trans ((h _ (hg y) _ (hg y') eq).trans (he y')))

def part (S : Finset D) (x : D → M) := fun i : ↥S => x i.val

lemma part_iff {S : Finset D} {x y : D → M} :
    part S x = part S y ↔ ∀ i ∈ S, x i = y i :=
  ⟨fun h i hi => congrFun h ⟨i,hi⟩, fun h => funext fun i => h i i.property⟩

lemma part_bound [Fintype M] (S : Finset D) (U : Finset (D → M)) :
    (U.image (part S)).card ≤ Fintype.card M ^ S.card := by
  simpa only [Fintype.card_fun, Fintype.card_coe] using (U.image (part S)).card_le_univ

lemma part_union [DecidableEq D] (S T : Finset D) (U : Finset (D → M)) :
    (U.image (part (S ∪ T))).card ≤ (U.image (part S)).card * (U.image (part T)).card := by
  let a (u : ↥(S ∪ T) → M) (i : ↥S) := u ⟨i, mem_union_left _ i.property⟩
  let b (u : ↥(S ∪ T) → M) (i : ↥T) := u ⟨i, mem_union_right _ i.property⟩
  rw [← card_product]
  apply card_le_card_of_injOn (fun u => (a u, b u))
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨mem_image_of_mem _ hv, mem_image_of_mem _ hv⟩
  · intro x hx y hy h
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
    have hl : part S v = part S w := congrArg Prod.fst h
    have hr : part T v = part T w := congrArg Prod.snd h
    apply part_iff.mpr
    intro i hi
    exact (mem_union.mp hi).elim (part_iff.mp hl i) (part_iff.mp hr i)

lemma fixed_bound [Fintype D] [Fintype M] [DecidableEq D]
    {U : Finset (D → M)} {I : Finset D}
    (h : ∀ x ∈ U, ∀ y ∈ U, ∀ i ∈ I, x i = y i) :
    U.card * Fintype.card M ^ I.card ≤ Fintype.card M ^ Fintype.card D := by
  have hi : Set.InjOn (part (M := M) (univ \ I)) ↑U := by
    intro x hx y hy he
    funext i
    by_cases h' : i ∈ I
    · exact h x hx y hy i h'
    · exact part_iff.mp he i (mem_sdiff.mpr ⟨mem_univ _, h'⟩)
  have h' := part_bound (univ \ I) U
  rw [card_image_of_injOn hi] at h'
  refine (Nat.mul_le_mul_right _ h').trans_eq ?_
  rw [← pow_add, card_sdiff_add_card_eq_card (subset_univ I), card_univ]

lemma thin_all {R : Type} (s : Finset R) (U : Finset X) (n : ℕ)
    (P : R → Finset X → Prop)
    (down : ∀ i ∈ s, ∀ A ⊆ U, ∀ B ⊆ A, P i A → P i B)
    (step : ∀ i ∈ s, ∀ A ⊆ U, ∃ B ⊆ A, A.card ≤ B.card * n ∧ P i B) :
    ∃ B ⊆ U, U.card ≤ B.card * n ^ s.card ∧ ∀ i ∈ s, P i B := by
  induction s using Finset.induction_on with
  | empty => exact ⟨U, Subset.rfl, by simp⟩
  | @insert i s hin ih =>
    have sub : s ⊆ insert i s := subset_insert _ _
    obtain ⟨A, hA, ha, hpa⟩ := ih (fun r hr => down r (sub hr)) (fun r hr => step r (sub hr))
    obtain ⟨B, hB, hb, hpb⟩ := step i (mem_insert_self ..) A hA
    refine ⟨B, hB.trans hA, ha.trans ((Nat.mul_le_mul_right _ hb).trans_eq ?_), ?_⟩
    · rw [card_insert_of_notMem hin, pow_succ']
      exact Nat.mul_assoc _ _ _
    · intro r hr
      rcases mem_insert.mp hr with rfl|h
      · exact hpb
      · exact down r (sub h) A hA B hB (hpa r h)

end EHS
end

/-
A finite counting argument for random functions. A certificate tests a
fixed injection of positions. Its lists may depend on every untested
position. If all tests pass we can remember the tested values by their
indices in the lists, using the freed positions to store arbitrary data.
-/

noncomputable section
open Finset
open scoped Classical
namespace EHS

variable {A Q T C : Type}

def rankIn (s : Finset Q) (x : Q) : ℕ :=
  if hx : x ∈ s then (Fintype.equivFin s ⟨x,hx⟩).val else 0

lemma rankIn_lt {s : Finset Q} {x : Q} (hx : x ∈ s) : rankIn s x < s.card := by
  simp only [rankIn, dif_pos hx]
  simpa only [Fintype.card_coe] using (Fintype.equivFin s ⟨x,hx⟩).isLt

lemma rankIn_inj {s : Finset Q} {x y : Q} (hx : x ∈ s) (hy : y ∈ s)
    (h : rankIn s x = rankIn s y) : x = y := by
  simp only [rankIn, dif_pos hx, dif_pos hy] at h
  exact congrArg Subtype.val ((Fintype.equivFin s).injective (Fin.ext h))

def rewriteAt (t : T → A) (f : A → Q) (u : T → Q) (a : A) : Q :=
  if h : ∃ i, t i = a then u h.choose else f a

lemma rewriteAt_hit {t : T → A} (ht : Function.Injective t) (f : A → Q) (u : T → Q) (i : T) :
    rewriteAt t f u (t i) = u i := by
  have h : ∃ j, t j = t i := ⟨i,rfl⟩
  rw [rewriteAt, dif_pos h, ht h.choose_spec]

lemma rewriteAt_miss (t : T → A) (f : A → Q) (u : T → Q)
    (a : A) (h : ∀ i, t i ≠ a) : rewriteAt t f u a = f a := by
  rw [rewriteAt, dif_neg (not_exists.mpr h)]

theorem escape [Fintype A] [Fintype T] [Fintype Q] [Nonempty Q] [Fintype C]
    (h : ℕ) (t : C → T → A) (ht : ∀ c, Function.Injective (t c))
    (L : C → (A → Q) → T → Finset Q)
    (short : ∀ c f i, (L c f i).card ≤ h)
    (locality : ∀ c f g, (∀ a, (∀ i, t c i ≠ a) → f a = g a) → ∀ i, L c f i = L c g i)
    (bound : Fintype.card C * h ^ Fintype.card T < Fintype.card Q ^ Fintype.card T) :
    ∃ f : A → Q, ∀ c, ¬ ∀ i, f (t c i) ∈ L c f i := by
  by_contra hfail
  have fail : ∀ f : A → Q, ∃ c, ∀ i, f (t c i) ∈ L c f i := by
    simpa only [not_exists, not_forall, not_not] using hfail
  choose cert pass using fail
  let code (f : A → Q) (i : T) : Fin h :=
    ⟨rankIn (L (cert f) f i) (f (t (cert f) i)),
      (rankIn_lt (pass f i)).trans_le (short _ _ _)⟩
  let pack : ((A → Q) × (T → Q)) → ((A → Q) × C × (T → Fin h)) :=
    fun ⟨f,u⟩ => (rewriteAt (t (cert f)) f u, cert f, code f)
  have hi : Function.Injective pack := by
    rintro ⟨f,u⟩ ⟨g,v⟩ hpack
    change (_, _, _) = (_, _, _) at hpack
    obtain ⟨hf, hc, hr⟩ := show rewriteAt (t (cert f)) f u = rewriteAt (t (cert g)) g v ∧
        cert f = cert g ∧ code f = code g from by
      simpa only [pack, Prod.mk.injEq] using hpack
    rw [hc] at hf
    have he (a : A) (ha : ∀ i, t (cert g) i ≠ a) : f a = g a := by
      simpa only [rewriteAt_miss _ _ _ _ ha] using congrFun hf a
    refine Prod.ext (funext fun a => ?_) (funext fun i => ?_)
    · by_cases ha : ∃ i, t (cert g) i = a
      · obtain ⟨i, rfl⟩ := ha
        have h₁ := pass f i
        have h₂ := congrArg Fin.val (congrFun hr i)
        simp only [code, hc, locality _ _ _ he i] at h₁ h₂
        exact rankIn_inj h₁ (pass g i) h₂
      · exact he a (not_exists.mp ha)
    · simpa only [rewriteAt_hit (ht _) _ _ i] using congrFun hf (t (cert g) i)
  have hn := Fintype.card_le_of_injective pack hi
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hn
  exact (Nat.mul_lt_mul_of_pos_left bound (pow_pos Fintype.card_pos (Fintype.card A))).not_ge hn

end EHS
end

/- Keeping the squared lengths of all pair sums constant. The argument
is over the integers, using the parallelogram identity coordinatewise. -/

noncomputable section
open Finset
open scoped Classical

namespace EHS

abbrev Ink (r b : ℕ) := Fin r → Fin b

variable {r b : ℕ} {D M : Type}

def liftInk (u : Ink r b) (i : Fin r) : ℤ := (u i).val

lemma liftInk_inj : Function.Injective (liftInk (r := r) (b := b)) := by
  intro u v h
  funext i
  apply Fin.ext
  exact Int.ofNat_injective (congrFun h i)

def shade (u v : Ink r b) : Fin (r * (b+b)^2 + 1) :=
  ⟨∑ i, ((u i).val + (v i).val)^2, by
    apply Nat.lt_succ_of_le
    calc
      _ ≤ ∑ _i : Fin r, (b+b)^2 := by
        apply Finset.sum_le_sum
        intro i _
        exact Nat.pow_le_pow_left (Nat.add_le_add (u i).isLt.le (v i).isLt.le) 2
      _ = _ := by simp⟩

lemma shade_cast (u v : Ink r b) : ((shade u v).val : ℤ) =
    ∑ i, (liftInk u i + liftInk v i)^2 := by
  simp only [shade, liftInk]
  push_cast
  rfl

lemma midpoint {u v s t : Ink r b} {w : Fin r → ℤ}
    (hs : liftInk s = liftInk u + w) (ht : liftInk t = liftInk v + w)
    (h1 : shade u t = shade u v) (h2 : shade u t = shade s t) : w = 0 := by
  have hid : (2 : ℤ) * (∑ i, (w i)^2) =
      (shade u v).val + ((shade s t).val : ℤ) - 2 * (shade u t).val := by
    rw [shade_cast, shade_cast, shade_cast, hs, ht,
      mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro i _
    simp only [Pi.add_apply]
    ring
  rw [← h1, ← h2] at hid
  have h0 : ∑ i, (w i)^2 = 0 := by omega
  funext i
  have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (w j))).mp h0 i (mem_univ _)
  simpa using ha

variable [Fintype D]

def paint (F : Table D M (Ink r b)) (x : D → M)
    (p : Finset D × D × D) : Fin (r * (b+b)^2 + 1) :=
  shade (row F p.1 x p.2.1) (row F p.1 x p.2.2)

lemma coherent_of_paint (F : Table D M (Ink r b)) (p : ℕ) (V : Finset (D → M))
    (h : ∀ x ∈ V, ∀ y ∈ V, paint F x = paint F y) : coherent liftInk F p V := by
  intro x hx y hy z hz g
  by_contra! hf
  obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp hf.1
  obtain ⟨j, hj, hj'⟩ := Finset.not_subset.mp hf.2
  have hn : i ∉ agree y z :=
    fun ht => hi' (mem_agree.mpr ((mem_agree.mp hi).trans (mem_agree.mp ht)))
  have hm : j ∉ agree y z :=
    fun ht => hj' (mem_agree.mpr ((mem_agree.mp hj).trans (mem_agree.mp ht).symm))
  obtain ⟨w, hw, hshift⟩ := g.data.2.2
  let S := agree y z
  have l := congrFun (h x hx y hy) (S,i,j)
  have r' := congrFun (h x hx z hz) (S,i,j)
  simp only [paint, row_eq_on F S hi, row_eq_on F S hj] at l r'
  exact hw (midpoint (hshift i hn) (hshift j hm) l r')

lemma large_coherent [Fintype M] (F : Table D M (Ink r b)) (p : ℕ) :
    ∃ V : Finset (D → M), coherent liftInk F p V ∧
      Fintype.card M ^ Fintype.card D ≤ V.card *
        (r * (b+b)^2 + 1)^(2^Fintype.card D * (Fintype.card D * Fintype.card D)) := by
  obtain ⟨V, _, hv, hp⟩ := thick univ (paint F)
  refine ⟨V, coherent_of_paint F p V hp, ?_⟩
  simpa only [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_finset] using hv

end EHS
end

/-
A list bound for sparse sets of tuples. We remove a whole fibre at
a time. A removed fibre cannot contribute again to a list indexed by
the same coordinate and the same remaining entries.
-/

noncomputable section
open Finset
open scoped Classical
namespace EHS

variable {X D Q Y : Type}

def restEq (R : Finset D) (j : D) (u v : D → Q) : Prop :=
  ∀ i ∈ R, i ≠ j → u i = v i

lemma small_line (U : Finset X) (hne : U.Nonempty) (tag : X → D → Q)
    (h : ℕ) (R : Finset D) (hr : R.Nonempty)
    (hsmall : (U.image fun x => part R (tag x)).card ≤ h ^ R.card) :
    ∃ j ∈ R, ∃ x ∈ U,
      ((U.filter fun y => restEq R j (tag x) (tag y)).image fun y => tag y j).card ≤ h := by
  induction R using Finset.induction_on with
  | empty => exact (not_nonempty_empty hr).elim
  | @insert j S hj ih =>
    let P := U.image fun x => part (insert j S) (tag x)
    let T := U.image fun x => part S (tag x)
    have ht : T.Nonempty := hne.image _
    by_cases low : S.Nonempty ∧ T.card ≤ h ^ S.card
    · obtain ⟨i, hi, x, hx, hl⟩ := ih low.1 low.2
      refine ⟨i, mem_insert_of_mem hi, x, hx, le_trans (card_le_card (image_subset_image ?_)) hl⟩
      intro y hy
      obtain ⟨hy, he⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hy, fun k hk => he k (mem_insert_of_mem hk)⟩
    have ge : h ^ S.card ≤ T.card := by
      rcases S.eq_empty_or_nonempty with hs|hs
      · rw [card_eq_zero.mpr hs, pow_zero]
        exact ht.card_pos
      · exact (lt_of_not_ge (fun t => low ⟨hs,t⟩)).le
    let cut (p : ↥(insert j S) → Q) (i : ↥S) := p ⟨i,mem_insert_of_mem i.property⟩
    have lt : P.card < T.card * (h+1) := by
      rw [card_insert_of_notMem hj, pow_succ] at hsmall
      exact lt_of_le_of_lt (hsmall.trans (Nat.mul_le_mul_right _ ge))
        (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) ht.card_pos)
    obtain ⟨v, hv, hsize⟩ := exists_card_fiber_lt_of_card_lt_mul (f := cut) lt
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    refine ⟨j,mem_insert_self .., x, hx, le_trans ?_ (Nat.le_of_lt_succ hsize)⟩
    apply card_le_card_of_surjOn (fun t => t ⟨j,mem_insert_self ..⟩)
    intro q hq
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hq
    obtain ⟨hy, he⟩ := mem_filter.mp hy
    refine ⟨part (insert j S) (tag y), mem_filter.mpr ⟨mem_image_of_mem _ hy, ?_⟩, rfl⟩
    funext i
    exact (he i (mem_insert_of_mem i.property) (by
      intro eq
      exact hj (eq ▸ i.property))).symm

def lineKey (R : Finset D) (base : X → Y) (tag : X → D → Q) (j : D) (x y : X) : Prop :=
  base x = base y ∧ restEq R j (tag x) (tag y)

def few (R : Finset D) (base : X → Y) (tag : X → D → Q) (h : ℕ)
    (j : D) (U : Finset X) : Prop :=
  ∀ x : X, ((U.filter (lineKey R base tag j x)).image fun y => tag y j).card ≤ h

lemma few.mono {R : Finset D} {base : X → Y} {tag : X → D → Q} {h : ℕ}
    {j : D} {U V : Finset X} (hf : few R base tag h j U) (hs : V ⊆ U) :
    few R base tag h j V := by
  intro x
  exact (card_le_card (image_subset_image (filter_subset_filter _ hs))).trans (hf x)

lemma line_equiv {R : Finset D} {base : X → Y} {tag : X → D → Q}
    {j : D} {x y t : X} (hx : lineKey R base tag j x t) (hy : lineKey R base tag j y t) :
    ∀ z, lineKey R base tag j x z ↔ lineKey R base tag j y z := by
  intro z
  unfold lineKey
  rw [hx.1, hy.1]
  exact and_congr_right fun _ =>
    ⟨fun hz i hi he => (hy.2 i hi he).trans ((hx.2 i hi he).symm.trans (hz i hi he)),
     fun hz i hi he => (hx.2 i hi he).trans ((hy.2 i hi he).symm.trans (hz i hi he))⟩

lemma peel_color (R : Finset D) (hr : R.Nonempty) (base : X → Y)
    (tag : X → D → Q) (h : ℕ) (U : Finset X)
    (small : ∀ A ⊆ U, (∀ x ∈ A, ∀ y ∈ A, base x = base y) →
      (A.image fun x => part R (tag x)).card ≤ h ^ R.card) :
    ∃ f : X → ↥R, ∀ j : ↥R, few R base tag h j (U.filter fun x => f x = j) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with hu|⟨u,hu⟩
    · subst U
      exact ⟨fun _ => ⟨hr.choose, hr.choose_spec⟩, by simp [few]⟩
    let A := U.filter fun x => base x = base u
    have ha : A.Nonempty := ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
    have hs := small A (filter_subset _ _) (fun _ hx _ hy =>
      (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    obtain ⟨i, hi, x, hx, hline⟩ := small_line A ha tag h R hr hs
    obtain ⟨hxu, hx'⟩ := mem_filter.mp hx
    let k := lineKey R base tag i x
    let B := U.filter fun y => ¬k y
    have hsub : B ⊂ U := by
      refine ⟨filter_subset _ _, fun hu' => ?_⟩
      exact (mem_filter.mp (hu' hxu)).2 ⟨rfl, fun _ _ _ => rfl⟩
    obtain ⟨g,hg⟩ := ih B hsub (fun C hc => small C (hc.trans hsub.1))
    let f (y : X) : ↥R := if k y then ⟨i,hi⟩ else g y
    refine ⟨f, ?_⟩
    intro j z
    by_cases hhit : ∃ y, k y ∧ f y = j ∧ lineKey R base tag j z y
    · obtain ⟨y,hy,hyj,hzy⟩ := hhit
      rw [show f y = ⟨i,hi⟩ from if_pos hy] at hyj
      subst j
      refine le_trans (card_le_card (image_subset_image ?_)) hline
      intro w hw
      obtain ⟨hw, hz⟩ := mem_filter.mp hw
      have hk := (line_equiv hy hzy w).mpr hz
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨(mem_filter.mp hw).1, hk.1.symm.trans hx'⟩,hk.2⟩
    · refine le_trans (card_le_card (image_subset_image ?_)) (hg j z)
      intro w hw
      obtain ⟨hw, hz⟩ := mem_filter.mp hw
      obtain ⟨hwu, hfw⟩ := mem_filter.mp hw
      have hnk : ¬k w := fun hkw => hhit ⟨w,hkw,hfw,hz⟩
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_filter.mpr ⟨hwu,hnk⟩,(show f w = g w from if_neg hnk).symm.trans hfw⟩,hz⟩

lemma peel [Fintype D] (R : Finset D) (hr : R.Nonempty) (base : X → Y)
    (tag : X → D → Q) (h : ℕ) (U : Finset X)
    (small : ∀ A ⊆ U, (∀ x ∈ A, ∀ y ∈ A, base x = base y) →
      (A.image fun x => part R (tag x)).card ≤ h ^ R.card) :
    ∃ B ⊆ U, U.card ≤ B.card * Fintype.card D ∧ ∃ j ∈ R, few R base tag h j B := by
  obtain ⟨f,hf⟩ := peel_color R hr base tag h U small
  obtain ⟨B,hb,hc,he⟩ := thick U f
  rw [Fintype.card_coe] at hc
  refine ⟨B,hb,hc.trans (Nat.mul_le_mul_left _ R.card_le_univ),?_⟩
  rcases B.eq_empty_or_nonempty with h' | ⟨u,hu⟩
  · subst B
    exact ⟨hr.choose,hr.choose_spec,by simp [few]⟩
  · exact ⟨f u, (f u).property, (hf (f u)).mono
      (fun y hy => mem_filter.mpr ⟨hb hy, he y hy u hu⟩)⟩

end EHS
end

/-
Normalization by the entry at one distinguished coordinate suffices
when the alphabet can grow with the dimension fixed.
-/

noncomputable section
open Finset
open scoped Classical
namespace EHS

variable {D Q Z : Type} [Fintype D] [DecidableEq D] [AddCommGroup Z]

def sparse (D : Type) [Fintype D] [DecidableEq D] (e : Q → Z) (p h : ℕ) : Prop :=
  ∀ S : Finset D, S.card ≤ p → ∀ U : Finset (D → Q),
    (∀ u ∈ U, ∀ v ∈ U, ¬jump e S u v) →
    (U.image (part (univ \ S))).card ≤ h ^ (univ \ S).card

variable {r b : ℕ}

def delta (u v : Ink r b) (i : Fin r) : Fin (2*b) :=
  ⟨(u i).val + b - (v i).val, by have := (u i).isLt; omega⟩

lemma delta_eq {u v s t : Ink r b} (h : delta u v = delta s t) :
    liftInk s = liftInk u + (liftInk t - liftInk v) := by
  funext i
  have he := congrArg Fin.val (congrFun h i)
  simp only [liftInk, Pi.add_apply, Pi.sub_apply]
  simp only [delta] at he
  have := (v i).isLt
  have := (t i).isLt
  omega

lemma sparse_of_diff {O : Type} [Fintype O] {e : Q → Z} (he : Function.Injective e)
    (diff : Q → Q → O)
    (hd : ∀ {u v s t}, diff u v = diff s t → e s = e u + (e t - e v))
    {p h : ℕ} (hp : p < Fintype.card D)
    (cost : ∀ s, 1 ≤ s → s ≤ Fintype.card D → (Fintype.card O)^(s-1) ≤ h^s) :
    sparse D e p h := by
  intro S hS U hU
  let R := univ \ S
  obtain ⟨j,hj⟩ := outside hp hS
  have hjr : j ∈ R := mem_sdiff.mpr ⟨mem_univ _,hj⟩
  let code (u : D → Q) (i : ↥(R.erase j)) := diff (u i) (u j)
  refine le_trans (by_code U (part R) code ?_) ?_
  · intro u hu v hv heq
    let w := e (v j) - e (u j)
    have hs : ∀ i ∉ S, e (v i) = e (u i) + w := by
      intro i hi
      by_cases ht : i = j
      · subst i
        dsimp only [w]
        abel
      · exact hd (congrFun heq ⟨i, mem_erase.mpr
          ⟨ht,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩⟩)
    have hw : w = 0 := by
      by_contra hn
      exact hU u hu v hv ⟨w,hn,hs⟩
    apply part_iff.mpr
    intro i hi
    have hit := hs i (mem_sdiff.mp hi).2
    rw [hw, add_zero] at hit
    exact he hit.symm
  · rw [Fintype.card_fun, Fintype.card_coe, card_erase_of_mem hjr]
    exact cost R.card (card_pos.mpr ⟨j,hjr⟩) R.card_le_univ

lemma sparse_ink {p h : ℕ} (hp : p < Fintype.card D)
    (cost : ∀ s, 1 ≤ s → s ≤ Fintype.card D →
      ((2*b)^r)^(s-1) ≤ h^s) :
    sparse D (liftInk (r := r) (b := b)) p h := by
  apply sparse_of_diff liftInk_inj delta delta_eq hp
  simpa only [Fintype.card_fun, Fintype.card_fin] using cost

variable {p h : ℕ} {e : Q → Z} {M : Type} {F : Table D M Q}

def safeAt (e : Q → Z) (F : Table D M Q) (S : Finset D)
    (U : Finset (D → M)) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, S ⊆ agree x y → lower F S x y →
    ¬jump e S (row F S x) (row F S y)

omit [DecidableEq D] in
lemma safeAt.mono {S : Finset D} {A U : Finset (D → M)}
    (hs : safeAt e F S U) (ha : A ⊆ U) : safeAt e F S A :=
  fun x hx y hy => hs x (ha hx) y (ha hy)

lemma sparse_few {Y : Type} (hp : p < Fintype.card D) (hs : sparse D e p h)
    (S : Finset D) (hS : S.card ≤ p) (U : Finset (D → M)) (hu : safeAt e F S U)
    (base : (D → M) → Y)
    (hb : ∀ x ∈ U, ∀ y ∈ U, base x = base y → S ⊆ agree x y ∧ lower F S x y) :
    ∃ B ⊆ U, U.card ≤ B.card * Fintype.card D ∧
      ∃ j ∈ univ \ S, few (univ \ S) base (row F S) h j B := by
  obtain ⟨j,hj⟩ := outside hp hS
  refine peel (univ \ S) ⟨j,mem_sdiff.mpr ⟨mem_univ _,hj⟩⟩ base (row F S) h U ?_
  intro A ha hc
  have h0 := hs S hS (A.image (row F S))
  rw [image_image, Function.comp_def] at h0
  apply h0
  intro u h₁ v h₂
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h₁
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h₂
  obtain ⟨hxy,hl⟩ := hb x (ha hx) y (ha hy) (hc x hx y hy)
  exact hu x (ha hx) y (ha hy) hxy hl

end EHS
end

/-
A profile records all entries from all subsets of a row. For prediction
we blank out just one entry of the top row. Each such finite record can
be encoded in a common type depending on the cutoff.
-/

noncomputable section
open Finset
open scoped Classical
namespace EHS

abbrev Key (D Q : Type) [Fintype D] [Fintype Q] (p : ℕ) :=
  Fin ((Fintype.card Q ^ Fintype.card D) ^ (2^p))

variable {D M Q : Type} [Fintype D] [Fintype Q] [Nonempty Q] {p : ℕ}

def encoder {S : Finset D} (hs : S.card ≤ p) :
    (↥S.powerset → D → Q) ↪ Key D Q p :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Key, Fintype.card_fin, Fintype.card_fun, Fintype.card_coe, card_powerset]
    exact Nat.pow_le_pow_right (pow_pos Fintype.card_pos _) (Nat.pow_le_pow_right (by decide) hs)))

def profile (F : Table D M Q) (S : Finset D) (hs : S.card ≤ p) (j : Option D)
    (x : D → M) : Key D Q p :=
  encoder hs fun R i =>
    if R.val = S ∧ j = some i then Classical.arbitrary Q else row F R.val x i

lemma profile_eq {F : Table D M Q} {S : Finset D} {hs : S.card ≤ p} {j : Option D}
    {x y : D → M} (he : profile F S hs j x = profile F S hs j y)
    (R : Finset D) (hR : R ⊆ S) (i : D) (hi : ¬(R = S ∧ j = some i)) :
    row F R x i = row F R y i := by
  have ht := congrFun (congrFun ((encoder hs).injective he) ⟨R,mem_powerset.mpr hR⟩) i
  simpa only [if_neg hi] using ht

lemma profile_lower {F : Table D M Q} {S : Finset D} {hs : S.card ≤ p}
    {j : Option D} {x y : D → M} (he : profile F S hs j x = profile F S hs j y) :
    lower F S x y := by
  intro R hR
  exact funext fun i => profile_eq he R hR.1 i (fun h => hR.2 h.1.symm.subset)

lemma profile_full {F : Table D M Q} {S : Finset D} {hs : S.card ≤ p}
    {x y : D → M} (he : profile F S hs none x = profile F S hs none y) :
    row F S x = row F S y :=
  funext fun i => profile_eq he S Subset.rfl i (by simp)

lemma profile_rest [DecidableEq D] {F : Table D M Q} {S : Finset D} {hs : S.card ≤ p}
    {j : D} {x y : D → M} (he : profile F S hs (some j) x = profile F S hs (some j) y) :
    restEq (univ \ S) j (row F S x) (row F S y) :=
  fun i _ hi => profile_eq he S Subset.rfl i (fun h => hi (Option.some.inj h.2).symm)

lemma profile_local {F G : Table D M Q} {S : Finset D} {hs : S.card ≤ p} {j : D}
    (x : D → M)
    (ha : ∀ R ⊆ S, ∀ i, ¬ (R = S ∧ j = i) → F R i (x i) = G R i (x i)) :
    profile F S hs (some j) x = profile G S hs (some j) x := by
  unfold profile
  apply congrArg (encoder hs)
  funext R i
  split
  · rfl
  · next h => exact ha R (mem_powerset.mp R.property) i (fun ht => h ⟨ht.1,congrArg some ht.2⟩)

def bottomKey (F : Table D M Q) (S : Finset D) (x : D → M) :=
  (part S x, fun R : {R : Finset D // R ⊂ S} => row F R.val x)

omit [Fintype Q] [Nonempty Q] in
lemma bottomKey_eq {F : Table D M Q} {S : Finset D} {x y : D → M} :
    bottomKey F S x = bottomKey F S y ↔ S ⊆ agree x y ∧ lower F S x y := by
  simp only [bottomKey, Prod.mk.injEq, part_iff]
  exact ⟨fun h => ⟨fun i hi => mem_agree.mpr (h.1 i hi),
                   fun R hr => congrFun h.2 ⟨R,hr⟩⟩,
    fun h => ⟨fun i hi => mem_agree.mp (h.1 hi), funext fun R => h.2 R R.property⟩⟩

def targets (F : Table D M Q) (S : Finset D) (hs : S.card ≤ p) (j : D)
    (U : Finset (D → M)) (c : Key D Q p) : Finset Q :=
  (U.filter fun x => profile F S hs (some j) x = c).image (fun x => row F S x j)

lemma targets_small [DecidableEq D] {F : Table D M Q} {S : Finset D} {hs : S.card ≤ p}
    {j : D} {U : Finset (D → M)} {h : ℕ}
    (hf : few (univ \ S) (bottomKey F S) (row F S) h j U)
    (ha : ∀ x ∈ U, ∀ y ∈ U, S ⊆ agree x y) (c : Key D Q p) :
    (targets F S hs j U c).card ≤ h := by
  rcases (U.filter fun x => profile F S hs (some j) x = c).eq_empty_or_nonempty with ht | ⟨x,hx⟩
  · simp only [targets, ht, image_empty, card_empty, zero_le]
  · obtain ⟨hx,hc⟩ := mem_filter.mp hx
    refine le_trans (card_le_card (image_subset_image ?_)) (hf x)
    intro y hy
    obtain ⟨hy,hd⟩ := mem_filter.mp hy
    have he := hc.trans hd.symm
    exact mem_filter.mpr ⟨hy,bottomKey_eq.mpr ⟨ha x hx y hy,profile_lower he⟩,profile_rest he⟩

end EHS
end

/-
Choice of the tables. We only need a fixed positive exponent at a
time. Thus every subset can have its own independent row, with no
sharing. A test uses several distinct rows of the same cardinality and
several distinct inputs at a single coordinate.
-/

noncomputable section
open Finset
open scoped Classical
namespace EHS

abbrev Address (D M : Type) := Finset D × D × M

def asTable {D M Q : Type} (f : Address D M → Q) : Table D M Q :=
  fun S j u => f (S, j, u)

abbrev Predict (D Q : Type) [Fintype D] [Fintype Q] (p r : ℕ) :=
  Fin r → Key D Q p → Finset Q

abbrev Scheme (D M Q : Type) [Fintype D] [Fintype Q] (p r B : ℕ) :=
  D × (Fin r → Finset D) × (Fin B → D → M) × Predict D Q p r

variable {D M Q : Type} [Fintype D] [Fintype Q] [Nonempty Q]
  {p r B h : ℕ}

structure Valid (h : ℕ) (j : D) (S : Fin r → Finset D) (x : Fin B → D → M)
    (L : Predict D Q p r) : Prop where
  rows : Function.Injective S
  inputs : Function.Injective (fun a => x a j)
  level : ∀ i k, (S i).card = (S k).card
  cutoff : ∀ i, (S i).card ≤ p
  size : ∀ i c, (L i c).card ≤ h

def validScheme (h : ℕ) (u : Scheme D M Q p r B) : Prop :=
  Valid h u.1 u.2.1 u.2.2.1 u.2.2.2

abbrev Ticket (D M Q : Type) [Fintype D] [Fintype Q] (p r B h : ℕ) :=
  {u : Scheme D M Q p r B // validScheme h u}

def tests (c : Ticket D M Q p r B h) (i : Fin r × Fin B) : Address D M :=
  (c.val.2.1 i.1, c.val.1, c.val.2.2.1 i.2 c.val.1)

omit [Nonempty Q] in
lemma tests_inj (c : Ticket D M Q p r B h) : Function.Injective (tests c) := by
  intro i k he
  have hv := c.property
  unfold validScheme at hv
  exact Prod.ext (hv.rows (congrArg Prod.fst he)) (hv.inputs (congrArg (fun t => t.2.2) he))

def allowed (c : Ticket D M Q p r B h) (f : Address D M → Q) (i : Fin r × Fin B) :
    Finset Q :=
  c.val.2.2.2 i.1 (profile (asTable f) (c.val.2.1 i.1)
    (Valid.cutoff c.property i.1) (some c.val.1) (c.val.2.2.1 i.2))

lemma allowed_local (c : Ticket D M Q p r B h) (f g : Address D M → Q)
    (ha : ∀ a, (∀ i, tests c i ≠ a) → f a = g a) (i : Fin r × Fin B) :
    allowed c f i = allowed c g i := by
  unfold allowed
  apply congrArg (c.val.2.2.2 i.1)
  apply profile_local
  intro R hr j hn
  apply ha
  intro k hk
  have h1 : c.val.2.1 k.1 = R := congrArg Prod.fst hk
  have h2 : c.val.1 = j := congrArg (fun a => a.2.1) hk
  have hc := Valid.level c.property i.1 k.1
  rw [h1] at hc
  exact hn ⟨eq_of_subset_of_card_le hr hc.le, h2⟩

def avoidsLists (F : Table D M Q) (p r B h : ℕ) : Prop :=
  ∀ (j : D) (S : Fin r → Finset D) (x : Fin B → D → M)
    (L : Predict D Q p r) (v : Valid h j S x L),
    ¬∀ (i : Fin r) (a : Fin B),
      row F (S i) (x a) j ∈ L i (profile F (S i) (v.cutoff i) (some j) (x a))

def countTests (d m q p r B : ℕ) : ℕ :=
  d * ((2 ^ d) ^ r * ((m ^ d) ^ B * (((2 ^ q) ^ ((q ^ d) ^ (2^p))) ^ r)))

omit [Nonempty Q] in
lemma ticket_count [Fintype M] :
    Fintype.card (Ticket D M Q p r B h) ≤
      countTests (Fintype.card D) (Fintype.card M) (Fintype.card Q) p r B := by
  refine le_trans (Fintype.card_subtype_le _) ?_
  simp only [Scheme, Predict, Key, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_finset, countTests, le_refl]

theorem choose_table [Fintype M]
    (bound : countTests (Fintype.card D) (Fintype.card M) (Fintype.card Q) p r B *
      h ^ (r * B) < Fintype.card Q ^ (r * B)) :
    ∃ F : Table D M Q, avoidsLists F p r B h := by
  have hb : Fintype.card (Ticket D M Q p r B h) * h ^ Fintype.card (Fin r × Fin B)
      < Fintype.card Q ^ Fintype.card (Fin r × Fin B) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ ticket_count) bound
  obtain ⟨f,hf⟩ := escape h tests tests_inj allowed
    (fun c _ i => Valid.size c.property i.1 _) allowed_local hb
  refine ⟨asTable f, ?_⟩
  intro j S x L v hit
  exact hf ⟨(j,S,x,L),v⟩ (fun i => hit i.1 i.2)

end EHS
end

/- A large family of rows in a block forces a short list of possible
values at one coordinate, given the rest of that block. -/

noncomputable section
open Finset
open scoped Classical
namespace EHS

lemma indexed {X : Type} {s : Finset X} {n : ℕ} (hn : n ≤ s.card) :
    ∃ f : Fin n → X, Function.Injective f ∧ ∀ i, f i ∈ s := by
  obtain ⟨f,hf⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin n)
    (le_trans (Fintype.card_fin n).le hn)
  exact ⟨f, f.injective, fun i => hf ⟨i,rfl⟩⟩

lemma distinct_inputs {X Y : Type} [DecidableEq Y] (U : Finset X) (f : X → Y)
    {n : ℕ} (hn : n ≤ (U.image f).card) :
    ∃ g : Fin n → X, (∀ i, g i ∈ U) ∧ Function.Injective (fun i => f (g i)) := by
  obtain ⟨u,hu,hm⟩ := indexed hn
  choose g hg he using fun i => mem_image.mp (hm i)
  exact ⟨g,hg,fun i j hij => hu ((he i).symm.trans (hij.trans (he j)))⟩

variable {D M Q Z : Type} [Fintype D] [DecidableEq D] [Fintype Q] [Nonempty Q]
  [AddCommGroup Z] {p r B h : ℕ} {F : Table D M Q} {e : Q → Z}

def fixedOn (I : Finset D) (U : Finset (D → M)) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ i ∈ I, x i = y i

def narrow (A : Finset D) (j : D) (B : ℕ) (U : Finset (D → M)) : Prop :=
  ∀ V ⊆ U, (∀ x ∈ V, ∀ y ∈ V, restEq A j x y) → (V.image fun x => x j).card ≤ B

omit [Fintype D] [DecidableEq D] in
lemma narrow.mono {A : Finset D} {j : D} {U V : Finset (D → M)}
    (hu : narrow A j B U) (hv : V ⊆ U) : narrow A j B V :=
  fun W hw => hu W (hw.trans hv)

lemma narrow_by_rows (ht : avoidsLists F p r B h) (U : Finset (D → M))
    (I A : Finset D) (hI : fixedOn I U) (j : D) (S : Fin r → Finset D)
    (hs : Function.Injective S)
    (hc : ∀ i k, (S i).card = (S k).card) (hp : ∀ i, (S i).card ≤ p)
    (hA : ∀ i, S i ⊆ I ∪ A) (hj : ∀ i, j ∉ S i)
    (hf : ∀ i, few (univ \ S i) (bottomKey F (S i)) (row F (S i)) h j U) :
    narrow A j B U := by
  intro V hv he
  by_contra! hsize
  obtain ⟨x,hx,hinj⟩ := distinct_inputs V (fun x => x j) hsize.le
  let L : Predict D Q p r := fun i => targets F (S i) (hp i) j V
  have size (i : Fin r) (c : Key D Q p) : (L i c).card ≤ h := by
    apply targets_small ((hf i).mono hv)
    intro u hu v hv' k hk
    apply mem_agree.mpr
    rcases mem_union.mp (hA i hk) with h₁|h₂
    · exact hI _ (hv hu) _ (hv hv') _ h₁
    · exact he u hu v hv' k h₂ (by rintro rfl; exact hj i hk)
  apply ht j S x L ⟨hs,hinj,hc,hp,size⟩
  intro i a
  exact mem_image_of_mem _ (mem_filter.mpr ⟨hx a, rfl⟩)

def forces (A I : Finset D) (B : ℕ) (U : Finset (D → M)) : Prop :=
  ∃ j ∉ I, narrow A j B U

omit [Fintype D] [DecidableEq D] in
lemma forces.mono {A I : Finset D} {U V : Finset (D → M)}
    (hu : forces A I B U) (hv : V ⊆ U) : forces A I B V := by
  obtain ⟨j,hj,h⟩ := hu
  exact ⟨j,hj,h.mono hv⟩

theorem narrow_block (hp : p < Fintype.card D) (hr : 0 < r)
    (hs : sparse D e p h) (ht : avoidsLists F p r B h)
    (I A : Finset D) (U : Finset (D → M)) (hI : fixedOn I U)
    (rows : Finset (Finset D)) (many : Fintype.card D * r ≤ rows.card)
    (level : ∀ S ∈ rows, ∀ T ∈ rows, S.card = T.card)
    (cut : ∀ S ∈ rows, S.card ≤ p)
    (loc : ∀ S ∈ rows, I ⊆ S ∧ S ⊆ I ∪ A)
    (hu : ∀ S ∈ rows, safeAt e F S U) :
    ∃ V ⊆ U, U.card ≤ V.card * Fintype.card D ^ (2^Fintype.card D) ∧
      forces A I B V := by
  let P (S : Finset D) (V : Finset (D → M)) :=
    ∃ j ∈ univ \ S, few (univ \ S) (bottomKey F S) (row F S) h j V
  have down : ∀ S ∈ rows, ∀ W ⊆ U, ∀ V ⊆ W, P S W → P S V := by
    rintro S _ W _ V hv ⟨j,hj,hf⟩
    exact ⟨j,hj,hf.mono hv⟩
  have step : ∀ S ∈ rows, ∀ W ⊆ U, ∃ V ⊆ W, W.card ≤ V.card * Fintype.card D ∧ P S V := by
    intro S hS W hw
    exact sparse_few hp hs S (cut _ hS) W ((hu _ hS).mono hw) (bottomKey F S)
      (fun _ _ _ _ he => bottomKey_eq.mp he)
  have hd : 0 < Fintype.card D := lt_of_le_of_lt (Nat.zero_le p) hp
  let _ : Nonempty D := Fintype.card_pos_iff.mp hd
  obtain ⟨V, hv, hsize, hprop⟩ := thin_all rows U (Fintype.card D) P down step
  have hc := rows.card_le_univ
  rw [Fintype.card_finset] at hc
  refine ⟨V,hv,hsize.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd hc)),?_⟩
  unfold P at hprop
  choose! col hcol hm using hprop
  obtain ⟨j, _, hcount⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := rows) (t := univ) (f := col) (n := r) (fun _ _ => mem_univ _) univ_nonempty
      (by rw [card_univ]; exact many)
  obtain ⟨S,hinj,hmem⟩ := indexed hcount
  have hrow (i : Fin r) : S i ∈ rows := (mem_filter.mp (hmem i)).1
  have heq (i : Fin r) : col (S i) = j := (mem_filter.mp (hmem i)).2
  have hj (i : Fin r) : j ∉ S i := by
    rw [← heq i]
    exact (mem_sdiff.mp (hcol _ (hrow i))).2
  have hnot : j ∉ I := fun hji => hj ⟨0,hr⟩ ((loc _ (hrow ⟨0,hr⟩)).1 hji)
  refine ⟨j,hnot,narrow_by_rows ht V I A
    (fun _ hx _ hy => hI _ (hv hx) _ (hv hy)) j S hinj
    (fun i k => level _ (hrow i) _ (hrow k)) (fun i => cut _ (hrow i))
    (fun i => (loc _ (hrow i)).2) hj ?_⟩
  intro i
  rw [← heq i]
  exact hm _ (hrow i)

end EHS
end

/- Fixing coordinates of high multiplicity, with a budget for the
number fixed and the total number of discarded vertices. -/

noncomputable section
open Finset
open scoped Classical
namespace EHS

variable {X Y : Type}

lemma union_estimate [DecidableEq Y] (s : Finset X) (f : X → Finset Y)
    {N w : ℕ} (hf : ∀ i ∈ s, (f i).card * N ≤ w) :
    (s.biUnion f).card * N ≤ s.card * w := by
  refine (Nat.mul_le_mul_right N card_biUnion_le).trans ?_
  rw [Finset.sum_mul]
  simpa only [smul_eq_mul] using sum_le_card_nsmul _ _ _ hf

lemma after_deletion [DecidableEq X] {U bad : Finset X} {n c : ℕ}
    (hu : n ≤ U.card * c) (hb : bad.card * (2*c) ≤ n) :
    n ≤ (U \ bad).card * (2*c) := by
  have h := hu.trans (Nat.mul_le_mul_right c (card_le_card_sdiff_add_card (s:=U) (t:=bad)))
  rw [add_mul] at h
  rw [mul_left_comm] at hb ⊢
  omega

lemma representatives (U : Finset X) [Fintype Y] (f : X → Y) :
    ∃ A ⊆ U, A.card ≤ Fintype.card Y ∧ ∀ x ∈ U, ∃ y ∈ A, f y = f x := by
  choose g hg he using (fun y : ↥(U.image f) => mem_image.mp y.property)
  refine ⟨univ.image g, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact hg y
  · refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_coe]
    exact card_le_univ _
  · intro x hx
    let t : ↥(U.image f) := ⟨f x, mem_image_of_mem _ hx⟩
    exact ⟨g t,mem_image_of_mem _ (mem_univ _),he t⟩

variable {D M : Type} [Fintype D] [DecidableEq D] [Fintype M]

def light (I : Finset D) (U : Finset (D → M)) (B : ℕ) : Prop :=
  ∀ j ∉ I, ∀ t, (U.filter fun x => x j = t).card * B^4 ≤ U.card

omit [Fintype M] in
lemma fix_frequent (W : Finset (D → M)) (B : ℕ) :
    ∃ I : Finset D, ∃ U ⊆ W, fixedOn I U ∧
      W.card ≤ U.card * (B^4)^I.card ∧ light I U B := by
  let T : Finset (Finset D) := univ.filter fun I =>
    ∃ U ⊆ W, fixedOn I U ∧ W.card ≤ U.card * (B^4)^I.card
  have he : ∅ ∈ T := by
    refine mem_filter.mpr ⟨mem_univ _, W, Subset.rfl, ?_⟩
    simp [fixedOn]
  obtain ⟨I,hI,hmax⟩ := exists_max_image T Finset.card ⟨_,he⟩
  obtain ⟨U,hU,hf,hs⟩ := (mem_filter.mp hI).2
  refine ⟨I,U,hU,hf,hs,?_⟩
  intro j hj t
  let V := U.filter fun x => x j = t
  by_contra! hbig
  have hnew : insert j I ∈ T := by
    refine mem_filter.mpr ⟨mem_univ _,V,(filter_subset _ _).trans hU,?_,?_⟩
    · intro x hx y hy i hi
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      obtain ⟨hy,he'⟩ := mem_filter.mp hy
      rcases mem_insert.mp hi with rfl|hi
      · exact he.trans he'.symm
      · exact hf x hx y hy i hi
    · rw [card_insert_of_notMem hj, pow_succ', ← mul_assoc]
      exact hs.trans (Nat.mul_le_mul_right _ hbig.le)
  have := hmax _ hnew
  rw [card_insert_of_notMem hj] at this
  omega

lemma fixed_cost {B k : ℕ} (hb : 1 < B) (hk : 1 ≤ k)
    (hm : Fintype.card M = B^(20*k)) {I : Finset D}
    {W U : Finset (D → M)} (hf : fixedOn I U)
    (hs : W.card ≤ U.card * (B^4)^I.card)
    (hw : Fintype.card M ^ Fintype.card D ≤ W.card * Fintype.card M ^ (2*k)) :
    I.card ≤ 3*k ∧ W.card ≤ U.card * Fintype.card M := by
  let m := Fintype.card M
  let d := Fintype.card D
  have hpos : 0 < m := by dsimp [m]; rw [hm]; exact pow_pos (by omega) _
  have he : m^d * m^I.card ≤ m^d * (m^(2*k) * (B^4)^I.card) := by
    calc
      _ ≤ (U.card * (B^4)^I.card * m^(2*k)) * m^I.card :=
        Nat.mul_le_mul_right _ (hw.trans (Nat.mul_le_mul_right _ hs))
      _ = (U.card * m^I.card) * (m^(2*k) * (B^4)^I.card) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (fixed_bound hf)
  have hh := Nat.le_of_mul_le_mul_left he (pow_pos hpos _)
  dsimp only [m] at hh
  rw [hm, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add] at hh
  have hi := (Nat.pow_le_pow_iff_right hb).mp hh
  have hc : I.card ≤ 3*k := by
    by_contra! ht
    nlinarith [Nat.mul_le_mul hk ht.le, Nat.mul_le_mul_left k ht,
      Nat.mul_le_mul_right I.card hk, Nat.mul_le_mul_left k hk]
  refine ⟨hc, hs.trans (Nat.mul_le_mul_left _ ?_)⟩
  rw [hm, ← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

end EHS
end

/- Removing the non-neighbours of a bounded collection of representatives.
Each relevant row gains at most five new coordinates. -/

noncomputable section
open Finset
open scoped Classical
namespace EHS

variable {D M Q Z : Type} [Fintype D] [DecidableEq D] [Fintype M] [Fintype Q]
  [Nonempty Q] [AddCommGroup Z] {p B : ℕ} {F : Table D M Q} {e : Q → Z}

def missing (e : Q → Z) (F : Table D M Q) (p : ℕ)
    (W : Finset (D → M)) (x : D → M) : Finset (D → M) :=
  W.filter (gap e F p x)

def rejected (e : Q → Z) (F : Table D M Q) (U : Finset (D → M))
    (S : Finset D) : Finset (D → M) :=
  U.filter (fun y => ∃ x ∈ U, S ⊆ agree x y ∧ lower F S x y ∧
    jump e S (row F S x) (row F S y))

lemma rejected_cost {W U : Finset (D → M)} {I S : Finset D} {N : ℕ}
    (hM : 1 ≤ Fintype.card M) (hB : Fintype.card (Key D Q p) ≤ B)
    (hW : ∀ x ∈ W, (missing e F p W x).card * N ≤ W.card)
    (hu : U ⊆ W) (hI : fixedOn I U) (hs : S.card ≤ p) (ha : (S \ I).card ≤ 5) :
    (rejected e F U S).card * N ≤ Fintype.card M ^ 5 * B * W.card := by
  let key (x : D → M) := (part (S \ I) x, profile F S hs none x)
  obtain ⟨A,hA,hc,hkey⟩ := representatives U key
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe] at hc
  have hcount := hc.trans (Nat.mul_le_mul (Nat.pow_le_pow_right hM ha) hB)
  have sub : rejected e F U S ⊆ A.biUnion (missing e F p W) := by
    intro y hy
    obtain ⟨hy,x,hx,hsxy,hl,hj⟩ := mem_filter.mp hy
    obtain ⟨z,hz,he⟩ := hkey x hx
    have hzx : S ⊆ agree z x := by
      intro i hi
      apply mem_agree.mpr
      by_cases hi' : i ∈ I
      · exact hI z (hA hz) x hx i hi'
      · exact part_iff.mp (congrArg Prod.fst he) i (mem_sdiff.mpr ⟨hi,hi'⟩)
    have hp : profile F S hs none z = profile F S hs none x := congrArg Prod.snd he
    refine mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hu hy, S,hs,?_,?_,?_⟩⟩
    · intro i hi
      exact mem_agree.mpr ((mem_agree.mp (hzx hi)).trans (mem_agree.mp (hsxy hi)))
    · exact fun R hr => (profile_lower hp R hr).trans (hl R hr)
    · rw [profile_full hp]
      exact hj
  exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans
    ((union_estimate _ _ (fun x hx => hW x (hu (hA hx)))).trans (Nat.mul_le_mul_right _ hcount))

lemma rejection_ratio {n d m B w u : ℕ} (hd : 2 * 2^d ≤ m)
    (hm : 1 ≤ m) (hb : B ≤ m) (hw : w ≤ u*m) (hc : n * m^10 ≤ 2^d * (m^5 * B * w)) :
    n * 2 ≤ u := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hm 10)
  calc
    _ = 2 * (n * m^10) := by ring
    _ ≤ 2 * (2^d * (m^5 * B * w)) := Nat.mul_le_mul_left _ hc
    _ ≤ 2 * (2^d * (m^5 * m * (u*m))) := by gcongr
    _ = (2 * 2^d) * m^7 * u := by ring
    _ ≤ m * m^7 * u := by gcongr
    _ = u * m^8 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm (by decide))

lemma clean_rows {W U : Finset (D → M)} {I : Finset D}
    (hd : 2 * 2^Fintype.card D ≤ Fintype.card M) (hm : 1 ≤ Fintype.card M)
    (hb : B ≤ Fintype.card M) (hB : Fintype.card (Key D Q p) ≤ B)
    (hW : ∀ x ∈ W, (missing e F p W x).card * Fintype.card M ^ 10 ≤ W.card)
    (hu : U ⊆ W) (hI : fixedOn I U) (hw : W.card ≤ U.card * Fintype.card M) :
    ∃ V ⊆ U, U.card ≤ V.card * 2 ∧
      ∀ S : Finset D, S.card ≤ p → (S \ I).card ≤ 5 → safeAt e F S V := by
  let rows : Finset (Finset D) := univ.filter (fun S => S.card ≤ p ∧ (S \ I).card ≤ 5)
  let bad := rows.biUnion (rejected e F U)
  have hr : rows.card ≤ 2^Fintype.card D := by
    simpa only [Fintype.card_finset] using rows.card_le_univ
  have hs : bad.card * Fintype.card M^10 ≤ 2^Fintype.card D *
      (Fintype.card M ^ 5 * B * W.card) := by
    refine le_trans (union_estimate _ _ ?_) (Nat.mul_le_mul_right _ hr)
    intro S hS
    obtain ⟨_, h1, h2⟩ := mem_filter.mp hS
    exact rejected_cost hm hB hW hu hI h1 h2
  have hn := rejection_ratio hd hm hb hw hs
  refine ⟨U \ bad, sdiff_subset, ?_, ?_⟩
  · have h := card_le_card_sdiff_add_card (s := U) (t := bad)
    omega
  · intro S hS hdif x hx y hy hxy hl hj
    obtain ⟨hy,hout⟩ := mem_sdiff.mp hy
    have hs' : S ∈ rows := mem_filter.mpr ⟨mem_univ _, hS,hdif⟩
    exact hout (mem_biUnion.mpr ⟨S,hs',mem_filter.mpr
      ⟨hy, x, (mem_sdiff.mp hx).1, hxy, hl, hj⟩⟩)

end EHS
end

/-
If a block determines a short list at a coordinate outside it, then,
apart from a bounded number of exceptional values of that coordinate,
fixing it saves a factor of at least B squared on the block.
-/

noncomputable section
open Finset
open scoped Classical

namespace EHS

variable {D M : Type} [DecidableEq D] [Fintype M] {U V : Finset (D → M)}
  {A : Finset D} {j : D} {B : ℕ}

def pairsAt (U : Finset (D → M)) (A : Finset D) (j : D) :=
  U.image (fun x => (part A x, x j))

lemma pair_bound (hn : narrow A j B U) (C : Finset D)
    (hc : ∀ i ∈ A, i ≠ j → i ∈ C) :
    (pairsAt U C j).card ≤ B * Fintype.card M^C.card := by
  have hcard : (univ : Finset (↥C → M)).card = Fintype.card M ^ C.card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_coe]
  rw [← hcard]
  apply card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun _ _ => mem_univ _)
  intro a _
  let W := U.filter fun x => part C x = a
  have hw : ∀ x ∈ W, ∀ y ∈ W, restEq A j x y := by
    intro x hx y hy i hi ne
    have he := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    exact part_iff.mp he i (hc i hi ne)
  refine le_trans ?_ (hn W (filter_subset _ _) hw)
  apply card_le_card_of_injOn Prod.snd
  · intro z hz
    obtain ⟨hz,h⟩ := mem_filter.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩,rfl⟩
  · intro x hx y hy he
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he

def heavyValues (U : Finset (D → M)) (A : Finset D) (j : D) (B : ℕ) : Finset M :=
  univ.filter fun t =>
    Fintype.card M^A.card < ((pairsAt U A j).filter fun z => z.2 = t).card * B^2

lemma heavy_count (hm : 0 < Fintype.card M) (hn : narrow A j B U) :
    (heavyValues U A j B).card ≤ B^3 := by
  let H := heavyValues U A j B
  let P := pairsAt U A j
  have hsum : (∑ t ∈ H, (P.filter fun z => z.2 = t).card) ≤ P.card := by
    rw [sum_card_fiberwise_eq_card_filter P H Prod.snd]
    exact card_filter_le _ _
  have hp : P.card ≤ B * Fintype.card M^A.card := pair_bound hn A (fun _ hi _ => hi)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hm A.card)
  calc
    _ = ∑ _t ∈ H, Fintype.card M^A.card := by simp [H]
    _ ≤ ∑ t ∈ H, (P.filter fun z => z.2 = t).card * B^2 :=
      sum_le_sum (fun _ ht => (mem_filter.mp ht).2.le)
    _ ≤ (B * Fintype.card M ^ A.card) * B^2 := by
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right _ (hsum.trans hp)
    _ = _ := by ring

def saving (A : Finset D) (j : D) (B : ℕ) (V : Finset (D → M)) : Prop :=
  ∀ W ⊆ V, (j ∉ A → ∀ x ∈ W, ∀ y ∈ W, x j = y j) →
    (W.image (part A)).card * B^2 ≤ Fintype.card M^A.card

lemma internal_saving (hm : B^3 ≤ Fintype.card M) (hj : j ∈ A) (hn : narrow A j B U) :
    (U.image (part A)).card * B^2 ≤ Fintype.card M^A.card := by
  have hc : (U.image (part A)).card ≤ (pairsAt U (A.erase j) j).card := by
    let rebuild (z : (↥(A.erase j) → M) × M) (i : ↥A) :=
      if hi : i.val = j then z.2 else z.1 ⟨i.val, mem_erase.mpr ⟨hi,i.property⟩⟩
    apply card_le_card_of_surjOn rebuild
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    refine ⟨(part (A.erase j) x,x j),mem_image_of_mem _ hx,?_⟩
    funext i
    dsimp [rebuild,part]
    split
    · next h => rw [h]
    · rfl
  have hp := pair_bound hn (A.erase j) (fun i hi ne => mem_erase.mpr ⟨ne,hi⟩)
  calc
    _ ≤ (B * Fintype.card M^(A.erase j).card) * B^2 := Nat.mul_le_mul_right _ (hc.trans hp)
    _ = Fintype.card M^(A.erase j).card * B^3 := by ring
    _ ≤ Fintype.card M^(A.erase j).card * Fintype.card M := Nat.mul_le_mul_left _ hm
    _ = _ := by rw [← pow_succ, card_erase_add_one hj]

lemma saving_after (hm : B^3 ≤ Fintype.card M) (hn : narrow A j B U) (hv : V ⊆ U)
    (hok : ∀ x ∈ V, x j ∉ heavyValues U A j B) : saving A j B V := by
  intro W hw he
  by_cases hj : j ∈ A
  · exact internal_saving hm hj (hn.mono (hw.trans hv))
  rcases W.eq_empty_or_nonempty with h0|⟨x,hx⟩
  · simp [h0]
  have hl : ((pairsAt U A j).filter fun z => z.2 = x j).card * B^2 ≤ Fintype.card M^A.card := by
    by_contra! hbad
    exact hok _ (hw hx) (mem_filter.mpr ⟨mem_univ _,hbad⟩)
  refine le_trans (Nat.mul_le_mul_right _ ?_) hl
  apply card_le_card_of_surjOn Prod.fst
  intro u hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
  exact ⟨(part A y,y j),mem_filter.mpr ⟨mem_image_of_mem _ (hv (hw hy)),he hj y hy x hx⟩,rfl⟩

lemma discard_heavy {I : Finset D} (hm : 0 < Fintype.card M)
    (hn : narrow A j B V) (hl : light I U B) (hj : j ∉ I) (hb : 0 < B) :
    (U.filter fun x => x j ∈ heavyValues V A j B).card * B ≤ U.card := by
  let H := heavyValues V A j B
  have hs : (U.filter fun x => x j ∈ H).card * B^4 ≤ H.card * U.card := by
    rw [← sum_card_fiberwise_eq_card_filter, Finset.sum_mul]
    simpa only [smul_eq_mul] using sum_le_card_nsmul H
      (fun t => (U.filter fun x => x j = t).card * B^4) U.card (fun t _ => hl j hj t)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hb 3)
  calc
    _ = (U.filter fun x => x j ∈ H).card * B^4 := by unfold H; ring
    _ ≤ H.card * U.card := hs
    _ ≤ _ := Nat.mul_le_mul_right _ (heavy_count hm hn)

end EHS
end

/- Avoiding dependencies between the blocks being counted. A map on
the set of blocks gives a directed graph of outdegree one. Repeatedly
take a vertex of indegree at most one and delete it and its neighbours. -/

noncomputable section
open Finset
open scoped Classical

namespace EHS

variable {T : Type} [DecidableEq T]

lemma independent_third (f : T → T) (s : Finset T) :
    ∃ A ⊆ s, s.card ≤ 3 * A.card ∧ ∀ i ∈ A, f i ∈ A → f i = i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h0|hne
    · subst s
      exact ⟨∅,Subset.rfl,by simp⟩
    obtain ⟨i,hi,hfew⟩ := exists_card_fiber_lt_of_card_lt_mul
      (s := s) (t := s) (f := f) (n := 2) (by have := hne.card_pos; omega)
    let F := s.filter fun j => f j = i
    let bad := insert i (insert (f i) F)
    have hbad : bad.card ≤ 3 := by
      have h1 := card_insert_le i (insert (f i) F)
      have h2 := card_insert_le (f i) F
      change F.card < 2 at hfew
      unfold bad
      omega
    have hsub : s \ bad ⊂ s := by
      refine ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hi)).2 ?_⟩
      exact mem_insert_self ..
    obtain ⟨A,ha,hs,he⟩ := ih _ hsub
    have hn (j : T) (hj : j ∈ A) : j ∉ bad := (mem_sdiff.mp (ha hj)).2
    have hin : i ∉ A := fun h => hn _ h (mem_insert_self ..)
    refine ⟨insert i A, insert_subset hi (ha.trans hsub.1), ?_, ?_⟩
    · rw [card_insert_of_notMem hin]
      have := card_le_card_sdiff_add_card (s:=s) (t:=bad)
      omega
    · intro j hj hk
      rcases mem_insert.mp hj with rfl|hj
      · rcases mem_insert.mp hk with heq|h
        · exact heq
        · exact (hn _ h (mem_insert_of_mem (mem_insert_self ..))).elim
      · rcases mem_insert.mp hk with heq|h
        · exact (hn _ hj (mem_insert_of_mem (mem_insert_of_mem
            (mem_filter.mpr ⟨(ha.trans hsub.1) hj,heq⟩)))).elim
        · exact he _ hj h

variable {D M : Type} [Fintype D] [DecidableEq D] [Fintype M]

def block (g : D → T) (a : T) := univ.filter fun i => g i = a

omit [DecidableEq D] in
@[simp] lemma mem_block {g : D → T} {i : D} {a : T} : i ∈ block g a ↔ g i = a := by
  simp [block]

lemma count_parts (g : D → T) (A : Finset T) (V : Finset (D → M)) (B : ℕ)
    (hs : ∀ a ∈ A, (V.image (part (block g a))).card * B^2 ≤
      Fintype.card M ^ (block g a).card) :
    (V.image (part (A.biUnion (block g)))).card * (B^2)^A.card ≤
      Fintype.card M ^ (A.biUnion (block g)).card := by
  induction A using Finset.induction_on with
  | empty =>
    rw [biUnion_empty,card_empty,pow_zero,mul_one]
    simpa only [card_empty] using part_bound (∅ : Finset D) V
  | @insert a s ha ih =>
    have disj : Disjoint (block g a) (s.biUnion (block g)) := by
      rw [disjoint_left]
      intro i hi hmem
      obtain ⟨b,hb,hb'⟩ := mem_biUnion.mp hmem
      exact ha (((mem_block.mp hb').symm.trans (mem_block.mp hi)) ▸ hb)
    have hleft := hs a (mem_insert_self ..)
    have hright := ih (fun b hb => hs b (mem_insert_of_mem hb))
    rw [biUnion_insert, card_insert_of_notMem ha, pow_succ', card_union_of_disjoint disj, pow_add]
    refine le_trans (Nat.mul_le_mul_right _ (part_union _ _ _)) ?_
    rw [mul_mul_mul_comm]
    exact Nat.mul_le_mul hleft hright

lemma count_selected (g : D → T) (A : Finset T) (j : T → D) (V : Finset (D → M)) (B : ℕ)
    (ha : ∀ a ∈ A, g (j a) ∈ A → g (j a) = a)
    (hs : ∀ a ∈ A, saving (block g a) (j a) B V) :
    V.card * (B^2)^A.card ≤ Fintype.card M ^ Fintype.card D := by
  let K := A.biUnion (block g)
  let C := univ \ K
  obtain ⟨W,hw,hc,he⟩ := thin V (part C)
  have same (x : D → M) (hx : x ∈ W) (y : D → M) (hy : y ∈ W) (i : D)
      (hi : i ∉ K) : x i = y i :=
    part_iff.mp (he x hx y hy) i (mem_sdiff.mpr ⟨mem_univ _,hi⟩)
  have hin : Set.InjOn (part (M := M) K) ↑W := by
    intro x hx y hy h
    funext i
    by_cases hi : i ∈ K
    · exact part_iff.mp h i hi
    · exact same x hx y hy i hi
  have hparts : W.card * (B^2)^A.card ≤ Fintype.card M ^ K.card := by
    rw [← card_image_of_injOn hin]
    apply count_parts
    intro a haa
    apply hs a haa W hw
    intro hja x hx y hy
    apply same x hx y hy
    intro hmem
    obtain ⟨b,hb,hb'⟩ := mem_biUnion.mp hmem
    exact hja (mem_block.mpr (ha _ haa ((mem_block.mp hb').symm ▸ hb)))
  calc
    _ ≤ W.card * Fintype.card M^C.card * (B^2)^A.card :=
      Nat.mul_le_mul_right _ (hc.trans (Nat.mul_le_mul_left _ (part_bound C V)))
    _ = Fintype.card M^C.card * (W.card * (B^2)^A.card) := by ring
    _ ≤ Fintype.card M^C.card * Fintype.card M^K.card := Nat.mul_le_mul_left _ hparts
    _ = _ := by
      unfold C
      rw [← pow_add,card_sdiff_add_card_eq_card (subset_univ K),card_univ]

lemma keep_savings [Fintype T] (g : D → T) (I : Finset D) (U V : Finset (D → M))
    (B c : ℕ) (hb : 0 < B) (hm : B^3 ≤ Fintype.card M)
    (hh : Fintype.card T * (2*c) ≤ B) (hl : light I U B)
    (hvu : V ⊆ U) (hv : U.card ≤ V.card*c)
    (hf : ∀ a, forces (block g a) I B V) :
    ∃ W ⊆ V, ∃ j : T → D, U.card ≤ W.card * (2*c) ∧
      ∀ a, saving (block g a) (j a) B W := by
  choose j hj hn using hf
  let bad (a : T) := U.filter fun x => x (j a) ∈ heavyValues V (block g a) (j a) B
  let E := univ.biUnion bad
  have hmp : 0 < Fintype.card M := (pow_pos hb 3).trans_le hm
  have he : E.card * B ≤ Fintype.card T * U.card := by
    rw [← card_univ]
    exact union_estimate _ _ (fun a _ => discard_heavy hmp (hn a) hl (hj a) hb)
  have hs : E.card * (2*c) ≤ U.card := by
    apply Nat.le_of_mul_le_mul_right _ hb
    calc
      _ = E.card * B * (2*c) := by ring
      _ ≤ Fintype.card T * U.card * (2*c) := Nat.mul_le_mul_right _ he
      _ = U.card * (Fintype.card T * (2*c)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hh
  refine ⟨V \ E,sdiff_subset,j,after_deletion hv hs,?_⟩
  intro a
  apply saving_after hm (hn a) sdiff_subset
  intro x hx ht
  obtain ⟨hx,he'⟩ := mem_sdiff.mp hx
  exact he' (mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨hvu hx, ht⟩⟩)

end EHS
end

/- A grid of coordinates. In each block use one slot from each of
five lanes. Slots already used by fixed coordinates can be omitted. -/

noncomputable section
open Finset
open scoped Classical
namespace EHS

def plenty {D T : Type} [Fintype D] [DecidableEq D] [DecidableEq T]
    (g : D → T) (k p r : ℕ) : Prop :=
  ∀ I : Finset D, I.card ≤ 3*k → ∀ a : T,
    ∃ R : Finset (Finset D), Fintype.card D * r ≤ R.card ∧
    (∀ S ∈ R, ∀ Y ∈ R, S.card = Y.card) ∧
    (∀ S ∈ R, S.card ≤ p) ∧
    (∀ S ∈ R, I ⊆ S ∧ S ⊆ I ∪ block g a) ∧
    (∀ S ∈ R, (S \ I).card ≤ 5)

abbrev Grid (t w : ℕ) := Fin t × Fin 5 × Fin (2*w)

lemma grid_card (t w : ℕ) : Fintype.card (Grid t w) = (10*t)*w := by
  simp only [Grid, Fintype.card_prod, Fintype.card_fin]
  ring

lemma grid_plenty {k t w r : ℕ} (hw : 3*k ≤ w)
    (hc : Fintype.card (Grid t w) * r ≤ w^5) :
    plenty (Prod.fst : Grid t w → Fin t) k (3*k+5) r := by
  intro I hi a
  let bad := I.image (fun i => i.2.2)
  have hb : bad.card ≤ w := card_image_le.trans (hi.trans hw)
  have hgood : w ≤ (univ \ bad).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨u,hu,hfree⟩ := indexed hgood
  let slot (f : Fin 5 → Fin w) (i : Fin 5) : Grid t w := (a,i,u (f i))
  let J (f : Fin 5 → Fin w) := univ.image (slot f)
  let S (f : Fin 5 → Fin w) := I ∪ J f
  have hn (f : Fin 5 → Fin w) (i : Fin 5) : slot f i ∉ I := by
    intro hx
    exact (mem_sdiff.mp (hfree (f i))).2 (mem_image_of_mem _ hx)
  have he (f : Fin 5 → Fin w) : (S f).card = I.card + 5 := by
    have hdis : Disjoint I (J f) := by
      rw [disjoint_left]
      intro j hj hj'
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj'
      exact hn f i hj
    have hs : Function.Injective (slot f) :=
      fun _ _ h => congrArg (fun x : Grid t w => x.2.1) h
    unfold S J
    rw [card_union_of_disjoint hdis,card_image_of_injective _ hs,card_univ,Fintype.card_fin]
  have hs : Function.Injective S := by
    intro f g h
    funext i
    have hx : slot f i ∈ S g := by
      rw [← h]
      exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
    obtain ⟨j,_,hj⟩ := mem_image.mp ((mem_union.mp hx).resolve_left (hn f i))
    have hj' : j = i := congrArg (fun z : Grid t w => z.2.1) hj
    subst j
    exact hu (congrArg (fun z : Grid t w => z.2.2) hj.symm)
  refine ⟨univ.image S,?_,?_,?_,?_,?_⟩
  · rw [card_image_of_injective _ hs,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact hc
  · intro X hx Y hy
    obtain ⟨f,_,rfl⟩ := mem_image.mp hx
    obtain ⟨g,_,rfl⟩ := mem_image.mp hy
    exact (he f).trans (he g).symm
  · intro X hx
    obtain ⟨f,_,rfl⟩ := mem_image.mp hx
    rw [he]
    omega
  · intro X hx
    obtain ⟨f,_,rfl⟩ := mem_image.mp hx
    refine ⟨subset_union_left, union_subset_union Subset.rfl ?_⟩
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact mem_block.mpr rfl
  · intro X hx
    obtain ⟨f,_,rfl⟩ := mem_image.mp hx
    have hsub : I ⊆ S f := subset_union_left
    rw [card_sdiff_of_subset hsub, he f]
    omega

end EHS
end

/- The degree estimate. All the losses incurred by making a common
coordinate choice on each row depend only on the grid dimensions. -/

noncomputable section
open Finset
open scoped Classical
namespace EHS

def rich {X : Type} (R : X → X → Prop) (u H : ℕ) : Prop :=
  ∀ W : Finset X, u < W.card → ∃ x ∈ W, W.card ≤ (W.filter (R x)).card * H

def toll (d t : ℕ) := (d ^ (2^d))^t
def tracks (k : ℕ) := 3 * (1 + 20*k + 20*k*(2*k)) + 1

lemma incompatible {w v u m d k B a c : ℕ}
    (hb : 1 < B) (hm : m = B^(20*k)) (hc : c ≤ B)
    (ha : tracks k ≤ 3*a) (hw : m^d ≤ w*m^(2*k)) (hu : w ≤ u*m)
    (hv : u ≤ v*c) (hs : v*(B^2)^a ≤ m^d) : False := by
  have hm0 : 0 < m := by rw [hm]; exact pow_pos (by omega) _
  have h : m^d * (B^2)^a ≤ m^d * (B*m*m^(2*k)) := by
    calc
      _ ≤ v * B * m * m^(2*k) * (B^2)^a := by
        have h0 := hv.trans (Nat.mul_le_mul_left _ hc)
        exact Nat.mul_le_mul_right _ (hw.trans (Nat.mul_le_mul_right _
          (hu.trans (Nat.mul_le_mul_right _ h0))))
      _ = (v*(B^2)^a) * (B*m*m^(2*k)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hs
  have h0 := Nat.le_of_mul_le_mul_left h (pow_pos hm0 _)
  rw [hm, ← pow_mul, ← pow_mul, ← pow_succ', ← pow_add] at h0
  have hn := (Nat.pow_le_pow_iff_right hb).mp h0
  unfold tracks at ha
  omega

variable {D M Q T Z : Type} [Fintype D] [DecidableEq D] [Fintype M] [Fintype Q]
  [Nonempty Q] [Fintype T] [DecidableEq T] [AddCommGroup Z]
  {p k r B h : ℕ} {e : Q → Z} {F : Table D M Q}

omit [Fintype M] in
lemma force_all (g : D → T) (hg : plenty g k p r) (hp : p < Fintype.card D)
    (hr : 0 < r) (hs : sparse D e p h) (ht : avoidsLists F p r B h)
    (I : Finset D) (V : Finset (D → M)) (hi : I.card ≤ 3*k) (hf : fixedOn I V)
    (ha : ∀ S : Finset D, S.card ≤ p → (S \ I).card ≤ 5 → safeAt e F S V) :
    ∃ W ⊆ V, V.card ≤ W.card * toll (Fintype.card D) (Fintype.card T) ∧
      ∀ a : T, forces (block g a) I B W := by
  let P (a : T) (W : Finset (D → M)) := forces (block g a) I B W
  have step : ∀ a ∈ (univ : Finset T), ∀ U ⊆ V, ∃ W ⊆ U,
      U.card ≤ W.card * Fintype.card D ^ (2^Fintype.card D) ∧ P a W := by
    intro a _ U hu
    obtain ⟨rows,hc,hl,hcut,hloc,hout⟩ := hg I hi a
    exact narrow_block hp hr hs ht I _ U
      (fun _ hx _ hy => hf _ (hu hx) _ (hu hy)) rows hc hl hcut hloc
      (fun S hS => (ha S (hcut _ hS) (hout _ hS)).mono hu)
  obtain ⟨W,hw,hc,hall⟩ := thin_all univ V _ P
    (fun _ _ _ _ _ hsub h => forces.mono h hsub) step
  rw [card_univ] at hc
  exact ⟨W,hw,hc,fun a => hall a (mem_univ _)⟩

theorem degree (g : D → T) (hg : plenty g k p r) (hp : p < Fintype.card D)
    (hk : 1 ≤ k) (hkd : 2*k ≤ Fintype.card D) (hr : 0 < r)
    (hs : sparse D e p h) (ht : avoidsLists F p r B h)
    (hb : 1 < B) (hm : Fintype.card M = B^(20*k))
    (hd : 2 * 2^Fintype.card D ≤ B) (hB : Fintype.card (Key D Q p) ≤ B)
    (htc : tracks k = Fintype.card T)
    (budget : (Fintype.card T + 1) * (2 * (2 * toll (Fintype.card D) (Fintype.card T))) ≤ B) :
    rich (gap e F p) (Fintype.card M ^ (Fintype.card D - 2*k)) (Fintype.card M ^ 10) := by
  intro W hw
  by_contra! hbad
  have hb0 : 0 < B := by omega
  have hbm : B ≤ Fintype.card M := by
    rw [hm]
    exact Nat.le_self_pow (by omega) _
  have hm0 : 1 ≤ Fintype.card M := hb0.trans_le hbm
  have hbm3 : B^3 ≤ Fintype.card M := by
    rw [hm]
    exact Nat.pow_le_pow_right hb0 (by omega)
  have hw' : Fintype.card M ^ Fintype.card D ≤ W.card * Fintype.card M ^ (2*k) := by
    have hh := Nat.mul_le_mul_right (Fintype.card M ^ (2*k)) hw.le
    rw [← pow_add, Nat.sub_add_cancel hkd] at hh
    exact hh
  obtain ⟨I,U,hu,hf,hsz,hl⟩ := fix_frequent W B
  obtain ⟨hi,hwu⟩ := fixed_cost hb hk hm hf hsz hw'
  obtain ⟨V,hv,hvis,ha⟩ :=
    clean_rows (hd.trans hbm) hm0 hbm hB (e := e) (F := F)
      (fun x hx => (hbad x hx).le) hu hf hwu
  obtain ⟨Y,hy,hyc,hforce⟩ := force_all g hg hp hr hs ht I V hi
    (fun _ hx _ hy => hf _ (hv hx) _ (hv hy)) ha
  let c := 2 * toll (Fintype.card D) (Fintype.card T)
  have hy' : U.card ≤ Y.card * c := by
    refine hvis.trans ((Nat.mul_le_mul_right _ hyc).trans_eq ?_)
    unfold c
    ring
  change (Fintype.card T + 1) * (2*c) ≤ B at budget
  rw [add_mul,one_mul] at budget
  obtain ⟨Z',_,j,hz,hsv⟩ := keep_savings g I U Y B c hb0 hbm3
    (by omega) hl (hy.trans hv) hy' hforce
  obtain ⟨A,_,hcount,hind⟩ := independent_third (fun i => g (j i)) univ
  rw [card_univ,← htc] at hcount
  exact incompatible hb hm (by omega) hcount hw' hwu hz
    (count_selected g A j Z' B hind (fun a _ => hsv a))

end EHS
end

/-
A finite form of the Kleitman–Winston container argument. We cover
sets avoiding a relation by a family of smaller sets. It suffices here
to count all branches, without recovering the sharper binomial bound.
-/

noncomputable section
open Finset
open scoped Classical

namespace EHS

variable {X : Type} {R : X → X → Prop} {H u : ℕ}

def avoidsRel (R : X → X → Prop) (K : Finset X) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ¬R x y

def covers (R : X → X → Prop) (W : Finset X) (C : Finset (Finset X)) : Prop :=
  ∀ K ⊆ W, avoidsRel R K → ∃ S ∈ C, K ⊆ S

lemma container_step (hr : rich R u H) (W : Finset X) :
    ∃ C : Finset (Finset X), covers R W C ∧ C.card ≤ W.card+1 ∧
      ∀ S ∈ C, S ⊆ W ∧ (S.card ≤ u ∨ S.card * (H+1) ≤ W.card * H) := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases hw : W.card ≤ u
    · refine ⟨{W}, fun K hk _ => ⟨W,mem_singleton_self _,hk⟩,by simp,?_⟩
      intro S hs
      rw [mem_singleton.mp hs]
      exact ⟨Subset.rfl,Or.inl hw⟩
    obtain ⟨v,hv,hm⟩ := hr W (lt_of_not_ge hw)
    let N := W.filter fun y => ¬R v y
    have hn : N ⊆ W := filter_subset _ _
    have hc : N.card * (H+1) ≤ W.card * H := by
      have he : (W.filter (R v)).card + N.card = W.card :=
        card_filter_add_card_filter_not (R v)
      have hl := congrArg (fun a => a * H) he
      rw [add_mul] at hl
      rw [Nat.mul_add,Nat.mul_one]
      omega
    obtain ⟨C,hcvr,hsize,hsub⟩ := ih (W.erase v) (erase_ssubset hv)
    refine ⟨insert N C, ?_, ?_, ?_⟩
    · intro K hk hfree
      by_cases hv' : v ∈ K
      · exact ⟨N,mem_insert_self ..,fun y hy => mem_filter.mpr ⟨hk hy,hfree v hv' y hy⟩⟩
      · have hke : K ⊆ W.erase v := by
          intro i hi
          exact mem_erase.mpr ⟨fun h => hv' (h ▸ hi),hk hi⟩
        obtain ⟨S,hs,hk'⟩ := hcvr K hke hfree
        exact ⟨S,mem_insert_of_mem hs,hk'⟩
    · have h := card_erase_add_one hv
      exact (card_insert_le _ _).trans (by omega)
    · intro S hs
      rcases mem_insert.mp hs with h|h
      · subst S
        exact ⟨hn,Or.inr hc⟩
      · have he : W.erase v ⊆ W := erase_subset _ _
        obtain ⟨hst,hr'⟩ := hsub _ h
        exact ⟨hst.trans he,hr'.imp_right
          (fun h' => h'.trans (Nat.mul_le_mul_right _ (card_le_card he)))⟩

lemma iterate_cover (hr : rich R u H) (W : Finset X) (n : ℕ) :
    ∃ C : Finset (Finset X), covers R W C ∧ C.card ≤ (W.card+1)^n ∧
      ∀ S ∈ C, S ⊆ W ∧ (S.card ≤ u ∨ S.card * (H+1)^n ≤ W.card * H^n) := by
  induction n with
  | zero =>
    refine ⟨{W},fun K hk _ => ⟨W,mem_singleton_self _,hk⟩,by simp,?_⟩
    intro S hs
    rw [mem_singleton.mp hs]
    exact ⟨Subset.rfl,Or.inr (by simp)⟩
  | succ n ih =>
    obtain ⟨C,hc,hn,hs⟩ := ih
    choose f hf hc' hs' using container_step hr
    refine ⟨C.biUnion f, ?_, ?_, ?_⟩
    · intro K hk hk'
      obtain ⟨S,hs,hsub⟩ := hc K hk hk'
      obtain ⟨T,ht,ht'⟩ := hf S K hsub hk'
      exact ⟨T,mem_biUnion.mpr ⟨S,hs,ht⟩,ht'⟩
    · rw [pow_succ]
      refine le_trans (card_biUnion_le_card_mul _ _ _ ?_) (Nat.mul_le_mul_right _ hn)
      intro S hS
      exact (hc' S).trans (Nat.add_le_add_right (card_le_card (hs S hS).1) _)
    · intro T hT
      obtain ⟨S,hS,hT⟩ := mem_biUnion.mp hT
      obtain ⟨hsub,h₁⟩ := hs S hS
      obtain ⟨hts,h₂⟩ := hs' S T hT
      refine ⟨hts.trans hsub,?_⟩
      rcases h₁ with h|h
      · exact Or.inl ((card_le_card hts).trans h)
      rcases h₂ with h'|h'
      · exact Or.inl h'
      right
      calc
        _ = T.card * (H+1) * (H+1)^n := by rw [pow_succ', mul_assoc]
        _ ≤ S.card * H * (H+1)^n := Nat.mul_le_mul_right _ h'
        _ = S.card * (H+1)^n * H := by ring
        _ ≤ W.card * H^n * H := Nat.mul_le_mul_right _ h
        _ = _ := by rw [pow_succ, mul_assoc]

lemma integer_bernoulli (a n : ℕ) : (a+n) * a^n ≤ a * (a+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    calc
      _ ≤ ((a+n) * a^n) * (a+1) := by
        have h := Nat.mul_le_mul_right (a^n) (show a ≤ a+n by omega)
        nlinarith
      _ ≤ _ := by rw [← mul_assoc a]; exact Nat.mul_le_mul_right _ ih

lemma doubled {a : ℕ} (ha : 0 < a) : 2 * a^a ≤ (a+1)^a := by
  apply Nat.le_of_mul_le_mul_left _ ha
  convert integer_bernoulli a a using 1
  ring

theorem containers (hr : rich R u H) (hH : 0 < H) (hu : 1 ≤ u) (V : Finset X)
    (m d : ℕ) (hv : V.card ≤ m^d) :
    ∃ C : Finset (Finset X), covers R V C ∧ C.card ≤ (V.card+1)^(H*(m*d)) ∧
      ∀ S ∈ C, S.card ≤ u := by
  obtain ⟨C,hc,hn,hs⟩ := iterate_cover hr V (H*(m*d))
  refine ⟨C,hc,hn,?_⟩
  intro S hS
  rcases (hs S hS).2 with h|h
  · exact h
  have hmd : m^d ≤ 2^(m*d) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_self (by decide)).le _
  have hshrink : V.card * H^(H*(m*d)) ≤ (H+1)^(H*(m*d)) := by
    rw [pow_mul H, pow_mul (H+1)]
    refine le_trans (Nat.mul_le_mul_right _ (hv.trans hmd)) ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (doubled hH) _
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.succ_pos H) (H*(m*d)))
  exact h.trans (hshrink.trans (Nat.le_mul_of_pos_left _ hu))

end EHS
end

/- Sampling with replacement. Repetitions are allowed in a clique, so
every choice of distinct indices has to be counted, even if some of
their labels happen to coincide. -/

noncomputable section
open Finset
open scoped Classical

namespace EHS

variable {X : Type} {R : X → X → Prop} {u L n m d k : ℕ}

def bounded (R : X → X → Prop) (f : Fin n → X) (L : ℕ) : Prop :=
  ∀ A : Finset (Fin n), (∀ i ∈ A, ∀ j ∈ A, ¬R (f i) (f j)) → A.card < L

lemma sample_cover {V : Finset X} (hv : V.Nonempty)
    {C : Finset (Finset X)} (hc : covers R V C) (hs : ∀ S ∈ C, S.card ≤ u)
    (hcount : C.card * n ^ L * u ^ L < V.card ^ L) :
    ∃ f : Fin n → X, (∀ i, f i ∈ V) ∧ bounded R f L := by
  let _ : Nonempty (↥V) := ⟨⟨hv.choose,hv.choose_spec⟩⟩
  let Cert := ↥C × (Fin L ↪ Fin n)
  let t (c : Cert) (i : Fin L) := c.2 i
  let testSet (c : Cert) (_ : Fin n → ↥V) (_ : Fin L) :=
    univ.filter (fun x : ↥V => x.val ∈ c.1.val)
  have hc' : Fintype.card Cert * u ^ Fintype.card (Fin L) <
      Fintype.card (↥V) ^ Fintype.card (Fin L) := by
    unfold Cert
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_coe]
    have hle : Fintype.card (Fin L ↪ Fin n) ≤ n^L := by
      have hh := Fintype.card_le_of_injective (fun e : Fin L ↪ Fin n => ⇑e)
        (fun _ _ he => Function.Embedding.ext (congrFun he))
      simpa only [Fintype.card_fun, Fintype.card_fin] using hh
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)) hcount
  have ht (c : Cert) (g : Fin n → ↥V) (i : Fin L) :
      (testSet c g i).card ≤ u := by
    refine le_trans ?_ (hs c.1 c.1.property)
    exact card_le_card_of_injOn Subtype.val (fun _ hx => (mem_filter.mp hx).2)
      (fun _ _ _ _ h => Subtype.ext h)
  obtain ⟨f,hf⟩ := escape u t (fun c => c.2.injective) testSet ht
    (fun _ _ _ _ _ => rfl) hc'
  let g (i : Fin n) := (f i).val
  refine ⟨g,fun i => (f i).property,?_⟩
  intro A ha
  by_contra! hbig
  have hsub : A.image g ⊆ V := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (f i).property
  have hn : avoidsRel R (A.image g) := by
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact ha i hi j hj
  obtain ⟨S,hS,hA⟩ := hc _ hsub hn
  obtain ⟨w,hw,hm⟩ := indexed hbig
  let c : Cert := (⟨S,hS⟩,⟨w,hw⟩)
  exact hf c (fun i => mem_filter.mpr ⟨mem_univ _,hA (mem_image_of_mem _ (hm i))⟩)

lemma sample_cost {v c : ℕ} (hm : 1 < m) (hd : d+1 ≤ m) (hk : 3 ≤ k)
    (hkd : 2*k ≤ d) (hv : v ≤ m^d) (hlarge : m^d ≤ v*m)
    (hc : c ≤ (v+1)^(m^10*(m*d))) :
    c * (m^k) ^ (m^14) * (m^(d-2*k)) ^ (m^14) < v ^ (m^14) := by
  have hm' : 0 < m := by omega
  have h1 : v+1 ≤ m^(d+1) := by
    exact Nat.lt_of_le_of_lt hv (Nat.pow_lt_pow_right hm (Nat.lt_succ_self _))
  have h2 : (d+1)*(m^10*(m*d)) ≤ m^14 := by
    calc
      _ ≤ m*(m^10*(m*m)) := by gcongr; omega
      _ = m^13 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hm' (by decide)
  have h3 : c ≤ m^(m^14) := by
    refine hc.trans ((Nat.pow_le_pow_left h1 _).trans ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hm' h2
  have h4 : m * m^k * m^(d-2*k) < v := by
    apply Nat.lt_of_mul_lt_mul_right (a := m)
    refine lt_of_lt_of_le ?_ hlarge
    rw [← pow_succ',← pow_add,← pow_succ]
    exact Nat.pow_lt_pow_right hm (by omega)
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)) ?_
  rw [← mul_pow, ← mul_pow]
  exact Nat.pow_lt_pow_left h4 (pow_ne_zero _ hm'.ne')

theorem sample_graph (hm : 1 < m) (hd : d+1 ≤ m) (hk : 3 ≤ k) (hkd : 2*k ≤ d)
    (hr : rich R (m^(d-2*k)) (m^10))
    {V : Finset X} (hv : V.card ≤ m^d) (hlarge : m^d ≤ V.card*m) :
    ∃ f : Fin (m^k) → X, (∀ i, f i ∈ V) ∧ bounded R f (m^14) := by
  have hm' : 0 < m := by omega
  have hne : V.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,zero_mul] at hlarge
    exact (pow_pos hm' d).not_ge hlarge
  obtain ⟨C,hc,hcount,hs⟩ := containers hr (pow_pos hm' 10)
    (pow_pos hm' _) V m d hv
  exact sample_cover hne hc hs (sample_cost hm hd hk hkd hv hlarge hcount)

end EHS
end

/-
First fix the desired reciprocal exponent k. We can then enlarge the
grid before choosing any alphabet. Five lanes give more than the fourth
power needed to pay for the tests. All arithmetic here is in ℕ.
-/

namespace EHS

def cellExp (d p : ℕ) := 4*d * (d * 2^p + 1)
def fullExp (k d p : ℕ) := cellExp d p * (20*k)
def trials (k d p : ℕ) := 4*d * fullExp k d p

lemma cell_pos {d p : ℕ} (hd : 0 < d) : 0 < cellExp d p := by
  unfold cellExp
  positivity

lemma full_pos {k d p : ℕ} (hk : 0 < k) (hd : 0 < d) : 0 < fullExp k d p := by
  exact Nat.mul_pos (cell_pos hd) (Nat.mul_pos (by decide) hk)

lemma trials_pos {k d p : ℕ} (hk : 0 < k) (hd : 0 < d) : 0 < trials k d p :=
  Nat.mul_pos (Nat.mul_pos (by decide) hd) (full_pos hk hd)

lemma quartic {k d p : ℕ} (hd : 1 ≤ d) :
    d * trials k d p ≤ 320*k*(2^p+1)*d^4 := by
  unfold trials fullExp cellExp
  have h : d*2^p+1 ≤ d*(2^p+1) := by rw [mul_add,mul_one]; omega
  calc
    _ ≤ d * (4*d * (4*d * (d*(2^p+1)) * (20*k))) := by gcongr
    _ = _ := by ring

lemma grid_size (k t p : ℕ) (ht : 1 ≤ t) :
    ∃ w, 3*k ≤ w ∧ p < (10*t)*w ∧ (10*t)*w * trials k ((10*t)*w) p ≤ w^5 := by
  let a := 10*t
  let c := 320*k*(2^p+1)*a^4
  let w := 3*k + p + c + 1
  have hw : p < w := by unfold w; omega
  have hc : c ≤ w := by unfold w; omega
  have ha : 1 ≤ a := by unfold a; omega
  have hd : p < a*w := hw.trans_le (Nat.le_mul_of_pos_left _ ha)
  refine ⟨w,by unfold w; omega,hd,?_⟩
  have hpos : 1 ≤ a*w := by omega
  refine (quartic hpos).trans ?_
  rw [mul_pow,← mul_assoc]
  exact (Nat.mul_le_mul_right _ hc).trans_eq (pow_succ' w 4).symm

lemma price_bound {d b l a : ℕ} (hb : 4*l+1 ≤ b) (ha : 3*(2^d*(d*d)) ≤ a) :
    (l * (b+b)^2 + 1)^(2^d*(d*d)) ≤ b^a := by
  have hb0 : 1 ≤ b := by omega
  have h : l * (b+b)^2 + 1 ≤ b^3 := by
    calc
      _ = 4*l*b^2 + 1 := by ring
      _ ≤ 4*l*b^2 + b^2 := Nat.add_le_add_left (Nat.one_le_pow 2 b hb0) _
      _ = (4*l+1)*b^2 := by ring
      _ ≤ b*b^2 := Nat.mul_le_mul_right _ hb
      _ = _ := by ring
  refine (Nat.pow_le_pow_left h _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hb0 ha

lemma diagonal_cost {d b a : ℕ} (hb : 2^(4*d) ≤ b) (s : ℕ) (hs : 1 ≤ s) (hd : s ≤ d) :
    ((2*b)^(a*(4*d)))^(s-1) ≤ ((b^a)^(4*d-1))^s := by
  have hb0 : 0 < b := lt_of_lt_of_le (pow_pos (by decide : 0 < 2) _) hb
  have h : (2*b)^(a*(4*d)) ≤ (b^a)^(4*d+1) := by
    have h2 : (2:ℕ)^(a*(4*d)) = (2^(4*d))^a := by
      rw [← pow_mul, mul_comm a]
    rw [mul_pow, h2, pow_mul b a (4*d), pow_succ' (b^a) (4*d)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb _)
  refine (Nat.pow_le_pow_left h _).trans ?_
  rw [← pow_mul (b^a), ← pow_mul (b^a)]
  apply Nat.pow_le_pow_right (pow_pos hb0 _)
  have h1 := congrArg (fun u => (4*d+1)*u) (Nat.sub_add_cancel hs)
  have h2 := congrArg (fun u => u*s) (Nat.sub_add_cancel (show 1 ≤ 4*d by omega))
  nlinarith

lemma ticket_budget {d z p m q r B h E : ℕ}
    (hd : 1 ≤ d) (hz : 16 < z) (hE : 1 ≤ E)
    (hm : m = z^E) (hq : q = z^(4*d))
    (hr : r = 4*d*E) (hB : B = q^(d*2^p+1)) (hh : h = z^(4*d-1))
    (hfixed : d * (2^d)^r ≤ z) :
    countTests d m q p r B * h^(r*B) < q^(r*B) := by
  have hz0 : 0 < z := by omega
  have hB0 : 0 < B := by rw [hB,hq]; exact pow_pos (pow_pos hz0 _) _
  have price : ((2^q)^((q^d)^(2^p)))^r = 2^(B*r) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, hB, pow_succ', mul_assoc q]
  have hzq : z*h = q := by rw [hh,hq,← pow_succ',Nat.sub_add_cancel (by omega)]
  let a := E*d*B
  have ha : 1 ≤ a := Nat.mul_pos (Nat.mul_pos hE hd) hB0
  have h₁ : d * (2^d)^r ≤ z^a := hfixed.trans (Nat.le_self_pow (by omega) _)
  have h₂ : (m^d)^B = z^a := by rw [hm,← pow_mul,← pow_mul,← mul_assoc]
  have hrb : r*B = 4*a := by rw [hr]; unfold a; ring
  have h₃ : 2^(B*r) < z^a := by
    rw [Nat.mul_comm B r,hrb,pow_mul]
    exact Nat.pow_lt_pow_left hz (by omega)
  have hcost : countTests d m q p r B < z^(r*B) := by
    unfold countTests
    rw [price,h₂,← mul_assoc,hrb]
    calc
      _ ≤ z^a * (z^a * 2^(B*r)) := Nat.mul_le_mul_right _ h₁
      _ < z^a * (z^a * z^a) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left h₃ (pow_pos hz0 _)) (pow_pos hz0 _)
      _ ≤ _ := by
        rw [← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right hz0 (by omega)
  have hh0 : 0 < h := by rw [hh]; exact pow_pos hz0 _
  refine (Nat.mul_lt_mul_of_pos_right hcost (pow_pos hh0 _)).trans_eq ?_
  rw [← mul_pow,hzq]

end EHS

/- Simultaneous choices for the two finite alphabets. The larger one
can grow after the grid, the number of tests, and the number of squared
lengths have all been fixed. -/

namespace EHS

structure Fit (k d t p r l b q m B h : ℕ) : Prop where
  ink : b^l = q
  ink_pos : 0 < q
  base : 1 < B
  alphabet : m = B^(20*k)
  alphabet_pos : 1 < m
  enough : d+1 ≤ m
  record : (q^d)^(2^p) ≤ B
  reps : 2 * 2^d ≤ B
  common : (t+1) * (2 * (2 * toll d t)) ≤ B
  colors : (l*(b+b)^2+1)^(2^d*(d*d)) ≤ m
  shifts : ∀ s, 1 ≤ s → s ≤ d → ((2*b)^l)^(s-1) ≤ h^s
  indep : q^(p+1) ≤ m
  tests : countTests d m q p r B * h^(r*B) < q^(r*B)

lemma choose_base (l d r t : ℕ) : ∃ b : ℕ,
    16 < b ∧ 4*l+1 ≤ b ∧ 2^(4*d) ≤ b ∧ d * (2^d)^r ≤ b ∧
    2 * 2^d ≤ b ∧ (t+1) * (2 * (2 * toll d t)) ≤ b ∧ d+1 ≤ b := by
  refine ⟨17 + (4*l+1) + 2^(4*d) + d*(2^d)^r + 2*2^d +
    (t+1) * (2 * (2 * toll d t)) + (d+1), ?_⟩
  generalize (2:ℕ)^(4*d) = u
  omega

theorem tune {k d p r : ℕ} (t : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d) (hr : r = trials k d p) :
    ∃ l b q m B h, Fit k d t p r l b q m B h := by
  let a := 3*(2^d*(d*d))+1
  let l := a*(4*d)
  obtain ⟨b,hb,hl,hb2,hfixed,hd2,hc,hdb⟩ := choose_base l d r t
  let z := b^a
  let q := z^(4*d)
  let B := q^(d*2^p+1)
  let m := B^(20*k)
  let h := z^(4*d-1)
  have hbz : b ≤ z := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have hzq : z ≤ q := Nat.le_self_pow (by omega) _
  have hqB : q ≤ B := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have hBm : B ≤ m := Nat.le_self_pow (by omega) _
  have hbB := (hbz.trans hzq).trans hqB
  have hbm := hbB.trans hBm
  have hq : 0 < q := lt_of_lt_of_le (by omega : 0 < b) (hbz.trans hzq)
  have hma : m = z^(fullExp k d p) := by
    unfold fullExp cellExp
    rw [pow_mul z (4*d * (d * 2^p + 1)),pow_mul z (4*d)]
  refine ⟨l,b,q,m,B,h,?_⟩
  refine ⟨pow_mul b a (4*d), hq, lt_of_lt_of_le (by omega) hbB, rfl,
    lt_of_lt_of_le (by omega) hbm, hdb.trans hbm, ?_, hd2.trans hbB, hc.trans hbB,
    ?_, ?_, ?_, ?_⟩
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right hq (Nat.le_succ _)
  · exact (price_bound (a:=a) hl (Nat.le_succ _)).trans (hzq.trans (hqB.trans hBm))
  · exact diagonal_cost (a := a) hb2
  · have h1 : p ≤ d*2^p :=
      (Nat.lt_pow_self (by decide : 1 < 2)).le.trans (Nat.le_mul_of_pos_left _ hd)
    exact (Nat.pow_le_pow_right hq (Nat.succ_le_succ h1)).trans hBm
  · exact ticket_budget hd (hb.trans_le hbz) (full_pos hk hd)
      hma rfl hr rfl rfl (hfixed.trans hbz)

end EHS

/- Assembling an induced-subgraph counterexample on a labelled set.
The exponent 14 here is absolute, while k can grow arbitrarily. -/

noncomputable section
open Finset
open scoped Classical

namespace EHS

def exampleAt (n L : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), (¬Nonempty (forbidden ↪g G)) ∧
    ∀ A : Finset (Fin n),
      ((∀ i ∈ A, ∀ j ∈ A, i ≠ j → G.Adj i j) ∨ (∀ i ∈ A, ∀ j ∈ A, ¬G.Adj i j)) →
        A.card < L

lemma from_labels {D M Q Z : Type} [Fintype D] [Fintype Q] [Nonempty Q] [AddCommGroup Z]
    {p n L : ℕ} {F : Table D M Q} {e : Q → Z} {V : Finset (D → M)}
    (he : Function.Injective e) (hp : p < Fintype.card D)
    (hc : coherent e F p V) (hi : Fintype.card Q ^ (p+1) < L)
    (f : Fin n → D → M) (hf : ∀ i, f i ∈ V) (hb : bounded (gap e F p) f L) :
    exampleAt n L := by
  refine ⟨graph e F p f, avoids hp he hc f hf, ?_⟩
  intro A hom
  rcases hom with h|h
  · apply hb A
    intro i hi j hj
    by_cases hx : i = j
    · subst j
      exact no_self hp e F _
    · exact (h i hi j hj hx).2
  · refine lt_of_le_of_lt (independent_size hp hc f hf (p+1) 0 (by omega) A ?_) hi
    intro i hx j hy hne
    exact ⟨by
      by_contra hg
      exact h i hx j hy ⟨hne,hg⟩,Nat.zero_le _⟩

lemma fitted_example {D T : Type} [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]
    {k p r l b q m B h : ℕ} (g : D → T) (hg : plenty g k p r)
    (hp : p < Fintype.card D) (hk : 3 ≤ k)
    (hkd : 2*k ≤ Fintype.card D) (hr : 0 < r)
    (ht : tracks k = Fintype.card T)
    (fit : Fit k (Fintype.card D) (Fintype.card T) p r l b q m B h) :
    exampleAt (m^k) (m^14) := by
  have hq : Fintype.card (Ink l b) = q := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact fit.ink
  have hqp : 0 < Fintype.card (Ink l b) := hq.symm ▸ fit.ink_pos
  have : Nonempty (Ink l b) := Fintype.card_pos_iff.mp hqp
  have hm : Fintype.card (Fin m) = m := Fintype.card_fin _
  have hkey : Fintype.card (Key D (Ink l b) p) ≤ B := by
    unfold Key
    rw [Fintype.card_fin,hq]
    exact fit.record
  have cost : countTests (Fintype.card D) (Fintype.card (Fin m))
      (Fintype.card (Ink l b)) p r B * h^(r*B) <
        Fintype.card (Ink l b)^(r*B) := by
    rw [hm,hq]
    exact fit.tests
  obtain ⟨F,hF⟩ := choose_table cost
  have hs : sparse D (liftInk (r := l) (b := b)) p h := sparse_ink hp fit.shifts
  have hrich := degree g hg hp (by omega) hkd hr hs hF
    fit.base (hm.trans fit.alphabet) fit.reps hkey ht fit.common
  rw [hm] at hrich
  obtain ⟨V,hc,hsize⟩ := large_coherent F p
  rw [hm] at hsize
  have hv : V.card ≤ m ^ Fintype.card D := by
    simpa only [Fintype.card_fun,hm] using V.card_le_univ
  obtain ⟨f,hf,hb⟩ := sample_graph fit.alphabet_pos fit.enough hk hkd hrich hv
    (hsize.trans (Nat.mul_le_mul_left _ fit.colors))
  have hi : Fintype.card (Ink l b)^(p+1) < m^14 := by
    rw [hq]
    exact fit.indep.trans_lt (by
      simpa only [pow_one] using Nat.pow_lt_pow_right fit.alphabet_pos (by decide : 1 < 14))
  exact from_labels liftInk_inj hp hc hi f hf hb

theorem examples (k : ℕ) (hk : 3 ≤ k) :
    ∃ m : ℕ, 1 < m ∧ exampleAt (m^k) (m^14) := by
  let t := tracks k
  let p := 3*k+5
  have ht : 1 ≤ t := Nat.succ_pos _
  obtain ⟨w,hw,hd,hc⟩ := grid_size k t p ht
  let d := Fintype.card (Grid t w)
  have he : d = (10*t)*w := grid_card t w
  rw [← he] at hd hc
  let r := trials k d p
  have hg : plenty (Prod.fst : Grid t w → Fin t) k p r := grid_plenty hw hc
  have hkd : 2*k ≤ d := by unfold p at hd; omega
  have hr : 0 < r := trials_pos (by omega) (by omega)
  obtain ⟨l,b,q,m,B,h,hfit⟩ := tune (Fintype.card (Fin t)) (by omega : 1 ≤ k)
    (by omega : 1 ≤ d) (rfl : r = trials k d p)
  exact ⟨m,hfit.alphabet_pos,fitted_example _ hg hd hk hkd hr (Fintype.card_fin t).symm hfit⟩

end EHS
end

/- The version in FormalConjectures asks only for an eventual bound. We choose
the dimension after the threshold N, so the resulting order cannot lie in the
finite exceptional set. Both maxima are realized on the same finite graph. -/
namespace EHS

theorem large_counterexample (c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∃ n ≥ N, ∃ G : SimpleGraph (Fin n),
      (¬∃ g : Fin (Fintype.card Pins) ↪ Fin n, forbidden = G.comap g) ∧
      (G.indepNum : ℝ) < (n : ℝ) ^ c ∧ (G.cliqueNum : ℝ) < (n : ℝ) ^ c := by
  obtain ⟨a, ha⟩ := exists_nat_gt (14 / c)
  let k := N + a + 3
  have hk : 3 ≤ k := by unfold k; omega
  have hk' : (14 : ℝ) < (k : ℝ) * c := by
    have hak : (a : ℝ) ≤ k := by exact_mod_cast (show a ≤ k by unfold k; omega)
    exact ((div_lt_iff₀ hc).mp ha).trans_le (mul_le_mul_of_nonneg_right hak hc.le)
  obtain ⟨m, hm, G, hfree, hsmall⟩ := examples k hk
  have hn : N ≤ m ^ k :=
    le_trans (show N ≤ k by unfold k; omega)
      (k.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ m) k))
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  have hbig := Real.rpow_lt_rpow_of_exponent_lt hm' hk'
  rw [Real.rpow_mul (by linarith : (0 : ℝ) ≤ m), Real.rpow_natCast,
    show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hbig
  refine ⟨m ^ k, hn, G, ?_, ?_, ?_⟩
  · rintro ⟨g, hg⟩
    apply hfree
    rw [hg]
    exact ⟨SimpleGraph.Embedding.comap g G⟩
  · obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
    have hi : S.card < m ^ 14 := hsmall S (Or.inr (by
      intro i hi j hj hij
      have hne : i ≠ j := hij.ne
      exact hS.isIndepSet hi hj hne hij))
    rw [hS.card_eq] at hi
    rw [Nat.cast_pow]
    exact lt_trans (by exact_mod_cast hi) hbig
  · obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
    have ht : S.card < m ^ 14 :=
      hsmall S (Or.inl fun _ hi _ hj hne => hS.isClique hi hj hne)
    rw [hS.card_eq] at ht
    rw [Nat.cast_pow]
    exact lt_trans (by exact_mod_cast ht) hbig

/-- The upstream quantifier ranges over any universe of finite vertex types. -/
noncomputable def lifted.{u} : SimpleGraph (ULift.{u} (Fin (Fintype.card Pins))) :=
  forbidden.comap ULift.down

lemma lower_of_lifted.{u} {f : ℕ → ℝ}
    (h : Erdos61.IsErdosHajnalLowerBound lifted.{u} f) :
    Erdos61.IsErdosHajnalLowerBound forbidden f := by
  filter_upwards [h] with n hn
  intro G hG
  apply hn G
  rintro ⟨g, hg⟩
  apply hG
  let e : Fin (Fintype.card Pins) ↪ ULift.{u} (Fin (Fintype.card Pins)) :=
    Equiv.ulift.symm.toEmbedding
  refine ⟨e.trans g, ?_⟩
  calc
    forbidden = lifted.{u}.comap e := by ext; rfl
    _ = G.comap (e.trans g) := by rw [hg]; rfl

end EHS

theorem OMA.disproof : ¬ (type_of% @Erdos61.erdos_61) := by
  intro h
  obtain ⟨c, hc, hp⟩ := h EHS.lifted
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (EHS.lower_of_lifted hp)
  obtain ⟨n, hn, G, hf, hi, ht⟩ := EHS.large_counterexample c hc N
  exact (hN n hn G hf).elim hi.not_ge ht.not_ge
