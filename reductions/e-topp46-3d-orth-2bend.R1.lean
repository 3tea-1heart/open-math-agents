import OMAStatements.S_e_topp46_3d_orth_2bend
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

-- Reduction e-topp46-3d-orth-2bend.R1
-- Credit: @jaykobdetar
-- Source: https://topp.openproblem.net/p46
-- The K7 base is a known result of D. R. Wood. The search here gives
-- explicit coordinates verified directly against the merged definition.

/- Two lifting questions for regular graphs

Start at H1 and H2 for the geometric questions that remain open.
The proof embeds an arbitrary input into an eight-sheet regular graph.
It then inducts on the order and the number of blocked endpoints in an
optimal pairing at a vertex. Smoothing drops the order by one. A switch
strictly decreases the second parameter while preserving the order.
The complete graph on seven vertices supplies the verified base case.
No property of a particular drawing is assumed to survive either move. -/

namespace OMA.R_e_topp46_3d_orth_2bend_R1

open OMA.S_e_topp46_3d_orth_2bend
open SimpleGraph Finset

lemma along_rev {a b : Point} {i : Fin 3} (h : Along a b i) : Along b a i :=
  ⟨Ne.symm h.1, fun j hj => (h.2 j hj).symm⟩

lemma link_rev (a b : Point) : segment a b = segment b a := by
  unfold segment
  simp only [min_comm, max_comm]

lemma route_rev {a b : Point} {s : Set Point} (h : Route a b s) : Route b a s := by
  rcases h with ⟨i, hi, rfl⟩ | ⟨c, i, j, hi, hj, ne, rfl⟩ |
    ⟨c, d, i, j, k, hi, hj, hk, n₁, n₂, hd, rfl⟩
  · exact Or.inl ⟨i, along_rev hi, link_rev a b⟩
  · refine Or.inr (Or.inl ⟨c, j, i, along_rev hj, along_rev hi, ne.symm, ?_⟩)
    rw [link_rev a c, link_rev c b, Set.union_comm]
  · refine Or.inr (Or.inr ⟨d, c, k, j, i, along_rev hk, along_rev hj, along_rev hi,
      n₂.symm, n₁.symm, ?_, ?_⟩)
    · rw [link_rev b d, link_rev c a]
      exact hd.symm
    · rw [link_rev a c, link_rev c d, link_rev d b]
      ac_rfl

/-- Restrict along any injective edge-preserving map. Orientations in Drawing
depend on the labels, so first read each larger edge in its stored order. -/
lemma draw_sub {n m : ℕ} {G : SimpleGraph (Fin n)} {F : SimpleGraph (Fin m)}
    (f : Fin n → Fin m) (hf : Function.Injective f)
    (he : ∀ x y, G.Adj x y → F.Adj (f x) (f y))
    (d : ∃ p r, Drawing F p r) : ∃ p r, Drawing G p r := by
  obtain ⟨p, r, hp, hr⟩ := d
  let lo := fun x y => min (f x) (f y)
  let hi := fun x y => max (f x) (f y)
  have ends (x y : Fin n) (w : Fin m) :
      (w = lo x y ∨ w = hi x y) ↔ (w = f x ∨ w = f y) := by
    rcases le_total (f x) (f y) with h|h
    · simp only [lo, hi, min_eq_left h, max_eq_right h]
    · simp only [lo, hi, min_eq_right h, max_eq_left h, or_comm]
  have edge (x y : Fin n) (h : G.Adj x y) :
      lo x y < hi x y ∧ F.Adj (lo x y) (hi x y) ∧
      Route (p (f x)) (p (f y)) (r (lo x y) (hi x y)) := by
    have a := he x y h
    rcases lt_or_gt_of_ne a.ne with b|b
    · simp only [lo, hi, min_eq_left b.le, max_eq_right b.le]
      exact ⟨b, a, (hr _ _ b a).1⟩
    · simp only [lo, hi, min_eq_right b.le, max_eq_left b.le]
      exact ⟨b, a.symm, route_rev (hr _ _ b a.symm).1⟩
  refine ⟨p ∘ f, fun x y => r (lo x y) (hi x y), hp.comp hf, ?_⟩
  intro x y xy h
  obtain ⟨lt, a, rte⟩ := edge x y h
  have one := hr _ _ lt a
  refine ⟨rte, fun w hw => ?_, ?_⟩
  · exact Or.imp (fun e => hf e) (fun e => hf e) ((ends x y (f w)).mp (one.2.1 _ hw))
  intro s t st hst ne q hq hq'
  obtain ⟨lt', a', _⟩ := edge s t hst
  have diff : (lo x y, hi x y) ≠ (lo s t, hi s t) := by
    intro eq
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj eq
    have hs (w : Fin n) (hw : w = x ∨ w = y) : w = s ∨ w = t := by
      apply Or.imp (fun e => hf e) (fun e => hf e)
      rw [← ends s t, ← e₁, ← e₂, ends x y]
      exact Or.imp (congrArg f) (congrArg f) hw
    rcases hs x (.inl rfl) with h₁|h₁ <;> rcases hs y (.inr rfl) with h₂|h₂
    · exact xy.ne (h₁.trans h₂.symm)
    · exact ne (Prod.ext h₁ h₂)
    · exact (not_lt_of_ge st.le) (h₁ ▸ h₂ ▸ xy)
    · exact xy.ne (h₁.trans h₂.symm)
  obtain ⟨w, h₁, h₂, e⟩ := one.2.2 _ _ lt' a' diff q hq hq'
  replace h₂ := (ends s t w).mp h₂
  rcases (ends x y w).mp h₁ with rfl|rfl
  · exact ⟨x, .inl rfl, Or.imp (fun z => hf z) (fun z => hf z) h₂, e⟩
  · exact ⟨y, .inr rfl, Or.imp (fun z => hf z) (fun z => hf z) h₂, e⟩

/- Complete eight copies simultaneously. The seven nonzero translations of
the three-bit cube pair up the copies without fixed points. Each original
vertex uses just the first 6 minus its degree of these matchings. -/
set_option maxHeartbeats 800000 in
lemma regular_extension {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : G.maxDegree ≤ 6) :
    ∃ (F : SimpleGraph (Fin (n * 8))) (d : DecidableRel F.Adj) (f : Fin n → Fin (n * 8)),
      Function.Injective f ∧ (∀ x y, G.Adj x y ↔ F.Adj (f x) (f y)) ∧
      (letI := d; F.IsRegularOfDegree 6) := by
  classical
  let p : Fin 8 → Fin 7 → Fin 8 := fun i k => i ^^^ k.succ
  have inv : ∀ i k, p (p i k) k = i := by decide
  have free : ∀ i k, p i k ≠ i := by decide
  have uniq : ∀ i k l, p i k = p i l → k = l := by decide
  have cnt : ∀ t : Fin 7, (univ.filter (fun k => k < t)).card = t.val := by decide
  let D : Fin n → Fin 7 := fun x => ⟨6 - G.degree x, by omega⟩
  let H : SimpleGraph (Fin n × Fin 8) :=
    { Adj := fun a b => (G.Adj a.1 b.1 ∧ a.2 = b.2) ∨
        (a.1 = b.1 ∧ ∃ k, k < D a.1 ∧ p a.2 k = b.2)
      symm := by
        constructor
        rintro ⟨x,i⟩ ⟨y,j⟩ (⟨e,t⟩ | ⟨r, k, hk, q⟩)
        · exact .inl ⟨e.symm, t.symm⟩
        · change x = y at r
          change p i k = j at q
          subst y j
          exact .inr ⟨rfl, k, hk, inv i k⟩
      loopless := by
        constructor
        rintro ⟨x,i⟩ (⟨e,_⟩ | ⟨_, k, _, q⟩)
        · exact e.ne rfl
        · exact free i k q }
  let dH : DecidableRel H.Adj := Classical.decRel _
  have reg : H.IsRegularOfDegree 6 := by
    rintro ⟨x,i⟩
    let A := (G.neighborFinset x).image (fun y => (y,i))
    let B := (univ.filter (fun k => k < D x)).image (fun k => (x,p i k))
    have nb : H.neighborFinset (x,i) = A ∪ B := by
      ext ⟨y,j⟩
      simp only [mem_neighborFinset, H, mem_union, A, B, mem_image, Prod.mk.injEq,
        mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨e,t⟩ | ⟨r,k,hk,q⟩)
        · exact .inl ⟨y, e, rfl, t⟩
        · exact .inr ⟨k, hk, r, q⟩
      · rintro (⟨z,e,r,t⟩ | ⟨k,hk,r,q⟩)
        · exact .inl ⟨r ▸ e, t⟩
        · exact .inr ⟨r,k,hk,q⟩
    have dis : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      obtain ⟨k,_,e⟩ := mem_image.mp hz'
      exact free i k (Prod.mk.inj e).2
    have ca : A.card = G.degree x :=
      card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).1)
    have cb : B.card = 6 - G.degree x := by
      unfold B
      rw [card_image_of_injective _ (fun k l e => uniq i k l (Prod.mk.inj e).2)]
      exact cnt (D x)
    rw [← card_neighborFinset_eq_degree, nb, card_union_of_disjoint dis, ca, cb]
    exact Nat.add_sub_of_le ((G.degree_le_maxDegree x).trans h)
  let e := Fintype.equivFinOfCardEq (α := Fin n × Fin 8) (n := n * 8) (by simp)
  let F := H.comap e.symm
  let d : DecidableRel F.Adj := Classical.decRel _
  refine ⟨F, d, fun x => e (x,0), fun _ _ t => (Prod.mk.inj (e.injective t)).1, ?_, ?_⟩
  · intro x y
    change G.Adj x y ↔ H.Adj (e.symm (e (x,0))) (e.symm (e (y,0)))
    rw [e.symm_apply_apply, e.symm_apply_apply]
    exact ⟨fun a => .inl ⟨a,rfl⟩, by
      rintro (⟨a,_⟩ | ⟨_,k,_,q⟩)
      · exact a
      · exact (free 0 k q).elim⟩
  · intro x
    exact ((SimpleGraph.Iso.comap e.symm H).degree_eq x).symm.trans (reg _)

/- A pairing at v is an involution on the labels moving precisely its
six neighbors. A blocked pair is already an edge. The filter below counts
each blocked pair twice. None are counted off the neighborhood, since
those labels are fixed and the graph has no loops.

First lifting problem. If there is an unblocked pairing somewhere, assume
drawings are available for ALL possible smoothings: delete the center and
replace its star with the three new edges. Recover a drawing of the graph.
The vertices can move and the routes can change. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin (n+1))) [DecidableRel G.Adj],
    7 < n+1 → G.IsRegularOfDegree 6 →
    (∃ v f, Function.Involutive f ∧ (∀ x, f x ≠ x ↔ G.Adj v x) ∧
      ∀ x, ¬ G.Adj x (f x)) →
    (∀ v f, Function.Involutive f → (∀ x, f x ≠ x ↔ G.Adj v x) →
      (∀ x, ¬ G.Adj x (f x)) →
      ∃ F : SimpleGraph (Fin n), (∀ i j, F.Adj i j ↔
        G.Adj (v.succAbove i) (v.succAbove j) ∨ (i ≠ j ∧ f (v.succAbove i) = v.succAbove j)) ∧
      ∃ p r, Drawing F p r) →
    ∃ p r, Drawing G p r

/- Second lifting problem. No neighborhood admits an unblocked pairing.
Assume drawings after every improving switch at every optimal pairing.
For a blocked pair uw and another edge ab, the switch removes uw and ab
and puts in ua and wb. Both new edges must have been absent. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    7 < n → G.IsRegularOfDegree 6 →
    ∀ k : ℕ, 0 < k →
    (∃ v f, Function.Involutive f ∧ (∀ x, f x ≠ x ↔ G.Adj v x) ∧
      (univ.filter fun x => G.Adj x (f x)).card = k) →
    (∀ v f, Function.Involutive f → (∀ x, f x ≠ x ↔ G.Adj v x) →
      k ≤ (univ.filter fun x => G.Adj x (f x)).card) →
    (∀ v f, Function.Involutive f → (∀ x, f x ≠ x ↔ G.Adj v x) →
      (univ.filter fun x => G.Adj x (f x)).card = k →
      ∀ u w a b, f u = w → G.Adj u w → G.Adj a b →
        u ≠ a → w ≠ b → ¬ G.Adj u a → ¬ G.Adj w b →
        ∃ F : SimpleGraph (Fin n), (∀ i j, F.Adj i j ↔
          (G.Adj i j ∧ ¬ ((i = u ∧ j = w) ∨ (i = w ∧ j = u) ∨
                           (i = a ∧ j = b) ∨ (i = b ∧ j = a))) ∨
          (i = u ∧ j = a) ∨ (i = a ∧ j = u) ∨ (i = w ∧ j = b) ∨ (i = b ∧ j = w)) ∧
        ∃ p r, Drawing F p r) →
    ∃ p r, Drawing G p r

lemma has_pairing {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 6) (v : Fin n) :
    ∃ f : Fin n → Fin n, Function.Involutive f ∧ ∀ x, f x ≠ x ↔ G.Adj v x := by
  let e := Fintype.equivFinOfCardEq ((G.card_neighborSet_eq_degree v).trans (reg v))
  let t : Fin 6 → Fin 6 := fun x => x ^^^ 1
  have tt : ∀ x, t (t x) = x := by decide
  have tf : ∀ x, t x ≠ x := by decide
  let p : G.neighborSet v → G.neighborSet v := fun x => e.symm (t (e x))
  have pp (x) : p (p x) = x := by simp only [p, e.apply_symm_apply, tt, e.symm_apply_apply]
  have pf (x) : p x ≠ x := by
    intro h
    have z := congrArg e h
    rw [show p x = e.symm (t (e x)) from rfl, e.apply_symm_apply] at z
    exact tf (e x) z
  let f : Fin n → Fin n := fun x => if h : G.Adj v x then (p ⟨x,h⟩).val else x
  have act (x : G.neighborSet v) : f x.val = (p x).val := by
    simp only [f, dif_pos (show G.Adj v x.val from x.property)]
  refine ⟨f, ?_, ?_⟩
  · intro x
    by_cases h : G.Adj v x
    · let y : G.neighborSet v := ⟨x,h⟩
      change f (f y.val) = y.val
      rw [act, act, pp]
    · have hx : f x = x := dif_neg h
      rw [hx, hx]
  · intro x
    by_cases h : G.Adj v x
    · exact iff_of_true (fun he => pf ⟨x,h⟩ (Subtype.ext ((act ⟨x,h⟩).symm.trans he))) h
    · exact iff_of_false (fun he => he (dif_neg h)) h

/-- Each affected neighbor list trades v for the new mate. This
transposition also works for an unaffected list, where both labels are absent. -/
lemma smooth_degree {n : ℕ} (G : SimpleGraph (Fin (n+1))) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 6)
    (v : Fin (n+1)) (f : Fin (n+1) → Fin (n+1)) (inv : Function.Involutive f)
    (mv : ∀ x, f x ≠ x ↔ G.Adj v x) (ok : ∀ x, ¬ G.Adj x (f x))
    (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (adj : ∀ i j, F.Adj i j ↔
      G.Adj (v.succAbove i) (v.succAbove j) ∨ (i ≠ j ∧ f (v.succAbove i) = v.succAbove j)) :
    F.IsRegularOfDegree 6 := by
  intro i
  let x := v.succAbove i
  let t := Equiv.swap v (f x)
  have fv : f v = v := by
    by_contra h
    exact ((mv v).mp h).ne rfl
  have nx : f x ≠ v := fun h => v.succAbove_ne i (inv.injective (h.trans fv.symm))
  have lt (j : Fin n) : F.Adj i j ↔ G.Adj x (t (v.succAbove j)) := by
    rw [adj]
    by_cases b : v.succAbove j = f x
    · rw [b, show t (f x) = v by exact Equiv.swap_apply_right _ _]
      change G.Adj x (f x) ∨ (i ≠ j ∧ f x = f x) ↔ G.Adj x v
      rw [or_iff_right (ok x), and_iff_left rfl, G.adj_comm, ← mv x]
      exact ⟨fun ne e => ne (Fin.succAbove_right_injective (b.trans e).symm),
        fun ne e => ne (b.symm.trans (congrArg v.succAbove e.symm))⟩
    · rw [show t (v.succAbove j) = v.succAbove j from
            Equiv.swap_apply_of_ne_of_ne (v.succAbove_ne j) b]
      exact or_iff_left (fun e => b e.2.symm)
  rw [← reg x, ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun j _ => t (v.succAbove j)) ?_ ?_ ?_
  · intro j hj
    exact (G.mem_neighborFinset x _).mpr ((lt j).mp ((F.mem_neighborFinset i _).mp hj))
  · intro j _ l _ e
    exact Fin.succAbove_right_injective (t.injective e)
  · intro y hy
    have a := (G.mem_neighborFinset x _).mp hy
    have ne : t y ≠ v := by
      intro e
      have b : y = f x := t.injective (e.trans (Equiv.swap_apply_right v (f x)).symm)
      exact ok x (b ▸ a)
    obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq_iff.mpr ne
    have h : t (v.succAbove j) = y := by rw [hj]; exact Equiv.swap_apply_self _ _ _
    exact ⟨j, (F.mem_neighborFinset i j).mpr ((lt j).mpr (h.symm ▸ a)), h⟩

/-- With a full pairing, the smoothing family in the first hypothesis is nonempty. -/
lemma smooth_exists {n : ℕ} (G : SimpleGraph (Fin (n+1)))
    (v : Fin (n+1)) (f : Fin (n+1) → Fin (n+1)) (inv : Function.Involutive f) :
    ∃ F : SimpleGraph (Fin n), ∀ i j, F.Adj i j ↔
      G.Adj (v.succAbove i) (v.succAbove j) ∨ (i ≠ j ∧ f (v.succAbove i) = v.succAbove j) := by
  let F : SimpleGraph (Fin n) :=
    { Adj := fun i j => G.Adj (v.succAbove i) (v.succAbove j) ∨
        (i ≠ j ∧ f (v.succAbove i) = v.succAbove j)
      symm := by
        constructor
        rintro i j (h|⟨ne,e⟩)
        · exact .inl h.symm
        · exact .inr ⟨ne.symm, (congrArg f e.symm).trans (inv _)⟩
      loopless := ⟨fun i => fun h => h.elim (fun e => e.ne rfl) (fun e => e.1 rfl)⟩ }
  exact ⟨F, fun _ _ => Iff.rfl⟩

/-- A switch exists at each blocked pair in a regular graph larger than
the complete base case. This also shows that the switching premise below
cannot hold just because the list of candidate switches is empty. -/
lemma switch_sites {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (big : 7 < n) (reg : G.IsRegularOfDegree 6) {u w : Fin n} (e : G.Adj u w) :
    ∃ a b, G.Adj a b ∧ u ≠ a ∧ w ≠ b ∧ ¬ G.Adj u a ∧ ¬ G.Adj w b := by
  have size (x) : (insert x (G.neighborFinset x)).card = 7 := by
    rw [card_insert_of_notMem, card_neighborFinset_eq_degree, reg x]
    · simp [mem_neighborFinset]
  have lu : (insert u (G.neighborFinset u)).card < (univ : Finset (Fin n)).card := by
    rwa [size, card_fin]
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card lu
  simp only [mem_insert, mem_neighborFinset, not_or] at ha
  have hw : u ∈ insert w (G.neighborFinset w) := mem_insert_of_mem ((G.mem_neighborFinset w u).mpr e.symm)
  have lw : ((insert w (G.neighborFinset w)).erase u).card = 6 := by
    have z := card_erase_add_one hw
    rw [size] at z
    omega
  have hn : ¬ (G.neighborFinset a ⊆ insert w (G.neighborFinset w)) := by
    intro sub
    have equal : G.neighborFinset a = (insert w (G.neighborFinset w)).erase u := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        apply mem_erase.mpr
        refine ⟨?_, sub hx⟩
        rintro rfl
        exact ha.2 ((G.mem_neighborFinset a _).mp hx).symm
      · rw [lw, card_neighborFinset_eq_degree, reg a]
    have hnot : a ∉ (insert w (G.neighborFinset w)).erase u := by
      rw [← equal]
      simp [mem_neighborFinset]
    by_cases hwa : G.Adj w a
    · exact hnot (mem_erase.mpr ⟨ha.1, mem_insert_of_mem ((G.mem_neighborFinset w a).mpr hwa)⟩)
    · have z : w ∈ (insert w (G.neighborFinset w)).erase u := mem_erase.mpr
          ⟨e.ne.symm, mem_insert_self w _⟩
      rw [← equal] at z
      exact hwa ((G.mem_neighborFinset a _).mp z).symm
  obtain ⟨b,hb,nb⟩ := Finset.not_subset.mp hn
  simp only [mem_insert, mem_neighborFinset, not_or] at nb
  exact ⟨a,b, (G.mem_neighborFinset a _).mp hb, Ne.symm ha.1, Ne.symm nb.1, ha.2, nb.2⟩

lemma row_degree {n : ℕ} (G F : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel F.Adj] (x y z : Fin n)
    (h : ∀ i, F.Adj x i ↔ G.Adj x (Equiv.swap y z i)) :
    F.degree x = G.degree x := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  apply card_bij (fun i _ => Equiv.swap y z i)
  · intro i hi
    exact (G.mem_neighborFinset x _).mpr ((h i).mp ((F.mem_neighborFinset x _).mp hi))
  · exact fun _ _ _ _ e => (Equiv.swap y z).injective e
  · intro i hi
    refine ⟨Equiv.swap y z i, ?_, Equiv.swap_apply_self _ _ _⟩
    rwa [mem_neighborFinset, h, Equiv.swap_apply_self, ← mem_neighborFinset]

/-- A two-edge switch is a permutation of each of four neighbor lists. -/
lemma switch_degree {n : ℕ} (G F : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel F.Adj] (reg : G.IsRegularOfDegree 6)
    (u w a b : Fin n) (uw : G.Adj u w) (ab : G.Adj a b)
    (ua : u ≠ a) (wb : w ≠ b) (nu : ¬ G.Adj u a) (nw : ¬ G.Adj w b)
    (adj : ∀ i j, F.Adj i j ↔
          (G.Adj i j ∧ ¬ ((i = u ∧ j = w) ∨ (i = w ∧ j = u) ∨
                           (i = a ∧ j = b) ∨ (i = b ∧ j = a))) ∨
          (i = u ∧ j = a) ∨ (i = a ∧ j = u) ∨ (i = w ∧ j = b) ∨ (i = b ∧ j = w)) :
    F.IsRegularOfDegree 6 := by
  have ub : u ≠ b := by rintro rfl; exact nu ab.symm
  have wa : w ≠ a := by rintro rfl; exact nw ab
  have h₁ := uw.ne
  have h₂ := ab.ne
  have wu := uw.symm
  have ba := ab.symm
  have na : ¬ G.Adj a u := fun e => nu e.symm
  have nb : ¬ G.Adj b w := fun e => nw e.symm
  intro x
  refine Eq.trans ?_ (reg x)
  by_cases l : x = u ∨ x = b
  · apply row_degree G F x w a
    intro i
    rw [adj, Equiv.swap_apply_def]
    split_ifs <;> grind
  by_cases r : x = w ∨ x = a
  · apply row_degree G F x u b
    intro i
    rw [adj, Equiv.swap_apply_def]
    split_ifs <;> grind
  apply row_degree G F x x x
  intro i
  rw [adj, Equiv.swap_self, Equiv.refl_apply]
  grind

lemma switch_exists {n : ℕ} (G : SimpleGraph (Fin n))
    {u w a b : Fin n} (ua : u ≠ a) (wb : w ≠ b) :
    ∃ F : SimpleGraph (Fin n), ∀ i j, F.Adj i j ↔
          (G.Adj i j ∧ ¬ ((i = u ∧ j = w) ∨ (i = w ∧ j = u) ∨
                           (i = a ∧ j = b) ∨ (i = b ∧ j = a))) ∨
          (i = u ∧ j = a) ∨ (i = a ∧ j = u) ∨ (i = w ∧ j = b) ∨ (i = b ∧ j = w) := by
  let F : SimpleGraph (Fin n) :=
    { Adj := fun i j =>
          (G.Adj i j ∧ ¬ ((i = u ∧ j = w) ∨ (i = w ∧ j = u) ∨
                           (i = a ∧ j = b) ∨ (i = b ∧ j = a))) ∨
          (i = u ∧ j = a) ∨ (i = a ∧ j = u) ∨ (i = w ∧ j = b) ∨ (i = b ∧ j = w)
      symm := by
        constructor
        intro i j
        have e := G.adj_comm i j
        grind
      loopless := by
        constructor
        intro i
        have e : ¬ G.Adj i i := fun h => h.ne rfl
        grind }
  exact ⟨F, fun _ _ => Iff.rfl⟩

/-- Keep the pairing during a switch. No new edge can be a pair of f,
since both new edges touch a label already paired with the other end of uw. -/
lemma switch_improves {n : ℕ} (G F : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel F.Adj] (v : Fin n) (f : Fin n → Fin n) (inv : Function.Involutive f)
    (mv : ∀ x, f x ≠ x ↔ G.Adj v x)
    (u w a b : Fin n) (fu : f u = w) (uw : G.Adj u w)
    (ua : u ≠ a) (wb : w ≠ b) (nu : ¬ G.Adj u a) (nw : ¬ G.Adj w b)
    (adj : ∀ i j, F.Adj i j ↔
          (G.Adj i j ∧ ¬ ((i = u ∧ j = w) ∨ (i = w ∧ j = u) ∨
                           (i = a ∧ j = b) ∨ (i = b ∧ j = a))) ∨
          (i = u ∧ j = a) ∨ (i = a ∧ j = u) ∨ (i = w ∧ j = b) ∨ (i = b ∧ j = w)) :
    (∀ x, f x ≠ x ↔ F.Adj v x) ∧
    (univ.filter fun x => F.Adj x (f x)).card < (univ.filter fun x => G.Adj x (f x)).card := by
  have fw : f w = u := (congrArg f fu.symm).trans (inv u)
  have vu := (mv u).mp (by rw [fu]; exact uw.ne.symm)
  have vw := (mv w).mp (by rw [fw]; exact uw.ne)
  have vne := vu.ne
  have vnw := vw.ne
  have va : v ≠ a := by rintro rfl; exact nu vu.symm
  have vb : v ≠ b := by rintro rfl; exact nw vw.symm
  have aw : a ≠ w := by rintro rfl; exact nu uw
  have bu : b ≠ u := by rintro rfl; exact nw uw.symm
  constructor
  · intro x
    rw [mv, adj]
    grind
  · apply Finset.card_lt_card
    constructor
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      rw [adj] at hx
      have fx := inv x
      grind
    · intro sub
      have hu := sub (mem_filter.mpr ⟨mem_univ u, show G.Adj u (f u) by rwa [fu]⟩)
      have h := (mem_filter.mp hu).2
      rw [fu, adj] at h
      grind

/-- The inner induction is over a cost bound, uniformly over all graphs of
a fixed order. Thus the switched graph need not resemble the given one
geometrically. -/
lemma regular_step (star : H1) (flip : H2) {n : ℕ} (big : 7 < n+1)
    (smaller : ∀ (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
      F.IsRegularOfDegree 6 → ∃ p r, Drawing F p r) (k : ℕ) :
    ∀ (G : SimpleGraph (Fin (n+1))) [DecidableRel G.Adj],
      G.IsRegularOfDegree 6 → ∀ v f, Function.Involutive f →
      (∀ x, f x ≠ x ↔ G.Adj v x) →
      (univ.filter fun x => G.Adj x (f x)).card = k → ∃ p r, Drawing G p r := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro G inst reg v f inv mv cost
    by_cases zero : k = 0
    · have clean (x) : ¬ G.Adj x (f x) := by
        intro hx
        have lt : 0 < (univ.filter fun x => G.Adj x (f x)).card :=
          card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
        omega
      apply star n G big reg ⟨v, f, inv, mv, clean⟩
      intro t g ig mg ag
      obtain ⟨F, adj⟩ := smooth_exists G t g ig
      exact ⟨F, adj, smaller F (smooth_degree G reg t g ig mg ag F adj)⟩
    have minimal : ∀ t g, Function.Involutive g → (∀ x, g x ≠ x ↔ G.Adj t x) →
        k ≤ (univ.filter fun x => G.Adj x (g x)).card ∨ ∃ p r, Drawing G p r := by
      intro t g ig mg
      exact (le_or_gt k _).imp_right (fun lt => ih _ lt G reg t g ig mg rfl)
    by_contra bad
    refine bad (flip _ G big reg k (Nat.pos_of_ne_zero zero) ⟨v, f, inv, mv, cost⟩
      (fun t g ig mg => (minimal t g ig mg).resolve_right bad) ?_)
    intro t g ig mg kg u w a b gu uw ab ua wb nu nw
    obtain ⟨F, adj⟩ := switch_exists G ua wb
    have rf := switch_degree G F reg u w a b uw ab ua wb nu nw adj
    obtain ⟨mf, lt⟩ := switch_improves G F t g ig mg u w a b gu uw ua wb nu nw adj
    rw [kg] at lt
    exact ⟨F, adj, ih _ lt F rf t g ig mf rfl⟩

lemma regular_draw (star : H1) (flip : H2)
    (base : ∃ p r, Drawing (⊤ : SimpleGraph (Fin 7)) p r) (m : ℕ) :
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      G.IsRegularOfDegree 6 → ∃ p r, Drawing G p r := by
  induction m with
  | zero =>
    intro G _ _
    refine ⟨fun v => v.elim0, fun _ _ => ∅, ?_, ?_⟩
    · intro x; exact x.elim0
    · intro x; exact x.elim0
  | succ n ih =>
    intro G inst reg
    by_cases big : 7 < n+1
    · obtain ⟨f,inv,mv⟩ := has_pairing G reg 0
      exact regular_step star flip big ih _ G reg 0 f inv mv rfl
    · let e : Fin (n+1) → Fin 7 := Fin.castLE (Nat.le_of_not_gt big)
      have inj : Function.Injective e := fun _ _ h => Fin.ext (congrArg (@Fin.val 7) h)
      exact draw_sub e inj (fun _ _ h => show _ ≠ _ from inj.ne h.ne) base

/- K7 is known to admit a two-bend drawing (Wood, see TOPP 46).
The certificate below was obtained separately by searching layouts with a
cyclic permutation of coordinates. Rows above the diagonal give the first
bend, second bend, and three changing axes of each edge, respectively.
All checks are on closed integer intervals and use kernel reduction. -/
set_option synthInstance.maxSize 12000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma complete_seven : ∃ p r, Drawing (⊤ : SimpleGraph (Fin 7)) p r := by
  let p : Fin 7 → Point := ![![2, 2, 2], ![1, 3, 3], ![3, 3, 1], ![3, 1, 3], ![3, 4, 5], ![4, 5, 3], ![5, 3, 4]]
  let c : Fin 7 → Fin 7 → Point := ![
    ![![0,0,0], ![1, 2, 2], ![2, 2, 1], ![2, 1, 2], ![2, 4, 2], ![4, 2, 2], ![2, 2, 4]],
    ![![0,0,0], ![0,0,0], ![0, 3, 3], ![1, 0, 3], ![1, 3, 5], ![1, 6, 3], ![2, 3, 3]],
    ![![0,0,0], ![0,0,0], ![0,0,0], ![3, 3, 0], ![3, 3, 2], ![3, 5, 1], ![6, 3, 1]],
    ![![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0], ![3, 1, 6], ![3, 2, 3], ![5, 1, 3]],
    ![![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0], ![3, 5, 5], ![5, 4, 5]],
    ![![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0], ![5, 5, 3]],
    ![![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0]]]
  let d : Fin 7 → Fin 7 → Point := ![
    ![![0,0,0], ![1, 3, 2], ![3, 2, 1], ![2, 1, 3], ![2, 4, 5], ![4, 5, 2], ![5, 2, 4]],
    ![![0,0,0], ![0,0,0], ![0, 3, 1], ![3, 0, 3], ![3, 3, 5], ![4, 6, 3], ![2, 3, 4]],
    ![![0,0,0], ![0,0,0], ![0,0,0], ![3, 1, 0], ![3, 4, 2], ![3, 5, 3], ![6, 3, 4]],
    ![![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0], ![3, 4, 6], ![4, 2, 3], ![5, 3, 3]],
    ![![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0], ![4, 5, 5], ![5, 3, 5]],
    ![![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0], ![5, 5, 4]],
    ![![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0]]]
  let ax : Fin 7 → Fin 7 → Fin 3 → Fin 3 := ![
    ![![0,0,0], ![0, 1, 2], ![2, 0, 1], ![1, 2, 0], ![1, 2, 0], ![0, 1, 2], ![2, 0, 1]],
    ![![0,0,0], ![0,0,0], ![0, 2, 0], ![1, 0, 1], ![2, 0, 1], ![1, 0, 1], ![0, 2, 0]],
    ![![0,0,0], ![0,0,0], ![0,0,0], ![2, 1, 2], ![2, 1, 2], ![1, 2, 0], ![0, 2, 0]],
    ![![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0], ![2, 1, 2], ![1, 0, 1], ![0, 1, 2]],
    ![![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0], ![1, 0, 2], ![0, 1, 2]],
    ![![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0], ![0, 2, 1]],
    ![![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0], ![0,0,0]]]
  let A (u v : Fin 7) : Fin 3 → Point := ![p u, c u v, d u v]
  let B (u v : Fin 7) : Fin 3 → Point := ![c u v, d u v, p v]
  let L (u v : Fin 7) (s i : Fin 3) := min (A u v s i) (B u v s i)
  let U (u v : Fin 7) (s i : Fin 3) := max (A u v s i) (B u v s i)
  let apart (u v : Fin 7) (s : Fin 3) (x y : Fin 7) (t : Fin 3) :=
    ∃ i : Fin 3, U u v s i < L x y t i ∨ U x y t i < L u v s i
  let meet (u v : Fin 7) (s : Fin 3) (x y : Fin 7) (t : Fin 3) (w : Fin 7) :=
    ∀ i : Fin 3, max (L u v s i) (L x y t i) = p w i ∧ min (U u v s i) (U x y t i) = p w i
  have pinj : ∀ u v, (∀ i, p u i = p v i) → u = v := by decide +kernel
  have valid : ∀ u v, u < v →
      (∀ s, A u v s (ax u v s) ≠ B u v s (ax u v s) ∧
        ∀ i, i ≠ ax u v s → A u v s i = B u v s i) ∧
      ax u v 0 ≠ ax u v 1 ∧ ax u v 1 ≠ ax u v 2 ∧ apart u v 0 u v 2 := by decide +kernel
  have vert : ∀ u v, u < v → ∀ w s,
      (∀ i, L u v s i ≤ p w i ∧ p w i ≤ U u v s i) → w = u ∨ w = v := by decide +kernel
  have cross : ∀ u v, u < v → ∀ x y, x < y → (u = x → v ≠ y) → ∀ s t,
      apart u v s x y t ∨
      ((u = x ∨ u = y) ∧ meet u v s x y t u) ∨
      ((v = x ∨ v = y) ∧ meet u v s x y t v) := by decide +kernel
  let link (u v : Fin 7) (s : Fin 3) := segment (A u v s) (B u v s)
  let r (u v : Fin 7) := link u v 0 ∪ link u v 1 ∪ link u v 2
  have covered {u v} {z : Point} (hz : z ∈ r u v) : ∃ s, z ∈ link u v s := by
    rcases hz with (h|h)|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  have sep {u v s x y t} {z : Point} (h : apart u v s x y t)
      (hz : z ∈ link u v s) (hz' : z ∈ link x y t) : False := by
    obtain ⟨i, h|h⟩ := h
    · exact (not_lt_of_ge ((hz' i).1.trans (hz i).2)) h
    · exact (not_lt_of_ge ((hz i).1.trans (hz' i).2)) h
  have unique {u v s x y t w} {z : Point} (h : meet u v s x y t w)
      (hz : z ∈ link u v s) (hz' : z ∈ link x y t) : z = p w := by
    funext i
    exact le_antisymm ((le_min (hz i).2 (hz' i).2).trans (h i).2.le)
      ((h i).1.ge.trans (max_le (hz i).1 (hz' i).1))
  refine ⟨p, r, fun u v h => pinj u v (congrFun h), ?_⟩
  intro u v uv _
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h,n₁,n₂,dis⟩ := valid u v uv
    exact Or.inr (Or.inr ⟨c u v, d u v, ax u v 0, ax u v 1, ax u v 2, h 0, h 1,
      h 2, n₁, n₂, Set.disjoint_left.mpr (fun _ => sep dis), rfl⟩)
  · intro w hw
    obtain ⟨s,hs⟩ := covered hw
    exact vert u v uv w s hs
  · intro x y xy _ ne z hz hz'
    obtain ⟨s,hs⟩ := covered hz
    obtain ⟨t,ht⟩ := covered hz'
    rcases cross u v uv x y xy (fun h e => ne (Prod.ext h e)) s t with ha|⟨e,h⟩|⟨e,h⟩
    · exact (sep ha hs ht).elim
    · exact ⟨u,.inl rfl,e,unique h hs ht⟩
    · exact ⟨v,.inr rfl,e,unique h hs ht⟩

theorem main : H1 → H2 → type_of% @OMA.S_e_topp46_3d_orth_2bend.main := by
  intro star flip n G inst h
  obtain ⟨F,d,f,inj,adj,rf⟩ := regular_extension G h
  exact draw_sub f inj (fun x y => (adj x y).mp)
    (@regular_draw star flip complete_seven _ F d rf)

end OMA.R_e_topp46_3d_orth_2bend_R1
