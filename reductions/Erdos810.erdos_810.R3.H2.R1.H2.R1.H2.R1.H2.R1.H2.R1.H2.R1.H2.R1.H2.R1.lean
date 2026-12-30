import OMAReductions.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

-- Credit: @surjray
/-
# Erdős 810 via two hitting set tests

The open H2 contains no global coloring and no matching list.
After a small deletion find a set where conflicts can occur only
within a column group. After any small further deletion in that set
find a large safe matching. All conflicts use the original graph.

Theorem extract packs disjoint matchings and then disjoint sets.
It recovers the two color labels without losing density. Conversely
labels_to_layers verifies both tests from labels with a factor of three.
Theorem selectors proves H1. Sampling one primary label and independent
secondary labels for the groups gives the exact remote pair counts
for the parent hypothesis.
-/

namespace OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset SimpleGraph

/-- One coarse choice and independent local choices at the column groups. -/
def H1 : Prop :=
  ∀ b m : ℕ, 0 < m →
    ∃ (q : ℕ) (h : Fin (b * m * (q * m)) → Fin b)
      (k : Fin (b * m * (q * m)) → Fin b → Fin m),
      0 < q ∧
      (∀ (a i : Fin b) (u : Fin m),
        (∑ t, if h t = a ∧ k t i = u then 1 else 0 : ℕ) = q * m) ∧
      (∀ (a i j : Fin b) (u v : Fin m), i ≠ j →
        (∑ t, if h t = a ∧ k t i = u ∧ k t j = v then 1 else 0 : ℕ) = q)

/-- Each deletion is chosen after the preceding set is known.
The conflict relation tests both orientations of the edges. -/
def H2 : Prop :=
  ∃ K k : ℕ, 0 < K ∧ 0 < k ∧
    ∀ N b m : ℕ, k ≤ b → k ≤ m → 2 * (b * m) ≤ N → N ≤ 4 * (b * m) →
    let n := b * m
    ∃ (G : SimpleGraph (Fin N)) (T : Finset (Sym2 (Fin N)))
      (l r : Fin n → Fin N) (x y : Sym2 (Fin N) → Fin n),
      Function.Injective l ∧ Function.Injective r ∧ (∀ i j, l i ≠ r j) ∧
      (∀ e ∈ T, e = s(l (x e), r (y e))) ∧
      (↑T : Set (Sym2 (Fin N))) ⊆ G.edgeSet ∧
      ∃ (C : Fin n → Fin b) (J : Fin n → Fin m),
        (∀ i j, C i = C j → J i = J j → i = j) ∧
        let bad (e f : Sym2 (Fin N)) := ∃ i j u v, e = s(i,j) ∧ f = s(u,v) ∧
          (i = u ∧ j ≠ v ∨ Erdos810.IsC4 G i j u v)
        ∀ D : Finset (Sym2 (Fin N)), D ⊆ T → K * D.card < N ^ 2 →
          ∃ F : Finset (Sym2 (Fin N)), F ⊆ T \ D ∧
            (∀ e ∈ F, ∀ f ∈ F, bad e f → C (y e) = C (y f)) ∧
            ∀ E : Finset (Sym2 (Fin N)), E ⊆ F → K * b * E.card < N ^ 2 →
              ∃ P : Finset (Sym2 (Fin N)), P ⊆ F \ E ∧
                (∀ e ∈ P, ∀ f ∈ P, ¬bad e f) ∧ N ^ 2 ≤ K * b * (m * P.card)

/-- Two extra coordinates let us count fibers by swapping the specified
values into those coordinates, with no restrictions on the group count. -/
theorem selectors : H1 := by
  classical
  intro b m hm
  let q := Fintype.card (Fin b → Fin m)
  let X := Fin b × (Fin b → Fin m) × Fin m × Fin m
  let enc := Fintype.equivFinOfCardEq (α := X) (n := b * m * (q * m))
    (by simp [X, q]; ring)
  let fst (i : Fin b) : X → X :=
    fun z => (z.1, Function.update z.2.1 i z.2.2.1, z.2.1 i, z.2.2.2)
  let snd (j : Fin b) : X → X :=
    fun z => (z.1, Function.update z.2.1 j z.2.2.2, z.2.2.1, z.2.1 j)
  have hf (i : Fin b) : Function.Involutive (fst i) := by
    rintro ⟨a, k, u, v⟩
    simp [fst, Function.update_idem]
  have hs (j : Fin b) : Function.Involutive (snd j) := by
    rintro ⟨a, k, u, v⟩
    simp [snd, Function.update_idem]
  refine ⟨q, fun t => (enc.symm t).1, fun t => (enc.symm t).2.1, ?_, ?_, ?_⟩
  · exact Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0,hm⟩⟩
  · intro a i u
    let F : X → ℕ := fun z => if z.1 = a ∧ z.2.1 i = u then 1 else 0
    rw [enc.symm.sum_comp F, ← Equiv.sum_comp (hs i).toPerm F]
    simp only [ite_and, Function.Involutive.toPerm, Equiv.coe_fn_mk, Function.update_self,
      Fintype.sum_prod_type, sum_ite_irrel, sum_ite_eq', mem_univ, ↓reduceIte, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, mul_one, Fintype.card_pi,
      prod_const, Nat.cast_pow, mul_zero, X, F, snd, q]
  · intro a i j u v hij
    let F : X → ℕ := fun z => if z.1 = a ∧ z.2.1 i = u ∧ z.2.1 j = v then 1 else 0
    let e := ((hf i).toPerm).trans ((hs j).toPerm)
    rw [enc.symm.sum_comp F, ← e.sum_comp F]
    simp [F, e, Function.Involutive.toPerm, fst, snd, Fintype.sum_prod_type, X, q,
      Function.update_of_ne hij, ite_and]

/-- If every small deletion leaves a large good set, choose disjoint good sets
until the target is reached. The remaining slots may be empty. -/
theorem peel {α : Type} [DecidableEq α] (T : Finset α) (r L w : ℕ) (good : Finset α → Prop)
    (hr : 0 < r)
    (find : ∀ D : Finset α, D ⊆ T → L * D.card < w →
      ∃ A : Finset α, A ⊆ T \ D ∧ good A ∧ w ≤ L * (r * A.card)) :
    ∃ F : Fin r → Finset α, (∀ i, F i ⊆ T) ∧ (∀ i, (F i).Nonempty → good (F i)) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ w ≤ L * ∑ i, (F i).card := by
  have build (k : ℕ) (hk : k ≤ r) :
      ∃ F : Fin k → Finset α, (∀ i, F i ⊆ T) ∧ (∀ i, (F i).Nonempty → good (F i)) ∧
        (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ k * w ≤ r * (L * ∑ i, (F i).card) := by
    induction k with
    | zero => exact ⟨fun _ => ∅, by simp⟩
    | succ k ih =>
      obtain ⟨F, sub, ok, sep, count⟩ := ih (Nat.le_of_succ_le hk)
      let D := univ.biUnion F
      have dt : D ⊆ T := by
        intro x hx
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
        exact sub i hi
      obtain ⟨A, away, valid, size⟩ : ∃ A : Finset α, A ⊆ T \ D ∧ (A.Nonempty → good A) ∧
          (k+1) * w ≤ r * (L * (A.card + ∑ i, (F i).card)) := by
        by_cases h : L * D.card < w
        · obtain ⟨A, ha, ga, la⟩ := find D dt h
          refine ⟨A, ha, fun _ => ga, ?_⟩
          calc
            (k+1) * w = w + k*w := by ring
            _ ≤ L * (r * A.card) + r * (L * ∑ i, (F i).card) := Nat.add_le_add la count
            _ = _ := by ring
        · have b : w ≤ L * ∑ i, (F i).card :=
            (Nat.not_lt.mp h).trans (Nat.mul_le_mul_left _ card_biUnion_le)
          refine ⟨∅, empty_subset _, by simp, ?_⟩
          simpa only [card_empty, zero_add] using Nat.mul_le_mul hk b
      have apart (j : Fin k) : Disjoint A (F j) := by
        refine disjoint_left.mpr ?_
        intro x hx hy
        exact (mem_sdiff.mp (away hx)).2 (mem_biUnion.mpr ⟨j, mem_univ _, hy⟩)
      let G : Fin (k+1) → Finset α := Fin.cons A F
      refine ⟨G, ?_, ?_, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact Subset.trans away sdiff_subset
        | succ j => exact sub j
      · intro i
        cases i using Fin.cases with
        | zero => exact valid
        | succ j => exact ok j
      · intro i j ne
        cases i using Fin.cases <;> cases j using Fin.cases
        · exact (ne rfl).elim
        · exact apart _
        · exact (apart _).symm
        · exact sep _ _ (fun eq => ne (congrArg Fin.succ eq))
      · simpa only [G, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] using size
  obtain ⟨F, sub, ok, sep, count⟩ := build r le_rfl
  exact ⟨F, sub, ok, sep, Nat.le_of_mul_le_mul_left count hr⟩

/-- Mark disjoint pieces by their indices. Empty pieces may be
used for padding as soon as the target is met. -/
theorem pack {α : Type} [DecidableEq α] (T : Finset α) (r L w : ℕ)
    (good : Finset α → Prop) (hr : 0 < r) (empty : good ∅)
    (find : ∀ D : Finset α, D ⊆ T → L * D.card < w →
      ∃ A : Finset α, A ⊆ T \ D ∧ good A ∧ w ≤ L * (r * A.card)) :
    ∃ S : Finset α, S ⊆ T ∧ w ≤ L * S.card ∧
      ∃ (U : Fin r → Finset α) (h : α → Fin r),
        (∀ i, good (U i)) ∧ ∀ e ∈ S, e ∈ U (h e) := by
  classical
  obtain ⟨U, sub, ok, dis, bound⟩ := peel T r L w good hr find
  let S := univ.biUnion U
  have size : S.card = ∑ i, (U i).card :=
    card_biUnion (fun i _ j _ ne => dis i j ne)
  have label (e : α) : ∃ i, e ∉ S ∨ e ∈ U i := by
    by_cases he : e ∈ S
    · obtain ⟨i,_,x⟩ := mem_biUnion.mp he
      exact ⟨i, Or.inr x⟩
    · exact ⟨⟨0,hr⟩, Or.inl he⟩
  choose h hit using label
  refine ⟨S, biUnion_subset.mpr (fun i _ => sub i), by rwa [size], U,h,?_,
    fun e he => (hit e).resolve_left (not_not.mpr he)⟩
  intro i
  by_cases hi : (U i).Nonempty
  · exact ok i hi
  · rwa [not_nonempty_iff_eq_empty.mp hi]

set_option maxHeartbeats 1000000 in
/-- First pack safe matchings inside each compatible set, then pack the
resulting sets globally. Both uses preserve the stated density constant. -/
theorem extract {α : Type} [DecidableEq α] (T : Finset α) (b m K w : ℕ)
    (hb : 0 < b) (hm : 0 < m) (g : α → Fin b) (bad : α → α → Prop)
    (find : ∀ D : Finset α, D ⊆ T → K * D.card < w →
      ∃ F : Finset α, F ⊆ T \ D ∧
        (∀ e ∈ F, ∀ f ∈ F, bad e f → g e = g f) ∧
        ∀ E : Finset α, E ⊆ F → K * b * E.card < w →
          ∃ P : Finset α, P ⊆ F \ E ∧
            (∀ e ∈ P, ∀ f ∈ P, ¬bad e f) ∧ w ≤ K * b * (m * P.card)) :
    ∃ S : Finset α, S ⊆ T ∧ w ≤ K * S.card ∧
      ∃ (h : α → Fin b) (z : α → Fin m),
        ∀ e ∈ S, ∀ f ∈ S, h e = h f → bad e f → g e = g f ∧ z e ≠ z f := by
  classical
  let safe (U : Finset α) := ∀ e ∈ U, ∀ f ∈ U, ¬bad e f
  let good (A : Finset α) := ∃ z : α → Fin m,
    ∀ e ∈ A, ∀ f ∈ A, bad e f → g e = g f ∧ z e ≠ z f
  have zero : good ∅ := ⟨fun _ => ⟨0,hm⟩, by simp⟩
  have outer (D : Finset α) (sub : D ⊆ T) (small : K * D.card < w) :
      ∃ A : Finset α, A ⊆ T \ D ∧ good A ∧ w ≤ K * (b * A.card) := by
    obtain ⟨F, incl, compat, inner⟩ := find D sub small
    obtain ⟨A, inF, size, V, z, free, hit⟩ :=
      pack F m (K * b) w safe hm (by simp [safe]) inner
    refine ⟨A, Subset.trans inF incl, ⟨z, ?_⟩, by rwa [← Nat.mul_assoc]⟩
    intro e he f hf conflict
    refine ⟨compat e (inF he) f (inF hf) conflict, ?_⟩
    intro equal
    have hx := hit e he
    rw [equal] at hx
    exact free (z f) e hx f (hit f hf) conflict
  obtain ⟨S,inT,size,U,h,ready,hit⟩ := pack T b K w good hb zero outer
  unfold good at ready
  choose z split using ready
  refine ⟨S,inT,size,h,(fun e => z (h e) e),?_⟩
  intro e he f hf equal conflict
  have hx := hit e he
  change g e = g f ∧ z (h e) e ≠ z (h f) f
  rw [equal] at hx ⊢
  exact split (h f) e hx f (hit f hf) conflict

/-- In the reverse direction a large primary fiber and then a large secondary
fiber survive the two deletions. Each deletion consumes less than a third
of the common target. -/
theorem labels_to_layers {α : Type} [DecidableEq α] (T : Finset α) (b m K w : ℕ)
    (hb : 0 < b) (hm : 0 < m) (density : w ≤ K * T.card)
    (h : α → Fin b) (z : α → Fin m) (g : α → Fin b) (bad : α → α → Prop)
    (rule : ∀ e ∈ T, ∀ f ∈ T, h e = h f → bad e f → g e = g f ∧ z e ≠ z f) :
    ∀ D : Finset α, D ⊆ T → 3 * K * D.card < w →
      ∃ F : Finset α, F ⊆ T \ D ∧ (∀ e ∈ F, ∀ f ∈ F, bad e f → g e = g f) ∧
        ∀ E : Finset α, E ⊆ F → 3 * K * b * E.card < w →
          ∃ P : Finset α, P ⊆ F \ E ∧ (∀ e ∈ P, ∀ f ∈ P, ¬bad e f) ∧
            w ≤ 3 * K * b * (m * P.card) := by
  have large (S : Finset α) (r : ℕ) (hr : 0 < r) (c : α → Fin r) :
      ∃ i : Fin r, S.card ≤ r * (S.filter (fun x => c x = i)).card := by
    let f := fun i => (S.filter (fun x => c x = i)).card
    obtain ⟨i, _, best⟩ := exists_max_image univ f ⟨⟨0, hr⟩, mem_univ _⟩
    refine ⟨i, ?_⟩
    calc
      S.card = ∑ j, f j := card_eq_sum_card_fiberwise (f := c) (fun _ _ => mem_univ _)
      _ ≤ ∑ _j : Fin r, f i := sum_le_sum best
      _ = r * f i := by simp
  intro D subD smallD
  obtain ⟨a, ca⟩ := large (T \ D) b hb h
  let F := (T \ D).filter (fun x => h x = a)
  have common (e : α) (he : e ∈ F) (f : α) (hf : f ∈ F) :
      bad e f → g e = g f ∧ z e ≠ z f := by
    obtain ⟨ed, ae⟩ := mem_filter.mp he
    obtain ⟨fd, af⟩ := mem_filter.mp hf
    exact rule e (mem_sdiff.mp ed).1 f (mem_sdiff.mp fd).1 (ae.trans af.symm)
  refine ⟨F, filter_subset _ _, fun e he f hf x => (common e he f hf x).1, ?_⟩
  intro E subE smallE
  obtain ⟨u, cu⟩ := large (F \ E) m hm z
  let P := (F \ E).filter (fun x => z x = u)
  refine ⟨P, filter_subset _ _, ?_, ?_⟩
  · intro e he f hf x
    obtain ⟨ee, ue⟩ := mem_filter.mp he
    obtain ⟨fe, uf⟩ := mem_filter.mp hf
    exact (common e (mem_sdiff.mp ee).1 f (mem_sdiff.mp fe).1 x).2 (ue.trans uf.symm)
  · have cf : F.card ≤ m * P.card + E.card :=
      (card_sdiff_add_card_eq_card subE).symm.le.trans (Nat.add_le_add_right cu _)
    have ct : T.card ≤ b * (m * P.card + E.card) + D.card :=
      (card_sdiff_add_card_eq_card subD).symm.le.trans
        (Nat.add_le_add_right (ca.trans (Nat.mul_le_mul_left b cf)) _)
    have total := density.trans (Nat.mul_le_mul_left K ct)
    simp only [Nat.mul_add, Nat.mul_assoc] at total smallD smallE ⊢
    omega

set_option maxHeartbeats 1200000 in
/-- Expand the two tests of membership, then count using the selectors. -/
theorem pair_sum {α : Type} [DecidableEq α] {b m M q : ℕ}
    (T : Finset α) (h c : α → Fin b) (z : α → Fin m)
    (H : Fin M → Fin b) (k : Fin M → Fin b → Fin m)
    (two : ∀ (a i j : Fin b) (u v : Fin m), i ≠ j →
      (∑ t, if H t = a ∧ k t i = u ∧ k t j = v then 1 else 0 : ℕ) = q)
    (Z : α → α → ℤ) :
    let P := fun t => T.filter (fun e => H t = h e ∧ k t (c e) = z e)
    (∑ t, ∑ e ∈ P t, ∑ w ∈ P t, if c e = c w then 0 else Z e w) =
      (q : ℤ) * ∑ e ∈ T, ∑ w ∈ T, if c e = c w then 0 else
        if h e = h w then Z e w else 0 := by
  classical
  let hit := fun (t : Fin M) (e : α) => H t = h e ∧ k t (c e) = z e
  let V := fun e w => if c e = c w then 0 else Z e w
  let term := fun (t : Fin M) e w => if hit t e ∧ hit t w then V e w else 0
  intro P
  have per (t : Fin M) :
      (∑ e ∈ P t, ∑ w ∈ P t, V e w) = ∑ e ∈ T, ∑ w ∈ T, term t e w := by
    simp only [P, sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases he : H t = h e ∧ k t (c e) = z e <;> simp [term, hit, he]
  change (∑ t, ∑ e ∈ P t, ∑ w ∈ P t, V e w) = _
  simp_rw [per]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  by_cases ce : c e = c w
  · simp [term, V, ce]
  by_cases he : h e = h w
  · have count := congrArg (fun a : ℕ => (a : ℤ)) (two (h e) (c e) (c w) (z e) (z w) ce)
    push_cast at count
    rw [← count, sum_mul]
    refine sum_congr rfl fun t _ => ?_
    by_cases hx : H t = h e <;> simp [term, V, hit, ce, ← he, hx, ite_mul]
  · have never (t : Fin M) : ¬(hit t e ∧ hit t w) :=
      fun hh => he (hh.1.1.symm.trans hh.2.1)
    simp [term, never, he, ce]

set_option maxHeartbeats 1500000 in
/-- Regroup by the two original columns and the common primary color. -/
theorem by_class {α : Type} [DecidableEq α] {n b : ℕ}
    (T : Finset α) (x y : α → Fin n) (h : α → Fin b) (C : Fin n → Fin b)
    (coords : Set.InjOn (fun e => (x e, y e)) (↑T))
    (Z : Fin n → Fin n → Fin n → Fin n → ℤ) :
    let U := fun u a => (T.filter (fun e => y e = u ∧ h e = a)).image x
    (∑ e ∈ T, ∑ w ∈ T, if C (y e) = C (y w) then 0 else
      if h e = h w then Z (x e) (y w) (x w) (y e) else 0) =
      ∑ u, ∑ v, ∑ a ∈ (if C u = C v then ∅ else univ : Finset (Fin b)),
        ∑ i ∈ U u a, ∑ j ∈ U v a, Z i v j u := by
  classical
  let F := fun u a => T.filter (fun e => y e = u ∧ h e = a)
  intro U
  have inj (u : Fin n) (a : Fin b) : Set.InjOn x (↑(F u a)) := by
    intro e he w hw eq
    obtain ⟨ht, hy, _⟩ := mem_filter.mp he
    obtain ⟨hs, hz, _⟩ := mem_filter.mp hw
    exact coords ht hs (Prod.ext eq (hy.trans hz.symm))
  let term := fun u v a e w =>
    if h e = a then if y w = v then if y e = u then
      if C u = C v then (0 : ℤ) else if h e = h w then Z (x e) v (x w) u else 0
      else 0 else 0 else 0
  have per (u v : Fin n) :
      (∑ a ∈ (if C u = C v then ∅ else univ : Finset (Fin b)),
        ∑ i ∈ U u a, ∑ j ∈ U v a, Z i v j u) =
      ∑ a, ∑ e ∈ T, ∑ w ∈ T, term u v a e w := by
    by_cases eq : C u = C v
    · simp [eq, term]
    rw [if_neg eq]
    refine sum_congr rfl fun a _ => ?_
    change (∑ i ∈ (F u a).image x, ∑ j ∈ (F v a).image x, Z i v j u) = _
    rw [sum_image (inj u a)]
    simp_rw [sum_image (inj v a)]
    simp only [F, sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases hy : y e = u <;> by_cases ha : h e = a <;>
      simp [term, eq, hy, ha, ite_and, eq_comm (a := a)]
  simp_rw [per]
  have swap {β : Type} [Fintype β] (W : β → α → α → ℤ) :
      (∑ u, ∑ e ∈ T, ∑ w ∈ T, W u e w) = ∑ e ∈ T, ∑ w ∈ T, ∑ u, W u e w := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [swap]
  refine sum_congr rfl fun e _ => sum_congr rfl fun w _ => ?_
  simp [term]

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  rintro chooseSlots ⟨K, k, hK, hk, boards⟩
  refine ⟨K, k, hK, hk, ?_⟩
  intro N b m hb hm lo hi
  obtain ⟨G,W,l,r,x,y,hl,hr,dis,coordW,subW,C,J,codes,find⟩ :=
    boards N b m hb hm lo hi
  obtain ⟨T,inW,density,h,z,rule⟩ := extract W b m K (N ^ 2) (hk.trans_le hb)
    (hk.trans_le hm) (fun e => C (y e)) _ find
  have coord (e) (he : e ∈ T) := coordW e (inW he)
  have sub : (↑T : Set (Sym2 (Fin N))) ⊆ G.edgeSet := fun _ he => subW (inW he)
  obtain ⟨q,H,I,hq,one,two⟩ := chooseSlots b m (hk.trans_le hm)
  let P := fun t => T.filter (fun e => H t = h e ∧ I t (C (y e)) = z e)
  let U := fun u a => (T.filter (fun e => y e = u ∧ h e = a)).image x
  let B := fun u v => (if C u = C v then ∅ else univ : Finset (Fin b))
  have coords : Set.InjOn (fun e => (x e,y e)) (↑T) := by
    intro e he w hw eq
    obtain ⟨hx,hy⟩ := Prod.mk.inj eq
    exact (coord e he).trans (by rw [hx, hy]; exact (coord w hw).symm)
  have avoid (t : Fin (b * m * (q * m))) (i j u v : Fin N)
      (he : s(i,j) ∈ P t) (hw : s(u,v) ∈ P t) :
      ¬(i = u ∧ j ≠ v ∨ Erdos810.IsC4 G i j u v) := by
    obtain ⟨et,ec,ez⟩ := mem_filter.mp he
    obtain ⟨wt,wc,wz⟩ := mem_filter.mp hw
    intro bad
    obtain ⟨same,ne⟩ := rule _ et _ wt (ec.symm.trans wc) ⟨i,j,u,v,rfl,rfl,bad⟩
    rw [same] at ez
    exact ne (ez.symm.trans wz)
  refine ⟨G,T,l,r,x,y,hl,hr,dis,coord,sub,density,q,P,C,J,U,B,
      (fun _ _ a => a),hq,codes,?_,?_,?_,?_,?_⟩
  · intro t
    refine ⟨filter_subset _ _, ?_, ?_⟩
    · intro i j v he hw
      exact Classical.byContradiction fun ne => avoid t i j i v he hw (Or.inl ⟨rfl,ne⟩)
    · intro i j u v cycle he hw
      exact avoid t i j u v he hw (Or.inr cycle)
  · intro e he
    simpa only [P, mem_filter, he, true_and] using one (h e) (C (y e)) (z e)
  · intro u a _ c _ ne
    refine Finset.disjoint_left.mpr ?_
    intro i ia ic
    obtain ⟨e,het,hxe⟩ := mem_image.mp ia
    obtain ⟨w,hwt,hxw⟩ := mem_image.mp ic
    obtain ⟨he,ye,ae⟩ := mem_filter.mp het
    obtain ⟨hw,yw,aw⟩ := mem_filter.mp hwt
    have eq : e = w := coords he hw (Prod.ext (hxe.trans hxw.symm) (ye.trans yw.symm))
    exact ne (ae.symm.trans ((congrArg h eq).trans aw))
  · exact fun _ _ _ _ _ _ eq => eq
  · intro Z
    exact (pair_sum T h (fun e => C (y e)) z H I two
      (fun e w => Z (x e) (y w) (x w) (y e))).trans
      (congrArg (fun t : ℤ => (q : ℤ) * t) (by_class T x y h C coords Z))

end OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
