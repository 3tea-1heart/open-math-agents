import OMAReductions.R_arxiv_2504_19201_R1

-- Credit: @kumagi
/-!
# Improving a five-cycle double cover using three even subgraphs

Source: Mazzuoccolo and Mkrtchyan, arXiv:2504.19201, Conjectures 9–11.
The parent asks for the implication on a single graph. This reduction assumes
neither a Petersen coloring nor the conjectured quantitative bound.

* Minimize the number of vertices missed by layer zero. On each region whose
  boundary avoids the symmetric difference of layers zero and j, swapping
  just in that region is legal. Thus layer zero wins or ties on every region.
* If the minimum is still too large, it suffices to improve it by one vertex.
  Only three even layers are requested. An unused edge forces both remaining
  layers, a singly used edge permits a choice, and a twice used edge forbids both.
* The fourth layer is a binary boundary problem. The proof identifies the
  exact obstruction by linear separation and reduces the checks to individual
  components of the singly used edges on at most half the labels. The fifth
  layer is then even by double counting. This construction also works with
  parallel edges, isolated labels and a non-spanning set of free edges.

The outstanding improvement problems distinguish graphs with and without
a two-edge cut. No claim is made that the regional inequalities alone suffice.
-/
namespace OMA.R_arxiv_2504_19201_R1_H2_R2

open OMA.S_arxiv_2504_19201 OMA.R_arxiv_2504_19201_R1 Finset
open scoped Classical

/-- Over the binary field, every linear functional is a sum over a subset of coordinates. -/
lemma cut_functional {n : ℕ} (f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    ∃ S : Finset (Fin n), ∀ x, f x = ∑ v ∈ S, x v := by
  let b (v : Fin n) : Fin n → ZMod 2 := Pi.single v 1
  refine ⟨univ.filter fun v => f (b v) = 1, fun x => ?_⟩
  have dec : ∑ v, x v • b v = x := by
    ext w
    simp [b, Finset.sum_apply, Pi.single_apply]
  calc
    f x = f (∑ v, x v • b v) := congrArg f dec.symm
    _ = ∑ v, x v * f (b v) := by simp [map_sum]
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro v _
      rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (f (b v)) with h | h <;> simp [h]

/-- The cut test is exactly the obstruction to prescribing a binary boundary.
The columns outside U are not available for the repair. -/
lemma binary_cut {n m : ℕ} (U : Set (Fin m)) (w : Fin m → Fin n → ZMod 2)
    (b : Fin n → ZMod 2) :
    (∀ S : Finset (Fin n), (∀ e ∈ U, ∑ v ∈ S, w e v = 0) → ∑ v ∈ S, b v = 0) ↔
    ∃ T : Set (Fin m), T ⊆ U ∧ (∑ e, if e ∈ T then w e else 0) = b := by
  constructor
  · intro cut
    let a (e : Fin m) : Fin n → ZMod 2 := if e ∈ U then w e else 0
    have span : b ∈ Submodule.span (ZMod 2) (Set.range a) := by
      by_contra no
      obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_notMem no
      obtain ⟨S, rep⟩ := cut_functional f
      apply hf
      rw [rep]
      apply cut S
      intro e he
      have zero : f (a e) = 0 :=
        hker (Submodule.subset_span (Set.mem_range_self e))
      simpa [a, he, rep] using zero
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp span
    refine ⟨{e | e ∈ U ∧ c e = 1}, fun _ h => h.1, ?_⟩
    rw [← hc]
    apply sum_congr rfl
    intro e _
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (c e) with h | h <;> simp [a, h]
  · rintro ⟨T, sub, rfl⟩ S hs
    simp only [Finset.sum_apply]
    rw [sum_comm]
    apply sum_eq_zero
    intro e _
    by_cases he : e ∈ T
    · simpa [he] using hs e (sub he)
    simp [he]

lemma degree_sum {n m : ℕ} (G : Graph (Fin n) (Fin m)) (X : Set (Fin m)) (v : Fin n) :
    degreeIn G X v = ∑ e, if G.Inc e v ∧ e ∈ X then (1 : ℕ) else 0 := by
  have eq : G.incidenceSet v ∩ X = {e | G.Inc e v ∧ e ∈ X} := by
    ext e
    simp [Graph.mem_incidenceSet]
  unfold degreeIn
  rw [eq, ncard_setOf_fin]

lemma degree_union {n m : ℕ} (G : Graph (Fin n) (Fin m))
    (X Y : Set (Fin m)) (dis : ∀ e ∈ X, e ∉ Y) (v : Fin n) :
    degreeIn G (X ∪ Y) v = degreeIn G X v + degreeIn G Y v := by
  simp only [degree_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases hx : e ∈ X
  · simp [hx, dis e hx]
  simp [hx]

lemma even_cast (r : ℕ) : Even r ↔ (r : ZMod 2) = 0 := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

/-- Forced edges F can be completed to an even subgraph using only U exactly
when their incidence count is even on each cut avoided by U. -/
lemma completion {n m : ℕ} (G : Graph (Fin n) (Fin m)) (F U : Set (Fin m))
    (dis : ∀ e ∈ F, e ∉ U) :
    (∀ S : Finset (Fin n),
      (∀ e ∈ U, Even (∑ v ∈ S, if G.Inc e v then (1 : ℕ) else 0)) →
      Even (∑ v ∈ S, degreeIn G F v)) ↔
    ∃ T : Set (Fin m), T ⊆ U ∧ ∀ v, Even (degreeIn G (F ∪ T) v) := by
  let w (e : Fin m) (v : Fin n) : ZMod 2 := if G.Inc e v then 1 else 0
  let b (v : Fin n) : ZMod 2 := degreeIn G F v
  have test : (∀ S : Finset (Fin n),
      (∀ e ∈ U, Even (∑ v ∈ S, if G.Inc e v then (1 : ℕ) else 0)) →
      Even (∑ v ∈ S, degreeIn G F v)) ↔
      ∀ S : Finset (Fin n), (∀ e ∈ U, ∑ v ∈ S, w e v = 0) → ∑ v ∈ S, b v = 0 := by
    simp only [even_cast, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, w, b]
  rw [test, binary_cut]
  refine exists_congr fun T => and_congr_right fun sub => ?_
  have eq (v : Fin n) : (∑ e, if e ∈ T then w e else 0) v =
      (degreeIn G T v : ZMod 2) := by
    rw [Finset.sum_apply, degree_sum, Nat.cast_sum]
    apply sum_congr rfl
    intro e _
    by_cases he : e ∈ T <;> simp [w, he]
  rw [funext_iff]
  refine forall_congr' fun v => ?_
  rw [eq, degree_union G F T (fun e hf ht => dis e hf (sub ht)), even_cast, Nat.cast_add]
  change (degreeIn G T v : ZMod 2) = b v ↔ b v + (degreeIn G T v : ZMod 2) = 0
  exact (show ∀ a b : ZMod 2, b = a ↔ a + b = 0 by decide) _ _

lemma hand {n m : ℕ} (G : Graph (Fin n) (Fin m))
    (loop : ∀ e v, ¬ G.IsLoopAt e v) (e : Fin m) (he : e ∈ G.edgeSet) :
    Even (∑ v, if G.Inc e v then (1 : ℕ) else 0) := by
  obtain ⟨x, y, h⟩ := Graph.exists_isLink_of_mem_edgeSet he
  have ne : x ≠ y := by
    rintro rfl
    exact loop e x h
  have pair : {v | G.Inc e v} = ({x, y} : Set (Fin n)) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun hv => hv.eq_or_eq_of_isLink h, by
      rintro (rfl | rfl)
      · exact h.inc_left
      · exact h.inc_right⟩
  rw [← ncard_setOf_fin (fun v => G.Inc e v), pair]
  simp [ne]

/-- Only single free components of at most half the ambient order need testing.
This also tests isolated vertices, whose forced degree must be even. -/
lemma small_cuts {n m : ℕ} (G : Graph (Fin n) (Fin m)) (loop : ∀ e v, ¬ G.IsLoopAt e v)
    (F U : Set (Fin m)) (fs : F ⊆ G.edgeSet) (us : U ⊆ G.edgeSet)
    (small : (∀ S : Finset (Fin n), S.Nonempty → 2 * S.card ≤ n →
      (∀ e ∈ U, Even (∑ v ∈ S, if G.Inc e v then (1 : ℕ) else 0)) →
      (∀ R : Finset (Fin n), R ⊂ S → R.Nonempty →
        ∃ e ∈ U, ¬ Even (∑ v ∈ R, if G.Inc e v then (1 : ℕ) else 0)) →
      Even (∑ v ∈ S, degreeIn G F v))) :
    (∀ S : Finset (Fin n),
      (∀ e ∈ U, Even (∑ v ∈ S, if G.Inc e v then (1 : ℕ) else 0)) →
      Even (∑ v ∈ S, degreeIn G F v)) := by
  have low (S : Finset (Fin n)) (size : 2 * S.card ≤ n)
      (closed : ∀ e ∈ U, Even (∑ v ∈ S, if G.Inc e v then (1 : ℕ) else 0)) :
      Even (∑ v ∈ S, degreeIn G F v) := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases ne : S.Nonempty
      · by_cases proper : ∃ R : Finset (Fin n), R ⊂ S ∧ R.Nonempty ∧
            ∀ e ∈ U, Even (∑ v ∈ R, if G.Inc e v then (1 : ℕ) else 0)
        · obtain ⟨R, sub, rn, rc⟩ := proper
          have lt := sdiff_ssubset sub.1 rn
          rw [← sum_sdiff sub.1]
          refine Even.add (ih _ lt (by have := card_lt_card lt; omega) ?_)
            (ih _ sub (by have := card_lt_card sub; omega) rc)
          intro e he
          have ev := closed e he
          rw [← sum_sdiff sub.1, Nat.even_add] at ev
          exact ev.mpr (rc e he)
        apply small S ne size closed
        intro R sub rn
        by_contra! h
        exact proper ⟨R, sub, rn, h⟩
      · simp [not_nonempty_iff_eq_empty.mp ne]
  intro S closed
  by_cases sz : 2 * S.card ≤ n
  · exact low S sz closed
  have all : Even (∑ v, degreeIn G F v) := by
    simp only [degree_sum]
    rw [sum_comm]
    apply Finset.even_sum
    intro e _
    by_cases he : e ∈ F
    · simpa [he] using hand G loop e (fs he)
    simp [he]
  have sub := subset_univ S
  rw [← sum_sdiff sub, Nat.even_add] at all
  apply all.mp
  apply low
  · rw [card_sdiff_of_subset sub, card_univ, Fintype.card_fin]
    omega
  intro e he
  have even := hand G loop e (us he)
  rw [← sum_sdiff sub, Nat.even_add] at even
  exact even.mpr (closed e he)

/-- Parity of the last layer follows by counting the incidences twice. -/
lemma fifth {n m : ℕ} (G : Graph (Fin n) (Fin m)) (C : Fin 5 → Set (Fin m))
    (twice : ∀ e ∈ G.edgeSet, {i | e ∈ C i}.ncard = 2) (v : Fin n)
    (a : Even (degreeIn G (C 0) v)) (b : Even (degreeIn G (C 1) v))
    (c : Even (degreeIn G (C 2) v)) (d : Even (degreeIn G (C 3) v)) :
    Even (degreeIn G (C 4) v) := by
  have total : Even (∑ i, degreeIn G (C i) v) := by
    simp only [degree_sum]
    rw [sum_comm]
    apply Finset.even_sum
    intro e _
    by_cases inc : G.Inc e v
    · have h := twice e inc.edge_mem
      rw [ncard_setOf_fin] at h
      simp only [inc, true_and]
      rw [h]
      decide
    simp [inc]
  rw [Fin.sum_univ_five, Nat.even_add] at total
  exact total.mp (((a.add b).add c).add d)

lemma fill_count (k : ℕ) (t : Prop) [Decidable t] (cap : k ≤ 2) (ht : t → k = 1) :
    k + (if k = 0 ∨ t then 1 else 0) +
        (if k = 0 ∨ k = 1 ∧ ¬t then 1 else 0) = 2 := by
  by_cases h : t
  · simp [h, ht h]
  interval_cases k <;> simp [h]

lemma extend_three {n m : ℕ} {r : ℕ} (G : Graph (Fin n) (Fin m)) (loop : ∀ e v, ¬ G.IsLoopAt e v)
    (h : ∃ A : Fin 3 → Set (Fin m),
      (∀ i, A i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Even (degreeIn G (A i) v)) ∧
      {v | v ∈ G.vertexSet ∧ degreeIn G (A 0) v = 0}.ncard < r ∧
      (∀ e ∈ G.edgeSet, {i | e ∈ A i}.ncard ≤ 2) ∧
      let F := {e ∈ G.edgeSet | {i | e ∈ A i}.ncard = 0}
      let U := {e ∈ G.edgeSet | {i | e ∈ A i}.ncard = 1}
      (∀ S : Finset (Fin n), S.Nonempty → 2 * S.card ≤ n →
        (∀ e ∈ U, Even (∑ v ∈ S, if G.Inc e v then (1 : ℕ) else 0)) →
        (∀ R : Finset (Fin n), R ⊂ S → R.Nonempty →
          ∃ e ∈ U, ¬ Even (∑ v ∈ R, if G.Inc e v then (1 : ℕ) else 0)) →
        Even (∑ v ∈ S, degreeIn G F v))) :
    ∃ C : Fin 5 → Set (Fin m),
      (∀ i, C i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Even (degreeIn G (C i) v)) ∧
      (∀ e ∈ G.edgeSet, {i : Fin 5 | e ∈ C i}.ncard = 2) ∧
      {v : Fin n | v ∈ G.vertexSet ∧ degreeIn G (C 0) v = 0}.ncard < r := by
  obtain ⟨A, sub, ev, bound, cap, cut⟩ := h
  let F := {e ∈ G.edgeSet | {i | e ∈ A i}.ncard = 0}
  let U := {e ∈ G.edgeSet | {i | e ∈ A i}.ncard = 1}
  have fs : F ⊆ G.edgeSet := fun _ he => he.1
  have us : U ⊆ G.edgeSet := fun _ he => he.1
  have dis : ∀ e ∈ F, e ∉ U := fun _ a b => Nat.zero_ne_one (a.2.symm.trans b.2)
  obtain ⟨T, ts, et⟩ := (completion G F U dis).mp (small_cuts G loop F U fs us cut)
  let C : Fin 5 → Set (Fin m) := ![A 0, A 1, A 2, F ∪ T, F ∪ (U \ T)]
  have twice (e : Fin m) (he : e ∈ G.edgeSet) : {i | e ∈ C i}.ncard = 2 := by
    have c := cap e he
    have ht : e ∈ T → {i | e ∈ A i}.ncard = 1 := fun h => (ts h).2
    rw [ncard_setOf_fin, Fin.sum_univ_five]
    rw [show C 0 = A 0 from rfl, show C 1 = A 1 from rfl, show C 2 = A 2 from rfl,
      show C 3 = F ∪ T from rfl, show C 4 = F ∪ (U \ T) from rfl]
    simp only [Set.mem_union, Set.mem_sdiff, F, U, Set.mem_ofPred_eq, he, true_and]
    simp only [ncard_setOf_fin, Fin.sum_univ_three] at c ht ⊢
    exact fill_count _ (e ∈ T) c ht
  refine ⟨C, ?_, ?_, twice, bound⟩
  · intro i
    fin_cases i
    · exact sub 0
    · exact sub 1
    · exact sub 2
    · exact Set.union_subset fs (ts.trans us)
    · exact Set.union_subset fs (Set.sdiff_subset.trans us)
  intro i v hv
  fin_cases i
  · exact ev 0 v hv
  · exact ev 1 v hv
  · exact ev 2 v hv
  · exact et v
  · exact fifth G C twice v (ev 0 v hv) (ev 1 v hv) (ev 2 v hv) (et v)

/-- An optimal first layer beats each competitor separately on every region
whose boundary avoids their symmetric difference. Swap just in that region. -/
lemma regional {n m : ℕ} (G : Graph (Fin n) (Fin m))
    (C : Fin 5 → Set (Fin m)) (hc : (∀ i, C i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Even (degreeIn G (C i) v)) ∧
      (∀ e ∈ G.edgeSet, {i : Fin 5 | e ∈ C i}.ncard = 2))
    (best : ∀ D : Fin 5 → Set (Fin m), (∀ i, D i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Even (degreeIn G (D i) v)) ∧
      (∀ e ∈ G.edgeSet, {i : Fin 5 | e ∈ D i}.ncard = 2) →
      {v | v ∈ G.vertexSet ∧ degreeIn G (C 0) v = 0}.ncard ≤
      {v | v ∈ G.vertexSet ∧ degreeIn G (D 0) v = 0}.ncard) :
    (∀ (j : Fin 5) (S : Set (Fin n)),
      (∀ e x y, G.Inc e x → G.Inc e y → x ∈ S → y ∉ S → (e ∈ C 0 ↔ e ∈ C j)) →
      ({v | v ∈ G.vertexSet ∧ degreeIn G (C 0) v = 0} ∩ S).ncard ≤
      ({v | v ∈ G.vertexSet ∧ degreeIn G (C j) v = 0} ∩ S).ncard) := by
  intro j S cut
  let touch (e : Fin m) := ∃ x ∈ S, G.Inc e x
  let p := Equiv.swap (0 : Fin 5) j
  let D (i : Fin 5) := {e | if touch e then e ∈ C (p i) else e ∈ C i}
  have deg (i : Fin 5) (v : Fin n) :
      degreeIn G (D i) v = degreeIn G (C (if v ∈ S then p i else i)) v := by
    unfold degreeIn
    congr 1
    ext e
    simp only [Set.mem_inter_iff, Graph.mem_incidenceSet, D, Set.mem_ofPred_eq]
    apply and_congr_right
    intro inc
    by_cases hv : v ∈ S
    · have ht : touch e := ⟨v, hv, inc⟩
      simp [ht, hv]
    rw [if_neg hv]
    by_cases ht : touch e
    · rw [if_pos ht]
      obtain ⟨x, hx, ix⟩ := ht
      have same := cut e x v ix inc hx hv
      by_cases zero : i = 0
      · simpa [p, zero] using same.symm
      by_cases other : i = j
      · simpa [p, other] using same
      simp [p, Equiv.swap_apply_def, zero, other]
    rw [if_neg ht]
  have le := best D (by
    refine ⟨?_, ?_, ?_⟩
    · intro i e he
      change (if touch e then e ∈ C (p i) else e ∈ C i) at he
      split at he <;> exact hc.1 _ he
    · intro i v hv
      rw [deg]
      exact hc.2.1 _ v hv
    · intro e he
      have h := hc.2.2 e he
      rw [ncard_setOf_fin] at h ⊢
      by_cases ht : touch e
      · simp only [D, Set.mem_ofPred_eq, if_pos ht]
        exact (Equiv.sum_comp p (fun i => if e ∈ C i then (1 : ℕ) else 0)).trans h
      simpa only [D, Set.mem_ofPred_eq, if_neg ht] using h)
  let miss (E : Set (Fin m)) := {v | v ∈ G.vertexSet ∧ degreeIn G E v = 0}
  have inside : miss (D 0) ∩ S = miss (C j) ∩ S := by
    ext v
    by_cases hv : v ∈ S <;> simp [miss, deg, p, hv]
  have outside : miss (D 0) \ S = miss (C 0) \ S := by
    ext v
    by_cases hv : v ∈ S <;> simp [miss, deg, p, hv]
  change (miss (C 0)).ncard ≤ (miss (D 0)).ncard at le
  rw [← Set.ncard_inter_add_ncard_sdiff_eq_ncard (miss (C 0)) S,
      ← Set.ncard_inter_add_ncard_sdiff_eq_ncard (miss (D 0)) S, inside, outside] at le
  exact Nat.le_of_add_le_add_right le

/-- Case without a cut of size two. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)),
    (∀ (e : Fin m) (v : Fin n), ¬ G.IsLoopAt e v) →
    (∀ v ∈ G.vertexSet, (G.incidenceSet v).ncard = 3) →
    Bridgeless G →
    (∀ S : Set (Fin n), S ⊆ G.vertexSet → S.Nonempty →
      (∀ e x y, G.IsLink e x y → x ∈ S → y ∈ S) → S = G.vertexSet) →
    (¬ ∃ c : Fin m → Fin 3, ∀ v ∈ G.vertexSet, Set.InjOn c (G.incidenceSet v)) →
    ∀ C : Fin 5 → Set (Fin m),
    ((∀ i, C i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Even (degreeIn G (C i) v)) ∧
      (∀ e ∈ G.edgeSet, {i : Fin 5 | e ∈ C i}.ncard = 2)) →
    (∀ (j : Fin 5) (S : Set (Fin n)),
      (∀ e x y, G.Inc e x → G.Inc e y → x ∈ S → y ∉ S → (e ∈ C 0 ↔ e ∈ C j)) →
      ({v | v ∈ G.vertexSet ∧ degreeIn G (C 0) v = 0} ∩ S).ncard ≤
      ({v | v ∈ G.vertexSet ∧ degreeIn G (C j) v = 0} ∩ S).ncard) →
    G.vertexSet.ncard < 10 * {v | v ∈ G.vertexSet ∧ degreeIn G (C 0) v = 0}.ncard →
    (¬ ∃ S : Set (Fin n),
      {e : Fin m | ∃ x ∈ S, ∃ y ∉ S, G.IsLink e x y}.ncard = 2) →
    ∃ A : Fin 3 → Set (Fin m),
      (∀ i, A i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Even (degreeIn G (A i) v)) ∧
      {v | v ∈ G.vertexSet ∧ degreeIn G (A 0) v = 0}.ncard <
        {v | v ∈ G.vertexSet ∧ degreeIn G (C 0) v = 0}.ncard ∧
      (∀ e ∈ G.edgeSet, {i | e ∈ A i}.ncard ≤ 2) ∧
      let F := {e ∈ G.edgeSet | {i | e ∈ A i}.ncard = 0}
      let U := {e ∈ G.edgeSet | {i | e ∈ A i}.ncard = 1}
      (∀ S : Finset (Fin n), S.Nonempty → 2 * S.card ≤ n →
        (∀ e ∈ U, Even (∑ v ∈ S, if G.Inc e v then (1 : ℕ) else 0)) →
        (∀ R : Finset (Fin n), R ⊂ S → R.Nonempty →
          ∃ e ∈ U, ¬ Even (∑ v ∈ R, if G.Inc e v then (1 : ℕ) else 0)) →
        Even (∑ v ∈ S, degreeIn G F v))

/-- Case with a cut of size two. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)),
    (∀ (e : Fin m) (v : Fin n), ¬ G.IsLoopAt e v) →
    (∀ v ∈ G.vertexSet, (G.incidenceSet v).ncard = 3) →
    Bridgeless G →
    (∀ S : Set (Fin n), S ⊆ G.vertexSet → S.Nonempty →
      (∀ e x y, G.IsLink e x y → x ∈ S → y ∈ S) → S = G.vertexSet) →
    (¬ ∃ c : Fin m → Fin 3, ∀ v ∈ G.vertexSet, Set.InjOn c (G.incidenceSet v)) →
    ∀ C : Fin 5 → Set (Fin m),
    ((∀ i, C i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Even (degreeIn G (C i) v)) ∧
      (∀ e ∈ G.edgeSet, {i : Fin 5 | e ∈ C i}.ncard = 2)) →
    (∀ (j : Fin 5) (S : Set (Fin n)),
      (∀ e x y, G.Inc e x → G.Inc e y → x ∈ S → y ∉ S → (e ∈ C 0 ↔ e ∈ C j)) →
      ({v | v ∈ G.vertexSet ∧ degreeIn G (C 0) v = 0} ∩ S).ncard ≤
      ({v | v ∈ G.vertexSet ∧ degreeIn G (C j) v = 0} ∩ S).ncard) →
    G.vertexSet.ncard < 10 * {v | v ∈ G.vertexSet ∧ degreeIn G (C 0) v = 0}.ncard →
    (∃ S : Set (Fin n),
      {e : Fin m | ∃ x ∈ S, ∃ y ∉ S, G.IsLink e x y}.ncard = 2) →
    ∃ A : Fin 3 → Set (Fin m),
      (∀ i, A i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Even (degreeIn G (A i) v)) ∧
      {v | v ∈ G.vertexSet ∧ degreeIn G (A 0) v = 0}.ncard <
        {v | v ∈ G.vertexSet ∧ degreeIn G (C 0) v = 0}.ncard ∧
      (∀ e ∈ G.edgeSet, {i | e ∈ A i}.ncard ≤ 2) ∧
      let F := {e ∈ G.edgeSet | {i | e ∈ A i}.ncard = 0}
      let U := {e ∈ G.edgeSet | {i | e ∈ A i}.ncard = 1}
      (∀ S : Finset (Fin n), S.Nonempty → 2 * S.card ≤ n →
        (∀ e ∈ U, Even (∑ v ∈ S, if G.Inc e v then (1 : ℕ) else 0)) →
        (∀ R : Finset (Fin n), R ⊂ S → R.Nonempty →
          ∃ e ∈ U, ¬ Even (∑ v ∈ R, if G.Inc e v then (1 : ℕ) else 0)) →
        Even (∑ v ∈ S, degreeIn G F v))

theorem main : H1 → H2 → OMA.R_arxiv_2504_19201_R1.H2 := by
  intro h₁ h₂ n m G loop cubic bridge connected hard cover
  let good (C : Fin 5 → Set (Fin m)) := (∀ i, C i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Even (degreeIn G (C i) v)) ∧
      (∀ e ∈ G.edgeSet, {i : Fin 5 | e ∈ C i}.ncard = 2)
  let cost (C : Fin 5 → Set (Fin m)) :=
    {v | v ∈ G.vertexSet ∧ degreeIn G (C 0) v = 0}.ncard
  have ex : ∃ t : ℕ, ∃ C, good C ∧ cost C = t := by
    obtain ⟨C, h⟩ := cover
    exact ⟨cost C, C, h, rfl⟩
  obtain ⟨C, hc, eq⟩ := Nat.find_spec ex
  have best (D) (hd : good D) : cost C ≤ cost D :=
    eq.trans_le (Nat.find_min' ex ⟨D, hd, rfl⟩)
  refine ⟨C, hc.1, hc.2.1, hc.2.2, ?_⟩
  by_contra! bad
  have opt := regional G C hc best
  have step : ∃ A : Fin 3 → Set (Fin m),
      (∀ i, A i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Even (degreeIn G (A i) v)) ∧
      {v | v ∈ G.vertexSet ∧ degreeIn G (A 0) v = 0}.ncard <
        {v | v ∈ G.vertexSet ∧ degreeIn G (C 0) v = 0}.ncard ∧
      (∀ e ∈ G.edgeSet, {i | e ∈ A i}.ncard ≤ 2) ∧
      let F := {e ∈ G.edgeSet | {i | e ∈ A i}.ncard = 0}
      let U := {e ∈ G.edgeSet | {i | e ∈ A i}.ncard = 1}
      (∀ S : Finset (Fin n), S.Nonempty → 2 * S.card ≤ n →
        (∀ e ∈ U, Even (∑ v ∈ S, if G.Inc e v then (1 : ℕ) else 0)) →
        (∀ R : Finset (Fin n), R ⊂ S → R.Nonempty →
          ∃ e ∈ U, ¬ Even (∑ v ∈ R, if G.Inc e v then (1 : ℕ) else 0)) →
        Even (∑ v ∈ S, degreeIn G F v)) := by
    by_cases h : ∃ S : Set (Fin n),
        {e : Fin m | ∃ x ∈ S, ∃ y ∉ S, G.IsLink e x y}.ncard = 2
    · exact h₂ n m G loop cubic bridge connected hard C hc opt bad h
    · exact h₁ n m G loop cubic bridge connected hard C hc opt bad h
  obtain ⟨D, ds, de, dc, lt⟩ := extend_three G loop step
  exact (best D ⟨ds, de, dc⟩).not_gt lt

end OMA.R_arxiv_2504_19201_R1_H2_R2
