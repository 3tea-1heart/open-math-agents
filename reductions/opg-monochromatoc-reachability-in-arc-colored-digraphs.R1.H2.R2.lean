import OMAReductions.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R1

-- Reduction opg-monochromatoc-reachability-in-arc-colored-digraphs.R1.H2.R2 of step opg-monochromatoc-reachability-in-arc-colored-digraphs.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R1_H2_R2

open OMA.S_opg_monochromatoc_reachability_in_arc_colored_digraphs

/-
Use the reflexive transitive closure in each color, ordering mutually
reachable vertices by a common tie breaker. Write E for the union of
the resulting orders. A vertex hits a set if some E-successor belongs
to it. All restrictions in this argument keep the orders fixed.

The height of a set is the largest cardinality of a chain in any one
order. L d U says U is a chain in order d. C A bounds the height of A
by r. A private witness for a point a of U hits exactly a in U.

The two remaining questions concern local sets A. They ask to prevent
one specific kind of chain from exceeding r. Such a chain runs first
through U inside A, then through W outside the vertices hitting A.
Every point of W must have a private witness also outside the vertices
hitting A. There is no requirement that every vertex hit A.

For three orders the theorem of Sands, Sauer and Woodrow gives a
projected bound of one. For each additional order b is the
bound for the preceding number of orders. Both questions only concern
strongly connected systems with the stated private chains and a common
point surrounded on both sides in every order.

The free parameter m measures how many members on each side of that
point we can demand. An order omitted from one class of vertices can
add at most b to the height in every other order. With k classes we
therefore reserve (k-1)*b places and leave another 2*m for finding the
common point. The final b^k bound comes from tuples of chain ranks.
-/

/-- The local question for three orders. The chain through the common point
in each order is an antichain in both other orders. -/
def H1 : Prop :=
  ∃ m : ℕ, 0 < m ∧
    let r := 2*m + 2
    ∀ (V : Type) [Fintype V] (R : Fin 3 → V → V → Prop),
      (∀ d x, R d x x) →
      (∀ d x y z, R d x y → R d y z → R d x z) →
      (∀ d x y, R d x y → R d y x → x = y) →
      ∀ S : Finset V, S.Nonempty →
      let E := fun x y => ∃ d, R d x y
      let L := fun d (U : Finset V) =>
        ∀ x ∈ U, ∀ y ∈ U, x ≠ y → R d x y ∨ R d y x
      let C := fun A : Finset V => ∀ d, ∀ U ⊆ A, L d U → U.card ≤ r
      (∀ u ∈ S, ∀ v ∈ S,
        Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ E x y ∧ ¬ E y x) u v) →
      (∀ x ∈ S,
        (∀ y ∈ S, y ≠ x → ∃ z ∈ S, E y z ∧ ¬ E x z) ∧
        ∃ d, ∃ U ⊆ S, U.card = r ∧ L d U ∧
          ∀ a ∈ U, R d a x ∧ ¬ E x a ∧
            ∃ p ∈ S, ¬ E p x ∧ E p a ∧ ∀ t ∈ U, E p t → t = a) →
      (∀ d, ∀ T ⊆ S, ∃ B ⊆ T,
        (∀ v ∈ T, ∃ a ∈ B, ∃ j, j ≠ d ∧ R j v a) ∧
        ∀ j, j ≠ d → ∀ U ⊆ B, L j U → U.card ≤ 1) →
      (∃ x ∈ S, ∀ d, ∃ U ⊆ S, x ∈ U ∧ L d U ∧
        (∃ F ⊆ U, m ≤ F.card ∧ ∀ y ∈ F, y ≠ x ∧ R d y x) ∧
        (∃ H ⊆ U, m ≤ H.card ∧ ∀ y ∈ H, y ≠ x ∧ R d x y) ∧
        (∀ j, j ≠ d → ∀ F ⊆ U, L j F → F.card ≤ 1) ∧
        ∀ a ∈ U, ∃ p ∈ S, E p a ∧ ∀ t ∈ U, E p t → t = a) →
      ∃ A ⊆ S, A.Nonempty ∧ C A ∧
        ∀ d, ∀ U ⊆ A, ∀ W ⊆ S, U.Nonempty → W.Nonempty →
          L d U → L d W → (∀ a ∈ U, ∀ b ∈ W, R d a b) →
          (∀ b ∈ W, (∀ a ∈ A, ¬ E b a) ∧
            ∃ p ∈ S, (∀ a ∈ A, ¬ E p a) ∧ E p b ∧ ∀ t ∈ W, E p t → t = b) →
          U.card + W.card ≤ r

/-- The one-order extension question. Deleting any index allows height b on
every subset. The central chains have height at most b in other orders. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ b : ℕ, 0 < b →
    ∃ m : ℕ, b ≤ m ∧
    let r := 2*m + (k-1)*b
    ∀ (V : Type) [Fintype V] (R : Fin k → V → V → Prop),
      (∀ d x, R d x x) →
      (∀ d x y z, R d x y → R d y z → R d x z) →
      (∀ d x y, R d x y → R d y x → x = y) →
      ∀ S : Finset V, S.Nonempty →
      let E := fun x y => ∃ d, R d x y
      let L := fun d (U : Finset V) =>
        ∀ x ∈ U, ∀ y ∈ U, x ≠ y → R d x y ∨ R d y x
      let C := fun A : Finset V => ∀ d, ∀ U ⊆ A, L d U → U.card ≤ r
      (∀ u ∈ S, ∀ v ∈ S,
        Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ E x y ∧ ¬ E y x) u v) →
      (∀ x ∈ S,
        (∀ y ∈ S, y ≠ x → ∃ z ∈ S, E y z ∧ ¬ E x z) ∧
        ∃ d, ∃ U ⊆ S, U.card = r ∧ L d U ∧
          ∀ a ∈ U, R d a x ∧ ¬ E x a ∧
            ∃ p ∈ S, ¬ E p x ∧ E p a ∧ ∀ t ∈ U, E p t → t = a) →
      (∀ d, ∀ T ⊆ S, ∃ B ⊆ T,
        (∀ v ∈ T, ∃ a ∈ B, ∃ j, j ≠ d ∧ R j v a) ∧
        ∀ j, j ≠ d → ∀ U ⊆ B, L j U → U.card ≤ b) →
      (∃ x ∈ S, ∀ d, ∃ U ⊆ S, x ∈ U ∧ L d U ∧
        (∃ F ⊆ U, m ≤ F.card ∧ ∀ y ∈ F, y ≠ x ∧ R d y x) ∧
        (∃ H ⊆ U, m ≤ H.card ∧ ∀ y ∈ H, y ≠ x ∧ R d x y) ∧
        (∀ j, j ≠ d → ∀ F ⊆ U, L j F → F.card ≤ b) ∧
        ∀ a ∈ U, ∃ p ∈ S, E p a ∧ ∀ t ∈ U, E p t → t = a) →
      ∃ A ⊆ S, A.Nonempty ∧ C A ∧
        ∀ d, ∀ U ⊆ A, ∀ W ⊆ S, U.Nonempty → W.Nonempty →
          L d U → L d W → (∀ a ∈ U, ∀ b ∈ W, R d a b) →
          (∀ b ∈ W, (∀ a ∈ A, ¬ E b a) ∧
            ∃ p ∈ S, (∀ a ∈ A, ¬ E p a) ∧ E p b ∧ ∀ t ∈ W, E p t → t = b) →
          U.card + W.card ≤ r

/-- Start with the B-maximal points. Whenever two are R-comparable, remove
the lower one from the original set and recurse. The surviving maximum
can only be covered by itself or by an R-successor, which covers the
removed point by transitivity. -/
lemma pair_kernel {V : Type} (B R : V → V → Prop)
    (br : ∀ x, B x x) (bt : ∀ x y z, B x y → B y z → B x z)
    (ba : ∀ x y, B x y → B y x → x = y)
    (rt : ∀ x y z, R x y → R y z → R x z) (S : Finset V) :
    ∃ A ⊆ S, (∀ v ∈ S, ∃ a ∈ A, B v a ∨ R v a) ∧
      ∀ a ∈ A, ∀ b ∈ A, B a b ∨ R a b → a = b := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let M := S.filter (fun x => ∀ y ∈ S, B x y → x = y)
    have sub : M ⊆ S := Finset.filter_subset _ _
    by_cases e : ∃ x ∈ M, ∃ y ∈ M, R x y ∧ x ≠ y
    · obtain ⟨x,hx,y,hy,rxy,ne⟩ := e
      obtain ⟨A,sa,hit,stable⟩ := ih (S.erase x) (Finset.erase_ssubset (sub hx))
      have sa' := sa.trans (Finset.erase_subset x S)
      refine ⟨A,sa',?_,stable⟩
      intro v hv
      by_cases h : v = x
      · subst v
        obtain ⟨a,ha,rel⟩ := hit y (Finset.mem_erase.mpr ⟨ne.symm,sub hy⟩)
        refine ⟨a,ha,.inr ?_⟩
        rcases rel with byA | ryA
        · exact ((Finset.mem_filter.mp hy).2 a (sa' ha) byA) ▸ rxy
        exact rt _ _ _ rxy ryA
      exact hit v (Finset.mem_erase.mpr ⟨h,hv⟩)
    refine ⟨M,sub,?_,?_⟩
    · intro v hv
      let P := fun z => S.filter (fun a => B a z)
      let D := S.filter (fun y => B v y)
      obtain ⟨a,ha,maximal⟩ := Finset.exists_max_image D (fun z => (P z).card)
        ⟨v,Finset.mem_filter.mpr ⟨hv,br v⟩⟩
      obtain ⟨hsa,bva⟩ := Finset.mem_filter.mp ha
      refine ⟨a,Finset.mem_filter.mpr ⟨hsa,?_⟩,.inl bva⟩
      intro b hb ab
      by_contra h
      have le := maximal b (Finset.mem_filter.mpr ⟨hb,bt _ _ _ bva ab⟩)
      apply le.not_gt
      apply Finset.card_lt_card
      refine ⟨?_,fun t => h (ba _ _ ab
        (Finset.mem_filter.mp (t (Finset.mem_filter.mpr ⟨hb,br b⟩))).2)⟩
      intro z hz
      obtain ⟨zs,za⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨zs,bt _ _ _ za ab⟩
    intro a ha b hb rel
    rcases rel with ab | ab
    · exact (Finset.mem_filter.mp ha).2 _ (sub hb) ab
    exact Classical.byContradiction (fun h => e ⟨a,ha,b,hb,ab,h⟩)

/-- A common antichain has height at most one. -/
lemma two_height :
    ∀ (V : Type) [Fintype V] (R : Fin 2 → V → V → Prop),
      (∀ d x, R d x x) →
      (∀ d x y z, R d x y → R d y z → R d x z) →
      (∀ d x y, R d x y → R d y x → x = y) →
      ∀ S : Finset V, ∃ A ⊆ S,
        (∀ v ∈ S, ∃ a ∈ A, ∃ d, R d v a) ∧
        ∀ d, ∀ U ⊆ A,
          (∀ x ∈ U, ∀ y ∈ U, x ≠ y → R d x y ∨ R d y x) → U.card ≤ 1 := by
  intro V _ R rr rt ra S
  obtain ⟨A,sa,hit,stable⟩ := pair_kernel (R 0) (R 1) (rr _) (rt _) (ra _) (rt _) S
  refine ⟨A,sa,?_,?_⟩
  · intro v hv
    obtain ⟨a,ha,h⟩ := hit v hv
    exact ⟨a,ha,h.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)⟩
  intro d U su ch
  have eq (x) (hx : x ∈ U) (y) (hy : y ∈ U) (e : R d x y) : x = y := by
    apply stable x (su hx) y (su hy)
    fin_cases d
    · exact .inl e
    exact .inr e
  refine Finset.card_le_one.mpr ?_
  intro x hx y hy
  by_contra h
  rcases ch x hx y hy h with e | e
  · exact h (eq x hx y hy e)
  exact h (eq y hy x hx e).symm

/-- Deleting x leaves a solution, and x must miss all its targets. -/
lemma deletion_cover {V : Type} [DecidableEq V] (R : V → V → Prop)
    (C : Finset V → Prop)
    (S : Finset V) (bad : ¬ ∃ A ⊆ S, C A ∧ ∀ v ∈ S, ∃ a ∈ A, R v a)
    (small : ∀ T ⊆ S, T.card < S.card → ∃ A ⊆ T, C A ∧ ∀ v ∈ T, ∃ a ∈ A, R v a)
    (x : V) (hx : x ∈ S) :
    ∃ B ⊆ S, C B ∧ (∀ a ∈ B, ¬ R x a) ∧
      ∀ v ∈ S, v ≠ x → ∃ a ∈ B, R v a := by
  obtain ⟨B,hb,hcB,hit⟩ := small (S.erase x) (Finset.erase_subset _ _)
    (Finset.card_erase_lt_of_mem hx)
  have sub := hb.trans (Finset.erase_subset x S)
  have rest (v) (hv : v ∈ S) (hne : v ≠ x) := hit v (Finset.mem_erase.mpr ⟨hne,hv⟩)
  refine ⟨B,sub,hcB,?_,rest⟩
  intro a ha hxa
  apply bad
  refine ⟨B,sub,hcB,?_⟩
  intro v hv
  by_cases e : v = x
  · exact ⟨a,ha,by rwa [e]⟩
  exact rest v hv e

/-- Minimize the target set for the vertices satisfying P. Deleting any one
remaining target exposes a private witness for that target. -/
lemma irredundant {V : Type} [DecidableEq V] (R : V → V → Prop) (P : V → Prop)
    (S B : Finset V) (hit : ∀ v ∈ S, P v → ∃ a ∈ B, R v a) :
    ∃ A ⊆ B, (∀ v ∈ S, P v → ∃ a ∈ A, R v a) ∧
      ∀ a ∈ A, ∃ v ∈ S, P v ∧ R v a ∧ ∀ b ∈ A, R v b → b = a := by
  classical
  let W := fun A : Finset V => ∀ v ∈ S, P v → ∃ a ∈ A, R v a
  let F := B.powerset.filter W
  have hF : B ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),hit⟩
  obtain ⟨A,hA,least⟩ := Finset.exists_min_image F Finset.card ⟨B,hF⟩
  obtain ⟨sub,h⟩ := Finset.mem_filter.mp hA
  refine ⟨A, Finset.mem_powerset.mp sub, h, ?_⟩
  intro a ha
  have lost : ¬ ∀ v ∈ S, P v → ∃ b ∈ A.erase a, R v b := by
    intro hh
    apply (Finset.card_erase_lt_of_mem ha).not_ge
    exact least (A.erase a) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      ((Finset.erase_subset a A).trans (Finset.mem_powerset.mp sub)),hh⟩)
  push Not at lost
  obtain ⟨v,hv,hx,none⟩ := lost
  have unique (b) (hb : b ∈ A) (hr : R v b) : b = a := by
    by_contra hne
    exact none b (Finset.mem_erase.mpr ⟨hne,hb⟩) hr
  obtain ⟨b,hb,hr⟩ := h v hv hx
  exact ⟨v,hv,hx,unique b hb hr ▸ hr,unique⟩

/-- Thin the deletion solution to cover just the vertices missing x. Putting
x back forces a full chain of predecessors. Every private witness supplied
by the thinning misses x. -/
lemma in_chain {V : Type} {k r : ℕ} (R : Fin k → V → V → Prop)
    (E : V → V → Prop) (he : ∀ x y, E x y ↔ ∃ c, R c x y)
    (C : Finset V → Prop)
    (hc : ∀ A, C A ↔ ∀ d, ∀ U ⊆ A, (∀ a ∈ U, ∀ b ∈ U, a ≠ b → R d a b ∨ R d b a) → U.card ≤ r)
    (S : Finset V)
    (bad : ¬ ∃ A ⊆ S, C A ∧ ∀ v ∈ S, ∃ a ∈ A, E v a)
    (small : ∀ T ⊆ S, T.card < S.card → ∃ A ⊆ T, C A ∧ ∀ v ∈ T, ∃ a ∈ A, E v a)
    (refl : ∀ v, E v v) (x : V) (hx : x ∈ S) :
    (∀ y ∈ S, y ≠ x → ∃ z ∈ S, E y z ∧ ¬ E x z) ∧
    ∃ (d : Fin k) (U : Finset V), U ⊆ S ∧ U.card = r ∧
      (∀ a ∈ U, ∀ b ∈ U, a ≠ b → R d a b ∨ R d b a) ∧
      ∀ a ∈ U, R d a x ∧ ¬ E x a ∧
        ∃ p ∈ S, ¬ E p x ∧ E p a ∧ ∀ b ∈ U, E p b → b = a := by
  classical
  obtain ⟨B,hB,hcB,avoid,hit⟩ := deletion_cover E C S bad small x hx
  refine ⟨?_,?_⟩
  · intro y hy ne
    obtain ⟨z,hz,ey⟩ := hit y hy ne
    exact ⟨z,hB hz,ey,avoid z hz⟩
  have hit' (v) (hv : v ∈ S) (h : ¬ E v x) : ∃ b ∈ B, E v b :=
    hit v hv (fun e => h (by rw [e]; exact refl _))
  obtain ⟨A,sub,cover,priv⟩ := irredundant E (fun v => ¬ E v x) S B hit'
  have fail : ¬ C (insert x A) := by
    intro h
    apply bad
    refine ⟨insert x A, Finset.insert_subset hx (sub.trans hB),h,?_⟩
    intro v hv
    by_cases e : E v x
    · exact ⟨x,Finset.mem_insert_self _ _,e⟩
    obtain ⟨a,ha,ea⟩ := cover v hv e
    exact ⟨a, Finset.mem_insert_of_mem ha,ea⟩
  rw [hc] at fail
  push Not at fail
  obtain ⟨d,L,hl,comp,lt⟩ := fail
  have hxl : x ∈ L := by
    by_contra h
    exact lt.not_ge ((hc B).mp hcB d L (fun a ha =>
      sub ((Finset.mem_insert.mp (hl ha)).resolve_left (fun e => h (e ▸ ha)))) comp)
  have sl : L.erase x ⊆ A := by
    intro a ha
    exact (Finset.mem_insert.mp (hl (Finset.mem_of_mem_erase ha))).resolve_left
      (Finset.ne_of_mem_erase ha)
  have ch (a) (ha : a ∈ L.erase x) (b) (hb : b ∈ L.erase x) :=
    comp a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
  refine ⟨d,L.erase x,sl.trans (sub.trans hB),?_,ch,?_⟩
  · have le := (hc B).mp hcB d _ (sl.trans sub) ch
    rw [Finset.card_erase_of_mem hxl] at le ⊢
    omega
  intro a ha
  have out := avoid a (sub (sl ha))
  obtain ⟨p,hp,px,pa,unique⟩ := priv a (sl ha)
  exact ⟨(comp a (Finset.mem_of_mem_erase ha) x hxl (Finset.ne_of_mem_erase ha)).resolve_right
    (fun e => out ((he _ _).mpr ⟨d,e⟩)), out, p,hp,px,pa,fun b hb => unique _ (sl hb)⟩

/-- Solve and thin the set T of vertices missing A. A chain too large in
the combined solution must meet both parts. Since no point of T hits A,
the whole A part of the chain precedes the whole T part. -/
lemma out_chain {V : Type} {k r : ℕ} (R : Fin k → V → V → Prop)
    (E : V → V → Prop) (he : ∀ x y, E x y ↔ ∃ c, R c x y)
    (C : Finset V → Prop)
    (hc : ∀ A, C A ↔ ∀ d, ∀ U ⊆ A, (∀ a ∈ U, ∀ b ∈ U, a ≠ b → R d a b ∨ R d b a) → U.card ≤ r)
    (S : Finset V)
    (bad : ¬ ∃ A ⊆ S, C A ∧ ∀ v ∈ S, ∃ a ∈ A, E v a)
    (small : ∀ T ⊆ S, T.card < S.card → ∃ A ⊆ T, C A ∧ ∀ v ∈ T, ∃ a ∈ A, E v a)
    (refl : ∀ v, E v v) (A : Finset V) (ha : A ⊆ S) (hne : A.Nonempty) (hA : C A) :
    ∃ (d : Fin k) (U W : Finset V), U ⊆ A ∧ W ⊆ S ∧ U.Nonempty ∧ W.Nonempty ∧
      r < U.card + W.card ∧
      (∀ a ∈ U, ∀ b ∈ U, a ≠ b → R d a b ∨ R d b a) ∧
      (∀ a ∈ W, ∀ b ∈ W, a ≠ b → R d a b ∨ R d b a) ∧
      (∀ a ∈ U, ∀ b ∈ W, R d a b) ∧
      ∀ b ∈ W, (∀ a ∈ A, ¬ E b a) ∧
        ∃ p ∈ S, (∀ a ∈ A, ¬ E p a) ∧ E p b ∧ ∀ t ∈ W, E p t → t = b := by
  classical
  let T := S.filter (fun v => ∀ a ∈ A, ¬ E v a)
  have sub : T ⊆ S := Finset.filter_subset _ _
  obtain ⟨x,hx⟩ := hne
  have lt : T.card < S.card := Finset.card_lt_card
    ⟨sub, fun k => (Finset.mem_filter.mp (k (ha hx))).2 _ hx (refl x)⟩
  obtain ⟨D,hd,hD,hit⟩ := small T sub lt
  obtain ⟨B,bs,cover,priv⟩ := irredundant E (fun v => ¬ E v x) T D (fun v hv _ => hit v hv)
  have outside (v) (hv : v ∈ T) := (Finset.mem_filter.mp hv).2
  have fail : ¬ C (A ∪ B) := by
    intro h
    apply bad
    refine ⟨A ∪ B,Finset.union_subset ha (bs.trans (hd.trans sub)),h,?_⟩
    intro v hv
    by_cases hA : ∃ a ∈ A, E v a
    · obtain ⟨a,ha',e⟩ := hA
      exact ⟨a,Finset.mem_union_left _ ha',e⟩
    have vt : v ∈ T := Finset.mem_filter.mpr ⟨hv,fun a ha' e => hA ⟨a,ha',e⟩⟩
    obtain ⟨b,hb,e⟩ := cover v vt (outside v vt x hx)
    exact ⟨b,Finset.mem_union_right _ hb,e⟩
  rw [hc] at fail
  push Not at fail
  obtain ⟨d,L,hl,comp,big⟩ := fail
  have sw : L \ A ⊆ B := fun _ hb =>
    (Finset.mem_union.mp (hl (Finset.mem_sdiff.mp hb).1)).resolve_left (Finset.mem_sdiff.mp hb).2
  have smallU : L ∩ A ⊆ L := Finset.inter_subset_left
  have sa : L ∩ A ⊆ A := Finset.inter_subset_right
  have smallW : L \ A ⊆ L := Finset.sdiff_subset
  have chain {F : Finset V} (sf : F ⊆ L) (a) (ha' : a ∈ F) (b) (hb : b ∈ F) :=
    comp a (sf ha') b (sf hb)
  have le₁ := (hc A).mp hA d _ sa (chain smallU)
  have le₂ := (hc D).mp hD d _ (sw.trans bs) (chain smallW)
  have sum : (L \ A).card + (L ∩ A).card = L.card := Finset.card_sdiff_add_card_inter _ _
  refine ⟨d,L ∩ A,L \ A,sa,sw.trans (bs.trans (hd.trans sub)),Finset.card_pos.mp ?_,
    Finset.card_pos.mp ?_,?_,chain smallU,chain smallW,?_,?_⟩
  · omega
  · omega
  · omega
  · intro a ua b wb
    have e : a ≠ b := fun h => (Finset.mem_sdiff.mp wb).2 (h ▸ sa ua)
    exact (comp a (smallU ua) b (smallW wb) e).resolve_right
      (fun ba => outside b (hd (bs (sw wb))) a (sa ua) ((he _ _).mpr ⟨d,ba⟩))
  intro b wb
  obtain ⟨p,hp,_,pb,unique⟩ := priv b (sw wb)
  exact ⟨outside b (hd (bs (sw wb))),p,sub hp,outside p hp,pb,fun t wt => unique _ (sw wt)⟩

/-- Choose a bad set of minimum cardinality for a fixed union E and budget C. -/
lemma smallest {V : Type} (E : V → V → Prop) (C : Finset V → Prop) (empty : C ∅)
    (D : Finset V) (fail : ¬ ∃ A ⊆ D, C A ∧ ∀ v ∈ D, ∃ a ∈ A, E v a) :
    ∃ S ⊆ D, S.Nonempty ∧
      (¬ ∃ A ⊆ S, C A ∧ ∀ v ∈ S, ∃ a ∈ A, E v a) ∧
      ∀ T ⊆ S, T.card < S.card → ∃ A ⊆ T, C A ∧ ∀ v ∈ T, ∃ a ∈ A, E v a := by
  classical
  let W := fun U : Finset V => ¬ ∃ A ⊆ U, C A ∧ ∀ v ∈ U, ∃ a ∈ A, E v a
  let F := D.powerset.filter W
  have hd : D ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),fail⟩
  obtain ⟨S,hs,h⟩ := Finset.exists_min_image F Finset.card ⟨D,hd⟩
  obtain ⟨sub,bad⟩ := Finset.mem_filter.mp hs
  have ss := Finset.mem_powerset.mp sub
  refine ⟨S,ss,?_,bad,?_⟩
  · by_contra h
    exact bad ⟨∅,Finset.empty_subset _,empty,fun v hv => (h ⟨v,hv⟩).elim⟩
  intro T ht lt
  by_contra no
  exact lt.not_ge (h T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (ht.trans ss),no⟩))

/-- If the vertices reachable from u by steps without a return form a proper
subset, solve that subset. The outgoing chain then gives one more such step. -/
lemma strict_paths {V : Type} {k r : ℕ} (R : Fin k → V → V → Prop)
    (E : V → V → Prop) (he : ∀ x y, E x y ↔ ∃ c, R c x y)
    (C : Finset V → Prop)
    (hc : ∀ A, C A ↔ ∀ d, ∀ U ⊆ A, (∀ a ∈ U, ∀ b ∈ U, a ≠ b → R d a b ∨ R d b a) → U.card ≤ r)
    (S : Finset V)
    (bad : ¬ ∃ A ⊆ S, C A ∧ ∀ v ∈ S, ∃ a ∈ A, E v a)
    (small : ∀ T ⊆ S, T.card < S.card → ∃ A ⊆ T, C A ∧ ∀ v ∈ T, ∃ a ∈ A, E v a)
    (refl : ∀ v, E v v) (u : V) (hu : u ∈ S) (v : V) (hv : v ∈ S) :
    Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ E x y ∧ ¬ E y x) u v := by
  classical
  let F := fun x y => x ∈ S ∧ y ∈ S ∧ E x y ∧ ¬ E y x
  let T := S.filter (Relation.ReflTransGen F u)
  have sub : T ⊆ S := Finset.filter_subset _ _
  by_contra h
  have lt : T.card < S.card :=
    Finset.card_lt_card ⟨sub, fun k => h (Finset.mem_filter.mp (k hv)).2⟩
  obtain ⟨A,ha,hA,hit⟩ := small T sub lt
  obtain ⟨a,ha',_⟩ := hit u (Finset.mem_filter.mpr ⟨hu,.refl⟩)
  obtain ⟨d,U,W,su,sw,⟨x,hx⟩,⟨y,hy⟩,_,_,_,cross,avoid⟩ :=
    out_chain R E he C hc S bad small refl A (ha.trans sub) ⟨a,ha'⟩ hA
  have path : Relation.ReflTransGen F u x := (Finset.mem_filter.mp (ha (su hx))).2
  have step := (he _ _).mpr ⟨d,cross x hx y hy⟩
  have yt : y ∈ T := Finset.mem_filter.mpr
    ⟨sw hy,path.tail ⟨sub (ha (su hx)),sw hy,step,(avoid y hy).1 x (su hx)⟩⟩
  obtain ⟨z,hz,e⟩ := hit y yt
  exact (avoid y hy).1 z hz e

/-- Reindex all orders other than d to apply the preceding height bound. -/
lemma delete_color {k b : ℕ}
    (ih : ∀ (V : Type) [Fintype V] (R : Fin k → V → V → Prop),
      (∀ d x, R d x x) →
      (∀ d x y z, R d x y → R d y z → R d x z) →
      (∀ d x y, R d x y → R d y x → x = y) →
      ∀ S : Finset V, ∃ A ⊆ S,
        (∀ v ∈ S, ∃ a ∈ A, ∃ d, R d v a) ∧
        ∀ d, ∀ U ⊆ A,
          (∀ x ∈ U, ∀ y ∈ U, x ≠ y → R d x y ∨ R d y x) → U.card ≤ b)
    {V : Type} [Fintype V] (R : Fin (k+1) → V → V → Prop)
    (rr : ∀ d x, R d x x)
    (rt : ∀ d x y z, R d x y → R d y z → R d x z)
    (ra : ∀ d x y, R d x y → R d y x → x = y) (S : Finset V) :
    ∀ d, ∀ T ⊆ S, ∃ B ⊆ T,
      (∀ v ∈ T, ∃ a ∈ B, ∃ j, j ≠ d ∧ R j v a) ∧
      ∀ j, j ≠ d → ∀ U ⊆ B,
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → R j x y ∨ R j y x) → U.card ≤ b := by
  intro d T _
  obtain ⟨B,hb,hit,ht⟩ := ih V (fun i => R (d.succAbove i))
    (fun i => rr _) (fun i => rt _) (fun i => ra _) T
  refine ⟨B,hb,?_,?_⟩
  · intro v hv
    obtain ⟨a,ha,i,e⟩ := hit v hv
    exact ⟨a,ha,_,d.succAbove_ne i,e⟩
  intro j ne
  obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq ne
  subst j
  exact ht i

/-- Give each vertex a color to omit. In each class solve the remaining orders,
then thin for the full union. For a d-chain all classes other than d together
contribute at most (k-1)*b points. A longer chain forces the displayed
private chain inside the class tagged d. -/
lemma tagged_chain {V : Type} {k r : ℕ} (R : Fin k → V → V → Prop)
    (E : V → V → Prop) (he : ∀ x y, E x y ↔ ∃ c, R c x y)
    (C : Finset V → Prop)
    (hc : ∀ A, C A ↔ ∀ d, ∀ U ⊆ A, (∀ a ∈ U, ∀ b ∈ U, a ≠ b → R d a b ∨ R d b a) → U.card ≤ r)
    (S : Finset V)
    (bad : ¬ ∃ A ⊆ S, C A ∧ ∀ v ∈ S, ∃ a ∈ A, E v a)
    {b : ℕ}
    (proj : ∀ d, ∀ T ⊆ S, ∃ B ⊆ T,
      (∀ v ∈ T, ∃ a ∈ B, ∃ j, j ≠ d ∧ R j v a) ∧
      ∀ j, j ≠ d → ∀ U ⊆ B,
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → R j x y ∨ R j y x) → U.card ≤ b) :
    ∀ tag : V → Fin k, ∃ d, ∃ U ⊆ S,
      r < U.card + (k-1)*b ∧ (∀ x ∈ U, tag x = d) ∧
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → R d x y ∨ R d y x) ∧
      (∀ j, j ≠ d → ∀ L ⊆ U,
        (∀ x ∈ L, ∀ y ∈ L, x ≠ y → R j x y ∨ R j y x) → L.card ≤ b) ∧
      ∀ x ∈ U, ∃ p ∈ S, tag p = d ∧ E p x ∧ ∀ y ∈ U, E p y → y = x := by
  classical
  intro tag
  by_contra none
  let F := fun d => S.filter (fun x => tag x = d)
  have sub (d) : F d ⊆ S := Finset.filter_subset _ _
  have one (d : Fin k) : ∃ A ⊆ F d, (∀ v ∈ F d, ∃ a ∈ A, E v a) ∧
      ∀ j, ∀ U ⊆ A, (∀ x ∈ U, ∀ y ∈ U, x ≠ y → R j x y ∨ R j y x) →
        (if j = d then U.card + (k-1)*b ≤ r else U.card ≤ b) := by
    obtain ⟨B,sb,hit,height⟩ := proj d _ (sub d)
    have cover (v) (hv : v ∈ F d) (_ : True) : ∃ a ∈ B, E v a := by
      obtain ⟨a,ha,j,_,h⟩ := hit v hv
      exact ⟨a,ha,(he _ _).mpr ⟨j,h⟩⟩
    obtain ⟨A,sa,hA,w⟩ := irredundant E (fun _ => True) (F d) B cover
    refine ⟨A,sa.trans sb,fun v hv => hA v hv trivial,?_⟩
    intro j U su chain
    split_ifs with e
    · subst j
      apply le_of_not_gt
      intro big
      apply none
      have us := su.trans (sa.trans sb)
      refine ⟨d,U,us.trans (sub d),big,fun x hx => (Finset.mem_filter.mp (us hx)).2,
        chain,fun j ne L sl => height j ne L (sl.trans (su.trans sa)),?_⟩
      intro x hx
      obtain ⟨p,hp,_,px,unique⟩ := w x (su hx)
      exact ⟨p,sub d hp,(Finset.mem_filter.mp hp).2,px,fun y hy => unique y (su hy)⟩
    exact height j e U (su.trans sa) chain
  choose A hA hit ht using one
  apply bad
  refine ⟨Finset.univ.biUnion A,?_,(hc _).mpr ?_,?_⟩
  · intro a ha
    obtain ⟨d,_,hd⟩ := Finset.mem_biUnion.mp ha
    exact sub d (hA d hd)
  · intro j L sl ch
    let P := fun d => L ∩ A d
    have cov : L ⊆ Finset.univ.biUnion P := by
      intro x hx
      obtain ⟨d,hd,xd⟩ := Finset.mem_biUnion.mp (sl hx)
      exact Finset.mem_biUnion.mpr ⟨d,hd,Finset.mem_inter.mpr ⟨hx,xd⟩⟩
    have le (d : Fin k) := ht d j (P d) Finset.inter_subset_right
      (fun x hx y hy => ch x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1)
    have whole : (P j).card + (k-1)*b ≤ r := by simpa using le j
    have rest (d) (hd : d ∈ (Finset.univ.erase j)) : (P d).card ≤ b := by
      simpa only [if_neg (Finset.ne_of_mem_erase hd).symm] using le d
    have upper := Finset.sum_le_card_nsmul _ _ b rest
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at upper
    apply (Finset.card_le_card cov).trans
    apply Finset.card_biUnion_le.trans
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), add_comm]
    exact (Nat.add_le_add_left upper _).trans whole
  intro v hv
  obtain ⟨a,ha,e⟩ := hit (tag v) v (Finset.mem_filter.mpr ⟨hv,rfl⟩)
  exact ⟨a,Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,ha⟩,e⟩

/-- At most m points of a chain have fewer than m strict predecessors. -/
lemma few_low {V : Type} (Q : V → V → Prop)
    (refl : ∀ x, Q x x)
    (trans : ∀ x y z, Q x y → Q y z → Q x z)
    (anti : ∀ x y, Q x y → Q y x → x = y)
    (U : Finset V) (chain : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → Q x y ∨ Q y x)
    (m : ℕ) (T : Finset V) (sub : T ⊆ U)
    (low : ∀ x ∈ T, ¬ ∃ F ⊆ U, m ≤ F.card ∧ ∀ y ∈ F, y ≠ x ∧ Q y x) :
    T.card ≤ m := by
  classical
  by_contra! big
  obtain ⟨A,sa,hit,sep⟩ := pair_kernel Q Q refl trans anti trans T
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  obtain ⟨z,hz,_⟩ := hit x hx
  apply low z (sa hz)
  refine ⟨T.erase z, (Finset.erase_subset _ _).trans sub,?_,?_⟩
  · rw [Finset.card_erase_of_mem (sa hz)]
    omega
  intro y hy
  obtain ⟨t,ht,rel⟩ := hit y (Finset.mem_of_mem_erase hy)
  have eq : t = z := by
    by_contra ne
    rcases chain t (sub (sa ht)) z (sub (sa hz)) ne with h | h
    · exact ne (sep t ht z hz (.inl h))
    exact ne (sep z hz t ht (.inl h)).symm
  exact ⟨Finset.ne_of_mem_erase hy,eq ▸ rel.elim id id⟩

/-- Remove both short ends of a chain with more than 2*m points. -/
lemma chain_middle {V : Type} (Q : V → V → Prop)
    (refl : ∀ x, Q x x)
    (trans : ∀ x y z, Q x y → Q y z → Q x z)
    (anti : ∀ x y, Q x y → Q y x → x = y)
    (U : Finset V) (chain : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → Q x y ∨ Q y x)
    (m : ℕ) (big : 2*m < U.card) :
    ∃ x ∈ U, (∃ F ⊆ U, m ≤ F.card ∧ ∀ y ∈ F, y ≠ x ∧ Q y x) ∧
      (∃ H ⊆ U, m ≤ H.card ∧ ∀ y ∈ H, y ≠ x ∧ Q x y) := by
  classical
  let P := fun x => ∃ F ⊆ U, m ≤ F.card ∧ ∀ y ∈ F, y ≠ x ∧ Q y x
  let T := U.filter (fun x => ¬ P x)
  have lo := few_low Q refl trans anti U chain m T (Finset.filter_subset _ _)
    (fun _ h => (Finset.mem_filter.mp h).2)
  by_contra none
  have hi : (U \ T).card ≤ m := by
    refine few_low (fun x y => Q y x) refl (fun x y z h g => trans z y x g h)
      (fun x y h g => anti x y g h) U (fun x hx y hy e => (chain x hx y hy e).symm)
      m _ Finset.sdiff_subset ?_
    intro x hx high
    obtain ⟨h,neg⟩ := Finset.mem_sdiff.mp hx
    exact neg (Finset.mem_filter.mpr ⟨h,fun p => none ⟨x,h,p,high⟩⟩)
  rw [Finset.card_sdiff_of_subset (show T ⊆ U from Finset.filter_subset _ _)] at hi
  omega

/-- If each point lacked the desired chain in some order, tag it by that order.
A middle point of the resulting long tagged chain contradicts its own tag. -/
lemma common_middle {V : Type} {k b m r : ℕ} (hk : 0 < k)
    (R : Fin k → V → V → Prop)
    (rr : ∀ d x, R d x x)
    (rt : ∀ d x y z, R d x y → R d y z → R d x z)
    (ra : ∀ d x y, R d x y → R d y x → x = y)
    (E : V → V → Prop) (S : Finset V) (size : 2*m + (k-1)*b ≤ r)
    (tags : ∀ tag : V → Fin k, ∃ d, ∃ U ⊆ S,
      r < U.card + (k-1)*b ∧ (∀ x ∈ U, tag x = d) ∧
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → R d x y ∨ R d y x) ∧
      (∀ j, j ≠ d → ∀ L ⊆ U,
        (∀ x ∈ L, ∀ y ∈ L, x ≠ y → R j x y ∨ R j y x) → L.card ≤ b) ∧
      ∀ x ∈ U, ∃ p ∈ S, tag p = d ∧ E p x ∧ ∀ y ∈ U, E p y → y = x) :
    let L := fun d (U : Finset V) =>
      ∀ a ∈ U, ∀ t ∈ U, a ≠ t → R d a t ∨ R d t a
    ∃ x ∈ S, ∀ d, ∃ U ⊆ S, x ∈ U ∧ L d U ∧
        (∃ F ⊆ U, m ≤ F.card ∧ ∀ y ∈ F, y ≠ x ∧ R d y x) ∧
        (∃ H ⊆ U, m ≤ H.card ∧ ∀ y ∈ H, y ≠ x ∧ R d x y) ∧
        (∀ j, j ≠ d → ∀ F ⊆ U, L j F → F.card ≤ b) ∧
        ∀ a ∈ U, ∃ p ∈ S, E p a ∧ ∀ t ∈ U, E p t → t = a := by
  classical
  intro L
  let Good := fun x (d : Fin k) => ∃ U ⊆ S, x ∈ U ∧ L d U ∧
        (∃ F ⊆ U, m ≤ F.card ∧ ∀ y ∈ F, y ≠ x ∧ R d y x) ∧
        (∃ H ⊆ U, m ≤ H.card ∧ ∀ y ∈ H, y ≠ x ∧ R d x y) ∧
        (∀ j, j ≠ d → ∀ F ⊆ U, L j F → F.card ≤ b) ∧
        ∀ a ∈ U, ∃ p ∈ S, E p a ∧ ∀ t ∈ U, E p t → t = a
  by_contra none
  have fail (x : V) : ∃ d, x ∈ S → ¬ Good x d := by
    by_cases h : x ∈ S
    · have f : ¬ ∀ d, Good x d := fun g => none ⟨x,h,g⟩
      obtain ⟨d,n⟩ := not_forall.mp f
      exact ⟨d,fun _ => n⟩
    exact ⟨⟨0,hk⟩,fun hx => (h hx).elim⟩
  choose tag miss using fail
  obtain ⟨d,U,su,big,same,chain,height,w⟩ := tags tag
  have many : 2*m < U.card := by omega
  obtain ⟨x,hx,lo,hi⟩ := chain_middle (R d) (rr d) (rt d) (ra d) U chain m many
  have contra := miss x (su hx)
  rw [same x hx] at contra
  apply contra
  refine ⟨U,su,hx,chain,lo,hi,height,?_⟩
  intro a ha
  obtain ⟨p,hp,_,edge,unique⟩ := w a ha
  exact ⟨p,hp,edge,unique⟩

/-- In a smallest obstruction the local hypothesis supplies A. The outgoing
chain lemma violates exactly the required bound on chains crossing from A. -/
lemma extend_height {k b r m : ℕ} (size : 2*m + ((k+1)-1)*b ≤ r) (ih : ∀ (V : Type) [Fintype V] (R : Fin k → V → V → Prop),
      (∀ d x, R d x x) →
      (∀ d x y z, R d x y → R d y z → R d x z) →
      (∀ d x y, R d x y → R d y x → x = y) →
      ∀ S : Finset V, ∃ A ⊆ S,
        (∀ v ∈ S, ∃ a ∈ A, ∃ d, R d v a) ∧
        ∀ d, ∀ U ⊆ A,
          (∀ x ∈ U, ∀ y ∈ U, x ≠ y → R d x y ∨ R d y x) → U.card ≤ b)
    (patch : ∀ (V : Type) [Fintype V] (R : Fin (k+1) → V → V → Prop),
      (∀ d x, R d x x) →
      (∀ d x y z, R d x y → R d y z → R d x z) →
      (∀ d x y, R d x y → R d y x → x = y) →
      ∀ S : Finset V, S.Nonempty →
      let E := fun x y => ∃ d, R d x y
      let L := fun d (U : Finset V) =>
        ∀ x ∈ U, ∀ y ∈ U, x ≠ y → R d x y ∨ R d y x
      let C := fun A : Finset V => ∀ d, ∀ U ⊆ A, L d U → U.card ≤ r
      (∀ u ∈ S, ∀ v ∈ S,
        Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ E x y ∧ ¬ E y x) u v) →
      (∀ x ∈ S,
        (∀ y ∈ S, y ≠ x → ∃ z ∈ S, E y z ∧ ¬ E x z) ∧
        ∃ d, ∃ U ⊆ S, U.card = r ∧ L d U ∧
          ∀ a ∈ U, R d a x ∧ ¬ E x a ∧
            ∃ p ∈ S, ¬ E p x ∧ E p a ∧ ∀ t ∈ U, E p t → t = a) →
      (∀ d, ∀ T ⊆ S, ∃ B ⊆ T,
        (∀ v ∈ T, ∃ a ∈ B, ∃ j, j ≠ d ∧ R j v a) ∧
        ∀ j, j ≠ d → ∀ U ⊆ B, L j U → U.card ≤ b) →
      (∃ x ∈ S, ∀ d, ∃ U ⊆ S, x ∈ U ∧ L d U ∧
        (∃ F ⊆ U, m ≤ F.card ∧ ∀ y ∈ F, y ≠ x ∧ R d y x) ∧
        (∃ H ⊆ U, m ≤ H.card ∧ ∀ y ∈ H, y ≠ x ∧ R d x y) ∧
        (∀ j, j ≠ d → ∀ F ⊆ U, L j F → F.card ≤ b) ∧
        ∀ a ∈ U, ∃ p ∈ S, E p a ∧ ∀ t ∈ U, E p t → t = a) →
      ∃ A ⊆ S, A.Nonempty ∧ C A ∧
        ∀ d, ∀ U ⊆ A, ∀ W ⊆ S, U.Nonempty → W.Nonempty →
          L d U → L d W → (∀ a ∈ U, ∀ b ∈ W, R d a b) →
          (∀ b ∈ W, (∀ a ∈ A, ¬ E b a) ∧
            ∃ p ∈ S, (∀ a ∈ A, ¬ E p a) ∧ E p b ∧ ∀ t ∈ W, E p t → t = b) →
          U.card + W.card ≤ r) :
    ∀ (V : Type) [Fintype V] (R : Fin (k+1) → V → V → Prop),
      (∀ d x, R d x x) →
      (∀ d x y z, R d x y → R d y z → R d x z) →
      (∀ d x y, R d x y → R d y x → x = y) →
      ∀ S : Finset V, ∃ A ⊆ S,
        (∀ v ∈ S, ∃ a ∈ A, ∃ d, R d v a) ∧
        ∀ d, ∀ U ⊆ A,
          (∀ x ∈ U, ∀ y ∈ U, x ≠ y → R d x y ∨ R d y x) → U.card ≤ r := by
  intro V _ R rr rt ra D
  let E := fun x y => ∃ d, R d x y
  let C := fun A : Finset V => ∀ d, ∀ U ⊆ A, (∀ a ∈ U, ∀ b ∈ U, a ≠ b → R d a b ∨ R d b a) → U.card ≤ r
  have he (x y) : E x y ↔ ∃ c, R c x y := Iff.rfl
  have hc (A) : C A ↔ ∀ d, ∀ U ⊆ A, (∀ a ∈ U, ∀ b ∈ U, a ≠ b → R d a b ∨ R d b a) → U.card ≤ r := Iff.rfl
  have empty : C ∅ := by
    intro d U su _
    rw [Finset.subset_empty.mp su,Finset.card_empty]
    omega
  have refl (x) : E x x := ⟨⟨0,by omega⟩,rr _ x⟩
  suffices h : ∃ A ⊆ D, C A ∧ ∀ v ∈ D, ∃ a ∈ A, E v a by
    obtain ⟨A,sa,ch,cover⟩ := h
    exact ⟨A,sa,cover,ch⟩
  by_contra fail
  obtain ⟨S,_,hs,bad,small⟩ := smallest E C empty D fail
  have paths := strict_paths R E he C hc S bad small refl
  have arms := in_chain R E he C hc S bad small refl
  have proj := delete_color ih R rr rt ra S
  have tag := tagged_chain R E he C hc S bad proj
  have center := common_middle (Nat.succ_pos _) R rr rt ra E S size tag
  obtain ⟨A,sa,ne,hA,safe⟩ := patch V R rr rt ra S hs paths arms proj center
  obtain ⟨d,U,W,su,sw,u,w,lt,cu,cw,cross,priv⟩ :=
    out_chain R E he C hc S bad small refl A sa ne hA
  exact lt.not_ge (safe d U su W sw u w cu cw cross priv)

/-- Induct on the number of orders, retaining a bound independent of V. -/
lemma all_heights (h₁ : H1) (h₂ : H2) (k : ℕ) (hk : 3 ≤ k) :
    ∃ b : ℕ, 0 < b ∧
    ∀ (V : Type) [Fintype V] (R : Fin k → V → V → Prop),
      (∀ d x, R d x x) →
      (∀ d x y z, R d x y → R d y z → R d x z) →
      (∀ d x y, R d x y → R d y x → x = y) →
      ∀ S : Finset V, ∃ A ⊆ S,
        (∀ v ∈ S, ∃ a ∈ A, ∃ d, R d v a) ∧
        ∀ d, ∀ U ⊆ A,
          (∀ x ∈ U, ∀ y ∈ U, x ≠ y → R d x y ∨ R d y x) → U.card ≤ b := by
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨m,_,patch⟩ := h₁
    exact ⟨2*m+2,by omega,extend_height (m := m) (by omega) two_height patch⟩
  | succ k hk ih =>
    obtain ⟨b,hb,ind⟩ := ih
    obtain ⟨m,hm,patch⟩ := h₂ (k+1) (by omega) b hb
    exact ⟨2*m+((k+1)-1)*b,by omega,extend_height (m := m) le_rfl ind patch⟩

/-- Color by the longest chain ending at a point, counting from zero. -/
lemma rank_axis {V : Type} (B : Finset V) (R : V → V → Prop)
    (rr : ∀ x, R x x)
    (rt : ∀ x y z, R x y → R y z → R x z)
    (ra : ∀ x y, R x y → R y x → x = y)
    (r : ℕ) (hr : 0 < r)
    (bound : ∀ P ⊆ B, (∀ x ∈ P, ∀ y ∈ P, x ≠ y → R x y ∨ R y x) → P.card ≤ r) :
    ∃ h : V → Fin r, ∀ x ∈ B, ∀ y ∈ B, x ≠ y → R x y → h x ≠ h y := by
  classical
  let F := fun x => B.powerset.filter (fun P : Finset V =>
    (∀ a ∈ P, R a x) ∧ ∀ a ∈ P, ∀ b ∈ P, a ≠ b → R a b ∨ R b a)
  have nonempty (x) : (F x).Nonempty := ⟨∅,by simp [F]⟩
  choose T mem largest using fun x => Finset.exists_max_image (F x) Finset.card (nonempty x)
  have ok (x) : T x ⊆ B ∧ (∀ a ∈ T x, R a x) ∧
      ∀ a ∈ T x, ∀ b ∈ T x, a ≠ b → R a b ∨ R b a := by
    obtain ⟨h,k⟩ := Finset.mem_filter.mp (mem x)
    exact ⟨Finset.mem_powerset.mp h,k⟩
  have small (x) : (T x).card - 1 < r := by
    have le := bound _ (ok x).1 (ok x).2.2
    omega
  refine ⟨fun x => ⟨(T x).card - 1,small x⟩,?_⟩
  intro x hx y hy ne xy eq
  have single : {x} ∈ F x := by simp [F,hx,rr]
  have pos := largest x _ single
  rw [Finset.card_singleton] at pos
  have inc : insert y (T x) ∈ F y := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hy (ok x).1),?_,?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with h | h
      · exact h ▸ rr _
      exact rt _ _ _ ((ok x).2.1 a h) xy
    intro a ha b hb hne
    rcases Finset.mem_insert.mp ha with h | h <;>
      rcases Finset.mem_insert.mp hb with l | l
    · exact (hne (h.trans l.symm)).elim
    · exact .inr (by rw [h]; exact rt _ _ _ ((ok x).2.1 b l) xy)
    · exact .inl (by rw [l]; exact rt _ _ _ ((ok x).2.1 a h) xy)
    exact (ok x).2.2 a h b l hne
  have notin : y ∉ T x := fun h => ne (ra _ _ xy ((ok x).2.1 y h))
  have step := largest y _ inc
  rw [Finset.card_insert_of_notMem notin] at step
  have same : (T x).card - 1 = (T y).card - 1 := congrArg Fin.val eq
  omega

/-- Resolve ties inside a monochromatic strongly connected class. Each
original arc still has comparable endpoints, and each chosen direction
still gives monochromatic reachability. -/
lemma refine_orders {V : Type} [Fintype V] {k : ℕ}
    (G : Digraph V) (col : V → V → Fin k) :
    ∃ R : Fin k → V → V → Prop, (∀ d x, R d x x) ∧
      (∀ d x y z, R d x y → R d y z → R d x z) ∧
      (∀ d x y, R d x y → R d y x → x = y) ∧
      (∀ x y, G.Adj x y → ∃ d, R d x y ∨ R d y x) ∧
      ∀ d x y, R d x y →
        Relation.ReflTransGen (fun u v => G.Adj u v ∧ col u v = d) x y := by
  let e := Fintype.equivFin V
  let Q := fun d => Relation.ReflTransGen (fun u v => G.Adj u v ∧ col u v = d)
  let R := fun d x y => Q d x y ∧ (Q d y x → e x ≤ e y)
  refine ⟨R,fun d x => ⟨.refl,fun _ => le_rfl⟩,?_,?_,?_,fun _ _ _ h => h.1⟩
  · intro d x y z h g
    exact ⟨h.1.trans g.1, fun rev => le_trans (h.2 (g.1.trans rev)) (g.2 (rev.trans h.1))⟩
  · intro d x y xy yx
    exact e.injective (le_antisymm (xy.2 yx.1) (yx.2 xy.1))
  · intro x y h
    have xy : Q (col x y) x y := .single ⟨h,rfl⟩
    refine ⟨col x y,?_⟩
    by_cases h' : Q (col x y) y x
    · rcases le_total (e x) (e y) with hle | hle
      · exact .inl ⟨xy,fun _ => hle⟩
      exact .inr ⟨h',fun _ => hle⟩
    exact .inl ⟨xy,fun rev => (h' rev).elim⟩

/-- The tuple of ranks in all orders gives at most b^k stable sets. -/
lemma stable_family {k b : ℕ} (hb : 0 < b)
    (good : ∀ (V : Type) [Fintype V] (R : Fin k → V → V → Prop),
      (∀ d x, R d x x) →
      (∀ d x y z, R d x y → R d y z → R d x z) →
      (∀ d x y, R d x y → R d y x → x = y) →
      ∀ S : Finset V, ∃ A ⊆ S,
        (∀ v ∈ S, ∃ a ∈ A, ∃ d, R d v a) ∧
        ∀ d, ∀ U ⊆ A,
          (∀ x ∈ U, ∀ y ∈ U, x ≠ y → R d x y ∨ R d y x) → U.card ≤ b)
    (V : Type) [Fintype V] (G : Digraph V) (col : V → V → Fin k) :
    ∃ I : Fin (b^k) → Set V, (∀ i, IsStable G (I i)) ∧
      ∀ v : V, v ∈ (⋃ i, I i) ∨
        ∃ s ∈ (⋃ i, I i), ∃ c : Fin k,
          Relation.TransGen (fun x y => G.Adj x y ∧ col x y = c) v s := by
  classical
  obtain ⟨R,rr,rt,ra,arc,path⟩ := refine_orders G col
  obtain ⟨A,_,hit,ht⟩ := good V R rr rt ra Finset.univ
  choose f sep using fun d => rank_axis A (R d) (rr d) (rt d) (ra d) b hb (ht d)
  let e : (Fin k → Fin b) ≃ Fin (b^k) := Fintype.equivFinOfCardEq (by simp)
  let label := fun x => e (fun d => f d x)
  let I := fun i => {x | x ∈ A ∧ label x = i}
  have included (x) (hx : x ∈ A) : x ∈ ⋃ i, I i := Set.mem_iUnion.mpr ⟨label x,hx,rfl⟩
  refine ⟨I,?_,?_⟩
  · rintro i x ⟨hx,ex⟩ y ⟨hy,ey⟩ ne adj
    obtain ⟨d,rel⟩ := arc x y adj
    have eq : f d x = f d y := congrFun (e.injective (ex.trans ey.symm)) d
    rcases rel with h | h
    · exact sep d x hx y hy ne h eq
    exact sep d y hy x hx ne.symm h eq.symm
  intro v
  obtain ⟨a,ha,d,h⟩ := hit v (Finset.mem_univ _)
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp (path d v a h) with eq | positive
  · exact .inl (eq ▸ included a ha)
  exact .inr ⟨a,included a ha,d,positive⟩

theorem main : H1 → H2 → OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R1.H2 := by
  intro h₁ h₂ k hk
  obtain ⟨b,hb,good⟩ := all_heights h₁ h₂ k hk
  exact ⟨b^k,stable_family hb good⟩

end OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R1_H2_R2
