import OMAReductions.R_wp_woodall_s_conjecture_R3

-- Credit: @kumagi
/-!
# Contraction and Hall obstructions for Woodall's even packing problem

Source: https://en.wikipedia.org/wiki/Woodall's_conjecture
The one-sided decomposition uses the crossing-shore argument by @TheBeems.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/247dc3fffbc6f5d5f05db0c86882783fb00a8766/reductions/wp-woodall-s-conjecture.R1.H2.R1.lean#L52-L141 (via LTS Wiki)

Strict descent supplies both side colourings. Retaining original arc labels
keeps parallel arcs distinct throughout the vertex identifications.
The Hall obstruction uses arbitrary sets of arcs contracted simultaneously.
-/
namespace OMA.R_wp_woodall_s_conjecture_R3_H1_R2
open OMA.S_wp_woodall_s_conjecture Finset

/-- Exclude the following residual system. Every tight shore is minimal
or maximal. Every active contraction admits a colouring, yet for
every such colouring some set of missing colours has a minimal Hall
obstruction of deficiency one. An arc represents a colour if it belongs
to every cut still missing that colour outside A. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (V × V)) (k : ℕ),
    0 < k → k % 2 = 0 → ∀ (R : V → V → Prop) (F : Finset (Finset V)),
    (∀ T, T ∈ F ↔ IsDicutSet E T ∧ ∀ x y, R x y → (x ∈ T ↔ y ∈ T)) →
    F.Nonempty →
    (∀ T ∈ F, k ≤ (dicutEdges E T).card) →
    (∀ S ∈ F, (dicutEdges E S).card = k →
      (¬ ∃ T ∈ F, T ⊂ S) ∨ (¬ ∃ T ∈ F, S ⊂ T)) →
    (∀ A : Finset (V × V), A ⊆ E → (∃ T ∈ F, ¬ Disjoint A (dicutEdges E T)) →
      (∃ c : V × V → Fin k, ∀ T ∈ F, Disjoint A (dicutEdges E T) →
        ∀ i, ∃ a ∈ dicutEdges E T, c a = i) ∧
      ((∀ T ∈ F, Disjoint A (dicutEdges E T) ∨ A ⊆ dicutEdges E T) → A.card < k) ∧
      (∀ c : V × V → Fin k, (∀ T ∈ F, Disjoint A (dicutEdges E T) →
        ∀ i, ∃ a ∈ dicutEdges E T, c a = i) →
        let miss := fun (i : Fin k) (T : Finset V) =>
          ∀ a ∈ dicutEdges E T, a ∉ A → c a ≠ i
        let N := fun P : Finset (Fin k) =>
          A.filter fun a => ∃ i ∈ P, ∀ T ∈ F, miss i T → a ∈ dicutEdges E T
        ∃ P : Finset (Fin k), (∀ i ∈ P, ∃ T ∈ F, miss i T) ∧
          (N P).card + 1 = P.card ∧ (∀ Q ⊂ P, Q.card ≤ (N Q).card) ∧
          ∀ i ∈ P, N (P.erase i) = N P)) → False

/-- Synchronization across a tight shore, for any intersection/union closed
system of proper shores, whenever those operations stay proper. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (V × V)) (k : ℕ)
    (F : Finset (Finset V)) (S : Finset V),
    S ∈ F → IsDicutSet E S → (dicutEdges E S).card = k →
    (∀ T ∈ F, ¬ Disjoint T S → T ∪ S ≠ univ → T ∩ S ∈ F ∧ T ∪ S ∈ F) →
    (∃ f : V × V → Fin k, ∀ T ∈ F, T ⊆ S ∨ T ∪ S = univ →
      ∀ i, ∃ a ∈ dicutEdges E T, f a = i) →
    (∃ g : V × V → Fin k, ∀ T ∈ F, S ⊆ T ∨ Disjoint T S →
      ∀ i, ∃ a ∈ dicutEdges E T, g a = i) →
    ∃ c : V × V → Fin k, ∀ T ∈ F, ∀ i, ∃ a ∈ dicutEdges E T, c a = i

/-- The tight shore labels the colours canonically by its arcs. -/
lemma palette {α : Type} {k : ℕ} (D : Finset α) (size : D.card = k)
    (c : α → Fin k) (hits : ∀ i, ∃ a ∈ D, c a = i) :
    ∃ e : D ≃ Fin k, ∀ a : D, e a = c a := by
  let h : D → Fin k := fun a => c a
  have bij : Function.Bijective h := by
    apply (Fintype.bijective_iff_surjective_and_card h).mpr
    refine ⟨?_,by simp [size]⟩
    intro i
    obtain ⟨a,ha,hi⟩ := hits i
    exact ⟨⟨a,ha⟩,hi⟩
  exact ⟨Equiv.ofBijective h bij,fun _ => rfl⟩

theorem H2_holds : H2 := by
  intro V _ _ E k F S hs cut size closed left right
  obtain ⟨f,hf⟩ := left
  obtain ⟨g,hg⟩ := right
  obtain ⟨u,hu⟩ := palette _ size f (hf S hs (.inl le_rfl))
  obtain ⟨v,hv⟩ := palette _ size g (hg S hs (.inl le_rfl))
  let π := v.symm.trans u
  let c (a : V × V) := if a.1 ∈ S then f a else π (g a)
  have onD (a) (ha : a ∈ dicutEdges E S) : c a = u ⟨a,ha⟩ := by
    rw [hu]
    exact if_pos (mem_filter.mp ha).2.1
  have L (T) (ht : T ∈ F) (side : T ⊆ S ∨ T ∪ S = univ) (i) :
      ∃ a ∈ dicutEdges E T, c a = i := by
    obtain ⟨a,ha,eq⟩ := hf T ht side i
    obtain ⟨he,hx,hy⟩ := mem_filter.mp ha
    have h : a.1 ∈ S := by
      rcases side with sub|all
      · exact sub hx
      · by_contra outside
        have := cut.2.2 a he outside
        exact (mem_union.mp (show a.2 ∈ T ∪ S by rw [all]; simp)).elim hy this
    exact ⟨a,ha,(if_pos h).trans eq⟩
  have R (T) (ht : T ∈ F) (side : S ⊆ T ∨ Disjoint T S) (i) :
      ∃ a ∈ dicutEdges E T, c a = i := by
    obtain ⟨a,ha,eq⟩ := hg T ht side (π.symm i)
    refine ⟨a,ha,?_⟩
    suffices c a = π (g a) by rw [this,eq,Equiv.apply_symm_apply]
    by_cases h : a.1 ∈ S
    · obtain ⟨he,hx,hy⟩ := mem_filter.mp ha
      have mem : a ∈ dicutEdges E S := by
        apply mem_filter.mpr
        refine ⟨he,h,fun y => ?_⟩
        exact side.elim (fun sub => hy (sub y)) (fun d => disjoint_left.mp d hx h)
      rw [onD _ mem,← (show v ⟨a,mem⟩ = g a from hv _)]
      simp [π]
    · exact if_neg h
  refine ⟨c,?_⟩
  intro T ht i
  by_cases dis : Disjoint T S
  · exact R T ht (.inr dis) i
  by_cases full : T ∪ S = univ
  · exact L T ht (.inr full) i
  obtain ⟨low,high⟩ := closed T ht dis full
  obtain ⟨a,ha,ia⟩ := L _ low (.inl inter_subset_right) i
  obtain ⟨b,hb,ib⟩ := R _ high (.inl subset_union_right) i
  obtain ⟨ae,ai,ao⟩ := mem_filter.mp ha
  obtain ⟨be,bi,bo⟩ := mem_filter.mp hb
  obtain ⟨atT,atS⟩ := mem_inter.mp ai
  by_cases ay : a.2 ∈ T
  · have da : a ∈ dicutEdges E S := mem_filter.mpr
      ⟨ae,atS,fun y => ao (mem_inter.mpr ⟨ay,y⟩)⟩
    have bt : b.1 ∈ T := by
      by_contra no
      have db : b ∈ dicutEdges E S := mem_filter.mpr
        ⟨be,(mem_union.mp bi).resolve_left no,fun y => bo (mem_union_right _ y)⟩
      rw [onD _ da] at ia
      rw [onD _ db] at ib
      have same : a = b := congrArg Subtype.val (u.injective (ia.trans ib.symm))
      exact bo (mem_union_left _ (same ▸ ay))
    exact ⟨b,mem_filter.mpr ⟨be,bt,fun y => bo (mem_union_left _ y)⟩,ib⟩
  · exact ⟨a,mem_filter.mpr ⟨ae,atT,ay⟩,ia⟩


variable {V : Type} [Fintype V] [DecidableEq V] {E : Finset (V × V)}
  {F : Finset (Finset V)} {k : ℕ}


/-- In a minimal Hall obstruction the deficiency is one and removing
any single colour leaves the entire neighbourhood intact. -/
lemma tighten {α β : Type} [DecidableEq α] (N : Finset α → Finset β)
    (mono : Monotone N) (W : Finset α) (bad : (N W).card < W.card) :
    ∃ P ⊆ W, (N P).card + 1 = P.card ∧ (∀ Q ⊂ P, Q.card ≤ (N Q).card) ∧
      ∀ i ∈ P, N (P.erase i) = N P := by
  let L := W.powerset.filter fun P => (N P).card < P.card
  have hW : W ∈ L := mem_filter.mpr ⟨mem_powerset_self _,bad⟩
  obtain ⟨P,hP,minP⟩ := exists_min_image L Finset.card ⟨W,hW⟩
  obtain ⟨sub,lt⟩ := mem_filter.mp hP
  have pw := mem_powerset.mp sub
  have proper (Q : Finset α) (hq : Q ⊂ P) : Q.card ≤ (N Q).card := by
    by_contra! small
    exact (card_lt_card hq).not_ge (minP Q (mem_filter.mpr
      ⟨mem_powerset.mpr (Subset.trans hq.1 pw),small⟩))
  have erase (i : α) (hi : i ∈ P) : (N P).card + 1 = P.card ∧ N (P.erase i) = N P := by
    have le := proper _ (erase_ssubset hi)
    rw [card_erase_of_mem hi] at le
    have inc : N (P.erase i) ⊆ N P := mono (erase_subset i P)
    have bound := card_le_card inc
    exact ⟨by omega,eq_of_subset_of_card_le inc (by omega)⟩
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt lt)
  exact ⟨P,pw,(erase i hi).1,proper,fun j hj => (erase j hj).2⟩

/-- A Hall certificate even when the arcs in A cross different shores.
Outside A we preserve the entire starting colouring. -/
lemma deficit (bad : ¬ ∃ c : V × V → Fin k, ∀ T ∈ F, ∀ i, ∃ a ∈ dicutEdges E T, c a = i)
    (A : Finset (V × V)) (c : V × V → Fin k) :
    let miss := fun (i : Fin k) (T : Finset V) =>
      ∀ a ∈ dicutEdges E T, a ∉ A → c a ≠ i
    let N := fun P : Finset (Fin k) =>
      A.filter fun a => ∃ i ∈ P, ∀ T ∈ F, miss i T → a ∈ dicutEdges E T
    ∃ P : Finset (Fin k), (∀ i ∈ P, ∃ T ∈ F, miss i T) ∧
      (N P).card + 1 = P.card ∧ (∀ Q ⊂ P, Q.card ≤ (N Q).card) ∧
      ∀ i ∈ P, N (P.erase i) = N P := by
  classical
  intro miss N
  let M := {i : Fin k // ∃ T ∈ F, miss i T}
  let candidates (i : M) := A.filter fun a => ∀ T ∈ F, miss i T → a ∈ dicutEdges E T
  have fail : ¬ ∀ W : Finset M, W.card ≤ (W.biUnion candidates).card := by
    intro hall
    obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' candidates).mp hall
    let g := Function.extend f (fun i : M => i.val) c
    apply bad
    refine ⟨g,?_⟩
    intro T ht i
    by_cases h : miss i T
    · let j : M := ⟨i,T,ht,h⟩
      exact ⟨f j,(mem_filter.mp (hf j)).2 T ht h,inj.extend_apply _ c j⟩
    · unfold miss at h
      push Not at h
      obtain ⟨a,ha,out,eq⟩ := h
      have notin : ¬ ∃ j, f j = a := by
        rintro ⟨j,rfl⟩
        exact out (mem_filter.mp (hf j)).1
      exact ⟨a,ha,by simp [g,notin,eq]⟩
  obtain ⟨W,hW⟩ := not_forall.mp fail
  have mono : Monotone N := by
    intro P Q h a ha
    simp only [N,mem_filter] at ha ⊢
    obtain ⟨aA,i,hi,g⟩ := ha
    exact ⟨aA,i,h hi,g⟩
  have small : (N (W.image Subtype.val)).card < (W.image Subtype.val).card := by
    rw [card_image_of_injective _ Subtype.val_injective]
    apply lt_of_le_of_lt _ (lt_of_not_ge hW)
    apply card_le_card
    intro a ha
    simp only [N,mem_filter] at ha
    obtain ⟨mem,i,hi,good⟩ := ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem,good⟩⟩
  obtain ⟨P,sub,rest⟩ := tighten N mono _ small
  refine ⟨P,?_,rest⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp (sub hi)
  exact j.property


/-- No active collection of arcs with the same cut incidence can have
multiplicity k. All its arcs qualify for every missing colour. -/
lemma bundle (bad : ¬ ∃ c : V × V → Fin k, ∀ T ∈ F, ∀ i, ∃ a ∈ dicutEdges E T, c a = i)
    (A : Finset (V × V)) (c : V × V → Fin k)
    (ok : ∀ T ∈ F, Disjoint A (dicutEdges E T) → ∀ i, ∃ a ∈ dicutEdges E T, c a = i)
    (same : ∀ T ∈ F, Disjoint A (dicutEdges E T) ∨ A ⊆ dicutEdges E T) :
    A.card < k := by
  obtain ⟨P,_,size,_⟩ := deficit bad A c
  have pos : 0 < P.card := by omega
  obtain ⟨i,hi⟩ := card_pos.mp pos
  have all (T) (ht : T ∈ F) (miss : ∀ a ∈ dicutEdges E T, a ∉ A → c a ≠ i) :
      A ⊆ dicutEdges E T := by
    refine (same T ht).resolve_left fun dis => ?_
    obtain ⟨a,ha,e⟩ := ok T ht dis i
    exact miss a ha (fun h => disjoint_left.mp dis h ha) e
  have le : P.card ≤ k := by simpa using card_le_univ P
  refine lt_of_lt_of_le ?_ le
  rw [← size]
  apply Nat.lt_succ_of_le
  apply card_le_card
  intro a ha
  simp only [mem_filter]
  exact ⟨ha,i,hi,fun T ht miss => all T ht miss ha⟩

omit [Fintype V] in
/-- Identifying a whole vertex set means exactly that its membership is constant. -/
lemma collapse (U T : Finset V) :
    (∀ x y, (x ∈ U ∧ y ∈ U) → (x ∈ T ↔ y ∈ T)) ↔ U ⊆ T ∨ Disjoint T U := by
  constructor
  · intro h
    by_cases d : Disjoint T U
    · exact .inr d
    obtain ⟨x,hx,ux⟩ := not_disjoint_iff.mp d
    exact .inl fun y uy => (h x y ⟨ux,uy⟩).mp hx
  · rintro (s|d) x y ⟨u,v⟩
    · exact iff_of_true (s u) (s v)
    · exact iff_of_false (fun t => disjoint_left.mp d t u) (fun t => disjoint_left.mp d t v)

lemma other_side (S T : Finset V) :
    (∀ x y, (x ∈ Sᶜ ∧ y ∈ Sᶜ) → (x ∈ T ↔ y ∈ T)) ↔ T ⊆ S ∨ T ∪ S = univ := by
  rw [collapse]
  have u : Sᶜ ⊆ T ↔ T ∪ S = univ := by
    constructor
    · intro s
      exact eq_univ_of_forall fun x => mem_union.mpr (or_iff_not_imp_right.mpr
        (fun h => s (mem_compl.mpr h)))
    · intro e x h
      exact (mem_union.mp (show x ∈ T ∪ S by rw [e]; simp)).resolve_right (mem_compl.mp h)
  rw [u,disjoint_left,or_comm]
  simp only [mem_compl,not_not]
  rfl

lemma uncross {R : V → V → Prop}
    (spec : ∀ T, T ∈ F ↔ IsDicutSet E T ∧ ∀ x y, R x y → (x ∈ T ↔ y ∈ T))
    {S T : Finset V} (hs : S ∈ F) (ht : T ∈ F) (nd : ¬ Disjoint T S)
    (nf : T ∪ S ≠ univ) : T ∩ S ∈ F ∧ T ∪ S ∈ F := by
  obtain ⟨⟨_,_,s⟩,rs⟩ := (spec _).mp hs
  obtain ⟨⟨nt,pt,t⟩,rt⟩ := (spec _).mp ht
  rw [spec,spec]
  constructor
  · refine ⟨⟨not_disjoint_iff_nonempty_inter.mp nd,?_,?_⟩,?_⟩
    · intro eq
      exact pt (eq_univ_of_forall fun x =>
        (mem_inter.mp (show x ∈ T ∩ S by rw [eq]; simp)).1)
    · intro a ha
      simp only [mem_inter]
      exact fun hx hy => hx ⟨not_imp_not.mp (t a ha) hy.1,not_imp_not.mp (s a ha) hy.2⟩
    · intro x y r
      simp only [mem_inter,rt x y r,rs x y r]
  · refine ⟨⟨nt.mono subset_union_left,nf,?_⟩,?_⟩
    · intro a ha
      simp only [mem_union,not_or]
      exact fun h => ⟨t a ha h.1,s a ha h.2⟩
    · intro x y r
      simp only [mem_union,rt x y r,rs x y r]


/-- An arc is contracted by identifying its two endpoints. This has
exactly the effect of discarding all shores it crosses. -/
lemma contract (T : Finset V) (ht : IsDicutSet E T) {A : Finset (V × V)} (sub : A ⊆ E) :
    (∀ x y, (x,y) ∈ A → (x ∈ T ↔ y ∈ T)) ↔ Disjoint A (dicutEdges E T) := by
  rw [disjoint_left]
  constructor
  · intro h a ha mem
    exact (mem_filter.mp mem).2.2 ((h a.1 a.2 ha).mp (mem_filter.mp mem).2.1)
  · intro h x y ha
    exact ⟨fun hx => Classical.byContradiction fun hy =>
      h ha (mem_filter.mpr ⟨sub ha,hx,hy⟩),not_imp_not.mp (ht.2.2 (x,y) (sub ha))⟩

/-- Induction on the number of shores keeps both contraction arguments
on the same labelled arc set. -/
lemma descent (residual : H1) (glue : H2) (pos : 0 < k) (even : k % 2 = 0)
    (R : V → V → Prop)
    (spec : ∀ T, T ∈ F ↔ IsDicutSet E T ∧ ∀ x y, R x y → (x ∈ T ↔ y ∈ T))
    (large : ∀ T ∈ F, k ≤ (dicutEdges E T).card) :
    ∃ c : V × V → Fin k, ∀ T ∈ F, ∀ i, ∃ a ∈ dicutEdges E T, c a = i := by
  classical
  induction F using Finset.strongInductionOn generalizing R with
  | _ F ih =>
    by_contra bad
    have ne : F.Nonempty := by
      by_contra emp
      exact bad ⟨fun _ => ⟨0,pos⟩,fun T ht => (emp ⟨T,ht⟩).elim⟩
    have smaller (r : V → V → Prop)
        (strict : ∃ T ∈ F, ¬ ∀ x y, r x y → (x ∈ T ↔ y ∈ T)) :
        ∃ c : V × V → Fin k, ∀ T ∈ F, (∀ x y, r x y → (x ∈ T ↔ y ∈ T)) →
          ∀ i, ∃ a ∈ dicutEdges E T, c a = i := by
      let P (T : Finset V) := ∀ x y, r x y → (x ∈ T ↔ y ∈ T)
      have ss : F.filter P ⊂ F := filter_ssubset.mpr strict
      have sp : ∀ T, T ∈ F.filter P ↔ IsDicutSet E T ∧
          ∀ x y, (R x y ∨ r x y) → (x ∈ T ↔ y ∈ T) := by
        intro T
        rw [mem_filter,spec]
        exact ⟨fun h => ⟨h.1.1,fun x y u => u.elim (h.1.2 x y) (h.2 x y)⟩,
          fun h => ⟨⟨h.1,fun x y u => h.2 x y (.inl u)⟩,fun x y u => h.2 x y (.inr u)⟩⟩
      obtain ⟨c,hc⟩ := ih _ ss (fun x y => R x y ∨ r x y) sp
        (fun T ht => large T (mem_filter.mp ht).1)
      exact ⟨c,fun T ht h => hc T (mem_filter.mpr ⟨ht,h⟩)⟩
    apply residual V E k pos even R F spec ne large
    · intro S hs sz
      by_contra! split
      obtain ⟨⟨L,hl,ls⟩,U,hu,su⟩ := split
      apply bad
      apply glue V E k F S hs ((spec _).mp hs).1 sz
        (fun _ ht => uncross spec hs ht)
      · have lost : ¬ (U ⊆ S ∨ U ∪ S = univ) := by
          rintro (us|full)
          · exact su.2 us
          · rw [union_eq_left.mpr su.1] at full
            exact ((spec U).mp hu).1.2.1 full
        obtain ⟨c,hc⟩ := smaller (fun x y => x ∈ Sᶜ ∧ y ∈ Sᶜ)
          ⟨U,hu,fun h => lost ((other_side S U).mp h)⟩
        exact ⟨c,fun T ht h => hc T ht ((other_side S T).mpr h)⟩
      · have lost : ¬ (S ⊆ L ∨ Disjoint L S) := by
          rintro (sl|dis)
          · exact ls.2 sl
          · obtain ⟨v,hv⟩ := ((spec _).mp hl).1.1
            exact disjoint_left.mp dis hv (ls.1 hv)
        obtain ⟨c,hc⟩ := smaller (fun x y => x ∈ S ∧ y ∈ S)
          ⟨L,hl,fun h => lost ((collapse S L).mp h)⟩
        exact ⟨c,fun T ht h => hc T ht ((collapse S T).mpr h)⟩
    · rintro A sub ⟨T,ht,hit⟩
      have arc (U : Finset V) (hu : U ∈ F) := contract U ((spec U).mp hu).1 sub
      obtain ⟨c,hc⟩ := smaller (fun x y => (x,y) ∈ A)
        ⟨T,ht,fun h => hit ((arc T ht).mp h)⟩
      have ok := fun U hu dis => hc U hu ((arc U hu).mpr dis)
      exact ⟨⟨c,ok⟩,bundle bad A c ok,fun g _ => deficit bad A g⟩

theorem main : H1 → H2 → OMA.R_wp_woodall_s_conjecture_R3.H1 := by
  intro residual glue V _ _ E k even large
  by_cases pos : 0 < k
  · classical
    let F := univ.filter (IsDicutSet E)
    have spec : ∀ T, T ∈ F ↔ IsDicutSet E T ∧ ∀ x y : V, False → (x ∈ T ↔ y ∈ T) := by
      simp [F]
    obtain ⟨c,hc⟩ := descent residual glue pos even (fun _ _ => False) spec
      (fun T ht => large T ((spec T).mp ht).1)
    refine ⟨fun i => E.filter fun a => c a = i,?_,?_⟩
    · intro i
      refine ⟨filter_subset ..,?_⟩
      intro T cut
      obtain ⟨a,ha,eq⟩ := hc T (by simp [F,cut]) i
      exact ⟨a,mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp ha).1,eq⟩,ha⟩⟩
    · intro i j ne
      exact disjoint_left.mpr fun _ l r => ne ((mem_filter.mp l).2.symm.trans (mem_filter.mp r).2)
  · have : k = 0 := by omega
    subst k
    exact ⟨fun _ => ∅,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

end OMA.R_wp_woodall_s_conjecture_R3_H1_R2
