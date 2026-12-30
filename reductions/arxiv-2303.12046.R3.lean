import OMAStatements.S_arxiv_2303_12046

/-!
# Random saturation for two cliques joined by a matching

Credit: @PythonProgrammer77

The first input asks for a seed whose large cliques localize in small-cover
supports. Between supports, each edge must meet one of fewer independent
sets than the matching size, with each set charged on a specified side.
Overlaps between supports are allowed. The proof turns these local data
into freeness and bounds every maximal free extension of the seed.
The second input concerns the remaining forbidden graphs.
-/

namespace OMA.R_arxiv_2303_12046_R3
open SimpleGraph Filter OMA.S_arxiv_2303_12046
open scoped Classical Topology

/-- Localized cliques and directional independent sets for the matching family. -/
def H1 : Prop :=
  ∀ (d k : ℕ) (F : SimpleGraph (Fin d)) (A B : Set (Fin d)) (u v : Fin k ↪ Fin d),
    (2 ≤ k ∧ 3 ≤ A.ncard ∧ 3 ≤ B.ncard ∧ Disjoint A B ∧ A ∪ B = Set.univ ∧
    F.IsClique A ∧ F.IsClique B ∧ (∀ r, u r ∈ A ∧ v r ∈ B) ∧
    (∀ x ∈ A, ∀ y ∈ B, F.Adj x y ↔ ∃ r, u r = x ∧ v r = y)) →
    ∀ p : ℝ, 0 < p → p < 1 → ∃ C : ℕ, Tendsto
      (fun n : ℕ => prob n p {G | ∃ (S E : SimpleGraph (Fin n)) (T : ℕ → Set (Fin n)),
        S ≤ G ∧ E.edgeSet.ncard ≤ C*n ∧
        (∀ x y, G.Adj x y → ¬ E.Adj x y → F ⊑ (S ⊔ edge x y)) ∧
        (∀ Z, S.IsClique Z → 3 ≤ Z.ncard → ∃ i, Z ⊆ T i) ∧
        (∀ i, ∃ W : Set (Fin n), W.ncard + 2 < d ∧
          ∀ x ∈ T i, ∀ y ∈ T i, S.Adj x y → x ∈ W ∨ y ∈ W) ∧
        (∀ i j, i ≠ j → ∀ Z : Set (Fin n), ∃ (r s : ℕ) (X : Fin r → Set (Fin n)) (Y : Fin s → Set (Fin n)),
          r+s < k ∧ (∀ l, (X l).Pairwise (fun x y => ¬ S.Adj x y)) ∧
          (∀ l, (Y l).Pairwise (fun x y => ¬ S.Adj x y)) ∧
          ∀ x ∈ T i, x ∈ Z → ∀ y ∈ T j, y ∉ Z → S.Adj x y → (∃ l, x ∈ X l) ∨ (∃ l, y ∈ Y l))}) atTop (𝓝 1)

/-- All remaining forbidden graphs with an edge in no triangle. -/
def H2 : Prop :=
  ∀ (d : ℕ) (F : SimpleGraph (Fin d)),
    ¬ (∃ (k : ℕ) (A B : Set (Fin d)) (u v : Fin k ↪ Fin d),
    2 ≤ k ∧ 3 ≤ A.ncard ∧ 3 ≤ B.ncard ∧ Disjoint A B ∧ A ∪ B = Set.univ ∧
    F.IsClique A ∧ F.IsClique B ∧ (∀ r, u r ∈ A ∧ v r ∈ B) ∧
    (∀ x ∈ A, ∀ y ∈ B, F.Adj x y ↔ ∃ r, u r = x ∧ v r = y)) →
    (∃ u v, F.Adj u v ∧ ∀ w, ¬ (F.Adj u w ∧ F.Adj v w)) →
    ∀ p : ℝ, 0 < p → p < 1 → ∃ C : ℕ, Tendsto
      (fun n : ℕ => prob n p {G | sat F G ≤ C*n}) atTop (𝓝 1)

section

variable {n d k : ℕ} {F : SimpleGraph (Fin d)} {S : SimpleGraph (Fin n)}

private lemma image_clique (f : F.Copy S) {A : Set (Fin d)} (h : F.IsClique A) :
    S.IsClique (f.toHom '' A) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hne
  exact f.toHom.map_rel (h hx hy (fun e => hne (congrArg f.toHom e)))

private lemma outside_cover {A W : Set (Fin n)} (h : S.IsClique A)
    (hw : ∀ x ∈ A, ∀ y ∈ A, S.Adj x y → x ∈ W ∨ y ∈ W) :
    (A \ W).ncard ≤ 1 := by
  apply (Set.ncard_le_one_iff (Set.toFinite _)).2
  intro x y hx hy
  by_contra hne
  exact (hw x hx.1 y hy.1 (h hx.1 hy.1 hne)).elim hx.2 hy.2

private lemma count_hits {r : ℕ} (f : Fin k → Fin n)
    (hf : ∀ i j, i ≠ j → S.Adj (f i) (f j))
    (X : Fin r → Set (Fin n)) (hx : ∀ l, (X l).Pairwise (fun x y => ¬ S.Adj x y)) :
    {i | ∃ l, f i ∈ X l}.ncard ≤ r := by
  let U := {i | ∃ l, f i ∈ X l}
  let g : U → Fin r := fun i => Classical.choose i.property
  have hg : Function.Injective g := by
    intro i j he
    have hi : f i ∈ X (g i) := Classical.choose_spec i.property
    have hj : f j ∈ X (g j) := Classical.choose_spec j.property
    rw [he] at hi
    apply Subtype.ext
    by_contra hn
    exact hx (g j) hi hj (hf _ _ hn).ne (hf _ _ hn)
  simpa only [Set.fintypeCard_eq_ncard, Fintype.card_fin] using Fintype.card_le_of_injective g hg

/-- The direction of an independent set matters when the supports overlap. -/
private lemma localized_free {A B : Set (Fin d)} {u v : Fin k ↪ Fin d}
    (ht : 2 ≤ k ∧ 3 ≤ A.ncard ∧ 3 ≤ B.ncard ∧ Disjoint A B ∧ A ∪ B = Set.univ ∧
    F.IsClique A ∧ F.IsClique B ∧ (∀ r, u r ∈ A ∧ v r ∈ B) ∧
    (∀ x ∈ A, ∀ y ∈ B, F.Adj x y ↔ ∃ r, u r = x ∧ v r = y))
    (T : ℕ → Set (Fin n))
    (hc : (∀ Z, S.IsClique Z → 3 ≤ Z.ncard → ∃ i, Z ⊆ T i) ∧
        (∀ i, ∃ W : Set (Fin n), W.ncard + 2 < d ∧
          ∀ x ∈ T i, ∀ y ∈ T i, S.Adj x y → x ∈ W ∨ y ∈ W) ∧
        (∀ i j, i ≠ j → ∀ Z : Set (Fin n), ∃ (r s : ℕ) (X : Fin r → Set (Fin n)) (Y : Fin s → Set (Fin n)),
          r+s < k ∧ (∀ l, (X l).Pairwise (fun x y => ¬ S.Adj x y)) ∧
          (∀ l, (Y l).Pairwise (fun x y => ¬ S.Adj x y)) ∧
          ∀ x ∈ T i, x ∈ Z → ∀ y ∈ T j, y ∉ Z → S.Adj x y → (∃ l, x ∈ X l) ∨ (∃ l, y ∈ Y l))) : ¬ F ⊑ S := by
  obtain ⟨_,hA,hB,dis,hAB,cA,cB,mem,links⟩ := ht
  obtain ⟨loc,small,cross⟩ := hc
  rintro ⟨f⟩
  have ca := image_clique f cA
  have cb := image_clique f cB
  obtain ⟨i,hi⟩ := loc _ ca (by rwa [Set.ncard_image_of_injective _ f.injective])
  obtain ⟨j,hj⟩ := loc _ cb (by rwa [Set.ncard_image_of_injective _ f.injective])
  by_cases hij : i = j
  · subst j
    obtain ⟨W,hw,hc⟩ := small i
    have ha := outside_cover (W := W) ca (fun x hx y hy => hc x (hi hx) y (hi hy))
    have hb := outside_cover (W := W) cb (fun x hx y hy => hc x (hj hx) y (hj hy))
    have sub : f.toHom '' (A ∪ B) ⊆ W ∪ ((f.toHom '' A \ W) ∪ (f.toHom '' B \ W)) := by
      rw [Set.image_union]
      intro x hx
      by_cases h : x ∈ W
      · exact Or.inl h
      exact Or.inr (hx.imp (fun h' => ⟨h',h⟩) (fun h' => ⟨h',h⟩))
    have h := (Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _)
    rw [Set.ncard_image_of_injective _ f.injective,hAB,Set.ncard_univ,
      Nat.card_eq_fintype_card,Fintype.card_fin] at h
    have hh := Set.ncard_union_le (f.toHom '' A \ W) (f.toHom '' B \ W)
    omega
  obtain ⟨r,s,X,Y,hsmall,hX,hY,cover⟩ := cross i j hij (f.toHom '' A)
  let a := fun l => f.toHom (u l)
  let b := fun l => f.toHom (v l)
  have ax := count_hits a (S := S) (fun l m h => f.toHom.map_rel
    (cA (mem l).1 (mem m).1 (u.injective.ne h))) X hX
  have by' := count_hits b (S := S) (fun l m h => f.toHom.map_rel
    (cB (mem l).2 (mem m).2 (v.injective.ne h))) Y hY
  have sub : (Set.univ : Set (Fin k)) ⊆
      {l | ∃ e, a l ∈ X e} ∪ {l | ∃ e, b l ∈ Y e} := by
    intro l _
    have ha : a l ∈ f.toHom '' A := ⟨u l,(mem l).1,rfl⟩
    have hb : b l ∉ f.toHom '' A := by
      rintro ⟨x,hx,e⟩
      have eq : x = v l := f.injective e
      exact Set.disjoint_left.mp dis (eq ▸ hx) (mem l).2
    exact cover (a l) (hi ha) ha (b l) (hj ⟨v l,(mem l).2,rfl⟩) hb
      (f.toHom.map_rel ((links _ (mem l).1 _ (mem l).2).2 ⟨l,rfl,rfl⟩))
  have h := ((Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _)).trans
    (Nat.add_le_add ax by')
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin] at h
  exact Nat.not_le.mpr hsmall h

-- Adapted from @pmaster, certified_saturation (R1).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6726f79df78d459298508dbe57daec0167d4ab77/reductions/arxiv-2303.12046.R1.lean#L32-L75 (via LTS Wiki)
private lemma cost {G E : SimpleGraph (Fin n)}
    (hS : S ≤ G) (free : ¬ F ⊑ S)
    (h : ∀ x y, G.Adj x y → ¬ E.Adj x y → F ⊑ (S ⊔ edge x y)) :
    sat F G ≤ E.edgeSet.ncard := by
  obtain ⟨W,hSW,hw⟩ := Finite.exists_le_maximal
    (p := fun W => W ≤ G ∧ ¬ F ⊑ W) (show S ≤ G ∧ ¬ F ⊑ S from ⟨hS,free⟩)
  have hWE : W ≤ E := by
    intro x y hxy
    by_contra hE
    exact hw.1.2 ((h x y (hw.1.1 hxy) hE).mono_right
      (sup_le hSW ((edge_le_iff _).2 (Or.inr hxy))))
  refine le_trans (b := W.edgeSet.ncard) (Nat.sInf_le ?_)
    (Set.ncard_le_ncard (edgeSet_mono hWE))
  exact ⟨W,hw.1.1,hw.1.2,fun U hu he hf => le_antisymm (hw.2 ⟨hu,hf⟩ he) he,rfl⟩

private lemma prob_mono {p : ℝ} (hp : 0 < p) (hq : p < 1)
    {A B : Set (SimpleGraph (Fin n))} (h : A ⊆ B) : prob n p A ≤ prob n p B := by
  unfold prob
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.monotone_filter_right _ (fun _ _ ha => h ha)
  · intro G _ _
    exact mul_nonneg (pow_nonneg hp.le _) (pow_nonneg (sub_nonneg.mpr hq.le) _)

/-- Expand over subsets of the non-diagonal unordered pairs. -/
private lemma normalize (n : ℕ) (p : ℝ) : prob n p Set.univ = 1 := by
  let U := (⊤ : SimpleGraph (Fin n)).edgeFinset
  have total : U.card = n.choose 2 := by
    simp only [U,card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
  have h : ∑ t ∈ U.powerset, p^t.card * (1-p)^(U \ t).card = 1 := by
    simpa using (Finset.prod_add (fun _ => p) (fun _ => 1-p) U).symm
  unfold prob
  refine Eq.trans ?_ h
  refine Finset.sum_bij (fun G _ => G.edgeFinset) (fun G _ =>
    Finset.mem_powerset.mpr (edgeFinset_mono le_top)) ?_ ?_ ?_
  · exact fun _ _ _ _ he => edgeFinset_inj.mp he
  · intro t ht
    refine ⟨fromEdgeSet (↑t : Set (Sym2 (Fin n))), by simp, ?_⟩
    have sub : (↑t : Set (Sym2 (Fin n))) ⊆ Sym2.diagSetᶜ := by
      rw [← edgeSet_top,← coe_edgeFinset]
      exact Finset.coe_subset.mpr (Finset.mem_powerset.mp ht)
    apply Finset.coe_injective
    rw [coe_edgeFinset,edgeSet_fromEdgeSet]
    exact Set.ext fun _ => ⟨fun hh => hh.1,fun hh => ⟨hh,sub hh⟩⟩
  · intro G _
    have sub : G.edgeFinset ⊆ U := edgeFinset_mono le_top
    rw [Finset.card_sdiff_of_subset sub,total,edgeFinset_card,Set.fintypeCard_eq_ncard]

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2303_12046.main := by
  intro fam rest d F he p hp hq
  by_cases h : ∃ (k : ℕ) (A B : Set (Fin d)) (u v : Fin k ↪ Fin d),
    2 ≤ k ∧ 3 ≤ A.ncard ∧ 3 ≤ B.ncard ∧ Disjoint A B ∧ A ∪ B = Set.univ ∧
    F.IsClique A ∧ F.IsClique B ∧ (∀ r, u r ∈ A ∧ v r ∈ B) ∧
    (∀ x ∈ A, ∀ y ∈ B, F.Adj x y ↔ ∃ r, u r = x ∧ v r = y)
  · obtain ⟨k,A,B,u,v,h⟩ := h
    obtain ⟨C,hC⟩ := fam d k F A B u v h p hp hq
    refine ⟨C,hC.squeeze (tendsto_const_nhds (x := (1:ℝ))) ?_ ?_⟩
    · intro n
      apply prob_mono hp hq
      rintro G ⟨S,E,T,hS,hE,hg,hs⟩
      exact (cost hS (localized_free h T hs) hg).trans hE
    · intro n
      exact (prob_mono hp hq (Set.subset_univ _)).trans (normalize n p).le
  exact rest d F h he p hp hq

end
end OMA.R_arxiv_2303_12046_R3
