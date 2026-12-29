import OMAReductions.R_opg_triangle_packing_vs_triangle_edge_transversal_R3_H2_R1

-- Step opg-triangle-packing-vs-triangle-edge-transversal.R3.H2.R1.H1
-- Credit: @PythonProgrammer77

open SimpleGraph Finset

namespace OMA.P_Tuza_R3_Le10

/- ============================================================
   Block 1: Basic triangle and packing helpers
   ============================================================ -/

private def IsPacking {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (T : Finset (Finset V)) : Prop :=
  (∀ t ∈ T, G.IsNClique 3 t) ∧ (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1)

private lemma isNClique3_triple {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    G.IsNClique 3 ({a, b, c} : Finset V) := by
  have h1 : a ≠ b := G.ne_of_adj hab
  have h2 : b ≠ c := G.ne_of_adj hbc
  have h3 : a ≠ c := G.ne_of_adj hac
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hab
    · exact hac
    · exact hab.symm
    · exact absurd rfl hxy
    · exact hbc
    · exact hac.symm
    · exact hbc.symm
    · exact absurd rfl hxy
  · rw [Finset.card_insert_of_notMem (by simp [h1, h3]),
      Finset.card_insert_of_notMem (by simp [h2]), Finset.card_singleton]

private lemma isNClique3_exists_triple {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {t : Finset V} (ht : G.IsNClique 3 t) :
    ∃ a b c : V, t = {a, b, c} ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj a c := by
  rcases Finset.card_eq_three.mp ht.2 with ⟨a, b, c, hab, hac, hbc, rfl⟩
  refine ⟨a, b, c, rfl, ?_, ?_, ?_⟩
  · exact ht.1 (by simp) (by simp) hab
  · exact ht.1 (by simp) (by simp) hbc
  · exact ht.1 (by simp) (by simp) hac

private lemma isNClique3_deleteEdges_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {D : Finset (Sym2 V)} {t : Finset V} :
    (G.deleteEdges (D : Set (Sym2 V))).IsNClique 3 t ↔
      G.IsNClique 3 t ∧ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → s(a, b) ∉ D := by
  constructor
  · intro ht
    refine ⟨⟨fun a ha b hb hab => (SimpleGraph.deleteEdges_adj.mp (ht.1 ha hb hab)).1, ht.2⟩,
      fun a ha b hb hab => (SimpleGraph.deleteEdges_adj.mp (ht.1 ha hb hab)).2⟩
  · rintro ⟨ht, hD⟩
    refine ⟨fun a ha b hb hab => SimpleGraph.deleteEdges_adj.mpr ⟨ht.1 ha hb hab, hD a ha b hb hab⟩,
      ht.2⟩

private lemma isNClique3_of_deleteEdges {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {D : Finset (Sym2 V)} {t : Finset V}
    (ht : (G.deleteEdges (D : Set (Sym2 V))).IsNClique 3 t) : G.IsNClique 3 t :=
  (isNClique3_deleteEdges_iff.mp ht).1

private lemma card_inter_ge_two_iff {V : Type*} [DecidableEq V] {s t : Finset V} :
    2 ≤ (s ∩ t).card ↔ ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ a ∈ t ∧ b ∈ t := by
  constructor
  · intro h
    rcases Finset.one_lt_card.mp (by omega : 1 < (s ∩ t).card) with ⟨a, ha, b, hb, hab⟩
    rw [Finset.mem_inter] at ha hb
    exact ⟨a, ha.1, b, hb.1, hab, ha.2, hb.2⟩
  · rintro ⟨a, has, b, hbs, hab, hat, hbt⟩
    have hsub : ({a, b} : Finset V) ⊆ s ∩ t := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
    have hcard : ({a, b} : Finset V).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    omega

private lemma packing_union_of_edgeDisjoint {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {P T : Finset (Finset V)} (hP : IsPacking G P) (hT : IsPacking G T)
    (hdisj : ∀ p ∈ P, ∀ t ∈ T, (p ∩ t).card ≤ 1) :
    IsPacking G (P ∪ T) ∧ (P ∪ T).card = P.card + T.card := by
  have hPT : Disjoint P T := by
    rw [Finset.disjoint_left]
    intro p hpP hpT
    have h3 : p.card = 3 := (hP.1 p hpP).2
    have h1 := hdisj p hpP p hpT
    rw [Finset.inter_self] at h1
    omega
  refine ⟨⟨?_, ?_⟩, Finset.card_union_of_disjoint hPT⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with h | h
    · exact hP.1 t h
    · exact hT.1 t h
  · intro t ht u hu htu
    rcases Finset.mem_union.mp ht with ht' | ht' <;> rcases Finset.mem_union.mp hu with hu' | hu'
    · exact hP.2 t ht' u hu' htu
    · exact hdisj t ht' u hu'
    · rw [Finset.inter_comm]; exact hdisj u hu' t ht'
    · exact hT.2 t ht' u hu' htu

/- ============================================================
   Block 2: Reduction to triangle-bearing graph on Fin n (n <= 10)
   ============================================================ -/

private structure MinimalHyp (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ) : Prop where
  hn : n ≤ 10
  hk : 1 ≤ k
  hmax : ∀ T : Finset (Finset (Fin n)), IsPacking G T → T.card ≤ k
  hPD0 : ∀ D : Finset (Sym2 (Fin n)),
    ∃ T : Finset (Finset (Fin n)),
      IsPacking (G.deleteEdges (D : Set (Sym2 (Fin n)))) T ∧ k ≤ T.card + (D.card - 1) / 2
  htri_v : ∀ v : Fin n, ∃ a b : Fin n, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b
  htri_e : ∀ u v : Fin n, G.Adj u v → ∃ w : Fin n, G.Adj u w ∧ G.Adj v w

private lemma reduce_to_minimal_fin
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (hcard : Fintype.card V ≤ 10) (hk : 1 ≤ k)
    (hmax : ∀ T : Finset (Finset V), IsPacking G T → T.card ≤ k)
    (hPD0 : ∀ D : Finset (Sym2 V),
      ∃ T : Finset (Finset V),
        IsPacking (G.deleteEdges (D : Set (Sym2 V))) T ∧ k ≤ T.card + (D.card - 1) / 2) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)), MinimalHyp n H k := by
  classical
  let VT := {v : V // ∃ t : Finset V, G.IsNClique 3 t ∧ v ∈ t}
  let n := Fintype.card VT
  let e : Fin n ≃ VT := (Fintype.equivFin VT).symm
  let f : Fin n → V := fun i => (e i).1
  have hf_inj : Function.Injective f := fun i j hij => e.injective (Subtype.ext hij)
  let H : SimpleGraph (Fin n) :=
    { Adj := fun i j => G.Adj (f i) (f j) ∧ ∃ w : V, G.Adj (f i) w ∧ G.Adj (f j) w
      symm := ⟨fun i j h => ⟨h.1.symm, let ⟨w, h2, h3⟩ := h.2; ⟨w, h3, h2⟩⟩⟩
      loopless := ⟨fun i h => G.loopless.irrefl (f i) h.1⟩ }
  have hmem_VT : ∀ {a b c : V}, G.Adj a b → G.Adj b c → G.Adj a c →
      ∃ i : Fin n, f i = a := by
    intro a b c hab hbc hac
    have ha : ∃ t : Finset V, G.IsNClique 3 t ∧ a ∈ t :=
      ⟨{a, b, c}, isNClique3_triple hab hbc hac, by simp⟩
    exact ⟨e.symm ⟨a, ha⟩, by simp [f]⟩
  have hpush_tri : ∀ {t : Finset (Fin n)}, H.IsNClique 3 t → G.IsNClique 3 (t.image f) := by
    intro t ht
    rcases isNClique3_exists_triple ht with ⟨a, b, c, rfl, hab, hbc, hac⟩
    have himg : ({a, b, c} : Finset (Fin n)).image f = {f a, f b, f c} := by
      ext x; simp
    rw [himg]
    exact isNClique3_triple hab.1 hbc.1 hac.1
  have hpull_tri : ∀ {t : Finset V}, G.IsNClique 3 t →
      ∃ s : Finset (Fin n), s.image f = t ∧ H.IsNClique 3 s := by
    intro t ht
    rcases isNClique3_exists_triple ht with ⟨a, b, c, rfl, hab, hbc, hac⟩
    rcases hmem_VT hab hbc hac with ⟨ia, hia⟩
    rcases hmem_VT hab.symm hac hbc with ⟨ib, hib⟩
    rcases hmem_VT hac.symm hab hbc.symm with ⟨ic, hic⟩
    refine ⟨{ia, ib, ic}, ?_, ?_⟩
    · ext x; simp [hia, hib, hic]
    · exact isNClique3_triple
        ⟨by rw [hia, hib]; exact hab, c, by rw [hia]; exact hac, by rw [hib]; exact hbc⟩
        ⟨by rw [hib, hic]; exact hbc, a, by rw [hib]; exact hab.symm, by rw [hic]; exact hac.symm⟩
        ⟨by rw [hia, hic]; exact hac, b, by rw [hia]; exact hab, by rw [hic]; exact hbc.symm⟩
  refine ⟨n, H, ?_, hk, ?_, ?_, ?_, ?_⟩
  · exact le_trans (Fintype.card_subtype_le _) hcard
  · intro T hT
    let T' := T.image (fun t => t.image f)
    have hcard_eq : T'.card = T.card := by
      apply Finset.card_image_of_injOn
      intro t _ u _ htu
      exact Finset.image_injective hf_inj htu
    rw [← hcard_eq]
    apply hmax T'
    refine ⟨?_, ?_⟩
    · intro t' ht'
      rcases Finset.mem_image.mp ht' with ⟨t, ht, rfl⟩
      exact hpush_tri (hT.1 t ht)
    · intro t' ht' u' hu' hne
      rcases Finset.mem_image.mp ht' with ⟨t, ht, rfl⟩
      rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
      have htu : t ≠ u := fun h => hne (by rw [h])
      rw [← Finset.image_inter _ _ hf_inj, Finset.card_image_of_injective _ hf_inj]
      exact hT.2 t ht u hu htu
  · intro D
    let Df : Finset (Sym2 V) := D.image (Sym2.map f)
    have hDf_card : Df.card ≤ D.card := Finset.card_image_le
    rcases hPD0 Df with ⟨T, hT, hTk⟩
    have hpull_each : ∀ t ∈ T, ∃ s : Finset (Fin n), s.image f = t ∧
        (H.deleteEdges (D : Set (Sym2 (Fin n)))).IsNClique 3 s := by
      intro t ht
      have htG := isNClique3_deleteEdges_iff.mp (hT.1 t ht)
      rcases hpull_tri htG.1 with ⟨s, hsf, hsH⟩
      refine ⟨s, hsf, isNClique3_deleteEdges_iff.mpr ⟨hsH, fun a ha b hb hab hmem => ?_⟩⟩
      have hfa : f a ∈ t := hsf ▸ Finset.mem_image_of_mem f ha
      have hfb : f b ∈ t := hsf ▸ Finset.mem_image_of_mem f hb
      have hfab : f a ≠ f b := fun h => hab (hf_inj h)
      have hinDf : s(f a, f b) ∈ Df := Finset.mem_image.mpr ⟨s(a, b), hmem, rfl⟩
      exact htG.2 (f a) hfa (f b) hfb hfab hinDf
    choose g hg_img hg_cliq using fun (t : {t // t ∈ T}) => hpull_each t.1 t.2
    let S : Finset (Finset (Fin n)) := T.attach.image g
    have hS_inj : Set.InjOn g (T.attach : Set {t // t ∈ T}) := by
      intro x _ y _ hxy
      apply Subtype.ext
      rw [← hg_img x, ← hg_img y, hxy]
    have hS_card : S.card = T.card := by
      rw [Finset.card_image_of_injOn hS_inj, Finset.card_attach]
    refine ⟨S, ⟨?_, ?_⟩, ?_⟩
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨x, _, rfl⟩
      exact hg_cliq x
    · intro s hs u hu hsu
      rcases Finset.mem_image.mp hs with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp hu with ⟨y, _, rfl⟩
      have hxy : x.1 ≠ y.1 := fun h => hsu (by rw [Subtype.ext h])
      have h1 := hT.2 x.1 x.2 y.1 y.2 hxy
      rw [← hg_img x, ← hg_img y, ← Finset.image_inter _ _ hf_inj,
        Finset.card_image_of_injective _ hf_inj] at h1
      exact h1
    · have hdiv : (Df.card - 1) / 2 ≤ (D.card - 1) / 2 :=
        Nat.div_le_div_right (Nat.sub_le_sub_right hDf_card 1)
      omega
  · intro i
    rcases (e i).2 with ⟨t, ht, hi⟩
    rcases isNClique3_exists_triple ht with ⟨a, b, c, rfl, hab, hbc, hac⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with hfa | hfb | hfc
    · rcases hmem_VT hab.symm hac hbc with ⟨ib, hib⟩
      rcases hmem_VT hac.symm hab hbc.symm with ⟨ic, hic⟩
      exact ⟨ib, ic,
        ⟨by rw [show f i = a from hfa, hib]; exact hab, c,
          by rw [show f i = a from hfa]; exact hac, by rw [hib]; exact hbc⟩,
        ⟨by rw [show f i = a from hfa, hic]; exact hac, b,
          by rw [show f i = a from hfa]; exact hab, by rw [hic]; exact hbc.symm⟩,
        ⟨by rw [hib, hic]; exact hbc, a,
          by rw [hib]; exact hab.symm, by rw [hic]; exact hac.symm⟩⟩
    · rcases hmem_VT hab hbc hac with ⟨ia, hia⟩
      rcases hmem_VT hac.symm hab hbc.symm with ⟨ic, hic⟩
      exact ⟨ia, ic,
        ⟨by rw [show f i = b from hfb, hia]; exact hab.symm, c,
          by rw [show f i = b from hfb]; exact hbc, by rw [hia]; exact hac⟩,
        ⟨by rw [show f i = b from hfb, hic]; exact hbc, a,
          by rw [show f i = b from hfb]; exact hab.symm, by rw [hic]; exact hac.symm⟩,
        ⟨by rw [hia, hic]; exact hac, b,
          by rw [hia]; exact hab, by rw [hic]; exact hbc.symm⟩⟩
    · rcases hmem_VT hab hbc hac with ⟨ia, hia⟩
      rcases hmem_VT hab.symm hac hbc with ⟨ib, hib⟩
      exact ⟨ia, ib,
        ⟨by rw [show f i = c from hfc, hia]; exact hac.symm, b,
          by rw [show f i = c from hfc]; exact hbc.symm, by rw [hia]; exact hab⟩,
        ⟨by rw [show f i = c from hfc, hib]; exact hbc.symm, a,
          by rw [show f i = c from hfc]; exact hac.symm, by rw [hib]; exact hab.symm⟩,
        ⟨by rw [hia, hib]; exact hab, c,
          by rw [hia]; exact hac, by rw [hib]; exact hbc⟩⟩
  · intro i j ⟨hij, w, hiw, hjw⟩
    rcases hmem_VT hiw.symm hij hjw.symm with ⟨iw, hiw'⟩
    exact ⟨iw,
      ⟨by rw [hiw']; exact hiw, f j, hij, by rw [hiw']; exact hjw.symm⟩,
      ⟨by rw [hiw']; exact hjw, f i, hij.symm, by rw [hiw']; exact hiw.symm⟩⟩

/- ============================================================
   Block 3: Core reducibility and bipartition lower bounds
   ============================================================ -/

private lemma no_reducible {n k : ℕ} {G : SimpleGraph (Fin n)} (hM : MinimalHyp n G k)
    {P₀ : Finset (Finset (Fin n))} (hP₀ : IsPacking G P₀) (hPne : 1 ≤ P₀.card)
    {X : Finset (Sym2 (Fin n))} (hX : X.card ≤ 2 * P₀.card) :
    ∃ t : Finset (Fin n),
      (G.deleteEdges (X : Set (Sym2 (Fin n)))).IsNClique 3 t ∧
      ∃ p ∈ P₀, 2 ≤ (t ∩ p).card := by
  by_contra hnone
  push Not at hnone
  rcases hM.hPD0 X with ⟨T, hT, hTk⟩
  have hTG : IsPacking G T := ⟨fun t ht => isNClique3_of_deleteEdges (hT.1 t ht), hT.2⟩
  have hdisj : ∀ p ∈ P₀, ∀ t ∈ T, (p ∩ t).card ≤ 1 := by
    intro p hp t ht
    rw [Finset.inter_comm]
    have hlt := hnone t (hT.1 t ht) p hp
    omega
  rcases packing_union_of_edgeDisjoint hP₀ hTG hdisj with ⟨hU, hUcard⟩
  have hle := hM.hmax (P₀ ∪ T) hU
  rw [hUcard] at hle
  have hdiv : (X.card - 1) / 2 ≤ P₀.card - 1 := by omega
  omega

private def internalEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  G.edgeFinset.filter (fun e => Sym2.lift ⟨fun u v => decide (u ∈ A ↔ v ∈ A),
    fun u v => by simp [iff_comm]⟩ e)

private lemma mem_internalEdges {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {A : Finset (Fin n)} {u v : Fin n} :
    s(u, v) ∈ internalEdges G A ↔ G.Adj u v ∧ (u ∈ A ↔ v ∈ A) := by
  simp [internalEdges]

private lemma bipartition_lower {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hM : MinimalHyp n G k) (A : Finset (Fin n)) :
    2 * k + 1 ≤ (internalEdges G A).card := by
  rcases hM.hPD0 (internalEdges G A) with ⟨T, hT, hTk⟩
  have hTempty : T = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro t ht
    rcases isNClique3_exists_triple (hT.1 t ht) with ⟨a, b, c, _, hab, hbc, hac⟩
    rw [SimpleGraph.deleteEdges_adj] at hab hbc hac
    have h1 : ¬ (a ∈ A ↔ b ∈ A) := fun h => hab.2 (mem_internalEdges.mpr ⟨hab.1, h⟩)
    have h2 : ¬ (b ∈ A ↔ c ∈ A) := fun h => hbc.2 (mem_internalEdges.mpr ⟨hbc.1, h⟩)
    have h3 : ¬ (a ∈ A ↔ c ∈ A) := fun h => hac.2 (mem_internalEdges.mpr ⟨hac.1, h⟩)
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> by_cases hc : c ∈ A <;> tauto
  rw [hTempty, Finset.card_empty, zero_add] at hTk
  have hk1 := hM.hk
  omega

private lemma card_powersetCard_same_side {n s : ℕ} (hs2 : 2 ≤ s) (_hsn : s ≤ n)
    {u v : Fin n} (huv : u ≠ v) :
    ((Finset.univ.powersetCard s).filter (fun A : Finset (Fin n) => u ∈ A ↔ v ∈ A)).card =
      Nat.choose (n - 2) (s - 2) + Nat.choose (n - 2) s := by
  let U := (Finset.univ : Finset (Fin n)) \ {u, v}
  have hUcard : U.card = n - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem (by simp [huv]), Finset.card_singleton]
  have hsplit : (Finset.univ.powersetCard s).filter (fun A : Finset (Fin n) => u ∈ A ↔ v ∈ A) =
      (Finset.univ.powersetCard s).filter (fun A => u ∈ A ∧ v ∈ A) ∪
      (Finset.univ.powersetCard s).filter (fun A => u ∉ A ∧ v ∉ A) := by
    ext A; simp only [Finset.mem_union, Finset.mem_filter]; grind
  have hdisj : Disjoint
      ((Finset.univ.powersetCard s).filter (fun A => u ∈ A ∧ v ∈ A))
      ((Finset.univ.powersetCard s).filter (fun A => u ∉ A ∧ v ∉ A)) := by
    rw [Finset.disjoint_left]
    intro A h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact h2.2.1 h1.2.1
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have h1 : ((Finset.univ.powersetCard s).filter (fun A => u ∈ A ∧ v ∈ A)).card =
      Nat.choose (n - 2) (s - 2) := by
    rw [← hUcard, ← Finset.card_powersetCard (s - 2) U]
    apply Finset.card_bij (fun A _ => A \ {u, v})
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hA
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Subset.refl _), ?_⟩
      have hsub : ({u, v} : Finset (Fin n)) ⊆ A := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> tauto
      rw [Finset.card_sdiff_of_subset hsub, hA.1.2,
        Finset.card_insert_of_notMem (by simp [huv]), Finset.card_singleton]
    · intro A hA B hB hAB
      simp only [Finset.mem_filter] at hA hB
      ext x
      by_cases hx : x = u ∨ x = v
      · rcases hx with rfl | rfl <;> simp [hA.2.1, hA.2.2, hB.2.1, hB.2.2]
      · push Not at hx
        have := Finset.ext_iff.mp hAB x
        simpa [Finset.mem_sdiff, hx.1, hx.2] using this
    · intro B hB
      rw [Finset.mem_powersetCard] at hB
      refine ⟨B ∪ {u, v}, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard]
        have hBd : Disjoint B {u, v} :=
          Finset.disjoint_of_subset_left hB.1 disjoint_sdiff_self_left
        refine ⟨⟨Finset.subset_univ _, ?_⟩, by simp, by simp⟩
        rw [Finset.card_union_of_disjoint hBd, hB.2,
          Finset.card_insert_of_notMem (by simp [huv]), Finset.card_singleton]
        omega
      · have hBd : Disjoint B {u, v} :=
          Finset.disjoint_of_subset_left hB.1 disjoint_sdiff_self_left
        exact Finset.union_sdiff_cancel_right hBd
  have h2 : ((Finset.univ.powersetCard s).filter (fun A => u ∉ A ∧ v ∉ A)).card =
      Nat.choose (n - 2) s := by
    rw [← hUcard, ← Finset.card_powersetCard s U]
    congr 1
    ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨_, hcard⟩, hu, hv⟩
      refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, hcard⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hu (h ▸ hx), fun h => hv (h ▸ hx)⟩
    · rintro ⟨hsub, hcard⟩
      refine ⟨⟨Finset.subset_univ _, hcard⟩, fun hu => ?_, fun hv => ?_⟩
      · have := Finset.mem_sdiff.mp (hsub hu); simp at this
      · have := Finset.mem_sdiff.mp (hsub hv); simp at this
  rw [h1, h2]

private lemma balanced_bipartition_bound {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hM : MinimalHyp n G k) (s : ℕ) (hs2 : 2 ≤ s) (hsn : s ≤ n) :
    Nat.choose n s * (2 * k + 1) ≤
      (Nat.choose (n - 2) (s - 2) + Nat.choose (n - 2) s) * G.edgeFinset.card := by
  let F := (Finset.univ : Finset (Fin n)).powersetCard s
  have hsum_lo : Nat.choose n s * (2 * k + 1) ≤ ∑ A ∈ F, (internalEdges G A).card := by
    calc Nat.choose n s * (2 * k + 1)
        = ∑ _A ∈ F, (2 * k + 1) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
      _ ≤ ∑ A ∈ F, (internalEdges G A).card := Finset.sum_le_sum (fun A _ => bipartition_lower hM A)
  have hsum_hi : ∑ A ∈ F, (internalEdges G A).card =
      (Nat.choose (n - 2) (s - 2) + Nat.choose (n - 2) s) * G.edgeFinset.card := by
    simp_rw [internalEdges, Finset.card_filter]
    rw [Finset.sum_comm]
    have heach : ∀ e ∈ G.edgeFinset,
        ∑ A ∈ F, (if Sym2.lift ⟨fun u v => decide (u ∈ A ↔ v ∈ A),
            fun u v => by simp [iff_comm]⟩ e = true then 1 else 0) =
          Nat.choose (n - 2) (s - 2) + Nat.choose (n - 2) s := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
        have : ∑ A ∈ F, (if decide (u ∈ A ↔ v ∈ A) = true then 1 else 0) =
            (F.filter (fun A => u ∈ A ↔ v ∈ A)).card := by
          rw [Finset.card_filter]; congr 1; ext A; simp
        simpa [Sym2.lift_mk] using this.trans (card_powersetCard_same_side hs2 hsn huv)
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/- ============================================================
   Block 4: Link reducibility (deg >= 5, deg5 >= 9, deg6 matching)
   ============================================================ -/

private lemma link_no_matching_cover {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hM : MinimalHyp n G k) (v : Fin n)
    (M : Finset (Fin n × Fin n)) (hMne : 1 ≤ M.card)
    (hMadj : ∀ p ∈ M, G.Adj v p.1 ∧ G.Adj v p.2 ∧ G.Adj p.1 p.2)
    (hMdisj : ∀ p ∈ M, ∀ q ∈ M, p ≠ q →
      p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)
    (S : Finset (Fin n)) (hScard : S.card ≤ M.card) :
    ∃ a b : Fin n, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧
      a ∉ S ∧ b ∉ S ∧
      (∃ p ∈ M, a = p.1 ∨ a = p.2) ∧
      (∀ p ∈ M, s(a, b) ≠ s(p.1, p.2)) := by
  let P₀ : Finset (Finset (Fin n)) := M.image (fun p => ({v, p.1, p.2} : Finset (Fin n)))
  have hP₀_inj : Set.InjOn (fun p : Fin n × Fin n => ({v, p.1, p.2} : Finset (Fin n))) M := by
    intro p hp q hq hpq
    by_contra hne
    have hd := hMdisj p hp q hq hne
    have hvp1 : v ≠ p.1 := G.ne_of_adj (hMadj p hp).1
    have hmem : p.1 ∈ ({v, q.1, q.2} : Finset (Fin n)) := by
      change p.1 ∈ (fun r : Fin n × Fin n => ({v, r.1, r.2} : Finset (Fin n))) q
      rw [← hpq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2 | h3
    · exact hvp1 h1.symm
    · exact hd.1 h2
    · exact hd.2.1 h3
  have hP₀_card : P₀.card = M.card := Finset.card_image_of_injOn hP₀_inj
  have hP₀ : IsPacking G P₀ := by
    refine ⟨?_, ?_⟩
    · intro t ht
      rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
      rcases hMadj p hp with ⟨h1, h2, h3⟩
      exact isNClique3_triple h1 h3 h2
    · intro t ht u hu htu
      rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hu with ⟨q, hq, rfl⟩
      have hpq : p ≠ q := fun h => htu (by rw [h])
      have hd := hMdisj p hp q hq hpq
      have hsub : ({v, p.1, p.2} ∩ {v, q.1, q.2} : Finset (Fin n)) ⊆ {v} := by
        intro x hx
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx.1 with rfl | rfl | rfl
        · rfl
        · rcases hx.2 with h1 | h2 | h3
          · exact h1
          · exact absurd h2 hd.1
          · exact absurd h3 hd.2.1
        · rcases hx.2 with h1 | h2 | h3
          · exact h1
          · exact absurd h2 hd.2.2.1
          · exact absurd h3 hd.2.2.2
      exact le_trans (Finset.card_le_card hsub) (by simp)
  let X : Finset (Sym2 (Fin n)) :=
    M.image (fun p => s(p.1, p.2)) ∪ S.image (fun x => s(v, x))
  have hXcard : X.card ≤ 2 * P₀.card := by
    calc X.card ≤ (M.image (fun p => s(p.1, p.2))).card + (S.image (fun x => s(v, x))).card :=
          Finset.card_union_le _ _
      _ ≤ M.card + S.card := add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 2 * P₀.card := by omega
  rcases no_reducible hM hP₀ (by omega) hXcard with ⟨t, ht, p_tri, hp_tri, hinter⟩
  rcases Finset.mem_image.mp hp_tri with ⟨p, hp, rfl⟩
  rcases card_inter_ge_two_iff.mp hinter with ⟨x, hxt, y, hyt, hxy, hxp, hyp⟩
  have htG := isNClique3_deleteEdges_iff.mp ht
  have hx_not_in : s(x, y) ∉ X := htG.2 x hxt y hyt hxy
  have hv_in : x = v ∨ y = v := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxp hyp
    by_contra hnv
    push Not at hnv
    have hx' : x = p.1 ∨ x = p.2 := by grind
    have hy' : y = p.1 ∨ y = p.2 := by grind
    have hseq : s(x, y) = s(p.1, p.2) := by
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact absurd rfl hxy
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hxy
    exact hx_not_in (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp, hseq.symm⟩))
  have hvt : v ∈ t := by rcases hv_in with rfl | rfl <;> assumption
  obtain ⟨a, hat, hav, hap⟩ : ∃ a ∈ t, a ≠ v ∧ (a = p.1 ∨ a = p.2) := by
    rcases hv_in with rfl | rfl
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hyp
      exact ⟨y, hyt, hxy.symm, by grind⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxp
      exact ⟨x, hxt, hxy, by grind⟩
  have hcard_rest : (t \ {v, a}).card = 1 := by
    have hsub : ({v, a} : Finset (Fin n)) ⊆ t := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    rw [Finset.card_sdiff_of_subset hsub, htG.1.2,
      Finset.card_insert_of_notMem (by simp [hav.symm]), Finset.card_singleton]
  rcases Finset.card_eq_one.mp hcard_rest with ⟨b, hb_eq⟩
  have hb_mem : b ∈ t \ {v, a} := by rw [hb_eq]; simp
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hb_mem
  rcases hb_mem with ⟨hbt, hbv, hba⟩
  refine ⟨a, b, htG.1.1 hvt hat hav.symm, htG.1.1 hvt hbt (Ne.symm hbv), htG.1.1 hat hbt (Ne.symm hba),
    ?_, ?_, ⟨p, hp, hap⟩, ?_⟩
  · intro haS
    exact htG.2 v hvt a hat hav.symm
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, haS, rfl⟩))
  · intro hbS
    exact htG.2 v hvt b hbt (Ne.symm hbv)
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hbS, rfl⟩))
  · intro q hq hseq
    exact htG.2 a hat b hbt (Ne.symm hba)
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q, hq, hseq.symm⟩))

private lemma link_min_deg_ge_2 {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hM : MinimalHyp n G k) {v a : Fin n} (hva : G.Adj v a) :
    ∃ b c : Fin n, b ≠ c ∧ G.Adj v b ∧ G.Adj v c ∧ G.Adj a b ∧ G.Adj a c := by
  rcases hM.htri_e v a hva with ⟨b, hvb, hab⟩
  have hres := link_no_matching_cover hM v {(a, b)} (by simp)
    (fun p hp => by simp only [Finset.mem_singleton] at hp; rw [hp]; exact ⟨hva, hvb, hab⟩)
    (fun p hp q hq hne => by simp only [Finset.mem_singleton] at hp hq; exact absurd (hp.trans hq.symm) hne)
    {b} (by simp)
  rcases hres with ⟨x, y, hvx, hvy, hxy, hxS, hyS, ⟨p, hp, hxp⟩, _⟩
  simp only [Finset.mem_singleton] at hp hxS hyS
  subst hp
  have hxa : x = a := by rcases hxp with h | h; exact h; exact absurd h hxS
  subst hxa
  exact ⟨b, y, Ne.symm hyS, hvb, hvy, hab, hxy⟩

private lemma deg_ge_5 {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hM : MinimalHyp n G k) (v : Fin n) : 5 ≤ G.degree v := by
  by_contra hlt
  have hle : G.degree v ≤ 4 := by omega
  rcases hM.htri_v v with ⟨a0, b0, hva0, _, _⟩
  rcases link_min_deg_ge_2 hM hva0 with ⟨b1, c1, hbc1, hvb1, hvc1, hab1, hac1⟩
  have hab1_ne : a0 ≠ b1 := G.ne_of_adj hab1
  have hac1_ne : a0 ≠ c1 := G.ne_of_adj hac1
  have h3_sub : ({a0, b1, c1} : Finset (Fin n)) ⊆ G.neighborFinset v := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact (G.mem_neighborFinset v _).mpr (by assumption)
  have h3_card : ({a0, b1, c1} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab1_ne, hac1_ne]),
      Finset.card_insert_of_notMem (by simp [hbc1]), Finset.card_singleton]
  have hdeg3 : 3 ≤ G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact h3_card ▸ Finset.card_le_card h3_sub
  by_cases hdeg : G.degree v = 3
  · have hN_eq : G.neighborFinset v = {a0, b1, c1} :=
      (Finset.eq_of_subset_of_card_le h3_sub (by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg, h3_card])).symm
    rcases link_no_matching_cover hM v {(a0, b1)} (by simp)
      (fun p hp => by simp only [Finset.mem_singleton] at hp; rw [hp]; exact ⟨hva0, hvb1, hab1⟩)
      (fun p hp q hq hne => by simp only [Finset.mem_singleton] at hp hq; exact absurd (hp.trans hq.symm) hne)
      {c1} (by simp) with ⟨x, y, hvx, hvy, hxy, hxS, hyS, _, hnotM⟩
    have hxN : x ∈ ({a0, b1, c1} : Finset (Fin n)) := hN_eq ▸ (G.mem_neighborFinset v x).mpr hvx
    have hyN : y ∈ ({a0, b1, c1} : Finset (Fin n)) := hN_eq ▸ (G.mem_neighborFinset v y).mpr hvy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxN hyN hxS hyS
    have hx' : x = a0 ∨ x = b1 := by rcases hxN with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd h hxS
    have hy' : y = a0 ∨ y = b1 := by rcases hyN with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd h hyS
    have hne : x ≠ y := G.ne_of_adj hxy
    have hseq : s(x, y) = s(a0, b1) := by
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact absurd rfl hne
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hne
    exact hnotM (a0, b1) (by simp) hseq
  · have hdeg4 : G.degree v = 4 := by omega
    have hdiff_card : (G.neighborFinset v \ {a0, b1, c1}).card = 1 := by
      rw [Finset.card_sdiff_of_subset h3_sub, SimpleGraph.card_neighborFinset_eq_degree, hdeg4, h3_card]
    rcases Finset.card_eq_one.mp hdiff_card with ⟨d1, hd1_eq⟩
    have hd1_mem : d1 ∈ G.neighborFinset v \ {a0, b1, c1} := by rw [hd1_eq]; simp
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
      not_or, not_or] at hd1_mem
    rcases hd1_mem with ⟨hvd1', hda, hdb, hdc⟩
    have hvd1 : G.Adj v d1 := (G.mem_neighborFinset v d1).mp hvd1'
    have hN_eq : G.neighborFinset v = {a0, b1, c1, d1} := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        by_cases hx3 : x ∈ ({a0, b1, c1} : Finset (Fin n))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx3 ⊢; grind
        · have : x ∈ G.neighborFinset v \ {a0, b1, c1} := Finset.mem_sdiff.mpr ⟨hx, hx3⟩
          rw [hd1_eq, Finset.mem_singleton] at this
          simp [this]
      · rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg4,
          Finset.card_insert_of_notMem (by simp [hab1_ne, hac1_ne, (Ne.symm hda)]),
          Finset.card_insert_of_notMem (by simp [hbc1, (Ne.symm hdb)]),
          Finset.card_insert_of_notMem (by simp [(Ne.symm hdc)]), Finset.card_singleton]
    obtain ⟨p1, p2, q1, q2, h12, h13, h14, h23, h24, h34,
        hvp1, hvp2, hvq1, hvq2, hp12, hq12, hN4⟩ :
        ∃ p1 p2 q1 q2 : Fin n,
          p1 ≠ p2 ∧ p1 ≠ q1 ∧ p1 ≠ q2 ∧ p2 ≠ q1 ∧ p2 ≠ q2 ∧ q1 ≠ q2 ∧
          G.Adj v p1 ∧ G.Adj v p2 ∧ G.Adj v q1 ∧ G.Adj v q2 ∧
          G.Adj p1 p2 ∧ G.Adj q1 q2 ∧ G.neighborFinset v = {p1, p2, q1, q2} := by
      by_cases hcd : G.Adj c1 d1
      · exact ⟨a0, b1, c1, d1, hab1_ne, hac1_ne, (Ne.symm hda), hbc1, (Ne.symm hdb), (Ne.symm hdc),
          hva0, hvb1, hvc1, hvd1, hab1, hcd, hN_eq⟩
      · rcases link_min_deg_ge_2 hM hvd1 with ⟨u1, u2, hu12, hvu1, hvu2, hdu1, hdu2⟩
        have hu1' : u1 = a0 ∨ u1 = b1 := by
          have hu1N : u1 ∈ ({a0, b1, c1, d1} : Finset (Fin n)) :=
            hN_eq ▸ (G.mem_neighborFinset v u1).mpr hvu1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu1N
          rcases hu1N with h | h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd (h ▸ hdu1).symm hcd
          · exact absurd (h ▸ hdu1) (G.loopless.irrefl _)
        have hu2' : u2 = a0 ∨ u2 = b1 := by
          have hu2N : u2 ∈ ({a0, b1, c1, d1} : Finset (Fin n)) :=
            hN_eq ▸ (G.mem_neighborFinset v u2).mpr hvu2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu2N
          rcases hu2N with h | h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd (h ▸ hdu2).symm hcd
          · exact absurd (h ▸ hdu2) (G.loopless.irrefl _)
        have hdb1 : G.Adj d1 b1 := by
          rcases hu1' with rfl | rfl <;> rcases hu2' with rfl | rfl
          · exact absurd rfl hu12
          · exact hdu2
          · exact hdu1
          · exact absurd rfl hu12
        refine ⟨a0, c1, b1, d1, hac1_ne, hab1_ne, (Ne.symm hda), hbc1.symm, (Ne.symm hdc), (Ne.symm hdb),
          hva0, hvc1, hvb1, hvd1, hac1, hdb1.symm, ?_⟩
        rw [hN_eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind
    have hMne_pair : (p1, p2) ≠ (q1, q2) := fun h => h13 (Prod.mk.inj h).1
    have hres := link_no_matching_cover hM v {(p1, p2), (q1, q2)}
      (by rw [Finset.card_insert_of_notMem (by simp [hMne_pair]), Finset.card_singleton]; omega)
      (fun p hp => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact ⟨hvp1, hvp2, hp12⟩
        · exact ⟨hvq1, hvq2, hq12⟩)
      (fun p hp q hq hne => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · exact absurd rfl hne
        · exact ⟨h13, h14, h23, h24⟩
        · exact ⟨h13.symm, h23.symm, h14.symm, h24.symm⟩
        · exact absurd rfl hne)
      {p1, p2}
      (by rw [Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton,
            Finset.card_insert_of_notMem (by simp [hMne_pair]), Finset.card_singleton])
    rcases hres with ⟨x, y, hvx, hvy, hxy, hxS, hyS, _, hnotM⟩
    have hx' : x = q1 ∨ x = q2 := by
      have hxN : x ∈ ({p1, p2, q1, q2} : Finset (Fin n)) :=
        hN4 ▸ (G.mem_neighborFinset v x).mpr hvx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxN hxS
      rcases hxN with h | h | h | h
      · exact absurd h hxS.1
      · exact absurd h hxS.2
      · exact Or.inl h
      · exact Or.inr h
    have hy' : y = q1 ∨ y = q2 := by
      have hyN : y ∈ ({p1, p2, q1, q2} : Finset (Fin n)) :=
        hN4 ▸ (G.mem_neighborFinset v y).mpr hvy
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyN hyS
      rcases hyN with h | h | h | h
      · exact absurd h hyS.1
      · exact absurd h hyS.2
      · exact Or.inl h
      · exact Or.inr h
    have hne : x ≠ y := G.ne_of_adj hxy
    have hseq : s(x, y) = s(q1, q2) := by
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact absurd rfl hne
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hne
    exact hnotM (q1, q2) (by simp) hseq

private lemma deg5_no_adj_nonedges {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hM : MinimalHyp n G k) {v a b c : Fin n} (hdeg : G.degree v = 5)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnab : ¬ G.Adj a b) (hnac : ¬ G.Adj a c) : False := by
  have h3_sub : ({a, b, c} : Finset (Fin n)) ⊆ G.neighborFinset v := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact (G.mem_neighborFinset v _).mpr (by assumption)
  have h3_card : ({a, b, c} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have hrest_card : (G.neighborFinset v \ {a, b, c}).card = 2 := by
    rw [Finset.card_sdiff_of_subset h3_sub, SimpleGraph.card_neighborFinset_eq_degree, hdeg, h3_card]
  rcases Finset.card_eq_two.mp hrest_card with ⟨d, e, hde, hrest_eq⟩
  have hd_mem : d ∈ G.neighborFinset v \ {a, b, c} := by rw [hrest_eq]; simp
  have he_mem : e ∈ G.neighborFinset v \ {a, b, c} := by rw [hrest_eq]; simp
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
    not_or, not_or] at hd_mem he_mem
  rcases hd_mem with ⟨hvd', hda, hdb, hdc⟩
  rcases he_mem with ⟨hve', hea, heb, hec⟩
  have hvd : G.Adj v d := (G.mem_neighborFinset v d).mp hvd'
  have hve : G.Adj v e := (G.mem_neighborFinset v e).mp hve'
  have hN_eq : G.neighborFinset v = {a, b, c, d, e} := by
    ext x
    constructor
    · intro hx
      by_cases hx3 : x ∈ ({a, b, c} : Finset (Fin n))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx3 ⊢; grind
      · have : x ∈ G.neighborFinset v \ {a, b, c} := Finset.mem_sdiff.mpr ⟨hx, hx3⟩
        rw [hrest_eq] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; grind
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;>
        exact (G.mem_neighborFinset v _).mpr (by assumption)
  have had : G.Adj a d := by
    rcases link_min_deg_ge_2 hM hva with ⟨u1, u2, hu12, hvu1, hvu2, hau1, hau2⟩
    have hde_of : ∀ u : Fin n, G.Adj v u → G.Adj a u → u = d ∨ u = e := by
      intro u hvu hau
      have huN : u ∈ ({a, b, c, d, e} : Finset (Fin n)) := hN_eq ▸ (G.mem_neighborFinset v u).mpr hvu
      simp only [Finset.mem_insert, Finset.mem_singleton] at huN
      rcases huN with rfl | rfl | rfl | rfl | rfl
      · exact absurd hau (G.loopless.irrefl _)
      · exact absurd hau hnab
      · exact absurd hau hnac
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hde_of u1 hvu1 hau1 with rfl | rfl <;> rcases hde_of u2 hvu2 hau2 with rfl | rfl
    · exact absurd rfl hu12
    · exact hau1
    · exact hau2
    · exact absurd rfl hu12
  have hmem_abc : ∀ x : Fin n, G.Adj v x → x ∉ ({d, e} : Finset (Fin n)) → x = a ∨ x = b ∨ x = c := by
    intro x hvx hxS
    have hxN : x ∈ ({a, b, c, d, e} : Finset (Fin n)) := hN_eq ▸ (G.mem_neighborFinset v x).mpr hvx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxN hxS
    rcases hxN with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd h hxS.1
    · exact absurd h hxS.2
  by_cases hbc_adj : G.Adj b c
  · have hMne : (b, c) ≠ (a, d) := fun h => hab (Prod.mk.inj h).1.symm
    have hres := link_no_matching_cover hM v {(b, c), (a, d)}
      (by rw [Finset.card_insert_of_notMem (by simp [hMne]), Finset.card_singleton]; omega)
      (fun p hp => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact ⟨hvb, hvc, hbc_adj⟩
        · exact ⟨hva, hvd, had⟩)
      (fun p hp q hq hne => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · exact absurd rfl hne
        · exact ⟨(Ne.symm hab), (Ne.symm hdb), (Ne.symm hac), (Ne.symm hdc)⟩
        · exact ⟨hab, hac, hdb, hdc⟩
        · exact absurd rfl hne)
      {d, e}
      (by rw [Finset.card_insert_of_notMem (by simp [hde]), Finset.card_singleton,
            Finset.card_insert_of_notMem (by simp [hMne]), Finset.card_singleton])
    rcases hres with ⟨x, y, hvx, hvy, hxy, hxS, hyS, _, hnotM⟩
    have hx' := hmem_abc x hvx hxS
    have hy' := hmem_abc y hvy hyS
    have hseq : s(x, y) = s(b, c) := by
      rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
      · exact absurd hxy (G.loopless.irrefl _)
      · exact absurd hxy hnab
      · exact absurd hxy hnac
      · exact absurd hxy.symm hnab
      · exact absurd hxy (G.loopless.irrefl _)
      · rfl
      · exact absurd hxy.symm hnac
      · exact Sym2.eq_swap
      · exact absurd hxy (G.loopless.irrefl _)
    exact hnotM (b, c) (by simp) hseq
  · have hbe : G.Adj b e := by
      rcases link_min_deg_ge_2 hM hvb with ⟨u1, u2, hu12, hvu1, hvu2, hbu1, hbu2⟩
      have hde_of : ∀ u : Fin n, G.Adj v u → G.Adj b u → u = d ∨ u = e := by
        intro u hvu hbu
        have huN : u ∈ ({a, b, c, d, e} : Finset (Fin n)) := hN_eq ▸ (G.mem_neighborFinset v u).mpr hvu
        simp only [Finset.mem_insert, Finset.mem_singleton] at huN
        rcases huN with rfl | rfl | rfl | rfl | rfl
        · exact absurd hbu.symm hnab
        · exact absurd hbu (G.loopless.irrefl _)
        · exact absurd hbu hbc_adj
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hde_of u1 hvu1 hbu1 with rfl | rfl <;> rcases hde_of u2 hvu2 hbu2 with rfl | rfl
      · exact absurd rfl hu12
      · exact hbu2
      · exact hbu1
      · exact absurd rfl hu12
    have hMne : (a, d) ≠ (b, e) := fun h => hab (Prod.mk.inj h).1
    have hres := link_no_matching_cover hM v {(a, d), (b, e)}
      (by rw [Finset.card_insert_of_notMem (by simp [hMne]), Finset.card_singleton]; omega)
      (fun p hp => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact ⟨hva, hvd, had⟩
        · exact ⟨hvb, hve, hbe⟩)
      (fun p hp q hq hne => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · exact absurd rfl hne
        · exact ⟨hab, (Ne.symm hea), hdb, hde⟩
        · exact ⟨(Ne.symm hab), (Ne.symm hdb), hea, hde.symm⟩
        · exact absurd rfl hne)
      {d, e}
      (by rw [Finset.card_insert_of_notMem (by simp [hde]), Finset.card_singleton,
            Finset.card_insert_of_notMem (by simp [hMne]), Finset.card_singleton])
    rcases hres with ⟨x, y, hvx, hvy, hxy, hxS, hyS, _, _⟩
    have hx' := hmem_abc x hvx hxS
    have hy' := hmem_abc y hvy hyS
    rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
    · exact G.loopless.irrefl _ hxy
    · exact hnab hxy
    · exact hnac hxy
    · exact hnab hxy.symm
    · exact G.loopless.irrefl _ hxy
    · exact hbc_adj hxy
    · exact hnac hxy.symm
    · exact hbc_adj hxy.symm
    · exact G.loopless.irrefl _ hxy

private lemma deg5_at_most_one_nonedge {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hM : MinimalHyp n G k) {v : Fin n} (hdeg : G.degree v = 5) :
    ∀ a b c d : Fin n,
      G.Adj v a → G.Adj v b → G.Adj v c → G.Adj v d →
      a ≠ b → c ≠ d → ¬ G.Adj a b → ¬ G.Adj c d → s(a, b) = s(c, d) := by
  intro a b c d hva hvb hvc hvd hab hcd hnab hncd
  by_contra hne_s
  by_cases hac : a = c
  · subst hac
    have hbd : b ≠ d := fun h => hne_s (by rw [h])
    exact deg5_no_adj_nonedges hM hdeg hva hvb hvd hab hcd hbd hnab hncd
  by_cases had : a = d
  · subst had
    have hbc : b ≠ c := fun h => hne_s (by rw [h, Sym2.eq_swap])
    exact deg5_no_adj_nonedges hM hdeg hva hvb hvc hab hcd.symm hbc hnab (fun h => hncd h.symm)
  by_cases hbc : b = c
  · subst hbc
    exact deg5_no_adj_nonedges hM hdeg hvb hva hvd (Ne.symm hab) hcd had (fun h => hnab h.symm) hncd
  by_cases hbd : b = d
  · subst hbd
    exact deg5_no_adj_nonedges hM hdeg hvb hva hvc (Ne.symm hab) hcd.symm hac
      (fun h => hnab h.symm) (fun h => hncd h.symm)
  have h4_sub : ({a, b, c, d} : Finset (Fin n)) ⊆ G.neighborFinset v := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact (G.mem_neighborFinset v _).mpr (by assumption)
  have h4_card : ({a, b, c, d} : Finset (Fin n)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
  have he_card : (G.neighborFinset v \ {a, b, c, d}).card = 1 := by
    rw [Finset.card_sdiff_of_subset h4_sub, SimpleGraph.card_neighborFinset_eq_degree, hdeg, h4_card]
  rcases Finset.card_eq_one.mp he_card with ⟨e, he_eq⟩
  have he_mem : e ∈ G.neighborFinset v \ {a, b, c, d} := by rw [he_eq]; simp
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_singleton, not_or, not_or, not_or] at he_mem
  rcases he_mem with ⟨hve', hea, heb, hec, hed⟩
  have hve : G.Adj v e := (G.mem_neighborFinset v e).mp hve'
  have hN_eq : G.neighborFinset v = {a, b, c, d, e} := by
    ext x
    constructor
    · intro hx
      by_cases hx4 : x ∈ ({a, b, c, d} : Finset (Fin n))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx4 ⊢; grind
      · have : x ∈ G.neighborFinset v \ {a, b, c, d} := Finset.mem_sdiff.mpr ⟨hx, hx4⟩
        rw [he_eq, Finset.mem_singleton] at this
        simp [this]
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;>
        exact (G.mem_neighborFinset v _).mpr (by assumption)
  have hadj : ∀ x y : Fin n, G.Adj v x → G.Adj v y → x ≠ y →
      s(x, y) ≠ s(a, b) → s(x, y) ≠ s(c, d) → G.Adj x y := by
    intro x y hvx hvy hxy h1 h2
    by_contra hnxy
    by_cases hx_ab : x = a ∨ x = b
    · rcases hx_ab with rfl | rfl
      · have hyb : y ≠ b := fun h => h1 (by rw [h])
        exact deg5_no_adj_nonedges hM hdeg hva hvb hvy hab hxy hyb.symm hnab hnxy
      · have hya : y ≠ a := fun h => h1 (by rw [h, Sym2.eq_swap])
        exact deg5_no_adj_nonedges hM hdeg hvb hva hvy (Ne.symm hab) hxy hya.symm
          (fun h => hnab h.symm) hnxy
    by_cases hy_ab : y = a ∨ y = b
    · rcases hy_ab with rfl | rfl
      · have hxb : x ≠ b := fun h => h1 (by rw [h, Sym2.eq_swap])
        exact deg5_no_adj_nonedges hM hdeg hva hvb hvx hab hxy.symm hxb.symm hnab
          (fun h => hnxy h.symm)
      · have hxa : x ≠ a := fun h => h1 (by rw [h])
        exact deg5_no_adj_nonedges hM hdeg hvb hva hvx (Ne.symm hab) hxy.symm hxa.symm
          (fun h => hnab h.symm) (fun h => hnxy h.symm)
    by_cases hx_cd : x = c ∨ x = d
    · rcases hx_cd with rfl | rfl
      · have hyd : y ≠ d := fun h => h2 (by rw [h])
        exact deg5_no_adj_nonedges hM hdeg hvc hvd hvy hcd hxy hyd.symm hncd hnxy
      · have hyc : y ≠ c := fun h => h2 (by rw [h, Sym2.eq_swap])
        exact deg5_no_adj_nonedges hM hdeg hvd hvc hvy hcd.symm hxy hyc.symm
          (fun h => hncd h.symm) hnxy
    by_cases hy_cd : y = c ∨ y = d
    · rcases hy_cd with rfl | rfl
      · have hxd : x ≠ d := fun h => h2 (by rw [h, Sym2.eq_swap])
        exact deg5_no_adj_nonedges hM hdeg hvc hvd hvx hcd hxy.symm hxd.symm hncd
          (fun h => hnxy h.symm)
      · have hxc : x ≠ c := fun h => h2 (by rw [h])
        exact deg5_no_adj_nonedges hM hdeg hvd hvc hvx hcd.symm hxy.symm hxc.symm
          (fun h => hncd h.symm) (fun h => hnxy h.symm)
    have hxN : x ∈ ({a, b, c, d, e} : Finset (Fin n)) := hN_eq ▸ (G.mem_neighborFinset v x).mpr hvx
    have hyN : y ∈ ({a, b, c, d, e} : Finset (Fin n)) := hN_eq ▸ (G.mem_neighborFinset v y).mpr hvy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxN hyN
    have hxe : x = e := by grind
    have hye : y = e := by grind
    exact hxy (hxe.trans hye.symm)
  have hac_e : G.Adj a c := hadj a c hva hvc hac (by rw [ne_eq, Sym2.eq_iff]; grind) (by rw [ne_eq, Sym2.eq_iff]; grind)
  have had_e : G.Adj a d := hadj a d hva hvd had (by rw [ne_eq, Sym2.eq_iff]; grind) (by rw [ne_eq, Sym2.eq_iff]; grind)
  have hae_e : G.Adj a e := hadj a e hva hve (Ne.symm hea) (by rw [ne_eq, Sym2.eq_iff]; grind) (by rw [ne_eq, Sym2.eq_iff]; grind)
  have hbc_e : G.Adj b c := hadj b c hvb hvc hbc (by rw [ne_eq, Sym2.eq_iff]; grind) (by rw [ne_eq, Sym2.eq_iff]; grind)
  have hbd_e : G.Adj b d := hadj b d hvb hvd hbd (by rw [ne_eq, Sym2.eq_iff]; grind) (by rw [ne_eq, Sym2.eq_iff]; grind)
  have hbe_e : G.Adj b e := hadj b e hvb hve (Ne.symm heb) (by rw [ne_eq, Sym2.eq_iff]; grind) (by rw [ne_eq, Sym2.eq_iff]; grind)
  have hce_e : G.Adj c e := hadj c e hvc hve (Ne.symm hec) (by rw [ne_eq, Sym2.eq_iff]; grind) (by rw [ne_eq, Sym2.eq_iff]; grind)
  have hde_e : G.Adj d e := hadj d e hvd hve (Ne.symm hed) (by rw [ne_eq, Sym2.eq_iff]; grind) (by rw [ne_eq, Sym2.eq_iff]; grind)
  have hva_ne : v ≠ a := G.ne_of_adj hva
  have hvb_ne : v ≠ b := G.ne_of_adj hvb
  have hvc_ne : v ≠ c := G.ne_of_adj hvc
  have hvd_ne : v ≠ d := G.ne_of_adj hvd
  have hve_ne : v ≠ e := G.ne_of_adj hve
  let t1 : Finset (Fin n) := {v, a, c}
  let t2 : Finset (Fin n) := {v, b, d}
  let t3 : Finset (Fin n) := {a, d, e}
  let t4 : Finset (Fin n) := {b, c, e}
  let P₀ : Finset (Finset (Fin n)) := {t1, t2, t3, t4}
  let X : Finset (Sym2 (Fin n)) :=
    {s(a, c), s(a, d), s(a, e), s(b, c), s(b, d), s(b, e), s(c, e), s(d, e)}
  have ht12 : t1 ≠ t2 := fun h => by
    have : a ∈ t2 := h ▸ (by simp [t1]); simp [t2, hva_ne.symm, hab, had] at this
  have ht13 : t1 ≠ t3 := fun h => by
    have : v ∈ t3 := h ▸ (by simp [t1]); simp [t3, hva_ne, hvd_ne, hve_ne] at this
  have ht14 : t1 ≠ t4 := fun h => by
    have : v ∈ t4 := h ▸ (by simp [t1]); simp [t4, hvb_ne, hvc_ne, hve_ne] at this
  have ht23 : t2 ≠ t3 := fun h => by
    have : v ∈ t3 := h ▸ (by simp [t2]); simp [t3, hva_ne, hvd_ne, hve_ne] at this
  have ht24 : t2 ≠ t4 := fun h => by
    have : v ∈ t4 := h ▸ (by simp [t2]); simp [t4, hvb_ne, hvc_ne, hve_ne] at this
  have ht34 : t3 ≠ t4 := fun h => by
    have : a ∈ t4 := h ▸ (by simp [t3]); simp [t4, hab, hac, (Ne.symm hea)] at this
  have hP₀_card : P₀.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [ht12, ht13, ht14]),
      Finset.card_insert_of_notMem (by simp [ht23, ht24]),
      Finset.card_insert_of_notMem (by simp [ht34]), Finset.card_singleton]
  have hX_card : X.card ≤ 2 * P₀.card := by
    rw [hP₀_card]
    have h1 := Finset.card_insert_le (s(a, c)) {s(a, d), s(a, e), s(b, c), s(b, d), s(b, e), s(c, e), s(d, e)}
    have h2 := Finset.card_insert_le (s(a, d)) {s(a, e), s(b, c), s(b, d), s(b, e), s(c, e), s(d, e)}
    have h3 := Finset.card_insert_le (s(a, e)) {s(b, c), s(b, d), s(b, e), s(c, e), s(d, e)}
    have h4 := Finset.card_insert_le (s(b, c)) {s(b, d), s(b, e), s(c, e), s(d, e)}
    have h5 := Finset.card_insert_le (s(b, d)) {s(b, e), s(c, e), s(d, e)}
    have h6 := Finset.card_insert_le (s(b, e)) {s(c, e), s(d, e)}
    have h7 := Finset.card_insert_le (s(c, e)) {s(d, e)}
    have h8 : ({s(d, e)} : Finset (Sym2 (Fin n))).card = 1 := Finset.card_singleton _
    change ({s(a, c), s(a, d), s(a, e), s(b, c), s(b, d), s(b, e), s(c, e), s(d, e)} : Finset _).card ≤ 2 * 4
    omega
  have hP₀_pack : IsPacking G P₀ := by
    refine ⟨?_, ?_⟩
    · intro t ht; simp only [P₀, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact isNClique3_triple hva hac_e hvc
      · exact isNClique3_triple hvb hbd_e hvd
      · exact isNClique3_triple had_e hde_e hae_e
      · exact isNClique3_triple hbc_e hce_e hbe_e
    · have hinter1 : ∀ s1 s2 : Finset (Fin n), ∀ w : Fin n, s1 ∩ s2 ⊆ {w} → (s1 ∩ s2).card ≤ 1 :=
        fun _ _ _ h => le_trans (Finset.card_le_card h) (by simp)
      have h12 : (t1 ∩ t2).card ≤ 1 := hinter1 t1 t2 v (fun x hx => by
        simp only [t1, t2, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx.1 with rfl | rfl | rfl
        · rfl
        · rcases hx.2 with h | h | h; exact absurd h hva_ne.symm; exact absurd h hab; exact absurd h had
        · rcases hx.2 with h | h | h; exact absurd h hvc_ne.symm; exact absurd h (Ne.symm hbc); exact absurd h hcd)
      have h13 : (t1 ∩ t3).card ≤ 1 := hinter1 t1 t3 a (fun x hx => by
        simp only [t1, t3, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx.1 with rfl | rfl | rfl
        · rcases hx.2 with h | h | h; exact absurd h hva_ne; exact absurd h hvd_ne; exact absurd h hve_ne
        · rfl
        · rcases hx.2 with h | h | h; exact absurd h (Ne.symm hac); exact absurd h hcd; exact absurd h (Ne.symm hec))
      have h14 : (t1 ∩ t4).card ≤ 1 := hinter1 t1 t4 c (fun x hx => by
        simp only [t1, t4, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx.1 with rfl | rfl | rfl
        · rcases hx.2 with h | h | h; exact absurd h hvb_ne; exact absurd h hvc_ne; exact absurd h hve_ne
        · rcases hx.2 with h | h | h; exact absurd h hab; exact absurd h hac; exact absurd h (Ne.symm hea)
        · rfl)
      have h23 : (t2 ∩ t3).card ≤ 1 := hinter1 t2 t3 d (fun x hx => by
        simp only [t2, t3, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx.1 with rfl | rfl | rfl
        · rcases hx.2 with h | h | h; exact absurd h hva_ne; exact absurd h hvd_ne; exact absurd h hve_ne
        · rcases hx.2 with h | h | h; exact absurd h (Ne.symm hab); exact absurd h hbd; exact absurd h (Ne.symm heb)
        · rfl)
      have h24 : (t2 ∩ t4).card ≤ 1 := hinter1 t2 t4 b (fun x hx => by
        simp only [t2, t4, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx.1 with rfl | rfl | rfl
        · rcases hx.2 with h | h | h; exact absurd h hvb_ne; exact absurd h hvc_ne; exact absurd h hve_ne
        · rfl
        · rcases hx.2 with h | h | h; exact absurd h (Ne.symm hbd); exact absurd h hcd.symm; exact absurd h (Ne.symm hed))
      have h34 : (t3 ∩ t4).card ≤ 1 := hinter1 t3 t4 e (fun x hx => by
        simp only [t3, t4, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx.1 with rfl | rfl | rfl
        · rcases hx.2 with h | h | h; exact absurd h hab; exact absurd h hac; exact absurd h (Ne.symm hea)
        · rcases hx.2 with h | h | h; exact absurd h (Ne.symm hbd); exact absurd h hcd.symm; exact absurd h (Ne.symm hed)
        · rfl)
      intro t ht u hu htu
      simp only [P₀, Finset.mem_insert, Finset.mem_singleton] at ht hu
      rcases ht with rfl | rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl | rfl
      · exact absurd rfl htu
      · exact h12
      · exact h13
      · exact h14
      · rw [Finset.inter_comm]; exact h12
      · exact absurd rfl htu
      · exact h23
      · exact h24
      · rw [Finset.inter_comm]; exact h13
      · rw [Finset.inter_comm]; exact h23
      · exact absurd rfl htu
      · exact h34
      · rw [Finset.inter_comm]; exact h14
      · rw [Finset.inter_comm]; exact h24
      · rw [Finset.inter_comm]; exact h34
      · exact absurd rfl htu
  have hNv_in_X : ∀ x y : Fin n, G.Adj v x → G.Adj v y → G.Adj x y → s(x, y) ∈ X := by
    intro x y hvx hvy hxy
    have hxN : x ∈ ({a, b, c, d, e} : Finset (Fin n)) := hN_eq ▸ (G.mem_neighborFinset v x).mpr hvx
    have hyN : y ∈ ({a, b, c, d, e} : Finset (Fin n)) := hN_eq ▸ (G.mem_neighborFinset v y).mpr hvy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxN hyN
    rcases hxN with hx | hx | hx | hx | hx <;> rcases hyN with hy | hy | hy | hy | hy
    all_goals rw [hx, hy] at hxy ⊢
    · exact absurd hxy (G.loopless.irrefl _)
    · exact absurd hxy hnab
    · simp [X]
    · simp [X]
    · simp [X]
    · exact absurd hxy.symm hnab
    · exact absurd hxy (G.loopless.irrefl _)
    · simp [X]
    · simp [X]
    · simp [X]
    · rw [Sym2.eq_swap]; simp [X]
    · rw [Sym2.eq_swap]; simp [X]
    · exact absurd hxy (G.loopless.irrefl _)
    · exact absurd hxy hncd
    · simp [X]
    · rw [Sym2.eq_swap]; simp [X]
    · rw [Sym2.eq_swap]; simp [X]
    · exact absurd hxy.symm hncd
    · exact absurd hxy (G.loopless.irrefl _)
    · simp [X]
    · rw [Sym2.eq_swap]; simp [X]
    · rw [Sym2.eq_swap]; simp [X]
    · rw [Sym2.eq_swap]; simp [X]
    · rw [Sym2.eq_swap]; simp [X]
    · exact absurd hxy (G.loopless.irrefl _)
  rcases no_reducible hM hP₀_pack (by omega) hX_card with ⟨t, ht, p, hp, hinter⟩
  have htG := isNClique3_deleteEdges_iff.mp ht
  rcases card_inter_ge_two_iff.mp hinter with ⟨x, hxt, y, hyt, hxy, hxp, hyp⟩
  have hnotX : s(x, y) ∉ X := htG.2 x hxt y hyt hxy
  have hxy_adj : G.Adj x y := htG.1.1 hxt hyt hxy
  have hv_mem : v ∈ t := by
    by_contra hnv
    have hxv : x ≠ v := fun h => hnv (h ▸ hxt)
    have hyv : y ≠ v := fun h => hnv (h ▸ hyt)
    have hx_in_Nv : G.Adj v x := by
      simp only [P₀, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;>
        simp only [t1, t2, t3, t4, Finset.mem_insert, Finset.mem_singleton] at hxp
      · rcases hxp with rfl | rfl | rfl; exact absurd rfl hxv; exact hva; exact hvc
      · rcases hxp with rfl | rfl | rfl; exact absurd rfl hxv; exact hvb; exact hvd
      · rcases hxp with rfl | rfl | rfl; exact hva; exact hvd; exact hve
      · rcases hxp with rfl | rfl | rfl; exact hvb; exact hvc; exact hve
    have hy_in_Nv : G.Adj v y := by
      simp only [P₀, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;>
        simp only [t1, t2, t3, t4, Finset.mem_insert, Finset.mem_singleton] at hyp
      · rcases hyp with rfl | rfl | rfl; exact absurd rfl hyv; exact hva; exact hvc
      · rcases hyp with rfl | rfl | rfl; exact absurd rfl hyv; exact hvb; exact hvd
      · rcases hyp with rfl | rfl | rfl; exact hva; exact hvd; exact hve
      · rcases hyp with rfl | rfl | rfl; exact hvb; exact hvc; exact hve
    exact hnotX (hNv_in_X x y hx_in_Nv hy_in_Nv hxy_adj)
  have hrest : (t.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv_mem, htG.1.2]
  rcases Finset.card_eq_two.mp hrest with ⟨u1, u2, hu12, hteq⟩
  have hu1 : u1 ∈ t.erase v := by rw [hteq]; simp
  have hu2 : u2 ∈ t.erase v := by rw [hteq]; simp
  rw [Finset.mem_erase] at hu1 hu2
  have hvu1 : G.Adj v u1 := htG.1.1 hv_mem hu1.2 hu1.1.symm
  have hvu2 : G.Adj v u2 := htG.1.1 hv_mem hu2.2 hu2.1.symm
  have hu12_adj : G.Adj u1 u2 := htG.1.1 hu1.2 hu2.2 hu12
  exact htG.2 u1 hu1.2 u2 hu2.2 hu12 (hNv_in_X u1 u2 hvu1 hvu2 hu12_adj)

private lemma deg6_no_indep3 {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hM : MinimalHyp n G k) {v a b c : Fin n} (hdeg : G.degree v = 6)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnab : ¬ G.Adj a b) (hnac : ¬ G.Adj a c) (hnbc : ¬ G.Adj b c) : False := by
  have h3_sub : ({a, b, c} : Finset (Fin n)) ⊆ G.neighborFinset v := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact (G.mem_neighborFinset v _).mpr (by assumption)
  have h3_card : ({a, b, c} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have hrest_card : (G.neighborFinset v \ {a, b, c}).card = 3 := by
    rw [Finset.card_sdiff_of_subset h3_sub, SimpleGraph.card_neighborFinset_eq_degree, hdeg, h3_card]
  rcases Finset.card_eq_three.mp hrest_card with ⟨d, e, f, hde, hdf, hef, hrest_eq⟩
  have hd_mem : d ∈ G.neighborFinset v \ {a, b, c} := by rw [hrest_eq]; simp
  have he_mem : e ∈ G.neighborFinset v \ {a, b, c} := by rw [hrest_eq]; simp
  have hf_mem : f ∈ G.neighborFinset v \ {a, b, c} := by rw [hrest_eq]; simp
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
    not_or, not_or] at hd_mem he_mem hf_mem
  rcases hd_mem with ⟨hvd', hda, hdb, hdc⟩
  rcases he_mem with ⟨hve', hea, heb, hec⟩
  rcases hf_mem with ⟨hvf', hfa, hfb, hfc⟩
  have hvd : G.Adj v d := (G.mem_neighborFinset v d).mp hvd'
  have hve : G.Adj v e := (G.mem_neighborFinset v e).mp hve'
  have hvf : G.Adj v f := (G.mem_neighborFinset v f).mp hvf'
  have hN_eq : G.neighborFinset v = {a, b, c, d, e, f} := by
    ext x
    constructor
    · intro hx
      by_cases hx3 : x ∈ ({a, b, c} : Finset (Fin n))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx3 ⊢; grind
      · have : x ∈ G.neighborFinset v \ {a, b, c} := Finset.mem_sdiff.mpr ⟨hx, hx3⟩
        rw [hrest_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; grind
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact (G.mem_neighborFinset v _).mpr (by assumption)
  have h2of3 : ∀ x : Fin n, G.Adj v x → (x = a ∨ x = b ∨ x = c) →
      (G.Adj x d ∧ G.Adj x e) ∨ (G.Adj x d ∧ G.Adj x f) ∨ (G.Adj x e ∧ G.Adj x f) := by
    intro x hvx hx
    rcases link_min_deg_ge_2 hM hvx with ⟨u1, u2, hu12, hvu1, hvu2, hxu1, hxu2⟩
    have hdef : ∀ u : Fin n, G.Adj v u → G.Adj x u → u = d ∨ u = e ∨ u = f := by
      intro u hvu hxu
      have huN : u ∈ ({a, b, c, d, e, f} : Finset (Fin n)) :=
        hN_eq ▸ (G.mem_neighborFinset v u).mpr hvu
      simp only [Finset.mem_insert, Finset.mem_singleton] at huN
      rcases huN with rfl | rfl | rfl | rfl | rfl | rfl
      · rcases hx with rfl | rfl | rfl
        · exact absurd hxu (G.loopless.irrefl _)
        · exact absurd hxu.symm hnab
        · exact absurd hxu.symm hnac
      · rcases hx with rfl | rfl | rfl
        · exact absurd hxu hnab
        · exact absurd hxu (G.loopless.irrefl _)
        · exact absurd hxu.symm hnbc
      · rcases hx with rfl | rfl | rfl
        · exact absurd hxu hnac
        · exact absurd hxu hnbc
        · exact absurd hxu (G.loopless.irrefl _)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases hdef u1 hvu1 hxu1 with rfl | rfl | rfl <;> rcases hdef u2 hvu2 hxu2 with rfl | rfl | rfl
    · exact absurd rfl hu12
    · exact Or.inl ⟨hxu1, hxu2⟩
    · exact Or.inr (Or.inl ⟨hxu1, hxu2⟩)
    · exact Or.inl ⟨hxu2, hxu1⟩
    · exact absurd rfl hu12
    · exact Or.inr (Or.inr ⟨hxu1, hxu2⟩)
    · exact Or.inr (Or.inl ⟨hxu2, hxu1⟩)
    · exact Or.inr (Or.inr ⟨hxu2, hxu1⟩)
    · exact absurd rfl hu12
  have hmem_abc : ∀ x : Fin n, G.Adj v x → x ∉ ({d, e, f} : Finset (Fin n)) →
      x = a ∨ x = b ∨ x = c := by
    intro x hvx hxS
    have hxN : x ∈ ({a, b, c, d, e, f} : Finset (Fin n)) := hN_eq ▸ (G.mem_neighborFinset v x).mpr hvx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxN hxS
    rcases hxN with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd h hxS.1
    · exact absurd h hxS.2.1
    · exact absurd h hxS.2.2
  have hno_abc_edge : ∀ x y : Fin n, (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) →
      ¬ G.Adj x y := by
    intro x y hx hy hxy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact G.loopless.irrefl _ hxy
    · exact hnab hxy
    · exact hnac hxy
    · exact hnab hxy.symm
    · exact G.loopless.irrefl _ hxy
    · exact hnbc hxy
    · exact hnac hxy.symm
    · exact hnbc hxy.symm
    · exact G.loopless.irrefl _ hxy
  have hkill3 : ∀ x1 x2 x3 : Fin n,
      ({x1, x2, x3} : Finset (Fin n)) = {d, e, f} →
      x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 →
      G.Adj a x1 → G.Adj b x2 → G.Adj c x3 → False := by
    intro x1 x2 x3 hset h12 h13 h23 hax1 hbx2 hcx3
    have hvx : ∀ y ∈ ({d, e, f} : Finset (Fin n)), G.Adj v y := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    have hnotabc : ∀ y ∈ ({d, e, f} : Finset (Fin n)), y ≠ a ∧ y ≠ b ∧ y ≠ c := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨hda, hdb, hdc⟩
      · exact ⟨hea, heb, hec⟩
      · exact ⟨hfa, hfb, hfc⟩
    have hx1_in : x1 ∈ ({d, e, f} : Finset (Fin n)) := hset ▸ by simp
    have hx2_in : x2 ∈ ({d, e, f} : Finset (Fin n)) := hset ▸ by simp
    have hx3_in : x3 ∈ ({d, e, f} : Finset (Fin n)) := hset ▸ by simp
    have hna1 := hnotabc x1 hx1_in
    have hna2 := hnotabc x2 hx2_in
    have hna3 := hnotabc x3 hx3_in
    have hp12 : (a, x1) ≠ (b, x2) := fun h => hab (Prod.mk.inj h).1
    have hp13 : (a, x1) ≠ (c, x3) := fun h => hac (Prod.mk.inj h).1
    have hp23 : (b, x2) ≠ (c, x3) := fun h => hbc (Prod.mk.inj h).1
    have hres := link_no_matching_cover hM v {(a, x1), (b, x2), (c, x3)}
      (by rw [Finset.card_insert_of_notMem (by simp [hp12, hp13]),
            Finset.card_insert_of_notMem (by simp [hp23]), Finset.card_singleton]; omega)
      (fun p hp => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨hva, hvx x1 hx1_in, hax1⟩
        · exact ⟨hvb, hvx x2 hx2_in, hbx2⟩
        · exact ⟨hvc, hvx x3 hx3_in, hcx3⟩)
      (fun p hp q hq hne => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact ⟨hab, hna2.1.symm, hna1.2.1, h12⟩
        · exact ⟨hac, hna3.1.symm, hna1.2.2, h13⟩
        · exact ⟨(Ne.symm hab), hna1.2.1.symm, hna2.1, h12.symm⟩
        · exact absurd rfl hne
        · exact ⟨hbc, hna3.2.1.symm, hna2.2.2, h23⟩
        · exact ⟨(Ne.symm hac), hna1.2.2.symm, hna3.1, h13.symm⟩
        · exact ⟨(Ne.symm hbc), hna2.2.2.symm, hna3.2.1, h23.symm⟩
        · exact absurd rfl hne)
      {d, e, f}
      (by rw [Finset.card_insert_of_notMem (by simp [hde, hdf]),
            Finset.card_insert_of_notMem (by simp [hef]), Finset.card_singleton,
            Finset.card_insert_of_notMem (by simp [hp12, hp13]),
            Finset.card_insert_of_notMem (by simp [hp23]), Finset.card_singleton])
    rcases hres with ⟨x, y, hvx', hvy', hxy, hxS, hyS, _, _⟩
    exact hno_abc_edge x y (hmem_abc x hvx' hxS) (hmem_abc y hvy' hyS) hxy
  have hkill2 : ∀ w s1 s2 : Fin n,
      ({w, s1, s2} : Finset (Fin n)) = {d, e, f} →
      w ≠ s1 → w ≠ s2 → s1 ≠ s2 →
      ¬ G.Adj a w → ¬ G.Adj b w → ¬ G.Adj c w →
      G.Adj a s1 → G.Adj b s2 → False := by
    intro w s1 s2 hset hw1 hw2 h12 hnaw hnbw hncw has1 hbs2
    have hs1_in : s1 ∈ ({d, e, f} : Finset (Fin n)) := hset ▸ by simp
    have hs2_in : s2 ∈ ({d, e, f} : Finset (Fin n)) := hset ▸ by simp
    have hvx : ∀ y ∈ ({d, e, f} : Finset (Fin n)), G.Adj v y := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    have hnotabc : ∀ y ∈ ({d, e, f} : Finset (Fin n)), y ≠ a ∧ y ≠ b ∧ y ≠ c := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨hda, hdb, hdc⟩
      · exact ⟨hea, heb, hec⟩
      · exact ⟨hfa, hfb, hfc⟩
    have hns1 := hnotabc s1 hs1_in
    have hns2 := hnotabc s2 hs2_in
    have hMne : (a, s1) ≠ (b, s2) := fun h => hab (Prod.mk.inj h).1
    have hres := link_no_matching_cover hM v {(a, s1), (b, s2)}
      (by rw [Finset.card_insert_of_notMem (by simp [hMne]), Finset.card_singleton]; omega)
      (fun p hp => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact ⟨hva, hvx s1 hs1_in, has1⟩
        · exact ⟨hvb, hvx s2 hs2_in, hbs2⟩)
      (fun p hp q hq hne => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · exact absurd rfl hne
        · exact ⟨hab, hns2.1.symm, hns1.2.1, h12⟩
        · exact ⟨(Ne.symm hab), hns1.2.1.symm, hns2.1, h12.symm⟩
        · exact absurd rfl hne)
      {s1, s2}
      (by rw [Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton,
            Finset.card_insert_of_notMem (by simp [hMne]), Finset.card_singleton])
    rcases hres with ⟨x, y, hvx', hvy', hxy, hxS, hyS, _, _⟩
    have hmem_abcw : ∀ z : Fin n, G.Adj v z → z ∉ ({s1, s2} : Finset (Fin n)) →
        (z = a ∨ z = b ∨ z = c) ∨ z = w := by
      intro z hvz hzS
      have hzN : z ∈ ({a, b, c, d, e, f} : Finset (Fin n)) :=
        hN_eq ▸ (G.mem_neighborFinset v z).mpr hvz
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzN hzS
      rcases hzN with h | h | h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr h))
      · have : z ∈ ({w, s1, s2} : Finset (Fin n)) := hset.symm ▸ (by simp [h])
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with hw | hs1 | hs2
        · exact Or.inr hw
        · exact absurd hs1 hzS.1
        · exact absurd hs2 hzS.2
      · have : z ∈ ({w, s1, s2} : Finset (Fin n)) := hset.symm ▸ (by simp [h])
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with hw | hs1 | hs2
        · exact Or.inr hw
        · exact absurd hs1 hzS.1
        · exact absurd hs2 hzS.2
      · have : z ∈ ({w, s1, s2} : Finset (Fin n)) := hset.symm ▸ (by simp [h])
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with hw | hs1 | hs2
        · exact Or.inr hw
        · exact absurd hs1 hzS.1
        · exact absurd hs2 hzS.2
    rcases hmem_abcw x hvx' hxS with hx | rfl <;> rcases hmem_abcw y hvy' hyS with hy | rfl
    · exact hno_abc_edge x y hx hy hxy
    · rcases hx with rfl | rfl | rfl; exact hnaw hxy; exact hnbw hxy; exact hncw hxy
    · rcases hy with rfl | rfl | rfl; exact hnaw hxy.symm; exact hnbw hxy.symm; exact hncw hxy.symm
    · exact G.loopless.irrefl _ hxy
  have ha2 := h2of3 a hva (Or.inl rfl)
  have hb2 := h2of3 b hvb (Or.inr (Or.inl rfl))
  have hc2 := h2of3 c hvc (Or.inr (Or.inr rfl))
  by_cases hnf : ¬ G.Adj a f ∧ ¬ G.Adj b f ∧ ¬ G.Adj c f
  · have had : G.Adj a d := by rcases ha2 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩; exact h; exact absurd h hnf.1; exact absurd h hnf.1
    have hbe : G.Adj b e := by rcases hb2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩; exact h; exact absurd h hnf.2.1; exact absurd h hnf.2.1
    exact hkill2 f d e (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; grind) hdf.symm hef.symm hde hnf.1 hnf.2.1 hnf.2.2 had hbe
  by_cases hne : ¬ G.Adj a e ∧ ¬ G.Adj b e ∧ ¬ G.Adj c e
  · have had : G.Adj a d := by rcases ha2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩; exact h; exact h; exact absurd h hne.1
    have hbf : G.Adj b f := by rcases hb2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩; exact absurd h hne.2.1; exact h; exact h
    exact hkill2 e d f (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; grind) hde.symm hef hdf hne.1 hne.2.1 hne.2.2 had hbf
  by_cases hnd : ¬ G.Adj a d ∧ ¬ G.Adj b d ∧ ¬ G.Adj c d
  · have hae : G.Adj a e := by rcases ha2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩; exact absurd h hnd.1; exact absurd h hnd.1; exact h
    have hbf : G.Adj b f := by rcases hb2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩; exact absurd h hnd.2.1; exact absurd h hnd.2.1; exact h
    exact hkill2 d e f rfl hde hdf hef hnd.1 hnd.2.1 hnd.2.2 hae hbf
  have hmatch3 : ∀ (p q r : Fin n) (hp : G.Adj p f)
      (hq : (G.Adj q d ∧ G.Adj q e) ∨ (G.Adj q d ∧ G.Adj q f) ∨ (G.Adj q e ∧ G.Adj q f))
      (hr : (G.Adj r d ∧ G.Adj r e) ∨ (G.Adj r d ∧ G.Adj r f) ∨ (G.Adj r e ∧ G.Adj r f)),
      (G.Adj p d ∨ G.Adj q d ∨ G.Adj r d) → (G.Adj p e ∨ G.Adj q e ∨ G.Adj r e) →
      ∃ x y z : Fin n, ({x, y, z} : Finset (Fin n)) = {d, e, f} ∧
        x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.Adj p x ∧ G.Adj q y ∧ G.Adj r z := by
    intro p q r hp hq hr hd_ex he_ex
    by_cases hqd : G.Adj q d
    · by_cases hre : G.Adj r e
      · exact ⟨f, d, e, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind,
          hdf.symm, hef.symm, hde, hp, hqd, hre⟩
      · have hrd : G.Adj r d := by rcases hr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩; exact h; exact h; exact absurd h hre
        have hrf : G.Adj r f := by rcases hr with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩; exact absurd h hre; exact h; exact h
        by_cases hqe : G.Adj q e
        · exact ⟨f, e, d, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind,
            hef.symm, hdf.symm, hde.symm, hp, hqe, hrd⟩
        · have hpe : G.Adj p e := by rcases he_ex with h | h | h; exact h; exact absurd h hqe; exact absurd h hre
          exact ⟨e, d, f, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind,
            hde.symm, hef, hdf, hpe, hqd, hrf⟩
    · have hqe : G.Adj q e := by rcases hq with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩; exact absurd h hqd; exact absurd h hqd; exact h
      have hqf : G.Adj q f := by rcases hq with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩; exact absurd h hqd; exact absurd h hqd; exact h
      by_cases hrd : G.Adj r d
      · exact ⟨f, e, d, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind,
          hef.symm, hdf.symm, hde.symm, hp, hqe, hrd⟩
      · have hre : G.Adj r e := by rcases hr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩; exact absurd h hrd; exact absurd h hrd; exact h
        have hpd : G.Adj p d := by rcases hd_ex with h | h | h; exact h; exact absurd h hqd; exact absurd h hrd
        exact ⟨d, f, e, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind,
          hdf, hde, hef.symm, hpd, hqf, hre⟩
  push Not at hnf hne hnd
  have hd_ex : G.Adj a d ∨ G.Adj b d ∨ G.Adj c d := by
    by_cases h1 : G.Adj a d; exact Or.inl h1
    by_cases h2 : G.Adj b d; exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (hnd h1 h2))
  have he_ex : G.Adj a e ∨ G.Adj b e ∨ G.Adj c e := by
    by_cases h1 : G.Adj a e; exact Or.inl h1
    by_cases h2 : G.Adj b e; exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (hne h1 h2))
  by_cases haf : G.Adj a f
  · rcases hmatch3 a b c haf hb2 hc2 hd_ex he_ex with ⟨x1, x2, x3, hset, h12, h13, h23, h1, h2, h3⟩
    exact hkill3 x1 x2 x3 hset h12 h13 h23 h1 h2 h3
  by_cases hbf : G.Adj b f
  · rcases hmatch3 b a c hbf ha2 hc2 (by grind) (by grind) with ⟨x2, x1, x3, hset, h21, h23, h13, h2, h1, h3⟩
    exact hkill3 x1 x2 x3 (by rw [← hset]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; grind)
      h21.symm h13 h23 h1 h2 h3
  · have hcf : G.Adj c f := hnf haf hbf
    rcases hmatch3 c a b hcf ha2 hb2 (by grind) (by grind) with ⟨x3, x1, x2, hset, h31, h32, h12, h3, h1, h2⟩
    exact hkill3 x1 x2 x3 (by rw [← hset]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; grind)
      h12 h31.symm h32.symm h1 h2 h3

private lemma deg6_no_adj_nonedges {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hM : MinimalHyp n G k) {v a b c : Fin n} (hdeg : G.degree v = 6)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnab : ¬ G.Adj a b) (hnac : ¬ G.Adj a c) : False := by
  have hbc_adj : G.Adj b c := by
    by_contra hnbc
    exact deg6_no_indep3 hM hdeg hva hvb hvc hab hac hbc hnab hnac hnbc
  have h3_sub : ({a, b, c} : Finset (Fin n)) ⊆ G.neighborFinset v := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact (G.mem_neighborFinset v _).mpr (by assumption)
  have h3_card : ({a, b, c} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have hrest_card : (G.neighborFinset v \ {a, b, c}).card = 3 := by
    rw [Finset.card_sdiff_of_subset h3_sub, SimpleGraph.card_neighborFinset_eq_degree, hdeg, h3_card]
  rcases Finset.card_eq_three.mp hrest_card with ⟨d, e, f, hde, hdf, hef, hrest_eq⟩
  have hd_mem : d ∈ G.neighborFinset v \ {a, b, c} := by rw [hrest_eq]; simp
  have he_mem : e ∈ G.neighborFinset v \ {a, b, c} := by rw [hrest_eq]; simp
  have hf_mem : f ∈ G.neighborFinset v \ {a, b, c} := by rw [hrest_eq]; simp
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
    not_or, not_or] at hd_mem he_mem hf_mem
  rcases hd_mem with ⟨hvd', hda, hdb, hdc⟩
  rcases he_mem with ⟨hve', hea, heb, hec⟩
  rcases hf_mem with ⟨hvf', hfa, hfb, hfc⟩
  have hvd : G.Adj v d := (G.mem_neighborFinset v d).mp hvd'
  have hve : G.Adj v e := (G.mem_neighborFinset v e).mp hve'
  have hvf : G.Adj v f := (G.mem_neighborFinset v f).mp hvf'
  have hN_eq : G.neighborFinset v = {a, b, c, d, e, f} := by
    ext x
    constructor
    · intro hx
      by_cases hx3 : x ∈ ({a, b, c} : Finset (Fin n))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx3 ⊢; grind
      · have : x ∈ G.neighborFinset v \ {a, b, c} := Finset.mem_sdiff.mpr ⟨hx, hx3⟩
        rw [hrest_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; grind
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact (G.mem_neighborFinset v _).mpr (by assumption)
  have hmem_abc : ∀ x : Fin n, G.Adj v x → x ∉ ({d, e, f} : Finset (Fin n)) →
      x = a ∨ x = b ∨ x = c := by
    intro x hvx hxS
    have hxN : x ∈ ({a, b, c, d, e, f} : Finset (Fin n)) := hN_eq ▸ (G.mem_neighborFinset v x).mpr hvx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxN hxS
    rcases hxN with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd h hxS.1
    · exact absurd h hxS.2.1
    · exact absurd h hxS.2.2
  have hkill_pm : ∀ u w1 w2 : Fin n,
      ({u, w1, w2} : Finset (Fin n)) = {d, e, f} →
      u ≠ w1 → u ≠ w2 → w1 ≠ w2 → G.Adj a u → G.Adj w1 w2 → False := by
    intro u w1 w2 hset hu1 hu2 h12 hau hw12
    have hvx : ∀ y ∈ ({d, e, f} : Finset (Fin n)), G.Adj v y := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    have hnotabc : ∀ y ∈ ({d, e, f} : Finset (Fin n)), y ≠ a ∧ y ≠ b ∧ y ≠ c := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨hda, hdb, hdc⟩
      · exact ⟨hea, heb, hec⟩
      · exact ⟨hfa, hfb, hfc⟩
    have hu_in : u ∈ ({d, e, f} : Finset (Fin n)) := hset ▸ by simp
    have hw1_in : w1 ∈ ({d, e, f} : Finset (Fin n)) := hset ▸ by simp
    have hw2_in : w2 ∈ ({d, e, f} : Finset (Fin n)) := hset ▸ by simp
    have hnu := hnotabc u hu_in
    have hnw1 := hnotabc w1 hw1_in
    have hnw2 := hnotabc w2 hw2_in
    have hp12 : (b, c) ≠ (a, u) := fun h => hab (Prod.mk.inj h).1.symm
    have hp13 : (b, c) ≠ (w1, w2) := fun h => hnw1.2.1 (Prod.mk.inj h).1.symm
    have hp23 : (a, u) ≠ (w1, w2) := fun h => hnw1.1 (Prod.mk.inj h).1.symm
    have hres := link_no_matching_cover hM v {(b, c), (a, u), (w1, w2)}
      (by rw [Finset.card_insert_of_notMem (by simp [hp12, hp13]),
            Finset.card_insert_of_notMem (by simp [hp23]), Finset.card_singleton]; omega)
      (fun p hp => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨hvb, hvc, hbc_adj⟩
        · exact ⟨hva, hvx u hu_in, hau⟩
        · exact ⟨hvx w1 hw1_in, hvx w2 hw2_in, hw12⟩)
      (fun p hp q hq hne => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact ⟨(Ne.symm hab), hnu.2.1.symm, (Ne.symm hac), hnu.2.2.symm⟩
        · exact ⟨hnw1.2.1.symm, hnw2.2.1.symm, hnw1.2.2.symm, hnw2.2.2.symm⟩
        · exact ⟨hab, hac, hnu.2.1, hnu.2.2⟩
        · exact absurd rfl hne
        · exact ⟨hnw1.1.symm, hnw2.1.symm, hu1, hu2⟩
        · exact ⟨hnw1.2.1, hnw1.2.2, hnw2.2.1, hnw2.2.2⟩
        · exact ⟨hnw1.1, hu1.symm, hnw2.1, hu2.symm⟩
        · exact absurd rfl hne)
      {d, e, f}
      (by rw [Finset.card_insert_of_notMem (by simp [hde, hdf]),
            Finset.card_insert_of_notMem (by simp [hef]), Finset.card_singleton,
            Finset.card_insert_of_notMem (by simp [hp12, hp13]),
            Finset.card_insert_of_notMem (by simp [hp23]), Finset.card_singleton])
    rcases hres with ⟨x, y, hvx', hvy', hxy, hxS, hyS, _, hnotM⟩
    have hx' := hmem_abc x hvx' hxS
    have hy' := hmem_abc y hvy' hyS
    have hseq : s(x, y) = s(b, c) := by
      rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
      · exact absurd hxy (G.loopless.irrefl _)
      · exact absurd hxy hnab
      · exact absurd hxy hnac
      · exact absurd hxy.symm hnab
      · exact absurd hxy (G.loopless.irrefl _)
      · rfl
      · exact absurd hxy.symm hnac
      · exact Sym2.eq_swap
      · exact absurd hxy (G.loopless.irrefl _)
    exact hnotM (b, c) (by simp) hseq
  obtain ⟨s1, s2, z, hset, hs12, hs1z, hs2z, has1, has2⟩ :
      ∃ s1 s2 z : Fin n, ({s1, s2, z} : Finset (Fin n)) = {d, e, f} ∧
        s1 ≠ s2 ∧ s1 ≠ z ∧ s2 ≠ z ∧ G.Adj a s1 ∧ G.Adj a s2 := by
    rcases link_min_deg_ge_2 hM hva with ⟨u1, u2, hu12, hvu1, hvu2, hau1, hau2⟩
    have hdef : ∀ u : Fin n, G.Adj v u → G.Adj a u → u = d ∨ u = e ∨ u = f := by
      intro u hvu hau
      have huN : u ∈ ({a, b, c, d, e, f} : Finset (Fin n)) :=
        hN_eq ▸ (G.mem_neighborFinset v u).mpr hvu
      simp only [Finset.mem_insert, Finset.mem_singleton] at huN
      rcases huN with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hau (G.loopless.irrefl _)
      · exact absurd hau hnab
      · exact absurd hau hnac
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases hdef u1 hvu1 hau1 with h1 | h1 | h1 <;> rcases hdef u2 hvu2 hau2 with h2 | h2 | h2
    · exact absurd (h1.trans h2.symm) hu12
    · exact ⟨d, e, f, rfl, hde, hdf, hef, h1 ▸ hau1, h2 ▸ hau2⟩
    · exact ⟨d, f, e, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind, hdf, hde, hef.symm, h1 ▸ hau1, h2 ▸ hau2⟩
    · exact ⟨d, e, f, rfl, hde, hdf, hef, h2 ▸ hau2, h1 ▸ hau1⟩
    · exact absurd (h1.trans h2.symm) hu12
    · exact ⟨e, f, d, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind, hef, hde.symm, hdf.symm, h1 ▸ hau1, h2 ▸ hau2⟩
    · exact ⟨d, f, e, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind, hdf, hde, hef.symm, h2 ▸ hau2, h1 ▸ hau1⟩
    · exact ⟨e, f, d, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind, hef, hde.symm, hdf.symm, h2 ▸ hau2, h1 ▸ hau1⟩
    · exact absurd (h1.trans h2.symm) hu12
  have hvs1 : G.Adj v s1 := by
    have : s1 ∈ ({d, e, f} : Finset (Fin n)) := hset ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl <;> assumption
  have hvs2 : G.Adj v s2 := by
    have : s2 ∈ ({d, e, f} : Finset (Fin n)) := hset ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl <;> assumption
  have hvz : G.Adj v z := by
    have : z ∈ ({d, e, f} : Finset (Fin n)) := hset ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl <;> assumption
  have hnotabc : ∀ y ∈ ({d, e, f} : Finset (Fin n)), y ≠ a ∧ y ≠ b ∧ y ≠ c := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨hda, hdb, hdc⟩
    · exact ⟨hea, heb, hec⟩
    · exact ⟨hfa, hfb, hfc⟩
  have hns1 := hnotabc s1 (hset ▸ by simp)
  have hns2 := hnotabc s2 (hset ▸ by simp)
  have hnz := hnotabc z (hset ▸ by simp)
  have hN_eq' : G.neighborFinset v = {a, b, c, s1, s2, z} := by
    rw [hN_eq]; ext x; have := Finset.ext_iff.mp hset x
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; grind
  have hns2z : ¬ G.Adj s2 z := fun h => hkill_pm s1 s2 z hset hs12 hs1z hs2z has1 h
  have hns1z : ¬ G.Adj s1 z :=
    fun h => hkill_pm s2 s1 z (by rw [← hset]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind) hs12.symm hs2z hs1z has2 h
  have hs12_adj : G.Adj s1 s2 := by
    by_contra hns12
    exact deg6_no_indep3 hM hdeg hvs1 hvs2 hvz hs12 hs1z hs2z hns12 hns1z hns2z
  have hnaz : ¬ G.Adj a z :=
    fun h => hkill_pm z s1 s2 (by rw [← hset]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind) hs1z.symm hs2z.symm hs12 h hs12_adj
  have hzb_zc : G.Adj z b ∧ G.Adj z c := by
    rcases link_min_deg_ge_2 hM hvz with ⟨u1, u2, hu12, hvu1, hvu2, hzu1, hzu2⟩
    have hbc_of : ∀ u : Fin n, G.Adj v u → G.Adj z u → u = b ∨ u = c := by
      intro u hvu hzu
      have huN : u ∈ ({a, b, c, s1, s2, z} : Finset (Fin n)) :=
        hN_eq' ▸ (G.mem_neighborFinset v u).mpr hvu
      simp only [Finset.mem_insert, Finset.mem_singleton] at huN
      rcases huN with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hzu.symm hnaz
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hzu.symm hns1z
      · exact absurd hzu.symm hns2z
      · exact absurd hzu (G.loopless.irrefl _)
    rcases hbc_of u1 hvu1 hzu1 with rfl | rfl <;> rcases hbc_of u2 hvu2 hzu2 with rfl | rfl
    · exact absurd rfl hu12
    · exact ⟨hzu1, hzu2⟩
    · exact ⟨hzu2, hzu1⟩
    · exact absurd rfl hu12
  have hkill_cross : ∀ p p' q q' : Fin n,
      ({p, p'} : Finset (Fin n)) = {b, c} → ({q, q'} : Finset (Fin n)) = {s1, s2} →
      p ≠ p' → q ≠ q' → G.Adj p q → False := by
    intro p p' q q' hbc_eq hs_eq hpp' hqq' hpq
    have hp_bc : p = b ∨ p = c := by
      have : p ∈ ({b, c} : Finset (Fin n)) := hbc_eq ▸ by simp
      simpa using this
    have hp'_bc : p' = b ∨ p' = c := by
      have : p' ∈ ({b, c} : Finset (Fin n)) := hbc_eq ▸ by simp
      simpa using this
    have hq_s : q = s1 ∨ q = s2 := by
      have : q ∈ ({s1, s2} : Finset (Fin n)) := hs_eq ▸ by simp
      simpa using this
    have hq'_s : q' = s1 ∨ q' = s2 := by
      have : q' ∈ ({s1, s2} : Finset (Fin n)) := hs_eq ▸ by simp
      simpa using this
    have hvp : G.Adj v p := by rcases hp_bc with rfl | rfl <;> assumption
    have hvp' : G.Adj v p' := by rcases hp'_bc with rfl | rfl <;> assumption
    have hvq : G.Adj v q := by rcases hq_s with rfl | rfl <;> assumption
    have hvq' : G.Adj v q' := by rcases hq'_s with rfl | rfl <;> assumption
    have haq' : G.Adj a q' := by rcases hq'_s with rfl | rfl <;> assumption
    have hp'z : G.Adj p' z := by rcases hp'_bc with rfl | rfl; exact hzb_zc.1.symm; exact hzb_zc.2.symm
    have hnq'z : ¬ G.Adj q' z := by rcases hq'_s with rfl | rfl <;> assumption
    have hpa : p ≠ a := by rcases hp_bc with rfl | rfl; exact (Ne.symm hab); exact (Ne.symm hac)
    have hp'a : p' ≠ a := by rcases hp'_bc with rfl | rfl; exact (Ne.symm hab); exact (Ne.symm hac)
    have hqa : q ≠ a := by rcases hq_s with rfl | rfl; exact hns1.1; exact hns2.1
    have hq'a : q' ≠ a := by rcases hq'_s with rfl | rfl; exact hns1.1; exact hns2.1
    have hqp : q ≠ p := by
      rcases hq_s with rfl | rfl <;> rcases hp_bc with rfl | rfl
      · exact hns1.2.1
      · exact hns1.2.2
      · exact hns2.2.1
      · exact hns2.2.2
    have hqp' : q ≠ p' := by
      rcases hq_s with rfl | rfl <;> rcases hp'_bc with rfl | rfl
      · exact hns1.2.1
      · exact hns1.2.2
      · exact hns2.2.1
      · exact hns2.2.2
    have hq'p : q' ≠ p := by
      rcases hq'_s with rfl | rfl <;> rcases hp_bc with rfl | rfl
      · exact hns1.2.1
      · exact hns1.2.2
      · exact hns2.2.1
      · exact hns2.2.2
    have hq'p' : q' ≠ p' := by
      rcases hq'_s with rfl | rfl <;> rcases hp'_bc with rfl | rfl
      · exact hns1.2.1
      · exact hns1.2.2
      · exact hns2.2.1
      · exact hns2.2.2
    have hzp : z ≠ p := by rcases hp_bc with rfl | rfl; exact hnz.2.1; exact hnz.2.2
    have hzp' : z ≠ p' := by rcases hp'_bc with rfl | rfl; exact hnz.2.1; exact hnz.2.2
    have hzq : z ≠ q := by rcases hq_s with rfl | rfl; exact hs1z.symm; exact hs2z.symm
    have hzq' : z ≠ q' := by rcases hq'_s with rfl | rfl; exact hs1z.symm; exact hs2z.symm
    have hm12 : (a, q') ≠ (p, q) := fun h => hpa (Prod.mk.inj h).1.symm
    have hm13 : (a, q') ≠ (p', z) := fun h => hp'a (Prod.mk.inj h).1.symm
    have hm23 : (p, q) ≠ (p', z) := fun h => hpp' (Prod.mk.inj h).1
    have hres := link_no_matching_cover hM v {(a, q'), (p, q), (p', z)}
      (by rw [Finset.card_insert_of_notMem (by simp [hm12, hm13]),
            Finset.card_insert_of_notMem (by simp [hm23]), Finset.card_singleton]; omega)
      (fun r hr => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · exact ⟨hva, hvq', haq'⟩
        · exact ⟨hvp, hvq, hpq⟩
        · exact ⟨hvp', hvz, hp'z⟩)
      (fun r hr s hs hne => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr hs
        rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact ⟨hpa.symm, hqa.symm, hq'p, hqq'.symm⟩
        · exact ⟨hp'a.symm, hnz.1.symm, hq'p', hzq'.symm⟩
        · exact ⟨hpa, hq'p.symm, hqa, hqq'⟩
        · exact absurd rfl hne
        · exact ⟨hpp', hzp.symm, hqp', hzq.symm⟩
        · exact ⟨hp'a, hq'p'.symm, hnz.1, hzq'⟩
        · exact ⟨hpp'.symm, hqp'.symm, hzp, hzq⟩
        · exact absurd rfl hne)
      {p, p', q}
      (by rw [Finset.card_insert_of_notMem (by simp [hpp', hqp.symm]),
            Finset.card_insert_of_notMem (by simp [hqp'.symm]), Finset.card_singleton,
            Finset.card_insert_of_notMem (by simp [hm12, hm13]),
            Finset.card_insert_of_notMem (by simp [hm23]), Finset.card_singleton])
    rcases hres with ⟨x, y, hvx', hvy', hxy, hxS, hyS, _, hnotM⟩
    have hN6 : G.neighborFinset v = {a, p, p', q, q', z} := by
      rw [hN_eq']; ext w
      have h1 := Finset.ext_iff.mp hbc_eq w
      have h2 := Finset.ext_iff.mp hs_eq w
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢; grind
    have hmem_aqz : ∀ w : Fin n, G.Adj v w → w ∉ ({p, p', q} : Finset (Fin n)) →
        w = a ∨ w = q' ∨ w = z := by
      intro w hvw hwS
      have hwN : w ∈ ({a, p, p', q, q', z} : Finset (Fin n)) :=
        hN6 ▸ (G.mem_neighborFinset v w).mpr hvw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwN hwS
      rcases hwN with h | h | h | h | h | h
      · exact Or.inl h
      · exact absurd h hwS.1
      · exact absurd h hwS.2.1
      · exact absurd h hwS.2.2
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hx' := hmem_aqz x hvx' hxS
    have hy' := hmem_aqz y hvy' hyS
    have hseq : s(x, y) = s(a, q') := by
      rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
      · exact absurd hxy (G.loopless.irrefl _)
      · rfl
      · exact absurd hxy hnaz
      · exact Sym2.eq_swap
      · exact absurd hxy (G.loopless.irrefl _)
      · exact absurd hxy hnq'z
      · exact absurd hxy.symm hnaz
      · exact absurd hxy.symm hnq'z
      · exact absurd hxy (G.loopless.irrefl _)
    exact hnotM (a, q') (by simp) hseq
  have hnb1 : ¬ G.Adj b s1 := fun h => hkill_cross b c s1 s2 rfl rfl hbc hs12 h
  have hnb2 : ¬ G.Adj b s2 := fun h => hkill_cross b c s2 s1 rfl (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind) hbc hs12.symm h
  have hnc1 : ¬ G.Adj c s1 := fun h => hkill_cross c b s1 s2 (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind) rfl (Ne.symm hbc) hs12 h
  have hnc2 : ¬ G.Adj c s2 :=
    fun h => hkill_cross c b s2 s1 (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind) (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind) (Ne.symm hbc) hs12.symm h
  rcases link_no_matching_cover hM v {(a, s1)} (by simp)
    (fun p hp => by simp only [Finset.mem_singleton] at hp; rw [hp]; exact ⟨hva, hvs1, has1⟩)
    (fun p hp q hq hne => by simp only [Finset.mem_singleton] at hp hq; exact absurd (hp.trans hq.symm) hne)
    {s2} (by simp) with ⟨x, y, hvx', hvy', hxy, hxS, hyS, ⟨p, hp, hxp⟩, hnotM⟩
  simp only [Finset.mem_singleton] at hp hxS hyS
  subst hp
  have hyN : y ∈ ({a, b, c, s1, s2, z} : Finset (Fin n)) :=
    hN_eq' ▸ (G.mem_neighborFinset v y).mpr hvy'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hyN
  rcases hxp with hx | hx <;> rcases hyN with hy | hy | hy | hy | hy | hy
  all_goals (rw [hx] at hxy hnotM; rw [hy] at hxy hyS hnotM; dsimp only at hxy hnotM)
  · exact G.loopless.irrefl _ hxy
  · exact hnab hxy
  · exact hnac hxy
  · exact hnotM (a, s1) (by simp) rfl
  · exact hyS rfl
  · exact hnaz hxy
  · exact hnotM (a, s1) (by simp) Sym2.eq_swap
  · exact hnb1 hxy.symm
  · exact hnc1 hxy.symm
  · exact G.loopless.irrefl _ hxy
  · exact hyS rfl
  · exact hns1z hxy

/- ============================================================
   Block 5: Explicit packing engine and Cases n <= 8
   ============================================================ -/

private def validTriList {n : ℕ} (L : List (Fin n × Fin n × Fin n)) : Bool :=
  L.all (fun t => decide (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)) &&
  L.Pairwise (fun t u =>
    let ts : List (Fin n) := [t.1, t.2.1, t.2.2]
    let us : List (Fin n) := [u.1, u.2.1, u.2.2]
    (ts.filter (fun x => us.contains x)).length ≤ 1)

private lemma validTriList_sound {n : ℕ} (L : List (Fin n × Fin n × Fin n))
    (hvalid : validTriList L = true) :
    (∀ t ∈ L, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) ∧
    L.Pairwise (fun t u =>
      (({t.1, t.2.1, t.2.2} : Finset (Fin n)) ∩ {u.1, u.2.1, u.2.2}).card ≤ 1) := by
  simp only [validTriList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hvalid
  refine ⟨hvalid.1, ?_⟩
  have haux : ∀ M : List (Fin n × Fin n × Fin n),
      (∀ t ∈ M, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) →
      M.Pairwise (fun t u =>
        ([t.1, t.2.1, t.2.2].filter (fun x => [u.1, u.2.1, u.2.2].contains x)).length ≤ 1) →
      M.Pairwise (fun t u =>
        (({t.1, t.2.1, t.2.2} : Finset (Fin n)) ∩ {u.1, u.2.1, u.2.2}).card ≤ 1) := by
    intro M hM1 hM2
    induction M with
    | nil => exact List.Pairwise.nil
    | cons t rest ih =>
      rw [List.pairwise_cons] at hM2 ⊢
      refine ⟨fun u hu => ?_, ih (fun x hx => hM1 x (List.mem_cons_of_mem _ hx)) hM2.2⟩
      have hlen := hM2.1 u hu
      have heq : (({t.1, t.2.1, t.2.2} : Finset (Fin n)) ∩ {u.1, u.2.1, u.2.2}) =
          (([t.1, t.2.1, t.2.2].filter (fun x => [u.1, u.2.1, u.2.2].contains x)).toFinset) := by
        ext x; simp
      rw [heq]
      exact le_trans (List.toFinset_card_le _) hlen
  exact haux L hvalid.1 hvalid.2

private lemma packing_from_perm {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hM : MinimalHyp n G k) (L : List (Fin n × Fin n × Fin n))
    (hvalid : validTriList L = true) (σ : Equiv.Perm (Fin n)) :
    (L.filter (fun t =>
      decide (G.Adj (σ t.1) (σ t.2.1) ∧ G.Adj (σ t.2.1) (σ t.2.2) ∧
        G.Adj (σ t.1) (σ t.2.2)))).length ≤ k := by
  rcases validTriList_sound L hvalid with ⟨_, hpw⟩
  let L' := L.filter (fun t =>
    decide (G.Adj (σ t.1) (σ t.2.1) ∧ G.Adj (σ t.2.1) (σ t.2.2) ∧
      G.Adj (σ t.1) (σ t.2.2)))
  let mkT : Fin n × Fin n × Fin n → Finset (Fin n) := fun t => {σ t.1, σ t.2.1, σ t.2.2}
  have hpw' : L'.Pairwise (fun t u => (mkT t ∩ mkT u).card ≤ 1) := by
    have hsub := hpw.filter (fun t =>
      decide (G.Adj (σ t.1) (σ t.2.1) ∧ G.Adj (σ t.2.1) (σ t.2.2) ∧
        G.Adj (σ t.1) (σ t.2.2)))
    refine hsub.imp (fun {t u} htu => ?_)
    have heq : mkT t ∩ mkT u =
        (({t.1, t.2.1, t.2.2} : Finset (Fin n)) ∩ {u.1, u.2.1, u.2.2}).image σ := by
      rw [Finset.image_inter _ _ σ.injective]
      simp [mkT, Finset.image_insert]
    rw [heq, Finset.card_image_of_injective _ σ.injective]
    exact htu
  have hcliq : ∀ t ∈ L', G.IsNClique 3 (mkT t) := by
    intro t ht
    have ht' := (List.mem_filter.mp ht).2
    simp only [decide_eq_true_eq] at ht'
    exact isNClique3_triple ht'.1 ht'.2.1 ht'.2.2
  have hpw_map : (L'.map mkT).Pairwise (fun s1 s2 => (s1 ∩ s2).card ≤ 1) :=
    List.pairwise_map.mpr hpw'
  have hnodup_map : (L'.map mkT).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine hpw'.imp_of_mem (fun {t u} _ hu hle heq => ?_)
    rw [heq, Finset.inter_self] at hle
    have := (hcliq u hu).2
    omega
  let T : Finset (Finset (Fin n)) := (L'.map mkT).toFinset
  have hTcard : T.card = L'.length := by
    rw [List.toFinset_card_of_nodup hnodup_map, List.length_map]
  rw [← hTcard]
  apply hM.hmax T
  refine ⟨?_, ?_⟩
  · intro s hs
    rcases List.mem_map.mp (List.mem_toFinset.mp hs) with ⟨t, ht, rfl⟩
    exact hcliq t ht
  · intro s hs u hu hsu
    rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hs) with ⟨i, hi, rfl⟩
    rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hu) with ⟨j, hj, rfl⟩
    have hij : i ≠ j := fun h => hsu (by subst h; rfl)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hpw_map i j hi hj hlt
    · rw [Finset.inter_comm]
      exact List.pairwise_iff_getElem.mp hpw_map j i hj hi hgt

-- Helper: bounding killed triangles in L under σ by counting non-edges hitting L!
private lemma packing_from_perm_sub {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hM : MinimalHyp n G k) (L : List (Fin n × Fin n × Fin n))
    (hvalid : validTriList L = true) (σ : Equiv.Perm (Fin n)) :
    L.length ≤ k + (L.filter (fun t =>
      !decide (G.Adj (σ t.1) (σ t.2.1) ∧ G.Adj (σ t.2.1) (σ t.2.2) ∧
        G.Adj (σ t.1) (σ t.2.2)))).length := by
  have h1 := packing_from_perm hM L hvalid σ
  have h2 := List.length_eq_length_filter_add (fun t : Fin n × Fin n × Fin n =>
    decide (G.Adj (σ t.1) (σ t.2.1) ∧ G.Adj (σ t.2.1) (σ t.2.2) ∧
      G.Adj (σ t.1) (σ t.2.2))) (l := L)
  omega

-- Helper: each missing edge hits at most 1 triangle in L (since L is edge-disjoint)!
private lemma killed_le_missing_edges {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (L : List (Fin n × Fin n × Fin n)) (hvalid : validTriList L = true)
    (σ : Equiv.Perm (Fin n))
    (M : Finset (Sym2 (Fin n)))
    (hM_cover : ∀ t ∈ L,
      ¬ (G.Adj (σ t.1) (σ t.2.1) ∧ G.Adj (σ t.2.1) (σ t.2.2) ∧ G.Adj (σ t.1) (σ t.2.2)) →
      s(t.1, t.2.1) ∈ M ∨ s(t.2.1, t.2.2) ∈ M ∨ s(t.1, t.2.2) ∈ M) :
    (L.filter (fun t =>
      !decide (G.Adj (σ t.1) (σ t.2.1) ∧ G.Adj (σ t.2.1) (σ t.2.2) ∧
        G.Adj (σ t.1) (σ t.2.2)))).length ≤ M.card := by
  rcases validTriList_sound L hvalid with ⟨hne, hpw⟩
  let bad := L.filter (fun t =>
    !decide (G.Adj (σ t.1) (σ t.2.1) ∧ G.Adj (σ t.2.1) (σ t.2.2) ∧
      G.Adj (σ t.1) (σ t.2.2)))
  have hnodup_bad : bad.Nodup := by
    rw [List.Nodup]
    refine (hpw.filter _).imp_of_mem (fun {t u} ht _ hle heq => ?_)
    subst heq
    have htL := (List.mem_filter.mp ht).1
    have h := hne t htL
    rw [Finset.inter_self, Finset.card_insert_of_notMem (by simp [h.1, h.2.1]),
      Finset.card_insert_of_notMem (by simp [h.2.2]), Finset.card_singleton] at hle
    omega
  have hchoose : ∀ t ∈ bad, ∃ e ∈ M,
      e = s(t.1, t.2.1) ∨ e = s(t.2.1, t.2.2) ∨ e = s(t.1, t.2.2) := by
    intro t ht
    rcases List.mem_filter.mp ht with ⟨htL, htb⟩
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at htb
    rcases hM_cover t htL htb with h | h | h
    · exact ⟨s(t.1, t.2.1), h, Or.inl rfl⟩
    · exact ⟨s(t.2.1, t.2.2), h, Or.inr (Or.inl rfl)⟩
    · exact ⟨s(t.1, t.2.2), h, Or.inr (Or.inr rfl)⟩
  classical
  let f : Fin n × Fin n × Fin n → Sym2 (Fin n) := fun t =>
    if h : t ∈ bad then (hchoose t h).choose else s(t.1, t.2.1)
  have hf_mem : ∀ t ∈ bad.toFinset, f t ∈ M := by
    intro t ht
    have ht' := List.mem_toFinset.mp ht
    simp only [f, dif_pos ht']
    exact (hchoose t ht').choose_spec.1
  have hf_inj : Set.InjOn f (bad.toFinset : Set (Fin n × Fin n × Fin n)) := by
    intro t ht u hu htu
    by_contra hne_tu
    have ht' := List.mem_toFinset.mp ht
    have hu' := List.mem_toFinset.mp hu
    have hft : f t = s(t.1, t.2.1) ∨ f t = s(t.2.1, t.2.2) ∨ f t = s(t.1, t.2.2) := by
      simp only [f, dif_pos ht']; exact (hchoose t ht').choose_spec.2
    have hfu : f u = s(u.1, u.2.1) ∨ f u = s(u.2.1, u.2.2) ∨ f u = s(u.1, u.2.2) := by
      simp only [f, dif_pos hu']; exact (hchoose u hu').choose_spec.2
    rw [← htu] at hfu
    -- Any shared edge means t and u share 2 vertices!
    have hshare : ∀ {x y : Fin n}, x ≠ y →
        x ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin n)) → y ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin n)) →
        x ∈ ({u.1, u.2.1, u.2.2} : Finset (Fin n)) → y ∈ ({u.1, u.2.1, u.2.2} : Finset (Fin n)) →
        False := by
      intro x y hxy hxt hyt hxu hyu
      have hge2 : 2 ≤ (({t.1, t.2.1, t.2.2} : Finset (Fin n)) ∩ {u.1, u.2.1, u.2.2}).card :=
        card_inter_ge_two_iff.mpr ⟨x, hxt, y, hyt, hxy, hxu, hyu⟩
      rcases List.mem_iff_getElem.mp ht' with ⟨i, hi, rfl⟩
      rcases List.mem_iff_getElem.mp hu' with ⟨j, hj, rfl⟩
      have hij : i ≠ j := fun h => hne_tu (by subst h; rfl)
      have hpw_bad := hpw.filter (fun t =>
        !decide (G.Adj (σ t.1) (σ t.2.1) ∧ G.Adj (σ t.2.1) (σ t.2.2) ∧
          G.Adj (σ t.1) (σ t.2.2)))
      have hle1 : (({bad[i].1, bad[i].2.1, bad[i].2.2} : Finset (Fin n)) ∩
          {bad[j].1, bad[j].2.1, bad[j].2.2}).card ≤ 1 := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact List.pairwise_iff_getElem.mp hpw_bad i j hi hj hlt
        · rw [Finset.inter_comm]
          exact List.pairwise_iff_getElem.mp hpw_bad j i hj hi hgt
      omega
    have ht_ne := hne t (List.mem_filter.mp ht').1
    have hkill_eq : ∀ {a b c d : Fin n}, a ≠ b →
        a ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin n)) → b ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin n)) →
        c ∈ ({u.1, u.2.1, u.2.2} : Finset (Fin n)) → d ∈ ({u.1, u.2.1, u.2.2} : Finset (Fin n)) →
        s(a, b) = s(c, d) → False := by
      intro a b c d hab hat hbt hcu hdu heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hshare hab hat hbt hcu hdu
      · exact hshare hab hat hbt hdu hcu
    rcases hft with h1 | h1 | h1 <;> rcases hfu with h2 | h2 | h2
    · exact hkill_eq ht_ne.1 (by simp) (by simp) (by simp) (by simp) (h1.symm.trans h2)
    · exact hkill_eq ht_ne.1 (by simp) (by simp) (by simp) (by simp) (h1.symm.trans h2)
    · exact hkill_eq ht_ne.1 (by simp) (by simp) (by simp) (by simp) (h1.symm.trans h2)
    · exact hkill_eq ht_ne.2.2 (by simp) (by simp) (by simp) (by simp) (h1.symm.trans h2)
    · exact hkill_eq ht_ne.2.2 (by simp) (by simp) (by simp) (by simp) (h1.symm.trans h2)
    · exact hkill_eq ht_ne.2.2 (by simp) (by simp) (by simp) (by simp) (h1.symm.trans h2)
    · exact hkill_eq ht_ne.2.1 (by simp) (by simp) (by simp) (by simp) (h1.symm.trans h2)
    · exact hkill_eq ht_ne.2.1 (by simp) (by simp) (by simp) (by simp) (h1.symm.trans h2)
    · exact hkill_eq ht_ne.2.1 (by simp) (by simp) (by simp) (by simp) (h1.symm.trans h2)
  calc bad.length = bad.toFinset.card := (List.toFinset_card_of_nodup hnodup_bad).symm
    _ = (bad.toFinset.image f).card := (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ M.card := Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)

/- ============================================================
   Block 5b: Missing edges, permutation builder, and Cases n <= 8
   ============================================================ -/

private def missingEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (Sym2 (Fin n)) :=
  (⊤ : SimpleGraph (Fin n)).edgeFinset \ G.edgeFinset

private lemma mem_missingEdges {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u v : Fin n} :
    s(u, v) ∈ missingEdges G ↔ u ≠ v ∧ ¬ G.Adj u v := by
  simp [missingEdges]

private lemma card_edgeFinset_add_missing {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.edgeFinset.card + (missingEdges G).card = Nat.choose n 2 := by
  have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact G.ne_of_adj he
  have hdiff : (missingEdges G).card =
      (⊤ : SimpleGraph (Fin n)).edgeFinset.card - G.edgeFinset.card :=
    Finset.card_sdiff_of_subset hsub
  have hle : G.edgeFinset.card ≤ (⊤ : SimpleGraph (Fin n)).edgeFinset.card :=
    Finset.card_le_card hsub
  have htop : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = Nat.choose n 2 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  omega

private lemma exists_perm_of_inj {n : ℕ} (s : Finset (Fin n)) (f : Fin n → Fin n)
    (hinj : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y) :
    ∃ σ : Equiv.Perm (Fin n), ∀ x ∈ s, σ x = f x := by
  classical
  let t : Finset (Fin n) := s.image f
  have hcard : s.card = t.card := (Finset.card_image_of_injOn hinj).symm
  have hcompl : Fintype.card {x : Fin n // x ∉ s} = Fintype.card {y : Fin n // y ∉ t} := by
    have h1 : Fintype.card {x : Fin n // x ∉ s} = (Finset.univ \ s).card := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp
    have h2 : Fintype.card {y : Fin n // y ∉ t} = (Finset.univ \ t).card := by
      rw [Fintype.card_subtype]; congr 1; ext y; simp
    rw [h1, h2, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard]
  let g : {x : Fin n // x ∉ s} ≃ {y : Fin n // y ∉ t} := Fintype.equivOfCardEq hcompl
  let toFun : Fin n → Fin n := fun x => if hx : x ∈ s then f x else (g ⟨x, hx⟩).1
  have htoFun_inj : Function.Injective toFun := by
    intro x y hxy
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
    · simp only [toFun, dif_pos hx, dif_pos hy] at hxy
      exact hinj x hx y hy hxy
    · simp only [toFun, dif_pos hx, dif_neg hy] at hxy
      exact absurd (hxy ▸ Finset.mem_image_of_mem f hx) (g ⟨y, hy⟩).2
    · simp only [toFun, dif_neg hx, dif_pos hy] at hxy
      exact absurd (hxy.symm ▸ Finset.mem_image_of_mem f hy) (g ⟨x, hx⟩).2
    · simp only [toFun, dif_neg hx, dif_neg hy] at hxy
      have := g.injective (Subtype.ext hxy)
      exact congrArg Subtype.val this
  exact ⟨Equiv.ofBijective toFun ((Finite.injective_iff_bijective).mp htoFun_inj),
    fun x hx => by simp [toFun, dif_pos hx]⟩

private lemma exists_perm_from_nodup {n : ℕ} (keys vals : List (Fin n))
    (hlen : keys.length = vals.length) (hk : keys.Nodup) (hv : vals.Nodup) :
    ∃ σ : Equiv.Perm (Fin n), ∀ (i : ℕ) (hi : i < keys.length),
      σ (keys[i]) = vals[i]'(hlen ▸ hi) := by
  classical
  let f : Fin n → Fin n := fun x =>
    if h : x ∈ keys then vals[keys.idxOf x]'(by rw [← hlen]; exact List.idxOf_lt_length_iff.mpr h) else x
  have hf_at : ∀ (i : ℕ) (hi : i < keys.length), f (keys[i]) = vals[i]'(hlen ▸ hi) := by
    intro i hi
    have hmem : keys[i] ∈ keys := List.getElem_mem hi
    simp only [f, dif_pos hmem]
    have hidx : keys.idxOf (keys[i]) = i := List.Nodup.idxOf_getElem hk i hi
    simp [hidx]
  rcases exists_perm_of_inj keys.toFinset f (by
    intro x hx y hy hxy
    rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hx) with ⟨i, hi, rfl⟩
    rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hy) with ⟨j, hj, rfl⟩
    rw [hf_at i hi, hf_at j hj] at hxy
    have hij : i = j := (List.Nodup.getElem_inj_iff hv).mp hxy
    subst hij; rfl) with ⟨σ, hσ⟩
  exact ⟨σ, fun i hi => by rw [hσ (keys[i]) (List.mem_toFinset.mpr (List.getElem_mem hi)), hf_at i hi]⟩


private def eqPair {n : ℕ} (a b c d : Fin n) : Bool :=
  (a == c && b == d) || (a == d && b == c)

private lemma eqPair_eq_false_iff {n : ℕ} {a b c d : Fin n} :
    eqPair a b c d = false ↔ s(a, b) ≠ s(c, d) := by
  simp [eqPair]

private def unusedInTriList {n : ℕ} (L : List (Fin n × Fin n × Fin n))
    (U : List (Fin n × Fin n)) : Bool :=
  U.all (fun e => L.all (fun t =>
    !eqPair e.1 e.2 t.1 t.2.1 && !eqPair e.1 e.2 t.2.1 t.2.2 && !eqPair e.1 e.2 t.1 t.2.2))

private lemma packing_from_perm_avoid {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hM : MinimalHyp n G k) (L : List (Fin n × Fin n × Fin n))
    (hvalid : validTriList L = true) (U : List (Fin n × Fin n))
    (hU : unusedInTriList L U = true) (σ : Equiv.Perm (Fin n)) :
    L.length ≤ k +
      ((missingEdges G).image (Sym2.map σ.symm) \
        (U.map (fun e => s(e.1, e.2))).toFinset).card := by
  have hsub := packing_from_perm_sub hM L hvalid σ
  let M : Finset (Sym2 (Fin n)) :=
    (missingEdges G).image (Sym2.map σ.symm) \ (U.map (fun e => s(e.1, e.2))).toFinset
  have hU_not : ∀ e ∈ (U.map (fun p => s(p.1, p.2))).toFinset, ∀ t ∈ L,
      e ≠ s(t.1, t.2.1) ∧ e ≠ s(t.2.1, t.2.2) ∧ e ≠ s(t.1, t.2.2) := by
    intro e he t ht
    rcases List.mem_map.mp (List.mem_toFinset.mp he) with ⟨p, hp, rfl⟩
    simp only [unusedInTriList, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hU
    have h := hU p hp t ht
    exact ⟨eqPair_eq_false_iff.mp h.1.1, eqPair_eq_false_iff.mp h.1.2, eqPair_eq_false_iff.mp h.2⟩
  have hne_L := (validTriList_sound L hvalid).1
  have hcover : ∀ t ∈ L,
      ¬ (G.Adj (σ t.1) (σ t.2.1) ∧ G.Adj (σ t.2.1) (σ t.2.2) ∧ G.Adj (σ t.1) (σ t.2.2)) →
      s(t.1, t.2.1) ∈ M ∨ s(t.2.1, t.2.2) ∈ M ∨ s(t.1, t.2.2) ∈ M := by
    intro t ht hnot
    have hpull : ∀ {a b : Fin n}, a ≠ b → ¬ G.Adj (σ a) (σ b) →
        s(a, b) ∈ (missingEdges G).image (Sym2.map σ.symm) := by
      intro a b hab hnadj
      refine Finset.mem_image.mpr ⟨s(σ a, σ b), mem_missingEdges.mpr ⟨fun h => hab (σ.injective h), hnadj⟩, ?_⟩
      simp
    have hnotU1 : s(t.1, t.2.1) ∉ (U.map (fun p => s(p.1, p.2))).toFinset :=
      fun h => (hU_not _ h t ht).1 rfl
    have hnotU2 : s(t.2.1, t.2.2) ∉ (U.map (fun p => s(p.1, p.2))).toFinset :=
      fun h => (hU_not _ h t ht).2.1 rfl
    have hnotU3 : s(t.1, t.2.2) ∉ (U.map (fun p => s(p.1, p.2))).toFinset :=
      fun h => (hU_not _ h t ht).2.2 rfl
    by_cases h1 : G.Adj (σ t.1) (σ t.2.1)
    · by_cases h2 : G.Adj (σ t.2.1) (σ t.2.2)
      · have h3 : ¬ G.Adj (σ t.1) (σ t.2.2) := fun h3 => hnot ⟨h1, h2, h3⟩
        exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hpull (hne_L t ht).2.1 h3, hnotU3⟩))
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hpull (hne_L t ht).2.2 h2, hnotU2⟩))
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨hpull (hne_L t ht).1 h1, hnotU1⟩)
  have hk := killed_le_missing_edges L hvalid σ M hcover
  dsimp only [M] at hk
  omega

private lemma card_image_sym2_perm {n : ℕ} (S : Finset (Sym2 (Fin n))) (σ : Equiv.Perm (Fin n)) :
    (S.image (Sym2.map σ)).card = S.card := by
  apply Finset.card_image_of_injective
  intro e1 e2 h
  have h1 := congrArg (Sym2.map σ.symm) h
  simpa [Sym2.map_map] using h1

private lemma card_sdiff_ge_of_subset {α : Type*} [DecidableEq α] {A B C : Finset α}
    (hCA : C ⊆ A) (hCB : C ⊆ B) :
    (A \ B).card ≤ A.card - C.card := by
  have hsub : A \ B ⊆ A \ C := Finset.sdiff_subset_sdiff (Subset.refl _) hCB
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hCA] at h1
  exact h1

-- Every set of >= 5 edges inside a 5-vertex set A contains a 2-matching!
private lemma exists_two_matching_of_card5 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (hA : A.card = 5)
    (E : Finset (Sym2 (Fin n)))
    (hE_sub : ∀ e ∈ E, ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ e = s(u, v))
    (hE_card : 5 ≤ E.card) :
    ∃ a b c d : Fin n, a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ d ∈ A ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      s(a, b) ∈ E ∧ s(c, d) ∈ E := by
  by_contra hno
  push Not at hno
  have hEne : E.Nonempty := Finset.card_pos.mp (by omega)
  rcases hEne with ⟨e0, he0⟩
  rcases hE_sub e0 he0 with ⟨a, haA, b, hbA, hab, rfl⟩
  have hab_sub : ({a, b} : Finset (Fin n)) ⊆ A := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hrest_card : (A \ {a, b}).card = 3 := by
    rw [Finset.card_sdiff_of_subset hab_sub, hA,
      Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
  rcases Finset.card_eq_three.mp hrest_card with ⟨c, d, e, hcd, hce, hde, hrest_eq⟩
  have hc_m : c ∈ A \ {a, b} := hrest_eq ▸ by simp
  have hd_m : d ∈ A \ {a, b} := hrest_eq ▸ by simp
  have he_m : e ∈ A \ {a, b} := hrest_eq ▸ by simp
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc_m hd_m he_m
  rcases hc_m with ⟨hcA, hca, hcb⟩
  rcases hd_m with ⟨hdA, hda, hdb⟩
  rcases he_m with ⟨heA, hea, heb⟩
  have hA_eq : A = {a, b, c, d, e} := by
    ext x
    constructor
    · intro hx
      by_cases h2 : x ∈ ({a, b} : Finset (Fin n))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h2 ⊢; grind
      · have : x ∈ A \ {a, b} := Finset.mem_sdiff.mpr ⟨hx, h2⟩
        rw [hrest_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; grind
    · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  -- No edge in E lies inside {c, d, e}, and no pair of disjoint cross edges {s(a,x), s(b,y)} with x ≠ y!
  have hno_cde : ∀ x y : Fin n, x ∈ ({c, d, e} : Finset (Fin n)) → y ∈ ({c, d, e} : Finset (Fin n)) →
      x ≠ y → s(x, y) ∉ E := by
    intro x y hx hy hxy hmem
    have hxA : x ∈ A := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hyA : y ∈ A := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    have hxn : x ≠ a ∧ x ≠ b := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl; exact ⟨hca, hcb⟩; exact ⟨hda, hdb⟩; exact ⟨hea, heb⟩
    have hyn : y ≠ a ∧ y ≠ b := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl; exact ⟨hca, hcb⟩; exact ⟨hda, hdb⟩; exact ⟨hea, heb⟩
    exact hno a b x y haA hbA hxA hyA hab hxn.1.symm hyn.1.symm hxn.2.symm hyn.2.symm hxy he0 hmem
  have hno_cross : ∀ x y : Fin n, x ∈ ({c, d, e} : Finset (Fin n)) → y ∈ ({c, d, e} : Finset (Fin n)) →
      x ≠ y → ¬ (s(a, x) ∈ E ∧ s(b, y) ∈ E) := by
    intro x y hx hy hxy ⟨h1, h2⟩
    have hxA : x ∈ A := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hyA : y ∈ A := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    have hxn : x ≠ a ∧ x ≠ b := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl; exact ⟨hca, hcb⟩; exact ⟨hda, hdb⟩; exact ⟨hea, heb⟩
    have hyn : y ≠ a ∧ y ≠ b := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl; exact ⟨hca, hcb⟩; exact ⟨hda, hdb⟩; exact ⟨hea, heb⟩
    exact hno a x b y haA hxA hbA hyA hxn.1.symm hab hyn.1.symm hxn.2 hxy hyn.2.symm h1 h2
  -- Therefore E ⊆ {s(a,b), s(a,c), s(a,d), s(a,e), s(b,c), s(b,d), s(b,e)}!
  let Ea : Finset (Fin n) := ({c, d, e} : Finset (Fin n)).filter (fun x => s(a, x) ∈ E)
  let Eb : Finset (Fin n) := ({c, d, e} : Finset (Fin n)).filter (fun x => s(b, x) ∈ E)
  have hE_sub_union : E ⊆ {s(a, b)} ∪ Ea.image (fun x => s(a, x)) ∪ Eb.image (fun x => s(b, x)) := by
    intro f hf
    rcases hE_sub f hf with ⟨u, huA, v, hvA, huv, rfl⟩
    rw [hA_eq] at huA hvA
    simp only [Finset.mem_insert, Finset.mem_singleton] at huA hvA
    have hmem_a : ∀ x, x ∈ ({c, d, e} : Finset (Fin n)) → s(a, x) ∈ E →
        s(a, x) ∈ ({s(a, b)} ∪ Ea.image (fun y => s(a, y)) ∪ Eb.image (fun y => s(b, y)) : Finset _) := by
      intro x hx hax
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hax⟩, rfl⟩))
    have hmem_b : ∀ x, x ∈ ({c, d, e} : Finset (Fin n)) → s(b, x) ∈ E →
        s(b, x) ∈ ({s(a, b)} ∪ Ea.image (fun y => s(a, y)) ∪ Eb.image (fun y => s(b, y)) : Finset _) := by
      intro x hx hbx
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hbx⟩, rfl⟩)
    rcases huA with rfl | rfl | hu3 <;> rcases hvA with rfl | rfl | hv3
    · exact absurd rfl huv
    · simp
    · have hv' : v ∈ ({c, d, e} : Finset (Fin n)) := by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hv3
      exact hmem_a v hv' hf
    · rw [Sym2.eq_swap]; simp
    · exact absurd rfl huv
    · have hv' : v ∈ ({c, d, e} : Finset (Fin n)) := by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hv3
      exact hmem_b v hv' hf
    · have hu' : u ∈ ({c, d, e} : Finset (Fin n)) := by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hu3
      have hsw : s(u, v) = s(v, u) := Sym2.eq_swap
      rw [hsw] at hf ⊢; exact hmem_a u hu' hf
    · have hu' : u ∈ ({c, d, e} : Finset (Fin n)) := by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hu3
      have hsw : s(u, v) = s(v, u) := Sym2.eq_swap
      rw [hsw] at hf ⊢; exact hmem_b u hu' hf
    · have hu' : u ∈ ({c, d, e} : Finset (Fin n)) := by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hu3
      have hv' : v ∈ ({c, d, e} : Finset (Fin n)) := by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hv3
      exact absurd hf (hno_cde u v hu' hv' huv)
  have hcard_sum : E.card ≤ 1 + Ea.card + Eb.card := by
    calc E.card ≤ ({s(a, b)} ∪ Ea.image (fun x => s(a, x)) ∪ Eb.image (fun x => s(b, x))).card :=
          Finset.card_le_card hE_sub_union
      _ ≤ ({s(a, b)} ∪ Ea.image (fun x => s(a, x))).card + (Eb.image (fun x => s(b, x))).card :=
          Finset.card_union_le _ _
      _ ≤ ({s(a, b)} : Finset (Sym2 (Fin n))).card + (Ea.image (fun x => s(a, x))).card +
            (Eb.image (fun x => s(b, x))).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 1 + Ea.card + Eb.card := by
          have h1 := Finset.card_image_le (s := Ea) (f := fun x => s(a, x))
          have h2 := Finset.card_image_le (s := Eb) (f := fun x => s(b, x))
          simp only [Finset.card_singleton]; omega
  have hEa_le : Ea.card ≤ 3 := by
    have h1 : Ea.card ≤ ({c, d, e} : Finset (Fin n)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : ({c, d, e} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hcd, hce]),
        Finset.card_insert_of_notMem (by simp [hde]), Finset.card_singleton]
    omega
  have hEb_le : Eb.card ≤ 3 := by
    have h1 : Eb.card ≤ ({c, d, e} : Finset (Fin n)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : ({c, d, e} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hcd, hce]),
        Finset.card_insert_of_notMem (by simp [hde]), Finset.card_singleton]
    omega
  -- Since 5 ≤ 1 + Ea.card + Eb.card and Ea.card ≤ 3, Eb.card ≤ 3: BOTH Ea and Eb are nonempty,
  -- and at least one has size >= 2! Thus ∃ x ∈ Ea, y ∈ Eb with x ≠ y!
  have hEa_ne : Ea.Nonempty := Finset.card_pos.mp (by omega)
  have hEb_ne : Eb.Nonempty := Finset.card_pos.mp (by omega)
  rcases hEa_ne with ⟨x, hx⟩
  by_cases hEb2 : 2 ≤ Eb.card
  · rcases Finset.exists_mem_ne (by omega : 1 < Eb.card) x with ⟨y, hy, hyx⟩
    rw [Finset.mem_filter] at hx hy
    exact hno_cross x y hx.1 hy.1 hyx.symm ⟨hx.2, hy.2⟩
  · have hEa2 : 2 ≤ Ea.card := by omega
    rcases hEb_ne with ⟨y, hy⟩
    rcases Finset.exists_mem_ne (by omega : 1 < Ea.card) y with ⟨x', hx', hx'y⟩
    rw [Finset.mem_filter] at hx' hy
    exact hno_cross x' y hx'.1 hy.1 hx'y ⟨hx'.2, hy.2⟩

-- Explicit packings P6, P7, P8, P9, P13!
private def P6 : List (Fin 6 × Fin 6 × Fin 6) :=
  [(0, 2, 4), (0, 3, 5), (1, 2, 5), (1, 3, 4)]
private lemma valid_P6 : validTriList P6 = true := by decide

private def P7 : List (Fin 7 × Fin 7 × Fin 7) :=
  [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (1, 4, 6), (2, 3, 6), (2, 4, 5)]
private lemma valid_P7 : validTriList P7 = true := by decide

private def P8 : List (Fin 8 × Fin 8 × Fin 8) :=
  [(0, 2, 4), (1, 3, 5), (0, 3, 6), (1, 2, 7), (0, 5, 7), (1, 4, 6), (2, 5, 6), (3, 4, 7)]
private lemma valid_P8 : validTriList P8 = true := by decide
private def U8 : List (Fin 8 × Fin 8) := [(0, 1), (2, 3), (4, 5), (6, 7)]
private lemma unused_U8 : unusedInTriList P8 U8 = true := by decide

private def P9 : List (Fin 9 × Fin 9 × Fin 9) :=
  [(0, 1, 2), (3, 4, 5), (6, 7, 8), (0, 3, 6), (1, 4, 7), (2, 5, 8),
   (0, 4, 8), (1, 5, 6), (2, 3, 7), (0, 5, 7), (1, 3, 8), (2, 4, 6)]
private lemma valid_P9 : validTriList P9 = true := by decide

private def P9_sub1 : List (Fin 9 × Fin 9 × Fin 9) :=
  [(3, 4, 5), (6, 7, 8), (0, 3, 6), (1, 4, 7), (2, 5, 8),
   (0, 4, 8), (1, 5, 6), (2, 3, 7), (0, 5, 7), (1, 3, 8), (2, 4, 6)]
private lemma valid_P9_sub1 : validTriList P9_sub1 = true := by decide
private def U9_sub1 : List (Fin 9 × Fin 9) := [(0, 1), (0, 2), (1, 2)]
private lemma unused_U9_sub1 : unusedInTriList P9_sub1 U9_sub1 = true := by decide

private def P9_sub2 : List (Fin 9 × Fin 9 × Fin 9) :=
  [(3, 4, 5), (6, 7, 8), (1, 4, 7), (2, 5, 8),
   (0, 4, 8), (1, 5, 6), (2, 3, 7), (0, 5, 7), (1, 3, 8), (2, 4, 6)]
private lemma valid_P9_sub2 : validTriList P9_sub2 = true := by decide
private def U9_sub2 : List (Fin 9 × Fin 9) := [(0, 1), (0, 2), (1, 2), (0, 3), (0, 6), (3, 6)]
private lemma unused_U9_sub2 : unusedInTriList P9_sub2 U9_sub2 = true := by decide

private def P13 : List (Fin 10 × Fin 10 × Fin 10) :=
  [(0, 4, 6), (0, 5, 8), (0, 7, 9), (1, 2, 3), (1, 4, 7), (1, 5, 9), (1, 6, 8),
   (2, 4, 8), (2, 5, 7), (2, 6, 9), (3, 4, 9), (3, 5, 6), (3, 7, 8)]
private lemma valid_P13 : validTriList P13 = true := by decide
private def U13 : List (Fin 10 × Fin 10) := [(0, 1), (0, 2), (0, 3), (4, 5), (6, 7), (8, 9)]
private lemma unused_U13 : unusedInTriList P13 U13 = true := by decide

private def P13_no123 : List (Fin 10 × Fin 10 × Fin 10) :=
  [(0, 4, 6), (0, 5, 8), (0, 7, 9), (1, 4, 7), (1, 5, 9), (1, 6, 8),
   (2, 4, 8), (2, 5, 7), (2, 6, 9), (3, 4, 9), (3, 5, 6), (3, 7, 8)]
private lemma valid_P13_no123 : validTriList P13_no123 = true := by decide
private def U13_no123 : List (Fin 10 × Fin 10) :=
  [(0, 1), (0, 2), (0, 3), (4, 5), (6, 7), (8, 9), (1, 2), (1, 3), (2, 3)]
private lemma unused_U13_no123 : unusedInTriList P13_no123 U13_no123 = true := by decide

private def P13_no147 : List (Fin 10 × Fin 10 × Fin 10) :=
  [(0, 4, 6), (0, 5, 8), (0, 7, 9), (1, 2, 3), (1, 5, 9), (1, 6, 8),
   (2, 4, 8), (2, 5, 7), (2, 6, 9), (3, 4, 9), (3, 5, 6), (3, 7, 8)]
private lemma valid_P13_no147 : validTriList P13_no147 = true := by decide
private def U13_no147 : List (Fin 10 × Fin 10) :=
  [(0, 1), (0, 2), (0, 3), (4, 5), (6, 7), (8, 9), (1, 4), (1, 7), (4, 7)]
private lemma unused_U13_no147 : unusedInTriList P13_no147 U13_no147 = true := by decide

private def P12 : List (Fin 10 × Fin 10 × Fin 10) :=
  [(0, 5, 8), (0, 7, 9), (1, 2, 3), (1, 4, 7), (1, 5, 9), (1, 6, 8),
   (2, 4, 8), (2, 5, 7), (2, 6, 9), (3, 4, 9), (3, 5, 6), (3, 7, 8)]
private lemma valid_P12 : validTriList P12 = true := by decide
private def U12 : List (Fin 10 × Fin 10) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 6), (4, 5), (4, 6), (6, 7), (8, 9)]
private lemma unused_U12 : unusedInTriList P12 U12 = true := by decide

private def P12_no123 : List (Fin 10 × Fin 10 × Fin 10) :=
  [(0, 5, 8), (0, 7, 9), (1, 4, 7), (1, 5, 9), (1, 6, 8),
   (2, 4, 8), (2, 5, 7), (2, 6, 9), (3, 4, 9), (3, 5, 6), (3, 7, 8)]
private lemma valid_P12_no123 : validTriList P12_no123 = true := by decide
private def U12_no123 : List (Fin 10 × Fin 10) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 6), (4, 5), (4, 6), (6, 7), (8, 9), (1, 2), (1, 3), (2, 3)]
private lemma unused_U12_no123 : unusedInTriList P12_no123 U12_no123 = true := by decide

-- Missing-edge lower bound when a vertex has degree 5:
-- |E(G[N[v]])| >= 14, and remaining vertices have degree >= 5!
private lemma deg_le_pred {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    G.degree v ≤ n - 1 := by
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v x).mp hx)).symm, Finset.mem_univ _⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  calc (G.neighborFinset v).card ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
    _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

private lemma no_minimal_le_5 {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hM : MinimalHyp n G k) (hle : n ≤ 5) : False := by
  by_cases hn0 : n = 0
  · subst hn0
    rcases hM.hPD0 ∅ with ⟨T, hT, hTk⟩
    have hTe : T = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro t ht
      rcases isNClique3_exists_triple (hT.1 t ht) with ⟨a, _, _, _, _, _, _⟩
      exact Fin.elim0 a
    rw [hTe, Finset.card_empty, Finset.card_empty] at hTk
    have := hM.hk; omega
  · have hpos : 0 < n := by omega
    let v : Fin n := ⟨0, hpos⟩
    have h1 := deg_ge_5 hM v
    have h2 := deg_le_pred G v
    omega

private lemma no_minimal_6 {k : ℕ} {G : SimpleGraph (Fin 6)} [DecidableRel G.Adj]
    (hM : MinimalHyp 6 G k) : False := by
  have hbal := balanced_bipartition_bound hM 3 (by omega) (by omega)
  have hsum : 2 * G.edgeFinset.card = ∑ v : Fin 6, G.degree v :=
    (SimpleGraph.sum_degrees_eq_twice_card_edges G).symm
  have hdeg_all : ∀ v : Fin 6, G.degree v = 5 := fun v => by
    have h1 := deg_ge_5 hM v; have h2 := deg_le_pred G v; omega
  have hE : G.edgeFinset.card = 15 := by
    have : ∑ v : Fin 6, G.degree v = 30 := by
      rw [Finset.sum_congr rfl (fun v _ => hdeg_all v)]; decide
    omega
  have hm : (missingEdges G).card = 0 := by
    have := card_edgeFinset_add_missing G
    have hch : Nat.choose 6 2 = 15 := by decide
    omega
  have hp := packing_from_perm_avoid hM P6 valid_P6 [] (by decide) (Equiv.refl _)
  have hlen : P6.length = 4 := by decide
  have hdiff0 : ((missingEdges G).image (Sym2.map (Equiv.refl (Fin 6)).symm) \
      (([] : List (Fin 6 × Fin 6)).map (fun e => s(e.1, e.2))).toFinset).card ≤ 0 := by
    calc _ ≤ ((missingEdges G).image (Sym2.map (Equiv.refl (Fin 6)).symm)).card := Finset.card_le_card Finset.sdiff_subset
      _ = (missingEdges G).card := card_image_sym2_perm _ _
      _ = 0 := hm
  have hc1 : Nat.choose 6 3 = 20 := by decide
  have hc2 : Nat.choose 4 1 + Nat.choose 4 3 = 8 := by decide
  simp only [hc1, hc2, hE] at hbal
  omega

private lemma card_missing_in_deg5_closed {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hM : MinimalHyp n G k) {v : Fin n} (hdeg : G.degree v = 5) :
    ((missingEdges G).filter (fun e =>
      Sym2.lift ⟨fun x y => decide (x ∈ insert v (G.neighborFinset v) ∧ y ∈ insert v (G.neighborFinset v)),
        fun _ _ => by simp [and_comm]⟩ e)).card ≤ 1 := by
  refine Finset.card_le_one.mpr (fun e1 he1 e2 he2 => ?_)
  induction e1 using Sym2.ind with
  | _ a b =>
    induction e2 using Sym2.ind with
    | _ c d =>
      rw [Finset.mem_filter, mem_missingEdges] at he1 he2
      simp only [Sym2.lift_mk, decide_eq_true_eq, Finset.mem_insert] at he1 he2
      have hva : G.Adj v a := by
        rcases he1.2.1 with ha | h
        · rcases he1.2.2 with hb | hb
          · exact absurd (ha.trans hb.symm) he1.1.1
          · exact absurd (ha ▸ (G.mem_neighborFinset v b).mp hb) he1.1.2
        · exact (G.mem_neighborFinset v a).mp h
      have hvb : G.Adj v b := by
        rcases he1.2.2 with hb | h
        · exact absurd (hb ▸ hva.symm) he1.1.2
        · exact (G.mem_neighborFinset v b).mp h
      have hvc : G.Adj v c := by
        rcases he2.2.1 with hc | h
        · rcases he2.2.2 with hd | hd
          · exact absurd (hc.trans hd.symm) he2.1.1
          · exact absurd (hc ▸ (G.mem_neighborFinset v d).mp hd) he2.1.2
        · exact (G.mem_neighborFinset v c).mp h
      have hvd : G.Adj v d := by
        rcases he2.2.2 with hd | h
        · exact absurd (hd ▸ hvc.symm) he2.1.2
        · exact (G.mem_neighborFinset v d).mp h
      exact deg5_at_most_one_nonedge hM hdeg a b c d hva hvb hvc hvd he1.1.1 he2.1.1 he1.1.2 he2.1.2

private lemma no_minimal_7 {k : ℕ} {G : SimpleGraph (Fin 7)} [DecidableRel G.Adj]
    (hM : MinimalHyp 7 G k) : False := by
  have hbal := balanced_bipartition_bound hM 3 (by omega) (by omega)
  have hm_le2 : (missingEdges G).card ≤ 2 := by
    by_cases hall : ∀ v : Fin 7, 6 ≤ G.degree v
    · have hsum : 2 * G.edgeFinset.card = ∑ v : Fin 7, G.degree v :=
        (SimpleGraph.sum_degrees_eq_twice_card_edges G).symm
      have hge : 42 ≤ ∑ v : Fin 7, G.degree v := by
        calc 42 = ∑ _v : Fin 7, 6 := by decide
          _ ≤ ∑ v : Fin 7, G.degree v := Finset.sum_le_sum (fun v _ => hall v)
      have hadd := card_edgeFinset_add_missing G
      have hch : Nat.choose 7 2 = 21 := by decide
      omega
    · push Not at hall
      rcases hall with ⟨v, hv⟩
      have hdeg5 : G.degree v = 5 := by have := deg_ge_5 hM v; omega
      -- There is a unique vertex w outside N[v]!
      have hNv_card : (insert v (G.neighborFinset v)).card = 6 := by
        rw [Finset.card_insert_of_notMem (by simp),
          SimpleGraph.card_neighborFinset_eq_degree, hdeg5]
      have hw_card : ((Finset.univ : Finset (Fin 7)) \ insert v (G.neighborFinset v)).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hNv_card]
      rcases Finset.card_eq_one.mp hw_card with ⟨w, hw_eq⟩
      have hw_mem : w ∈ (Finset.univ : Finset (Fin 7)) \ insert v (G.neighborFinset v) := hw_eq ▸ by simp
      rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hw_mem
      have hw_ne_v : w ≠ v := hw_mem.2.1
      have hnv_w : ¬ G.Adj v w := fun h => hw_mem.2.2 ((G.mem_neighborFinset v w).mpr h)
      -- w has degree >= 5 and is not adj to v, so w is adj to ALL 5 vertices of N(v)!
      have hw_adj_N : ∀ u : Fin 7, G.Adj v u → G.Adj w u := by
        intro u hvu
        by_contra hnw
        have hsub : G.neighborFinset w ⊆ (G.neighborFinset v).erase u := by
          intro x hx
          have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp hx
          have hxu : x ≠ u := fun h => hnw (h ▸ hwx)
          have hxv : x ≠ v := fun h => hnv_w (h ▸ hwx.symm)
          have hxw : x ≠ w := (G.ne_of_adj hwx).symm
          have hxNv : x ∈ insert v (G.neighborFinset v) := by
            by_contra hnot
            have : x ∈ (Finset.univ : Finset (Fin 7)) \ insert v (G.neighborFinset v) :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
            rw [hw_eq, Finset.mem_singleton] at this
            exact hxw this
          rw [Finset.mem_insert] at hxNv
          exact Finset.mem_erase.mpr ⟨hxu, by rcases hxNv with rfl | h; exact absurd rfl hxv; exact h⟩
        have hle := Finset.card_le_card hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree,
          Finset.card_erase_of_mem ((G.mem_neighborFinset v u).mpr hvu),
          SimpleGraph.card_neighborFinset_eq_degree, hdeg5] at hle
        have := deg_ge_5 hM w
        omega
      -- Therefore every missing edge is either s(v, w) or inside N[v]!
      have hsub_m : missingEdges G ⊆ {s(v, w)} ∪
          (missingEdges G).filter (fun e =>
            Sym2.lift ⟨fun x y => decide (x ∈ insert v (G.neighborFinset v) ∧ y ∈ insert v (G.neighborFinset v)),
              fun _ _ => by simp [and_comm]⟩ e) := by
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          rw [mem_missingEdges] at he
          by_cases hx : x = w
          · subst hx
            have hy_in : y ∈ insert v (G.neighborFinset v) := by
              by_contra hnot
              have : y ∈ (Finset.univ : Finset (Fin 7)) \ insert v (G.neighborFinset v) :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
              rw [hw_eq, Finset.mem_singleton] at this
              exact he.1 this.symm
            rw [Finset.mem_insert] at hy_in
            rcases hy_in with rfl | hyN
            · rw [Sym2.eq_swap]; simp
            · exact absurd (hw_adj_N y ((G.mem_neighborFinset v y).mp hyN)) he.2
          · by_cases hy : y = w
            · subst hy
              have hx_in : x ∈ insert v (G.neighborFinset v) := by
                by_contra hnot
                have : x ∈ (Finset.univ : Finset (Fin 7)) \ insert v (G.neighborFinset v) :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
                rw [hw_eq, Finset.mem_singleton] at this
                exact he.1 this
              rw [Finset.mem_insert] at hx_in
              rcases hx_in with rfl | hxN
              · simp
              · exact absurd (hw_adj_N x ((G.mem_neighborFinset v x).mp hxN)).symm he.2
            · have hx_in : x ∈ insert v (G.neighborFinset v) := by
                by_contra hnot
                have : x ∈ (Finset.univ : Finset (Fin 7)) \ insert v (G.neighborFinset v) :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
                rw [hw_eq, Finset.mem_singleton] at this
                exact hx this
              have hy_in : y ∈ insert v (G.neighborFinset v) := by
                by_contra hnot
                have : y ∈ (Finset.univ : Finset (Fin 7)) \ insert v (G.neighborFinset v) :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
                rw [hw_eq, Finset.mem_singleton] at this
                exact hy this
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_missingEdges.mpr he, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hx_in, hy_in⟩⟩)
      have hle1 := card_missing_in_deg5_closed hM hdeg5
      calc (missingEdges G).card ≤ _ := Finset.card_le_card hsub_m
        _ ≤ ({s(v, w)} : Finset (Sym2 (Fin 7))).card + _ := Finset.card_union_le _ _
        _ ≤ 2 := by simp only [Finset.card_singleton]; omega
  have hp := packing_from_perm_avoid hM P7 valid_P7 [] (by decide) (Equiv.refl _)
  have hlen : P7.length = 7 := by decide
  have hdiff : ((missingEdges G).image (Sym2.map (Equiv.refl (Fin 7)).symm) \
      (([] : List (Fin 7 × Fin 7)).map (fun e => s(e.1, e.2))).toFinset).card ≤ 2 := by
    calc _ ≤ ((missingEdges G).image (Sym2.map (Equiv.refl (Fin 7)).symm)).card := Finset.card_le_card Finset.sdiff_subset
      _ = (missingEdges G).card := card_image_sym2_perm _ _
      _ ≤ 2 := hm_le2
  have hE_le : G.edgeFinset.card ≤ 21 := by
    have := card_edgeFinset_add_missing G
    have hch : Nat.choose 7 2 = 21 := by decide
    omega
  have hc1 : Nat.choose 7 3 = 35 := by decide
  have hc2 : Nat.choose 5 1 + Nat.choose 5 3 = 15 := by decide
  simp only [hc1, hc2] at hbal
  omega

private lemma no_minimal_8 {k : ℕ} {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (hM : MinimalHyp 8 G k) : False := by
  have hbal := balanced_bipartition_bound hM 4 (by omega) (by omega)
  have hc1 : Nat.choose 8 4 = 70 := by decide
  have hc2 : Nat.choose 6 2 + Nat.choose 6 4 = 30 := by decide
  simp only [hc1, hc2] at hbal
  have hadd := card_edgeFinset_add_missing G
  have hch : Nat.choose 8 2 = 28 := by decide
  -- First show (missingEdges G).card ≤ 5 (i.e. |E| ≥ 23):
  have hm_le5 : (missingEdges G).card ≤ 5 := by
    by_cases hall : ∀ v : Fin 8, 6 ≤ G.degree v
    · have hsum : 2 * G.edgeFinset.card = ∑ v : Fin 8, G.degree v :=
        (SimpleGraph.sum_degrees_eq_twice_card_edges G).symm
      have hge : 48 ≤ ∑ v : Fin 8, G.degree v := by
        calc 48 = ∑ _v : Fin 8, 6 := by decide
          _ ≤ ∑ v : Fin 8, G.degree v := Finset.sum_le_sum (fun v _ => hall v)
      omega
    · push Not at hall
      rcases hall with ⟨v, hv⟩
      have hdeg5 : G.degree v = 5 := by have := deg_ge_5 hM v; omega
      have hNv_card : (insert v (G.neighborFinset v)).card = 6 := by
        rw [Finset.card_insert_of_notMem (by simp),
          SimpleGraph.card_neighborFinset_eq_degree, hdeg5]
      have hX_card : ((Finset.univ : Finset (Fin 8)) \ insert v (G.neighborFinset v)).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hNv_card]
      rcases Finset.card_eq_two.mp hX_card with ⟨x, y, hxy, hX_eq⟩
      -- Count missing edges incident to x (<= 2), incident to y (<= 2), and inside N[v] (<= 1)!
      have hmiss_at : ∀ u : Fin 8,
          ((missingEdges G).filter (fun e => u ∈ e)).card ≤ 2 := by
        intro u
        have hsub : (missingEdges G).filter (fun e => u ∈ e) ⊆
            ((Finset.univ.erase u) \ G.neighborFinset u).image (fun w => s(u, w)) := by
          intro e he
          induction e using Sym2.ind with
          | _ a b =>
            rw [Finset.mem_filter, mem_missingEdges, Sym2.mem_iff] at he
            rcases he.2 with h | h
            · exact Finset.mem_image.mpr ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨(h ▸ he.1.1).symm, Finset.mem_univ _⟩,
                fun hm => he.1.2 (h ▸ (G.mem_neighborFinset u b).mp hm)⟩, by rw [h]⟩
            · exact Finset.mem_image.mpr ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h ▸ he.1.1, Finset.mem_univ _⟩,
                fun hm => he.1.2 (h ▸ ((G.mem_neighborFinset u a).mp hm).symm)⟩, by rw [h, Sym2.eq_swap]⟩
        have hNsub : G.neighborFinset u ⊆ Finset.univ.erase u := fun w hw =>
          Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset u w).mp hw)).symm, Finset.mem_univ _⟩
        calc ((missingEdges G).filter (fun e => u ∈ e)).card
            ≤ (((Finset.univ.erase u) \ G.neighborFinset u).image (fun w => s(u, w))).card :=
              Finset.card_le_card hsub
          _ ≤ ((Finset.univ.erase u) \ G.neighborFinset u).card := Finset.card_image_le
          _ = 7 - G.degree u := by
              rw [Finset.card_sdiff_of_subset hNsub, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin, SimpleGraph.card_neighborFinset_eq_degree]
          _ ≤ 2 := by have := deg_ge_5 hM u; omega
      have hsub_all : missingEdges G ⊆
          (missingEdges G).filter (fun e => x ∈ e) ∪
          (missingEdges G).filter (fun e => y ∈ e) ∪
          (missingEdges G).filter (fun e =>
            Sym2.lift ⟨fun a b => decide (a ∈ insert v (G.neighborFinset v) ∧ b ∈ insert v (G.neighborFinset v)),
              fun _ _ => by simp [and_comm]⟩ e) := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          by_cases hax : a = x ∨ b = x
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨he, Sym2.mem_iff.mpr (by grind)⟩))
          · by_cases hay : a = y ∨ b = y
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨he, Sym2.mem_iff.mpr (by grind)⟩))
            · push Not at hax hay
              have haN : a ∈ insert v (G.neighborFinset v) := by
                by_contra hnot
                have : a ∈ (Finset.univ : Finset (Fin 8)) \ insert v (G.neighborFinset v) :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
                rw [hX_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this; grind
              have hbN : b ∈ insert v (G.neighborFinset v) := by
                by_contra hnot
                have : b ∈ (Finset.univ : Finset (Fin 8)) \ insert v (G.neighborFinset v) :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
                rw [hX_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this; grind
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨haN, hbN⟩⟩)
      have hx2 := hmiss_at x
      have hy2 := hmiss_at y
      have hNv1 := card_missing_in_deg5_closed hM hdeg5
      have h1 := Finset.card_le_card hsub_all
      have h2 := Finset.card_union_le ((missingEdges G).filter (fun e => x ∈ e) ∪ (missingEdges G).filter (fun e => y ∈ e))
        ((missingEdges G).filter (fun e =>
          Sym2.lift ⟨fun a b => decide (a ∈ insert v (G.neighborFinset v) ∧ b ∈ insert v (G.neighborFinset v)),
            fun _ _ => by simp [and_comm]⟩ e))
      have h3 := Finset.card_union_le ((missingEdges G).filter (fun e => x ∈ e))
        ((missingEdges G).filter (fun e => y ∈ e))
      omega
  have hlen8 : P8.length = 8 := by decide
  by_cases hm3 : (missingEdges G).card ≤ 3
  · have hp := packing_from_perm_avoid hM P8 valid_P8 [] (by decide) (Equiv.refl _)
    have hdiff : ((missingEdges G).image (Sym2.map (Equiv.refl (Fin 8)).symm) \
        (([] : List (Fin 8 × Fin 8)).map (fun e => s(e.1, e.2))).toFinset).card ≤ (missingEdges G).card := by
      calc _ ≤ ((missingEdges G).image (Sym2.map (Equiv.refl (Fin 8)).symm)).card := Finset.card_le_card Finset.sdiff_subset
        _ = (missingEdges G).card := card_image_sym2_perm _ _
    omega
  by_cases hm4 : (missingEdges G).card = 4
  · -- Pick 1 missing edge s(a, b) and map (0, 1) -> (a, b) in U8!
    rcases Finset.card_pos.mp (by omega : 0 < (missingEdges G).card) with ⟨e1, he1⟩
    induction e1 using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := (mem_missingEdges.mp he1).1
      rcases exists_perm_of_inj ({0, 1} : Finset (Fin 8)) (fun i => if i = 0 then a else b) (by
        intro i hi j hj hij
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · rfl
        · exact absurd hij hab
        · exact absurd hij.symm hab
        · rfl) with ⟨σ, hσ⟩
      have hσ0 : σ 0 = a := by simpa using hσ 0 (by simp)
      have hσ1 : σ 1 = b := by simpa using hσ 1 (by simp)
      have hp := packing_from_perm_avoid hM P8 valid_P8 U8 unused_U8 σ
      have hmem1 : s((0 : Fin 8), 1) ∈ (missingEdges G).image (Sym2.map σ.symm) :=
        Finset.mem_image.mpr ⟨s(a, b), he1, by rw [← hσ0, ← hσ1]; simp⟩
      have hsub1 : ({s((0 : Fin 8), 1)} : Finset (Sym2 (Fin 8))) ⊆
          (missingEdges G).image (Sym2.map σ.symm) := Finset.singleton_subset_iff.mpr hmem1
      have hsubU : ({s((0 : Fin 8), 1)} : Finset (Sym2 (Fin 8))) ⊆
          (U8.map (fun e => s(e.1, e.2))).toFinset := by
        rw [Finset.singleton_subset_iff]; simp [U8]
      have hdiff := card_sdiff_ge_of_subset hsub1 hsubU
      rw [card_image_sym2_perm, Finset.card_singleton] at hdiff
      omega
  · -- (missingEdges G).card = 5: every vertex has <= 2 missing edges, so pick 2 disjoint missing edges!
    have hm5 : (missingEdges G).card = 5 := by omega
    rcases Finset.card_pos.mp (by omega : 0 < (missingEdges G).card) with ⟨e1, he1⟩
    induction e1 using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := (mem_missingEdges.mp he1).1
      have hmiss_at : ∀ u : Fin 8, ((missingEdges G).filter (fun e => u ∈ e)).card ≤ 2 := by
        intro u
        have hsub : (missingEdges G).filter (fun e => u ∈ e) ⊆
            ((Finset.univ.erase u) \ G.neighborFinset u).image (fun w => s(u, w)) := by
          intro e he
          induction e using Sym2.ind with
          | _ p q =>
            rw [Finset.mem_filter, mem_missingEdges, Sym2.mem_iff] at he
            rcases he.2 with h | h
            · exact Finset.mem_image.mpr ⟨q, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨(h ▸ he.1.1).symm, Finset.mem_univ _⟩,
                fun hm => he.1.2 (h ▸ (G.mem_neighborFinset u q).mp hm)⟩, by rw [h]⟩
            · exact Finset.mem_image.mpr ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h ▸ he.1.1, Finset.mem_univ _⟩,
                fun hm => he.1.2 (h ▸ ((G.mem_neighborFinset u p).mp hm).symm)⟩, by rw [h, Sym2.eq_swap]⟩
        have hNsub : G.neighborFinset u ⊆ Finset.univ.erase u := fun w hw =>
          Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset u w).mp hw)).symm, Finset.mem_univ _⟩
        calc ((missingEdges G).filter (fun e => u ∈ e)).card
            ≤ (((Finset.univ.erase u) \ G.neighborFinset u).image (fun w => s(u, w))).card :=
              Finset.card_le_card hsub
          _ ≤ ((Finset.univ.erase u) \ G.neighborFinset u).card := Finset.card_image_le
          _ = 7 - G.degree u := by
              rw [Finset.card_sdiff_of_subset hNsub, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin, SimpleGraph.card_neighborFinset_eq_degree]
          _ ≤ 2 := by have := deg_ge_5 hM u; omega
      -- At most 4 edges touch a or b (in fact <= 3!), so ∃ e2 ∈ missingEdges G disjoint from {a, b}!
      have htouch_le : ((missingEdges G).filter (fun e => a ∈ e ∨ b ∈ e)).card ≤ 4 := by
        have hsub : (missingEdges G).filter (fun e => a ∈ e ∨ b ∈ e) ⊆
            (missingEdges G).filter (fun e => a ∈ e) ∪ (missingEdges G).filter (fun e => b ∈ e) := by
          intro e he; rw [Finset.mem_filter] at he
          rcases he.2 with h | h
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he.1, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he.1, h⟩)
        have ha2 := hmiss_at a; have hb2 := hmiss_at b
        calc _ ≤ _ := Finset.card_le_card hsub
          _ ≤ _ + _ := Finset.card_union_le _ _
          _ ≤ 4 := by omega
      have hrem_pos : 0 < (missingEdges G \ (missingEdges G).filter (fun e => a ∈ e ∨ b ∈ e)).card := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
        omega
      rcases Finset.card_pos.mp hrem_pos with ⟨e2, he2_m⟩
      rw [Finset.mem_sdiff, Finset.mem_filter] at he2_m
      have he2 : e2 ∈ missingEdges G := he2_m.1
      have hdisj : ¬ (a ∈ e2 ∨ b ∈ e2) := fun h => he2_m.2 ⟨he2, h⟩
      induction e2 using Sym2.ind with
      | _ c d =>
        have hcd : c ≠ d := (mem_missingEdges.mp he2).1
        simp only [Sym2.mem_iff, not_or] at hdisj
        rcases hdisj with ⟨⟨hac, had⟩, ⟨hbc, hbd⟩⟩
        let f : Fin 8 → Fin 8 := fun i =>
          if i = 0 then a else if i = 1 then b else if i = 2 then c else d
        rcases exists_perm_of_inj ({0, 1, 2, 3} : Finset (Fin 8)) f (by
          intro i hi j hj hij
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
          rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
          all_goals simp only [f, ↓reduceIte, (by decide : (1 : Fin 8) ≠ 0), (by decide : (2 : Fin 8) ≠ 0),
            (by decide : (3 : Fin 8) ≠ 0), (by decide : (2 : Fin 8) ≠ 1), (by decide : (3 : Fin 8) ≠ 1),
            (by decide : (3 : Fin 8) ≠ 2)] at hij
          all_goals first | rfl | exact absurd hij hab | exact absurd hij.symm hab |
            exact absurd hij hac | exact absurd hij.symm hac | exact absurd hij had |
            exact absurd hij.symm had | exact absurd hij hbc | exact absurd hij.symm hbc |
            exact absurd hij hbd | exact absurd hij.symm hbd | exact absurd hij hcd |
            exact absurd hij.symm hcd) with ⟨σ, hσ⟩
        have hσ0 : σ 0 = a := by simpa [f] using hσ 0 (by simp)
        have hσ1 : σ 1 = b := by simpa [f] using hσ 1 (by simp)
        have hσ2 : σ 2 = c := by simpa [f] using hσ 2 (by simp)
        have hσ3 : σ 3 = d := by simpa [f] using hσ 3 (by simp)
        have hp := packing_from_perm_avoid hM P8 valid_P8 U8 unused_U8 σ
        have hmem1 : s((0 : Fin 8), 1) ∈ (missingEdges G).image (Sym2.map σ.symm) :=
          Finset.mem_image.mpr ⟨s(a, b), he1, by rw [← hσ0, ← hσ1]; simp⟩
        have hmem2 : s((2 : Fin 8), 3) ∈ (missingEdges G).image (Sym2.map σ.symm) :=
          Finset.mem_image.mpr ⟨s(c, d), he2, by rw [← hσ2, ← hσ3]; simp⟩
        have hsub2 : ({s((0 : Fin 8), 1), s((2 : Fin 8), 3)} : Finset (Sym2 (Fin 8))) ⊆
            (missingEdges G).image (Sym2.map σ.symm) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hsubU : ({s((0 : Fin 8), 1), s((2 : Fin 8), 3)} : Finset (Sym2 (Fin 8))) ⊆
            (U8.map (fun e => s(e.1, e.2))).toFinset := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> simp [U8]
        have hdiff := card_sdiff_ge_of_subset hsub2 hsubU
        rw [card_image_sym2_perm] at hdiff
        have hcard2 : ({s((0 : Fin 8), 1), s((2 : Fin 8), 3)} : Finset (Sym2 (Fin 8))).card = 2 := by
          rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
        omega

private lemma packing_of_vec6 {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hM : MinimalHyp n G k) (t0 t1 t2 t3 t4 t5 : Finset (Fin n))
    (hc0 : G.IsNClique 3 t0) (hc1 : G.IsNClique 3 t1) (hc2 : G.IsNClique 3 t2)
    (hc3 : G.IsNClique 3 t3) (hc4 : G.IsNClique 3 t4) (hc5 : G.IsNClique 3 t5)
    (h01 : (t0 ∩ t1).card ≤ 1) (h02 : (t0 ∩ t2).card ≤ 1) (h03 : (t0 ∩ t3).card ≤ 1)
    (h04 : (t0 ∩ t4).card ≤ 1) (h05 : (t0 ∩ t5).card ≤ 1) (h12 : (t1 ∩ t2).card ≤ 1)
    (h13 : (t1 ∩ t3).card ≤ 1) (h14 : (t1 ∩ t4).card ≤ 1) (h15 : (t1 ∩ t5).card ≤ 1)
    (h23 : (t2 ∩ t3).card ≤ 1) (h24 : (t2 ∩ t4).card ≤ 1) (h25 : (t2 ∩ t5).card ≤ 1)
    (h34 : (t3 ∩ t4).card ≤ 1) (h35 : (t3 ∩ t5).card ≤ 1) (h45 : (t4 ∩ t5).card ≤ 1) :
    6 ≤ k := by
  let v : Fin 6 → Finset (Fin n) := ![t0, t1, t2, t3, t4, t5]
  have hcliq : ∀ i : Fin 6, G.IsNClique 3 (v i) := by
    intro i; fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc4
    · exact hc5
  have hpw : ∀ i j : Fin 6, i ≠ j → (v i ∩ v j).card ≤ 1 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact absurd rfl hij
    · exact h01
    · exact h02
    · exact h03
    · exact h04
    · exact h05
    · rw [Finset.inter_comm]; exact h01
    · exact absurd rfl hij
    · exact h12
    · exact h13
    · exact h14
    · exact h15
    · rw [Finset.inter_comm]; exact h02
    · rw [Finset.inter_comm]; exact h12
    · exact absurd rfl hij
    · exact h23
    · exact h24
    · exact h25
    · rw [Finset.inter_comm]; exact h03
    · rw [Finset.inter_comm]; exact h13
    · rw [Finset.inter_comm]; exact h23
    · exact absurd rfl hij
    · exact h34
    · exact h35
    · rw [Finset.inter_comm]; exact h04
    · rw [Finset.inter_comm]; exact h14
    · rw [Finset.inter_comm]; exact h24
    · rw [Finset.inter_comm]; exact h34
    · exact absurd rfl hij
    · exact h45
    · rw [Finset.inter_comm]; exact h05
    · rw [Finset.inter_comm]; exact h15
    · rw [Finset.inter_comm]; exact h25
    · rw [Finset.inter_comm]; exact h35
    · rw [Finset.inter_comm]; exact h45
    · exact absurd rfl hij
  have hinj : Function.Injective v := by
    intro i j hij
    by_contra hne
    have hle := hpw i j hne
    rw [hij, Finset.inter_self, (hcliq j).2] at hle; omega
  let T : Finset (Finset (Fin n)) := Finset.univ.image v
  have hT6 : T.card = 6 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hTpack : IsPacking G T := by
    refine ⟨?_, ?_⟩
    · intro t ht; rcases Finset.mem_image.mp ht with ⟨i, _, rfl⟩; exact hcliq i
    · intro t ht u hu htu
      rcases Finset.mem_image.mp ht with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
      exact hpw i j (fun h => htu (by rw [h]))
  have := hM.hmax T hTpack
  omega

/- ============================================================
   Block 6: Degree-6 link matching and Case n = 9
   ============================================================ -/

private lemma card_missing_at {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) :
    ((missingEdges G).filter (fun e => u ∈ e)).card = (n - 1) - G.degree u := by
  have heq : (missingEdges G).filter (fun e => u ∈ e) =
      ((Finset.univ.erase u) \ G.neighborFinset u).image (fun w => s(u, w)) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_filter, mem_missingEdges, Sym2.mem_iff, Finset.mem_image,
        Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, Sym2.eq_iff]
      constructor
      · rintro ⟨⟨hab, hnadj⟩, h | h⟩
        · exact ⟨b, ⟨(h ▸ hab).symm, fun hm => hnadj (h ▸ (G.mem_neighborFinset u b).mp hm)⟩,
            Or.inl ⟨h, rfl⟩⟩
        · exact ⟨a, ⟨h ▸ hab, fun hm => hnadj (h ▸ ((G.mem_neighborFinset u a).mp hm).symm)⟩,
            Or.inr ⟨h, rfl⟩⟩
      · rintro ⟨w, ⟨hwu, hwn⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨⟨hwu.symm, fun h => hwn ((G.mem_neighborFinset u w).mpr h)⟩, Or.inl rfl⟩
        · exact ⟨⟨hwu, fun h => hwn ((G.mem_neighborFinset u w).mpr h.symm)⟩, Or.inr rfl⟩
  have hinj : Set.InjOn (fun w : Fin n => s(u, w)) (((Finset.univ.erase u) \ G.neighborFinset u : Finset (Fin n)) : Set (Fin n)) := by
    intro w1 hw1 w2 hw2 h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2
    · rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_erase] at hw1
      exact absurd h2 hw1.1.1
  have hNsub : G.neighborFinset u ⊆ Finset.univ.erase u := fun w hw =>
    Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset u w).mp hw)).symm, Finset.mem_univ _⟩
  rw [heq, Finset.card_image_of_injOn hinj, Finset.card_sdiff_of_subset hNsub,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    SimpleGraph.card_neighborFinset_eq_degree]

private lemma card_finset_eq_six {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card = 6) :
    ∃ a b c d e f : α,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧
      b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧
      c ≠ d ∧ c ≠ e ∧ c ≠ f ∧ d ≠ e ∧ d ≠ f ∧ e ≠ f ∧
      s = {a, b, c, d, e, f} := by
  have h1 : s.Nonempty := Finset.card_pos.mp (by omega)
  rcases h1 with ⟨a, ha⟩
  have hc5 : (s.erase a).card = 5 := by rw [Finset.card_erase_of_mem ha, hs]
  rcases Finset.card_pos.mp (by omega : 0 < (s.erase a).card) with ⟨b, hb⟩
  have hc4 : ((s.erase a).erase b).card = 4 := by rw [Finset.card_erase_of_mem hb, hc5]
  rcases Finset.card_pos.mp (by omega : 0 < ((s.erase a).erase b).card) with ⟨c, hc⟩
  have hc3 : (((s.erase a).erase b).erase c).card = 3 := by rw [Finset.card_erase_of_mem hc, hc4]
  rcases Finset.card_eq_three.mp hc3 with ⟨d, e, f, hde, hdf, hef, h3eq⟩
  have hd : d ∈ ((s.erase a).erase b).erase c := h3eq ▸ by simp
  have he : e ∈ ((s.erase a).erase b).erase c := h3eq ▸ by simp
  have hf : f ∈ ((s.erase a).erase b).erase c := h3eq ▸ by simp
  simp only [Finset.mem_erase] at hb hc hd he hf
  refine ⟨a, b, c, d, e, f, hb.1.symm, hc.2.1.symm, hd.2.2.1.symm, he.2.2.1.symm, hf.2.2.1.symm,
    hc.1.symm, hd.2.1.symm, he.2.1.symm, hf.2.1.symm, hd.1.symm, he.1.symm, hf.1.symm,
    hde, hdf, hef, ?_⟩
  ext x
  constructor
  · intro hx
    by_cases hxa : x = a; simp [hxa]
    by_cases hxb : x = b; simp [hxb]
    by_cases hxc : x = c; simp [hxc]
    have hx3 : x ∈ ((s.erase a).erase b).erase c := by simp [Finset.mem_erase, hxa, hxb, hxc, hx]
    rw [h3eq] at hx3; simp only [Finset.mem_insert, Finset.mem_singleton] at hx3 ⊢; grind
  · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha
    · exact hb.2
    · exact hc.2.2
    · exact hd.2.2.2
    · exact he.2.2.2
    · exact hf.2.2.2

private lemma card_finset_eq_four {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card = 4) :
    ∃ a b c d : α,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ s = {a, b, c, d} := by
  rcases Finset.card_pos.mp (by omega : 0 < s.card) with ⟨a, ha⟩
  have hc3 : (s.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, hs]
  rcases Finset.card_eq_three.mp hc3 with ⟨b, c, d, hbc, hbd, hcd, h3eq⟩
  have hb : b ∈ s.erase a := h3eq ▸ by simp
  have hc : c ∈ s.erase a := h3eq ▸ by simp
  have hd : d ∈ s.erase a := h3eq ▸ by simp
  simp only [Finset.mem_erase] at hb hc hd
  refine ⟨a, b, c, d, hb.1.symm, hc.1.symm, hd.1.symm, hbc, hbd, hcd, ?_⟩
  ext x
  constructor
  · intro hx
    by_cases hxa : x = a; simp [hxa]
    have : x ∈ s.erase a := Finset.mem_erase.mpr ⟨hxa, hx⟩
    rw [h3eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; grind
  · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb.2
    · exact hc.2
    · exact hd.2

private lemma deg6_missing_matching {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hM : MinimalHyp n G k) {v : Fin n} (hdeg : G.degree v = 6) :
    ∃ p1 q1 p2 q2 p3 q3 : Fin n,
      p1 ≠ q1 ∧ p1 ≠ p2 ∧ p1 ≠ q2 ∧ p1 ≠ p3 ∧ p1 ≠ q3 ∧
      q1 ≠ p2 ∧ q1 ≠ q2 ∧ q1 ≠ p3 ∧ q1 ≠ q3 ∧
      p2 ≠ q2 ∧ p2 ≠ p3 ∧ p2 ≠ q3 ∧ q2 ≠ p3 ∧ q2 ≠ q3 ∧ p3 ≠ q3 ∧
      G.neighborFinset v = {p1, q1, p2, q2, p3, q3} ∧
      ∀ a b : Fin n, G.Adj v a → G.Adj v b → a ≠ b → ¬ G.Adj a b →
        s(a, b) = s(p1, q1) ∨ s(a, b) = s(p2, q2) ∨ s(a, b) = s(p3, q3) := by
  let A := G.neighborFinset v
  have hA6 : A.card = 6 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  let MA := (missingEdges G).filter (fun e =>
    Sym2.lift ⟨fun x y => decide (x ∈ A ∧ y ∈ A), fun _ _ => by simp [and_comm]⟩ e)
  have hdisj_MA : ∀ a b c d : Fin n, G.Adj v a → G.Adj v b → G.Adj v c → G.Adj v d →
      a ≠ b → c ≠ d → ¬ G.Adj a b → ¬ G.Adj c d → s(a, b) ≠ s(c, d) →
      a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
    intro a b c d hva hvb hvc hvd hab hcd hnab hncd hne
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · subst h
      have hbd : b ≠ d := fun h => hne (by rw [h])
      exact deg6_no_adj_nonedges hM hdeg hva hvb hvd hab hcd hbd hnab hncd
    · subst h
      have hbc : b ≠ c := fun h => hne (by rw [h, Sym2.eq_swap])
      exact deg6_no_adj_nonedges hM hdeg hva hvb hvc hab hcd.symm hbc hnab (fun h => hncd h.symm)
    · subst h
      have had : a ≠ d := fun h => hne (by rw [h, Sym2.eq_swap])
      exact deg6_no_adj_nonedges hM hdeg hvb hva hvd hab.symm hcd had (fun h => hnab h.symm) hncd
    · subst h
      have hac : a ≠ c := fun h => hne (by rw [h])
      exact deg6_no_adj_nonedges hM hdeg hvb hva hvc hab.symm hcd.symm hac
        (fun h => hnab h.symm) (fun h => hncd h.symm)
  by_cases hMA0 : MA = ∅
  · rcases card_finset_eq_six hA6 with ⟨p1, q1, p2, q2, p3, q3,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hAeq⟩
    refine ⟨p1, q1, p2, q2, p3, q3, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      hAeq, fun a b hva hvb hab hnab => ?_⟩
    have hmem : s(a, b) ∈ MA := Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨hab, hnab⟩, by
      simp only [Sym2.lift_mk, decide_eq_true_eq]
      exact ⟨(G.mem_neighborFinset v a).mpr hva, (G.mem_neighborFinset v b).mpr hvb⟩⟩
    rw [hMA0] at hmem; exact absurd hmem (Finset.notMem_empty _)
  · rcases Finset.nonempty_iff_ne_empty.mpr hMA0 with ⟨e1, he1⟩
    induction e1 using Sym2.ind with
    | _ p1 q1 =>
      rw [Finset.mem_filter, mem_missingEdges] at he1
      simp only [Sym2.lift_mk, decide_eq_true_eq] at he1
      rcases he1 with ⟨⟨hpq1, hnpq1⟩, hp1A, hq1A⟩
      have hvp1 : G.Adj v p1 := (G.mem_neighborFinset v p1).mp hp1A
      have hvq1 : G.Adj v q1 := (G.mem_neighborFinset v q1).mp hq1A
      have hsub1 : ({p1, q1} : Finset (Fin n)) ⊆ A := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hR4_card : (A \ {p1, q1}).card = 4 := by
        rw [Finset.card_sdiff_of_subset hsub1, hA6,
          Finset.card_insert_of_notMem (by simp [hpq1]), Finset.card_singleton]
      by_cases hMA1 : (MA.erase s(p1, q1)) = ∅
      · rcases card_finset_eq_four hR4_card with ⟨p2, q2, p3, q3, h23, h24, h25, h34, h35, h45, hR4_eq⟩
        have hmem4 : ∀ x ∈ ({p2, q2, p3, q3} : Finset (Fin n)), x ∈ A ∧ x ≠ p1 ∧ x ≠ q1 := by
          intro x hx
          have : x ∈ A \ {p1, q1} := hR4_eq ▸ hx
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at this
          exact ⟨this.1, this.2.1, this.2.2⟩
        have hp2m := hmem4 p2 (by simp)
        have hq2m := hmem4 q2 (by simp)
        have hp3m := hmem4 p3 (by simp)
        have hq3m := hmem4 q3 (by simp)
        refine ⟨p1, q1, p2, q2, p3, q3, hpq1, hp2m.2.1.symm, hq2m.2.1.symm, hp3m.2.1.symm, hq3m.2.1.symm,
          hp2m.2.2.symm, hq2m.2.2.symm, hp3m.2.2.symm, hq3m.2.2.symm, h23, h24, h25, h34, h35, h45, ?_, ?_⟩
        · ext x
          constructor
          · intro hx
            by_cases hx1 : x = p1 ∨ x = q1
            · simp only [Finset.mem_insert, Finset.mem_singleton]; grind
            · have : x ∈ A \ {p1, q1} := Finset.mem_sdiff.mpr ⟨hx, by simp [not_or]; grind⟩
              rw [hR4_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; grind
          · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hp1A
            · exact hq1A
            · exact hp2m.1
            · exact hq2m.1
            · exact hp3m.1
            · exact hq3m.1
        · intro a b hva hvb hab hnab
          by_cases heq : s(a, b) = s(p1, q1)
          · exact Or.inl heq
          · have hmem : s(a, b) ∈ MA.erase s(p1, q1) :=
              Finset.mem_erase.mpr ⟨heq, Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨hab, hnab⟩, by
                simp only [Sym2.lift_mk, decide_eq_true_eq]
                exact ⟨(G.mem_neighborFinset v a).mpr hva, (G.mem_neighborFinset v b).mpr hvb⟩⟩⟩
            rw [hMA1] at hmem; exact absurd hmem (Finset.notMem_empty _)
      · rcases Finset.nonempty_iff_ne_empty.mpr hMA1 with ⟨e2, he2⟩
        induction e2 using Sym2.ind with
        | _ p2 q2 =>
          rw [Finset.mem_erase, Finset.mem_filter, mem_missingEdges] at he2
          simp only [Sym2.lift_mk, decide_eq_true_eq] at he2
          rcases he2 with ⟨hne12, ⟨hpq2, hnpq2⟩, hp2A, hq2A⟩
          have hvp2 : G.Adj v p2 := (G.mem_neighborFinset v p2).mp hp2A
          have hvq2 : G.Adj v q2 := (G.mem_neighborFinset v q2).mp hq2A
          have hd12 := hdisj_MA p1 q1 p2 q2 hvp1 hvq1 hvp2 hvq2 hpq1 hpq2 hnpq1 hnpq2 (Ne.symm hne12)
          have hsub2 : ({p1, q1, p2, q2} : Finset (Fin n)) ⊆ A := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> assumption
          have h4card : ({p1, q1, p2, q2} : Finset (Fin n)).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hpq1, hd12.1, hd12.2.1]),
              Finset.card_insert_of_notMem (by simp [hd12.2.2.1, hd12.2.2.2]),
              Finset.card_insert_of_notMem (by simp [hpq2]), Finset.card_singleton]
          have hR2_card : (A \ {p1, q1, p2, q2}).card = 2 := by
            rw [Finset.card_sdiff_of_subset hsub2, hA6, h4card]
          rcases Finset.card_eq_two.mp hR2_card with ⟨p3, q3, hpq3, hR2_eq⟩
          have hp3m : p3 ∈ A \ {p1, q1, p2, q2} := hR2_eq ▸ by simp
          have hq3m : q3 ∈ A \ {p1, q1, p2, q2} := hR2_eq ▸ by simp
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
            Finset.mem_singleton, not_or, not_or, not_or] at hp3m hq3m
          rcases hp3m with ⟨hp3A, hp3_p1, hp3_q1, hp3_p2, hp3_q2⟩
          rcases hq3m with ⟨hq3A, hq3_p1, hq3_q1, hq3_p2, hq3_q2⟩
          have hAeq : A = {p1, q1, p2, q2, p3, q3} := by
            ext x
            constructor
            · intro hx
              by_cases hx4 : x ∈ ({p1, q1, p2, q2} : Finset (Fin n))
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hx4 ⊢; grind
              · have : x ∈ A \ {p1, q1, p2, q2} := Finset.mem_sdiff.mpr ⟨hx, hx4⟩
                rw [hR2_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; grind
            · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
          refine ⟨p1, q1, p2, q2, p3, q3, hpq1, hd12.1, hd12.2.1, Ne.symm hp3_p1, Ne.symm hq3_p1,
            hd12.2.2.1, hd12.2.2.2, Ne.symm hp3_q1, Ne.symm hq3_q1, hpq2, Ne.symm hp3_p2, Ne.symm hq3_p2,
            Ne.symm hp3_q2, Ne.symm hq3_q2, hpq3, hAeq, fun a b hva hvb hab hnab => ?_⟩
          by_cases h1 : s(a, b) = s(p1, q1); exact Or.inl h1
          by_cases h2 : s(a, b) = s(p2, q2); exact Or.inr (Or.inl h2)
          have hd_a1 := hdisj_MA a b p1 q1 hva hvb hvp1 hvq1 hab hpq1 hnab hnpq1 h1
          have hd_a2 := hdisj_MA a b p2 q2 hva hvb hvp2 hvq2 hab hpq2 hnab hnpq2 h2
          have haA : a ∈ ({p1, q1, p2, q2, p3, q3} : Finset (Fin n)) := hAeq ▸ (G.mem_neighborFinset v a).mpr hva
          have hbA : b ∈ ({p1, q1, p2, q2, p3, q3} : Finset (Fin n)) := hAeq ▸ (G.mem_neighborFinset v b).mpr hvb
          simp only [Finset.mem_insert, Finset.mem_singleton] at haA hbA
          have ha3 : a = p3 ∨ a = q3 := by grind
          have hb3 : b = p3 ∨ b = q3 := by grind
          right; right
          rcases ha3 with rfl | rfl <;> rcases hb3 with rfl | rfl
          · exact absurd rfl hab
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hab

private lemma no_minimal_9_deg5_c0_hard {k : ℕ} {G : SimpleGraph (Fin 9)} [DecidableRel G.Adj]
    (hM : MinimalHyp 9 G k) (hk_lt6 : k ≤ 5)
    {v x1 x2 x3 : Fin 9} (hdeg5 : G.degree v = 5)
    (hx12 : x1 ≠ x2) (hx13 : x1 ≠ x3) (hx23 : x2 ≠ x3)
    (hX_eq : (Finset.univ : Finset (Fin 9)) \ insert v (G.neighborFinset v) = {x1, x2, x3})
    (hx1_m : x1 ≠ v ∧ ¬ G.Adj v x1) (hx2_m : x2 ≠ v ∧ ¬ G.Adj v x2) (hx3_m : x3 ≠ v ∧ ¬ G.Adj v x3)
    (hx_adj : G.Adj x1 x2 ∧ G.Adj x2 x3 ∧ G.Adj x1 x3)
    (hr_le1 : ((missingEdges G).filter (fun e =>
      Sym2.lift ⟨fun a b => decide (a ∈ G.neighborFinset v ∧ b ∈ G.neighborFinset v),
        fun _ _ => by simp [and_comm]⟩ e)).card ≤ 1)
    (hmiss_X_each : ∀ x ∈ (Finset.univ : Finset (Fin 9)) \ insert v (G.neighborFinset v),
      (((missingEdges G).filter (fun e =>
        Sym2.lift ⟨fun a b => decide (a ∈ (Finset.univ : Finset (Fin 9)) \ insert v (G.neighborFinset v) ∧
          b ∈ (Finset.univ : Finset (Fin 9)) \ insert v (G.neighborFinset v)),
          fun _ _ => by simp [and_comm]⟩ e)).filter (fun e => x ∈ e)).card +
      (((missingEdges G).filter (fun e =>
        Sym2.lift ⟨fun a b => decide ((a ∈ (Finset.univ : Finset (Fin 9)) \ insert v (G.neighborFinset v) ∧
          b ∈ G.neighborFinset v) ∨ (a ∈ G.neighborFinset v ∧
          b ∈ (Finset.univ : Finset (Fin 9)) \ insert v (G.neighborFinset v))),
          fun _ _ => by simp [or_comm, and_comm]⟩ e)).filter (fun e => x ∈ e)).card ≤ 2) :
    False := by
  let A := G.neighborFinset v
  have hA5 : A.card = 5 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg5]
  let X := (Finset.univ : Finset (Fin 9)) \ insert v A
  let MA := (missingEdges G).filter (fun e =>
    Sym2.lift ⟨fun a b => decide (a ∈ A ∧ b ∈ A), fun _ _ => by simp [and_comm]⟩ e)
  let MX := (missingEdges G).filter (fun e =>
    Sym2.lift ⟨fun a b => decide (a ∈ X ∧ b ∈ X), fun _ _ => by simp [and_comm]⟩ e)
  let MXA := (missingEdges G).filter (fun e =>
    Sym2.lift ⟨fun a b => decide ((a ∈ X ∧ b ∈ A) ∨ (a ∈ A ∧ b ∈ X)),
      fun _ _ => by simp [or_comm, and_comm]⟩ e)
  change MA.card ≤ 1 at hr_le1
  change X = {x1, x2, x3} at hX_eq
  change ∀ x ∈ X, (MX.filter (fun e => x ∈ e)).card + (MXA.filter (fun e => x ∈ e)).card ≤ 2 at hmiss_X_each
  -- Let EA_all = edges of G inside A (card >= 9), and for each x in X, E_of x = edges of G inside N_A(x)!
  let EA_all : Finset (Sym2 (Fin 9)) := G.edgeFinset.filter (fun e =>
    Sym2.lift ⟨fun a b => decide (a ∈ A ∧ b ∈ A), fun _ _ => by simp [and_comm]⟩ e)
  have hEA_all_card : 9 ≤ EA_all.card := by
    have hdisj : Disjoint EA_all MA := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at h1
      rw [Finset.mem_filter] at h2
      induction e using Sym2.ind with
      | _ a b => exact (mem_missingEdges.mp h2.1).2 h1.1
    have hunion : (A.powersetCard 2).image (fun s =>
        if h : ∃ a b, a ≠ b ∧ s = {a, b} then s(h.choose, h.choose_spec.choose) else s(v, v)) ⊆
        EA_all ∪ MA := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨s, hs, rfl⟩
      rw [Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
      have hex : ∃ p q, p ≠ q ∧ ({a, b} : Finset (Fin 9)) = {p, q} := ⟨a, b, hab, rfl⟩
      rw [dif_pos hex]
      set p := hex.choose
      set q := hex.choose_spec.choose
      have hspec : p ≠ q ∧ ({a, b} : Finset (Fin 9)) = {p, q} := hex.choose_spec.choose_spec
      have hpA : p ∈ A := hs.1 (by rw [hspec.2]; simp)
      have hqA : q ∈ A := hs.1 (by rw [hspec.2]; simp)
      by_cases hadj : G.Adj p q
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj,
          by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hpA, hqA⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨hspec.1, hadj⟩,
          by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hpA, hqA⟩⟩)
    have hinj : Set.InjOn (fun s : Finset (Fin 9) =>
        if h : ∃ a b, a ≠ b ∧ s = {a, b} then s(h.choose, h.choose_spec.choose) else s(v, v))
        (A.powersetCard 2) := by
      intro s1 hs1 s2 hs2 heq
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hs1 hs2
      rcases Finset.card_eq_two.mp hs1.2 with ⟨a1, b1, h1, rfl⟩
      rcases Finset.card_eq_two.mp hs2.2 with ⟨a2, b2, h2, rfl⟩
      have hex1 : ∃ p q, p ≠ q ∧ ({a1, b1} : Finset (Fin 9)) = {p, q} := ⟨a1, b1, h1, rfl⟩
      have hex2 : ∃ p q, p ≠ q ∧ ({a2, b2} : Finset (Fin 9)) = {p, q} := ⟨a2, b2, h2, rfl⟩
      dsimp only at heq
      rw [dif_pos hex1, dif_pos hex2, Sym2.eq_iff] at heq
      set p1 := hex1.choose
      set q1 := hex1.choose_spec.choose
      set p2 := hex2.choose
      set q2 := hex2.choose_spec.choose
      have hs1_eq : ({a1, b1} : Finset (Fin 9)) = {p1, q1} := hex1.choose_spec.choose_spec.2
      have hs2_eq : ({a2, b2} : Finset (Fin 9)) = {p2, q2} := hex2.choose_spec.choose_spec.2
      change (p1 = p2 ∧ q1 = q2) ∨ (p1 = q2 ∧ q1 = p2) at heq
      rw [hs1_eq, hs2_eq]
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; grind
    have hle := Finset.card_le_card hunion
    rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard, hA5,
      Finset.card_union_of_disjoint hdisj] at hle
    have hc52 : Nat.choose 5 2 = 10 := by decide
    omega
  let E_of : Fin 9 → Finset (Sym2 (Fin 9)) := fun x =>
    EA_all.filter (fun e => Sym2.lift ⟨fun a b => decide (G.Adj x a ∧ G.Adj x b),
      fun _ _ => by simp [and_comm]⟩ e)
  have hE_of_ge2 : ∀ x ∈ X, 2 ≤ (E_of x).card := by
    intro x hx
    let Nx := A.filter (fun a => G.Adj x a)
    have hNx_ge3 : 3 ≤ Nx.card := by
      have hsub : A \ Nx ⊆ (MXA.filter (fun e => x ∈ e)).image (fun e =>
          if h : ∃ a ∈ A, e = s(x, a) then h.choose else v) := by
        intro a ha
        rw [Finset.mem_sdiff, Finset.mem_filter] at ha
        have hna : ¬ G.Adj x a := fun h => ha.2 ⟨ha.1, h⟩
        have hne : x ≠ a := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem (h ▸ ha.1))
        have he_mem : s(x, a) ∈ MXA.filter (fun e => x ∈ e) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨hne, hna⟩,
            by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact Or.inl ⟨hx, ha.1⟩⟩, by simp⟩
        refine Finset.mem_image.mpr ⟨s(x, a), he_mem, ?_⟩
        have hex : ∃ b ∈ A, s(x, a) = s(x, b) := ⟨a, ha.1, rfl⟩
        rw [dif_pos hex]
        have hspec := hex.choose_spec
        rw [Sym2.eq_iff] at hspec
        rcases hspec.2 with ⟨_, h⟩ | ⟨_, h'⟩
        · exact h.symm
        · exact absurd h'.symm hne
      have hle1 := Finset.card_le_card hsub
      have hle2 : ((MXA.filter (fun e => x ∈ e)).image (fun e =>
          if h : ∃ a ∈ A, e = s(x, a) then h.choose else v)).card ≤ (MXA.filter (fun e => x ∈ e)).card :=
        Finset.card_image_le
      have hmx2 := hmiss_X_each x hx
      have hsd : (A \ Nx).card = A.card - Nx.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
      omega
    rcases Finset.exists_subset_card_eq hNx_ge3 with ⟨T, hTsub, hT3⟩
    rcases Finset.card_eq_three.mp hT3 with ⟨u, w, z, huw, huz, hwz, rfl⟩
    have hu : u ∈ A ∧ G.Adj x u := Finset.mem_filter.mp (hTsub (by simp))
    have hw : w ∈ A ∧ G.Adj x w := Finset.mem_filter.mp (hTsub (by simp))
    have hz : z ∈ A ∧ G.Adj x z := Finset.mem_filter.mp (hTsub (by simp))
    -- At most 1 of {s(u,w), s(u,z), s(w,z)} is missing (by deg5_at_most_one_nonedge)!
    have hmem_E : ∀ p q : Fin 9, p ∈ A → q ∈ A → G.Adj x p → G.Adj x q → G.Adj p q → s(p, q) ∈ E_of x := by
      intro p q hpA hqA hxp hxq hpq
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hpq,
        by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hpA, hqA⟩⟩,
        by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hxp, hxq⟩⟩
    have hne_s1 : s(u, w) ≠ s(u, z) := by rw [ne_eq, Sym2.eq_iff]; grind
    have hne_s2 : s(u, w) ≠ s(w, z) := by rw [ne_eq, Sym2.eq_iff]; grind
    have hne_s3 : s(u, z) ≠ s(w, z) := by rw [ne_eq, Sym2.eq_iff]; grind
    have h2card : ∀ e1 e2 : Sym2 (Fin 9), e1 ≠ e2 → e1 ∈ E_of x → e2 ∈ E_of x → 2 ≤ (E_of x).card := by
      intro e1 e2 h12 h1 h2
      have hsub : ({e1, e2} : Finset (Sym2 (Fin 9))) ⊆ E_of x := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> assumption
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton] at hle
      exact hle
    by_cases h1 : G.Adj u w
    · by_cases h2 : G.Adj u z
      · exact h2card _ _ hne_s1 (hmem_E u w hu.1 hw.1 hu.2 hw.2 h1) (hmem_E u z hu.1 hz.1 hu.2 hz.2 h2)
      · have h3 : G.Adj w z := by
          by_contra h3
          exact hne_s3 (deg5_at_most_one_nonedge hM hdeg5 u z w z
            ((G.mem_neighborFinset v u).mp hu.1) ((G.mem_neighborFinset v z).mp hz.1)
            ((G.mem_neighborFinset v w).mp hw.1) ((G.mem_neighborFinset v z).mp hz.1)
            huz hwz h2 h3)
        exact h2card _ _ hne_s2 (hmem_E u w hu.1 hw.1 hu.2 hw.2 h1) (hmem_E w z hw.1 hz.1 hw.2 hz.2 h3)
    · have h2 : G.Adj u z := by
        by_contra h2
        exact hne_s1 (deg5_at_most_one_nonedge hM hdeg5 u w u z
          ((G.mem_neighborFinset v u).mp hu.1) ((G.mem_neighborFinset v w).mp hw.1)
          ((G.mem_neighborFinset v u).mp hu.1) ((G.mem_neighborFinset v z).mp hz.1)
          huw huz h1 h2)
      have h3 : G.Adj w z := by
        by_contra h3
        exact hne_s2 (deg5_at_most_one_nonedge hM hdeg5 u w w z
          ((G.mem_neighborFinset v u).mp hu.1) ((G.mem_neighborFinset v w).mp hw.1)
          ((G.mem_neighborFinset v w).mp hw.1) ((G.mem_neighborFinset v z).mp hz.1)
          huw hwz h1 h3)
      exact h2card _ _ hne_s3 (hmem_E u z hu.1 hz.1 hu.2 hz.2 h2) (hmem_E w z hw.1 hz.1 hw.2 hz.2 h3)
  -- Helper: given 3 distinct edges e1 in E_of x1, e2 in E_of x2, e3 in E_of x3 -> 6-packing!
  have hkill_distinct3 : ∀ e1 e2 e3 : Sym2 (Fin 9),
      e1 ∈ E_of x1 → e2 ∈ E_of x2 → e3 ∈ E_of x3 →
      e1 ≠ e2 → e1 ≠ e3 → e2 ≠ e3 → False := by
    intro e1 e2 e3 he1 he2 he3 h12 h13 h23
    let Erem := EA_all \ {e1, e2, e3}
    have hErem_card : 5 ≤ Erem.card := by
      have hsub3 : ({e1, e2, e3} : Finset (Sym2 (Fin 9))) ⊆ EA_all := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact (Finset.mem_filter.mp he1).1
        · exact (Finset.mem_filter.mp he2).1
        · exact (Finset.mem_filter.mp he3).1
      rw [Finset.card_sdiff_of_subset hsub3,
        Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      omega
    have hErem_sub : ∀ e ∈ Erem, ∃ u ∈ A, ∃ w ∈ A, u ≠ w ∧ e = s(u, w) := by
      intro e he
      have heA := (Finset.mem_sdiff.mp he).1
      induction e using Sym2.ind with
      | _ u w =>
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at heA
        simp only [Sym2.lift_mk, decide_eq_true_eq] at heA
        exact ⟨u, heA.2.1, w, heA.2.2, G.ne_of_adj heA.1, rfl⟩
    rcases exists_two_matching_of_card5 G A hA5 Erem hErem_sub hErem_card with
      ⟨f1, f2, g1, g2, hf1A, hf2A, hg1A, hg2A, hf12, hfg11, hfg12, hfg21, hfg22, hg12, hsf, hsg⟩
    induction e1 using Sym2.ind with
    | _ a1 b1 =>
    induction e2 using Sym2.ind with
    | _ a2 b2 =>
    induction e3 using Sym2.ind with
    | _ a3 b3 =>
      rw [Finset.mem_filter, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he1 he2 he3
      simp only [Sym2.lift_mk, decide_eq_true_eq] at he1 he2 he3
      rw [Finset.mem_sdiff, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at hsf hsg
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hsf hsg
      -- Build the 6 triangles: {x1,x2,x3}, {x1,a1,b1}, {x2,a2,b2}, {x3,a3,b3}, {v,f1,f2}, {v,g1,g2}!
      let T6 : List (Fin 9 × Fin 9 × Fin 9) :=
        [(x1, x2, x3), (x1, a1, b1), (x2, a2, b2), (x3, a3, b3), (v, f1, f2), (v, g1, g2)]
      have hA_disj_X : ∀ a ∈ A, a ≠ x1 ∧ a ≠ x2 ∧ a ≠ x3 ∧ a ≠ v := by
        intro a haA
        have hnotX : a ∉ X := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem haA)
        rw [hX_eq] at hnotX; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnotX
        exact ⟨hnotX.1, hnotX.2.1, hnotX.2.2, (G.ne_of_adj ((G.mem_neighborFinset v a).mp haA)).symm⟩
      -- Build T : Finset (Finset (Fin 9)) directly and show IsPacking G T ∧ T.card = 6!
      let t0 : Finset (Fin 9) := {x1, x2, x3}
      let t1 : Finset (Fin 9) := {x1, a1, b1}
      let t2 : Finset (Fin 9) := {x2, a2, b2}
      let t3 : Finset (Fin 9) := {x3, a3, b3}
      let t4 : Finset (Fin 9) := {v, f1, f2}
      let t5 : Finset (Fin 9) := {v, g1, g2}
      have hcliq0 : G.IsNClique 3 t0 := isNClique3_triple hx_adj.1 hx_adj.2.1 hx_adj.2.2
      have hcliq1 : G.IsNClique 3 t1 := isNClique3_triple he1.2.1 he1.1.1 he1.2.2
      have hcliq2 : G.IsNClique 3 t2 := isNClique3_triple he2.2.1 he2.1.1 he2.2.2
      have hcliq3 : G.IsNClique 3 t3 := isNClique3_triple he3.2.1 he3.1.1 he3.2.2
      have hcliq4 : G.IsNClique 3 t4 :=
        isNClique3_triple ((G.mem_neighborFinset v f1).mp hf1A) hsf.1.1 ((G.mem_neighborFinset v f2).mp hf2A)
      have hcliq5 : G.IsNClique 3 t5 :=
        isNClique3_triple ((G.mem_neighborFinset v g1).mp hg1A) hsg.1.1 ((G.mem_neighborFinset v g2).mp hg2A)
      -- Any two triangles with distinct apexes outside A and distinct edges inside A share <= 1 vertex!
      have hinter_apex : ∀ p q : Fin 9, ∀ u1 w1 u2 w2 : Fin 9,
          p ∉ A → q ∉ A → u1 ∈ A → w1 ∈ A → u2 ∈ A → w2 ∈ A →
          p ≠ q → s(u1, w1) ≠ s(u2, w2) →
          (({p, u1, w1} : Finset (Fin 9)) ∩ {q, u2, w2}).card ≤ 1 := by
        intro p q u1 w1 u2 w2 hpA hqA hu1 hw1 hu2 hw2 hpq hne_s
        by_contra hgt
        rcases card_inter_ge_two_iff.mp (by omega : 2 ≤ (({p, u1, w1} : Finset (Fin 9)) ∩ {q, u2, w2}).card) with
          ⟨z1, hz1, z2, hz2, hz12, hz1', hz2'⟩
        have hnot_p : ∀ z : Fin 9, z ∈ ({p, u1, w1} : Finset (Fin 9)) → z ∈ ({q, u2, w2} : Finset (Fin 9)) →
            z = u1 ∨ z = w1 := by
          intro z h1 h2
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | h1 | h1
          · rcases h2 with h | h | h
            · exact absurd h hpq
            · exact absurd (h ▸ hu2) hpA
            · exact absurd (h ▸ hw2) hpA
          · exact Or.inl h1
          · exact Or.inr h1
        have hnot_q : ∀ z : Fin 9, z ∈ ({p, u1, w1} : Finset (Fin 9)) → z ∈ ({q, u2, w2} : Finset (Fin 9)) →
            z = u2 ∨ z = w2 := by
          intro z h1 h2
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h2 with rfl | h2 | h2
          · rcases h1 with h | h | h
            · exact absurd h.symm hpq
            · exact absurd (h ▸ hu1) hqA
            · exact absurd (h ▸ hw1) hqA
          · exact Or.inl h2
          · exact Or.inr h2
        have hz1_1 := hnot_p z1 hz1 hz1'
        have hz2_1 := hnot_p z2 hz2 hz2'
        have hz1_2 := hnot_q z1 hz1 hz1'
        have hz2_2 := hnot_q z2 hz2 hz2'
        have hseq1 : s(z1, z2) = s(u1, w1) := by
          rcases hz1_1 with rfl | rfl <;> rcases hz2_1 with rfl | rfl
          · exact absurd rfl hz12
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hz12
        have hseq2 : s(z1, z2) = s(u2, w2) := by
          rcases hz1_2 with rfl | rfl <;> rcases hz2_2 with rfl | rfl
          · exact absurd rfl hz12
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hz12
        exact hne_s (hseq1.symm.trans hseq2)
      have hx1_nA : x1 ∉ A := fun h => (Finset.mem_sdiff.mp (hX_eq ▸ by simp : x1 ∈ X)).2 (Finset.mem_insert_of_mem h)
      have hx2_nA : x2 ∉ A := fun h => (Finset.mem_sdiff.mp (hX_eq ▸ by simp : x2 ∈ X)).2 (Finset.mem_insert_of_mem h)
      have hx3_nA : x3 ∉ A := fun h => (Finset.mem_sdiff.mp (hX_eq ▸ by simp : x3 ∈ X)).2 (Finset.mem_insert_of_mem h)
      have hv_nA : v ∉ A := by simp [A]
      have hinter0 : ∀ p u1 w1 : Fin 9, u1 ∈ A → w1 ∈ A →
          (t0 ∩ {p, u1, w1}).card ≤ 1 := by
        intro p u1 w1 hu1 hw1
        have hsub : t0 ∩ {p, u1, w1} ⊆ {p} := by
          intro z hz; simp only [t0, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz.2 with rfl | rfl | rfl
          · rfl
          · rcases hz.1 with h | h | h; exact absurd (h ▸ hu1) hx1_nA; exact absurd (h ▸ hu1) hx2_nA; exact absurd (h ▸ hu1) hx3_nA
          · rcases hz.1 with h | h | h; exact absurd (h ▸ hw1) hx1_nA; exact absurd (h ▸ hw1) hx2_nA; exact absurd (h ▸ hw1) hx3_nA
        exact le_trans (Finset.card_le_card hsub) (by simp)
      have hinter45 : (t4 ∩ t5).card ≤ 1 := by
        have hsub : t4 ∩ t5 ⊆ {v} := by
          intro z hz; simp only [t4, t5, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz.1 with rfl | rfl | rfl
          · rfl
          · rcases hz.2 with h | h | h
            · exact h
            · exact absurd h hfg11
            · exact absurd h hfg12
          · rcases hz.2 with h | h | h
            · exact h
            · exact absurd h hfg21
            · exact absurd h hfg22
        exact le_trans (Finset.card_le_card hsub) (by simp)
      have h6k := packing_of_vec6 hM t0 t1 t2 t3 t4 t5 hcliq0 hcliq1 hcliq2 hcliq3 hcliq4 hcliq5
        (hinter0 _ _ _ he1.1.2.1 he1.1.2.2) (hinter0 _ _ _ he2.1.2.1 he2.1.2.2)
        (hinter0 _ _ _ he3.1.2.1 he3.1.2.2) (hinter0 _ _ _ hf1A hf2A) (hinter0 _ _ _ hg1A hg2A)
        (hinter_apex x1 x2 a1 b1 a2 b2 hx1_nA hx2_nA he1.1.2.1 he1.1.2.2 he2.1.2.1 he2.1.2.2 hx12 h12)
        (hinter_apex x1 x3 a1 b1 a3 b3 hx1_nA hx3_nA he1.1.2.1 he1.1.2.2 he3.1.2.1 he3.1.2.2 hx13 h13)
        (hinter_apex x1 v a1 b1 f1 f2 hx1_nA hv_nA he1.1.2.1 he1.1.2.2 hf1A hf2A hx1_m.1 (Ne.symm hsf.2.1))
        (hinter_apex x1 v a1 b1 g1 g2 hx1_nA hv_nA he1.1.2.1 he1.1.2.2 hg1A hg2A hx1_m.1 (Ne.symm hsg.2.1))
        (hinter_apex x2 x3 a2 b2 a3 b3 hx2_nA hx3_nA he2.1.2.1 he2.1.2.2 he3.1.2.1 he3.1.2.2 hx23 h23)
        (hinter_apex x2 v a2 b2 f1 f2 hx2_nA hv_nA he2.1.2.1 he2.1.2.2 hf1A hf2A hx2_m.1 (Ne.symm hsf.2.2.1))
        (hinter_apex x2 v a2 b2 g1 g2 hx2_nA hv_nA he2.1.2.1 he2.1.2.2 hg1A hg2A hx2_m.1 (Ne.symm hsg.2.2.1))
        (hinter_apex x3 v a3 b3 f1 f2 hx3_nA hv_nA he3.1.2.1 he3.1.2.2 hf1A hf2A hx3_m.1 (Ne.symm hsf.2.2.2))
        (hinter_apex x3 v a3 b3 g1 g2 hx3_nA hv_nA he3.1.2.1 he3.1.2.2 hg1A hg2A hx3_m.1 (Ne.symm hsg.2.2.2))
        hinter45
      omega
  -- Now pick e1 in E_of x1, e2 in E_of x2 \ {e1}!
  have h1_ge2 := hE_of_ge2 x1 (hX_eq ▸ by simp)
  have h2_ge2 := hE_of_ge2 x2 (hX_eq ▸ by simp)
  have h3_ge2 := hE_of_ge2 x3 (hX_eq ▸ by simp)
  rcases Finset.card_pos.mp (by omega : 0 < (E_of x1).card) with ⟨e1, he1⟩
  rcases Finset.exists_mem_ne (by omega : 1 < (E_of x2).card) e1 with ⟨e2, he2, he21⟩
  by_cases h3_out : ∃ e3 ∈ E_of x3, e3 ≠ e1 ∧ e3 ≠ e2
  · rcases h3_out with ⟨e3, he3, h31, h32⟩
    exact hkill_distinct3 e1 e2 e3 he1 he2 he3 he21.symm h31.symm h32.symm
  push Not at h3_out
  have hE3_eq : E_of x3 = {e1, e2} := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h : e = e1; exact Or.inl h; exact Or.inr (h3_out e he h)
    · rw [Finset.card_insert_of_notMem (by simp [he21.symm]), Finset.card_singleton]; exact h3_ge2
  have he1_in3 : e1 ∈ E_of x3 := hE3_eq ▸ by simp
  have he2_in3 : e2 ∈ E_of x3 := hE3_eq ▸ by simp
  by_cases h1_out : ∃ e1' ∈ E_of x1, e1' ≠ e1 ∧ e1' ≠ e2
  · rcases h1_out with ⟨e1', he1', h11, h12⟩
    exact hkill_distinct3 e1' e2 e1 he1' he2 he1_in3 h12 h11 he21
  push Not at h1_out
  by_cases h2_out : ∃ e2' ∈ E_of x2, e2' ≠ e1 ∧ e2' ≠ e2
  · rcases h2_out with ⟨e2', he2', h21, h22⟩
    exact hkill_distinct3 e1 e2' e2 he1 he2' he2_in3 h21.symm he21.symm h22
  push Not at h2_out
  -- Now E_of x1 = E_of x2 = E_of x3 = {e1, e2} (size 2)!
  -- Extract u, w, z in A such that e1 = s(u, z), e2 = s(w, z), ¬ G.Adj u w!
  -- Actually e1 and e2 MUST share a vertex z (else they use 4 vertices of A -> >= 5 edges in E_of x1, > 2!).
  have hE1_eq : E_of x1 = {e1, e2} := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h : e = e1; exact Or.inl h; exact Or.inr (h1_out e he h)
    · rw [Finset.card_insert_of_notMem (by simp [he21.symm]), Finset.card_singleton]; exact h1_ge2
  induction e1 using Sym2.ind with
  | _ u1 v1 =>
  induction e2 using Sym2.ind with
  | _ u2 v2 =>
    rw [Finset.mem_filter, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he1 he2
    simp only [Sym2.lift_mk, decide_eq_true_eq] at he1 he2
    have he2_in1 : s(u2, v2) ∈ E_of x1 := hE1_eq ▸ by simp
    rw [Finset.mem_filter, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he2_in1
    simp only [Sym2.lift_mk, decide_eq_true_eq] at he2_in1
    -- Find common vertex z of {u1, v1} and {u2, v2}!
    have hu1v1 : u1 ≠ v1 := G.ne_of_adj he1.1.1
    have hu2v2 : u2 ≠ v2 := G.ne_of_adj he2.1.1
    obtain ⟨u, w, z, huw, huz, hwz, huA, hwA, hzA, hx1u, hx1z, hx2w, hx2z, huz_e, hwz_e, hnuw⟩ :
        ∃ u w z : Fin 9, u ≠ w ∧ u ≠ z ∧ w ≠ z ∧ u ∈ A ∧ w ∈ A ∧ z ∈ A ∧
          G.Adj x1 u ∧ G.Adj x1 z ∧ G.Adj x2 w ∧ G.Adj x2 z ∧
          G.Adj u z ∧ G.Adj w z ∧ ¬ G.Adj u w := by
      have he1_in2 : s(u1, v1) ∈ E_of x2 := by
        have hE2_eq : E_of x2 = {s(u1, v1), s(u2, v2)} := by
          apply Finset.eq_of_subset_of_card_le
          · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton]
            by_cases h : e = s(u1, v1); exact Or.inl h; exact Or.inr (h2_out e he h)
          · rw [Finset.card_insert_of_notMem (by simp [he21.symm]), Finset.card_singleton]; exact h2_ge2
        exact hE2_eq ▸ by simp
      rw [Finset.mem_filter, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he1_in2
      simp only [Sym2.lift_mk, decide_eq_true_eq] at he1_in2
      have hnot_in_E1 : ∀ p q : Fin 9, p ∈ A → q ∈ A → G.Adj x1 p → G.Adj x1 q →
          s(p, q) ≠ s(u1, v1) → s(p, q) ≠ s(u2, v2) → ¬ G.Adj p q := by
        intro p q hpA hqA hxp hxq hne1 hne2 hadj
        have hmem : s(p, q) ∈ E_of x1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj,
            by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hpA, hqA⟩⟩,
            by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hxp, hxq⟩⟩
        rw [hE1_eq] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h; exact hne1 h; exact hne2 h
      by_cases h1 : u1 = u2
      · subst h1
        have hv12 : v1 ≠ v2 := fun h => he21 (by rw [h])
        have hn : ¬ G.Adj v1 v2 := hnot_in_E1 v1 v2 he1.1.2.2 he2.1.2.2 he1.2.2 he2_in1.2.2
          (by rw [ne_eq, Sym2.eq_iff]; grind) (by rw [ne_eq, Sym2.eq_iff]; grind)
        exact ⟨v1, v2, u1, hv12, hu1v1.symm, hu2v2.symm, he1.1.2.2, he2.1.2.2, he1.1.2.1,
          he1.2.2, he1.2.1, he2.2.2, he2.2.1, he1.1.1.symm, he2.1.1.symm, hn⟩
      by_cases h2 : u1 = v2
      · subst h2
        have hv1u2 : v1 ≠ u2 := fun h => he21 (by rw [h, Sym2.eq_swap])
        have hn : ¬ G.Adj v1 u2 := hnot_in_E1 v1 u2 he1.1.2.2 he2.1.2.1 he1.2.2 he2_in1.2.1
          (by rw [ne_eq, Sym2.eq_iff]; grind) (by rw [ne_eq, Sym2.eq_iff]; grind)
        exact ⟨v1, u2, u1, hv1u2, hu1v1.symm, hu2v2, he1.1.2.2, he2.1.2.1, he1.1.2.1,
          he1.2.2, he1.2.1, he2.2.1, he2.2.2, he1.1.1.symm, he2.1.1, hn⟩
      by_cases h3 : v1 = u2
      · subst h3
        have hu1v2 : u1 ≠ v2 := fun h => he21 (by rw [h, Sym2.eq_swap])
        have hn : ¬ G.Adj u1 v2 := hnot_in_E1 u1 v2 he1.1.2.1 he2.1.2.2 he1.2.1 he2_in1.2.2
          (by rw [ne_eq, Sym2.eq_iff]; grind) (by rw [ne_eq, Sym2.eq_iff]; grind)
        exact ⟨u1, v2, v1, hu1v2, hu1v1, hu2v2.symm, he1.1.2.1, he2.1.2.2, he1.1.2.2,
          he1.2.1, he1.2.2, he2.2.2, he2.2.1, he1.1.1, he2.1.1.symm, hn⟩
      by_cases h4 : v1 = v2
      · subst h4
        have hu1u2 : u1 ≠ u2 := h1
        have hn : ¬ G.Adj u1 u2 := hnot_in_E1 u1 u2 he1.1.2.1 he2.1.2.1 he1.2.1 he2_in1.2.1
          (by rw [ne_eq, Sym2.eq_iff]; grind) (by rw [ne_eq, Sym2.eq_iff]; grind)
        exact ⟨u1, u2, v1, hu1u2, hu1v1, hu2v2, he1.1.2.1, he2.1.2.1, he1.1.2.2,
          he1.2.1, he1.2.2, he2.2.1, he2.2.2, he1.1.1, he2.1.1, hn⟩
      -- Disjoint {u1, v1} and {u2, v2} -> both (u1, u2) and (u1, v2) missing -> contradicts deg5_at_most_one_nonedge!
      exfalso
      have hn1 := hnot_in_E1 u1 u2 he1.1.2.1 he2.1.2.1 he1.2.1 he2_in1.2.1
        (by rw [ne_eq, Sym2.eq_iff]; grind) (by rw [ne_eq, Sym2.eq_iff]; grind)
      have hn2 := hnot_in_E1 u1 v2 he1.1.2.1 he2.1.2.2 he1.2.1 he2_in1.2.2
        (by rw [ne_eq, Sym2.eq_iff]; grind) (by rw [ne_eq, Sym2.eq_iff]; grind)
      exact deg5_no_adj_nonedges hM hdeg5
        ((G.mem_neighborFinset v u1).mp he1.1.2.1)
        ((G.mem_neighborFinset v u2).mp he2.1.2.1)
        ((G.mem_neighborFinset v v2).mp he2.1.2.2) h1 h2 hu2v2 hn1 hn2
    -- Extract the other two vertices p, q of A \ {u, w, z}!
    have huwz_sub : ({u, w, z} : Finset (Fin 9)) ⊆ A := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    have hpq_card : (A \ {u, w, z}).card = 2 := by
      rw [Finset.card_sdiff_of_subset huwz_sub, hA5,
        Finset.card_insert_of_notMem (by simp [huw, huz]),
        Finset.card_insert_of_notMem (by simp [hwz]), Finset.card_singleton]
    rcases Finset.card_eq_two.mp hpq_card with ⟨p, q, hpq, hpq_eq⟩
    have hpm : p ∈ A \ {u, w, z} := hpq_eq ▸ by simp
    have hqm : q ∈ A \ {u, w, z} := hpq_eq ▸ by simp
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
      not_or, not_or] at hpm hqm
    rcases hpm with ⟨hpA, hpu, hpw, hpz⟩
    rcases hqm with ⟨hqA, hqu, hqw, hqz⟩
    -- Since ¬ G.Adj u w is the ONLY missing edge in A, all edges touching p or q in A are present!
    have hadj_A : ∀ a b : Fin 9, a ∈ A → b ∈ A → a ≠ b → s(a, b) ≠ s(u, w) → G.Adj a b := by
      intro a b haA hbA hab hne
      by_contra hn
      exact hne (deg5_at_most_one_nonedge hM hdeg5 a b u w
        ((G.mem_neighborFinset v a).mp haA) ((G.mem_neighborFinset v b).mp hbA)
        ((G.mem_neighborFinset v u).mp huA) ((G.mem_neighborFinset v w).mp hwA)
        hab huw hn hnuw)
    have hup : G.Adj u p := hadj_A u p huA hpA (Ne.symm hpu) (by rw [ne_eq, Sym2.eq_iff]; grind)
    have hwq : G.Adj w q := hadj_A w q hwA hqA (Ne.symm hqw) (by rw [ne_eq, Sym2.eq_iff]; grind)
    have hzp : G.Adj z p := hadj_A z p hzA hpA (Ne.symm hpz) (by rw [ne_eq, Sym2.eq_iff]; grind)
    have hzq : G.Adj z q := hadj_A z q hzA hqA (Ne.symm hqz) (by rw [ne_eq, Sym2.eq_iff]; grind)
    have hpq_e : G.Adj p q := hadj_A p q hpA hqA hpq (by rw [ne_eq, Sym2.eq_iff]; grind)
    -- Explicit 6-packing: {x1,x2,x3}, {x1,u,z}, {x2,w,z}, {v,u,p}, {v,w,q}, {z,p,q}!
    let t0 : Finset (Fin 9) := {x1, x2, x3}
    let t1 : Finset (Fin 9) := {x1, u, z}
    let t2 : Finset (Fin 9) := {x2, w, z}
    let t3 : Finset (Fin 9) := {v, u, p}
    let t4 : Finset (Fin 9) := {v, w, q}
    let t5 : Finset (Fin 9) := {z, p, q}
    have hcliq_all : ∀ i : Fin 6, G.IsNClique 3 (![t0, t1, t2, t3, t4, t5] i) := by
      intro i; fin_cases i
      · exact isNClique3_triple hx_adj.1 hx_adj.2.1 hx_adj.2.2
      · exact isNClique3_triple hx1u huz_e hx1z
      · exact isNClique3_triple hx2w hwz_e hx2z
      · exact isNClique3_triple ((G.mem_neighborFinset v u).mp huA) hup ((G.mem_neighborFinset v p).mp hpA)
      · exact isNClique3_triple ((G.mem_neighborFinset v w).mp hwA) hwq ((G.mem_neighborFinset v q).mp hqA)
      · exact isNClique3_triple hzp hpq_e hzq
    have hnotA : ∀ x ∈ ({x1, x2, x3, v} : Finset (Fin 9)), ∀ y ∈ ({u, w, z, p, q} : Finset (Fin 9)), x ≠ y := by
      intro x hx y hy hxy
      have hyA : y ∈ A := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl <;> assumption
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h | h
      · exact (Finset.mem_sdiff.mp (hX_eq ▸ by simp : x1 ∈ X)).2 (Finset.mem_insert_of_mem (h ▸ hxy ▸ hyA))
      · exact (Finset.mem_sdiff.mp (hX_eq ▸ by simp : x2 ∈ X)).2 (Finset.mem_insert_of_mem (h ▸ hxy ▸ hyA))
      · exact (Finset.mem_sdiff.mp (hX_eq ▸ by simp : x3 ∈ X)).2 (Finset.mem_insert_of_mem (h ▸ hxy ▸ hyA))
      · rw [← hxy, h] at hyA; exact G.loopless.irrefl v ((G.mem_neighborFinset v v).mp hyA)
    have hinter1 : ∀ s1 s2 : Finset (Fin 9), ∀ c0 : Fin 9, s1 ∩ s2 ⊆ {c0} → (s1 ∩ s2).card ≤ 1 :=
      fun _ _ _ h => le_trans (Finset.card_le_card h) (by simp)
    have h6k : 6 ≤ k := by
      have h01 : (t0 ∩ t1).card ≤ 1 := hinter1 t0 t1 x1 (fun y hy => by
        simp only [t0, t1, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        rcases hy.2 with h | h | h
        · exact h
        · rcases hy.1 with h1 | h1 | h1
          · exact absurd (h1.symm.trans h) (hnotA x1 (by simp) u (by simp))
          · exact absurd (h1.symm.trans h) (hnotA x2 (by simp) u (by simp))
          · exact absurd (h1.symm.trans h) (hnotA x3 (by simp) u (by simp))
        · rcases hy.1 with h1 | h1 | h1
          · exact absurd (h1.symm.trans h) (hnotA x1 (by simp) z (by simp))
          · exact absurd (h1.symm.trans h) (hnotA x2 (by simp) z (by simp))
          · exact absurd (h1.symm.trans h) (hnotA x3 (by simp) z (by simp)))
      have h02 : (t0 ∩ t2).card ≤ 1 := hinter1 t0 t2 x2 (fun y hy => by
        simp only [t0, t2, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        rcases hy.2 with h | h | h
        · exact h
        · rcases hy.1 with h1 | h1 | h1
          · exact absurd (h1.symm.trans h) (hnotA x1 (by simp) w (by simp))
          · exact absurd (h1.symm.trans h) (hnotA x2 (by simp) w (by simp))
          · exact absurd (h1.symm.trans h) (hnotA x3 (by simp) w (by simp))
        · rcases hy.1 with h1 | h1 | h1
          · exact absurd (h1.symm.trans h) (hnotA x1 (by simp) z (by simp))
          · exact absurd (h1.symm.trans h) (hnotA x2 (by simp) z (by simp))
          · exact absurd (h1.symm.trans h) (hnotA x3 (by simp) z (by simp)))
      have h03 : (t0 ∩ t3).card ≤ 1 := hinter1 t0 t3 v (fun y hy => by
        simp only [t0, t3, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        rcases hy.2 with h | h | h
        · exact h
        · rcases hy.1 with h1 | h1 | h1
          · exact absurd (h1.symm.trans h) (hnotA x1 (by simp) u (by simp))
          · exact absurd (h1.symm.trans h) (hnotA x2 (by simp) u (by simp))
          · exact absurd (h1.symm.trans h) (hnotA x3 (by simp) u (by simp))
        · rcases hy.1 with h1 | h1 | h1
          · exact absurd (h1.symm.trans h) (hnotA x1 (by simp) p (by simp))
          · exact absurd (h1.symm.trans h) (hnotA x2 (by simp) p (by simp))
          · exact absurd (h1.symm.trans h) (hnotA x3 (by simp) p (by simp)))
      have h04 : (t0 ∩ t4).card ≤ 1 := hinter1 t0 t4 v (fun y hy => by
        simp only [t0, t4, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        rcases hy.2 with h | h | h
        · exact h
        · rcases hy.1 with h1 | h1 | h1
          · exact absurd (h1.symm.trans h) (hnotA x1 (by simp) w (by simp))
          · exact absurd (h1.symm.trans h) (hnotA x2 (by simp) w (by simp))
          · exact absurd (h1.symm.trans h) (hnotA x3 (by simp) w (by simp))
        · rcases hy.1 with h1 | h1 | h1
          · exact absurd (h1.symm.trans h) (hnotA x1 (by simp) q (by simp))
          · exact absurd (h1.symm.trans h) (hnotA x2 (by simp) q (by simp))
          · exact absurd (h1.symm.trans h) (hnotA x3 (by simp) q (by simp)))
      have h05 : (t0 ∩ t5).card ≤ 1 := hinter1 t0 t5 z (fun y hy => by
        simp only [t0, t5, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        rcases hy.2 with h | h | h
        · exact h
        · rcases hy.1 with h1 | h1 | h1
          · exact absurd (h1.symm.trans h) (hnotA x1 (by simp) p (by simp))
          · exact absurd (h1.symm.trans h) (hnotA x2 (by simp) p (by simp))
          · exact absurd (h1.symm.trans h) (hnotA x3 (by simp) p (by simp))
        · rcases hy.1 with h1 | h1 | h1
          · exact absurd (h1.symm.trans h) (hnotA x1 (by simp) q (by simp))
          · exact absurd (h1.symm.trans h) (hnotA x2 (by simp) q (by simp))
          · exact absurd (h1.symm.trans h) (hnotA x3 (by simp) q (by simp)))
      have h12 : (t1 ∩ t2).card ≤ 1 := hinter1 t1 t2 z (fun y hy => by
        simp only [t1, t2, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        rcases hy.1 with h1 | h1 | h1
        · rcases hy.2 with h2 | h2 | h2
          · exact absurd (h1.symm.trans h2) hx12
          · exact absurd (h1.symm.trans h2) (hnotA x1 (by simp) w (by simp))
          · exact absurd (h1.symm.trans h2) (hnotA x1 (by simp) z (by simp))
        · rcases hy.2 with h2 | h2 | h2
          · exact absurd (h2.symm.trans h1) (hnotA x2 (by simp) u (by simp))
          · exact absurd (h1.symm.trans h2) huw
          · exact absurd (h1.symm.trans h2) huz
        · exact h1)
      have h13 : (t1 ∩ t3).card ≤ 1 := hinter1 t1 t3 u (fun y hy => by
        simp only [t1, t3, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        rcases hy.1 with h1 | h1 | h1
        · rcases hy.2 with h2 | h2 | h2
          · exact absurd (h1.symm.trans h2) hx1_m.1
          · exact absurd (h1.symm.trans h2) (hnotA x1 (by simp) u (by simp))
          · exact absurd (h1.symm.trans h2) (hnotA x1 (by simp) p (by simp))
        · exact h1
        · rcases hy.2 with h2 | h2 | h2
          · exact absurd (h2.symm.trans h1) (hnotA v (by simp) z (by simp))
          · exact absurd (h1.symm.trans h2) huz.symm
          · exact absurd (h1.symm.trans h2) (Ne.symm hpz))
      have h14 : (t1 ∩ t4).card ≤ 1 := hinter1 t1 t4 v (fun y hy => by
        simp only [t1, t4, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        rcases hy.1 with h1 | h1 | h1
        · rcases hy.2 with h2 | h2 | h2
          · exact absurd (h1.symm.trans h2) hx1_m.1
          · exact absurd (h1.symm.trans h2) (hnotA x1 (by simp) w (by simp))
          · exact absurd (h1.symm.trans h2) (hnotA x1 (by simp) q (by simp))
        · rcases hy.2 with h2 | h2 | h2
          · exact absurd (h2.symm.trans h1) (hnotA v (by simp) u (by simp))
          · exact absurd (h1.symm.trans h2) huw
          · exact absurd (h1.symm.trans h2) (Ne.symm hqu)
        · rcases hy.2 with h2 | h2 | h2
          · exact absurd (h2.symm.trans h1) (hnotA v (by simp) z (by simp))
          · exact absurd (h1.symm.trans h2) hwz.symm
          · exact absurd (h1.symm.trans h2) (Ne.symm hqz))
      have h15 : (t1 ∩ t5).card ≤ 1 := hinter1 t1 t5 z (fun y hy => by
        simp only [t1, t5, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        rcases hy.1 with h1 | h1 | h1
        · rcases hy.2 with h2 | h2 | h2
          · exact absurd (h1.symm.trans h2) (hnotA x1 (by simp) z (by simp))
          · exact absurd (h1.symm.trans h2) (hnotA x1 (by simp) p (by simp))
          · exact absurd (h1.symm.trans h2) (hnotA x1 (by simp) q (by simp))
        · rcases hy.2 with h2 | h2 | h2
          · exact absurd (h1.symm.trans h2) huz
          · exact absurd (h1.symm.trans h2) (Ne.symm hpu)
          · exact absurd (h1.symm.trans h2) (Ne.symm hqu)
        · exact h1)
      have h23 : (t2 ∩ t3).card ≤ 1 := hinter1 t2 t3 v (fun y hy => by
        simp only [t2, t3, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        rcases hy.1 with h1 | h1 | h1
        · rcases hy.2 with h2 | h2 | h2
          · exact absurd (h1.symm.trans h2) hx2_m.1
          · exact absurd (h1.symm.trans h2) (hnotA x2 (by simp) u (by simp))
          · exact absurd (h1.symm.trans h2) (hnotA x2 (by simp) p (by simp))
        · rcases hy.2 with h2 | h2 | h2
          · exact absurd (h2.symm.trans h1) (hnotA v (by simp) w (by simp))
          · exact absurd (h1.symm.trans h2) huw.symm
          · exact absurd (h1.symm.trans h2) (Ne.symm hpw)
        · rcases hy.2 with h2 | h2 | h2
          · exact absurd (h2.symm.trans h1) (hnotA v (by simp) z (by simp))
          · exact absurd (h1.symm.trans h2) huz.symm
          · exact absurd (h1.symm.trans h2) (Ne.symm hpz))
      have h24 : (t2 ∩ t4).card ≤ 1 := hinter1 t2 t4 w (fun y hy => by
        simp only [t2, t4, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        rcases hy.1 with h1 | h1 | h1
        · rcases hy.2 with h2 | h2 | h2
          · exact absurd (h1.symm.trans h2) hx2_m.1
          · exact absurd (h1.symm.trans h2) (hnotA x2 (by simp) w (by simp))
          · exact absurd (h1.symm.trans h2) (hnotA x2 (by simp) q (by simp))
        · exact h1
        · rcases hy.2 with h2 | h2 | h2
          · exact absurd (h2.symm.trans h1) (hnotA v (by simp) z (by simp))
          · exact absurd (h1.symm.trans h2) hwz.symm
          · exact absurd (h1.symm.trans h2) (Ne.symm hqz))
      have h25 : (t2 ∩ t5).card ≤ 1 := hinter1 t2 t5 z (fun y hy => by
        simp only [t2, t5, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        rcases hy.1 with h1 | h1 | h1
        · rcases hy.2 with h2 | h2 | h2
          · exact absurd (h1.symm.trans h2) (hnotA x2 (by simp) z (by simp))
          · exact absurd (h1.symm.trans h2) (hnotA x2 (by simp) p (by simp))
          · exact absurd (h1.symm.trans h2) (hnotA x2 (by simp) q (by simp))
        · rcases hy.2 with h2 | h2 | h2
          · exact absurd (h1.symm.trans h2) hwz
          · exact absurd (h1.symm.trans h2) (Ne.symm hpw)
          · exact absurd (h1.symm.trans h2) (Ne.symm hqw)
        · exact h1)
      have h34 : (t3 ∩ t4).card ≤ 1 := hinter1 t3 t4 v (fun y hy => by
        simp only [t3, t4, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        rcases hy.1 with h1 | h1 | h1
        · exact h1
        · rcases hy.2 with h2 | h2 | h2
          · exact h2
          · exact absurd (h1.symm.trans h2) huw
          · exact absurd (h1.symm.trans h2) (Ne.symm hqu)
        · rcases hy.2 with h2 | h2 | h2
          · exact h2
          · exact absurd (h1.symm.trans h2) hpw
          · exact absurd (h1.symm.trans h2) hpq)
      have h35 : (t3 ∩ t5).card ≤ 1 := hinter1 t3 t5 p (fun y hy => by
        simp only [t3, t5, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        rcases hy.1 with h1 | h1 | h1
        · rcases hy.2 with h2 | h2 | h2
          · exact absurd (h1.symm.trans h2) (hnotA v (by simp) z (by simp))
          · exact absurd (h1.symm.trans h2) (hnotA v (by simp) p (by simp))
          · exact absurd (h1.symm.trans h2) (hnotA v (by simp) q (by simp))
        · rcases hy.2 with h2 | h2 | h2
          · exact absurd (h1.symm.trans h2) huz
          · exact absurd (h1.symm.trans h2) (Ne.symm hpu)
          · exact absurd (h1.symm.trans h2) (Ne.symm hqu)
        · exact h1)
      have h45 : (t4 ∩ t5).card ≤ 1 := hinter1 t4 t5 q (fun y hy => by
        simp only [t4, t5, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        rcases hy.1 with h1 | h1 | h1
        · rcases hy.2 with h2 | h2 | h2
          · exact absurd (h1.symm.trans h2) (hnotA v (by simp) z (by simp))
          · exact absurd (h1.symm.trans h2) (hnotA v (by simp) p (by simp))
          · exact absurd (h1.symm.trans h2) (hnotA v (by simp) q (by simp))
        · rcases hy.2 with h2 | h2 | h2
          · exact absurd (h1.symm.trans h2) hwz
          · exact absurd (h1.symm.trans h2) (Ne.symm hpw)
          · exact absurd (h1.symm.trans h2) (Ne.symm hqw)
        · exact h1)
      exact packing_of_vec6 hM t0 t1 t2 t3 t4 t5
        (hcliq_all 0) (hcliq_all 1) (hcliq_all 2) (hcliq_all 3) (hcliq_all 4) (hcliq_all 5)
        h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    omega

private lemma no_minimal_9_deg5 {k : ℕ} {G : SimpleGraph (Fin 9)} [DecidableRel G.Adj]
    (hM : MinimalHyp 9 G k)
    (hbal : 126 * (2 * k + 1) ≤ 56 * G.edgeFinset.card)
    (hadd : G.edgeFinset.card + (missingEdges G).card = Nat.choose 9 2)
    (hch : Nat.choose 9 2 = 36)
    (hm5 : ¬ (missingEdges G).card ≤ 5)
    (v : Fin 9) (hdeg5 : G.degree v = 5) : False := by
  let A := G.neighborFinset v
  have hA5 : A.card = 5 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg5]
  have hNv_card : (insert v A).card = 6 := by rw [Finset.card_insert_of_notMem (by simp [A]), hA5]
  let X := (Finset.univ : Finset (Fin 9)) \ insert v A
  have hX3 : X.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hNv_card]
  rcases Finset.card_eq_three.mp hX3 with ⟨x1, x2, x3, hx12, hx13, hx23, hX_eq⟩
  have hx_mem : ∀ x ∈ ({x1, x2, x3} : Finset (Fin 9)), x ≠ v ∧ ¬ G.Adj v x := by
    intro x hx
    have : x ∈ X := hX_eq ▸ hx
    rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at this
    exact ⟨this.2.1, fun h => this.2.2 ((G.mem_neighborFinset v x).mpr h)⟩
  have hx1_m := hx_mem x1 (by simp)
  have hx2_m := hx_mem x2 (by simp)
  have hx3_m := hx_mem x3 (by simp)
  -- Partition missingEdges G into: M0 (at v, card 3), MA (in A, card r <= 1), MX (in X, card c), MXA (between X and A, card b)!
  let M0 : Finset (Sym2 (Fin 9)) := {s(v, x1), s(v, x2), s(v, x3)}
  let MA := (missingEdges G).filter (fun e =>
    Sym2.lift ⟨fun a b => decide (a ∈ A ∧ b ∈ A), fun _ _ => by simp [and_comm]⟩ e)
  let MX := (missingEdges G).filter (fun e =>
    Sym2.lift ⟨fun a b => decide (a ∈ X ∧ b ∈ X), fun _ _ => by simp [and_comm]⟩ e)
  let MXA := (missingEdges G).filter (fun e =>
    Sym2.lift ⟨fun a b => decide ((a ∈ X ∧ b ∈ A) ∨ (a ∈ A ∧ b ∈ X)),
      fun _ _ => by simp [or_comm, and_comm]⟩ e)
  have hr_le1 : MA.card ≤ 1 := by
    have hsub : MA ⊆ (missingEdges G).filter (fun e =>
        Sym2.lift ⟨fun a b => decide (a ∈ insert v A ∧ b ∈ insert v A),
          fun _ _ => by simp [and_comm]⟩ e) := by
      intro e he; induction e using Sym2.ind with
      | _ a b =>
        rw [Finset.mem_filter] at he ⊢
        simp only [Sym2.lift_mk, decide_eq_true_eq] at he ⊢
        exact ⟨he.1, Finset.mem_insert_of_mem he.2.1, Finset.mem_insert_of_mem he.2.2⟩
    exact le_trans (Finset.card_le_card hsub) (card_missing_in_deg5_closed hM hdeg5)
  have hM0_card : M0.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hx12, hx13, hx2_m.1.symm, hx3_m.1.symm]),
      Finset.card_insert_of_notMem (by simp [hx23, hx3_m.1.symm]),
      Finset.card_singleton]
  have hM0_sub : M0 ⊆ missingEdges G := by
    intro e he; simp only [M0, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact mem_missingEdges.mpr ⟨hx1_m.1.symm, hx1_m.2⟩
    · exact mem_missingEdges.mpr ⟨hx2_m.1.symm, hx2_m.2⟩
    · exact mem_missingEdges.mpr ⟨hx3_m.1.symm, hx3_m.2⟩
  have hm_decomp : (missingEdges G).card = 3 + MA.card + MX.card + MXA.card := by
    have hpart : missingEdges G = M0 ∪ MA ∪ MX ∪ MXA := by
      ext e; induction e using Sym2.ind with
      | _ a b =>
        simp only [MA, MX, MXA, Finset.mem_union, Finset.mem_filter, Sym2.lift_mk, decide_eq_true_eq]
        constructor
        · intro he
          have hab := mem_missingEdges.mp he
          by_cases hav : a = v
          · subst hav
            have hbX : b ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
              rw [Finset.mem_insert, not_or]
              exact ⟨hab.1.symm, fun h => hab.2 ((G.mem_neighborFinset a b).mp h)⟩⟩
            rw [hX_eq] at hbX; simp only [Finset.mem_insert, Finset.mem_singleton] at hbX
            left; left; left; simp only [M0, Finset.mem_insert, Finset.mem_singleton]; grind
          by_cases hbv : b = v
          · subst hbv
            have haX : a ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
              rw [Finset.mem_insert, not_or]
              exact ⟨hab.1, fun h => hab.2 ((G.mem_neighborFinset b a).mp h).symm⟩⟩
            rw [hX_eq] at haX; simp only [Finset.mem_insert, Finset.mem_singleton] at haX
            left; left; left
            rcases haX with rfl | rfl | rfl
            · rw [Sym2.eq_swap]; simp [M0]
            · rw [Sym2.eq_swap]; simp [M0]
            · rw [Sym2.eq_swap]; simp [M0]
          have ha_or : a ∈ A ∨ a ∈ X := by
            by_cases h : a ∈ A; exact Or.inl h
            exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [Finset.mem_insert, not_or]; exact ⟨hav, h⟩⟩)
          have hb_or : b ∈ A ∨ b ∈ X := by
            by_cases h : b ∈ A; exact Or.inl h
            exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [Finset.mem_insert, not_or]; exact ⟨hbv, h⟩⟩)
          rcases ha_or with haA | haX <;> rcases hb_or with hbA | hbX
          · exact Or.inl (Or.inl (Or.inr ⟨he, haA, hbA⟩))
          · exact Or.inr ⟨he, Or.inr ⟨haA, hbX⟩⟩
          · exact Or.inr ⟨he, Or.inl ⟨haX, hbA⟩⟩
          · exact Or.inl (Or.inr ⟨he, haX, hbX⟩)
        · rintro (((h | h) | h) | h)
          · exact hM0_sub h
          · exact h.1
          · exact h.1
          · exact h.1
    have hdisj_AX : ∀ u : Fin 9, ¬ (u ∈ A ∧ u ∈ X) := fun u ⟨h1, h2⟩ =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_insert_of_mem h1)
    have hv_notA : v ∉ A := by simp [A]
    have hv_notX : v ∉ X := by simp [X]
    have hd1 : Disjoint M0 MA := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [M0, Finset.mem_insert, Finset.mem_singleton] at h1
      rw [Finset.mem_filter] at h2
      rcases h1 with rfl | rfl | rfl <;> simp [hv_notA] at h2
    have hd2 : Disjoint (M0 ∪ MA) MX := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rw [Finset.mem_filter] at h2
      rcases Finset.mem_union.mp h1 with h1 | h1
      · simp only [M0, Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with rfl | rfl | rfl <;> simp [hv_notX] at h2
      · rw [Finset.mem_filter] at h1
        induction e using Sym2.ind with
        | _ a b => simp only [Sym2.lift_mk, decide_eq_true_eq] at h1 h2; exact hdisj_AX a ⟨h1.2.1, h2.2.1⟩
    have hd3 : Disjoint (M0 ∪ MA ∪ MX) MXA := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rw [Finset.mem_filter] at h2
      rcases Finset.mem_union.mp h1 with h1 | h1
      · rcases Finset.mem_union.mp h1 with h1 | h1
        · simp only [M0, Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with rfl | rfl | rfl <;> simp [hv_notA, hv_notX] at h2
        · rw [Finset.mem_filter] at h1
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Sym2.lift_mk, decide_eq_true_eq] at h1 h2
            rcases h2.2 with ⟨h, _⟩ | ⟨_, h⟩
            · exact hdisj_AX a ⟨h1.2.1, h⟩
            · exact hdisj_AX b ⟨h1.2.2, h⟩
      · rw [Finset.mem_filter] at h1
        induction e using Sym2.ind with
        | _ a b =>
          simp only [Sym2.lift_mk, decide_eq_true_eq] at h1 h2
          rcases h2.2 with ⟨_, h⟩ | ⟨h, _⟩
          · exact hdisj_AX b ⟨h, h1.2.2⟩
          · exact hdisj_AX a ⟨h, h1.2.1⟩
    rw [hpart, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, hM0_card]
  -- Bipartition (A, {v} u X): internal edges <= (10 - MA.card) + (3 - MX.card)!
  have hbip_A : 2 * k + 1 + MA.card + MX.card ≤ 13 := by
    have hlo := bipartition_lower hM A
    -- Every edge in internalEdges G A is either inside A (10 - MA.card) or inside X (3 - MX.card)!
    let EA := (internalEdges G A).filter (fun e =>
      Sym2.lift ⟨fun a b => decide (a ∈ A ∧ b ∈ A), fun _ _ => by simp [and_comm]⟩ e)
    let EX := (internalEdges G A).filter (fun e =>
      Sym2.lift ⟨fun a b => decide (a ∈ X ∧ b ∈ X), fun _ _ => by simp [and_comm]⟩ e)
    have hsub_int : internalEdges G A ⊆ EA ∪ EX := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_internalEdges] at he
        by_cases ha : a ∈ A
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem_internalEdges.mpr he,
            by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨ha, he.2.mp ha⟩⟩)
        · have hb : b ∉ A := fun h => ha (he.2.mpr h)
          have hav : a ≠ v := fun h => hb ((G.mem_neighborFinset v b).mpr (h ▸ he.1))
          have hbv : b ≠ v := fun h => ha ((G.mem_neighborFinset v a).mpr (h ▸ he.1.symm))
          have haX : a ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [Finset.mem_insert, not_or]; exact ⟨hav, ha⟩⟩
          have hbX : b ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [Finset.mem_insert, not_or]; exact ⟨hbv, hb⟩⟩
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_internalEdges.mpr he,
            by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨haX, hbX⟩⟩)
    have hEA_add : EA.card + MA.card ≤ 10 := by
      have hdisj : Disjoint EA MA := by
        rw [Finset.disjoint_left]; intro e h1 h2
        induction e using Sym2.ind with
        | _ a b =>
          rw [Finset.mem_filter, mem_internalEdges] at h1
          rw [Finset.mem_filter, mem_missingEdges] at h2
          exact h2.1.2 h1.1.1
      rw [← Finset.card_union_of_disjoint hdisj]
      have hsub : EA ∪ MA ⊆ (A.offDiag).image (fun p => s(p.1, p.2)) := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          rcases Finset.mem_union.mp he with h | h
          · rw [Finset.mem_filter, mem_internalEdges] at h
            simp only [Sym2.lift_mk, decide_eq_true_eq] at h
            exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨h.2.1, h.2.2, G.ne_of_adj h.1.1⟩, rfl⟩
          · rw [Finset.mem_filter, mem_missingEdges] at h
            simp only [Sym2.lift_mk, decide_eq_true_eq] at h
            exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨h.2.1, h.2.2, h.1.1⟩, rfl⟩
      -- Better: compare with A.powersetCard 2!
      have hsub2 : EA ∪ MA ⊆ (A.powersetCard 2).image (fun s =>
          if h : ∃ a b, a ≠ b ∧ s = {a, b} then s(h.choose, h.choose_spec.choose) else s(v, v)) := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          have hmem : a ∈ A ∧ b ∈ A ∧ a ≠ b := by
            rcases Finset.mem_union.mp he with h | h
            · rw [Finset.mem_filter, mem_internalEdges] at h
              simp only [Sym2.lift_mk, decide_eq_true_eq] at h
              exact ⟨h.2.1, h.2.2, G.ne_of_adj h.1.1⟩
            · rw [Finset.mem_filter, mem_missingEdges] at h
              simp only [Sym2.lift_mk, decide_eq_true_eq] at h
              exact ⟨h.2.1, h.2.2, h.1.1⟩
          refine Finset.mem_image.mpr ⟨{a, b}, Finset.mem_powersetCard.mpr ⟨by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl; exact hmem.1; exact hmem.2.1,
            by rw [Finset.card_insert_of_notMem (by simp [hmem.2.2]), Finset.card_singleton]⟩, ?_⟩
          have hex : ∃ p q, p ≠ q ∧ ({a, b} : Finset (Fin 9)) = {p, q} := ⟨a, b, hmem.2.2, rfl⟩
          rw [dif_pos hex]
          set p := hex.choose
          set q := hex.choose_spec.choose
          have hspec : p ≠ q ∧ ({a, b} : Finset (Fin 9)) = {p, q} := hex.choose_spec.choose_spec
          have h1 : p ∈ ({a, b} : Finset (Fin 9)) := by rw [hspec.2]; simp
          have h2 : q ∈ ({a, b} : Finset (Fin 9)) := by rw [hspec.2]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          change s(p, q) = s(a, b)
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact absurd (h1.trans h2.symm) hspec.1
          · rw [h1, h2]
          · rw [h1, h2, Sym2.eq_swap]
          · exact absurd (h1.trans h2.symm) hspec.1
      calc (EA ∪ MA).card ≤ _ := Finset.card_le_card hsub2
        _ ≤ (A.powersetCard 2).card := Finset.card_image_le
        _ = Nat.choose 5 2 := by rw [Finset.card_powersetCard, hA5]
        _ = 10 := by decide
    have hEX_add : EX.card + MX.card ≤ 3 := by
      have hdisj : Disjoint EX MX := by
        rw [Finset.disjoint_left]; intro e h1 h2
        induction e using Sym2.ind with
        | _ a b =>
          rw [Finset.mem_filter, mem_internalEdges] at h1
          rw [Finset.mem_filter, mem_missingEdges] at h2
          exact h2.1.2 h1.1.1
      rw [← Finset.card_union_of_disjoint hdisj]
      have hsub3 : EX ∪ MX ⊆ {s(x1, x2), s(x1, x3), s(x2, x3)} := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          have hmem : a ∈ X ∧ b ∈ X ∧ a ≠ b := by
            rcases Finset.mem_union.mp he with h | h
            · rw [Finset.mem_filter, mem_internalEdges] at h
              simp only [Sym2.lift_mk, decide_eq_true_eq] at h
              exact ⟨h.2.1, h.2.2, G.ne_of_adj h.1.1⟩
            · rw [Finset.mem_filter, mem_missingEdges] at h
              simp only [Sym2.lift_mk, decide_eq_true_eq] at h
              exact ⟨h.2.1, h.2.2, h.1.1⟩
          rw [hX_eq] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          rcases hmem.1 with rfl | rfl | rfl <;> rcases hmem.2.1 with rfl | rfl | rfl
          · exact absurd rfl hmem.2.2
          · simp
          · simp
          · rw [Sym2.eq_swap]; simp
          · exact absurd rfl hmem.2.2
          · simp
          · rw [Sym2.eq_swap]; simp
          · rw [Sym2.eq_swap]; simp
          · exact absurd rfl hmem.2.2
      have hle := Finset.card_le_card hsub3
      have h3c : ({s(x1, x2), s(x1, x3), s(x2, x3)} : Finset (Sym2 (Fin 9))).card ≤ 3 := by
        have := Finset.card_insert_le (s(x1, x2)) {s(x1, x3), s(x2, x3)}
        have := Finset.card_insert_le (s(x1, x3)) {s(x2, x3)}
        simp only [Finset.card_singleton] at *; omega
      omega
    have h1 := Finset.card_le_card hsub_int
    have h2 := Finset.card_union_le EA EX
    omega
  -- Degree bound on each x ∈ X: deg_{Gbar}(x) <= 3, and s(v, x) is already missing!
  have hmiss_X_each : ∀ x ∈ X,
      ((MX.filter (fun e => x ∈ e)).card + (MXA.filter (fun e => x ∈ e)).card) ≤ 2 := by
    intro x hx
    have htot : ((missingEdges G).filter (fun e => x ∈ e)).card ≤ 3 := by
      rw [card_missing_at]; have := deg_ge_5 hM x; omega
    have hvx_mem : s(v, x) ∈ (missingEdges G).filter (fun e => x ∈ e) := by
      have hxm : x ≠ v ∧ ¬ G.Adj v x := by
        rw [hX_eq] at hx; exact hx_mem x hx
      exact Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨hxm.1.symm, hxm.2⟩, by simp⟩
    have hdisj1 : Disjoint (MX.filter (fun e => x ∈ e)) (MXA.filter (fun e => x ∈ e)) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rw [Finset.mem_filter, Finset.mem_filter] at h1 h2
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.lift_mk, decide_eq_true_eq] at h1 h2
        rcases h2.1.2 with ⟨_, h⟩ | ⟨h, _⟩
        · exact (Finset.mem_sdiff.mp h1.1.2.2).2 (Finset.mem_insert_of_mem h)
        · exact (Finset.mem_sdiff.mp h1.1.2.1).2 (Finset.mem_insert_of_mem h)
    have hnot_vx : s(v, x) ∉ MX.filter (fun e => x ∈ e) ∪ MXA.filter (fun e => x ∈ e) := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · rw [Finset.mem_filter, Finset.mem_filter] at h
        simp only [Sym2.lift_mk, decide_eq_true_eq] at h
        exact (Finset.mem_sdiff.mp h.1.2.1).2 (Finset.mem_insert_self _ _)
      · rw [Finset.mem_filter, Finset.mem_filter] at h
        simp only [Sym2.lift_mk, decide_eq_true_eq] at h
        rcases h.1.2 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_insert_self _ _)
        · exact G.loopless.irrefl v ((G.mem_neighborFinset v v).mp h1)
    have hsub : insert s(v, x) (MX.filter (fun e => x ∈ e) ∪ MXA.filter (fun e => x ∈ e)) ⊆
        (missingEdges G).filter (fun e => x ∈ e) := by
      intro e he
      rw [Finset.mem_insert] at he
      rcases he with rfl | he
      · exact hvx_mem
      · rcases Finset.mem_union.mp he with h | h
        · rw [Finset.mem_filter, Finset.mem_filter] at h
          exact Finset.mem_filter.mpr ⟨h.1.1, h.2⟩
        · rw [Finset.mem_filter, Finset.mem_filter] at h
          exact Finset.mem_filter.mpr ⟨h.1.1, h.2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot_vx, Finset.card_union_of_disjoint hdisj1] at hle
    omega
  -- Summing over X gives 2 * MX.card + MXA.card ≤ 6!
  have h2cb : 2 * MX.card + MXA.card ≤ 6 := by
    have hsum_MX : ∑ x ∈ X, (MX.filter (fun e => x ∈ e)).card = 2 * MX.card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      have heach : ∀ e ∈ MX, ∑ x ∈ X, (if x ∈ e then 1 else 0) = 2 := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          rw [Finset.mem_filter, mem_missingEdges] at he
          simp only [Sym2.lift_mk, decide_eq_true_eq] at he
          have : ∑ x ∈ X, (if x ∈ s(a, b) then 1 else 0) = (X.filter (fun x => x ∈ s(a, b))).card := by
            rw [Finset.card_filter]
          rw [this]
          have hfeq : X.filter (fun x => x ∈ s(a, b)) = {a, b} := by
            ext z; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl; exact he.2.1; exact he.2.2, h⟩⟩
          rw [hfeq, Finset.card_insert_of_notMem (by simp [he.1.1]), Finset.card_singleton]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum_MXA : ∑ x ∈ X, (MXA.filter (fun e => x ∈ e)).card = MXA.card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      have heach : ∀ e ∈ MXA, ∑ x ∈ X, (if x ∈ e then 1 else 0) = 1 := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          rw [Finset.mem_filter, mem_missingEdges] at he
          simp only [Sym2.lift_mk, decide_eq_true_eq] at he
          have : ∑ x ∈ X, (if x ∈ s(a, b) then 1 else 0) = (X.filter (fun x => x ∈ s(a, b))).card := by
            rw [Finset.card_filter]
          rw [this]
          rcases he.2 with ⟨haX, hbA⟩ | ⟨haA, hbX⟩
          · have hfeq : X.filter (fun x => x ∈ s(a, b)) = {a} := by
              ext z; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
              constructor
              · rintro ⟨hzX, rfl | rfl⟩; rfl; exact absurd (Finset.mem_insert_of_mem hbA) (Finset.mem_sdiff.mp hzX).2
              · rintro rfl; exact ⟨haX, Or.inl rfl⟩
            rw [hfeq, Finset.card_singleton]
          · have hfeq : X.filter (fun x => x ∈ s(a, b)) = {b} := by
              ext z; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
              constructor
              · rintro ⟨hzX, rfl | rfl⟩; exact absurd (Finset.mem_insert_of_mem haA) (Finset.mem_sdiff.mp hzX).2; rfl
              · rintro rfl; exact ⟨hbX, Or.inr rfl⟩
            rw [hfeq, Finset.card_singleton]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_one]
    have hsum_le : ∑ x ∈ X, ((MX.filter (fun e => x ∈ e)).card + (MXA.filter (fun e => x ∈ e)).card) ≤ 6 := by
      calc _ ≤ ∑ _x ∈ X, 2 := Finset.sum_le_sum hmiss_X_each
        _ = 6 := by rw [Finset.sum_const, hX3]; decide
    rw [Finset.sum_add_distrib, hsum_MX, hsum_MXA] at hsum_le
    exact hsum_le
  -- Helper: P9_sub2 mapping 0 -> v, 1 -> y1, 2 -> y2, 3 -> y3, and optionally 6 -> a!
  have hP9_sub2_len : P9_sub2.length = 10 := by decide
  by_cases hMX_pos : 1 ≤ MX.card
  · -- c >= 1: pick a missing edge s(y1, y2) in MX, let y3 be the 3rd vertex of X!
    rcases Finset.card_pos.mp (by omega : 0 < MX.card) with ⟨e0, he0⟩
    induction e0 using Sym2.ind with
    | _ y1 y2 =>
      rw [Finset.mem_filter, mem_missingEdges] at he0
      simp only [Sym2.lift_mk, decide_eq_true_eq] at he0
      rcases he0 with ⟨⟨hy12, hny12⟩, hy1X, hy2X⟩
      have hy12_sub : ({y1, y2} : Finset (Fin 9)) ⊆ X := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hy3_card : (X \ {y1, y2}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hy12_sub, hX3,
          Finset.card_insert_of_notMem (by simp [hy12]), Finset.card_singleton]
      rcases Finset.card_eq_one.mp hy3_card with ⟨y3, hy3_eq⟩
      have hy3_mem : y3 ∈ X \ {y1, y2} := hy3_eq ▸ by simp
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hy3_mem
      rcases hy3_mem with ⟨hy3X, hy31, hy32⟩
      have hy_nv : ∀ y ∈ X, y ≠ v ∧ ¬ G.Adj v y := fun y hy => hx_mem y (hX_eq ▸ hy)
      have hv_y1 := hy_nv y1 hy1X
      have hv_y2 := hy_nv y2 hy2X
      have hv_y3 := hy_nv y3 hy3X
      by_cases hy3_missA : ∃ a ∈ A, ¬ G.Adj y3 a
      · rcases hy3_missA with ⟨a, haA, hny3a⟩
        have ha_nv : a ≠ v := (G.ne_of_adj ((G.mem_neighborFinset v a).mp haA)).symm
        have ha_notX : ∀ y ∈ X, a ≠ y := fun y hy h =>
          (Finset.mem_sdiff.mp hy).2 (Finset.mem_insert_of_mem (h ▸ haA))
        let f : Fin 9 → Fin 9 := fun i =>
          if i = 0 then v else if i = 1 then y1 else if i = 2 then y2 else if i = 3 then y3 else a
        rcases exists_perm_of_inj ({0, 1, 2, 3, 6} : Finset (Fin 9)) f (by
          intro i hi j hj hij
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
          rcases hi with rfl | rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl
          all_goals simp only [f, ↓reduceIte,
            (by decide : (1 : Fin 9) ≠ 0), (by decide : (2 : Fin 9) ≠ 0),
            (by decide : (3 : Fin 9) ≠ 0), (by decide : (6 : Fin 9) ≠ 0),
            (by decide : (2 : Fin 9) ≠ 1), (by decide : (3 : Fin 9) ≠ 1),
            (by decide : (6 : Fin 9) ≠ 1), (by decide : (3 : Fin 9) ≠ 2),
            (by decide : (6 : Fin 9) ≠ 2), (by decide : (6 : Fin 9) ≠ 3)] at hij
          all_goals first | rfl | exact absurd hij hv_y1.1.symm | exact absurd hij.symm hv_y1.1.symm |
            exact absurd hij hv_y2.1.symm | exact absurd hij.symm hv_y2.1.symm |
            exact absurd hij hv_y3.1.symm | exact absurd hij.symm hv_y3.1.symm |
            exact absurd hij ha_nv.symm | exact absurd hij.symm ha_nv.symm |
            exact absurd hij hy12 | exact absurd hij.symm hy12 |
            exact absurd hij (Ne.symm hy31) | exact absurd hij.symm (Ne.symm hy31) |
            exact absurd hij (Ne.symm hy32) | exact absurd hij.symm (Ne.symm hy32) |
            exact absurd hij (ha_notX y1 hy1X).symm | exact absurd hij.symm (ha_notX y1 hy1X).symm |
            exact absurd hij (ha_notX y2 hy2X).symm | exact absurd hij.symm (ha_notX y2 hy2X).symm |
            exact absurd hij (ha_notX y3 hy3X).symm | exact absurd hij.symm (ha_notX y3 hy3X).symm) with ⟨σ, hσ⟩
        have hσ0 : σ 0 = v := by simpa [f] using hσ 0 (by simp)
        have hσ1 : σ 1 = y1 := by simpa [f] using hσ 1 (by simp)
        have hσ2 : σ 2 = y2 := by simpa [f] using hσ 2 (by simp)
        have hσ3 : σ 3 = y3 := by simpa [f] using hσ 3 (by simp)
        have hσ6 : σ 6 = a := by simpa [f] using hσ 6 (by simp)
        have hp := packing_from_perm_avoid hM P9_sub2 valid_P9_sub2 U9_sub2 unused_U9_sub2 σ
        let C : Finset (Sym2 (Fin 9)) := {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(3, 6)}
        have hC_sub1 : C ⊆ (missingEdges G).image (Sym2.map σ.symm) := by
          intro e he; simp only [C, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl | rfl
          · exact Finset.mem_image.mpr ⟨s(v, y1), mem_missingEdges.mpr ⟨hv_y1.1.symm, hv_y1.2⟩, by rw [← hσ0, ← hσ1]; simp⟩
          · exact Finset.mem_image.mpr ⟨s(v, y2), mem_missingEdges.mpr ⟨hv_y2.1.symm, hv_y2.2⟩, by rw [← hσ0, ← hσ2]; simp⟩
          · exact Finset.mem_image.mpr ⟨s(v, y3), mem_missingEdges.mpr ⟨hv_y3.1.symm, hv_y3.2⟩, by rw [← hσ0, ← hσ3]; simp⟩
          · exact Finset.mem_image.mpr ⟨s(y1, y2), mem_missingEdges.mpr ⟨hy12, hny12⟩, by rw [← hσ1, ← hσ2]; simp⟩
          · exact Finset.mem_image.mpr ⟨s(y3, a), mem_missingEdges.mpr ⟨(ha_notX y3 hy3X).symm, hny3a⟩, by rw [← hσ3, ← hσ6]; simp⟩
        have hC_sub2 : C ⊆ (U9_sub2.map (fun e => s(e.1, e.2))).toFinset := by
          intro e he; simp only [C, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [U9_sub2]
        have hC_card : C.card = 5 := by
          simp only [C]
          rw [Finset.card_insert_of_notMem (by simp),
            Finset.card_insert_of_notMem (by simp),
            Finset.card_insert_of_notMem (by simp),
            Finset.card_insert_of_notMem (by simp),
            Finset.card_singleton]
        have hdiff := card_sdiff_ge_of_subset hC_sub1 hC_sub2
        rw [card_image_sym2_perm, hC_card] at hdiff
        omega
      · -- y3 has NO missing edges to A! So MXA.card <= 2!
        push Not at hy3_missA
        have hMXA_le2 : MXA.card ≤ 2 := by
          have h1 := hmiss_X_each y1 hy1X
          have h2 := hmiss_X_each y2 hy2X
          have hy1_MX : 1 ≤ (MX.filter (fun e => y1 ∈ e)).card :=
            Finset.card_pos.mpr ⟨s(y1, y2), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨hy12, hny12⟩,
              by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hy1X, hy2X⟩⟩, by simp⟩⟩
          have hy2_MX : 1 ≤ (MX.filter (fun e => y2 ∈ e)).card :=
            Finset.card_pos.mpr ⟨s(y1, y2), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨hy12, hny12⟩,
              by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hy1X, hy2X⟩⟩, by simp⟩⟩
          have hsub : MXA ⊆ MXA.filter (fun e => y1 ∈ e) ∪ MXA.filter (fun e => y2 ∈ e) := by
            intro e he
            induction e using Sym2.ind with
            | _ a b =>
              rw [Finset.mem_filter, mem_missingEdges] at he
              simp only [Sym2.lift_mk, decide_eq_true_eq] at he
              have hX3_eq : X = {y1, y2, y3} := by
                ext z; constructor
                · intro hz
                  by_cases hz12 : z ∈ ({y1, y2} : Finset (Fin 9))
                  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz12 ⊢; grind
                  · have : z ∈ X \ {y1, y2} := Finset.mem_sdiff.mpr ⟨hz, hz12⟩
                    rw [hy3_eq, Finset.mem_singleton] at this; simp [this]
                · intro hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl | rfl <;> assumption
              rcases he.2 with ⟨haX, hbA⟩ | ⟨haA, hbX⟩
              · rw [hX3_eq] at haX; simp only [Finset.mem_insert, Finset.mem_singleton] at haX
                rcases haX with rfl | rfl | rfl
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_missingEdges.mpr he.1, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact Or.inl ⟨hy1X, hbA⟩⟩, by simp⟩)
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_missingEdges.mpr he.1, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact Or.inl ⟨hy2X, hbA⟩⟩, by simp⟩)
                · exact absurd (hy3_missA b hbA) he.1.2
              · rw [hX3_eq] at hbX; simp only [Finset.mem_insert, Finset.mem_singleton] at hbX
                rcases hbX with rfl | rfl | rfl
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_missingEdges.mpr he.1, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact Or.inr ⟨haA, hy1X⟩⟩, by simp⟩)
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_missingEdges.mpr he.1, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact Or.inr ⟨haA, hy2X⟩⟩, by simp⟩)
                · exact absurd (hy3_missA a haA).symm he.1.2
          have hle1 := Finset.card_le_card hsub
          have hle2 := Finset.card_union_le (MXA.filter (fun e => y1 ∈ e)) (MXA.filter (fun e => y2 ∈ e))
          omega
        let f : Fin 9 → Fin 9 := fun i =>
          if i = 0 then v else if i = 1 then y1 else if i = 2 then y2 else y3
        rcases exists_perm_of_inj ({0, 1, 2, 3} : Finset (Fin 9)) f (by
          intro i hi j hj hij
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
          rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
          all_goals simp only [f, ↓reduceIte,
            (by decide : (1 : Fin 9) ≠ 0), (by decide : (2 : Fin 9) ≠ 0),
            (by decide : (3 : Fin 9) ≠ 0), (by decide : (2 : Fin 9) ≠ 1),
            (by decide : (3 : Fin 9) ≠ 1), (by decide : (3 : Fin 9) ≠ 2)] at hij
          all_goals first | rfl | exact absurd hij hv_y1.1.symm | exact absurd hij.symm hv_y1.1.symm |
            exact absurd hij hv_y2.1.symm | exact absurd hij.symm hv_y2.1.symm |
            exact absurd hij hv_y3.1.symm | exact absurd hij.symm hv_y3.1.symm |
            exact absurd hij hy12 | exact absurd hij.symm hy12 |
            exact absurd hij (Ne.symm hy31) | exact absurd hij.symm (Ne.symm hy31) |
            exact absurd hij (Ne.symm hy32) | exact absurd hij.symm (Ne.symm hy32)) with ⟨σ, hσ⟩
        have hσ0 : σ 0 = v := by simpa [f] using hσ 0 (by simp)
        have hσ1 : σ 1 = y1 := by simpa [f] using hσ 1 (by simp)
        have hσ2 : σ 2 = y2 := by simpa [f] using hσ 2 (by simp)
        have hσ3 : σ 3 = y3 := by simpa [f] using hσ 3 (by simp)
        have hp := packing_from_perm_avoid hM P9_sub2 valid_P9_sub2 U9_sub2 unused_U9_sub2 σ
        let C : Finset (Sym2 (Fin 9)) := {s(0, 1), s(0, 2), s(0, 3), s(1, 2)}
        have hC_sub1 : C ⊆ (missingEdges G).image (Sym2.map σ.symm) := by
          intro e he; simp only [C, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl
          · exact Finset.mem_image.mpr ⟨s(v, y1), mem_missingEdges.mpr ⟨hv_y1.1.symm, hv_y1.2⟩, by rw [← hσ0, ← hσ1]; simp⟩
          · exact Finset.mem_image.mpr ⟨s(v, y2), mem_missingEdges.mpr ⟨hv_y2.1.symm, hv_y2.2⟩, by rw [← hσ0, ← hσ2]; simp⟩
          · exact Finset.mem_image.mpr ⟨s(v, y3), mem_missingEdges.mpr ⟨hv_y3.1.symm, hv_y3.2⟩, by rw [← hσ0, ← hσ3]; simp⟩
          · exact Finset.mem_image.mpr ⟨s(y1, y2), mem_missingEdges.mpr ⟨hy12, hny12⟩, by rw [← hσ1, ← hσ2]; simp⟩
        have hC_sub2 : C ⊆ (U9_sub2.map (fun e => s(e.1, e.2))).toFinset := by
          intro e he; simp only [C, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl <;> simp [U9_sub2]
        have hC_card : C.card = 4 := by
          simp only [C]
          rw [Finset.card_insert_of_notMem (by simp),
            Finset.card_insert_of_notMem (by simp),
            Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
        have hdiff := card_sdiff_ge_of_subset hC_sub1 hC_sub2
        rw [card_image_sym2_perm, hC_card] at hdiff
        omega
  · -- c = 0: X = {x1, x2, x3} is a triangle!
    have hMX0 : MX.card = 0 := by omega
    have hx_adj : G.Adj x1 x2 ∧ G.Adj x2 x3 ∧ G.Adj x1 x3 := by
      have hno : ∀ u w : Fin 9, u ∈ X → w ∈ X → u ≠ w → G.Adj u w := by
        intro u w hu hw huw
        by_contra hn
        have hmem : s(u, w) ∈ MX := Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨huw, hn⟩,
          by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hu, hw⟩⟩
        have hpos : 0 < MX.card := Finset.card_pos.mpr ⟨s(u, w), hmem⟩
        omega
      exact ⟨hno x1 x2 (hX_eq ▸ by simp) (hX_eq ▸ by simp) hx12,
        hno x2 x3 (hX_eq ▸ by simp) (hX_eq ▸ by simp) hx23,
        hno x1 x3 (hX_eq ▸ by simp) (hX_eq ▸ by simp) hx13⟩
    by_cases heasy : MA.card = 0 ∧ MXA.card ≤ 4
    · -- Map (v, x1, x2, x3) and optionally 1 missing MXA edge to (3, 6) in P9_sub2!
      by_cases hb0 : MXA.card = 0
      · omega -- m = 3 <= 5, already handled by hm5!
      · rcases Finset.card_pos.mp (by omega : 0 < MXA.card) with ⟨e0, he0⟩
        induction e0 using Sym2.ind with
        | _ p q =>
          rw [Finset.mem_filter, mem_missingEdges] at he0
          simp only [Sym2.lift_mk, decide_eq_true_eq] at he0
          obtain ⟨y3, a, hy3X, haA, hny3a⟩ : ∃ y3 a : Fin 9, y3 ∈ X ∧ a ∈ A ∧ ¬ G.Adj y3 a := by
            rcases he0.2 with ⟨hpX, hqA⟩ | ⟨hpA, hqX⟩
            · exact ⟨p, q, hpX, hqA, he0.1.2⟩
            · exact ⟨q, p, hqX, hpA, fun h => he0.1.2 h.symm⟩
          have hy12_card : (X.erase y3).card = 2 := by rw [Finset.card_erase_of_mem hy3X, hX3]
          rcases Finset.card_eq_two.mp hy12_card with ⟨y1, y2, hy12, hy12_eq⟩
          have hy1m : y1 ∈ X.erase y3 := hy12_eq ▸ by simp
          have hy2m : y2 ∈ X.erase y3 := hy12_eq ▸ by simp
          rw [Finset.mem_erase] at hy1m hy2m
          have hy_nv : ∀ y ∈ X, y ≠ v ∧ ¬ G.Adj v y := fun y hy => hx_mem y (hX_eq ▸ hy)
          have hv_y1 := hy_nv y1 hy1m.2
          have hv_y2 := hy_nv y2 hy2m.2
          have hv_y3 := hy_nv y3 hy3X
          have ha_nv : a ≠ v := (G.ne_of_adj ((G.mem_neighborFinset v a).mp haA)).symm
          have ha_notX : ∀ y ∈ X, a ≠ y := fun y hy h =>
            (Finset.mem_sdiff.mp hy).2 (Finset.mem_insert_of_mem (h ▸ haA))
          let f : Fin 9 → Fin 9 := fun i =>
            if i = 0 then v else if i = 1 then y1 else if i = 2 then y2 else if i = 3 then y3 else a
          rcases exists_perm_of_inj ({0, 1, 2, 3, 6} : Finset (Fin 9)) f (by
            intro i hi j hj hij
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
            rcases hi with rfl | rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl
            all_goals simp only [f, ↓reduceIte,
              (by decide : (1 : Fin 9) ≠ 0), (by decide : (2 : Fin 9) ≠ 0),
              (by decide : (3 : Fin 9) ≠ 0), (by decide : (6 : Fin 9) ≠ 0),
              (by decide : (2 : Fin 9) ≠ 1), (by decide : (3 : Fin 9) ≠ 1),
              (by decide : (6 : Fin 9) ≠ 1), (by decide : (3 : Fin 9) ≠ 2),
              (by decide : (6 : Fin 9) ≠ 2), (by decide : (6 : Fin 9) ≠ 3)] at hij
            all_goals first | rfl | exact absurd hij hv_y1.1.symm | exact absurd hij.symm hv_y1.1.symm |
              exact absurd hij hv_y2.1.symm | exact absurd hij.symm hv_y2.1.symm |
              exact absurd hij hv_y3.1.symm | exact absurd hij.symm hv_y3.1.symm |
              exact absurd hij ha_nv.symm | exact absurd hij.symm ha_nv.symm |
              exact absurd hij hy12 | exact absurd hij.symm hy12 |
              exact absurd hij hy1m.1 | exact absurd hij.symm hy1m.1 |
              exact absurd hij hy2m.1 | exact absurd hij.symm hy2m.1 |
              exact absurd hij (ha_notX y1 hy1m.2).symm | exact absurd hij.symm (ha_notX y1 hy1m.2).symm |
              exact absurd hij (ha_notX y2 hy2m.2).symm | exact absurd hij.symm (ha_notX y2 hy2m.2).symm |
              exact absurd hij (ha_notX y3 hy3X).symm | exact absurd hij.symm (ha_notX y3 hy3X).symm) with ⟨σ, hσ⟩
          have hσ0 : σ 0 = v := by simpa [f] using hσ 0 (by simp)
          have hσ1 : σ 1 = y1 := by simpa [f] using hσ 1 (by simp)
          have hσ2 : σ 2 = y2 := by simpa [f] using hσ 2 (by simp)
          have hσ3 : σ 3 = y3 := by simpa [f] using hσ 3 (by simp)
          have hσ6 : σ 6 = a := by simpa [f] using hσ 6 (by simp)
          have hp := packing_from_perm_avoid hM P9_sub2 valid_P9_sub2 U9_sub2 unused_U9_sub2 σ
          let C : Finset (Sym2 (Fin 9)) := {s(0, 1), s(0, 2), s(0, 3), s(3, 6)}
          have hC_sub1 : C ⊆ (missingEdges G).image (Sym2.map σ.symm) := by
            intro e he; simp only [C, Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl | rfl
            · exact Finset.mem_image.mpr ⟨s(v, y1), mem_missingEdges.mpr ⟨hv_y1.1.symm, hv_y1.2⟩, by rw [← hσ0, ← hσ1]; simp⟩
            · exact Finset.mem_image.mpr ⟨s(v, y2), mem_missingEdges.mpr ⟨hv_y2.1.symm, hv_y2.2⟩, by rw [← hσ0, ← hσ2]; simp⟩
            · exact Finset.mem_image.mpr ⟨s(v, y3), mem_missingEdges.mpr ⟨hv_y3.1.symm, hv_y3.2⟩, by rw [← hσ0, ← hσ3]; simp⟩
            · exact Finset.mem_image.mpr ⟨s(y3, a), mem_missingEdges.mpr ⟨(ha_notX y3 hy3X).symm, hny3a⟩, by rw [← hσ3, ← hσ6]; simp⟩
          have hC_sub2 : C ⊆ (U9_sub2.map (fun e => s(e.1, e.2))).toFinset := by
            intro e he; simp only [C, Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl | rfl <;> simp [U9_sub2]
          have hC_card : C.card = 4 := by
            simp only [C]
            rw [Finset.card_insert_of_notMem (by simp),
              Finset.card_insert_of_notMem (by simp),
              Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
          have hdiff := card_sdiff_ge_of_subset hC_sub1 hC_sub2
          rw [card_image_sym2_perm, hC_card] at hdiff
          omega
    · have hk_lt6 : k ≤ 5 := by omega
      exact no_minimal_9_deg5_c0_hard hM hk_lt6 hdeg5 hx12 hx13 hx23 hX_eq hx1_m hx2_m hx3_m hx_adj hr_le1 hmiss_X_each

private lemma no_minimal_9_deg6 {k : ℕ} {G : SimpleGraph (Fin 9)} [DecidableRel G.Adj]
    (hM : MinimalHyp 9 G k)
    (hbal : 126 * (2 * k + 1) ≤ 56 * G.edgeFinset.card)
    (hadd : G.edgeFinset.card + (missingEdges G).card = Nat.choose 9 2)
    (hch : Nat.choose 9 2 = 36)
    (hm5 : ¬ (missingEdges G).card ≤ 5)
    (hdeg5_ex : ¬ ∃ v : Fin 9, G.degree v = 5) : False := by
  push Not at hdeg5_ex
  have hdeg_ge6 : ∀ v : Fin 9, 6 ≤ G.degree v := fun v => by
    have h1 := deg_ge_5 hM v; have h2 := hdeg5_ex v; omega
  obtain ⟨v, hdeg6⟩ : ∃ v : Fin 9, G.degree v = 6 := by
    by_contra hno6
    push Not at hno6
    have hge7 : ∀ v : Fin 9, 7 ≤ G.degree v := fun v => by
      have h1 := hdeg_ge6 v; have h2 := hno6 v; omega
    have hsum : 2 * G.edgeFinset.card = ∑ v : Fin 9, G.degree v :=
      (SimpleGraph.sum_degrees_eq_twice_card_edges G).symm
    have h63 : 63 ≤ ∑ v : Fin 9, G.degree v := by
      calc 63 = ∑ _v : Fin 9, 7 := by decide
        _ ≤ ∑ v : Fin 9, G.degree v := Finset.sum_le_sum (fun v _ => hge7 v)
    omega
  rcases deg6_missing_matching hM hdeg6 with ⟨p1, q1, p2, q2, p3, q3,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hAeq, hMA_3⟩
  let A := G.neighborFinset v
  have hA6 : A.card = 6 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg6]
  have hNv7 : (insert v A).card = 7 := by rw [Finset.card_insert_of_notMem (by simp [A]), hA6]
  let X := (Finset.univ : Finset (Fin 9)) \ insert v A
  have hX2 : X.card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hNv7]
  rcases Finset.card_eq_two.mp hX2 with ⟨x1, x2, hx12, hX_eq⟩
  have hx1m : x1 ∈ X := hX_eq ▸ by simp
  have hx2m : x2 ∈ X := hX_eq ▸ by simp
  rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hx1m hx2m
  have hnv1 : ¬ G.Adj v x1 := fun h => hx1m.2.2 ((G.mem_neighborFinset v x1).mpr h)
  have hnv2 : ¬ G.Adj v x2 := fun h => hx2m.2.2 ((G.mem_neighborFinset v x2).mpr h)
  -- Map 0 -> v, 1 -> x1, 2 -> x2 in P9_sub1!
  let f : Fin 9 → Fin 9 := fun i => if i = 0 then v else if i = 1 then x1 else x2
  rcases exists_perm_of_inj ({0, 1, 2} : Finset (Fin 9)) f (by
    intro i hi j hj hij
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    all_goals simp only [f, ↓reduceIte,
      (by decide : (1 : Fin 9) ≠ 0), (by decide : (2 : Fin 9) ≠ 0), (by decide : (2 : Fin 9) ≠ 1)] at hij
    all_goals first | rfl | exact absurd hij (Ne.symm hx1m.2.1) | exact absurd hij.symm (Ne.symm hx1m.2.1) |
      exact absurd hij (Ne.symm hx2m.2.1) | exact absurd hij.symm (Ne.symm hx2m.2.1) |
      exact absurd hij hx12 | exact absurd hij.symm hx12) with ⟨σ, hσ⟩
  have hσ0 : σ 0 = v := by simpa [f] using hσ 0 (by simp)
  have hσ1 : σ 1 = x1 := by simpa [f] using hσ 1 (by simp)
  have hσ2 : σ 2 = x2 := by simpa [f] using hσ 2 (by simp)
  have hp := packing_from_perm_avoid hM P9_sub1 valid_P9_sub1 U9_sub1 unused_U9_sub1 σ
  have hlen11 : P9_sub1.length = 11 := by decide
  -- Count missing edges in A (<= 3) and missing edges touching x1/x2 outside {v, x1, x2}!
  let MA := (missingEdges G).filter (fun e =>
    Sym2.lift ⟨fun a b => decide (a ∈ A ∧ b ∈ A), fun _ _ => by simp [and_comm]⟩ e)
  have hMA_le3 : MA.card ≤ 3 := by
    have hsub : MA ⊆ {s(p1, q1), s(p2, q2), s(p3, q3)} := by
      intro e he; induction e using Sym2.ind with
      | _ a b =>
        rw [Finset.mem_filter, mem_missingEdges] at he
        simp only [Sym2.lift_mk, decide_eq_true_eq] at he
        have h3 := hMA_3 a b ((G.mem_neighborFinset v a).mp he.2.1) ((G.mem_neighborFinset v b).mp he.2.2) he.1.1 he.1.2
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact h3
    have hle := Finset.card_le_card hsub
    have h3c : ({s(p1, q1), s(p2, q2), s(p3, q3)} : Finset (Sym2 (Fin 9))).card ≤ 3 := by
      have := Finset.card_insert_le (s(p1, q1)) {s(p2, q2), s(p3, q3)}
      have := Finset.card_insert_le (s(p2, q2)) {s(p3, q3)}
      simp only [Finset.card_singleton] at *; omega
    omega
  have hx1_miss : ((missingEdges G).filter (fun e => x1 ∈ e)).card ≤ 2 := by
    rw [card_missing_at]; have := hdeg_ge6 x1; omega
  have hx2_miss : ((missingEdges G).filter (fun e => x2 ∈ e)).card ≤ 2 := by
    rw [card_missing_at]; have := hdeg_ge6 x2; omega
  by_cases hx12_adj : G.Adj x1 x2
  · -- s(x1, x2) is NOT missing!
    -- Missing edges of G \ {s(v, x1), s(v, x2)} have size = m - 2, and <= MA.card + 1 + 1 <= 5!
    let C2 : Finset (Sym2 (Fin 9)) := {s(0, 1), s(0, 2)}
    have hC2_sub1 : C2 ⊆ (missingEdges G).image (Sym2.map σ.symm) := by
      intro e he; simp only [C2, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact Finset.mem_image.mpr ⟨s(v, x1), mem_missingEdges.mpr ⟨Ne.symm hx1m.2.1, hnv1⟩, by rw [← hσ0, ← hσ1]; simp⟩
      · exact Finset.mem_image.mpr ⟨s(v, x2), mem_missingEdges.mpr ⟨Ne.symm hx2m.2.1, hnv2⟩, by rw [← hσ0, ← hσ2]; simp⟩
    have hC2_sub2 : C2 ⊆ (U9_sub1.map (fun e => s(e.1, e.2))).toFinset := by
      intro e he; simp only [C2, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> simp [U9_sub1]
    have hC2_card : C2.card = 2 := by
      simp only [C2]; rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
    have hdiff := card_sdiff_ge_of_subset hC2_sub1 hC2_sub2
    rw [card_image_sym2_perm, hC2_card] at hdiff
    -- Also m <= 2 + MA.card + 2 <= 7!
    have hm_le7 : (missingEdges G).card ≤ 7 := by
      have hsub : missingEdges G ⊆
          MA ∪ (missingEdges G).filter (fun e => x1 ∈ e) ∪ (missingEdges G).filter (fun e => x2 ∈ e) := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          by_cases h1 : a = x1 ∨ b = x1
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨he, Sym2.mem_iff.mpr (by grind)⟩))
          by_cases h2 : a = x2 ∨ b = x2
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, Sym2.mem_iff.mpr (by grind)⟩)
          push Not at h1 h2
          have haN : a ∈ insert v A := by
            by_contra hnot
            have : a ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
            rw [hX_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this; grind
          have hbN : b ∈ insert v A := by
            by_contra hnot
            have : b ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
            rw [hX_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this; grind
          have hab := mem_missingEdges.mp he
          have haA : a ∈ A := by
            rw [Finset.mem_insert] at haN
            rcases haN with rfl | haA
            · rw [Finset.mem_insert] at hbN
              rcases hbN with rfl | hbA; exact absurd rfl hab.1
              exact absurd ((G.mem_neighborFinset a b).mp hbA) hab.2
            · exact haA
          have hbA : b ∈ A := by
            rw [Finset.mem_insert] at hbN
            rcases hbN with rfl | hbA
            · exact absurd ((G.mem_neighborFinset b a).mp haA).symm hab.2
            · exact hbA
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨he, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨haA, hbA⟩⟩))
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le (MA ∪ (missingEdges G).filter (fun e => x1 ∈ e))
        ((missingEdges G).filter (fun e => x2 ∈ e))
      have h3 := Finset.card_union_le MA ((missingEdges G).filter (fun e => x1 ∈ e))
      omega
    omega
  · -- s(x1, x2) IS missing! Then x1 and x2 ALREADY have 2 missing edges each, so NO other missing edges touch x1 or x2!
    -- Thus m = 3 + MA.card <= 6!
    let C3 : Finset (Sym2 (Fin 9)) := {s(0, 1), s(0, 2), s(1, 2)}
    have hC3_sub1 : C3 ⊆ (missingEdges G).image (Sym2.map σ.symm) := by
      intro e he; simp only [C3, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact Finset.mem_image.mpr ⟨s(v, x1), mem_missingEdges.mpr ⟨Ne.symm hx1m.2.1, hnv1⟩, by rw [← hσ0, ← hσ1]; simp⟩
      · exact Finset.mem_image.mpr ⟨s(v, x2), mem_missingEdges.mpr ⟨Ne.symm hx2m.2.1, hnv2⟩, by rw [← hσ0, ← hσ2]; simp⟩
      · exact Finset.mem_image.mpr ⟨s(x1, x2), mem_missingEdges.mpr ⟨hx12, hx12_adj⟩, by rw [← hσ1, ← hσ2]; simp⟩
    have hC3_sub2 : C3 ⊆ (U9_sub1.map (fun e => s(e.1, e.2))).toFinset := by
      intro e he; simp only [C3, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> simp [U9_sub1]
    have hC3_card : C3.card = 3 := by
      simp only [C3]
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
    have hdiff := card_sdiff_ge_of_subset hC3_sub1 hC3_sub2
    rw [card_image_sym2_perm, hC3_card] at hdiff
    -- m <= 6 (since x1 has ONLY s(v,x1), s(x1,x2); x2 has ONLY s(v,x2), s(x1,x2); and MA.card <= 3)!
    have hm_le6 : (missingEdges G).card ≤ 6 := by
      have hx1_eq : (missingEdges G).filter (fun e => x1 ∈ e) = {s(v, x1), s(x1, x2)} := by
        apply (Finset.eq_of_subset_of_card_le _ _).symm
        · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨Ne.symm hx1m.2.1, hnv1⟩, by simp⟩
          · exact Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨hx12, hx12_adj⟩, by simp⟩
        · rw [Finset.card_insert_of_notMem (by simp [Ne.symm hx2m.2.1, Ne.symm hx1m.2.1]),
            Finset.card_singleton]
          exact hx1_miss
      have hx2_eq : (missingEdges G).filter (fun e => x2 ∈ e) = {s(v, x2), s(x1, x2)} := by
        apply (Finset.eq_of_subset_of_card_le _ _).symm
        · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨Ne.symm hx2m.2.1, hnv2⟩, by simp⟩
          · exact Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨hx12, hx12_adj⟩, by simp⟩
        · rw [Finset.card_insert_of_notMem (by simp [Ne.symm hx1m.2.1, Ne.symm hx2m.2.1]),
            Finset.card_singleton]
          exact hx2_miss
      have hsub : missingEdges G ⊆ MA ∪ {s(v, x1), s(v, x2), s(x1, x2)} := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          by_cases h1 : a = x1 ∨ b = x1
          · have hm1 : s(a, b) ∈ (missingEdges G).filter (fun e => x1 ∈ e) :=
              Finset.mem_filter.mpr ⟨he, Sym2.mem_iff.mpr (by grind)⟩
            rw [hx1_eq] at hm1; simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
            exact Finset.mem_union_right _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; grind)
          by_cases h2 : a = x2 ∨ b = x2
          · have hm2 : s(a, b) ∈ (missingEdges G).filter (fun e => x2 ∈ e) :=
              Finset.mem_filter.mpr ⟨he, Sym2.mem_iff.mpr (by grind)⟩
            rw [hx2_eq] at hm2; simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
            exact Finset.mem_union_right _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; grind)
          push Not at h1 h2
          have haN : a ∈ insert v A := by
            by_contra hnot
            have : a ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
            rw [hX_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this; grind
          have hbN : b ∈ insert v A := by
            by_contra hnot
            have : b ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
            rw [hX_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this; grind
          have hab := mem_missingEdges.mp he
          have haA : a ∈ A := by
            rw [Finset.mem_insert] at haN
            rcases haN with rfl | haA
            · rw [Finset.mem_insert] at hbN
              rcases hbN with rfl | hbA; exact absurd rfl hab.1
              exact absurd ((G.mem_neighborFinset a b).mp hbA) hab.2
            · exact haA
          have hbA : b ∈ A := by
            rw [Finset.mem_insert] at hbN
            rcases hbN with rfl | hbA
            · exact absurd ((G.mem_neighborFinset b a).mp haA).symm hab.2
            · exact hbA
          exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨he, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨haA, hbA⟩⟩)
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le MA {s(v, x1), s(v, x2), s(x1, x2)}
      have h3 : ({s(v, x1), s(v, x2), s(x1, x2)} : Finset (Sym2 (Fin 9))).card ≤ 3 := by
        have := Finset.card_insert_le (s(v, x1)) {s(v, x2), s(x1, x2)}
        have := Finset.card_insert_le (s(v, x2)) {s(x1, x2)}
        simp only [Finset.card_singleton] at *; omega
      omega
    omega

private lemma no_minimal_9 {k : ℕ} {G : SimpleGraph (Fin 9)} [DecidableRel G.Adj]
    (hM : MinimalHyp 9 G k) : False := by
  have hbal := balanced_bipartition_bound hM 4 (by omega) (by omega)
  have hc1 : Nat.choose 9 4 = 126 := by decide
  have hc2 : Nat.choose 7 2 + Nat.choose 7 4 = 56 := by decide
  simp only [hc1, hc2] at hbal
  have hadd := card_edgeFinset_add_missing G
  have hch : Nat.choose 9 2 = 36 := by decide
  -- Case 1: m ≤ 5 (i.e. |E| ≥ 31)
  by_cases hm5 : (missingEdges G).card ≤ 5
  · have hp := packing_from_perm_avoid hM P9 valid_P9 [] (by decide) (Equiv.refl _)
    have hlen9 : P9.length = 12 := by decide
    have hdiff : ((missingEdges G).image (Sym2.map (Equiv.refl (Fin 9)).symm) \
        (([] : List (Fin 9 × Fin 9)).map (fun e => s(e.1, e.2))).toFinset).card ≤ (missingEdges G).card := by
      calc _ ≤ ((missingEdges G).image (Sym2.map (Equiv.refl (Fin 9)).symm)).card := Finset.card_le_card Finset.sdiff_subset
        _ = (missingEdges G).card := card_image_sym2_perm _ _
    omega
  -- Case 2: m ≥ 6 (|E| ≤ 30)
  by_cases hdeg5_ex : ∃ v : Fin 9, G.degree v = 5
  · rcases hdeg5_ex with ⟨v, hdeg5⟩
    exact no_minimal_9_deg5 hM hbal hadd hch hm5 v hdeg5
  · exact no_minimal_9_deg6 hM hbal hadd hch hm5 hdeg5_ex

/- ============================================================
   Block 7a: Case n = 10, delta >= 7 and delta = 6
   ============================================================ -/

private lemma card_missing_touching_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, n - 3 ≤ G.degree v) (u : Fin n) :
    ((missingEdges G).filter (fun e => u ∈ e)).card ≤ 2 := by
  rw [card_missing_at]; have := hdeg u; omega

private lemma exists_matching3_of_2reg_7 {n : ℕ} (H : Finset (Sym2 (Fin n)))
    (hirr : ∀ e ∈ H, ∃ u v : Fin n, u ≠ v ∧ e = s(u, v))
    (S : Finset (Fin n)) (hS7 : S.card = 7)
    (hH_in : ∀ e ∈ H, ∀ x ∈ e, x ∈ S)
    (h2reg : ∀ u ∈ S, (H.filter (fun e => u ∈ e)).card = 2) :
    ∃ a1 b1 a2 b2 a3 b3 : Fin n,
      a1 ≠ b1 ∧ a1 ≠ a2 ∧ a1 ≠ b2 ∧ a1 ≠ a3 ∧ a1 ≠ b3 ∧
      b1 ≠ a2 ∧ b1 ≠ b2 ∧ b1 ≠ a3 ∧ b1 ≠ b3 ∧
      a2 ≠ b2 ∧ a2 ≠ a3 ∧ a2 ≠ b3 ∧ b2 ≠ a3 ∧ b2 ≠ b3 ∧ a3 ≠ b3 ∧
      s(a1, b1) ∈ H ∧ s(a2, b2) ∈ H ∧ s(a3, b3) ∈ H := by
  have hH_card : H.card = 7 := by
    have hsum : ∑ u ∈ S, (H.filter (fun e => u ∈ e)).card = 2 * H.card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      have heach : ∀ e ∈ H, ∑ u ∈ S, (if u ∈ e then 1 else 0) = 2 := by
        intro e he
        rcases hirr e he with ⟨x, y, hxy, rfl⟩
        have hxS : x ∈ S := hH_in _ he x (by simp)
        have hyS : y ∈ S := hH_in _ he y (by simp)
        have : ∑ u ∈ S, (if u ∈ s(x, y) then 1 else 0) = (S.filter (fun u => u ∈ s(x, y))).card := by
          rw [Finset.card_filter]
        rw [this]
        have hfeq : S.filter (fun u => u ∈ s(x, y)) = {x, y} := by
          ext z; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl; exact hxS; exact hyS, h⟩⟩
        rw [hfeq, Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
    have h14 : ∑ u ∈ S, (H.filter (fun e => u ∈ e)).card = 14 := by
      rw [Finset.sum_congr rfl h2reg, Finset.sum_const, hS7]; decide
    omega
  -- Helper: given u ∈ S and edge s(u, v) ∈ H, find u's OTHER neighbor w ≠ v in H!
  have hother : ∀ u v : Fin n, u ∈ S → s(u, v) ∈ H → ∃ w : Fin n, w ≠ u ∧ w ≠ v ∧ s(u, w) ∈ H := by
    intro u v huS huv
    have h2 := h2reg u huS
    rcases Finset.exists_mem_ne (by omega : 1 < (H.filter (fun e => u ∈ e)).card) s(u, v) with ⟨e', he', hne⟩
    rw [Finset.mem_filter] at he'
    rcases hirr e' he'.1 with ⟨x, y, hxy, rfl⟩
    rw [Sym2.mem_iff] at he'
    rcases he'.2 with rfl | rfl
    · refine ⟨y, hxy.symm, fun h => hne (by rw [h]), he'.1⟩
    · refine ⟨x, hxy, fun h => hne (by rw [h, Sym2.eq_swap]), by rw [Sym2.eq_swap]; exact he'.1⟩
  rcases Finset.card_pos.mp (by omega : 0 < H.card) with ⟨e1, he1⟩
  rcases hirr e1 he1 with ⟨u, v, huv, rfl⟩
  have huS : u ∈ S := hH_in _ he1 u (by simp)
  have hvS : v ∈ S := hH_in _ he1 v (by simp)
  rcases hother u v huS he1 with ⟨u', hu'u, hu'v, huu'⟩
  rcases hother v u hvS (by rwa [Sym2.eq_swap]) with ⟨v', hv'v, hv'u, hvv'⟩
  have hu'S : u' ∈ S := hH_in _ huu' u' (by simp)
  have hv'S : v' ∈ S := hH_in _ hvv' v' (by simp)
  -- Helper: count edges in H touching a set T using ∑_{t ∈ T} deg(t)!
  by_cases htri : u' = v'
  · subst htri
    -- {u, v, u'} is a C_3: ONLY 3 edges touch {u, v, u'}, leaving 4 edges in H'!
    let H' := H.filter (fun e => u ∉ e ∧ v ∉ e ∧ u' ∉ e)
    have hH'_sub : H \ H' ⊆ {s(u, v), s(u, u'), s(v, u')} := by
      intro e he; rw [Finset.mem_sdiff] at he
      have heH : e ∈ H := he.1
      have htouch : u ∈ e ∨ v ∈ e ∨ u' ∈ e := by
        by_contra hn; push Not at hn
        exact he.2 (Finset.mem_filter.mpr ⟨heH, hn⟩)
      have h2eq : ∀ x a b : Fin n, x ∈ S → s(x, a) ∈ H → s(x, b) ∈ H → a ≠ b →
          H.filter (fun e => x ∈ e) = {s(x, a), s(x, b)} := by
        intro x a b hxS hxa hxb hab
        apply (Finset.eq_of_subset_of_card_le _ _).symm
        · intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hxa, by simp⟩
          · exact Finset.mem_filter.mpr ⟨hxb, by simp⟩
        · rw [Finset.card_insert_of_notMem (by rw [Finset.mem_singleton, Sym2.eq_iff]; grind),
            Finset.card_singleton, h2reg x hxS]
      rcases htouch with hu_e | hv_e | hu'_e
      · have : e ∈ H.filter (fun f => u ∈ f) := Finset.mem_filter.mpr ⟨heH, hu_e⟩
        rw [h2eq u v u' huS he1 huu' hu'v.symm] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; grind
      · have : e ∈ H.filter (fun f => v ∈ f) := Finset.mem_filter.mpr ⟨heH, hv_e⟩
        rw [h2eq v u u' hvS (by rwa [Sym2.eq_swap]) hvv' hu'u.symm] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl
        · rw [Sym2.eq_swap]; simp
        · simp
      · have : e ∈ H.filter (fun f => u' ∈ f) := Finset.mem_filter.mpr ⟨heH, hu'_e⟩
        rw [h2eq u' u v hu'S (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap]) huv] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl
        · rw [Sym2.eq_swap]; simp
        · rw [Sym2.eq_swap]; simp
    have hH'_ge4 : 4 ≤ H'.card := by
      have h1 := Finset.card_le_card hH'_sub
      have hsd : (H \ H').card = H.card - H'.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
      have h3c : ({s(u, v), s(u, u'), s(v, u')} : Finset (Sym2 (Fin n))).card ≤ 3 := by
        have := Finset.card_insert_le (s(u, v)) {s(u, u'), s(v, u')}
        have := Finset.card_insert_le (s(u, u')) {s(v, u')}
        simp only [Finset.card_singleton] at *; omega
      omega
    rcases Finset.card_pos.mp (by omega : 0 < H'.card) with ⟨e2, he2⟩
    rcases hirr e2 (Finset.mem_filter.mp he2).1 with ⟨a2, b2, hab2, rfl⟩
    have ha2S : a2 ∈ S := hH_in _ (Finset.mem_filter.mp he2).1 a2 (by simp)
    have hb2S : b2 ∈ S := hH_in _ (Finset.mem_filter.mp he2).1 b2 (by simp)
    -- At most 3 edges of H' touch {a2, b2} (deg(a2)=2, deg(b2)=2, sharing s(a2,b2))!
    have htouch2 : (H'.filter (fun e => a2 ∈ e ∨ b2 ∈ e)).card ≤ 3 := by
      have hsub : H'.filter (fun e => a2 ∈ e ∨ b2 ∈ e) ⊆
          (H.filter (fun e => a2 ∈ e)) ∪ ((H.filter (fun e => b2 ∈ e)).erase s(a2, b2)) := by
        intro e he; rw [Finset.mem_filter] at he
        have heH := (Finset.mem_filter.mp he.1).1
        rcases he.2 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heH, h1⟩)
        · by_cases heq : e = s(a2, b2)
          · subst heq; exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heH, by simp⟩)
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨heq, Finset.mem_filter.mpr ⟨heH, h2⟩⟩)
      have hmem2 : s(a2, b2) ∈ H.filter (fun e => b2 ∈ e) :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he2).1, by simp⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le (H.filter (fun e => a2 ∈ e)) ((H.filter (fun e => b2 ∈ e)).erase s(a2, b2))
      rw [Finset.card_erase_of_mem hmem2, h2reg a2 ha2S, h2reg b2 hb2S] at h2
      omega
    have hrem_pos : 0 < (H' \ H'.filter (fun e => a2 ∈ e ∨ b2 ∈ e)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]; omega
    rcases Finset.card_pos.mp hrem_pos with ⟨e3, he3m⟩
    have he3_sd := Finset.mem_sdiff.mp he3m
    have he3_H' : e3 ∈ H' := he3_sd.1
    have he3_f := Finset.mem_filter.mp he3_H'
    rcases hirr e3 he3_f.1 with ⟨a3, b3, hab3, rfl⟩
    have hdisj2 : u ∉ s(a2, b2) ∧ v ∉ s(a2, b2) ∧ u' ∉ s(a2, b2) := (Finset.mem_filter.mp he2).2
    have hdisj3 : u ∉ s(a3, b3) ∧ v ∉ s(a3, b3) ∧ u' ∉ s(a3, b3) := he3_f.2
    have hdisj23 : ¬ (a2 ∈ s(a3, b3) ∨ b2 ∈ s(a3, b3)) := fun h => he3_sd.2 (Finset.mem_filter.mpr ⟨he3_H', h⟩)
    simp only [Sym2.mem_iff, not_or] at hdisj2 hdisj3 hdisj23
    exact ⟨u, v, a2, b2, a3, b3, huv, hdisj2.1.1, hdisj2.1.2, hdisj3.1.1, hdisj3.1.2,
      hdisj2.2.1.1, hdisj2.2.1.2, hdisj3.2.1.1, hdisj3.2.1.2,
      hab2, hdisj23.1.1, hdisj23.1.2, hdisj23.2.1, hdisj23.2.2, hab3,
      he1, (Finset.mem_filter.mp he2).1, he3_f.1⟩
  · -- u' ≠ v'! Find u''s other neighbor w ≠ u!
    rcases hother u' u hu'S (by rwa [Sym2.eq_swap]) with ⟨w, hwu', hwu, hu'w⟩
    have hwS : w ∈ S := hH_in _ hu'w w (by simp)
    -- Case 1: w = v' (so {u, v, u', v'} is a C_4 with 4 edges!).
    -- Case 2: w ≠ v' (and w ≠ v? Check: if w = v then {u, v, u'} is a C_3, impossible since v's neighbors are u, v' and u' ≠ v'!).
    have hwv : w ≠ v := by
      intro h
      have h2eq : H.filter (fun e => v ∈ e) = {s(v, u), s(v, v')} := by
        apply (Finset.eq_of_subset_of_card_le _ _).symm
        · intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨by rw [Sym2.eq_swap]; exact he1, by simp⟩
          · exact Finset.mem_filter.mpr ⟨hvv', by simp⟩
        · rw [Finset.card_insert_of_notMem (by rw [Finset.mem_singleton, Sym2.eq_iff]; grind),
            Finset.card_singleton, h2reg v hvS]
      have hmem : s(u', v) ∈ H.filter (fun e => v ∈ e) := Finset.mem_filter.mpr ⟨h ▸ hu'w, by simp⟩
      rw [h2eq] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hmem
      grind
    -- In BOTH cases w = v' and w ≠ v', count edges of H touching {u, v, u', w}!
    -- Each of {u, v, u', w} has deg 2, and s(u,v), s(u,u'), s(u',w) are counted TWICE each!
    -- Specifically: H_touch ⊆ {s(u,v), s(u,u'), s(u',w)} ∪ (deg(v) \ {s(u,v)}) ∪ (deg(w) \ {s(u',w)}) -> card <= 3 + 1 + 1 = 5!
    let H_touch := H.filter (fun e => u ∈ e ∨ v ∈ e ∨ u' ∈ e ∨ w ∈ e)
    have htouch_le5 : H_touch.card ≤ 5 := by
      have h2eq_u : H.filter (fun e => u ∈ e) = {s(u, v), s(u, u')} := by
        apply (Finset.eq_of_subset_of_card_le _ _).symm
        · intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨he1, by simp⟩
          · exact Finset.mem_filter.mpr ⟨huu', by simp⟩
        · rw [Finset.card_insert_of_notMem (by rw [Finset.mem_singleton, Sym2.eq_iff]; grind),
            Finset.card_singleton, h2reg u huS]
      have h2eq_u' : H.filter (fun e => u' ∈ e) = {s(u, u'), s(u', w)} := by
        apply (Finset.eq_of_subset_of_card_le _ _).symm
        · intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨huu', by simp⟩
          · exact Finset.mem_filter.mpr ⟨hu'w, by simp⟩
        · rw [Finset.card_insert_of_notMem (by rw [Finset.mem_singleton, Sym2.eq_iff]; grind),
            Finset.card_singleton, h2reg u' hu'S]
      have hsub : H_touch ⊆ {s(u, v), s(u, u'), s(u', w)} ∪
          ((H.filter (fun e => v ∈ e)).erase s(u, v)) ∪
          ((H.filter (fun e => w ∈ e)).erase s(u', w)) := by
        intro e he; rw [Finset.mem_filter] at he
        rcases he.2 with h1 | h2 | h3 | h4
        · have : e ∈ H.filter (fun f => u ∈ f) := Finset.mem_filter.mpr ⟨he.1, h1⟩
          rw [h2eq_u] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; grind))
        · by_cases heq : e = s(u, v)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [heq]))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨heq, Finset.mem_filter.mpr ⟨he.1, h2⟩⟩))
        · have : e ∈ H.filter (fun f => u' ∈ f) := Finset.mem_filter.mpr ⟨he.1, h3⟩
          rw [h2eq_u'] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; grind))
        · by_cases heq : e = s(u', w)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [heq]))
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨heq, Finset.mem_filter.mpr ⟨he.1, h4⟩⟩)
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le ({s(u, v), s(u, u'), s(u', w)} ∪ (H.filter (fun e => v ∈ e)).erase s(u, v))
        ((H.filter (fun e => w ∈ e)).erase s(u', w))
      have h3 := Finset.card_union_le ({s(u, v), s(u, u'), s(u', w)} : Finset (Sym2 (Fin n)))
        ((H.filter (fun e => v ∈ e)).erase s(u, v))
      have h3c : ({s(u, v), s(u, u'), s(u', w)} : Finset (Sym2 (Fin n))).card ≤ 3 := by
        have := Finset.card_insert_le (s(u, v)) {s(u, u'), s(u', w)}
        have := Finset.card_insert_le (s(u, u')) {s(u', w)}
        simp only [Finset.card_singleton] at *; omega
      have hmv : s(u, v) ∈ H.filter (fun e => v ∈ e) := Finset.mem_filter.mpr ⟨he1, by simp⟩
      have hmw : s(u', w) ∈ H.filter (fun e => w ∈ e) := Finset.mem_filter.mpr ⟨hu'w, by simp⟩
      rw [Finset.card_erase_of_mem hmv, h2reg v hvS] at h3
      rw [Finset.card_erase_of_mem hmw, h2reg w hwS] at h2
      omega
    have hrem_pos : 0 < (H \ H_touch).card := by
      have hsd : (H \ H_touch).card = H.card - H_touch.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
      omega
    rcases Finset.card_pos.mp hrem_pos with ⟨e3, he3m⟩
    rw [Finset.mem_sdiff, Finset.mem_filter] at he3m
    rcases hirr e3 he3m.1 with ⟨a3, b3, hab3, rfl⟩
    have hdisj : ¬ (u ∈ s(a3, b3) ∨ v ∈ s(a3, b3) ∨ u' ∈ s(a3, b3) ∨ w ∈ s(a3, b3)) :=
      fun h => he3m.2 ⟨he3m.1, h⟩
    simp only [Sym2.mem_iff, not_or] at hdisj
    exact ⟨u, v, u', w, a3, b3, huv, hu'u.symm, hwu.symm, hdisj.1.1, hdisj.1.2,
      hu'v.symm, hwv.symm, hdisj.2.1.1, hdisj.2.1.2,
      hwu'.symm, hdisj.2.2.1.1, hdisj.2.2.1.2, hdisj.2.2.2.1, hdisj.2.2.2.2, hab3,
      he1, hu'w, he3m.1⟩

private lemma save_p3_matching_U13 {k : ℕ} {G : SimpleGraph (Fin 10)} [DecidableRel G.Adj]
    (hM : MinimalHyp 10 G k) : ∀ (a b c : Fin 10), a ≠ b → a ≠ c → b ≠ c →
    s(a, b) ∈ missingEdges G → s(a, c) ∈ missingEdges G →
    (∀ (d1 e1 : Fin 10), d1 ≠ e1 → d1 ≠ a → d1 ≠ b → d1 ≠ c → e1 ≠ a → e1 ≠ b → e1 ≠ c →
      s(d1, e1) ∈ missingEdges G → 13 ≤ k + ((missingEdges G).card - 3)) ∧
    (∀ (d1 e1 d2 e2 : Fin 10),
      d1 ≠ e1 → d1 ≠ d2 → d1 ≠ e2 → e1 ≠ d2 → e1 ≠ e2 → d2 ≠ e2 →
      d1 ≠ a → d1 ≠ b → d1 ≠ c → e1 ≠ a → e1 ≠ b → e1 ≠ c →
      d2 ≠ a → d2 ≠ b → d2 ≠ c → e2 ≠ a → e2 ≠ b → e2 ≠ c →
      s(d1, e1) ∈ missingEdges G → s(d2, e2) ∈ missingEdges G →
      13 ≤ k + ((missingEdges G).card - 4)) ∧
    (∀ (d1 e1 d2 e2 d3 e3 : Fin 10),
      d1 ≠ e1 → d1 ≠ d2 → d1 ≠ e2 → d1 ≠ d3 → d1 ≠ e3 →
      e1 ≠ d2 → e1 ≠ e2 → e1 ≠ d3 → e1 ≠ e3 →
      d2 ≠ e2 → d2 ≠ d3 → d2 ≠ e3 → e2 ≠ d3 → e2 ≠ e3 → d3 ≠ e3 →
      d1 ≠ a → d1 ≠ b → d1 ≠ c → e1 ≠ a → e1 ≠ b → e1 ≠ c →
      d2 ≠ a → d2 ≠ b → d2 ≠ c → e2 ≠ a → e2 ≠ b → e2 ≠ c →
      d3 ≠ a → d3 ≠ b → d3 ≠ c → e3 ≠ a → e3 ≠ b → e3 ≠ c →
      s(d1, e1) ∈ missingEdges G → s(d2, e2) ∈ missingEdges G → s(d3, e3) ∈ missingEdges G →
      13 ≤ k + ((missingEdges G).card - 5)) := by
  have hlen13 : P13.length = 13 := by decide
  intro a b c hab hac hbc hsab hsac
  refine ⟨?_, ?_, ?_⟩
  · intro d1 e1 hde1 h1 h2 h3 h4 h5 h6 hs1
    let f : Fin 10 → Fin 10 := fun i =>
      if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 4 then d1 else e1
    rcases exists_perm_of_inj ({0, 1, 2, 4, 5} : Finset (Fin 10)) f (by
      intro i hi j hj hij; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl
      all_goals simp only [f, ↓reduceIte,
        (by decide : (1 : Fin 10) ≠ 0), (by decide : (2 : Fin 10) ≠ 0),
        (by decide : (4 : Fin 10) ≠ 0), (by decide : (5 : Fin 10) ≠ 0),
        (by decide : (2 : Fin 10) ≠ 1), (by decide : (4 : Fin 10) ≠ 1),
        (by decide : (5 : Fin 10) ≠ 1), (by decide : (4 : Fin 10) ≠ 2),
        (by decide : (5 : Fin 10) ≠ 2), (by decide : (5 : Fin 10) ≠ 4)] at hij
      all_goals first | rfl | exact absurd hij hab | exact absurd hij.symm hab |
        exact absurd hij hac | exact absurd hij.symm hac | exact absurd hij hbc | exact absurd hij.symm hbc |
        exact absurd hij hde1 | exact absurd hij.symm hde1 |
        exact absurd hij h1 | exact absurd hij.symm h1 | exact absurd hij h2 | exact absurd hij.symm h2 |
        exact absurd hij h3 | exact absurd hij.symm h3 | exact absurd hij h4 | exact absurd hij.symm h4 |
        exact absurd hij h5 | exact absurd hij.symm h5 | exact absurd hij h6 | exact absurd hij.symm h6) with ⟨σ, hσ⟩
    have hσ0 : σ 0 = a := by simpa [f] using hσ 0 (by simp)
    have hσ1 : σ 1 = b := by simpa [f] using hσ 1 (by simp)
    have hσ2 : σ 2 = c := by simpa [f] using hσ 2 (by simp)
    have hσ4 : σ 4 = d1 := by simpa [f] using hσ 4 (by simp)
    have hσ5 : σ 5 = e1 := by simpa [f] using hσ 5 (by simp)
    have hp := packing_from_perm_avoid hM P13 valid_P13 U13 unused_U13 σ
    let C : Finset (Sym2 (Fin 10)) := {s(0, 1), s(0, 2), s(4, 5)}
    have hC1 : C ⊆ (missingEdges G).image (Sym2.map σ.symm) := by
      intro e he; simp only [C, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact Finset.mem_image.mpr ⟨s(a, b), hsab, by rw [← hσ0, ← hσ1]; simp⟩
      · exact Finset.mem_image.mpr ⟨s(a, c), hsac, by rw [← hσ0, ← hσ2]; simp⟩
      · exact Finset.mem_image.mpr ⟨s(d1, e1), hs1, by rw [← hσ4, ← hσ5]; simp⟩
    have hC2 : C ⊆ (U13.map (fun e => s(e.1, e.2))).toFinset := by
      intro e he; simp only [C, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> simp [U13]
    have hCc : C.card = 3 := by
      simp only [C]; rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
    have hdiff := card_sdiff_ge_of_subset hC1 hC2
    rw [card_image_sym2_perm, hCc] at hdiff; omega
  · intro d1 e1 d2 e2 hde1 hd1d2 hd1e2 he1d2 he1e2 hde2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2
    let f : Fin 10 → Fin 10 := fun i =>
      if i = 0 then a else if i = 1 then b else if i = 2 then c else
      if i = 4 then d1 else if i = 5 then e1 else if i = 6 then d2 else e2
    rcases exists_perm_of_inj ({0, 1, 2, 4, 5, 6, 7} : Finset (Fin 10)) f (by
      intro i hi j hj hij; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals dsimp only [f] at hij
      all_goals try rfl
      all_goals simp only [↓reduceIte,
        (by decide : (1 : Fin 10) ≠ 0), (by decide : (2 : Fin 10) ≠ 0),
        (by decide : (4 : Fin 10) ≠ 0), (by decide : (5 : Fin 10) ≠ 0),
        (by decide : (6 : Fin 10) ≠ 0), (by decide : (7 : Fin 10) ≠ 0),
        (by decide : (2 : Fin 10) ≠ 1), (by decide : (4 : Fin 10) ≠ 1),
        (by decide : (5 : Fin 10) ≠ 1), (by decide : (6 : Fin 10) ≠ 1),
        (by decide : (7 : Fin 10) ≠ 1), (by decide : (4 : Fin 10) ≠ 2),
        (by decide : (5 : Fin 10) ≠ 2), (by decide : (6 : Fin 10) ≠ 2),
        (by decide : (7 : Fin 10) ≠ 2), (by decide : (5 : Fin 10) ≠ 4),
        (by decide : (6 : Fin 10) ≠ 4), (by decide : (7 : Fin 10) ≠ 4),
        (by decide : (6 : Fin 10) ≠ 5), (by decide : (7 : Fin 10) ≠ 5),
        (by decide : (7 : Fin 10) ≠ 6)] at hij
      all_goals grind) with ⟨σ, hσ⟩
    have hσ0 : σ 0 = a := by simpa [f] using hσ 0 (by simp)
    have hσ1 : σ 1 = b := by simpa [f] using hσ 1 (by simp)
    have hσ2 : σ 2 = c := by simpa [f] using hσ 2 (by simp)
    have hσ4 : σ 4 = d1 := by simpa [f] using hσ 4 (by simp)
    have hσ5 : σ 5 = e1 := by simpa [f] using hσ 5 (by simp)
    have hσ6 : σ 6 = d2 := by simpa [f] using hσ 6 (by simp)
    have hσ7 : σ 7 = e2 := by simpa [f] using hσ 7 (by simp)
    have hp := packing_from_perm_avoid hM P13 valid_P13 U13 unused_U13 σ
    let C : Finset (Sym2 (Fin 10)) := {s(0, 1), s(0, 2), s(4, 5), s(6, 7)}
    have hC1 : C ⊆ (missingEdges G).image (Sym2.map σ.symm) := by
      intro e he; simp only [C, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact Finset.mem_image.mpr ⟨s(a, b), hsab, by rw [← hσ0, ← hσ1]; simp⟩
      · exact Finset.mem_image.mpr ⟨s(a, c), hsac, by rw [← hσ0, ← hσ2]; simp⟩
      · exact Finset.mem_image.mpr ⟨s(d1, e1), hs1, by rw [← hσ4, ← hσ5]; simp⟩
      · exact Finset.mem_image.mpr ⟨s(d2, e2), hs2, by rw [← hσ6, ← hσ7]; simp⟩
    have hC2 : C ⊆ (U13.map (fun e => s(e.1, e.2))).toFinset := by
      intro e he; simp only [C, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [U13]
    have hCc : C.card = 4 := by
      simp only [C]; rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
    have hdiff := card_sdiff_ge_of_subset hC1 hC2
    rw [card_image_sym2_perm, hCc] at hdiff; omega
  · intro d1 e1 d2 e2 d3 e3 hde1 hd1d2 hd1e2 hd1d3 hd1e3 he1d2 he1e2 he1d3 he1e3 hde2 hd2d3 hd2e3 he2d3 he2e3 hde3
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 hs1 hs2 hs3
    have hnd_vals : ([a, b, c, d1, e1, d2, e2, d3, e3] : List (Fin 10)).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hab, hac, h1.symm, h4.symm, h7.symm, h10.symm, h13.symm, h16.symm⟩,
        ⟨hbc, h2.symm, h5.symm, h8.symm, h11.symm, h14.symm, h17.symm⟩,
        ⟨h3.symm, h6.symm, h9.symm, h12.symm, h15.symm, h18.symm⟩,
        ⟨hde1, hd1d2, hd1e2, hd1d3, hd1e3⟩,
        ⟨he1d2, he1e2, he1d3, he1e3⟩,
        ⟨hde2, hd2d3, hd2e3⟩, ⟨he2d3, he2e3⟩, hde3⟩
    rcases exists_perm_from_nodup [0, 1, 2, 4, 5, 6, 7, 8, 9] [a, b, c, d1, e1, d2, e2, d3, e3]
      rfl (by decide) hnd_vals with ⟨σ, hσ⟩
    have hσ0 : σ 0 = a := hσ 0 (by decide)
    have hσ1 : σ 1 = b := hσ 1 (by decide)
    have hσ2 : σ 2 = c := hσ 2 (by decide)
    have hσ4 : σ 4 = d1 := hσ 3 (by decide)
    have hσ5 : σ 5 = e1 := hσ 4 (by decide)
    have hσ6 : σ 6 = d2 := hσ 5 (by decide)
    have hσ7 : σ 7 = e2 := hσ 6 (by decide)
    have hσ8 : σ 8 = d3 := hσ 7 (by decide)
    have hσ9 : σ 9 = e3 := hσ 8 (by decide)
    have hp := packing_from_perm_avoid hM P13 valid_P13 U13 unused_U13 σ
    let C : Finset (Sym2 (Fin 10)) := {s(0, 1), s(0, 2), s(4, 5), s(6, 7), s(8, 9)}
    have hC1 : C ⊆ (missingEdges G).image (Sym2.map σ.symm) := by
      intro e he; simp only [C, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_image.mpr ⟨s(a, b), hsab, by rw [← hσ0, ← hσ1]; simp⟩
      · exact Finset.mem_image.mpr ⟨s(a, c), hsac, by rw [← hσ0, ← hσ2]; simp⟩
      · exact Finset.mem_image.mpr ⟨s(d1, e1), hs1, by rw [← hσ4, ← hσ5]; simp⟩
      · exact Finset.mem_image.mpr ⟨s(d2, e2), hs2, by rw [← hσ6, ← hσ7]; simp⟩
      · exact Finset.mem_image.mpr ⟨s(d3, e3), hs3, by rw [← hσ8, ← hσ9]; simp⟩
    have hC2 : C ⊆ (U13.map (fun e => s(e.1, e.2))).toFinset := by
      intro e he; simp only [C, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [U13]
    have hCc : C.card = 5 := by
      simp only [C]; rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
    have hdiff := card_sdiff_ge_of_subset hC1 hC2
    rw [card_image_sym2_perm, hCc] at hdiff; omega

private lemma no_minimal_10_delta_ge7_m10 {k : ℕ} {G : SimpleGraph (Fin 10)} [DecidableRel G.Adj]
    (hM : MinimalHyp 10 G k)
    (hbal : 252 * (2 * k + 1) ≤ 112 * G.edgeFinset.card)
    (hadd : G.edgeFinset.card + (missingEdges G).card = Nat.choose 10 2)
    (hch : Nat.choose 10 2 = 45)
    (hdeg7 : ∀ v : Fin 10, 7 ≤ G.degree v)
    (hm_le10 : (missingEdges G).card ≤ 10)
    (hm4 : ¬ (missingEdges G).card ≤ 4) (_hm5 : (missingEdges G).card ≠ 5)
    (hm7 : ¬ (missingEdges G).card ≤ 7) (hm8 : (missingEdges G).card ≠ 8)
    (hm9 : (missingEdges G).card ≠ 9)
    (a : Fin 10) (ha2 : ((missingEdges G).filter (fun e => a ∈ e)).card = 2)
    (h2neigh : ∀ u : Fin 10, ((missingEdges G).filter (fun e => u ∈ e)).card = 2 →
      ∃ b c : Fin 10, u ≠ b ∧ u ≠ c ∧ b ≠ c ∧ s(u, b) ∈ missingEdges G ∧ s(u, c) ∈ missingEdges G) :
    False := by
  have hdeg_miss : ∀ u : Fin 10, ((missingEdges G).filter (fun e => u ∈ e)).card ≤ 2 :=
    card_missing_touching_le G hdeg7
  have hm10 : (missingEdges G).card = 10 := by omega
  have hdeg_eq2 : ∀ u : Fin 10, ((missingEdges G).filter (fun e => u ∈ e)).card = 2 := by
    intro u
    have hsum : ∑ v : Fin 10, G.degree v = 70 := by
      have h1 : 2 * G.edgeFinset.card = ∑ v : Fin 10, G.degree v :=
        (SimpleGraph.sum_degrees_eq_twice_card_edges G).symm
      omega
    have hu7 : G.degree u = 7 := by
      by_contra hne
      have hgt : 8 ≤ G.degree u := by have := hdeg7 u; omega
      have hge71 : 71 ≤ ∑ v : Fin 10, G.degree v := by
        have := Finset.add_sum_erase (Finset.univ : Finset (Fin 10)) (fun v => G.degree v) (Finset.mem_univ u)
        have hrest : 63 ≤ ∑ v ∈ (Finset.univ : Finset (Fin 10)).erase u, G.degree v := by
          calc 63 = ∑ _v ∈ (Finset.univ : Finset (Fin 10)).erase u, 7 := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; decide
            _ ≤ _ := Finset.sum_le_sum (fun v _ => hdeg7 v)
        omega
      omega
    rw [card_missing_at, hu7]
  -- Helper: other missing neighbor of u != v!
  have hother_m : ∀ u v : Fin 10, s(u, v) ∈ missingEdges G →
      ∃ w : Fin 10, w ≠ u ∧ w ≠ v ∧ s(u, w) ∈ missingEdges G := by
    intro u v huv
    rcases Finset.exists_mem_ne (by rw [hdeg_eq2 u]; omega : 1 < ((missingEdges G).filter (fun e => u ∈ e)).card) s(u, v)
      with ⟨e', he', hne⟩
    rw [Finset.mem_filter] at he'
    induction e' using Sym2.ind with
    | _ x y =>
      have hxy := (mem_missingEdges.mp he'.1).1
      rw [Sym2.mem_iff] at he'
      rcases he'.2 with rfl | rfl
      · exact ⟨y, hxy.symm, fun h => hne (by rw [h]), he'.1⟩
      · exact ⟨x, hxy, fun h => hne (by rw [h, Sym2.eq_swap]), by rw [Sym2.eq_swap]; exact he'.1⟩
  by_cases htri : ∃ p q r : Fin 10, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      s(p, q) ∈ missingEdges G ∧ s(p, r) ∈ missingEdges G ∧ s(q, r) ∈ missingEdges G
  · -- Subcase A: triangle (p, q, r) in Gbar -> remaining 7 vertices form a 2-regular graph!
    rcases htri with ⟨p, q, r, hpq, hpr, hqr, hspq, hspr, hsqr⟩
    let S7 : Finset (Fin 10) := Finset.univ \ {p, q, r}
    have hS7_card : S7.card = 7 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem (by simp [hpq, hpr]),
        Finset.card_insert_of_notMem (by simp [hqr]), Finset.card_singleton]
    let H := (missingEdges G).filter (fun e => p ∉ e ∧ q ∉ e ∧ r ∉ e)
    have h2eq_m : ∀ u x y : Fin 10, x ≠ y → s(u, x) ∈ missingEdges G → s(u, y) ∈ missingEdges G →
        (missingEdges G).filter (fun e => u ∈ e) = {s(u, x), s(u, y)} := by
      intro u x y hxy hux huy
      apply (Finset.eq_of_subset_of_card_le _ _).symm
      · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hux, by simp⟩
        · exact Finset.mem_filter.mpr ⟨huy, by simp⟩
      · rw [Finset.card_insert_of_notMem (by rw [Finset.mem_singleton, Sym2.eq_iff]; grind),
          Finset.card_singleton, hdeg_eq2 u]
    have h2reg_H : ∀ u ∈ S7, (H.filter (fun e => u ∈ e)).card = 2 := by
      intro u huS
      have heq : H.filter (fun e => u ∈ e) = (missingEdges G).filter (fun e => u ∈ e) := by
        ext e; simp only [H, Finset.mem_filter]
        constructor
        · rintro ⟨⟨heG, _⟩, hu⟩; exact ⟨heG, hu⟩
        · rintro ⟨heG, hu⟩
          refine ⟨⟨heG, ?_, ?_, ?_⟩, hu⟩
          · intro hp
            have : e ∈ (missingEdges G).filter (fun f => p ∈ f) := Finset.mem_filter.mpr ⟨heG, hp⟩
            rw [h2eq_m p q r hqr hspq hspr] at this
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> (rw [Sym2.mem_iff] at hu; rw [Finset.mem_sdiff] at huS; simp only [Finset.mem_insert, Finset.mem_singleton] at huS; grind)
          · intro hq
            have : e ∈ (missingEdges G).filter (fun f => q ∈ f) := Finset.mem_filter.mpr ⟨heG, hq⟩
            rw [h2eq_m q p r hpr (by rwa [Sym2.eq_swap]) hsqr] at this
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> (rw [Sym2.mem_iff] at hu; rw [Finset.mem_sdiff] at huS; simp only [Finset.mem_insert, Finset.mem_singleton] at huS; grind)
          · intro hr
            have : e ∈ (missingEdges G).filter (fun f => r ∈ f) := Finset.mem_filter.mpr ⟨heG, hr⟩
            rw [h2eq_m r p q hpq (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap])] at this
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> (rw [Sym2.mem_iff] at hu; rw [Finset.mem_sdiff] at huS; simp only [Finset.mem_insert, Finset.mem_singleton] at huS; grind)
      rw [heq, hdeg_eq2 u]
    have hH_in : ∀ e ∈ H, ∀ x ∈ e, x ∈ S7 := by
      intro e he x hx
      rw [Finset.mem_filter] at he
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => he.2.1 (h ▸ hx), fun h => he.2.2.1 (h ▸ hx), fun h => he.2.2.2 (h ▸ hx)⟩
    rcases exists_matching3_of_2reg_7 H (fun e he => by
      induction e using Sym2.ind with
      | _ x y => exact ⟨x, y, (mem_missingEdges.mp (Finset.mem_filter.mp he).1).1, rfl⟩) S7 hS7_card hH_in h2reg_H with
      ⟨d1, e1, d2, e2, d3, e3, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hs1, hs2, hs3⟩
    have hd_disj : ∀ x : Fin 10, x ∈ S7 → x ≠ p ∧ x ≠ q ∧ x ≠ r := by
      intro x hx; rw [Finset.mem_sdiff] at hx; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx; exact hx.2
    have hnd1 := hd_disj d1 (hH_in _ hs1 d1 (by simp))
    have hne1 := hd_disj e1 (hH_in _ hs1 e1 (by simp))
    have hnd2 := hd_disj d2 (hH_in _ hs2 d2 (by simp))
    have hne2 := hd_disj e2 (hH_in _ hs2 e2 (by simp))
    have hnd3 := hd_disj d3 (hH_in _ hs3 d3 (by simp))
    have hne3 := hd_disj e3 (hH_in _ hs3 e3 (by simp))
    have h13 := (save_p3_matching_U13 hM p q r hpq hpr hqr hspq hspr).2.2 d1 e1 d2 e2 d3 e3
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
      hnd1.1 hnd1.2.1 hnd1.2.2 hne1.1 hne1.2.1 hne1.2.2
      hnd2.1 hnd2.2.1 hnd2.2.2 hne2.1 hne2.2.1 hne2.2.2
      hnd3.1 hnd3.2.1 hnd3.2.2 hne3.1 hne3.2.1 hne3.2.2
      (Finset.mem_filter.mp hs1).1 (Finset.mem_filter.mp hs2).1 (Finset.mem_filter.mp hs3).1
    omega
  · -- Subcase B: Gbar is triangle-free and 2-regular on 10 vertices!
    push Not at htri
    rcases h2neigh a ha2 with ⟨b, c, hab, hac, hbc, hsab, hsac⟩
    have hnbc : s(b, c) ∉ missingEdges G := htri a b c hab hac hbc hsab hsac
    rcases hother_m b a (by rwa [Sym2.eq_swap]) with ⟨b', hb'b, hb'a, hsbb'⟩
    rcases hother_m c a (by rwa [Sym2.eq_swap]) with ⟨c', hc'c, hc'a, hscc'⟩
    have hb'c : b' ≠ c := fun h => hnbc (h ▸ hsbb')
    have hc'b : c' ≠ b := fun h => hnbc (by rw [Sym2.eq_swap]; exact h ▸ hscc')
    let H := (missingEdges G).filter (fun e => a ∉ e ∧ b ∉ e ∧ c ∉ e)
    have hH_card : H.card = 6 := by
      have hcomp : missingEdges G \ H = {s(a, b), s(a, c), s(b, b'), s(c, c')} := by
        ext e; rw [Finset.mem_sdiff]; simp only [H, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        have h2eq_m : ∀ u x y : Fin 10, x ≠ y → s(u, x) ∈ missingEdges G → s(u, y) ∈ missingEdges G →
            (missingEdges G).filter (fun f => u ∈ f) = {s(u, x), s(u, y)} := by
          intro u x y hxy hux huy
          apply (Finset.eq_of_subset_of_card_le _ _).symm
          · intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
            rcases hf with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hux, by simp⟩
            · exact Finset.mem_filter.mpr ⟨huy, by simp⟩
          · rw [Finset.card_insert_of_notMem (by rw [Finset.mem_singleton, Sym2.eq_iff]; grind),
              Finset.card_singleton, hdeg_eq2 u]
        constructor
        · rintro ⟨heG, hnot⟩
          have htouch : a ∈ e ∨ b ∈ e ∨ c ∈ e := by by_contra hn; push Not at hn; exact hnot ⟨heG, hn⟩
          rcases htouch with h1 | h2 | h3
          · have : e ∈ (missingEdges G).filter (fun f => a ∈ f) := Finset.mem_filter.mpr ⟨heG, h1⟩
            rw [h2eq_m a b c hbc hsab hsac] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this; grind
          · have : e ∈ (missingEdges G).filter (fun f => b ∈ f) := Finset.mem_filter.mpr ⟨heG, h2⟩
            rw [h2eq_m b a b' hb'a.symm (by rwa [Sym2.eq_swap]) hsbb'] at this
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl; left; exact Sym2.eq_swap; grind
          · have : e ∈ (missingEdges G).filter (fun f => c ∈ f) := Finset.mem_filter.mpr ⟨heG, h3⟩
            rw [h2eq_m c a c' hc'a.symm (by rwa [Sym2.eq_swap]) hscc'] at this
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl; right; left; exact Sym2.eq_swap; grind
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨hsab, fun h => h.2.1 (by simp)⟩
          · exact ⟨hsac, fun h => h.2.1 (by simp)⟩
          · exact ⟨hsbb', fun h => h.2.2.1 (by simp)⟩
          · exact ⟨hscc', fun h => h.2.2.2 (by simp)⟩
      have h4 : (missingEdges G \ H).card = 4 := by
        rw [hcomp, Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; grind),
          Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; grind),
          Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton, Sym2.eq_iff]; grind),
          Finset.card_singleton]
      have hsd : (missingEdges G \ H).card = (missingEdges G).card - H.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
      omega
    have hH_disj_abc : ∀ e ∈ H, ∀ x ∈ e, x ≠ a ∧ x ≠ b ∧ x ≠ c := by
      intro e he x hx; rw [Finset.mem_filter] at he
      exact ⟨fun h => he.2.1 (h ▸ hx), fun h => he.2.2.1 (h ▸ hx), fun h => he.2.2.2 (h ▸ hx)⟩
    -- Helper: finish from ANY 3-matching in H!
    have hfinish_H : ∀ d1 e1 d2 e2 d3 e3 : Fin 10,
        d1 ≠ e1 → d1 ≠ d2 → d1 ≠ e2 → d1 ≠ d3 → d1 ≠ e3 →
        e1 ≠ d2 → e1 ≠ e2 → e1 ≠ d3 → e1 ≠ e3 →
        d2 ≠ e2 → d2 ≠ d3 → d2 ≠ e3 → e2 ≠ d3 → e2 ≠ e3 → d3 ≠ e3 →
        s(d1, e1) ∈ H → s(d2, e2) ∈ H → s(d3, e3) ∈ H → False := by
      intro d1 e1 d2 e2 d3 e3 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 hs1 hs2 hs3
      have hnd1 := hH_disj_abc _ hs1 d1 (by simp)
      have hne1 := hH_disj_abc _ hs1 e1 (by simp)
      have hnd2 := hH_disj_abc _ hs2 d2 (by simp)
      have hne2 := hH_disj_abc _ hs2 e2 (by simp)
      have hnd3 := hH_disj_abc _ hs3 d3 (by simp)
      have hne3 := hH_disj_abc _ hs3 e3 (by simp)
      have h13 := (save_p3_matching_U13 hM a b c hab hac hbc hsab hsac).2.2 d1 e1 d2 e2 d3 e3
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
        hnd1.1 hnd1.2.1 hnd1.2.2 hne1.1 hne1.2.1 hne1.2.2
        hnd2.1 hnd2.2.1 hnd2.2.2 hne2.1 hne2.2.1 hne2.2.2
        hnd3.1 hnd3.2.1 hnd3.2.2 hne3.1 hne3.2.1 hne3.2.2
        (Finset.mem_filter.mp hs1).1 (Finset.mem_filter.mp hs2).1 (Finset.mem_filter.mp hs3).1
      omega
    -- Helper: for any u ∉ {a, b, c, b', c'}, deg_H(u) = 2!
    have hdeg_H_eq2 : ∀ u : Fin 10, u ≠ a → u ≠ b → u ≠ c → u ≠ b' → u ≠ c' →
        (H.filter (fun e => u ∈ e)).card = 2 := by
      intro u hua hub huc hub' huc'
      have heq : H.filter (fun e => u ∈ e) = (missingEdges G).filter (fun e => u ∈ e) := by
        ext e; simp only [H, Finset.mem_filter]
        constructor
        · rintro ⟨⟨heG, _⟩, hu⟩; exact ⟨heG, hu⟩
        · rintro ⟨heG, hu⟩
          refine ⟨⟨heG, ?_, ?_, ?_⟩, hu⟩
          · intro ha'; induction e using Sym2.ind with
            | _ x y =>
              rw [Sym2.mem_iff] at ha' hu
              have heq' : s(x, y) = s(a, u) := by
                rcases ha' with rfl | rfl <;> rcases hu with rfl | rfl
                · exact absurd rfl hua
                · rfl
                · exact Sym2.eq_swap
                · exact absurd rfl hua
              have h2eq : (missingEdges G).filter (fun f => a ∈ f) = {s(a, b), s(a, c)} := by
                apply (Finset.eq_of_subset_of_card_le _ _).symm
                · intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
                  rcases hf with rfl | rfl; exact Finset.mem_filter.mpr ⟨hsab, by simp⟩; exact Finset.mem_filter.mpr ⟨hsac, by simp⟩
                · rw [Finset.card_insert_of_notMem (by rw [Finset.mem_singleton, Sym2.eq_iff]; grind), Finset.card_singleton, hdeg_eq2 a]
              have hm : s(a, u) ∈ (missingEdges G).filter (fun f => a ∈ f) := Finset.mem_filter.mpr ⟨heq' ▸ heG, by simp⟩
              rw [h2eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hm; grind
          · intro hb'; induction e using Sym2.ind with
            | _ x y =>
              rw [Sym2.mem_iff] at hb' hu
              have heq' : s(x, y) = s(b, u) := by
                rcases hb' with rfl | rfl <;> rcases hu with rfl | rfl
                · exact absurd rfl hub
                · rfl
                · exact Sym2.eq_swap
                · exact absurd rfl hub
              have h2eq : (missingEdges G).filter (fun f => b ∈ f) = {s(b, a), s(b, b')} := by
                apply (Finset.eq_of_subset_of_card_le _ _).symm
                · intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
                  rcases hf with rfl | rfl; exact Finset.mem_filter.mpr ⟨by rwa [Sym2.eq_swap], by simp⟩; exact Finset.mem_filter.mpr ⟨hsbb', by simp⟩
                · rw [Finset.card_insert_of_notMem (by rw [Finset.mem_singleton, Sym2.eq_iff]; grind), Finset.card_singleton, hdeg_eq2 b]
              have hm : s(b, u) ∈ (missingEdges G).filter (fun f => b ∈ f) := Finset.mem_filter.mpr ⟨heq' ▸ heG, by simp⟩
              rw [h2eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hm; grind
          · intro hc'; induction e using Sym2.ind with
            | _ x y =>
              rw [Sym2.mem_iff] at hc' hu
              have heq' : s(x, y) = s(c, u) := by
                rcases hc' with rfl | rfl <;> rcases hu with rfl | rfl
                · exact absurd rfl huc
                · rfl
                · exact Sym2.eq_swap
                · exact absurd rfl huc
              have h2eq : (missingEdges G).filter (fun f => c ∈ f) = {s(c, a), s(c, c')} := by
                apply (Finset.eq_of_subset_of_card_le _ _).symm
                · intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
                  rcases hf with rfl | rfl; exact Finset.mem_filter.mpr ⟨by rwa [Sym2.eq_swap], by simp⟩; exact Finset.mem_filter.mpr ⟨hscc', by simp⟩
                · rw [Finset.card_insert_of_notMem (by rw [Finset.mem_singleton, Sym2.eq_iff]; grind), Finset.card_singleton, hdeg_eq2 c]
              have hm : s(c, u) ∈ (missingEdges G).filter (fun f => c ∈ f) := Finset.mem_filter.mpr ⟨heq' ▸ heG, by simp⟩
              rw [h2eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hm; grind
      rw [heq, hdeg_eq2 u]
    by_cases hbc' : b' = c'
    · -- {a, b, c, b'} is a C_4 -> H is triangle-free 2-regular on the 6 remaining vertices!
      subst hbc'
      have hnb'_H : ∀ e ∈ H, b' ∉ e := by
        intro e he hb'
        have heG := (Finset.mem_filter.mp he).1
        have h2eq : (missingEdges G).filter (fun f => b' ∈ f) = {s(b', b), s(b', c)} := by
          apply (Finset.eq_of_subset_of_card_le _ _).symm
          · intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
            rcases hf with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨by rwa [Sym2.eq_swap], by simp⟩
            · exact Finset.mem_filter.mpr ⟨by rwa [Sym2.eq_swap], by simp⟩
          · rw [Finset.card_insert_of_notMem (by rw [Finset.mem_singleton, Sym2.eq_iff]; grind),
              Finset.card_singleton, hdeg_eq2 b']
        have hm : e ∈ (missingEdges G).filter (fun f => b' ∈ f) := Finset.mem_filter.mpr ⟨heG, hb'⟩
        rw [h2eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact (Finset.mem_filter.mp he).2.2.1 (by simp)
        · exact (Finset.mem_filter.mp he).2.2.2 (by simp)
      rcases Finset.card_pos.mp (by omega : 0 < H.card) with ⟨e1, he1⟩
      induction e1 using Sym2.ind with
      | _ u v =>
        have huv := (mem_missingEdges.mp (Finset.mem_filter.mp he1).1).1
        have hu_d := hH_disj_abc _ he1 u (by simp)
        have hv_d := hH_disj_abc _ he1 v (by simp)
        have hub' : u ≠ b' := fun h => hnb'_H _ he1 (h ▸ by simp)
        have hvb' : v ≠ b' := fun h => hnb'_H _ he1 (h ▸ by simp)
        have hdeg_u := hdeg_H_eq2 u hu_d.1 hu_d.2.1 hu_d.2.2 hub' hub'
        have hdeg_v := hdeg_H_eq2 v hv_d.1 hv_d.2.1 hv_d.2.2 hvb' hvb'
        rcases hother_m u v (Finset.mem_filter.mp he1).1 with ⟨u', hu'u, hu'v, huu'⟩
        have huu'_H : s(u, u') ∈ H := by
          by_contra hnot
          have hsub : H.filter (fun e => u ∈ e) ⊆ ((missingEdges G).filter (fun e => u ∈ e)).erase s(u, u') := by
            intro f hf; rw [Finset.mem_filter] at hf
            exact Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hf.1), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf.1).1, hf.2⟩⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨huu', by simp⟩), hdeg_eq2 u, hdeg_u] at hle; omega
        have hu'_d := hH_disj_abc _ huu'_H u' (by simp)
        have hu'b' : u' ≠ b' := fun h => hnb'_H _ huu'_H (h ▸ by simp)
        have hdeg_u' := hdeg_H_eq2 u' hu'_d.1 hu'_d.2.1 hu'_d.2.2 hu'b' hu'b'
        rcases hother_m u' u (by rwa [Sym2.eq_swap]) with ⟨w, hwu', hwu, hu'w⟩
        have hu'w_H : s(u', w) ∈ H := by
          by_contra hnot
          have hsub : H.filter (fun e => u' ∈ e) ⊆ ((missingEdges G).filter (fun e => u' ∈ e)).erase s(u', w) := by
            intro f hf; rw [Finset.mem_filter] at hf
            exact Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hf.1), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf.1).1, hf.2⟩⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hu'w, by simp⟩), hdeg_eq2 u', hdeg_u'] at hle; omega
        have hwv : w ≠ v := fun h => htri u v u' huv hu'u.symm hu'v.symm (Finset.mem_filter.mp he1).1 huu' (by rw [Sym2.eq_swap]; exact h ▸ hu'w)
        -- At most 5 edges of H touch {u, v, u', w}!
        have htouch5 : (H.filter (fun e => u ∈ e ∨ v ∈ e ∨ u' ∈ e ∨ w ∈ e)).card ≤ 5 := by
          have h2u : H.filter (fun e => u ∈ e) = {s(u, v), s(u, u')} := by
            apply (Finset.eq_of_subset_of_card_le _ _).symm
            · intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
              rcases hf with rfl | rfl; exact Finset.mem_filter.mpr ⟨he1, by simp⟩; exact Finset.mem_filter.mpr ⟨huu'_H, by simp⟩
            · rw [Finset.card_insert_of_notMem (by rw [Finset.mem_singleton, Sym2.eq_iff]; grind), Finset.card_singleton, hdeg_u]
          have h2u' : H.filter (fun e => u' ∈ e) = {s(u, u'), s(u', w)} := by
            apply (Finset.eq_of_subset_of_card_le _ _).symm
            · intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
              rcases hf with rfl | rfl; exact Finset.mem_filter.mpr ⟨huu'_H, by simp⟩; exact Finset.mem_filter.mpr ⟨hu'w_H, by simp⟩
            · rw [Finset.card_insert_of_notMem (by rw [Finset.mem_singleton, Sym2.eq_iff]; grind), Finset.card_singleton, hdeg_u']
          have hsub : H.filter (fun e => u ∈ e ∨ v ∈ e ∨ u' ∈ e ∨ w ∈ e) ⊆
              {s(u, v), s(u, u'), s(u', w)} ∪
              ((H.filter (fun e => v ∈ e)).erase s(u, v)) ∪
              ((H.filter (fun e => w ∈ e)).erase s(u', w)) := by
            intro e he; rw [Finset.mem_filter] at he
            rcases he.2 with h1 | h2 | h3 | h4
            · have : e ∈ H.filter (fun f => u ∈ f) := Finset.mem_filter.mpr ⟨he.1, h1⟩
              rw [h2u] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; grind))
            · by_cases heq : e = s(u, v)
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [heq]))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨heq, Finset.mem_filter.mpr ⟨he.1, h2⟩⟩))
            · have : e ∈ H.filter (fun f => u' ∈ f) := Finset.mem_filter.mpr ⟨he.1, h3⟩
              rw [h2u'] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; grind))
            · by_cases heq : e = s(u', w)
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [heq]))
              · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨heq, Finset.mem_filter.mpr ⟨he.1, h4⟩⟩)
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_union_le ({s(u, v), s(u, u'), s(u', w)} ∪ (H.filter (fun e => v ∈ e)).erase s(u, v))
            ((H.filter (fun e => w ∈ e)).erase s(u', w))
          have h3 := Finset.card_union_le ({s(u, v), s(u, u'), s(u', w)} : Finset (Sym2 (Fin 10)))
            ((H.filter (fun e => v ∈ e)).erase s(u, v))
          have h3c : ({s(u, v), s(u, u'), s(u', w)} : Finset (Sym2 (Fin 10))).card ≤ 3 := by
            have := Finset.card_insert_le (s(u, v)) {s(u, u'), s(u', w)}
            have := Finset.card_insert_le (s(u, u')) {s(u', w)}
            simp only [Finset.card_singleton] at *; omega
          have hmv : s(u, v) ∈ H.filter (fun e => v ∈ e) := Finset.mem_filter.mpr ⟨he1, by simp⟩
          have hmw : s(u', w) ∈ H.filter (fun e => w ∈ e) := Finset.mem_filter.mpr ⟨hu'w_H, by simp⟩
          have hw_le2 : (H.filter (fun e => w ∈ e)).card ≤ 2 :=
            le_trans (Finset.card_le_card (fun e he => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1, (Finset.mem_filter.mp he).2⟩)) (hdeg_miss w)
          rw [Finset.card_erase_of_mem hmv, hdeg_v] at h3
          rw [Finset.card_erase_of_mem hmw] at h2
          omega
        have hrem : 0 < (H \ H.filter (fun e => u ∈ e ∨ v ∈ e ∨ u' ∈ e ∨ w ∈ e)).card := by
          rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]; omega
        rcases Finset.card_pos.mp hrem with ⟨e3, he3m⟩
        have he3_sd := Finset.mem_sdiff.mp he3m
        have he3_H : e3 ∈ H := he3_sd.1
        induction e3 using Sym2.ind with
        | _ a3 b3 =>
          have hdisj : ¬ (u ∈ s(a3, b3) ∨ v ∈ s(a3, b3) ∨ u' ∈ s(a3, b3) ∨ w ∈ s(a3, b3)) :=
            fun h => he3_sd.2 (Finset.mem_filter.mpr ⟨he3_H, h⟩)
          simp only [Sym2.mem_iff, not_or] at hdisj
          exact hfinish_H u v u' w a3 b3 huv hu'u.symm hwu.symm hdisj.1.1 hdisj.1.2
            hu'v.symm hwv.symm hdisj.2.1.1 hdisj.2.1.2 hwu'.symm
            hdisj.2.2.1.1 hdisj.2.2.1.2 hdisj.2.2.2.1 hdisj.2.2.2.2
            (mem_missingEdges.mp (Finset.mem_filter.mp he3_H).1).1 he1 hu'w_H he3_H
    · -- b' ≠ c': b' has unique neighbor x in H!
      rcases hother_m b' b (by rwa [Sym2.eq_swap]) with ⟨x, hxb', hxb, hsb'x⟩
      have hx_not_abc : x ≠ a ∧ x ≠ b ∧ x ≠ c := by
        refine ⟨fun h => ?_, hxb, fun h => ?_⟩
        · exact htri a b b' hab hb'a.symm hb'b.symm hsab (by rw [Sym2.eq_swap]; exact h ▸ hsb'x) hsbb'
        · have h2c : (missingEdges G).filter (fun e => c ∈ e) = {s(c, a), s(c, c')} := by
            apply (Finset.eq_of_subset_of_card_le _ _).symm
            · intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
              rcases hf with rfl | rfl; exact Finset.mem_filter.mpr ⟨by rw [Sym2.eq_swap]; exact hsac, by simp⟩; exact Finset.mem_filter.mpr ⟨hscc', by simp⟩
            · rw [Finset.card_insert_of_notMem (by rw [Finset.mem_singleton, Sym2.eq_iff]; grind), Finset.card_singleton, hdeg_eq2 c]
          have hm : s(b', c) ∈ (missingEdges G).filter (fun e => c ∈ e) := Finset.mem_filter.mpr ⟨h ▸ hsb'x, by simp⟩
          rw [h2c] at hm; simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hm; grind
      have hsb'x_H : s(b', x) ∈ H := Finset.mem_filter.mpr ⟨hsb'x, by
        simp only [Sym2.mem_iff, not_or]
        exact ⟨⟨hb'a.symm, hx_not_abc.1.symm⟩, ⟨hb'b.symm, hx_not_abc.2.1.symm⟩, ⟨hb'c.symm, hx_not_abc.2.2.symm⟩⟩⟩
      have hb'_H_eq : H.filter (fun e => b' ∈ e) = {s(b', x)} := by
        have h2b' : (missingEdges G).filter (fun e => b' ∈ e) = {s(b', b), s(b', x)} := by
          apply (Finset.eq_of_subset_of_card_le _ _).symm
          · intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
            rcases hf with rfl | rfl; exact Finset.mem_filter.mpr ⟨by rwa [Sym2.eq_swap], by simp⟩; exact Finset.mem_filter.mpr ⟨hsb'x, by simp⟩
          · rw [Finset.card_insert_of_notMem (by rw [Finset.mem_singleton, Sym2.eq_iff]; grind), Finset.card_singleton, hdeg_eq2 b']
        ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨heH, hb'e⟩
          have : e ∈ (missingEdges G).filter (fun f => b' ∈ f) := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heH).1, hb'e⟩
          rw [h2b'] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · exact absurd (by simp : b ∈ s(b', b)) (Finset.mem_filter.mp heH).2.2.1
          · rfl
        · rintro rfl; exact ⟨hsb'x_H, by simp⟩
      let H1 := H.filter (fun e => b' ∉ e ∧ x ∉ e)
      have hH1_ge4 : 4 ≤ H1.card := by
        have hsub : H \ H1 ⊆ {s(b', x)} ∪ (((missingEdges G).filter (fun e => x ∈ e)).erase s(b', x)) := by
          intro e he; rw [Finset.mem_sdiff] at he
          have ht : b' ∈ e ∨ x ∈ e := by by_contra hn; push Not at hn; exact he.2 (Finset.mem_filter.mpr ⟨he.1, hn⟩)
          rcases ht with h1 | h2
          · have : e ∈ H.filter (fun f => b' ∈ f) := Finset.mem_filter.mpr ⟨he.1, h1⟩
            rw [hb'_H_eq] at this; exact Finset.mem_union_left _ this
          · by_cases heq : e = s(b', x)
            · exact Finset.mem_union_left _ (by simp [heq])
            · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨heq, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he.1).1, h2⟩⟩)
        have h1 := Finset.card_le_card hsub
        have hsd : (H \ H1).card = H.card - H1.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
        have h2 := Finset.card_union_le ({s(b', x)} : Finset (Sym2 (Fin 10)))
          (((missingEdges G).filter (fun e => x ∈ e)).erase s(b', x))
        have hmx : s(b', x) ∈ (missingEdges G).filter (fun e => x ∈ e) := Finset.mem_filter.mpr ⟨hsb'x, by simp⟩
        rw [Finset.card_singleton, Finset.card_erase_of_mem hmx, hdeg_eq2 x] at h2
        omega
      by_cases hxc' : x = c'
      · -- s(b', c') is a K_2 component -> H1 has 5 edges! Any edge e2 leaves >= 5 - 3 = 2 edges!
        subst hxc'
        have hH1_5 : H1.card = 5 := by
          have hsub : H \ H1 ⊆ {s(b', x)} := by
            intro e he; rw [Finset.mem_sdiff] at he
            have ht : b' ∈ e ∨ x ∈ e := by by_contra hn; push Not at hn; exact he.2 (Finset.mem_filter.mpr ⟨he.1, hn⟩)
            rcases ht with h1 | h2
            · have : e ∈ H.filter (fun f => b' ∈ f) := Finset.mem_filter.mpr ⟨he.1, h1⟩
              rwa [hb'_H_eq] at this
            · have h2x : (missingEdges G).filter (fun f => x ∈ f) = {s(x, c), s(x, b')} := by
                apply (Finset.eq_of_subset_of_card_le _ _).symm
                · intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
                  rcases hf with rfl | rfl; exact Finset.mem_filter.mpr ⟨by rwa [Sym2.eq_swap], by simp⟩; exact Finset.mem_filter.mpr ⟨by rwa [Sym2.eq_swap], by simp⟩
                · rw [Finset.card_insert_of_notMem (by rw [Finset.mem_singleton, Sym2.eq_iff]; grind), Finset.card_singleton, hdeg_eq2 x]
              have hm : e ∈ (missingEdges G).filter (fun f => x ∈ f) := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he.1).1, h2⟩
              rw [h2x] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl
              · exact absurd (by simp : c ∈ s(x, c)) (Finset.mem_filter.mp he.1).2.2.2
              · rw [Sym2.eq_swap]; simp
          have h1 := Finset.card_le_card hsub
          have hsd : (H \ H1).card = H.card - H1.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
          rw [Finset.card_singleton] at h1
          have hmem1 : s(b', x) ∉ H1 := fun h => (Finset.mem_filter.mp h).2.1 (by simp)
          have hle5 : H1.card ≤ 5 := by
            have hsub2 : insert s(b', x) H1 ⊆ H := Finset.insert_subset_iff.mpr ⟨hsb'x_H, Finset.filter_subset _ _⟩
            have := Finset.card_le_card hsub2
            rw [Finset.card_insert_of_notMem hmem1] at this; omega
          omega
        rcases Finset.card_pos.mp (by omega : 0 < H1.card) with ⟨e2, he2⟩
        induction e2 using Sym2.ind with
        | _ d2 f2 =>
          have ht3 : (H1.filter (fun e => d2 ∈ e ∨ f2 ∈ e)).card ≤ 3 := by
            have hsub : H1.filter (fun e => d2 ∈ e ∨ f2 ∈ e) ⊆
                ((missingEdges G).filter (fun e => d2 ∈ e)) ∪
                (((missingEdges G).filter (fun e => f2 ∈ e)).erase s(d2, f2)) := by
              intro e he; rw [Finset.mem_filter] at he
              have heG := (Finset.mem_filter.mp (Finset.mem_filter.mp he.1).1).1
              rcases he.2 with h1 | h2
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heG, h1⟩)
              · by_cases heq : e = s(d2, f2)
                · subst heq; exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heG, by simp⟩)
                · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨heq, Finset.mem_filter.mpr ⟨heG, h2⟩⟩)
            have hm2 : s(d2, f2) ∈ (missingEdges G).filter (fun e => f2 ∈ e) :=
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he2).1).1, by simp⟩
            have h1 := Finset.card_le_card hsub
            have h2 := Finset.card_union_le ((missingEdges G).filter (fun e => d2 ∈ e))
              (((missingEdges G).filter (fun e => f2 ∈ e)).erase s(d2, f2))
            rw [Finset.card_erase_of_mem hm2, hdeg_eq2 d2, hdeg_eq2 f2] at h2; omega
          have hrem : 0 < (H1 \ H1.filter (fun e => d2 ∈ e ∨ f2 ∈ e)).card := by
            rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]; omega
          rcases Finset.card_pos.mp hrem with ⟨e3, he3m⟩
          have he3_sd := Finset.mem_sdiff.mp he3m
          have he3_H1 : e3 ∈ H1 := he3_sd.1
          induction e3 using Sym2.ind with
          | _ d3 f3 =>
            have hd2 := (Finset.mem_filter.mp he2).2
            have hd3 := (Finset.mem_filter.mp he3_H1).2
            have hdisj23 : ¬ (d2 ∈ s(d3, f3) ∨ f2 ∈ s(d3, f3)) := fun h => he3_sd.2 (Finset.mem_filter.mpr ⟨he3_H1, h⟩)
            simp only [Sym2.mem_iff, not_or] at hd2 hd3 hdisj23
            exact hfinish_H b' x d2 f2 d3 f3 hxb'.symm hd2.1.1 hd2.1.2 hd3.1.1 hd3.1.2
              hd2.2.1 hd2.2.2 hd3.2.1 hd3.2.2 (mem_missingEdges.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he2).1).1).1
              hdisj23.1.1 hdisj23.1.2 hdisj23.2.1 hdisj23.2.2
              (mem_missingEdges.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he3_H1).1).1).1
              hsb'x_H (Finset.mem_filter.mp he2).1 (Finset.mem_filter.mp he3_H1).1
      · -- x ≠ c': x has another neighbor y ≠ b' in H!
        rcases hother_m x b' (by rwa [Sym2.eq_swap]) with ⟨y, hyx, hyb', hsxy⟩
        have hdeg_x := hdeg_H_eq2 x hx_not_abc.1 hx_not_abc.2.1 hx_not_abc.2.2 hxb' hxc'
        have hsxy_H : s(x, y) ∈ H := by
          by_contra hnot
          have hsub : H.filter (fun e => x ∈ e) ⊆ ((missingEdges G).filter (fun e => x ∈ e)).erase s(x, y) := by
            intro f hf; rw [Finset.mem_filter] at hf
            exact Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hf.1), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf.1).1, hf.2⟩⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hsxy, by simp⟩), hdeg_eq2 x, hdeg_x] at hle; omega
        by_cases hyc' : y = c'
        · -- b'-x-c' is a P_3 -> H1 has 4 edges on 4 vertices (2-regular C_4!), so pick e2, leaving >= 4 - 3 = 1 edge e3!
          rcases Finset.card_pos.mp (by omega : 0 < H1.card) with ⟨e2, he2⟩
          induction e2 using Sym2.ind with
          | _ d2 f2 =>
            have ht3 : (H1.filter (fun e => d2 ∈ e ∨ f2 ∈ e)).card ≤ 3 := by
              have hsub : H1.filter (fun e => d2 ∈ e ∨ f2 ∈ e) ⊆
                  ((missingEdges G).filter (fun e => d2 ∈ e)) ∪
                  (((missingEdges G).filter (fun e => f2 ∈ e)).erase s(d2, f2)) := by
                intro e he; rw [Finset.mem_filter] at he
                have heG := (Finset.mem_filter.mp (Finset.mem_filter.mp he.1).1).1
                rcases he.2 with h1 | h2
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heG, h1⟩)
                · by_cases heq : e = s(d2, f2)
                  · subst heq; exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heG, by simp⟩)
                  · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨heq, Finset.mem_filter.mpr ⟨heG, h2⟩⟩)
              have hm2 : s(d2, f2) ∈ (missingEdges G).filter (fun e => f2 ∈ e) :=
                Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he2).1).1, by simp⟩
              have h1 := Finset.card_le_card hsub
              have h2 := Finset.card_union_le ((missingEdges G).filter (fun e => d2 ∈ e))
                (((missingEdges G).filter (fun e => f2 ∈ e)).erase s(d2, f2))
              rw [Finset.card_erase_of_mem hm2, hdeg_eq2 d2, hdeg_eq2 f2] at h2; omega
            have hrem : 0 < (H1 \ H1.filter (fun e => d2 ∈ e ∨ f2 ∈ e)).card := by
              rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]; omega
            rcases Finset.card_pos.mp hrem with ⟨e3, he3m⟩
            have he3_sd := Finset.mem_sdiff.mp he3m
            have he3_H1 : e3 ∈ H1 := he3_sd.1
            induction e3 using Sym2.ind with
            | _ d3 f3 =>
              have hd2 := (Finset.mem_filter.mp he2).2
              have hd3 := (Finset.mem_filter.mp he3_H1).2
              have hdisj23 : ¬ (d2 ∈ s(d3, f3) ∨ f2 ∈ s(d3, f3)) := fun h => he3_sd.2 (Finset.mem_filter.mpr ⟨he3_H1, h⟩)
              simp only [Sym2.mem_iff, not_or] at hd2 hd3 hdisj23
              exact hfinish_H b' x d2 f2 d3 f3 hxb'.symm hd2.1.1 hd2.1.2 hd3.1.1 hd3.1.2
                hd2.2.1 hd2.2.2 hd3.2.1 hd3.2.2 (mem_missingEdges.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he2).1).1).1
                hdisj23.1.1 hdisj23.1.2 hdisj23.2.1 hdisj23.2.2
                (mem_missingEdges.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he3_H1).1).1).1
                hsb'x_H (Finset.mem_filter.mp he2).1 (Finset.mem_filter.mp he3_H1).1
        · -- y ≠ c': y has deg_H(y) = 2, so y has another neighbor z ≠ x in H1!
          have hy_d := hH_disj_abc _ hsxy_H y (by simp)
          have hdeg_y := hdeg_H_eq2 y hy_d.1 hy_d.2.1 hy_d.2.2 hyb' hyc'
          rcases hother_m y x (by rwa [Sym2.eq_swap]) with ⟨z, hzy, hzx, hsyz⟩
          have hsyz_H : s(y, z) ∈ H := by
            by_contra hnot
            have hsub : H.filter (fun e => y ∈ e) ⊆ ((missingEdges G).filter (fun e => y ∈ e)).erase s(y, z) := by
              intro f hf; rw [Finset.mem_filter] at hf
              exact Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hf.1), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf.1).1, hf.2⟩⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hsyz, by simp⟩), hdeg_eq2 y, hdeg_y] at hle; omega
          have hzb' : z ≠ b' := fun h => htri b' x y hxb'.symm hyb'.symm hyx.symm hsb'x (by rw [Sym2.eq_swap]; exact h ▸ hsyz) hsxy
          have hsyz_H1 : s(y, z) ∈ H1 := Finset.mem_filter.mpr ⟨hsyz_H, by
            simp only [Sym2.mem_iff, not_or]; exact ⟨⟨hyb'.symm, hzb'.symm⟩, ⟨hyx.symm, hzx.symm⟩⟩⟩
          -- At most 2 edges of H1 touch {y, z} (since s(x, y) ∉ H1, y has ONLY s(y, z) in H1, and z has <= 1 other)!
          have ht2 : (H1.filter (fun e => y ∈ e ∨ z ∈ e)).card ≤ 2 := by
            have h2y : (missingEdges G).filter (fun e => y ∈ e) = {s(x, y), s(y, z)} := by
              apply (Finset.eq_of_subset_of_card_le _ _).symm
              · intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
                rcases hf with rfl | rfl; exact Finset.mem_filter.mpr ⟨hsxy, by simp⟩; exact Finset.mem_filter.mpr ⟨hsyz, by simp⟩
              · rw [Finset.card_insert_of_notMem (by rw [Finset.mem_singleton, Sym2.eq_iff]; grind), Finset.card_singleton, hdeg_eq2 y]
            have hsub : H1.filter (fun e => y ∈ e ∨ z ∈ e) ⊆
                {s(y, z)} ∪ (((missingEdges G).filter (fun e => z ∈ e)).erase s(y, z)) := by
              intro e he; rw [Finset.mem_filter] at he
              have heG := (Finset.mem_filter.mp (Finset.mem_filter.mp he.1).1).1
              rcases he.2 with h1 | h2
              · have hm : e ∈ (missingEdges G).filter (fun f => y ∈ f) := Finset.mem_filter.mpr ⟨heG, h1⟩
                rw [h2y] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with rfl | rfl
                · exact absurd (by simp : x ∈ s(x, y)) (Finset.mem_filter.mp he.1).2.2
                · exact Finset.mem_union_left _ (by simp)
              · by_cases heq : e = s(y, z)
                · exact Finset.mem_union_left _ (by simp [heq])
                · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨heq, Finset.mem_filter.mpr ⟨heG, h2⟩⟩)
            have h1 := Finset.card_le_card hsub
            have h2 := Finset.card_union_le ({s(y, z)} : Finset (Sym2 (Fin 10)))
              (((missingEdges G).filter (fun e => z ∈ e)).erase s(y, z))
            have hmz : s(y, z) ∈ (missingEdges G).filter (fun e => z ∈ e) := Finset.mem_filter.mpr ⟨hsyz, by simp⟩
            rw [Finset.card_singleton, Finset.card_erase_of_mem hmz, hdeg_eq2 z] at h2; omega
          have hrem : 0 < (H1 \ H1.filter (fun e => y ∈ e ∨ z ∈ e)).card := by
            rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]; omega
          rcases Finset.card_pos.mp hrem with ⟨e3, he3m⟩
          have he3_sd := Finset.mem_sdiff.mp he3m
          have he3_H1 : e3 ∈ H1 := he3_sd.1
          induction e3 using Sym2.ind with
          | _ d3 f3 =>
            have hd3 := (Finset.mem_filter.mp he3_H1).2
            have hdisjyz : ¬ (y ∈ s(d3, f3) ∨ z ∈ s(d3, f3)) := fun h => he3_sd.2 (Finset.mem_filter.mpr ⟨he3_H1, h⟩)
            simp only [Sym2.mem_iff, not_or] at hd3 hdisjyz
            exact hfinish_H b' x y z d3 f3 hxb'.symm hyb'.symm hzb'.symm hd3.1.1 hd3.1.2
              hyx.symm hzx.symm hd3.2.1 hd3.2.2 hzy.symm
              hdisjyz.1.1 hdisjyz.1.2 hdisjyz.2.1 hdisjyz.2.2
              (mem_missingEdges.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he3_H1).1).1).1
              hsb'x_H hsyz_H (Finset.mem_filter.mp he3_H1).1


private lemma no_minimal_10_delta_ge7 {k : ℕ} {G : SimpleGraph (Fin 10)} [DecidableRel G.Adj]
    (hM : MinimalHyp 10 G k)
    (hbal : 252 * (2 * k + 1) ≤ 112 * G.edgeFinset.card)
    (hadd : G.edgeFinset.card + (missingEdges G).card = Nat.choose 10 2)
    (hch : Nat.choose 10 2 = 45)
    (hdeg7 : ∀ v : Fin 10, 7 ≤ G.degree v) : False := by
  have hm_le10 : (missingEdges G).card ≤ 10 := by
    have hsum : 2 * G.edgeFinset.card = ∑ v : Fin 10, G.degree v :=
      (SimpleGraph.sum_degrees_eq_twice_card_edges G).symm
    have h70 : 70 ≤ ∑ v : Fin 10, G.degree v := by
      calc 70 = ∑ _v : Fin 10, 7 := by decide
        _ ≤ ∑ v : Fin 10, G.degree v := Finset.sum_le_sum (fun v _ => hdeg7 v)
    omega
  have hlen13 : P13.length = 13 := by decide
  have hdeg_miss : ∀ u : Fin 10, ((missingEdges G).filter (fun e => u ∈ e)).card ≤ 2 :=
    card_missing_touching_le G hdeg7
  by_cases hm4 : (missingEdges G).card ≤ 4
  · have hp := packing_from_perm_avoid hM P13 valid_P13 [] (by decide) (Equiv.refl _)
    have hdiff : ((missingEdges G).image (Sym2.map (Equiv.refl (Fin 10)).symm) \
        (([] : List (Fin 10 × Fin 10)).map (fun e => s(e.1, e.2))).toFinset).card ≤ (missingEdges G).card := by
      calc _ ≤ ((missingEdges G).image (Sym2.map (Equiv.refl (Fin 10)).symm)).card := Finset.card_le_card Finset.sdiff_subset
        _ = (missingEdges G).card := card_image_sym2_perm _ _
    omega
  by_cases hm5 : (missingEdges G).card = 5
  · rcases Finset.card_pos.mp (by omega : 0 < (missingEdges G).card) with ⟨e1, he1⟩
    induction e1 using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := (mem_missingEdges.mp he1).1
      rcases exists_perm_of_inj ({4, 5} : Finset (Fin 10)) (fun i => if i = 4 then a else b) (by
        intro i hi j hj hij; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · rfl
        · exact absurd hij hab
        · exact absurd hij.symm hab
        · rfl) with ⟨σ, hσ⟩
      have hσ4 : σ 4 = a := by simpa using hσ 4 (by simp)
      have hσ5 : σ 5 = b := by simpa using hσ 5 (by simp)
      have hp := packing_from_perm_avoid hM P13 valid_P13 U13 unused_U13 σ
      have hC1 : ({s((4 : Fin 10), 5)} : Finset (Sym2 (Fin 10))) ⊆ (missingEdges G).image (Sym2.map σ.symm) :=
        Finset.singleton_subset_iff.mpr (Finset.mem_image.mpr ⟨s(a, b), he1, by rw [← hσ4, ← hσ5]; simp⟩)
      have hC2 : ({s((4 : Fin 10), 5)} : Finset (Sym2 (Fin 10))) ⊆ (U13.map (fun e => s(e.1, e.2))).toFinset :=
        Finset.singleton_subset_iff.mpr (by simp [U13])
      have hdiff := card_sdiff_ge_of_subset hC1 hC2
      rw [card_image_sym2_perm, Finset.card_singleton] at hdiff; omega
  by_cases hm7 : (missingEdges G).card ≤ 7
  · -- m in {6, 7}: pick any 2 distinct missing edges!
    rcases Finset.one_lt_card.mp (by omega : 1 < (missingEdges G).card) with ⟨e1, he1, e2, he2, h12⟩
    induction e1 using Sym2.ind with
    | _ a b =>
    induction e2 using Sym2.ind with
    | _ c d =>
      have hab : a ≠ b := (mem_missingEdges.mp he1).1
      have hcd : c ≠ d := (mem_missingEdges.mp he2).1
      have hsave2_adj : ∀ p q r : Fin 10, p ≠ q → p ≠ r → q ≠ r →
          s(p, q) ∈ missingEdges G → s(p, r) ∈ missingEdges G → False := by
        intro p q r hpq hpr hqr hspq hspr
        let f : Fin 10 → Fin 10 := fun i => if i = 0 then p else if i = 1 then q else r
        rcases exists_perm_of_inj ({0, 1, 2} : Finset (Fin 10)) f (by
          intro i hi j hj hij; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
          rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
          all_goals simp only [f, ↓reduceIte, (by decide : (1 : Fin 10) ≠ 0),
            (by decide : (2 : Fin 10) ≠ 0), (by decide : (2 : Fin 10) ≠ 1)] at hij
          all_goals grind) with ⟨σ, hσ⟩
        have hσ0 : σ 0 = p := by simpa [f] using hσ 0 (by simp)
        have hσ1 : σ 1 = q := by simpa [f] using hσ 1 (by simp)
        have hσ2 : σ 2 = r := by simpa [f] using hσ 2 (by simp)
        have hp := packing_from_perm_avoid hM P13 valid_P13 U13 unused_U13 σ
        let C : Finset (Sym2 (Fin 10)) := {s(0, 1), s(0, 2)}
        have hC1 : C ⊆ (missingEdges G).image (Sym2.map σ.symm) := by
          intro e he; simp only [C, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact Finset.mem_image.mpr ⟨s(p, q), hspq, by rw [← hσ0, ← hσ1]; simp⟩
          · exact Finset.mem_image.mpr ⟨s(p, r), hspr, by rw [← hσ0, ← hσ2]; simp⟩
        have hC2 : C ⊆ (U13.map (fun e => s(e.1, e.2))).toFinset := by
          intro e he; simp only [C, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl <;> simp [U13]
        have hCc : C.card = 2 := by simp only [C]; rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
        have hdiff := card_sdiff_ge_of_subset hC1 hC2
        rw [card_image_sym2_perm, hCc] at hdiff; omega
      by_cases hac : a = c
      · subst hac; exact hsave2_adj a b d hab hcd (fun h => h12 (by rw [h])) he1 he2
      by_cases had : a = d
      · subst had; exact hsave2_adj a b c hab hcd.symm (fun h => h12 (by rw [h, Sym2.eq_swap])) he1 (by rwa [Sym2.eq_swap])
      by_cases hbc : b = c
      · subst hbc; exact hsave2_adj b a d hab.symm hcd (fun h => h12 (by rw [h, Sym2.eq_swap])) (by rwa [Sym2.eq_swap]) he2
      by_cases hbd : b = d
      · subst hbd; exact hsave2_adj b a c hab.symm hcd.symm (fun h => h12 (by rw [h])) (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap])
      let f : Fin 10 → Fin 10 := fun i => if i = 4 then a else if i = 5 then b else if i = 6 then c else d
      rcases exists_perm_of_inj ({4, 5, 6, 7} : Finset (Fin 10)) f (by
        intro i hi j hj hij; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
        rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
        all_goals simp only [f, ↓reduceIte, (by decide : (5 : Fin 10) ≠ 4), (by decide : (6 : Fin 10) ≠ 4),
          (by decide : (7 : Fin 10) ≠ 4), (by decide : (6 : Fin 10) ≠ 5), (by decide : (7 : Fin 10) ≠ 5),
          (by decide : (7 : Fin 10) ≠ 6)] at hij
        all_goals grind) with ⟨σ, hσ⟩
      have hσ4 : σ 4 = a := by simpa [f] using hσ 4 (by simp)
      have hσ5 : σ 5 = b := by simpa [f] using hσ 5 (by simp)
      have hσ6 : σ 6 = c := by simpa [f] using hσ 6 (by simp)
      have hσ7 : σ 7 = d := by simpa [f] using hσ 7 (by simp)
      have hp := packing_from_perm_avoid hM P13 valid_P13 U13 unused_U13 σ
      let C : Finset (Sym2 (Fin 10)) := {s(4, 5), s(6, 7)}
      have hC1 : C ⊆ (missingEdges G).image (Sym2.map σ.symm) := by
        intro e he; simp only [C, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact Finset.mem_image.mpr ⟨s(a, b), he1, by rw [← hσ4, ← hσ5]; simp⟩
        · exact Finset.mem_image.mpr ⟨s(c, d), he2, by rw [← hσ6, ← hσ7]; simp⟩
      have hC2 : C ⊆ (U13.map (fun e => s(e.1, e.2))).toFinset := by
        intro e he; simp only [C, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> simp [U13]
      have hCc : C.card = 2 := by simp only [C]; rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
      have hdiff := card_sdiff_ge_of_subset hC1 hC2
      rw [card_image_sym2_perm, hCc] at hdiff; omega
  -- Now m in {8, 9, 10}! First helper: any P_3 = {s(a,b), s(a,c)} has <= 4 missing edges touching {a, b, c}!
  have hp3_touch_le4 : ∀ a b c : Fin 10, a ≠ b → a ≠ c → b ≠ c →
      s(a, b) ∈ missingEdges G → s(a, c) ∈ missingEdges G →
      ((missingEdges G).filter (fun e => a ∈ e ∨ b ∈ e ∨ c ∈ e)).card ≤ 4 := by
    intro a b c hab hac hbc hsab hsac
    have ha_eq : (missingEdges G).filter (fun e => a ∈ e) = {s(a, b), s(a, c)} := by
      apply (Finset.eq_of_subset_of_card_le _ _).symm
      · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hsab, by simp⟩
        · exact Finset.mem_filter.mpr ⟨hsac, by simp⟩
      · rw [Finset.card_insert_of_notMem (by rw [Finset.mem_singleton, Sym2.eq_iff]; grind),
          Finset.card_singleton]
        exact hdeg_miss a
    have hsub : (missingEdges G).filter (fun e => a ∈ e ∨ b ∈ e ∨ c ∈ e) ⊆
        {s(a, b), s(a, c)} ∪
        (((missingEdges G).filter (fun e => b ∈ e)).erase s(a, b)) ∪
        (((missingEdges G).filter (fun e => c ∈ e)).erase s(a, c)) := by
      intro e he; rw [Finset.mem_filter] at he
      rcases he.2 with h1 | h2 | h3
      · have : e ∈ (missingEdges G).filter (fun f => a ∈ f) := Finset.mem_filter.mpr ⟨he.1, h1⟩
        rw [ha_eq] at this; exact Finset.mem_union_left _ (Finset.mem_union_left _ this)
      · by_cases heq : e = s(a, b)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [heq]))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨heq, Finset.mem_filter.mpr ⟨he.1, h2⟩⟩))
      · by_cases heq : e = s(a, c)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [heq]))
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨heq, Finset.mem_filter.mpr ⟨he.1, h3⟩⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le ({s(a, b), s(a, c)} ∪ ((missingEdges G).filter (fun e => b ∈ e)).erase s(a, b))
      (((missingEdges G).filter (fun e => c ∈ e)).erase s(a, c))
    have h3 := Finset.card_union_le ({s(a, b), s(a, c)} : Finset (Sym2 (Fin 10)))
      (((missingEdges G).filter (fun e => b ∈ e)).erase s(a, b))
    have h2c : ({s(a, b), s(a, c)} : Finset (Sym2 (Fin 10))).card ≤ 2 := by
      have := Finset.card_insert_le (s(a, b)) {s(a, c)}; simp only [Finset.card_singleton] at *; omega
    have hmb : s(a, b) ∈ (missingEdges G).filter (fun e => b ∈ e) := Finset.mem_filter.mpr ⟨hsab, by simp⟩
    have hmc : s(a, c) ∈ (missingEdges G).filter (fun e => c ∈ e) := Finset.mem_filter.mpr ⟨hsac, by simp⟩
    have hdb := hdeg_miss b; have hdc := hdeg_miss c
    rw [Finset.card_erase_of_mem hmb] at h3
    rw [Finset.card_erase_of_mem hmc] at h2
    omega
  -- Since m >= 8, there exists a vertex a with deg_Gbar(a) = 2!
  obtain ⟨a, ha2⟩ : ∃ a : Fin 10, ((missingEdges G).filter (fun e => a ∈ e)).card = 2 := by
    by_contra hno; push Not at hno
    have hle1 : ∀ u : Fin 10, 8 ≤ G.degree u := fun u => by
      have h1 := hdeg_miss u; have h2 := hno u; rw [card_missing_at] at h1 h2; omega
    have hsum : 2 * G.edgeFinset.card = ∑ v : Fin 10, G.degree v :=
      (SimpleGraph.sum_degrees_eq_twice_card_edges G).symm
    have h80 : 80 ≤ ∑ v : Fin 10, G.degree v := by
      calc 80 = ∑ _v : Fin 10, 8 := by decide
        _ ≤ ∑ v : Fin 10, G.degree v := Finset.sum_le_sum (fun v _ => hle1 v)
    omega
  have h2neigh : ∀ u : Fin 10, ((missingEdges G).filter (fun e => u ∈ e)).card = 2 →
      ∃ b c : Fin 10, u ≠ b ∧ u ≠ c ∧ b ≠ c ∧ s(u, b) ∈ missingEdges G ∧ s(u, c) ∈ missingEdges G := by
    intro u hu2
    rcases Finset.card_eq_two.mp hu2 with ⟨e1, e2, h12, heq⟩
    have he1 : e1 ∈ (missingEdges G).filter (fun e => u ∈ e) := heq ▸ by simp
    have he2 : e2 ∈ (missingEdges G).filter (fun e => u ∈ e) := heq ▸ by simp
    induction e1 using Sym2.ind with
    | _ x1 y1 =>
    induction e2 using Sym2.ind with
    | _ x2 y2 =>
      rw [Finset.mem_filter, mem_missingEdges, Sym2.mem_iff] at he1 he2
      obtain ⟨b, hub, hs1⟩ : ∃ b, u ≠ b ∧ s(u, b) = s(x1, y1) := by
        rcases he1.2 with rfl | rfl; exact ⟨y1, he1.1.1, rfl⟩; exact ⟨x1, he1.1.1.symm, Sym2.eq_swap⟩
      obtain ⟨c, huc, hs2⟩ : ∃ c, u ≠ c ∧ s(u, c) = s(x2, y2) := by
        rcases he2.2 with rfl | rfl; exact ⟨y2, he2.1.1, rfl⟩; exact ⟨x2, he2.1.1.symm, Sym2.eq_swap⟩
      have hbc : b ≠ c := fun h => h12 (by rw [← hs1, ← hs2, h])
      exact ⟨b, c, hub, huc, hbc, hs1.symm ▸ mem_missingEdges.mpr he1.1, hs2.symm ▸ mem_missingEdges.mpr he2.1⟩
  by_cases hm8 : (missingEdges G).card = 8
  · rcases h2neigh a ha2 with ⟨b, c, hab, hac, hbc, hsab, hsac⟩
    have ht4 := hp3_touch_le4 a b c hab hac hbc hsab hsac
    have hrem : 0 < (missingEdges G \ (missingEdges G).filter (fun e => a ∈ e ∨ b ∈ e ∨ c ∈ e)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]; omega
    rcases Finset.card_pos.mp hrem with ⟨e1, he1m⟩
    rw [Finset.mem_sdiff, Finset.mem_filter] at he1m
    induction e1 using Sym2.ind with
    | _ d1 f1 =>
      have hdisj : ¬ (a ∈ s(d1, f1) ∨ b ∈ s(d1, f1) ∨ c ∈ s(d1, f1)) := fun h => he1m.2 ⟨he1m.1, h⟩
      simp only [Sym2.mem_iff, not_or] at hdisj
      have h13 := (save_p3_matching_U13 hM a b c hab hac hbc hsab hsac).1 d1 f1 (mem_missingEdges.mp he1m.1).1
        (Ne.symm hdisj.1.1) (Ne.symm hdisj.2.1.1) (Ne.symm hdisj.2.2.1) (Ne.symm hdisj.1.2) (Ne.symm hdisj.2.1.2) (Ne.symm hdisj.2.2.2) he1m.1
      omega
  by_cases hm9 : (missingEdges G).card = 9
  · rcases h2neigh a ha2 with ⟨b, c, hab, hac, hbc, hsab, hsac⟩
    have ht4 := hp3_touch_le4 a b c hab hac hbc hsab hsac
    let H := missingEdges G \ (missingEdges G).filter (fun e => a ∈ e ∨ b ∈ e ∨ c ∈ e)
    have hH5 : 5 ≤ H.card := by rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]; omega
    rcases Finset.card_pos.mp (by omega : 0 < H.card) with ⟨e1, he1m⟩
    have he1_sd := Finset.mem_sdiff.mp he1m
    rw [Finset.mem_filter] at he1_sd
    induction e1 using Sym2.ind with
    | _ d1 f1 =>
      have hdisj1 : ¬ (a ∈ s(d1, f1) ∨ b ∈ s(d1, f1) ∨ c ∈ s(d1, f1)) := fun h => he1_sd.2 ⟨he1_sd.1, h⟩
      simp only [Sym2.mem_iff, not_or] at hdisj1
      -- At most 3 edges in H touch {d1, f1}!
      have ht3 : (H.filter (fun e => d1 ∈ e ∨ f1 ∈ e)).card ≤ 3 := by
        have hsub : H.filter (fun e => d1 ∈ e ∨ f1 ∈ e) ⊆
            ((missingEdges G).filter (fun e => d1 ∈ e)) ∪
            (((missingEdges G).filter (fun e => f1 ∈ e)).erase s(d1, f1)) := by
          intro e he; rw [Finset.mem_filter] at he
          have heG := (Finset.mem_sdiff.mp he.1).1
          rcases he.2 with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heG, h1⟩)
          · by_cases heq : e = s(d1, f1)
            · subst heq; exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heG, by simp⟩)
            · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨heq, Finset.mem_filter.mpr ⟨heG, h2⟩⟩)
        have hm1 : s(d1, f1) ∈ (missingEdges G).filter (fun e => f1 ∈ e) := Finset.mem_filter.mpr ⟨he1_sd.1, by simp⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le ((missingEdges G).filter (fun e => d1 ∈ e))
          (((missingEdges G).filter (fun e => f1 ∈ e)).erase s(d1, f1))
        have hd1 := hdeg_miss d1; have hf1 := hdeg_miss f1
        rw [Finset.card_erase_of_mem hm1] at h2; omega
      have hrem2 : 0 < (H \ H.filter (fun e => d1 ∈ e ∨ f1 ∈ e)).card := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]; omega
      rcases Finset.card_pos.mp hrem2 with ⟨e2, he2m⟩
      rw [Finset.mem_sdiff, Finset.mem_filter] at he2m
      have he2_sd := Finset.mem_sdiff.mp he2m.1
      rw [Finset.mem_filter] at he2_sd
      induction e2 using Sym2.ind with
      | _ d2 f2 =>
        have hdisj2 : ¬ (a ∈ s(d2, f2) ∨ b ∈ s(d2, f2) ∨ c ∈ s(d2, f2)) := fun h => he2_sd.2 ⟨he2_sd.1, h⟩
        have hdisj12 : ¬ (d1 ∈ s(d2, f2) ∨ f1 ∈ s(d2, f2)) := fun h => he2m.2 ⟨he2m.1, h⟩
        simp only [Sym2.mem_iff, not_or] at hdisj2 hdisj12
        have h13 := (save_p3_matching_U13 hM a b c hab hac hbc hsab hsac).2.1 d1 f1 d2 f2
          (mem_missingEdges.mp he1_sd.1).1 hdisj12.1.1 hdisj12.1.2 hdisj12.2.1 hdisj12.2.2
          (mem_missingEdges.mp he2_sd.1).1
          (Ne.symm hdisj1.1.1) (Ne.symm hdisj1.2.1.1) (Ne.symm hdisj1.2.2.1) (Ne.symm hdisj1.1.2) (Ne.symm hdisj1.2.1.2) (Ne.symm hdisj1.2.2.2)
          (Ne.symm hdisj2.1.1) (Ne.symm hdisj2.2.1.1) (Ne.symm hdisj2.2.2.1) (Ne.symm hdisj2.1.2) (Ne.symm hdisj2.2.1.2) (Ne.symm hdisj2.2.2.2)
          he1_sd.1 he2_sd.1
        omega
  · exact no_minimal_10_delta_ge7_m10 hM hbal hadd hch hdeg7 hm_le10 hm4 hm5 hm7 hm8 hm9 a ha2 h2neigh

private lemma no_minimal_10_delta_6_bip {k : ℕ} {G : SimpleGraph (Fin 10)} [DecidableRel G.Adj]
    (hM : MinimalHyp 10 G k) (hk7 : 7 ≤ k)
    {v x1 x2 x3 : Fin 10}
    (hX3 : ((Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v)).card = 3)
    (hX_eq : (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v) = {x1, x2, x3})
    (hx_m : ∀ x ∈ ({x1, x2, x3} : Finset (Fin 10)), x ≠ v ∧ ¬ G.Adj v x)
    (a1 b1 a2 b2 a3 b3 : Fin 10)
    (hAA : ({a1, b1, a2, b2, a3, b3} : Finset (Fin 10)) = G.neighborFinset v)
    (hx1_p : ¬ G.Adj x1 a1 ∧ ¬ G.Adj x1 b1)
    (hall_p : ∀ x ∈ (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v),
      (¬ G.Adj x a1 ∧ ¬ G.Adj x b1) ∨ (¬ G.Adj x a2 ∧ ¬ G.Adj x b2) ∨ (¬ G.Adj x a3 ∧ ¬ G.Adj x b3)) :
    False := by
  let A := G.neighborFinset v
  let X := (Finset.univ : Finset (Fin 10)) \ insert v A
  change X.card = 3 at hX3
  change X = {x1, x2, x3} at hX_eq
  change ({a1, b1, a2, b2, a3, b3} : Finset (Fin 10)) = A at hAA
  change ∀ x ∈ X, (¬ G.Adj x a1 ∧ ¬ G.Adj x b1) ∨ (¬ G.Adj x a2 ∧ ¬ G.Adj x b2) ∨ (¬ G.Adj x a3 ∧ ¬ G.Adj x b3) at hall_p
  let XR := X.filter (fun x => ¬ G.Adj x a1 ∧ ¬ G.Adj x b1)
  let XL := X \ XR
  let R : Finset (Fin 10) := {v, a1, b1} ∪ XR
  have hlo := bipartition_lower hM R
  -- Count internal edges of R (<= 3 + C(XR.card, 2)) and of R^c = {a2,b2,a3,b3} u XL (<= 6 + C(XL.card, 2) + 2*XL.card)!
  let E_R := (internalEdges G R).filter (fun e =>
    Sym2.lift ⟨fun u w => decide (u ∈ R ∧ w ∈ R), fun _ _ => by simp [and_comm]⟩ e)
  let E_L := (internalEdges G R).filter (fun e =>
    Sym2.lift ⟨fun u w => decide (u ∉ R ∧ w ∉ R), fun _ _ => by simp [and_comm]⟩ e)
  have hsplit : internalEdges G R ⊆ E_R ∪ E_L := by
    intro e he; induction e using Sym2.ind with
    | _ u w =>
      rw [mem_internalEdges] at he
      by_cases hu : u ∈ R
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem_internalEdges.mpr he,
          by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hu, he.2.mp hu⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_internalEdges.mpr he,
          by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hu, fun hw => hu (he.2.mpr hw)⟩⟩)
  -- Bound E_R: every edge in E_R is either in {s(v,a1), s(v,b1), s(a1,b1)} or inside XR!
  have hER_le : E_R.card ≤ 3 + XR.card * (XR.card - 1) / 2 := by
    let E_R_X := E_R.filter (fun e =>
      Sym2.lift ⟨fun u w => decide (u ∈ XR ∧ w ∈ XR), fun _ _ => by simp [and_comm]⟩ e)
    have hsub : E_R ⊆ {s(v, a1), s(v, b1), s(a1, b1)} ∪ E_R_X := by
      intro e he; induction e using Sym2.ind with
      | _ u w =>
        rw [Finset.mem_filter, mem_internalEdges] at he
        simp only [Sym2.lift_mk, decide_eq_true_eq] at he
        have hno_cross : ∀ x ∈ XR, ∀ z ∈ ({v, a1, b1} : Finset (Fin 10)), ¬ G.Adj x z := by
          intro x hx z hz
          rw [Finset.mem_filter] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact fun h => (hx_m x (hX_eq ▸ hx.1)).2 h.symm
          · exact hx.2.1
          · exact hx.2.2
        rcases Finset.mem_union.mp he.2.1 with hu3 | huX <;> rcases Finset.mem_union.mp he.2.2 with hw3 | hwX
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu3 hw3
          refine Finset.mem_union_left _ ?_
          rcases hu3 with rfl | rfl | rfl <;> rcases hw3 with rfl | rfl | rfl
          · exact absurd he.1.1 (G.loopless.irrefl _)
          · simp
          · simp
          · rw [Sym2.eq_swap]; simp
          · exact absurd he.1.1 (G.loopless.irrefl _)
          · simp
          · rw [Sym2.eq_swap]; simp
          · rw [Sym2.eq_swap]; simp
          · exact absurd he.1.1 (G.loopless.irrefl _)
        · exact absurd he.1.1.symm (hno_cross w hwX u hu3)
        · exact absurd he.1.1 (hno_cross u huX w hw3)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_internalEdges.mpr he.1,
            by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact he.2⟩,
            by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨huX, hwX⟩⟩)
    have hERX_le : E_R_X.card ≤ XR.card * (XR.card - 1) / 2 := by
      -- XR ⊆ X (card 3), check by XR.card in {0,1,2,3}!
      have hXR_le3 : XR.card ≤ 3 := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by omega)
      have hsub2 : E_R_X ⊆ (XR.powersetCard 2).image (fun s =>
          if h : ∃ p q, p ≠ q ∧ s = {p, q} then s(h.choose, h.choose_spec.choose) else s(v, v)) := by
        intro e he; induction e using Sym2.ind with
        | _ u w =>
          rw [Finset.mem_filter, Finset.mem_filter, mem_internalEdges] at he
          simp only [Sym2.lift_mk, decide_eq_true_eq] at he
          have huw : u ≠ w := G.ne_of_adj he.1.1.1
          refine Finset.mem_image.mpr ⟨{u, w}, Finset.mem_powersetCard.mpr ⟨by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exact he.2.1; exact he.2.2,
            by rw [Finset.card_insert_of_notMem (by simp [huw]), Finset.card_singleton]⟩, ?_⟩
          have hex : ∃ p q, p ≠ q ∧ ({u, w} : Finset (Fin 10)) = {p, q} := ⟨u, w, huw, rfl⟩
          rw [dif_pos hex]
          set p := hex.choose; set q := hex.choose_spec.choose
          have hsp : p ≠ q ∧ ({u, w} : Finset (Fin 10)) = {p, q} := hex.choose_spec.choose_spec
          have hp : p ∈ ({u, w} : Finset (Fin 10)) := by rw [hsp.2]; simp
          have hq : q ∈ ({u, w} : Finset (Fin 10)) := by rw [hsp.2]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          change s(p, q) = s(u, w)
          rcases hp with h1 | h1 <;> rcases hq with h2 | h2
          · exact absurd (h1.trans h2.symm) hsp.1
          · rw [h1, h2]
          · rw [h1, h2, Sym2.eq_swap]
          · exact absurd (h1.trans h2.symm) hsp.1
      calc E_R_X.card ≤ _ := Finset.card_le_card hsub2
        _ ≤ (XR.powersetCard 2).card := Finset.card_image_le
        _ = Nat.choose XR.card 2 := Finset.card_powersetCard 2 XR
        _ = XR.card * (XR.card - 1) / 2 := Nat.choose_two_right _
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le ({s(v, a1), s(v, b1), s(a1, b1)} : Finset (Sym2 (Fin 10))) E_R_X
    have h3c : ({s(v, a1), s(v, b1), s(a1, b1)} : Finset (Sym2 (Fin 10))).card ≤ 3 := by
      have := Finset.card_insert_le (s(v, a1)) {s(v, b1), s(a1, b1)}
      have := Finset.card_insert_le (s(v, b1)) {s(a1, b1)}
      simp only [Finset.card_singleton] at *; omega
    omega
  -- Bound E_L: vertices outside R are A4 = {a2, b2, a3, b3} and XL!
  let A4 : Finset (Fin 10) := {a2, b2, a3, b3}
  have hEL_le : E_L.card ≤ 6 + XL.card * (XL.card - 1) / 2 + 2 * XL.card := by
    let E_A4 := E_L.filter (fun e => Sym2.lift ⟨fun u w => decide (u ∈ A4 ∧ w ∈ A4), fun _ _ => by simp [and_comm]⟩ e)
    let E_XL := E_L.filter (fun e => Sym2.lift ⟨fun u w => decide (u ∈ XL ∧ w ∈ XL), fun _ _ => by simp [and_comm]⟩ e)
    let E_cr := E_L.filter (fun e => Sym2.lift ⟨fun u w => decide ((u ∈ XL ∧ w ∈ A4) ∨ (u ∈ A4 ∧ w ∈ XL)), fun _ _ => by simp [or_comm, and_comm]⟩ e)
    have hnotR_mem : ∀ u : Fin 10, u ∉ R → u ∈ A4 ∨ u ∈ XL := by
      intro u hu
      have hu_n3 : u ≠ v ∧ u ≠ a1 ∧ u ≠ b1 := by
        simp only [R, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        exact ⟨hu.1.1, hu.1.2.1, hu.1.2.2⟩
      have hu_nXR : u ∉ XR := fun h => hu (Finset.mem_union_right _ h)
      by_cases huA : u ∈ A
      · rw [← hAA] at huA; simp only [Finset.mem_insert, Finset.mem_singleton] at huA
        left; simp only [A4, Finset.mem_insert, Finset.mem_singleton]; grind
      · right; refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
          rw [Finset.mem_insert, not_or]; exact ⟨hu_n3.1, huA⟩⟩, hu_nXR⟩
    have hsubL : E_L ⊆ E_A4 ∪ E_XL ∪ E_cr := by
      intro e he; induction e using Sym2.ind with
      | _ u w =>
        rw [Finset.mem_filter] at he; simp only [Sym2.lift_mk, decide_eq_true_eq] at he
        rcases hnotR_mem u he.2.1 with huA | huX <;> rcases hnotR_mem w he.2.2 with hwA | hwX
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he.1, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact he.2⟩, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨huA, hwA⟩⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he.1, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact he.2⟩, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact Or.inr ⟨huA, hwX⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he.1, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact he.2⟩, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact Or.inl ⟨huX, hwA⟩⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he.1, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact he.2⟩, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨huX, hwX⟩⟩))
    have hEA4_le : E_A4.card ≤ 6 := by
      have hsub6 : E_A4 ⊆ {s(a2, b2), s(a2, a3), s(a2, b3), s(b2, a3), s(b2, b3), s(a3, b3)} := by
        intro e he; induction e using Sym2.ind with
        | _ u w =>
          rw [Finset.mem_filter, Finset.mem_filter, mem_internalEdges] at he
          simp only [Sym2.lift_mk, decide_eq_true_eq, A4, Finset.mem_insert, Finset.mem_singleton] at he ⊢
          rcases he.2.1 with rfl | rfl | rfl | rfl <;> rcases he.2.2 with rfl | rfl | rfl | rfl
          · exact absurd he.1.1.1 (G.loopless.irrefl _)
          · simp
          · simp
          · simp
          · rw [Sym2.eq_swap]; simp
          · exact absurd he.1.1.1 (G.loopless.irrefl _)
          · simp
          · simp
          · rw [Sym2.eq_swap]; simp
          · rw [Sym2.eq_swap]; simp
          · exact absurd he.1.1.1 (G.loopless.irrefl _)
          · simp
          · rw [Sym2.eq_swap]; simp
          · rw [Sym2.eq_swap]; simp
          · rw [Sym2.eq_swap]; simp
          · exact absurd he.1.1.1 (G.loopless.irrefl _)
      have hle := Finset.card_le_card hsub6
      have h6c : ({s(a2, b2), s(a2, a3), s(a2, b3), s(b2, a3), s(b2, b3), s(a3, b3)} : Finset (Sym2 (Fin 10))).card ≤ 6 := by
        have := Finset.card_insert_le (s(a2, b2)) {s(a2, a3), s(a2, b3), s(b2, a3), s(b2, b3), s(a3, b3)}
        have := Finset.card_insert_le (s(a2, a3)) {s(a2, b3), s(b2, a3), s(b2, b3), s(a3, b3)}
        have := Finset.card_insert_le (s(a2, b3)) {s(b2, a3), s(b2, b3), s(a3, b3)}
        have := Finset.card_insert_le (s(b2, a3)) {s(b2, b3), s(a3, b3)}
        have := Finset.card_insert_le (s(b2, b3)) {s(a3, b3)}
        simp only [Finset.card_singleton] at *; omega
      omega
    have hEXL_le : E_XL.card ≤ XL.card * (XL.card - 1) / 2 := by
      have hsub2 : E_XL ⊆ (XL.powersetCard 2).image (fun s =>
          if h : ∃ p q, p ≠ q ∧ s = {p, q} then s(h.choose, h.choose_spec.choose) else s(v, v)) := by
        intro e he; induction e using Sym2.ind with
        | _ u w =>
          rw [Finset.mem_filter, Finset.mem_filter, mem_internalEdges] at he
          simp only [Sym2.lift_mk, decide_eq_true_eq] at he
          have huw : u ≠ w := G.ne_of_adj he.1.1.1
          refine Finset.mem_image.mpr ⟨{u, w}, Finset.mem_powersetCard.mpr ⟨by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exact he.2.1; exact he.2.2,
            by rw [Finset.card_insert_of_notMem (by simp [huw]), Finset.card_singleton]⟩, ?_⟩
          have hex : ∃ p q, p ≠ q ∧ ({u, w} : Finset (Fin 10)) = {p, q} := ⟨u, w, huw, rfl⟩
          rw [dif_pos hex]
          set p := hex.choose; set q := hex.choose_spec.choose
          have hsp : p ≠ q ∧ ({u, w} : Finset (Fin 10)) = {p, q} := hex.choose_spec.choose_spec
          have hp : p ∈ ({u, w} : Finset (Fin 10)) := by rw [hsp.2]; simp
          have hq : q ∈ ({u, w} : Finset (Fin 10)) := by rw [hsp.2]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          change s(p, q) = s(u, w)
          rcases hp with h1 | h1 <;> rcases hq with h2 | h2
          · exact absurd (h1.trans h2.symm) hsp.1
          · rw [h1, h2]
          · rw [h1, h2, Sym2.eq_swap]
          · exact absurd (h1.trans h2.symm) hsp.1
      calc E_XL.card ≤ _ := Finset.card_le_card hsub2
        _ ≤ (XL.powersetCard 2).card := Finset.card_image_le
        _ = Nat.choose XL.card 2 := Finset.card_powersetCard 2 XL
        _ = XL.card * (XL.card - 1) / 2 := Nat.choose_two_right _
    have hEcr_le : E_cr.card ≤ 2 * XL.card := by
      have hsub_u : E_cr ⊆ XL.biUnion (fun x => E_cr.filter (fun e => x ∈ e)) := by
        intro e he; induction e using Sym2.ind with
        | _ u w =>
          rw [Finset.mem_filter] at he; simp only [Sym2.lift_mk, decide_eq_true_eq] at he
          rcases he.2 with ⟨huX, _⟩ | ⟨_, hwX⟩
          · exact Finset.mem_biUnion.mpr ⟨u, huX, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he.1, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact he.2⟩, by simp⟩⟩
          · exact Finset.mem_biUnion.mpr ⟨w, hwX, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he.1, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact he.2⟩, by simp⟩⟩
      have heach2 : ∀ x ∈ XL, (E_cr.filter (fun e => x ∈ e)).card ≤ 2 := by
        intro x hx
        have hxX : x ∈ X := (Finset.mem_sdiff.mp hx).1
        have hnot_p1 : ¬ (¬ G.Adj x a1 ∧ ¬ G.Adj x b1) := fun h =>
          (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxX, h⟩)
        have hp23 : (¬ G.Adj x a2 ∧ ¬ G.Adj x b2) ∨ (¬ G.Adj x a3 ∧ ¬ G.Adj x b3) := by
          rcases hall_p x hxX with h | h | h
          · exact absurd h hnot_p1
          · exact Or.inl h
          · exact Or.inr h
        rcases hp23 with ⟨hna2, hnb2⟩ | ⟨hna3, hnb3⟩
        · have hsub2 : E_cr.filter (fun e => x ∈ e) ⊆ {s(x, a3), s(x, b3)} := by
            intro e he; induction e using Sym2.ind with
            | _ u w =>
              rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, mem_internalEdges, Sym2.mem_iff] at he
              simp only [Sym2.lift_mk, decide_eq_true_eq] at he
              rcases he.2 with rfl | rfl
              · have hw4 : w ∈ A4 := by
                  rcases he.1.2 with ⟨_, h⟩ | ⟨h, _⟩; exact h
                  have : x ∈ A := hAA ▸ by simp only [A4, Finset.mem_insert, Finset.mem_singleton] at h ⊢; grind
                  exact absurd (Finset.mem_insert_of_mem this) (Finset.mem_sdiff.mp hxX).2
                simp only [A4, Finset.mem_insert, Finset.mem_singleton] at hw4
                rcases hw4 with rfl | rfl | rfl | rfl
                · exact absurd he.1.1.1.1 hna2
                · exact absurd he.1.1.1.1 hnb2
                · simp
                · simp
              · have hu4 : u ∈ A4 := by
                  rcases he.1.2 with ⟨_, h⟩ | ⟨h, _⟩
                  · have : x ∈ A := hAA ▸ by simp only [A4, Finset.mem_insert, Finset.mem_singleton] at h ⊢; grind
                    exact absurd (Finset.mem_insert_of_mem this) (Finset.mem_sdiff.mp hxX).2
                  · exact h
                simp only [A4, Finset.mem_insert, Finset.mem_singleton] at hu4
                rcases hu4 with rfl | rfl | rfl | rfl
                · exact absurd he.1.1.1.1.symm hna2
                · exact absurd he.1.1.1.1.symm hnb2
                · rw [Sym2.eq_swap]; simp
                · rw [Sym2.eq_swap]; simp
          have hle := Finset.card_le_card hsub2
          have h2c : ({s(x, a3), s(x, b3)} : Finset (Sym2 (Fin 10))).card ≤ 2 := by
            have := Finset.card_insert_le (s(x, a3)) {s(x, b3)}; simp only [Finset.card_singleton] at *; omega
          omega
        · have hsub2 : E_cr.filter (fun e => x ∈ e) ⊆ {s(x, a2), s(x, b2)} := by
            intro e he; induction e using Sym2.ind with
            | _ u w =>
              rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, mem_internalEdges, Sym2.mem_iff] at he
              simp only [Sym2.lift_mk, decide_eq_true_eq] at he
              rcases he.2 with rfl | rfl
              · have hw4 : w ∈ A4 := by
                  rcases he.1.2 with ⟨_, h⟩ | ⟨h, _⟩; exact h
                  have : x ∈ A := hAA ▸ by simp only [A4, Finset.mem_insert, Finset.mem_singleton] at h ⊢; grind
                  exact absurd (Finset.mem_insert_of_mem this) (Finset.mem_sdiff.mp hxX).2
                simp only [A4, Finset.mem_insert, Finset.mem_singleton] at hw4
                rcases hw4 with rfl | rfl | rfl | rfl
                · simp
                · simp
                · exact absurd he.1.1.1.1 hna3
                · exact absurd he.1.1.1.1 hnb3
              · have hu4 : u ∈ A4 := by
                  rcases he.1.2 with ⟨_, h⟩ | ⟨h, _⟩
                  · have : x ∈ A := hAA ▸ by simp only [A4, Finset.mem_insert, Finset.mem_singleton] at h ⊢; grind
                    exact absurd (Finset.mem_insert_of_mem this) (Finset.mem_sdiff.mp hxX).2
                  · exact h
                simp only [A4, Finset.mem_insert, Finset.mem_singleton] at hu4
                rcases hu4 with rfl | rfl | rfl | rfl
                · rw [Sym2.eq_swap]; simp
                · rw [Sym2.eq_swap]; simp
                · exact absurd he.1.1.1.1.symm hna3
                · exact absurd he.1.1.1.1.symm hnb3
          have hle := Finset.card_le_card hsub2
          have h2c : ({s(x, a2), s(x, b2)} : Finset (Sym2 (Fin 10))).card ≤ 2 := by
            have := Finset.card_insert_le (s(x, a2)) {s(x, b2)}; simp only [Finset.card_singleton] at *; omega
          omega
      calc E_cr.card ≤ (XL.biUnion (fun x => E_cr.filter (fun e => x ∈ e))).card := Finset.card_le_card hsub_u
        _ ≤ ∑ x ∈ XL, (E_cr.filter (fun e => x ∈ e)).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ XL, 2 := Finset.sum_le_sum heach2
        _ = 2 * XL.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h1 := Finset.card_le_card hsubL
    have h2 := Finset.card_union_le (E_A4 ∪ E_XL) E_cr
    have h3 := Finset.card_union_le E_A4 E_XL
    omega
  have hXR_ge1 : 1 ≤ XR.card :=
    Finset.card_pos.mpr ⟨x1, Finset.mem_filter.mpr ⟨hX_eq ▸ by simp, hx1_p⟩⟩
  have hXR_XL : XR.card + XL.card = 3 := by
    have hsd : XL.card = X.card - XR.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have hle : XR.card ≤ X.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have h1 := Finset.card_le_card hsplit
  have h2 := Finset.card_union_le E_R E_L
  have hbound14 : (3 + XR.card * (XR.card - 1) / 2) + (6 + XL.card * (XL.card - 1) / 2 + 2 * XL.card) ≤ 14 := by
    have ht : XR.card = 1 ∨ XR.card = 2 ∨ XR.card = 3 := by omega
    rcases ht with h | h | h
    · have hl : XL.card = 2 := by omega
      simp [h, hl]
    · have hl : XL.card = 1 := by omega
      simp [h, hl]
    · have hl : XL.card = 0 := by omega
      simp [h, hl]
  omega


private lemma no_minimal_10_delta_6_kill_split {k : ℕ} {G : SimpleGraph (Fin 10)} [DecidableRel G.Adj]
    (hM : MinimalHyp 10 G k) (hk7 : k ≤ 7)
    (v p1 q1 p2 q2 p3 q3 : Fin 10)
    (hMA_3 : ∀ a b : Fin 10, G.Adj v a → G.Adj v b → a ≠ b → ¬ G.Adj a b →
      s(a, b) = s(p1, q1) ∨ s(a, b) = s(p2, q2) ∨ s(a, b) = s(p3, q3))
    (hMX0 : ((missingEdges G).filter (fun e =>
      Sym2.lift ⟨fun a b => decide (a ∈ (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v) ∧
        b ∈ (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v)),
        fun _ _ => by simp [and_comm]⟩ e)).card = 0)
    (hb6 : ((missingEdges G).filter (fun e =>
      Sym2.lift ⟨fun a b => decide ((a ∈ (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v) ∧ b ∈ G.neighborFinset v) ∨
        (a ∈ G.neighborFinset v ∧ b ∈ (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v))),
        fun _ _ => by simp [or_comm, and_comm]⟩ e)).card = 6)
    (y1 y2 y3 a1 b1 a2 b2 a3 b3 : Fin 10)
    (hYX : ({y1, y2, y3} : Finset (Fin 10)) = (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v))
    (hAA : ({a1, b1, a2, b2, a3, b3} : Finset (Fin 10)) = G.neighborFinset v)
    (hPeq : ({s(a1, b1), s(a2, b2), s(a3, b3)} : Finset (Sym2 (Fin 10))) = {s(p1, q1), s(p2, q2), s(p3, q3)})
    (hy12 : y1 ≠ y2) (hy13 : y1 ≠ y3) (hy23 : y2 ≠ y3)
    (h1 : a1 ≠ b1) (h2 : a1 ≠ a2) (h3 : a1 ≠ b2) (h4 : a1 ≠ a3) (h5 : a1 ≠ b3)
    (h6 : b1 ≠ a2) (h7 : b1 ≠ b2) (h8 : b1 ≠ a3) (h9 : b1 ≠ b3)
    (h10 : a2 ≠ b2) (h11 : a2 ≠ a3) (h12 : a2 ≠ b3) (h13 : b2 ≠ a3) (h14 : b2 ≠ b3) (h15 : a3 ≠ b3)
    (hnya1 : ¬ G.Adj y1 a1) (hnyb2 : ¬ G.Adj y1 b2) : False := by
  let A := G.neighborFinset v
  let X := (Finset.univ : Finset (Fin 10)) \ insert v A
  let MX := (missingEdges G).filter (fun e =>
    Sym2.lift ⟨fun a b => decide (a ∈ X ∧ b ∈ X), fun _ _ => by simp [and_comm]⟩ e)
  let MXA := (missingEdges G).filter (fun e =>
    Sym2.lift ⟨fun a b => decide ((a ∈ X ∧ b ∈ A) ∨ (a ∈ A ∧ b ∈ X)),
      fun _ _ => by simp [or_comm, and_comm]⟩ e)
  have hdisj_v : ∀ z ∈ A, z ≠ v := fun z hz => (G.ne_of_adj ((G.mem_neighborFinset v z).mp hz)).symm
  have hdisj_y : ∀ y ∈ X, y ≠ v ∧ ∀ z ∈ A, y ≠ z := fun y hy =>
    ⟨(Finset.mem_sdiff.mp hy).2 |> fun h => fun hv => h (hv ▸ Finset.mem_insert_self _ _),
     fun z hz hyz => (Finset.mem_sdiff.mp hy).2 (Finset.mem_insert_of_mem (hyz ▸ hz))⟩
  have hMX_c : MX.card = 0 := hMX0
  have hMXA_c : MXA.card = 6 := hb6
  have hy1X : y1 ∈ X := by change y1 ∈ Finset.univ \ insert v (G.neighborFinset v); rw [← hYX]; simp
  have hy2X : y2 ∈ X := by change y2 ∈ Finset.univ \ insert v (G.neighborFinset v); rw [← hYX]; simp
  have hy3X : y3 ∈ X := by change y3 ∈ Finset.univ \ insert v (G.neighborFinset v); rw [← hYX]; simp
  have ha1A : a1 ∈ A := by change a1 ∈ G.neighborFinset v; rw [← hAA]; simp
  have hb1A : b1 ∈ A := by change b1 ∈ G.neighborFinset v; rw [← hAA]; simp
  have ha2A : a2 ∈ A := by change a2 ∈ G.neighborFinset v; rw [← hAA]; simp
  have hb2A : b2 ∈ A := by change b2 ∈ G.neighborFinset v; rw [← hAA]; simp
  have ha3A : a3 ∈ A := by change a3 ∈ G.neighborFinset v; rw [← hAA]; simp
  have hb3A : b3 ∈ A := by change b3 ∈ G.neighborFinset v; rw [← hAA]; simp
  have hnd : ([v, y1, y2, y3, a1, b1, a2, b2, a3, b3] : List (Fin 10)).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨(hdisj_y y1 hy1X).1.symm, (hdisj_y y2 hy2X).1.symm, (hdisj_y y3 hy3X).1.symm,
        (hdisj_v a1 ha1A).symm, (hdisj_v b1 hb1A).symm, (hdisj_v a2 ha2A).symm,
        (hdisj_v b2 hb2A).symm, (hdisj_v a3 ha3A).symm, (hdisj_v b3 hb3A).symm⟩,
      ⟨hy12, hy13, (hdisj_y y1 hy1X).2 _ ha1A, (hdisj_y y1 hy1X).2 _ hb1A, (hdisj_y y1 hy1X).2 _ ha2A,
        (hdisj_y y1 hy1X).2 _ hb2A, (hdisj_y y1 hy1X).2 _ ha3A, (hdisj_y y1 hy1X).2 _ hb3A⟩,
      ⟨hy23, (hdisj_y y2 hy2X).2 _ ha1A, (hdisj_y y2 hy2X).2 _ hb1A, (hdisj_y y2 hy2X).2 _ ha2A,
        (hdisj_y y2 hy2X).2 _ hb2A, (hdisj_y y2 hy2X).2 _ ha3A, (hdisj_y y2 hy2X).2 _ hb3A⟩,
      ⟨(hdisj_y y3 hy3X).2 _ ha1A, (hdisj_y y3 hy3X).2 _ hb1A, (hdisj_y y3 hy3X).2 _ ha2A,
        (hdisj_y y3 hy3X).2 _ hb2A, (hdisj_y y3 hy3X).2 _ ha3A, (hdisj_y y3 hy3X).2 _ hb3A⟩,
      ⟨h1, h2, h3, h4, h5⟩, ⟨h6, h7, h8, h9⟩, ⟨h10, h11, h12⟩, ⟨h13, h14⟩, h15⟩
  rcases exists_perm_from_nodup [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [v, y1, y2, y3, a1, b1, a2, b2, a3, b3]
    rfl (by decide) hnd with ⟨σ, hσ⟩
  have hs0 : σ 0 = v := hσ 0 (by decide)
  have hs1 : σ 1 = y1 := hσ 1 (by decide)
  have hs2 : σ 2 = y2 := hσ 2 (by decide)
  have hs3 : σ 3 = y3 := hσ 3 (by decide)
  have hs4 : σ 4 = a1 := hσ 4 (by decide)
  have hs5 : σ 5 = b1 := hσ 5 (by decide)
  have hs6 : σ 6 = a2 := hσ 6 (by decide)
  have hs7 : σ 7 = b2 := hσ 7 (by decide)
  have hs8 : σ 8 = a3 := hσ 8 (by decide)
  have hs9 : σ 9 = b3 := hσ 9 (by decide)
  have hp := packing_from_perm_avoid hM P13_no147 valid_P13_no147 U13_no147 unused_U13_no147 σ
  have hlen12 : P13_no147.length = 12 := by decide
  have hsub : (missingEdges G).image (Sym2.map σ.symm) \ (U13_no147.map (fun e => s(e.1, e.2))).toFinset ⊆
      (MXA \ {s(y1, a1), s(y1, b2)}).image (Sym2.map σ.symm) := by
    intro e he; rw [Finset.mem_sdiff] at he
    rcases Finset.mem_image.mp he.1 with ⟨e', he', rfl⟩
    by_cases hMXA : e' ∈ MXA
    · refine Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hMXA, ?_⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => he.2 (by rw [h, ← hs1, ← hs4]; simp [U13_no147]),
        fun h => he.2 (by rw [h, ← hs1, ← hs7]; simp [U13_no147])⟩
    · exfalso; apply he.2
      induction e' using Sym2.ind with
      | _ u w =>
        have huw := mem_missingEdges.mp he'
        have hnot_XA : ¬ ((u ∈ X ∧ w ∈ A) ∨ (u ∈ A ∧ w ∈ X)) := fun h =>
          hMXA (Finset.mem_filter.mpr ⟨he', by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact h⟩)
        have hnot_XX : ¬ (u ∈ X ∧ w ∈ X) := fun h => by
          have hmX : s(u, w) ∈ MX := Finset.mem_filter.mpr ⟨he', by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact h⟩
          have := Finset.card_pos.mpr ⟨s(u, w), hmX⟩
          omega
        by_cases huv : u = v
        · subst huv
          have hwX : w ∈ Finset.univ \ insert u (G.neighborFinset u) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
            rw [Finset.mem_insert, not_or]; exact ⟨huw.1.symm, fun h => huw.2 ((G.mem_neighborFinset u w).mp h)⟩⟩
          rw [← hYX] at hwX; simp only [Finset.mem_insert, Finset.mem_singleton] at hwX
          rcases hwX with rfl | rfl | rfl
          · rw [← hs0, ← hs1]; simp [U13_no147]
          · rw [← hs0, ← hs2]; simp [U13_no147]
          · rw [← hs0, ← hs3]; simp [U13_no147]
        by_cases hwv : w = v
        · subst hwv
          have huX : u ∈ Finset.univ \ insert w (G.neighborFinset w) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
            rw [Finset.mem_insert, not_or]; exact ⟨huw.1, fun h => huw.2 ((G.mem_neighborFinset w u).mp h).symm⟩⟩
          rw [← hYX] at huX; simp only [Finset.mem_insert, Finset.mem_singleton] at huX
          rcases huX with rfl | rfl | rfl
          · rw [Sym2.eq_swap, ← hs0, ← hs1]; simp [U13_no147]
          · rw [Sym2.eq_swap, ← hs0, ← hs2]; simp [U13_no147]
          · rw [Sym2.eq_swap, ← hs0, ← hs3]; simp [U13_no147]
        have hu_or : u ∈ A ∨ u ∈ X := by
          by_cases h : u ∈ A; exact Or.inl h
          exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [Finset.mem_insert, not_or]; exact ⟨huv, h⟩⟩)
        have hw_or : w ∈ A ∨ w ∈ X := by
          by_cases h : w ∈ A; exact Or.inl h
          exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [Finset.mem_insert, not_or]; exact ⟨hwv, h⟩⟩)
        rcases hu_or with huA | huX <;> rcases hw_or with hwA | hwX
        · have h3 := hMA_3 u w ((G.mem_neighborFinset v u).mp huA) ((G.mem_neighborFinset v w).mp hwA) huw.1 huw.2
          have hm3 : s(u, w) ∈ ({s(a1, b1), s(a2, b2), s(a3, b3)} : Finset (Sym2 (Fin 10))) := by
            rw [hPeq]; simp only [Finset.mem_insert, Finset.mem_singleton]; exact h3
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm3
          rcases hm3 with h | h | h
          · rw [h, ← hs4, ← hs5]; simp [U13_no147]
          · rw [h, ← hs6, ← hs7]; simp [U13_no147]
          · rw [h, ← hs8, ← hs9]; simp [U13_no147]
        · exact absurd (Or.inr ⟨huA, hwX⟩) hnot_XA
        · exact absurd (Or.inl ⟨huX, hwA⟩) hnot_XA
        · exact absurd ⟨huX, hwX⟩ hnot_XX
  have h2sub : ({s(y1, a1), s(y1, b2)} : Finset (Sym2 (Fin 10))) ⊆ MXA := by
    have hne1 : y1 ≠ a1 := (hdisj_y y1 hy1X).2 _ ha1A
    have hne2 : y1 ≠ b2 := (hdisj_y y1 hy1X).2 _ hb2A
    intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨hne1, hnya1⟩,
        by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact Or.inl ⟨hy1X, ha1A⟩⟩
    · exact Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨hne2, hnyb2⟩,
        by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact Or.inl ⟨hy1X, hb2A⟩⟩
  have h2c : ({s(y1, a1), s(y1, b2)} : Finset (Sym2 (Fin 10))).card = 2 := by
    rw [Finset.card_insert_of_notMem (by rw [Finset.mem_singleton, Sym2.eq_iff]; grind), Finset.card_singleton]
  have hle := Finset.card_le_card hsub
  rw [card_image_sym2_perm, Finset.card_sdiff_of_subset h2sub, h2c] at hle
  omega

private lemma no_minimal_10_delta_6_hall_pairs {k : ℕ} {G : SimpleGraph (Fin 10)} [DecidableRel G.Adj]
    (hM : MinimalHyp 10 G k) (hk7 : k ≤ 7)
    (v p1 q1 p2 q2 p3 q3 : Fin 10)
    (hpq1 : p1 ≠ q1) (hp12 : p1 ≠ p2) (hp1q2 : p1 ≠ q2) (hp13 : p1 ≠ p3) (hp1q3 : p1 ≠ q3)
    (hq1p2 : q1 ≠ p2) (hq1q2 : q1 ≠ q2) (hq1p3 : q1 ≠ p3) (hq1q3 : q1 ≠ q3)
    (hpq2 : p2 ≠ q2) (hp23 : p2 ≠ p3) (hp2q3 : p2 ≠ q3)
    (hq2p3 : q2 ≠ p3) (hq2q3 : q2 ≠ q3) (hpq3 : p3 ≠ q3)
    (hAeq : G.neighborFinset v = {p1, q1, p2, q2, p3, q3})
    (hMA_3 : ∀ a b : Fin 10, G.Adj v a → G.Adj v b → a ≠ b → ¬ G.Adj a b →
      s(a, b) = s(p1, q1) ∨ s(a, b) = s(p2, q2) ∨ s(a, b) = s(p3, q3))
    (hX3 : ((Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v)).card = 3)
    (hMX0 : ((missingEdges G).filter (fun e =>
      Sym2.lift ⟨fun a b => decide (a ∈ (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v) ∧
        b ∈ (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v)),
        fun _ _ => by simp [and_comm]⟩ e)).card = 0)
    (hb6 : ((missingEdges G).filter (fun e =>
      Sym2.lift ⟨fun a b => decide ((a ∈ (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v) ∧ b ∈ G.neighborFinset v) ∨
        (a ∈ G.neighborFinset v ∧ b ∈ (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v))),
        fun _ _ => by simp [or_comm, and_comm]⟩ e)).card = 6)
    (hdeg_MXA_2 : ∀ x ∈ (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v),
      (((missingEdges G).filter (fun e =>
        Sym2.lift ⟨fun a b => decide ((a ∈ (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v) ∧ b ∈ G.neighborFinset v) ∨
          (a ∈ G.neighborFinset v ∧ b ∈ (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v))),
          fun _ _ => by simp [or_comm, and_comm]⟩ e)).filter (fun e => x ∈ e)).card = 2) :
    ∀ x ∈ (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v),
      (¬ G.Adj x p1 ∧ ¬ G.Adj x q1) ∨ (¬ G.Adj x p2 ∧ ¬ G.Adj x q2) ∨ (¬ G.Adj x p3 ∧ ¬ G.Adj x q3) := by
  intro x hx
  let A := G.neighborFinset v
  let X := (Finset.univ : Finset (Fin 10)) \ insert v A
  let MXA := (missingEdges G).filter (fun e =>
    Sym2.lift ⟨fun a b => decide ((a ∈ X ∧ b ∈ A) ∨ (a ∈ A ∧ b ∈ X)),
      fun _ _ => by simp [or_comm, and_comm]⟩ e)
  have hx2 : (MXA.filter (fun e => x ∈ e)).card = 2 := hdeg_MXA_2 x hx
  rcases Finset.card_eq_two.mp hx2 with ⟨e1, e2, h12, heq⟩
  have he1 : e1 ∈ MXA.filter (fun e => x ∈ e) := heq ▸ by simp
  have he2 : e2 ∈ MXA.filter (fun e => x ∈ e) := heq ▸ by simp
  have hex_a : ∀ e, e ∈ MXA.filter (fun e => x ∈ e) → ∃ a ∈ A, ¬ G.Adj x a ∧ e = s(x, a) := by
    intro e he; induction e using Sym2.ind with
    | _ u w =>
      rw [Finset.mem_filter, Finset.mem_filter, mem_missingEdges, Sym2.mem_iff] at he
      simp only [Sym2.lift_mk, decide_eq_true_eq] at he
      rcases he.2 with rfl | rfl
      · have hwA : w ∈ A := by
          rcases he.1.2 with ⟨_, h⟩ | ⟨h, _⟩; exact h
          exact absurd (Finset.mem_insert_of_mem h) (Finset.mem_sdiff.mp hx).2
        exact ⟨w, hwA, he.1.1.2, rfl⟩
      · have huA : u ∈ A := by
          rcases he.1.2 with ⟨_, h⟩ | ⟨h, _⟩
          · exact absurd (Finset.mem_insert_of_mem h) (Finset.mem_sdiff.mp hx).2
          · exact h
        exact ⟨u, huA, fun h => he.1.1.2 h.symm, Sym2.eq_swap⟩
  rcases hex_a e1 he1 with ⟨u1, hu1A, hnx1, rfl⟩
  rcases hex_a e2 he2 with ⟨u2, hu2A, hnx2, rfl⟩
  have hu12 : u1 ≠ u2 := fun h => h12 (by rw [h])
  have hrest2 : (X.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx]; exact Nat.sub_eq_of_eq_add hX3
  rcases Finset.card_eq_two.mp hrest2 with ⟨y2, y3, hy23, hy23_eq⟩
  have hy2m : y2 ∈ X.erase x := hy23_eq ▸ by simp
  have hy3m : y3 ∈ X.erase x := hy23_eq ▸ by simp
  rw [Finset.mem_erase] at hy2m hy3m
  have hYX : ({x, y2, y3} : Finset (Fin 10)) = (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v) := by
    ext z; constructor
    · intro hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl; exact hx; exact hy2m.2; exact hy3m.2
    · intro hz; by_cases hzx : z = x; simp [hzx]
      have : z ∈ X.erase x := Finset.mem_erase.mpr ⟨hzx, hz⟩
      rw [hy23_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; grind
  have hkill_split := no_minimal_10_delta_6_kill_split hM hk7 v p1 q1 p2 q2 p3 q3 hMA_3 hMX0 hb6
  have hkill_2pairs : ∀ (c1 d1 c2 d2 c3 d3 : Fin 10),
      ({s(c1, d1), s(c2, d2), s(c3, d3)} : Finset (Sym2 (Fin 10))) = {s(p1, q1), s(p2, q2), s(p3, q3)} →
      ({c1, d1, c2, d2, c3, d3} : Finset (Fin 10)) = G.neighborFinset v →
      c1 ≠ d1 → c1 ≠ c2 → c1 ≠ d2 → c1 ≠ c3 → c1 ≠ d3 →
      d1 ≠ c2 → d1 ≠ d2 → d1 ≠ c3 → d1 ≠ d3 →
      c2 ≠ d2 → c2 ≠ c3 → c2 ≠ d3 → d2 ≠ c3 → d2 ≠ d3 → c3 ≠ d3 →
      (¬ G.Adj x c1 ∨ ¬ G.Adj x d1) → (¬ G.Adj x c2 ∨ ¬ G.Adj x d2) → False := by
    intro c1 d1 c2 d2 c3 d3 hP hAA h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 hc1 hc2
    rcases hc1 with hc1 | hd1 <;> rcases hc2 with hc2 | hd2
    · exact hkill_split x y2 y3 c1 d1 d2 c2 c3 d3 hYX
        (by rw [← hAA]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp))
        (by rw [Sym2.eq_swap (a := d2) (b := c2)]; exact hP)
        hy2m.1.symm hy3m.1.symm hy23 h1 h3 h2 h4 h5 h7 h6 h8 h9 h10.symm h13 h14 h11 h12 h15 hc1 hc2
    · exact hkill_split x y2 y3 c1 d1 c2 d2 c3 d3 hYX hAA hP
        hy2m.1.symm hy3m.1.symm hy23 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 hc1 hd2
    · exact hkill_split x y2 y3 d1 c1 d2 c2 c3 d3 hYX
        (by rw [← hAA]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp))
        (by rw [Sym2.eq_swap (a := d1) (b := c1), Sym2.eq_swap (a := d2) (b := c2)]; exact hP)
        hy2m.1.symm hy3m.1.symm hy23 h1.symm h7 h6 h8 h9 h3 h2 h4 h5 h10.symm h13 h14 h11 h12 h15 hd1 hc2
    · exact hkill_split x y2 y3 d1 c1 c2 d2 c3 d3 hYX
        (by rw [← hAA]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp))
        (by rw [Sym2.eq_swap (a := d1) (b := c1)]; exact hP)
        hy2m.1.symm hy3m.1.symm hy23 h1.symm h6 h7 h8 h9 h2 h3 h4 h5 h10 h11 h12 h13 h14 h15 hd1 hd2
  have hP132 : ({s(p1, q1), s(p3, q3), s(p2, q2)} : Finset (Sym2 (Fin 10))) = {s(p1, q1), s(p2, q2), s(p3, q3)} := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
  have hA132 : ({p1, q1, p3, q3, p2, q2} : Finset (Fin 10)) = G.neighborFinset v := by
    rw [hAeq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
  have hP231 : ({s(p2, q2), s(p3, q3), s(p1, q1)} : Finset (Sym2 (Fin 10))) = {s(p1, q1), s(p2, q2), s(p3, q3)} := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
  have hA231 : ({p2, q2, p3, q3, p1, q1} : Finset (Fin 10)) = G.neighborFinset v := by
    rw [hAeq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
  have h12_k : (¬ G.Adj x p1 ∨ ¬ G.Adj x q1) → (¬ G.Adj x p2 ∨ ¬ G.Adj x q2) → False :=
    hkill_2pairs p1 q1 p2 q2 p3 q3 rfl hAeq.symm hpq1 hp12 hp1q2 hp13 hp1q3 hq1p2 hq1q2 hq1p3 hq1q3 hpq2 hp23 hp2q3 hq2p3 hq2q3 hpq3
  have h13_k : (¬ G.Adj x p1 ∨ ¬ G.Adj x q1) → (¬ G.Adj x p3 ∨ ¬ G.Adj x q3) → False :=
    hkill_2pairs p1 q1 p3 q3 p2 q2 hP132 hA132 hpq1 hp13 hp1q3 hp12 hp1q2 hq1p3 hq1q3 hq1p2 hq1q2 hpq3 hp23.symm hq2p3.symm hp2q3.symm hq2q3.symm hpq2
  have h23_k : (¬ G.Adj x p2 ∨ ¬ G.Adj x q2) → (¬ G.Adj x p3 ∨ ¬ G.Adj x q3) → False :=
    hkill_2pairs p2 q2 p3 q3 p1 q1 hP231 hA231 hpq2 hp23 hp2q3 hp12.symm hq1p2.symm hq2p3 hq2q3 hp1q2.symm hq1q2.symm hpq3 hp13.symm hq1p3.symm hp1q3.symm hq1q3.symm hpq1
  have hmem_pair : ∀ u ∈ A, ¬ G.Adj x u →
      ((u = p1 ∨ u = q1) ∧ (¬ G.Adj x p1 ∨ ¬ G.Adj x q1)) ∨
      ((u = p2 ∨ u = q2) ∧ (¬ G.Adj x p2 ∨ ¬ G.Adj x q2)) ∨
      ((u = p3 ∨ u = q3) ∧ (¬ G.Adj x p3 ∨ ¬ G.Adj x q3)) := by
    intro u hu hnu
    change u ∈ G.neighborFinset v at hu; rw [hAeq] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨Or.inl rfl, Or.inl hnu⟩
    · exact Or.inl ⟨Or.inr rfl, Or.inr hnu⟩
    · exact Or.inr (Or.inl ⟨Or.inl rfl, Or.inl hnu⟩)
    · exact Or.inr (Or.inl ⟨Or.inr rfl, Or.inr hnu⟩)
    · exact Or.inr (Or.inr ⟨Or.inl rfl, Or.inl hnu⟩)
    · exact Or.inr (Or.inr ⟨Or.inr rfl, Or.inr hnu⟩)
  rcases hmem_pair u1 hu1A hnx1 with ⟨h1, hm1⟩ | ⟨h1, hm1⟩ | ⟨h1, hm1⟩ <;>
  rcases hmem_pair u2 hu2A hnx2 with ⟨h2, hm2⟩ | ⟨h2, hm2⟩ | ⟨h2, hm2⟩
  · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact absurd rfl hu12
    · exact Or.inl ⟨hnx1, hnx2⟩
    · exact Or.inl ⟨hnx2, hnx1⟩
    · exact absurd rfl hu12
  · exact False.elim (h12_k hm1 hm2)
  · exact False.elim (h13_k hm1 hm2)
  · exact False.elim (h12_k hm2 hm1)
  · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact absurd rfl hu12
    · exact Or.inr (Or.inl ⟨hnx1, hnx2⟩)
    · exact Or.inr (Or.inl ⟨hnx2, hnx1⟩)
    · exact absurd rfl hu12
  · exact False.elim (h23_k hm1 hm2)
  · exact False.elim (h13_k hm2 hm1)
  · exact False.elim (h23_k hm2 hm1)
  · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact absurd rfl hu12
    · exact Or.inr (Or.inr ⟨hnx1, hnx2⟩)
    · exact Or.inr (Or.inr ⟨hnx2, hnx1⟩)
    · exact absurd rfl hu12

private lemma no_minimal_10_delta_6 {k : ℕ} {G : SimpleGraph (Fin 10)} [DecidableRel G.Adj]
    (hM : MinimalHyp 10 G k)
    (hbal : 252 * (2 * k + 1) ≤ 112 * G.edgeFinset.card)
    (hadd : G.edgeFinset.card + (missingEdges G).card = Nat.choose 10 2)
    (hch : Nat.choose 10 2 = 45)
    (hdeg6_all : ∀ u : Fin 10, 6 ≤ G.degree u)
    (v : Fin 10) (hdeg6 : G.degree v = 6) : False := by
  rcases deg6_missing_matching hM hdeg6 with ⟨p1, q1, p2, q2, p3, q3,
    hpq1, hp12, hp1q2, hp13, hp1q3, hq1p2, hq1q2, hq1p3, hq1q3,
    hpq2, hp23, hp2q3, hq2p3, hq2q3, hpq3, hAeq, hMA_3⟩
  let A := G.neighborFinset v
  have hA6 : A.card = 6 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg6]
  have hNv7 : (insert v A).card = 7 := by rw [Finset.card_insert_of_notMem (by simp [A]), hA6]
  let X := (Finset.univ : Finset (Fin 10)) \ insert v A
  have hX3 : X.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hNv7]
  rcases Finset.card_eq_three.mp hX3 with ⟨x1, x2, x3, hx12, hx13, hx23, hX_eq⟩
  have hA_in : ∀ a ∈ ({p1, q1, p2, q2, p3, q3} : Finset (Fin 10)), a ∈ A := fun a ha => by change a ∈ G.neighborFinset v; rw [hAeq]; exact ha
  have hdisj_all : ∀ a ∈ ({p1, q1, p2, q2, p3, q3} : Finset (Fin 10)),
      a ≠ v ∧ a ≠ x1 ∧ a ≠ x2 ∧ a ≠ x3 := by
    intro a ha
    have haA := hA_in a ha
    have hnotX : a ∉ X := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem haA)
    rw [hX_eq] at hnotX; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnotX
    exact ⟨(G.ne_of_adj ((G.mem_neighborFinset v a).mp haA)).symm, hnotX.1, hnotX.2.1, hnotX.2.2⟩
  have hx_m : ∀ x ∈ ({x1, x2, x3} : Finset (Fin 10)), x ≠ v ∧ ¬ G.Adj v x := by
    intro x hx; have hxX : x ∈ X := hX_eq ▸ hx
    rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hxX
    exact ⟨hxX.2.1, fun h => hxX.2.2 ((G.mem_neighborFinset v x).mpr h)⟩
  let MA := (missingEdges G).filter (fun e =>
    Sym2.lift ⟨fun a b => decide (a ∈ A ∧ b ∈ A), fun _ _ => by simp [and_comm]⟩ e)
  let MX := (missingEdges G).filter (fun e =>
    Sym2.lift ⟨fun a b => decide (a ∈ X ∧ b ∈ X), fun _ _ => by simp [and_comm]⟩ e)
  let MXA := (missingEdges G).filter (fun e =>
    Sym2.lift ⟨fun a b => decide ((a ∈ X ∧ b ∈ A) ∨ (a ∈ A ∧ b ∈ X)),
      fun _ _ => by simp [or_comm, and_comm]⟩ e)
  have hM0_sub : ({s(v, x1), s(v, x2), s(v, x3)} : Finset (Sym2 (Fin 10))) ⊆ missingEdges G := by
    intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact mem_missingEdges.mpr ⟨(hx_m x1 (by simp)).1.symm, (hx_m x1 (by simp)).2⟩
    · exact mem_missingEdges.mpr ⟨(hx_m x2 (by simp)).1.symm, (hx_m x2 (by simp)).2⟩
    · exact mem_missingEdges.mpr ⟨(hx_m x3 (by simp)).1.symm, (hx_m x3 (by simp)).2⟩
  -- Build bijection σ_base mapping 0->v, 1->x1, 2->x2, 3->x3, 4->p1, 5->q1, 6->p2, 7->q2, 8->p3, 9->q3!
  have hmk_perm : ∀ (y1 y2 y3 a1 b1 a2 b2 a3 b3 : Fin 10),
      ({y1, y2, y3} : Finset (Fin 10)) = X →
      ({a1, b1, a2, b2, a3, b3} : Finset (Fin 10)) = A →
      y1 ≠ y2 → y1 ≠ y3 → y2 ≠ y3 →
      a1 ≠ b1 → a1 ≠ a2 → a1 ≠ b2 → a1 ≠ a3 → a1 ≠ b3 →
      b1 ≠ a2 → b1 ≠ b2 → b1 ≠ a3 → b1 ≠ b3 →
      a2 ≠ b2 → a2 ≠ a3 → a2 ≠ b3 → b2 ≠ a3 → b2 ≠ b3 → a3 ≠ b3 →
      ∃ σ : Equiv.Perm (Fin 10),
        σ 0 = v ∧ σ 1 = y1 ∧ σ 2 = y2 ∧ σ 3 = y3 ∧
        σ 4 = a1 ∧ σ 5 = b1 ∧ σ 6 = a2 ∧ σ 7 = b2 ∧ σ 8 = a3 ∧ σ 9 = b3 := by
    intro y1 y2 y3 a1 b1 a2 b2 a3 b3 hYX hAA hy12 hy13 hy23
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    have hdisj_v : ∀ z ∈ A, z ≠ v := fun z hz => (G.ne_of_adj ((G.mem_neighborFinset v z).mp hz)).symm
    have hdisj_y : ∀ y ∈ X, y ≠ v ∧ ∀ z ∈ A, y ≠ z := fun y hy =>
      ⟨(Finset.mem_sdiff.mp hy).2 |> fun h => fun hv => h (hv ▸ Finset.mem_insert_self _ _),
       fun z hz hyz => (Finset.mem_sdiff.mp hy).2 (Finset.mem_insert_of_mem (hyz ▸ hz))⟩
    have hy1X : y1 ∈ X := hYX ▸ by simp
    have hy2X : y2 ∈ X := hYX ▸ by simp
    have hy3X : y3 ∈ X := hYX ▸ by simp
    have ha1A : a1 ∈ A := hAA ▸ by simp
    have hb1A : b1 ∈ A := hAA ▸ by simp
    have ha2A : a2 ∈ A := hAA ▸ by simp
    have hb2A : b2 ∈ A := hAA ▸ by simp
    have ha3A : a3 ∈ A := hAA ▸ by simp
    have hb3A : b3 ∈ A := hAA ▸ by simp
    have hnd : ([v, y1, y2, y3, a1, b1, a2, b2, a3, b3] : List (Fin 10)).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨(hdisj_y y1 hy1X).1.symm, (hdisj_y y2 hy2X).1.symm, (hdisj_y y3 hy3X).1.symm,
          (hdisj_v a1 ha1A).symm, (hdisj_v b1 hb1A).symm, (hdisj_v a2 ha2A).symm,
          (hdisj_v b2 hb2A).symm, (hdisj_v a3 ha3A).symm, (hdisj_v b3 hb3A).symm⟩,
        ⟨hy12, hy13, (hdisj_y y1 hy1X).2 _ ha1A, (hdisj_y y1 hy1X).2 _ hb1A, (hdisj_y y1 hy1X).2 _ ha2A,
          (hdisj_y y1 hy1X).2 _ hb2A, (hdisj_y y1 hy1X).2 _ ha3A, (hdisj_y y1 hy1X).2 _ hb3A⟩,
        ⟨hy23, (hdisj_y y2 hy2X).2 _ ha1A, (hdisj_y y2 hy2X).2 _ hb1A, (hdisj_y y2 hy2X).2 _ ha2A,
          (hdisj_y y2 hy2X).2 _ hb2A, (hdisj_y y2 hy2X).2 _ ha3A, (hdisj_y y2 hy2X).2 _ hb3A⟩,
        ⟨(hdisj_y y3 hy3X).2 _ ha1A, (hdisj_y y3 hy3X).2 _ hb1A, (hdisj_y y3 hy3X).2 _ ha2A,
          (hdisj_y y3 hy3X).2 _ hb2A, (hdisj_y y3 hy3X).2 _ ha3A, (hdisj_y y3 hy3X).2 _ hb3A⟩,
        ⟨h1, h2, h3, h4, h5⟩, ⟨h6, h7, h8, h9⟩, ⟨h10, h11, h12⟩, ⟨h13, h14⟩, h15⟩
    rcases exists_perm_from_nodup [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [v, y1, y2, y3, a1, b1, a2, b2, a3, b3]
      rfl (by decide) hnd with ⟨σ, hσ⟩
    exact ⟨σ, hσ 0 (by decide), hσ 1 (by decide), hσ 2 (by decide), hσ 3 (by decide), hσ 4 (by decide),
      hσ 5 (by decide), hσ 6 (by decide), hσ 7 (by decide), hσ 8 (by decide), hσ 9 (by decide)⟩
  -- Degree sum on X: each x ∈ X has deg_Gbar(x) <= 3 and misses v, so 2*MX.card + MXA.card <= 6!
  have hmiss_X_each : ∀ x ∈ X, (MX.filter (fun e => x ∈ e)).card + (MXA.filter (fun e => x ∈ e)).card ≤ 2 := by
    intro x hx
    have htot : ((missingEdges G).filter (fun e => x ∈ e)).card ≤ 3 := by
      rw [card_missing_at]; have := hdeg6_all x; omega
    have hxm : x ≠ v ∧ ¬ G.Adj v x := hx_m x (hX_eq ▸ hx)
    have hvx_mem : s(v, x) ∈ (missingEdges G).filter (fun e => x ∈ e) :=
      Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨hxm.1.symm, hxm.2⟩, by simp⟩
    have hdisj1 : Disjoint (MX.filter (fun e => x ∈ e)) (MXA.filter (fun e => x ∈ e)) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rw [Finset.mem_filter, Finset.mem_filter] at h1 h2
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.lift_mk, decide_eq_true_eq] at h1 h2
        rcases h2.1.2 with ⟨_, h⟩ | ⟨h, _⟩
        · exact (Finset.mem_sdiff.mp h1.1.2.2).2 (Finset.mem_insert_of_mem h)
        · exact (Finset.mem_sdiff.mp h1.1.2.1).2 (Finset.mem_insert_of_mem h)
    have hnot_vx : s(v, x) ∉ MX.filter (fun e => x ∈ e) ∪ MXA.filter (fun e => x ∈ e) := by
      intro h; rcases Finset.mem_union.mp h with h | h
      · rw [Finset.mem_filter, Finset.mem_filter] at h; simp only [Sym2.lift_mk, decide_eq_true_eq] at h
        exact (Finset.mem_sdiff.mp h.1.2.1).2 (Finset.mem_insert_self _ _)
      · rw [Finset.mem_filter, Finset.mem_filter] at h; simp only [Sym2.lift_mk, decide_eq_true_eq] at h
        rcases h.1.2 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_insert_self _ _)
        · exact G.loopless.irrefl v ((G.mem_neighborFinset v v).mp h1)
    have hsub : insert s(v, x) (MX.filter (fun e => x ∈ e) ∪ MXA.filter (fun e => x ∈ e)) ⊆
        (missingEdges G).filter (fun e => x ∈ e) := by
      intro e he; rw [Finset.mem_insert] at he
      rcases he with rfl | he
      · exact hvx_mem
      · rcases Finset.mem_union.mp he with h | h <;>
          (rw [Finset.mem_filter, Finset.mem_filter] at h; exact Finset.mem_filter.mpr ⟨h.1.1, h.2⟩)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot_vx, Finset.card_union_of_disjoint hdisj1] at hle; omega
  have h2cb : 2 * MX.card + MXA.card ≤ 6 := by
    have hsum_MX : ∑ x ∈ X, (MX.filter (fun e => x ∈ e)).card = 2 * MX.card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      have heach : ∀ e ∈ MX, ∑ x ∈ X, (if x ∈ e then 1 else 0) = 2 := by
        intro e he; induction e using Sym2.ind with
        | _ a b =>
          rw [Finset.mem_filter, mem_missingEdges] at he; simp only [Sym2.lift_mk, decide_eq_true_eq] at he
          have : ∑ x ∈ X, (if x ∈ s(a, b) then 1 else 0) = (X.filter (fun x => x ∈ s(a, b))).card := by rw [Finset.card_filter]
          rw [this]
          have hfeq : X.filter (fun x => x ∈ s(a, b)) = {a, b} := by
            ext z; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl; exact he.2.1; exact he.2.2, h⟩⟩
          rw [hfeq, Finset.card_insert_of_notMem (by simp [he.1.1]), Finset.card_singleton]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum_MXA : ∑ x ∈ X, (MXA.filter (fun e => x ∈ e)).card = MXA.card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      have heach : ∀ e ∈ MXA, ∑ x ∈ X, (if x ∈ e then 1 else 0) = 1 := by
        intro e he; induction e using Sym2.ind with
        | _ a b =>
          rw [Finset.mem_filter, mem_missingEdges] at he; simp only [Sym2.lift_mk, decide_eq_true_eq] at he
          have : ∑ x ∈ X, (if x ∈ s(a, b) then 1 else 0) = (X.filter (fun x => x ∈ s(a, b))).card := by rw [Finset.card_filter]
          rw [this]
          rcases he.2 with ⟨haX, hbA⟩ | ⟨haA, hbX⟩
          · have hfeq : X.filter (fun x => x ∈ s(a, b)) = {a} := by
              ext z; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
              constructor
              · rintro ⟨hzX, rfl | rfl⟩; rfl; exact absurd (Finset.mem_insert_of_mem hbA) (Finset.mem_sdiff.mp hzX).2
              · rintro rfl; exact ⟨haX, Or.inl rfl⟩
            rw [hfeq, Finset.card_singleton]
          · have hfeq : X.filter (fun x => x ∈ s(a, b)) = {b} := by
              ext z; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
              constructor
              · rintro ⟨hzX, rfl | rfl⟩; exact absurd (Finset.mem_insert_of_mem haA) (Finset.mem_sdiff.mp hzX).2; rfl
              · rintro rfl; exact ⟨hbX, Or.inr rfl⟩
            rw [hfeq, Finset.card_singleton]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_one]
    have hsum_le : ∑ x ∈ X, ((MX.filter (fun e => x ∈ e)).card + (MXA.filter (fun e => x ∈ e)).card) ≤ 6 := by
      calc _ ≤ ∑ _x ∈ X, 2 := Finset.sum_le_sum hmiss_X_each
        _ = 6 := by rw [Finset.sum_const, hX3]; decide
    rw [Finset.sum_add_distrib, hsum_MX, hsum_MXA] at hsum_le; exact hsum_le
  -- Also missingEdges G = {s(v,x1),s(v,x2),s(v,x3)} ∪ MA ∪ MX ∪ MXA, so (missingEdges G).card >= 3 + MX.card + MXA.card!
  have hm_ge : 3 + MX.card + MXA.card ≤ (missingEdges G).card := by
    let M0 : Finset (Sym2 (Fin 10)) := {s(v, x1), s(v, x2), s(v, x3)}
    have hM0_card : M0.card = 3 := by
      have h1 := (hx_m x1 (by simp)).1; have h2 := (hx_m x2 (by simp)).1; have h3 := (hx_m x3 (by simp)).1
      rw [Finset.card_insert_of_notMem (by simp [hx12, hx13, h2.symm, h3.symm]),
        Finset.card_insert_of_notMem (by simp [hx23, h3.symm]), Finset.card_singleton]
    have hdisj1 : Disjoint M0 MX := by
      rw [Finset.disjoint_left]; intro e h1 h2; rw [Finset.mem_filter] at h2
      simp only [M0, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl <;> (simp only [Sym2.lift_mk, decide_eq_true_eq] at h2; exact (Finset.mem_sdiff.mp h2.2.1).2 (Finset.mem_insert_self _ _))
    have hdisj2 : Disjoint (M0 ∪ MX) MXA := by
      rw [Finset.disjoint_left]; intro e h1 h2; rw [Finset.mem_filter] at h2
      rcases Finset.mem_union.mp h1 with h1 | h1
      · simp only [M0, Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with rfl | rfl | rfl <;> (simp only [Sym2.lift_mk, decide_eq_true_eq] at h2; rcases h2.2 with ⟨hv, _⟩ | ⟨hv, _⟩; exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_insert_self _ _); exact G.loopless.irrefl v ((G.mem_neighborFinset v v).mp hv))
      · rw [Finset.mem_filter] at h1
        induction e using Sym2.ind with
        | _ a b =>
          simp only [Sym2.lift_mk, decide_eq_true_eq] at h1 h2
          rcases h2.2 with ⟨_, hbA⟩ | ⟨haA, _⟩
          · exact (Finset.mem_sdiff.mp h1.2.2).2 (Finset.mem_insert_of_mem hbA)
          · exact (Finset.mem_sdiff.mp h1.2.1).2 (Finset.mem_insert_of_mem haA)
    have hsub : M0 ∪ MX ∪ MXA ⊆ missingEdges G := by
      intro e he; rcases Finset.mem_union.mp he with h | h
      · rcases Finset.mem_union.mp h with h | h; exact hM0_sub h; exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1, hM0_card] at hle
    exact hle
  -- Base permutation σ0 mapping 0->v, 1->x1, 2->x2, 3->x3, 4..9 -> p1,q1,p2,q2,p3,q3!
  rcases hmk_perm x1 x2 x3 p1 q1 p2 q2 p3 q3 hX_eq.symm hAeq.symm hx12 hx13 hx23
    hpq1 hp12 hp1q2 hp13 hp1q3 hq1p2 hq1q2 hq1p3 hq1q3 hpq2 hp23 hp2q3 hq2p3 hq2q3 hpq3 with
    ⟨σ0, hσ0, hσ1, hσ2, hσ3, hσ4, hσ5, hσ6, hσ7, hσ8, hσ9⟩
  -- Every missing edge outside MXA maps into U13_no123 under σ0.symm! (And outside MX ∪ MXA maps into U13!)
  have hpull_nonMXA : ∀ e ∈ missingEdges G, e ∉ MXA →
      (e ∉ MX → Sym2.map σ0.symm e ∈ (U13.map (fun p => s(p.1, p.2))).toFinset) ∧
      Sym2.map σ0.symm e ∈ (U13_no123.map (fun p => s(p.1, p.2))).toFinset := by
    intro e he hnotMXA
    induction e using Sym2.ind with
    | _ a b =>
      have hab := mem_missingEdges.mp he
      have hnot_XA : ¬ ((a ∈ X ∧ b ∈ A) ∨ (a ∈ A ∧ b ∈ X)) := fun h =>
        hnotMXA (Finset.mem_filter.mpr ⟨he, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact h⟩)
      by_cases hav : a = v
      · subst hav
        have hbX : b ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
          rw [Finset.mem_insert, not_or]; exact ⟨hab.1.symm, fun h => hab.2 ((G.mem_neighborFinset a b).mp h)⟩⟩
        rw [hX_eq] at hbX; simp only [Finset.mem_insert, Finset.mem_singleton] at hbX
        rcases hbX with rfl | rfl | rfl
        · exact ⟨fun _ => by rw [← hσ0, ← hσ1]; simp [U13], by rw [← hσ0, ← hσ1]; simp [U13_no123]⟩
        · exact ⟨fun _ => by rw [← hσ0, ← hσ2]; simp [U13], by rw [← hσ0, ← hσ2]; simp [U13_no123]⟩
        · exact ⟨fun _ => by rw [← hσ0, ← hσ3]; simp [U13], by rw [← hσ0, ← hσ3]; simp [U13_no123]⟩
      by_cases hbv : b = v
      · subst hbv
        have haX : a ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
          rw [Finset.mem_insert, not_or]; exact ⟨hab.1, fun h => hab.2 ((G.mem_neighborFinset b a).mp h).symm⟩⟩
        rw [hX_eq] at haX; simp only [Finset.mem_insert, Finset.mem_singleton] at haX
        rcases haX with rfl | rfl | rfl
        · exact ⟨fun _ => by rw [Sym2.eq_swap, ← hσ0, ← hσ1]; simp [U13], by rw [Sym2.eq_swap, ← hσ0, ← hσ1]; simp [U13_no123]⟩
        · exact ⟨fun _ => by rw [Sym2.eq_swap, ← hσ0, ← hσ2]; simp [U13], by rw [Sym2.eq_swap, ← hσ0, ← hσ2]; simp [U13_no123]⟩
        · exact ⟨fun _ => by rw [Sym2.eq_swap, ← hσ0, ← hσ3]; simp [U13], by rw [Sym2.eq_swap, ← hσ0, ← hσ3]; simp [U13_no123]⟩
      have ha_or : a ∈ A ∨ a ∈ X := by
        by_cases h : a ∈ A; exact Or.inl h
        exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [Finset.mem_insert, not_or]; exact ⟨hav, h⟩⟩)
      have hb_or : b ∈ A ∨ b ∈ X := by
        by_cases h : b ∈ A; exact Or.inl h
        exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [Finset.mem_insert, not_or]; exact ⟨hbv, h⟩⟩)
      rcases ha_or with haA | haX <;> rcases hb_or with hbA | hbX
      · have h3 := hMA_3 a b ((G.mem_neighborFinset v a).mp haA) ((G.mem_neighborFinset v b).mp hbA) hab.1 hab.2
        rcases h3 with h | h | h
        · rw [h, ← hσ4, ← hσ5]; exact ⟨fun _ => by simp [U13], by simp [U13_no123]⟩
        · rw [h, ← hσ6, ← hσ7]; exact ⟨fun _ => by simp [U13], by simp [U13_no123]⟩
        · rw [h, ← hσ8, ← hσ9]; exact ⟨fun _ => by simp [U13], by simp [U13_no123]⟩
      · exact absurd (Or.inr ⟨haA, hbX⟩) hnot_XA
      · exact absurd (Or.inl ⟨haX, hbA⟩) hnot_XA
      · refine ⟨fun hnotMX => absurd (Finset.mem_filter.mpr ⟨he, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨haX, hbX⟩⟩) hnotMX, ?_⟩
        rw [hX_eq] at haX hbX; simp only [Finset.mem_insert, Finset.mem_singleton] at haX hbX
        rcases haX with rfl | rfl | rfl <;> rcases hbX with rfl | rfl | rfl
        · exact absurd rfl hab.1
        · rw [← hσ1, ← hσ2]; simp [U13_no123]
        · rw [← hσ1, ← hσ3]; simp [U13_no123]
        · rw [Sym2.eq_swap, ← hσ1, ← hσ2]; simp [U13_no123]
        · exact absurd rfl hab.1
        · rw [← hσ2, ← hσ3]; simp [U13_no123]
        · rw [Sym2.eq_swap, ← hσ1, ← hσ3]; simp [U13_no123]
        · rw [Sym2.eq_swap, ← hσ2, ← hσ3]; simp [U13_no123]
        · exact absurd rfl hab.1
  by_cases hMX_pos : 1 ≤ MX.card
  · -- c >= 1: P13_no123 gives 12 <= k + MXA.card!
    have hp := packing_from_perm_avoid hM P13_no123 valid_P13_no123 U13_no123 unused_U13_no123 σ0
    have hlen12 : P13_no123.length = 12 := by decide
    have hsub : (missingEdges G).image (Sym2.map σ0.symm) \ (U13_no123.map (fun e => s(e.1, e.2))).toFinset ⊆
        MXA.image (Sym2.map σ0.symm) := by
      intro e he; rw [Finset.mem_sdiff] at he
      rcases Finset.mem_image.mp he.1 with ⟨e', he', rfl⟩
      by_cases h : e' ∈ MXA
      · exact Finset.mem_image_of_mem _ h
      · exact absurd (hpull_nonMXA e' he' h).2 he.2
    have hle := Finset.card_le_card hsub
    rw [card_image_sym2_perm] at hle
    omega
  -- Now c = 0 (MX = ∅)! First get 13 <= k + MXA.card from P13!
  have hMX0 : MX.card = 0 := by omega
  have hk_ge_13_b : 13 ≤ k + MXA.card := by
    have hp := packing_from_perm_avoid hM P13 valid_P13 U13 unused_U13 σ0
    have hlen13 : P13.length = 13 := by decide
    have hsub : (missingEdges G).image (Sym2.map σ0.symm) \ (U13.map (fun e => s(e.1, e.2))).toFinset ⊆
        MXA.image (Sym2.map σ0.symm) := by
      intro e he; rw [Finset.mem_sdiff] at he
      rcases Finset.mem_image.mp he.1 with ⟨e', he', rfl⟩
      by_cases h : e' ∈ MXA
      · exact Finset.mem_image_of_mem _ h
      · have hnotMX : e' ∉ MX := fun hm => by have := Finset.card_pos.mpr ⟨e', hm⟩; omega
        exact absurd ((hpull_nonMXA e' he' h).1 hnotMX) he.2
    have hle := Finset.card_le_card hsub
    rw [card_image_sym2_perm] at hle; omega
  by_cases hb5 : MXA.card ≤ 5
  · omega
  -- Now c = 0 AND b = 6! Every x ∈ X has EXACTLY 2 missing edges to A!
  have hb6 : MXA.card = 6 := by omega
  have hdeg_MXA_2 : ∀ x ∈ X, (MXA.filter (fun e => x ∈ e)).card = 2 := by
    intro x hx
    have hle2 := hmiss_X_each x hx
    have hsum6 : ∑ y ∈ X, (MXA.filter (fun e => y ∈ e)).card = 6 := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      have heach : ∀ e ∈ MXA, ∑ y ∈ X, (if y ∈ e then 1 else 0) = 1 := by
        intro e he; induction e using Sym2.ind with
        | _ a b =>
          rw [Finset.mem_filter] at he; simp only [Sym2.lift_mk, decide_eq_true_eq] at he
          have : ∑ y ∈ X, (if y ∈ s(a, b) then 1 else 0) = (X.filter (fun y => y ∈ s(a, b))).card := by rw [Finset.card_filter]
          rw [this]
          rcases he.2 with ⟨haX, hbA⟩ | ⟨haA, hbX⟩
          · have hfeq : X.filter (fun y => y ∈ s(a, b)) = {a} := by
              ext z; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
              constructor
              · rintro ⟨hzX, rfl | rfl⟩; rfl; exact absurd (Finset.mem_insert_of_mem hbA) (Finset.mem_sdiff.mp hzX).2
              · rintro rfl; exact ⟨haX, Or.inl rfl⟩
            rw [hfeq, Finset.card_singleton]
          · have hfeq : X.filter (fun y => y ∈ s(a, b)) = {b} := by
              ext z; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
              constructor
              · rintro ⟨hzX, rfl | rfl⟩; exact absurd (Finset.mem_insert_of_mem haA) (Finset.mem_sdiff.mp hzX).2; rfl
              · rintro rfl; exact ⟨hbX, Or.inr rfl⟩
            rw [hfeq, Finset.card_singleton]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_one, hb6]
    by_contra hne
    have hlt : (MXA.filter (fun e => x ∈ e)).card ≤ 1 := by omega
    have hrest : ∑ y ∈ X.erase x, (MXA.filter (fun e => y ∈ e)).card ≤ 4 := by
      calc _ ≤ ∑ _y ∈ X.erase x, 2 := Finset.sum_le_sum (fun y hy => by
            have := hmiss_X_each y (Finset.mem_of_mem_erase hy); omega)
        _ = 4 := by rw [Finset.sum_const, Finset.card_erase_of_mem hx, hX3]; decide
    have hadd_s := Finset.add_sum_erase X (fun y => (MXA.filter (fun e => y ∈ e)).card) hx
    omega
  have hk7_le : k ≤ 7 := by omega
  have hall_pairs := no_minimal_10_delta_6_hall_pairs hM hk7_le v p1 q1 p2 q2 p3 q3
    hpq1 hp12 hp1q2 hp13 hp1q3 hq1p2 hq1q2 hq1p3 hq1q3 hpq2 hp23 hp2q3 hq2p3 hq2q3 hpq3
    hAeq hMA_3 hX3 hMX0 hb6 hdeg_MXA_2
  have hk7 : 7 ≤ k := by omega
  rcases hall_pairs x1 (by change x1 ∈ X; rw [hX_eq]; simp) with h1 | h2 | h3
  · exact no_minimal_10_delta_6_bip hM hk7 hX3 hX_eq hx_m p1 q1 p2 q2 p3 q3 hAeq.symm h1 hall_pairs
  · exact no_minimal_10_delta_6_bip hM hk7 hX3 hX_eq hx_m p2 q2 p1 q1 p3 q3
      (by rw [hAeq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)) h2
      (fun x hx => by rcases hall_pairs x hx with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h))
  · exact no_minimal_10_delta_6_bip hM hk7 hX3 hX_eq hx_m p3 q3 p1 q1 p2 q2
      (by rw [hAeq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)) h3
      (fun x hx => by rcases hall_pairs x hx with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h)

/- ============================================================
   Block 7b: Case n = 10, delta = 5
   ============================================================ -/

private def P12_no356 : List (Fin 10 × Fin 10 × Fin 10) :=
  [(0, 5, 8), (0, 7, 9), (1, 2, 3), (1, 4, 7), (1, 5, 9), (1, 6, 8),
   (2, 4, 8), (2, 5, 7), (2, 6, 9), (3, 4, 9), (3, 7, 8)]
private lemma valid_P12_no356 : validTriList P12_no356 = true := by decide
private def U12_no356 : List (Fin 10 × Fin 10) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 6), (4, 5), (4, 6), (6, 7), (8, 9), (3, 5), (3, 6), (5, 6)]
private lemma unused_U12_no356 : unusedInTriList P12_no356 U12_no356 = true := by decide

private def P12_no257 : List (Fin 10 × Fin 10 × Fin 10) :=
  [(0, 5, 8), (0, 7, 9), (1, 2, 3), (1, 4, 7), (1, 5, 9), (1, 6, 8),
   (2, 4, 8), (2, 6, 9), (3, 4, 9), (3, 5, 6), (3, 7, 8)]
private lemma valid_P12_no257 : validTriList P12_no257 = true := by decide
private def U12_no257 : List (Fin 10 × Fin 10) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 6), (4, 5), (4, 6), (6, 7), (8, 9), (2, 5), (2, 7), (5, 7)]
private lemma unused_U12_no257 : unusedInTriList P12_no257 U12_no257 = true := by decide

private def P12_no378 : List (Fin 10 × Fin 10 × Fin 10) :=
  [(0, 5, 8), (0, 7, 9), (1, 2, 3), (1, 4, 7), (1, 5, 9), (1, 6, 8),
   (2, 4, 8), (2, 5, 7), (2, 6, 9), (3, 4, 9), (3, 5, 6)]
private lemma valid_P12_no378 : validTriList P12_no378 = true := by decide
private def U12_no378 : List (Fin 10 × Fin 10) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 6), (4, 5), (4, 6), (6, 7), (8, 9), (3, 7), (3, 8), (7, 8)]
private lemma unused_U12_no378 : unusedInTriList P12_no378 U12_no378 = true := by decide

private def P12_no168 : List (Fin 10 × Fin 10 × Fin 10) :=
  [(0, 5, 8), (0, 7, 9), (1, 2, 3), (1, 4, 7), (1, 5, 9),
   (2, 4, 8), (2, 5, 7), (2, 6, 9), (3, 4, 9), (3, 5, 6), (3, 7, 8)]
private lemma valid_P12_no168 : validTriList P12_no168 = true := by decide
private def U12_no168 : List (Fin 10 × Fin 10) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 6), (4, 5), (4, 6), (6, 7), (8, 9), (1, 6), (1, 8), (6, 8)]
private lemma unused_U12_no168 : unusedInTriList P12_no168 U12_no168 = true := by decide

private lemma packing_of_list {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hM : MinimalHyp n G k) (L : List (Finset (Fin n)))
    (hcliq : ∀ t ∈ L, G.IsNClique 3 t)
    (hpw : L.Pairwise (fun t u => (t ∩ u).card ≤ 1)) :
    L.length ≤ k := by
  have hnd : L.Nodup := by
    change L.Pairwise (· ≠ ·)
    rw [List.pairwise_iff_getElem] at hpw ⊢
    intro i j hi hj hlt heq
    have hle := hpw i j hi hj hlt
    have hc := (hcliq L[i] (List.getElem_mem hi)).2
    rw [heq, Finset.inter_self] at hle; rw [← heq, hc] at hle; omega
  have hTpack : IsPacking G L.toFinset := by
    refine ⟨fun t ht => hcliq t (List.mem_toFinset.mp ht), ?_⟩
    intro t ht u hu htu
    rcases List.getElem_of_mem (List.mem_toFinset.mp ht) with ⟨i, hi, rfl⟩
    rcases List.getElem_of_mem (List.mem_toFinset.mp hu) with ⟨j, hj, rfl⟩
    have hij : i ≠ j := fun h => htu (by subst h; rfl)
    rw [List.pairwise_iff_getElem] at hpw
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hpw i j hi hj hlt
    · rw [Finset.inter_comm]; exact hpw j i hj hi hgt
  have hle := hM.hmax L.toFinset hTpack
  rw [List.toFinset_card_of_nodup hnd] at hle
  exact hle

private lemma card_inter_triple_le_one {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → a ∈ t → b ∉ t) : (s ∩ t).card ≤ 1 := by
  by_contra hgt
  rcases Finset.one_lt_card.mp (by omega : 1 < (s ∩ t).card) with ⟨a, ha, b, hb, hab⟩
  rw [Finset.mem_inter] at ha hb
  exact h a ha.1 b hb.1 hab ha.2 hb.2

private lemma card_inter_apex_le_one {α : Type*} [DecidableEq α] {x y a b c d : α}
    (hxy : x ≠ y) (hxc : x ≠ c) (hxd : x ≠ d) (hya : y ≠ a) (hyb : y ≠ b)
    (hse : s(a, b) ≠ s(c, d)) :
    (({x, a, b} : Finset α) ∩ {y, c, d}).card ≤ 1 := by
  apply card_inter_triple_le_one
  intro u hu w hw huw hud hwd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw hud hwd
  rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl huw
    | (rcases hud with h | h | h; exact hxy h; exact hxc h; exact hxd h)
    | (rcases hwd with h | h | h; exact hxy h; exact hxc h; exact hxd h)
    | (rcases hud with h | h | h <;> rcases hwd with h' | h' | h' <;>
        first | exact hya h.symm | exact hyb h.symm | exact hya h'.symm | exact hyb h'.symm
              | exact huw (h.trans h'.symm)
              | exact hse (by rw [h, h']; try exact Sym2.eq_swap))

private lemma card_inter_same_apex_le_one {α : Type*} [DecidableEq α] {x a b c d : α}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (({x, a, b} : Finset α) ∩ {x, c, d}).card ≤ 1 := by
  apply card_inter_triple_le_one
  intro u hu w hw huw hud hwd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw hud hwd
  rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
  all_goals first | exact absurd rfl huw | grind

private lemma card_finset_eq_five {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card = 5) :
    ∃ a b c d e : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
      c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ s = {a, b, c, d, e} := by
  rcases Finset.card_pos.mp (by omega : 0 < s.card) with ⟨a, ha⟩
  have h4 : (s.erase a).card = 4 := by rw [Finset.card_erase_of_mem ha, hs]
  rcases card_finset_eq_four h4 with ⟨b, c, d, e, hbc, hbd, hbe, hcd, hce, hde, heq⟩
  have hb : b ∈ s.erase a := heq ▸ by simp
  have hc : c ∈ s.erase a := heq ▸ by simp
  have hd : d ∈ s.erase a := heq ▸ by simp
  have he : e ∈ s.erase a := heq ▸ by simp
  rw [Finset.mem_erase] at hb hc hd he
  refine ⟨a, b, c, d, e, hb.1.symm, hc.1.symm, hd.1.symm, he.1.symm, hbc, hbd, hbe, hcd, hce, hde, ?_⟩
  ext z; constructor
  · intro hz; by_cases hza : z = a; simp [hza]
    have : z ∈ s.erase a := Finset.mem_erase.mpr ⟨hza, hz⟩
    rw [heq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; grind
  · intro hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl; exact ha; exact hb.2; exact hc.2; exact hd.2; exact he.2

private lemma pack_from_fin6_emb {G : SimpleGraph (Fin 10)} [DecidableRel G.Adj]
    (L : List (Fin 6 × Fin 6 × Fin 6)) (hval : validTriList L = true)
    (f : Fin 6 → Fin 10) (hf : Function.Injective f) :
    let T := (L.filter (fun t => decide (G.Adj (f t.1) (f t.2.1) ∧ G.Adj (f t.1) (f t.2.2) ∧ G.Adj (f t.2.1) (f t.2.2)))).map
      (fun t => ({f t.1, f t.2.1, f t.2.2} : Finset (Fin 10)))
    IsPacking G T.toFinset ∧
    T.toFinset.card = (L.filter (fun t => decide (G.Adj (f t.1) (f t.2.1) ∧ G.Adj (f t.1) (f t.2.2) ∧ G.Adj (f t.2.1) (f t.2.2)))).length ∧
    (∀ t ∈ T.toFinset, t ⊆ Finset.univ.image f) ∧
    (∀ a b : Fin 6, a ≠ b → unusedInTriList L [(a, b)] = true → ∀ t ∈ T.toFinset, ¬ (f a ∈ t ∧ f b ∈ t)) := by
  have hsound := validTriList_sound L hval
  set L' := L.filter (fun t => decide (G.Adj (f t.1) (f t.2.1) ∧ G.Adj (f t.1) (f t.2.2) ∧ G.Adj (f t.2.1) (f t.2.2)))
  set T := L'.map (fun t => ({f t.1, f t.2.1, f t.2.2} : Finset (Fin 10)))
  have hcliq_L' : ∀ t ∈ L', G.IsNClique 3 ({f t.1, f t.2.1, f t.2.2} : Finset (Fin 10)) := by
    intro t ht; rw [List.mem_filter] at ht
    have hadj := of_decide_eq_true ht.2
    exact isNClique3_triple hadj.1 hadj.2.2 hadj.2.1
  have hpw_L' : L'.Pairwise (fun t u => (({f t.1, f t.2.1, f t.2.2} : Finset (Fin 10)) ∩ {f u.1, f u.2.1, f u.2.2}).card ≤ 1) := by
    have hpw0 : L'.Pairwise (fun t u => (({t.1, t.2.1, t.2.2} : Finset (Fin 6)) ∩ {u.1, u.2.1, u.2.2}).card ≤ 1) :=
      hsound.2.sublist (List.filter_sublist)
    refine hpw0.imp fun {t u} hle => ?_
    have himg : ({f t.1, f t.2.1, f t.2.2} : Finset (Fin 10)) ∩ {f u.1, f u.2.1, f u.2.2} =
        (({t.1, t.2.1, t.2.2} : Finset (Fin 6)) ∩ {u.1, u.2.1, u.2.2}).image f := by
      rw [Finset.image_inter _ _ hf]; simp [Finset.image_insert, Finset.image_singleton]
    rw [himg, Finset.card_image_of_injective _ hf]; exact hle
  have hpw_T : T.Pairwise (fun s t => (s ∩ t).card ≤ 1) := List.pairwise_map.mpr hpw_L'
  have hnd_T : T.Nodup := by
    change T.Pairwise (· ≠ ·)
    rw [List.pairwise_iff_getElem] at hpw_T ⊢
    intro i j hi hj hlt heq
    have hle := hpw_T i j hi hj hlt
    have hmem : T[i] ∈ T := List.getElem_mem hi
    rcases List.mem_map.mp hmem with ⟨t, ht, hteq⟩
    have hc := (hcliq_L' t ht).2
    rw [heq, Finset.inter_self] at hle; rw [← heq, ← hteq, hc] at hle; omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro s hs; rcases List.mem_map.mp (List.mem_toFinset.mp hs) with ⟨t, ht, rfl⟩; exact hcliq_L' t ht
  · intro s hs u hu hsu
    rcases List.getElem_of_mem (List.mem_toFinset.mp hs) with ⟨i, hi, rfl⟩
    rcases List.getElem_of_mem (List.mem_toFinset.mp hu) with ⟨j, hj, rfl⟩
    have hij : i ≠ j := fun h => hsu (by subst h; rfl)
    rw [List.pairwise_iff_getElem] at hpw_T
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hpw_T i j hi hj hlt
    · rw [Finset.inter_comm]; exact hpw_T j i hj hi hgt
  · rw [List.toFinset_card_of_nodup hnd_T, List.length_map]
  · intro s hs; rcases List.mem_map.mp (List.mem_toFinset.mp hs) with ⟨t, _, rfl⟩
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem f (Finset.mem_univ _)
  · intro a b hne_ab hun s hs hab
    rcases List.mem_map.mp (List.mem_toFinset.mp hs) with ⟨t, ht, rfl⟩
    have htL : t ∈ L := (List.mem_filter.mp ht).1
    simp only [unusedInTriList, List.all_cons, List.all_nil, Bool.and_true, List.all_eq_true] at hun
    have h1 := hun t htL
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    have hne1 : s(a, b) ≠ s(t.1, t.2.1) := eqPair_eq_false_iff.mp h1.1.1
    have hne2 : s(a, b) ≠ s(t.2.1, t.2.2) := eqPair_eq_false_iff.mp h1.1.2
    have hne3 : s(a, b) ≠ s(t.1, t.2.2) := eqPair_eq_false_iff.mp h1.2
    rcases hab with ⟨ha, hb⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
    · exact absurd (hf (ha.trans hb.symm)) hne_ab
    · exact hne1 (by rw [hf ha, hf hb])
    · exact hne3 (by rw [hf ha, hf hb])
    · exact hne1 (by rw [hf ha, hf hb]; exact Sym2.eq_swap)
    · exact absurd (hf (ha.trans hb.symm)) hne_ab
    · exact hne2 (by rw [hf ha, hf hb])
    · exact hne3 (by rw [hf ha, hf hb]; exact Sym2.eq_swap)
    · exact hne2 (by rw [hf ha, hf hb]; exact Sym2.eq_swap)
    · exact absurd (hf (ha.trans hb.symm)) hne_ab

-- Helper: any m-vertex set has <= C(m, 2) edges of G inside it!
private lemma card_edges_in_set_le_choose {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    (G.edgeFinset.filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ S ∧ b ∈ S), fun _ _ => by simp [and_comm]⟩ e)).card ≤
      Nat.choose S.card 2 := by
  let ES := G.edgeFinset.filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ S ∧ b ∈ S), fun _ _ => by simp [and_comm]⟩ e)
  let g : Sym2 (Fin n) → Finset (Fin n) := Sym2.lift ⟨fun a b => {a, b}, fun _ _ => Finset.pair_comm _ _⟩
  have hsub : ES.image g ⊆ S.powersetCard 2 := by
    intro s hs; rcases Finset.mem_image.mp hs with ⟨e, he, rfl⟩
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.lift_mk, decide_eq_true_eq, g] at he ⊢
      refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair (G.ne_of_adj he.1)⟩
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl; exact he.2.1; exact he.2.2
  have hinj : Set.InjOn g (ES : Set (Sym2 (Fin n))) := by
    intro e1 _ e2 _ heq
    induction e1 using Sym2.ind with | _ a b =>
    induction e2 using Sym2.ind with | _ c d =>
    simp only [g, Sym2.lift_mk] at heq
    have ha : a ∈ ({c, d} : Finset (Fin n)) := heq ▸ by simp
    have hb : b ∈ ({c, d} : Finset (Fin n)) := heq ▸ by simp
    have hc : c ∈ ({a, b} : Finset (Fin n)) := heq.symm ▸ by simp
    have hd : d ∈ ({a, b} : Finset (Fin n)) := heq.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
    rw [Sym2.eq_iff]; grind
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard] at this
  exact this

private lemma fn_of_nodup_list {n : ℕ} (L : List (Fin 10)) (hlen : L.length = n) (hnd : L.Nodup) :
    Function.Injective (fun i : Fin n => L[i.val]'(by omega)) := by
  intro i j hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)

-- Lemma 1 for n=10, deg 5: e_X <= 2!
private lemma no_minimal_10_deg5_c_le2 {k : ℕ} {G : SimpleGraph (Fin 10)} [DecidableRel G.Adj]
    (hM : MinimalHyp 10 G k) (v : Fin 10) (hdeg5 : G.degree v = 5)
    (heX : (G.edgeFinset.filter (fun e =>
      Sym2.lift ⟨fun a b => decide (a ∈ (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v) ∧
        b ∈ (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v)),
        fun _ _ => by simp [and_comm]⟩ e)).card ≤ 2) : False := by
  let A := G.neighborFinset v
  have hA5 : A.card = 5 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg5]
  let X := (Finset.univ : Finset (Fin 10)) \ insert v A
  have hNv6 : (insert v A).card = 6 := by rw [Finset.card_insert_of_notMem (by simp [A]), hA5]
  have hX4 : X.card = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hNv6]
  let EA := G.edgeFinset.filter (fun e =>
    Sym2.lift ⟨fun a b => decide (a ∈ A ∧ b ∈ A), fun _ _ => by simp [and_comm]⟩ e)
  let EX := G.edgeFinset.filter (fun e =>
    Sym2.lift ⟨fun a b => decide (a ∈ X ∧ b ∈ X), fun _ _ => by simp [and_comm]⟩ e)
  have hEX_le2 : EX.card ≤ 2 := heX
  -- Upper bound: internalEdges G A ⊆ EA ∪ EX, so 2*k + 1 <= 10 + 2 = 12 => k <= 5!
  have hEA_le10 : EA.card ≤ 10 := by
    have h1 := card_edges_in_set_le_choose G A
    have hch5 : Nat.choose 5 2 = 10 := by decide
    rw [hA5, hch5] at h1; exact h1
  have hk_le5 : k ≤ 5 := by
    have hbip := bipartition_lower hM A
    have hsub : internalEdges G A ⊆ EA ∪ EX := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_internalEdges] at he
        by_cases ha : a ∈ A
        · have hb : b ∈ A := he.2.mp ha
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he.1, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨ha, hb⟩⟩)
        · have hb : b ∉ A := fun h => ha (he.2.mpr h)
          have hav : a ≠ v := fun h => by subst h; exact hb ((G.mem_neighborFinset a b).mpr he.1)
          have hbv : b ≠ v := fun h => by subst h; exact ha ((G.mem_neighborFinset b a).mpr he.1.symm)
          have haX : a ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [Finset.mem_insert, not_or]; exact ⟨hav, ha⟩⟩
          have hbX : b ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [Finset.mem_insert, not_or]; exact ⟨hbv, hb⟩⟩
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he.1, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨haX, hbX⟩⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le EA EX
    omega
  -- At most ONE missing edge inside A!
  have hMA_le1 : ((missingEdges G).filter (fun e =>
      Sym2.lift ⟨fun a b => decide (a ∈ A ∧ b ∈ A), fun _ _ => by simp [and_comm]⟩ e)).card ≤ 1 := by
    have hcl := card_missing_in_deg5_closed hM hdeg5
    have hsub : (missingEdges G).filter (fun e =>
        Sym2.lift ⟨fun a b => decide (a ∈ A ∧ b ∈ A), fun _ _ => by simp [and_comm]⟩ e) ⊆
      (missingEdges G).filter (fun e =>
        Sym2.lift ⟨fun a b => decide (a ∈ insert v A ∧ b ∈ insert v A), fun _ _ => by simp [and_comm]⟩ e) := by
      intro e he; rw [Finset.mem_filter] at he ⊢
      refine ⟨he.1, ?_⟩
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.lift_mk, decide_eq_true_eq] at he ⊢
        exact ⟨Finset.mem_insert_of_mem he.2.1, Finset.mem_insert_of_mem he.2.2⟩
    exact (Finset.card_le_card hsub).trans hcl
  -- Helper: any subset S ⊆ A of card m has >= C(m, 2) - 1 edges of EA inside S!
  have hedg_in_S : ∀ S : Finset (Fin 10), S ⊆ A →
      Nat.choose S.card 2 - 1 ≤ (EA.filter (fun e =>
        Sym2.lift ⟨fun a b => decide (a ∈ S ∧ b ∈ S), fun _ _ => by simp [and_comm]⟩ e)).card := by
    intro S hSA
    let ES := EA.filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ S ∧ b ∈ S), fun _ _ => by simp [and_comm]⟩ e)
    let MS := (missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ S ∧ b ∈ S), fun _ _ => by simp [and_comm]⟩ e)
    have hMS_le1 : MS.card ≤ 1 := by
      have hsub : MS ⊆ (missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ A ∧ b ∈ A), fun _ _ => by simp [and_comm]⟩ e) := by
        intro e he; rw [Finset.mem_filter] at he ⊢; refine ⟨he.1, ?_⟩
        induction e using Sym2.ind with | _ a b => simp only [Sym2.lift_mk, decide_eq_true_eq] at he ⊢; exact ⟨hSA he.2.1, hSA he.2.2⟩
      exact (Finset.card_le_card hsub).trans hMA_le1
    -- Map S.powersetCard 2 injectively into ES ∪ MS!
    let f2 : Finset (Fin 10) → Sym2 (Fin 10) := fun s =>
      if h : s.card = 2 then s((Finset.card_eq_two.mp h).choose, (Finset.card_eq_two.mp h).choose_spec.choose) else s(v, v)
    have hf2_mem : ∀ s ∈ S.powersetCard 2, f2 s ∈ ES ∪ MS := by
      intro s hs; rw [Finset.mem_powersetCard] at hs
      simp only [f2, dif_pos hs.2]
      have hpq := (Finset.card_eq_two.mp hs.2).choose_spec.choose_spec
      have hmem : ∀ x, x ∈ ({(Finset.card_eq_two.mp hs.2).choose, (Finset.card_eq_two.mp hs.2).choose_spec.choose} : Finset (Fin 10)) → x ∈ S :=
        fun x hx => hs.1 (hpq.2 ▸ hx)
      have hpS : (Finset.card_eq_two.mp hs.2).choose ∈ S := hmem _ (by simp)
      have hqS : (Finset.card_eq_two.mp hs.2).choose_spec.choose ∈ S := hmem _ (by simp)
      by_cases hadj : G.Adj (Finset.card_eq_two.mp hs.2).choose (Finset.card_eq_two.mp hs.2).choose_spec.choose
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨SimpleGraph.mem_edgeFinset.mpr hadj, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hSA hpS, hSA hqS⟩⟩,
          by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hpS, hqS⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨hpq.1, hadj⟩,
          by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hpS, hqS⟩⟩)
    have hf2_inj : Set.InjOn f2 (S.powersetCard 2 : Set (Finset (Fin 10))) := by
      intro s1 hs1 s2 hs2 heq
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hs1 hs2
      simp only [f2, dif_pos hs1.2, dif_pos hs2.2, Sym2.eq_iff] at heq
      have h1 := (Finset.card_eq_two.mp hs1.2).choose_spec.choose_spec.2
      have h2 := (Finset.card_eq_two.mp hs2.2).choose_spec.choose_spec.2
      rw [h1, h2]
      rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact congrArg₂ (fun x y => ({x, y} : Finset (Fin 10))) ha hb
      · rw [Finset.pair_comm]; exact congrArg₂ (fun x y => ({x, y} : Finset (Fin 10))) hb ha
    have hle := Finset.card_le_card (Finset.image_subset_iff.mpr hf2_mem)
    rw [Finset.card_image_of_injOn hf2_inj, Finset.card_powersetCard] at hle
    have hu := Finset.card_union_le ES MS
    change Nat.choose S.card 2 - 1 ≤ ES.card
    omega
  have hEA_ge9 : 9 ≤ EA.card := by
    have h1 := hedg_in_S A Finset.Subset.rfl
    have h2 : EA.filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ A ∧ b ∈ A), fun _ _ => by simp [and_comm]⟩ e) = EA := by
      ext e; rw [Finset.mem_filter]; exact ⟨fun h => h.1, fun h => ⟨h, (Finset.mem_filter.mp h).2⟩⟩
    have hch5 : Nat.choose 5 2 = 10 := by decide
    rw [h2, hA5, hch5] at h1; omega
  -- For any x ∈ X, deg_X(x) <= 2, and at most ONE x ∈ X has deg_X(x) >= 2!
  have hdegX_le : ∀ x ∈ X, (G.neighborFinset x ∩ X).card ≤ EX.card := by
    intro x hx
    let fx : Fin 10 → Sym2 (Fin 10) := fun y => s(x, y)
    have hsub : (G.neighborFinset x ∩ X).image fx ⊆ EX := by
      intro e he; rcases Finset.mem_image.mp he with ⟨y, hy, rfl⟩
      rw [Finset.mem_inter] at hy
      exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ((G.mem_neighborFinset x y).mp hy.1),
        by simp only [fx, Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hx, hy.2⟩⟩
    have hinj : Set.InjOn fx ((G.neighborFinset x ∩ X : Finset (Fin 10)) : Set (Fin 10)) := by
      intro y1 _ y2 _ heq; dsimp only [fx] at heq; rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩; exact h; exact h2.trans h1
    have := Finset.card_le_card hsub; rw [Finset.card_image_of_injOn hinj] at this; exact this
  have hat_most_one_deg2 : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      2 ≤ (G.neighborFinset x ∩ X).card → 2 ≤ (G.neighborFinset y ∩ X).card → False := by
    intro x hx y hy hxy hdx hdy
    let Sx := (G.neighborFinset x ∩ X).image (fun z => s(x, z))
    let Sy := (G.neighborFinset y ∩ X).image (fun z => s(y, z))
    have hSx_c : Sx.card = (G.neighborFinset x ∩ X).card := by
      apply Finset.card_image_of_injOn; intro a _ b _ h; rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h⟩ | ⟨h1, h2⟩; exact h; exact h2.trans h1
    have hSy_c : Sy.card = (G.neighborFinset y ∩ X).card := by
      apply Finset.card_image_of_injOn; intro a _ b _ h; rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h⟩ | ⟨h1, h2⟩; exact h; exact h2.trans h1
    have hsub : Sx ∪ Sy ⊆ EX := by
      intro e he; rcases Finset.mem_union.mp he with he | he
      · rcases Finset.mem_image.mp he with ⟨z, hz, rfl⟩; rw [Finset.mem_inter] at hz
        exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ((G.mem_neighborFinset x z).mp hz.1),
          by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hx, hz.2⟩⟩
      · rcases Finset.mem_image.mp he with ⟨z, hz, rfl⟩; rw [Finset.mem_inter] at hz
        exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ((G.mem_neighborFinset y z).mp hz.1),
          by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hy, hz.2⟩⟩
    have hinter : Sx ∩ Sy ⊆ {s(x, y)} := by
      intro e he; rw [Finset.mem_inter] at he; rw [Finset.mem_singleton]
      rcases Finset.mem_image.mp he.1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp he.2 with ⟨b, _, hab⟩
      rw [Sym2.eq_iff] at hab; rcases hab with ⟨h1, _⟩ | ⟨rfl, rfl⟩
      · exact absurd h1.symm hxy
      · rfl
    have hic : (Sx ∩ Sy).card ≤ 1 := (Finset.card_le_card hinter).trans (by rw [Finset.card_singleton])
    have hu := Finset.card_union_add_card_inter Sx Sy
    have hle := Finset.card_le_card hsub
    omega
  -- List X = {x1, x2, x3, x4} with deg_X(x_i) <= 1 for i = 1, 2, 3!
  rcases card_finset_eq_four hX4 with ⟨u1, u2, u3, u4, h12, h13, h14, h23, h24, h34, hXeq⟩
  have horder : ∃ x1 x2 x3 x4 : Fin 10, x1 ∈ X ∧ x2 ∈ X ∧ x3 ∈ X ∧ x4 ∈ X ∧
      x1 ≠ x2 ∧ x1 ≠ x3 ∧ x1 ≠ x4 ∧ x2 ≠ x3 ∧ x2 ≠ x4 ∧ x3 ≠ x4 ∧
      (G.neighborFinset x1 ∩ X).card ≤ 1 ∧ (G.neighborFinset x2 ∩ X).card ≤ 1 ∧
      (G.neighborFinset x3 ∩ X).card ≤ 1 := by
    have hu1 : u1 ∈ X := hXeq ▸ by simp
    have hu2 : u2 ∈ X := hXeq ▸ by simp
    have hu3 : u3 ∈ X := hXeq ▸ by simp
    have hu4 : u4 ∈ X := hXeq ▸ by simp
    by_cases h1 : 2 ≤ (G.neighborFinset u1 ∩ X).card
    · exact ⟨u2, u3, u4, u1, hu2, hu3, hu4, hu1, h23, h24, h12.symm, h34, h13.symm, h14.symm,
        by by_contra h; exact hat_most_one_deg2 u1 hu1 u2 hu2 h12 h1 (by omega),
        by by_contra h; exact hat_most_one_deg2 u1 hu1 u3 hu3 h13 h1 (by omega),
        by by_contra h; exact hat_most_one_deg2 u1 hu1 u4 hu4 h14 h1 (by omega)⟩
    by_cases h2 : 2 ≤ (G.neighborFinset u2 ∩ X).card
    · exact ⟨u1, u3, u4, u2, hu1, hu3, hu4, hu2, h13, h14, h12, h34, h23.symm, h24.symm,
        by omega,
        by by_contra h; exact hat_most_one_deg2 u2 hu2 u3 hu3 h23 h2 (by omega),
        by by_contra h; exact hat_most_one_deg2 u2 hu2 u4 hu4 h24 h2 (by omega)⟩
    by_cases h3 : 2 ≤ (G.neighborFinset u3 ∩ X).card
    · exact ⟨u1, u2, u4, u3, hu1, hu2, hu4, hu3, h12, h14, h13, h24, h23, h34.symm,
        by omega, by omega,
        by by_contra h; exact hat_most_one_deg2 u3 hu3 u4 hu4 h34 h3 (by omega)⟩
    exact ⟨u1, u2, u3, u4, hu1, hu2, hu3, hu4, h12, h13, h14, h23, h24, h34, by omega, by omega, by omega⟩
  rcases horder with ⟨x1, x2, x3, x4, hx1, hx2, hx3, hx4, hx12, hx13, hx14, hx23, hx24, hx34, hd1, hd2, hd3⟩
  -- For any x ∈ X, N(x) ⊆ (N(x) ∩ A) ∪ (N(x) ∩ X), so deg_A(x) >= 5 - deg_X(x)!
  have hdegA : ∀ x ∈ X, 5 ≤ (G.neighborFinset x ∩ A).card + (G.neighborFinset x ∩ X).card := by
    intro x hx
    have hd5 : 5 ≤ G.degree x := deg_ge_5 hM x
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hd5
    have hsub : G.neighborFinset x ⊆ (G.neighborFinset x ∩ A) ∪ (G.neighborFinset x ∩ X) := by
      intro y hy
      by_cases hyA : y ∈ A
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hyA⟩)
      · have hyv : y ≠ v := fun h => by subst h; exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset y x).mpr ((G.mem_neighborFinset x y).mp hy).symm))
        exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [Finset.mem_insert, not_or]; exact ⟨hyv, hyA⟩⟩⟩)
    exact hd5.trans ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
  -- Helper: pick an edge in EA inside N_A(x) outside a forbidden set F of card < C(deg_A(x), 2) - 1!
  have hpick : ∀ x ∈ X, ∀ (F : Finset (Sym2 (Fin 10))),
      F.card < Nat.choose (G.neighborFinset x ∩ A).card 2 - 1 →
      ∃ a b : Fin 10, a ∈ A ∧ b ∈ A ∧ G.Adj x a ∧ G.Adj x b ∧ G.Adj a b ∧ s(a, b) ∈ EA ∧ s(a, b) ∉ F := by
    intro x _ F hF
    let S := G.neighborFinset x ∩ A
    let ES := EA.filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ S ∧ b ∈ S), fun _ _ => by simp [and_comm]⟩ e)
    have hES := hedg_in_S S Finset.inter_subset_right
    have hpos : 0 < (ES \ F).card := by
      have h1 : ES.card - F.card ≤ (ES \ F).card := Finset.le_card_sdiff F ES
      change Nat.choose S.card 2 - 1 ≤ ES.card at hES
      change F.card < Nat.choose S.card 2 - 1 at hF
      omega
    rcases Finset.card_pos.mp hpos with ⟨e, he⟩
    rw [Finset.mem_sdiff, Finset.mem_filter] at he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.lift_mk, decide_eq_true_eq] at he
      have ha := Finset.mem_inter.mp he.1.2.1
      have hb := Finset.mem_inter.mp he.1.2.2
      exact ⟨a, b, ha.2, hb.2, (G.mem_neighborFinset x a).mp ha.1, (G.mem_neighborFinset x b).mp hb.1,
        SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he.1.1).1, he.1.1, he.2⟩
  have hda4 : 3 ≤ (G.neighborFinset x4 ∩ A).card := by have := hdegA x4 hx4; have := hdegX_le x4 hx4; omega
  have hda3 : 4 ≤ (G.neighborFinset x3 ∩ A).card := by have := hdegA x3 hx3; omega
  have hda2 : 4 ≤ (G.neighborFinset x2 ∩ A).card := by have := hdegA x2 hx2; omega
  have hda1 : 4 ≤ (G.neighborFinset x1 ∩ A).card := by have := hdegA x1 hx1; omega
  have hch3_val : Nat.choose 3 2 = 3 := by decide
  have hch4_val : Nat.choose 4 2 = 6 := by decide
  have hch3 : 2 ≤ Nat.choose (G.neighborFinset x4 ∩ A).card 2 - 1 := by
    have := Nat.choose_le_choose 2 hda4; rw [hch3_val] at this; omega
  have hch4_3 : 5 ≤ Nat.choose (G.neighborFinset x3 ∩ A).card 2 - 1 := by
    have := Nat.choose_le_choose 2 hda3; rw [hch4_val] at this; omega
  have hch4_2 : 5 ≤ Nat.choose (G.neighborFinset x2 ∩ A).card 2 - 1 := by
    have := Nat.choose_le_choose 2 hda2; rw [hch4_val] at this; omega
  have hch4_1 : 5 ≤ Nat.choose (G.neighborFinset x1 ∩ A).card 2 - 1 := by
    have := Nat.choose_le_choose 2 hda1; rw [hch4_val] at this; omega
  rcases hpick x4 hx4 ∅ (by simp; omega) with ⟨a4, b4, _, _, hxa4, hxb4, hab4, he4, _⟩
  rcases hpick x3 hx3 {s(a4, b4)} (by simp; omega) with ⟨a3, b3, _, _, hxa3, hxb3, hab3, he3, hne3⟩
  rcases hpick x2 hx2 {s(a4, b4), s(a3, b3)} (by have := Finset.card_insert_le s(a4, b4) {s(a3, b3)}; rw [Finset.card_singleton] at this; omega) with
    ⟨a2, b2, _, _, hxa2, hxb2, hab2, he2, hne2⟩
  rcases hpick x1 hx1 {s(a4, b4), s(a3, b3), s(a2, b2)}
    (by have h1 := Finset.card_insert_le s(a4, b4) {s(a3, b3), s(a2, b2)}; have h2 := Finset.card_insert_le s(a3, b3) {s(a2, b2)}; rw [Finset.card_singleton] at h2; omega) with
    ⟨a1, b1, _, _, hxa1, hxb1, hab1, he1, hne1⟩
  let F4 : Finset (Sym2 (Fin 10)) := {s(a4, b4), s(a3, b3), s(a2, b2), s(a1, b1)}
  have hF4_le : F4.card ≤ 4 := by
    have h1 := Finset.card_insert_le s(a4, b4) {s(a3, b3), s(a2, b2), s(a1, b1)}
    have h2 := Finset.card_insert_le s(a3, b3) {s(a2, b2), s(a1, b1)}
    have h3 := Finset.card_insert_le s(a2, b2) {s(a1, b1)}
    rw [Finset.card_singleton] at h3; change ({s(a4, b4), s(a3, b3), s(a2, b2), s(a1, b1)} : Finset _).card ≤ 4; omega
  have hrem5 : 5 ≤ (EA \ F4).card := by
    have := Finset.le_card_sdiff F4 EA; omega
  have hrem_sub : ∀ e ∈ EA \ F4, ∃ u ∈ A, ∃ w ∈ A, u ≠ w ∧ e = s(u, w) := by
    intro e he; rw [Finset.mem_sdiff, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u w => simp only [Sym2.lift_mk, decide_eq_true_eq] at he; exact ⟨u, he.1.2.1, w, he.1.2.2, G.ne_of_adj he.1.1, rfl⟩
  rcases exists_two_matching_of_card5 G A hA5 (EA \ F4) hrem_sub hrem5 with
    ⟨c1, d1, c2, d2, hc1A, hd1A, hc2A, hd2A, _, hcd12, hcd13, hcd22, hcd23, _, hcd1_m, hcd2_m⟩
  have hcd1_adj : G.Adj c1 d1 := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hcd1_m).1).1
  have hcd2_adj : G.Adj c2 d2 := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hcd2_m).1).1
  have hcd1_nf : s(c1, d1) ∉ F4 := (Finset.mem_sdiff.mp hcd1_m).2
  have hcd2_nf : s(c2, d2) ∉ F4 := (Finset.mem_sdiff.mp hcd2_m).2
  have hx_notA : ∀ x ∈ X, ∀ a ∈ A, x ≠ a := fun x hx a ha h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem (h ▸ ha))
  have hx_notv : ∀ x ∈ X, x ≠ v := fun x hx h => (Finset.mem_sdiff.mp hx).2 (h ▸ Finset.mem_insert_self _ _)
  have hv_notA : ∀ a ∈ A, v ≠ a := fun a ha => G.ne_of_adj ((G.mem_neighborFinset v a).mp ha)
  have ha1A : a1 ∈ A := by have := (Finset.mem_filter.mp he1).2; simp only [Sym2.lift_mk, decide_eq_true_eq] at this; exact this.1
  have hb1A : b1 ∈ A := by have := (Finset.mem_filter.mp he1).2; simp only [Sym2.lift_mk, decide_eq_true_eq] at this; exact this.2
  have ha2A : a2 ∈ A := by have := (Finset.mem_filter.mp he2).2; simp only [Sym2.lift_mk, decide_eq_true_eq] at this; exact this.1
  have hb2A : b2 ∈ A := by have := (Finset.mem_filter.mp he2).2; simp only [Sym2.lift_mk, decide_eq_true_eq] at this; exact this.2
  have ha3A : a3 ∈ A := by have := (Finset.mem_filter.mp he3).2; simp only [Sym2.lift_mk, decide_eq_true_eq] at this; exact this.1
  have hb3A : b3 ∈ A := by have := (Finset.mem_filter.mp he3).2; simp only [Sym2.lift_mk, decide_eq_true_eq] at this; exact this.2
  have ha4A : a4 ∈ A := by have := (Finset.mem_filter.mp he4).2; simp only [Sym2.lift_mk, decide_eq_true_eq] at this; exact this.1
  have hb4A : b4 ∈ A := by have := (Finset.mem_filter.mp he4).2; simp only [Sym2.lift_mk, decide_eq_true_eq] at this; exact this.2
  simp only [F4, Finset.mem_insert, Finset.mem_singleton, not_or] at hne3 hne2 hne1 hcd1_nf hcd2_nf
  have h6 := packing_of_list hM
    [{x1, a1, b1}, {x2, a2, b2}, {x3, a3, b3}, {x4, a4, b4}, {v, c1, d1}, {v, c2, d2}]
    (by
      intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · exact isNClique3_triple hxa1 hab1 hxb1
      · exact isNClique3_triple hxa2 hab2 hxb2
      · exact isNClique3_triple hxa3 hab3 hxb3
      · exact isNClique3_triple hxa4 hab4 hxb4
      · exact isNClique3_triple ((G.mem_neighborFinset v c1).mp hc1A) hcd1_adj ((G.mem_neighborFinset v d1).mp hd1A)
      · exact isNClique3_triple ((G.mem_neighborFinset v c2).mp hc2A) hcd2_adj ((G.mem_neighborFinset v d2).mp hd2A))
    (by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h⟩
      · rintro t (rfl | rfl | rfl | rfl | rfl)
        · exact card_inter_apex_le_one hx12 (hx_notA x1 hx1 _ ha2A) (hx_notA x1 hx1 _ hb2A) (hx_notA x2 hx2 _ ha1A) (hx_notA x2 hx2 _ hb1A) hne1.2.2
        · exact card_inter_apex_le_one hx13 (hx_notA x1 hx1 _ ha3A) (hx_notA x1 hx1 _ hb3A) (hx_notA x3 hx3 _ ha1A) (hx_notA x3 hx3 _ hb1A) hne1.2.1
        · exact card_inter_apex_le_one hx14 (hx_notA x1 hx1 _ ha4A) (hx_notA x1 hx1 _ hb4A) (hx_notA x4 hx4 _ ha1A) (hx_notA x4 hx4 _ hb1A) hne1.1
        · exact card_inter_apex_le_one (hx_notv x1 hx1) (hx_notA x1 hx1 _ hc1A) (hx_notA x1 hx1 _ hd1A) (hv_notA _ ha1A) (hv_notA _ hb1A) (Ne.symm hcd1_nf.2.2.2)
        · exact card_inter_apex_le_one (hx_notv x1 hx1) (hx_notA x1 hx1 _ hc2A) (hx_notA x1 hx1 _ hd2A) (hv_notA _ ha1A) (hv_notA _ hb1A) (Ne.symm hcd2_nf.2.2.2)
      · rintro t (rfl | rfl | rfl | rfl)
        · exact card_inter_apex_le_one hx23 (hx_notA x2 hx2 _ ha3A) (hx_notA x2 hx2 _ hb3A) (hx_notA x3 hx3 _ ha2A) (hx_notA x3 hx3 _ hb2A) hne2.2
        · exact card_inter_apex_le_one hx24 (hx_notA x2 hx2 _ ha4A) (hx_notA x2 hx2 _ hb4A) (hx_notA x4 hx4 _ ha2A) (hx_notA x4 hx4 _ hb2A) hne2.1
        · exact card_inter_apex_le_one (hx_notv x2 hx2) (hx_notA x2 hx2 _ hc1A) (hx_notA x2 hx2 _ hd1A) (hv_notA _ ha2A) (hv_notA _ hb2A) (Ne.symm hcd1_nf.2.2.1)
        · exact card_inter_apex_le_one (hx_notv x2 hx2) (hx_notA x2 hx2 _ hc2A) (hx_notA x2 hx2 _ hd2A) (hv_notA _ ha2A) (hv_notA _ hb2A) (Ne.symm hcd2_nf.2.2.1)
      · rintro t (rfl | rfl | rfl)
        · exact card_inter_apex_le_one hx34 (hx_notA x3 hx3 _ ha4A) (hx_notA x3 hx3 _ hb4A) (hx_notA x4 hx4 _ ha3A) (hx_notA x4 hx4 _ hb3A) hne3
        · exact card_inter_apex_le_one (hx_notv x3 hx3) (hx_notA x3 hx3 _ hc1A) (hx_notA x3 hx3 _ hd1A) (hv_notA _ ha3A) (hv_notA _ hb3A) (Ne.symm hcd1_nf.2.1)
        · exact card_inter_apex_le_one (hx_notv x3 hx3) (hx_notA x3 hx3 _ hc2A) (hx_notA x3 hx3 _ hd2A) (hv_notA _ ha3A) (hv_notA _ hb3A) (Ne.symm hcd2_nf.2.1)
      · rintro t (rfl | rfl)
        · exact card_inter_apex_le_one (hx_notv x4 hx4) (hx_notA x4 hx4 _ hc1A) (hx_notA x4 hx4 _ hd1A) (hv_notA _ ha4A) (hv_notA _ hb4A) (Ne.symm hcd1_nf.1)
        · exact card_inter_apex_le_one (hx_notv x4 hx4) (hx_notA x4 hx4 _ hc2A) (hx_notA x4 hx4 _ hd2A) (hv_notA _ ha4A) (hv_notA _ hb4A) (Ne.symm hcd2_nf.1)
      · rintro t rfl
        exact card_inter_same_apex_le_one hcd12 hcd13 hcd22 hcd23)
  simp only [List.length_cons, List.length_nil] at h6
  omega

-- Helper: any 6-element Finset can be enumerated injectively from Fin 6, with 2 chosen elements first!
private lemma exists_fin6_emb_of_pair {S : Finset (Fin 10)} (hS : S.card = 6)
    {a b : Fin 10} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    ∃ f : Fin 6 → Fin 10, Function.Injective f ∧ Finset.univ.image f = S ∧ f 0 = a ∧ f 1 = b := by
  have hsub : ({a, b} : Finset (Fin 10)) ⊆ S := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl; exact ha; exact hb
  have h4 : (S \ {a, b}).card = 4 := by rw [Finset.card_sdiff_of_subset hsub, hS, Finset.card_pair hab]
  rcases card_finset_eq_four h4 with ⟨c, d, e, g, hcd, hce, hcg, hde, hdg, heg, heq⟩
  have hc : c ∈ S \ {a, b} := heq ▸ by simp
  have hd : d ∈ S \ {a, b} := heq ▸ by simp
  have he : e ∈ S \ {a, b} := heq ▸ by simp
  have hg : g ∈ S \ {a, b} := heq ▸ by simp
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc hd he hg
  let L : List (Fin 10) := [a, b, c, d, e, g]
  have hnd : L.Nodup := by
    simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hab, Ne.symm hc.2.1, Ne.symm hd.2.1, Ne.symm he.2.1, Ne.symm hg.2.1⟩,
      ⟨Ne.symm hc.2.2, Ne.symm hd.2.2, Ne.symm he.2.2, Ne.symm hg.2.2⟩, ⟨hcd, hce, hcg⟩, ⟨hde, hdg⟩, heg⟩
  let f : Fin 6 → Fin 10 := fun i => L[i.val]'(by simp [L])
  refine ⟨f, fn_of_nodup_list L rfl hnd, ?_, rfl, rfl⟩
  ext z; constructor
  · intro hz; rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
    fin_cases i <;> dsimp only [f, L]
    · exact ha
    · exact hb
    · exact hc.1
    · exact hd.1
    · exact he.1
    · exact hg.1
  · intro hz
    by_cases hza : z = a; exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hza.symm⟩
    by_cases hzb : z = b; exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, hzb.symm⟩
    have hz' : z ∈ S \ {a, b} := Finset.mem_sdiff.mpr ⟨hz, by simp [hza, hzb]⟩
    rw [heq] at hz'; simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
    rcases hz' with rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨4, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨5, Finset.mem_univ _, rfl⟩

private lemma exists_fin6_emb_of_four {S : Finset (Fin 10)} (hS : S.card = 6)
    {a b c d : Fin 10} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ f : Fin 6 → Fin 10, Function.Injective f ∧ Finset.univ.image f = S ∧
      f 0 = a ∧ f 1 = b ∧ f 2 = c ∧ f 3 = d := by
  have hsub : ({a, b, c, d} : Finset (Fin 10)) ⊆ S := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have h4c : ({a, b, c, d} : Finset (Fin 10)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  have h2 : (S \ {a, b, c, d}).card = 2 := by rw [Finset.card_sdiff_of_subset hsub, hS, h4c]
  rcases Finset.card_eq_two.mp h2 with ⟨e, g, heg, heq⟩
  have he : e ∈ S \ {a, b, c, d} := heq ▸ by simp
  have hg : g ∈ S \ {a, b, c, d} := heq ▸ by simp
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
    not_or, not_or, not_or] at he hg
  let L : List (Fin 10) := [a, b, c, d, e, g]
  have hnd : L.Nodup := by
    simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hab, hac, had, Ne.symm he.2.1, Ne.symm hg.2.1⟩,
      ⟨hbc, hbd, Ne.symm he.2.2.1, Ne.symm hg.2.2.1⟩, ⟨hcd, Ne.symm he.2.2.2.1, Ne.symm hg.2.2.2.1⟩,
      ⟨Ne.symm he.2.2.2.2, Ne.symm hg.2.2.2.2⟩, heg⟩
  let f : Fin 6 → Fin 10 := fun i => L[i.val]'(by simp [L])
  refine ⟨f, fn_of_nodup_list L rfl hnd, ?_, rfl, rfl, rfl, rfl⟩
  ext z; constructor
  · intro hz; rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
    fin_cases i <;> dsimp only [f, L]
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact he.1
    · exact hg.1
  · intro hz
    by_cases hza : z = a; exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hza.symm⟩
    by_cases hzb : z = b; exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, hzb.symm⟩
    by_cases hzc : z = c; exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, hzc.symm⟩
    by_cases hzd : z = d; exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, hzd.symm⟩
    have hz' : z ∈ S \ {a, b, c, d} := Finset.mem_sdiff.mpr ⟨hz, by simp [hza, hzb, hzc, hzd]⟩
    rw [heq] at hz'; simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
    rcases hz' with rfl | rfl
    · exact Finset.mem_image.mpr ⟨4, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨5, Finset.mem_univ _, rfl⟩

-- Helper: in a deg-5 closed neighborhood N[v], there exists a 4-packing!
-- More generally, given p != q in N[v], we can even avoid s(p, q) IF the <=1 missing edge is either s(p, q) or disjoint from {p, q}!
private lemma deg5_closed_4packing_avoid {k : ℕ} {G : SimpleGraph (Fin 10)} [DecidableRel G.Adj]
    (hM : MinimalHyp 10 G k) {v : Fin 10} (hdv : G.degree v = 5)
    {p q : Fin 10} (hp : p ∈ insert v (G.neighborFinset v)) (hq : q ∈ insert v (G.neighborFinset v))
    (hpq : p ≠ q)
    (hmiss : ∀ a b : Fin 10, a ∈ insert v (G.neighborFinset v) → b ∈ insert v (G.neighborFinset v) →
      a ≠ b → ¬ G.Adj a b → s(a, b) = s(p, q) ∨ (a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q)) :
    ∃ P : Finset (Finset (Fin 10)), IsPacking G P ∧ P.card = 4 ∧
      (∀ t ∈ P, t ⊆ insert v (G.neighborFinset v)) ∧ (∀ t ∈ P, ¬ (p ∈ t ∧ q ∈ t)) := by
  let Nv := insert v (G.neighborFinset v)
  have hNv6 : Nv.card = 6 := by rw [Finset.card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree, hdv]
  have hcl := card_missing_in_deg5_closed hM hdv
  let MN := (missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ Nv ∧ b ∈ Nv), fun _ _ => by simp [and_comm]⟩ e)
  have hMN_le1 : MN.card ≤ 1 := hcl
  have hex_f : ∃ f : Fin 6 → Fin 10, Function.Injective f ∧ Finset.univ.image f = Nv ∧
      f 0 = p ∧ f 1 = q ∧
      ∀ a b : Fin 6, a ≠ b → ¬ G.Adj (f a) (f b) → s(a, b) = s(0, 1) ∨ s(a, b) = s(2, 3) := by
    by_cases hMN : MN.Nonempty
    · rcases hMN with ⟨e, he⟩
      have hMN_eq : MN = {e} := Finset.eq_singleton_iff_unique_mem.mpr ⟨he, fun e' he' => by
        by_contra hne; have : ({e, e'} : Finset _).card ≤ MN.card := Finset.card_le_card (by intro x hx; simp at hx; rcases hx with rfl | rfl; exact he; exact he')
        rw [Finset.card_pair (Ne.symm hne)] at this; omega⟩
      induction e using Sym2.ind with
      | _ u w =>
        have he' := he; rw [Finset.mem_filter, mem_missingEdges] at he'
        simp only [Sym2.lift_mk, decide_eq_true_eq] at he'
        rcases hmiss u w he'.2.1 he'.2.2 he'.1.1 he'.1.2 with hsame | ⟨hup, huq, hwp, hwq⟩
        · rcases exists_fin6_emb_of_pair hNv6 hp hq hpq with ⟨f, hfi, hfim, hf0, hf1⟩
          refine ⟨f, hfi, hfim, hf0, hf1, fun a b hab hna => Or.inl ?_⟩
          have hmem : s(f a, f b) ∈ MN := Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨fun h => hab (hfi h), hna⟩,
            by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hfim ▸ Finset.mem_image_of_mem f (Finset.mem_univ _), hfim ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)⟩⟩
          rw [hMN_eq, Finset.mem_singleton, hsame, ← hf0, ← hf1, Sym2.eq_iff] at hmem
          rw [Sym2.eq_iff]; rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨hfi h1, hfi h2⟩
          · exact Or.inr ⟨hfi h1, hfi h2⟩
        · rcases exists_fin6_emb_of_four hNv6 hp hq he'.2.1 he'.2.2 hpq hup.symm hwp.symm huq.symm hwq.symm he'.1.1 with
            ⟨f, hfi, hfim, hf0, hf1, hf2, hf3⟩
          refine ⟨f, hfi, hfim, hf0, hf1, fun a b hab hna => Or.inr ?_⟩
          have hmem : s(f a, f b) ∈ MN := Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨fun h => hab (hfi h), hna⟩,
            by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hfim ▸ Finset.mem_image_of_mem f (Finset.mem_univ _), hfim ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)⟩⟩
          rw [hMN_eq, Finset.mem_singleton, ← hf2, ← hf3, Sym2.eq_iff] at hmem
          rw [Sym2.eq_iff]; rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨hfi h1, hfi h2⟩
          · exact Or.inr ⟨hfi h1, hfi h2⟩
    · rcases exists_fin6_emb_of_pair hNv6 hp hq hpq with ⟨f, hfi, hfim, hf0, hf1⟩
      refine ⟨f, hfi, hfim, hf0, hf1, fun a b hab hna => False.elim (hMN ⟨s(f a, f b), Finset.mem_filter.mpr
        ⟨mem_missingEdges.mpr ⟨fun h => hab (hfi h), hna⟩,
         by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hfim ▸ Finset.mem_image_of_mem f (Finset.mem_univ _), hfim ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)⟩⟩⟩)⟩
  rcases hex_f with ⟨f, hfi, hfim, hf0, hf1, hfmiss⟩
  have hpack := pack_from_fin6_emb (G := G) P6 valid_P6 f hfi
  have hall : ∀ t ∈ P6, G.Adj (f t.1) (f t.2.1) ∧ G.Adj (f t.1) (f t.2.2) ∧ G.Adj (f t.2.1) (f t.2.2) := by
    have hun01 : unusedInTriList P6 [(0, 1), (2, 3)] = true := by decide
    have hnd := (validTriList_sound P6 valid_P6).1
    intro t ht
    have htnd := hnd t ht
    have hnot : ∀ a b : Fin 6, (s(a, b) = s(t.1, t.2.1) ∨ s(a, b) = s(t.1, t.2.2) ∨ s(a, b) = s(t.2.1, t.2.2)) →
        a ≠ b → G.Adj (f a) (f b) := by
      intro a b hte hab
      by_contra hna
      rcases hfmiss a b hab hna with h01 | h23
      · simp only [unusedInTriList, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.all_eq_true] at hun01
        have hc := hun01.1 t ht; simp only [Bool.not_eq_true'] at hc
        rcases hte with h | h | h
        · exact eqPair_eq_false_iff.mp hc.1.1 (h01.symm.trans h)
        · exact eqPair_eq_false_iff.mp hc.2 (h01.symm.trans h)
        · exact eqPair_eq_false_iff.mp hc.1.2 (h01.symm.trans h)
      · simp only [unusedInTriList, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.all_eq_true] at hun01
        have hc := hun01.2 t ht; simp only [Bool.not_eq_true'] at hc
        rcases hte with h | h | h
        · exact eqPair_eq_false_iff.mp hc.1.1 (h23.symm.trans h)
        · exact eqPair_eq_false_iff.mp hc.2 (h23.symm.trans h)
        · exact eqPair_eq_false_iff.mp hc.1.2 (h23.symm.trans h)
    exact ⟨hnot t.1 t.2.1 (Or.inl rfl) htnd.1, hnot t.1 t.2.2 (Or.inr (Or.inl rfl)) htnd.2.1,
      hnot t.2.1 t.2.2 (Or.inr (Or.inr rfl)) htnd.2.2⟩
  have hfilt : (P6.filter (fun t => decide (G.Adj (f t.1) (f t.2.1) ∧ G.Adj (f t.1) (f t.2.2) ∧ G.Adj (f t.2.1) (f t.2.2)))) = P6 :=
    List.filter_eq_self.mpr (fun t ht => decide_eq_true (hall t ht))
  refine ⟨_, hpack.1, ?_, fun t ht => by change t ⊆ Nv; rw [← hfim]; exact hpack.2.2.1 t ht, fun t ht => ?_⟩
  · rw [hpack.2.1, hfilt]; decide
  · rw [← hf0, ← hf1]; exact hpack.2.2.2 0 1 (by decide) (by decide) t ht

-- Lemma 2 for n=10, deg 5: two non-adjacent deg-5 vertices with |N(v) ∩ N(w)| = 2!
private lemma no_minimal_10_deg5_s2 {k : ℕ} {G : SimpleGraph (Fin 10)} [DecidableRel G.Adj]
    (hM : MinimalHyp 10 G k) {v w : Fin 10} (hvw : v ≠ w) (hnadj : ¬ G.Adj v w)
    (hdv : G.degree v = 5) (hdw : G.degree w = 5)
    (hS2 : (G.neighborFinset v ∩ G.neighborFinset w).card = 2) : False := by
  let S := G.neighborFinset v ∩ G.neighborFinset w
  let A0 := G.neighborFinset v \ S
  let A1 := G.neighborFinset w \ S
  have hA0_3 : A0.card = 3 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, SimpleGraph.card_neighborFinset_eq_degree, hdv, hS2]
  have hA1_3 : A1.card = 3 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, SimpleGraph.card_neighborFinset_eq_degree, hdw, hS2]
  rcases Finset.card_eq_two.mp hS2 with ⟨s1, s2, hs12, hSeq0⟩
  have hSeq : S = {s1, s2} := hSeq0
  have hs1S : s1 ∈ S := hSeq ▸ by simp
  have hs2S : s2 ∈ S := hSeq ▸ by simp
  -- Bipartition L = insert v (insert s1 A1), R = univ \ L = insert w (insert s2 A0)!
  let L := insert v (insert s1 A1)
  have hL_not : v ∉ insert s1 A1 := by
    rw [Finset.mem_insert, not_or]
    refine ⟨(G.ne_of_adj ((G.mem_neighborFinset v s1).mp (Finset.mem_inter.mp hs1S).1)), fun h => ?_⟩
    exact hnadj ((G.mem_neighborFinset w v).mp (Finset.mem_sdiff.mp h).1).symm
  have hs1_notA1 : s1 ∉ A1 := fun h => (Finset.mem_sdiff.mp h).2 hs1S
  have hL5 : L.card = 5 := by rw [Finset.card_insert_of_notMem hL_not, Finset.card_insert_of_notMem hs1_notA1, hA1_3]
  have hR_eq : (Finset.univ : Finset (Fin 10)) \ L = insert w (insert s2 A0) := by
    have hdisj : Disjoint L (insert w (insert s2 A0)) := by
      rw [Finset.disjoint_left]; intro z hzL hzR
      simp only [L, Finset.mem_insert] at hzL hzR
      rcases hzL with hzv | hzs1 | hzA1 <;> rcases hzR with h1 | h2 | hzA0
      · exact hvw (hzv.symm.trans h1)
      · exact G.ne_of_adj ((G.mem_neighborFinset v s2).mp (Finset.mem_inter.mp hs2S).1) (hzv.symm.trans h2)
      · exact G.loopless.irrefl v ((G.mem_neighborFinset v v).mp (hzv ▸ (Finset.mem_sdiff.mp hzA0).1))
      · exact G.ne_of_adj ((G.mem_neighborFinset w s1).mp (Finset.mem_inter.mp hs1S).2) (h1.symm.trans hzs1)
      · exact hs12 (hzs1.symm.trans h2)
      · exact (Finset.mem_sdiff.mp hzA0).2 (hzs1 ▸ hs1S)
      · exact G.loopless.irrefl w ((G.mem_neighborFinset w w).mp (h1 ▸ (Finset.mem_sdiff.mp hzA1).1))
      · exact (Finset.mem_sdiff.mp hzA1).2 (h2 ▸ hs2S)
      · exact (Finset.mem_sdiff.mp hzA1).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hzA0).1, (Finset.mem_sdiff.mp hzA1).1⟩)
    have hR5 : (insert w (insert s2 A0)).card = 5 := by
      have hw_not : w ∉ insert s2 A0 := by
        rw [Finset.mem_insert, not_or]
        exact ⟨G.ne_of_adj ((G.mem_neighborFinset w s2).mp (Finset.mem_inter.mp hs2S).2),
          fun h => hnadj ((G.mem_neighborFinset v w).mp (Finset.mem_sdiff.mp h).1)⟩
      have hs2_not : s2 ∉ A0 := fun h => (Finset.mem_sdiff.mp h).2 hs2S
      rw [Finset.card_insert_of_notMem hw_not, Finset.card_insert_of_notMem hs2_not, hA0_3]
    have hsub : insert w (insert s2 A0) ⊆ Finset.univ \ L := by
      intro z hz; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => Finset.disjoint_left.mp hdisj h hz⟩
    have hc : (Finset.univ \ L).card = 5 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hL5]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  -- Internal edges of L <= (1 + 6) + (1 + 6) = 14 => k <= 6!
  have hk_le6 : k ≤ 6 := by
    have hbip := bipartition_lower hM L
    let EL4 := G.edgeFinset.filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ insert s1 A1 ∧ b ∈ insert s1 A1), fun _ _ => by simp [and_comm]⟩ e)
    let ER4 := G.edgeFinset.filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ insert s2 A0 ∧ b ∈ insert s2 A0), fun _ _ => by simp [and_comm]⟩ e)
    have hsub : internalEdges G L ⊆ (EL4 ∪ {s(v, s1)}) ∪ (ER4 ∪ {s(w, s2)}) := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_internalEdges] at he
        by_cases ha : a ∈ L
        · have hb : b ∈ L := he.2.mp ha
          apply Finset.mem_union_left
          simp only [L, Finset.mem_insert] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact absurd he.1 (G.loopless.irrefl _)
          · rcases hb with rfl | hbA1
            · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
            · exact absurd ((G.mem_neighborFinset a b).mpr he.1)
                (fun h => (Finset.mem_sdiff.mp hbA1).2 (Finset.mem_inter.mpr ⟨h, (Finset.mem_sdiff.mp hbA1).1⟩))
          · rcases ha with rfl | haA1
            · exact Finset.mem_union_right _ (by rw [Finset.mem_singleton]; exact Sym2.eq_swap)
            · exact absurd ((G.mem_neighborFinset b a).mpr he.1.symm)
                (fun h => (Finset.mem_sdiff.mp haA1).2 (Finset.mem_inter.mpr ⟨h, (Finset.mem_sdiff.mp haA1).1⟩))
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he.1,
              by simp only [Sym2.lift_mk, decide_eq_true_eq, Finset.mem_insert]; exact ⟨ha, hb⟩⟩)
        · have hb : b ∉ L := fun h => ha (he.2.mpr h)
          apply Finset.mem_union_right
          have haR : a ∈ Finset.univ \ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩
          have hbR : b ∈ Finset.univ \ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩
          rw [hR_eq] at haR hbR; simp only [Finset.mem_insert] at haR hbR
          rcases haR with rfl | haR <;> rcases hbR with rfl | hbR
          · exact absurd he.1 (G.loopless.irrefl _)
          · rcases hbR with rfl | hbA0
            · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
            · exact absurd ((G.mem_neighborFinset a b).mpr he.1)
                (fun h => (Finset.mem_sdiff.mp hbA0).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hbA0).1, h⟩))
          · rcases haR with rfl | haA0
            · exact Finset.mem_union_right _ (by rw [Finset.mem_singleton]; exact Sym2.eq_swap)
            · exact absurd ((G.mem_neighborFinset b a).mpr he.1.symm)
                (fun h => (Finset.mem_sdiff.mp haA0).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp haA0).1, h⟩))
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he.1,
              by simp only [Sym2.lift_mk, decide_eq_true_eq, Finset.mem_insert]; exact ⟨haR, hbR⟩⟩)
    have hEL4 : EL4.card ≤ 6 := by
      have h1 := card_edges_in_set_le_choose G (insert s1 A1)
      have hch4 : Nat.choose 4 2 = 6 := by decide
      rw [Finset.card_insert_of_notMem hs1_notA1, hA1_3, hch4] at h1; exact h1
    have hER4 : ER4.card ≤ 6 := by
      have hs2_not : s2 ∉ A0 := fun h => (Finset.mem_sdiff.mp h).2 hs2S
      have h1 := card_edges_in_set_le_choose G (insert s2 A0)
      have hch4 : Nat.choose 4 2 = 6 := by decide
      rw [Finset.card_insert_of_notMem hs2_not, hA0_3, hch4] at h1; exact h1
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (EL4 ∪ {s(v, s1)}) (ER4 ∪ {s(w, s2)})
    have h3 := Finset.card_union_le EL4 {s(v, s1)}
    have h4 := Finset.card_union_le ER4 {s(w, s2)}
    simp only [Finset.card_singleton] at h3 h4
    omega
  -- Now get 4-packing P0 in N[v] and 3-packing P1 in N[w] avoiding s(s1, s2)!
  let Nv := insert v (G.neighborFinset v)
  let Nw := insert w (G.neighborFinset w)
  have hNv6 : Nv.card = 6 := by rw [Finset.card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree, hdv]
  have hNw6 : Nw.card = 6 := by rw [Finset.card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree, hdw]
  -- P0: pick m0 (or any pair in Nv) as (0, 1) in P6!
  have hP0 : ∃ P0 : Finset (Finset (Fin 10)), IsPacking G P0 ∧ P0.card = 4 ∧ ∀ t ∈ P0, t ⊆ Nv := by
    let MN := (missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ Nv ∧ b ∈ Nv), fun _ _ => by simp [and_comm]⟩ e)
    have hMN_le1 : MN.card ≤ 1 := card_missing_in_deg5_closed hM hdv
    by_cases hMN : MN.Nonempty
    · rcases hMN with ⟨e, he⟩
      have hMN_eq : MN = {e} := Finset.eq_singleton_iff_unique_mem.mpr ⟨he, fun e' he' => by
        by_contra hne; have : ({e, e'} : Finset _).card ≤ MN.card := Finset.card_le_card (by intro x hx; simp at hx; rcases hx with rfl | rfl; exact he; exact he')
        rw [Finset.card_pair (Ne.symm hne)] at this; omega⟩
      induction e using Sym2.ind with
      | _ u z =>
        have he' := he; rw [Finset.mem_filter, mem_missingEdges] at he'
        simp only [Sym2.lift_mk, decide_eq_true_eq] at he'
        rcases deg5_closed_4packing_avoid hM hdv he'.2.1 he'.2.2 he'.1.1 (fun a b ha hb hab hna => Or.inl (by
          have hm : s(a, b) ∈ MN := Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨hab, hna⟩,
            by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨ha, hb⟩⟩
          rw [hMN_eq, Finset.mem_singleton] at hm; exact hm)) with ⟨P0, h1, h2, h3, _⟩
        exact ⟨P0, h1, h2, h3⟩
    · rcases deg5_closed_4packing_avoid hM hdv (Finset.mem_insert_of_mem (Finset.mem_inter.mp hs1S).1)
        (Finset.mem_insert_of_mem (Finset.mem_inter.mp hs2S).1) hs12 (fun a b ha hb hab hna => False.elim (hMN ⟨s(a, b),
          Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨hab, hna⟩, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨ha, hb⟩⟩⟩)) with
        ⟨P0, h1, h2, h3, _⟩
      exact ⟨P0, h1, h2, h3⟩
  -- P1: map Nw with 0 -> s1, 1 -> s2; P6 has 4 edge-disjoint triangles avoiding (0, 1); <= 1 missing edge in Nw kills <= 1 of them!
  rcases exists_fin6_emb_of_pair hNw6 (Finset.mem_insert_of_mem (Finset.mem_inter.mp hs1S).2)
    (Finset.mem_insert_of_mem (Finset.mem_inter.mp hs2S).2) hs12 with ⟨fw, hfwi, hfwim, hfw0, hfw1⟩
  have hP1_pack := pack_from_fin6_emb (G := G) P6 valid_P6 fw hfwi
  let L1_ok := P6.filter (fun t => decide (G.Adj (fw t.1) (fw t.2.1) ∧ G.Adj (fw t.1) (fw t.2.2) ∧ G.Adj (fw t.2.1) (fw t.2.2)))
  let P1 := (L1_ok.map (fun t => ({fw t.1, fw t.2.1, fw t.2.2} : Finset (Fin 10)))).toFinset
  have hP1_ge3 : 3 ≤ P1.card := by
    rw [hP1_pack.2.1]
    -- Count how many triangles in P6 fail! Each failing triangle contains a missing edge of Nw; since P6 is edge-disjoint, <= 1 fails!
    have hclw := card_missing_in_deg5_closed hM hdw
    let L1_bad := P6.filter (fun t => !decide (G.Adj (fw t.1) (fw t.2.1) ∧ G.Adj (fw t.1) (fw t.2.2) ∧ G.Adj (fw t.2.1) (fw t.2.2)))
    have hsum : L1_ok.length + L1_bad.length = P6.length := by
      have hlen : ∀ (L : List (Fin 6 × Fin 6 × Fin 6)) (p : Fin 6 × Fin 6 × Fin 6 → Bool),
          (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
        intro L p; induction L with
        | nil => simp
        | cons x xs ih => by_cases h : p x <;> simp [h] <;> omega
      exact hlen P6 _
    have hbad_le1 : L1_bad.length ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ L1_bad.length := by omega
      have hpw_bad : L1_bad.Pairwise (fun t u => (({t.1, t.2.1, t.2.2} : Finset (Fin 6)) ∩ {u.1, u.2.1, u.2.2}).card ≤ 1) :=
        (validTriList_sound P6 valid_P6).2.sublist List.filter_sublist
      let t1 := L1_bad[0]'(by omega)
      let t2 := L1_bad[1]'(by omega)
      have h12_inter : (({t1.1, t1.2.1, t1.2.2} : Finset (Fin 6)) ∩ {t2.1, t2.2.1, t2.2.2}).card ≤ 1 := by
        rw [List.pairwise_iff_getElem] at hpw_bad; exact hpw_bad 0 1 (by omega) (by omega) (by omega)
      have hex_m : ∀ t ∈ L1_bad, ∃ a b : Fin 6, a ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin 6)) ∧
          b ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin 6)) ∧ a ≠ b ∧ ¬ G.Adj (fw a) (fw b) := by
        intro t ht; rw [List.mem_filter] at ht
        have hnd := (validTriList_sound P6 valid_P6).1 t ht.1
        have hnot : ¬ (G.Adj (fw t.1) (fw t.2.1) ∧ G.Adj (fw t.1) (fw t.2.2) ∧ G.Adj (fw t.2.1) (fw t.2.2)) := by
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at ht; exact ht.2
        by_cases h1 : G.Adj (fw t.1) (fw t.2.1)
        · by_cases h2 : G.Adj (fw t.1) (fw t.2.2)
          · exact ⟨t.2.1, t.2.2, by simp, by simp, hnd.2.2, fun h3 => hnot ⟨h1, h2, h3⟩⟩
          · exact ⟨t.1, t.2.2, by simp, by simp, hnd.2.1, h2⟩
        · exact ⟨t.1, t.2.1, by simp, by simp, hnd.1, h1⟩
      rcases hex_m t1 (List.getElem_mem _) with ⟨a1, b1, ha1, hb1, hab1, hna1⟩
      rcases hex_m t2 (List.getElem_mem _) with ⟨a2, b2, ha2, hb2, hab2, hna2⟩
      have hne_e : s(fw a1, fw b1) ≠ s(fw a2, fw b2) := by
        intro heq; rw [Sym2.eq_iff] at heq
        have hsub : ({a1, b1} : Finset (Fin 6)) ⊆ ({t1.1, t1.2.1, t1.2.2} : Finset (Fin 6)) ∩ {t2.1, t2.2.1, t2.2.2} := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [Finset.mem_inter]
          rcases hz with rfl | rfl
          · exact ⟨ha1, by rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩; rw [hfwi h1]; exact ha2; rw [hfwi h1]; exact hb2⟩
          · exact ⟨hb1, by rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩; rw [hfwi h2]; exact hb2; rw [hfwi h2]; exact ha2⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair hab1] at this; omega
      have hsub2 : ({s(fw a1, fw b1), s(fw a2, fw b2)} : Finset (Sym2 (Fin 10))) ⊆
          (missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ Nw ∧ b ∈ Nw), fun _ _ => by simp [and_comm]⟩ e) := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨fun h => hab1 (hfwi h), hna1⟩,
            by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hfwim ▸ Finset.mem_image_of_mem fw (Finset.mem_univ _), hfwim ▸ Finset.mem_image_of_mem fw (Finset.mem_univ _)⟩⟩
        · exact Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨fun h => hab2 (hfwi h), hna2⟩,
            by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hfwim ▸ Finset.mem_image_of_mem fw (Finset.mem_univ _), hfwim ▸ Finset.mem_image_of_mem fw (Finset.mem_univ _)⟩⟩
      have hclw' : ((missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ Nw ∧ b ∈ Nw), fun _ _ => by simp [and_comm]⟩ e)).card ≤ 1 := hclw
      have := Finset.card_le_card hsub2; rw [Finset.card_pair hne_e] at this; omega
    have hP6_len : P6.length = 4 := by decide
    change 3 ≤ L1_ok.length
    omega
  rcases hP0 with ⟨P0, hP0_pack, hP0_4, hP0_sub⟩
  have hNvNw : Nv ∩ Nw = {s1, s2} := by
    rw [← hSeq]; ext z; simp only [Nv, Nw, S, Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hz1, rfl | hz2⟩
      · exact absurd rfl hvw
      · exact absurd ((G.mem_neighborFinset w z).mp hz2).symm hnadj
      · exact absurd ((G.mem_neighborFinset v z).mp hz1) hnadj
      · exact ⟨hz1, hz2⟩
    · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, Or.inr h2⟩
  have hcross : ∀ t1 ∈ P0, ∀ t2 ∈ P1, (t1 ∩ t2).card ≤ 1 := by
    intro t1 ht1 t2 ht2
    have hsub : t1 ∩ t2 ⊆ {s1, s2} := by
      rw [← hNvNw]; exact Finset.inter_subset_inter (hP0_sub t1 ht1) (hfwim ▸ hP1_pack.2.2.1 t2 ht2)
    have hnot_both : ¬ (s1 ∈ t2 ∧ s2 ∈ t2) := by
      rw [← hfw0, ← hfw1]; exact hP1_pack.2.2.2 0 1 (by decide) (by decide) t2 ht2
    by_contra hgt
    have heq : t1 ∩ t2 = {s1, s2} := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hs12]; omega)
    have hs1m : s1 ∈ t1 ∩ t2 := heq ▸ by simp
    have hs2m : s2 ∈ t1 ∩ t2 := heq ▸ by simp
    exact hnot_both ⟨(Finset.mem_inter.mp hs1m).2, (Finset.mem_inter.mp hs2m).2⟩
  rcases packing_union_of_edgeDisjoint hP0_pack hP1_pack.1 hcross with ⟨hUpack, hUcard⟩
  change (P0 ∪ P1).card = P0.card + P1.card at hUcard
  have := hM.hmax (P0 ∪ P1) hUpack
  omega

-- 5 explicit 3-packings on Fin 6 avoiding (0, 1) and (0, 2) with empty common edge intersection!
private def Q3_pack : List (List (Fin 6 × Fin 6 × Fin 6)) :=
  [[(0, 3, 4), (1, 2, 3), (1, 4, 5)],
   [(0, 4, 5), (1, 2, 5), (2, 3, 4)],
   [(0, 3, 5), (1, 3, 4), (2, 4, 5)],
   [(0, 3, 5), (1, 2, 3), (1, 4, 5)],
   [(0, 3, 5), (1, 2, 5), (2, 3, 4)]]

private lemma Q3_pack_valid :
    Q3_pack.all (fun Q => validTriList Q && decide (Q.length = 3) && unusedInTriList Q [(0, 1), (0, 2)]) = true := by decide

private lemma Q3_pack_avoid_any :
    ∀ a b : Fin 6, Q3_pack.any (fun Q => unusedInTriList Q [(0, 1), (0, 2), (a, b)]) = true := by decide

-- Lemma 3 for n=10, deg 5: two non-adjacent deg-5 vertices with |N(v) ∩ N(w)| = 3!
private lemma no_minimal_10_deg5_s3 {k : ℕ} {G : SimpleGraph (Fin 10)} [DecidableRel G.Adj]
    (hM : MinimalHyp 10 G k) {v w : Fin 10} (hvw : v ≠ w) (hnadj : ¬ G.Adj v w)
    (hdv : G.degree v = 5) (hdw : G.degree w = 5)
    (hS3 : (G.neighborFinset v ∩ G.neighborFinset w).card = 3) : False := by
  let S := G.neighborFinset v ∩ G.neighborFinset w
  let A0 := G.neighborFinset v \ S
  let A1 := G.neighborFinset w \ S
  have hA0_2 : A0.card = 2 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, SimpleGraph.card_neighborFinset_eq_degree, hdv, hS3]
  have hA1_2 : A1.card = 2 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, SimpleGraph.card_neighborFinset_eq_degree, hdw, hS3]
  rcases Finset.card_eq_three.mp hS3 with ⟨s1, s2, s3, hs12, hs13, hs23, hSeq0⟩
  have hSeq : S = {s1, s2, s3} := hSeq0
  rcases Finset.card_eq_two.mp hA0_2 with ⟨a0, b0, hab0, hA0eq⟩
  rcases Finset.card_eq_two.mp hA1_2 with ⟨a1, b1, hab1, hA1eq⟩
  have hs1S : s1 ∈ S := hSeq ▸ by simp
  have hs2S : s2 ∈ S := hSeq ▸ by simp
  have hs3S : s3 ∈ S := hSeq ▸ by simp
  have ha0 : a0 ∈ A0 := hA0eq ▸ by simp
  have hb0 : b0 ∈ A0 := hA0eq ▸ by simp
  have ha1 : a1 ∈ A1 := hA1eq ▸ by simp
  have hb1 : b1 ∈ A1 := hA1eq ▸ by simp
  -- Pairwise distinctness of {v, w, s1, s2, s3, a0, b0, a1, b1}:
  have hdisj_S_A0 : ∀ s ∈ S, ∀ a ∈ A0, s ≠ a := fun s hs a ha h => (Finset.mem_sdiff.mp ha).2 (h ▸ hs)
  have hdisj_S_A1 : ∀ s ∈ S, ∀ a ∈ A1, s ≠ a := fun s hs a ha h => (Finset.mem_sdiff.mp ha).2 (h ▸ hs)
  have hdisj_A0_A1 : ∀ a ∈ A0, ∀ b ∈ A1, a ≠ b := fun a ha b hb h =>
    (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp ha).1, h ▸ (Finset.mem_sdiff.mp hb).1⟩)
  have hv_ne_N : ∀ u ∈ G.neighborFinset v, v ≠ u := fun u hu => G.ne_of_adj ((G.mem_neighborFinset v u).mp hu)
  have hw_ne_N : ∀ u ∈ G.neighborFinset w, w ≠ u := fun u hu => G.ne_of_adj ((G.mem_neighborFinset w u).mp hu)
  have hv_ne_A1 : ∀ u ∈ A1, v ≠ u := fun u hu h => hnadj ((G.mem_neighborFinset w v).mp (h ▸ (Finset.mem_sdiff.mp hu).1)).symm
  have hw_ne_A0 : ∀ u ∈ A0, w ≠ u := fun u hu h => hnadj ((G.mem_neighborFinset v w).mp (h ▸ (Finset.mem_sdiff.mp hu).1))
  -- Bipartition bound for R_u = insert u S (u ∈ A0 ∪ A1):
  -- internalEdges G (insert u S) <= 15, AND if a missing edge lies inside R_u or inside univ \ R_u, it's <= 14!
  have hbip_Ru : ∀ u ∈ A0 ∪ A1,
      (internalEdges G (insert u S)).card ≤ 15 ∧
      (∀ x y : Fin 10, x ≠ y → ¬ G.Adj x y →
        ((x ∈ insert u S ∧ y ∈ insert u S) ∨ (x ∉ insert u S ∧ y ∉ insert u S ∧ x ≠ v ∧ x ≠ w ∧ y ≠ v ∧ y ≠ w)) →
        (internalEdges G (insert u S)).card ≤ 14) := by
    intro u hu
    let R := insert u S
    have hu_notS : u ∉ S := by
      rcases Finset.mem_union.mp hu with h | h <;> exact (Finset.mem_sdiff.mp h).2
    have hR4 : R.card = 4 := by rw [Finset.card_insert_of_notMem hu_notS, hS3]
    let L4 := ((Finset.univ : Finset (Fin 10)) \ R) \ {v, w}
    have hv_notR : v ∉ R := by
      rw [Finset.mem_insert, not_or]
      refine ⟨?_, fun h => G.loopless.irrefl v ((G.mem_neighborFinset v v).mp (Finset.mem_inter.mp h).1)⟩
      rcases Finset.mem_union.mp hu with h | h
      · exact (hv_ne_N u (Finset.mem_sdiff.mp h).1)
      · exact hv_ne_A1 u h
    have hw_notR : w ∉ R := by
      rw [Finset.mem_insert, not_or]
      refine ⟨?_, fun h => G.loopless.irrefl w ((G.mem_neighborFinset w w).mp (Finset.mem_inter.mp h).2)⟩
      rcases Finset.mem_union.mp hu with h | h
      · exact hw_ne_A0 u h
      · exact (hw_ne_N u (Finset.mem_sdiff.mp h).1)
    have hL4_card : L4.card = 4 := by
      have hvw_sub : ({v, w} : Finset (Fin 10)) ⊆ Finset.univ \ R := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by assumption⟩
      rw [Finset.card_sdiff_of_subset hvw_sub, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, hR4, Finset.card_pair hvw]
    let ER := G.edgeFinset.filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ R ∧ b ∈ R), fun _ _ => by simp [and_comm]⟩ e)
    let EL4 := G.edgeFinset.filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ L4 ∧ b ∈ L4), fun _ _ => by simp [and_comm]⟩ e)
    let Ev := (G.neighborFinset v \ R).image (fun z => s(v, z))
    let Ew := (G.neighborFinset w \ R).image (fun z => s(w, z))
    have hER_le6 : ER.card ≤ 6 := by
      have h1 := card_edges_in_set_le_choose G R
      have hch4 : Nat.choose 4 2 = 6 := by decide
      rw [hR4, hch4] at h1; exact h1
    have hEL4_le6 : EL4.card ≤ 6 := by
      have h1 := card_edges_in_set_le_choose G L4
      have hch4 : Nat.choose 4 2 = 6 := by decide
      rw [hL4_card, hch4] at h1; exact h1
    have hEvEw : Ev.card + Ew.card ≤ 3 := by
      have h1 : Ev.card ≤ (G.neighborFinset v \ R).card := Finset.card_image_le
      have h2 : Ew.card ≤ (G.neighborFinset w \ R).card := Finset.card_image_le
      rcases Finset.mem_union.mp hu with hu0 | hu1
      · have hs1 : R ⊆ G.neighborFinset v := by
          intro z hz; rw [Finset.mem_insert] at hz; rcases hz with rfl | hz; exact (Finset.mem_sdiff.mp hu0).1; exact (Finset.mem_inter.mp hz).1
        have hnv : (G.neighborFinset v \ R).card = 1 := by
          rw [Finset.card_sdiff_of_subset hs1, SimpleGraph.card_neighborFinset_eq_degree, hdv, hR4]
        have hnw : (G.neighborFinset w \ R).card ≤ 2 := by
          have hs2 : G.neighborFinset w \ R ⊆ G.neighborFinset w \ S :=
            Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert u S)
          exact (Finset.card_le_card hs2).trans (by rw [hA1_2])
        omega
      · have hs1 : R ⊆ G.neighborFinset w := by
          intro z hz; rw [Finset.mem_insert] at hz; rcases hz with rfl | hz; exact (Finset.mem_sdiff.mp hu1).1; exact (Finset.mem_inter.mp hz).2
        have hnw : (G.neighborFinset w \ R).card = 1 := by
          rw [Finset.card_sdiff_of_subset hs1, SimpleGraph.card_neighborFinset_eq_degree, hdw, hR4]
        have hnv : (G.neighborFinset v \ R).card ≤ 2 := by
          have hs2 : G.neighborFinset v \ R ⊆ G.neighborFinset v \ S :=
            Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert u S)
          exact (Finset.card_le_card hs2).trans (by rw [hA0_2])
        omega
    have hsub : internalEdges G R ⊆ (ER ∪ EL4) ∪ (Ev ∪ Ew) := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_internalEdges] at he
        by_cases ha : a ∈ R
        · have hb : b ∈ R := he.2.mp ha
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he.1,
            by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨ha, hb⟩⟩))
        · have hb : b ∉ R := fun h => ha (he.2.mpr h)
          by_cases hav : a = v
          · subst hav; exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨b, Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset a b).mpr he.1, hb⟩, rfl⟩))
          by_cases hbv : b = v
          · subst hbv; exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨a, Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset b a).mpr he.1.symm, ha⟩, Sym2.eq_swap⟩))
          by_cases haw : a = w
          · subst haw; exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨b, Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset a b).mpr he.1, hb⟩, rfl⟩))
          by_cases hbw : b = w
          · subst hbw; exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨a, Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset b a).mpr he.1.symm, ha⟩, Sym2.eq_swap⟩))
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he.1,
            by simp only [Sym2.lift_mk, decide_eq_true_eq]
               exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩, by simp [hav, haw]⟩,
                 Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩, by simp [hbv, hbw]⟩⟩⟩))
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (ER ∪ EL4) (Ev ∪ Ew)
    have h3 := Finset.card_union_le ER EL4
    have h4 := Finset.card_union_le Ev Ew
    refine ⟨by change (internalEdges G R).card ≤ 15; omega, fun x y hxy hna hloc => ?_⟩
    -- If missing edge s(x, y) is inside R or L4, ER.card <= 5 or EL4.card <= 5!
    have hdrop : ∀ T : Finset (Fin 10), T.card = 4 → x ∈ T → y ∈ T →
        (G.edgeFinset.filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ T ∧ b ∈ T), fun _ _ => by simp [and_comm]⟩ e)).card ≤ 5 := by
      intro T hT4 hxT hyT
      let ET := G.edgeFinset.filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ T ∧ b ∈ T), fun _ _ => by simp [and_comm]⟩ e)
      let g : Sym2 (Fin 10) → Finset (Fin 10) := Sym2.lift ⟨fun a b => {a, b}, fun _ _ => Finset.pair_comm _ _⟩
      have hsubT : ET.image g ⊆ (T.powersetCard 2).erase {x, y} := by
        intro s hs; rcases Finset.mem_image.mp hs with ⟨e, he, rfl⟩
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ a b =>
          simp only [Sym2.lift_mk, decide_eq_true_eq, g] at he ⊢
          refine Finset.mem_erase.mpr ⟨fun heq => ?_, Finset.mem_powersetCard.mpr ⟨by intro z hz; simp at hz; rcases hz with rfl | rfl; exact he.2.1; exact he.2.2, Finset.card_pair (G.ne_of_adj he.1)⟩⟩
          have hx : x ∈ ({a, b} : Finset (Fin 10)) := heq.symm ▸ by simp
          have hy : y ∈ ({a, b} : Finset (Fin 10)) := heq.symm ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact hxy rfl
          · exact hna he.1
          · exact hna he.1.symm
          · exact hxy rfl
      have hinj : Set.InjOn g (ET : Set (Sym2 (Fin 10))) := by
        intro e1 _ e2 _ heq
        induction e1 using Sym2.ind with | _ a b =>
        induction e2 using Sym2.ind with | _ c d =>
        simp only [g, Sym2.lift_mk] at heq
        have ha : a ∈ ({c, d} : Finset (Fin 10)) := heq ▸ by simp
        have hb : b ∈ ({c, d} : Finset (Fin 10)) := heq ▸ by simp
        have hc : c ∈ ({a, b} : Finset (Fin 10)) := heq.symm ▸ by simp
        have hd : d ∈ ({a, b} : Finset (Fin 10)) := heq.symm ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
        rw [Sym2.eq_iff]; grind
      have hle := Finset.card_le_card hsubT
      have hch4 : Nat.choose 4 2 = 6 := by decide
      rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_powersetCard.mpr ⟨by intro z hz; simp at hz; rcases hz with rfl | rfl; exact hxT; exact hyT, Finset.card_pair hxy⟩),
        Finset.card_powersetCard, hT4, hch4] at hle
      exact hle
    rcases hloc with ⟨hxR, hyR⟩ | ⟨hxR, hyR, hxv, hxw, hyv, hyw⟩
    · have h1' := hdrop R hR4 hxR hyR; change ER.card ≤ 5 at h1'; change (internalEdges G R).card ≤ 14; omega
    · have hxL : x ∈ L4 := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxR⟩, by simp [hxv, hxw]⟩
      have hyL : y ∈ L4 := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyR⟩, by simp [hyv, hyw]⟩
      have h1' := hdrop L4 hL4_card hxL hyL; change EL4.card ≤ 5 at h1'; change (internalEdges G R).card ≤ 14; omega
  have hk_le7 : k ≤ 7 := by
    have h1 := bipartition_lower hM (insert a0 S)
    have h2 := (hbip_Ru a0 (Finset.mem_union_left _ ha0)).1
    omega
  -- Case split: k <= 6 vs k = 7!
  by_cases hk6 : k ≤ 6
  · -- Construct 4-packing P0 in N[v] avoiding some edge s(p, q) of S, and 3-packing P1 in N[w] avoiding s(r, p), s(r, q)!
    let Nv := insert v (G.neighborFinset v)
    let Nw := insert w (G.neighborFinset w)
    have hNv6 : Nv.card = 6 := by rw [Finset.card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree, hdv]
    have hNw6 : Nw.card = 6 := by rw [Finset.card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree, hdw]
    let MNv := (missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ Nv ∧ b ∈ Nv), fun _ _ => by simp [and_comm]⟩ e)
    have hMNv_le1 : MNv.card ≤ 1 := card_missing_in_deg5_closed hM hdv
    -- Pick ordering (p, q, r) of S so that the <=1 missing edge in N[v] is either s(p, q) or disjoint from {p, q}!
    have hpick_pqr : ∃ p q r : Fin 10, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ S = {p, q, r} ∧
        ∀ a b : Fin 10, a ∈ Nv → b ∈ Nv → a ≠ b → ¬ G.Adj a b →
          s(a, b) = s(p, q) ∨ (a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q) := by
      by_cases hMN : MNv.Nonempty
      · rcases hMN with ⟨e, he⟩
        have hMN_eq : MNv = {e} := Finset.eq_singleton_iff_unique_mem.mpr ⟨he, fun e' he' => by
          by_contra hne; have : ({e, e'} : Finset _).card ≤ MNv.card := Finset.card_le_card (by intro x hx; simp at hx; rcases hx with rfl | rfl; exact he; exact he')
          rw [Finset.card_pair (Ne.symm hne)] at this; omega⟩
        induction e using Sym2.ind with
        | _ u z =>
          have honly : ∀ a b : Fin 10, a ∈ Nv → b ∈ Nv → a ≠ b → ¬ G.Adj a b → s(a, b) = s(u, z) := fun a b ha hb hab hna => by
            have hm : s(a, b) ∈ MNv := Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨hab, hna⟩,
              by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨ha, hb⟩⟩
            rw [hMN_eq, Finset.mem_singleton] at hm; exact hm
          have hfin : ∀ p q r : Fin 10, p ≠ q → p ≠ r → q ≠ r → S = {p, q, r} →
              (s(u, z) = s(p, q) ∨ (u ≠ p ∧ u ≠ q ∧ z ≠ p ∧ z ≠ q)) →
              ∃ p' q' r' : Fin 10, p' ≠ q' ∧ p' ≠ r' ∧ q' ≠ r' ∧ S = {p', q', r'} ∧
                ∀ a b : Fin 10, a ∈ Nv → b ∈ Nv → a ≠ b → ¬ G.Adj a b →
                  s(a, b) = s(p', q') ∨ (a ≠ p' ∧ a ≠ q' ∧ b ≠ p' ∧ b ≠ q') := by
            intro p q r h1 h2 h3 hS hok
            refine ⟨p, q, r, h1, h2, h3, hS, fun a b ha hb hab hna => ?_⟩
            have hsu := honly a b ha hb hab hna
            rcases hok with hsame | hdisj
            · exact Or.inl (hsu.trans hsame)
            · right; rw [Sym2.eq_iff] at hsu; rcases hsu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> grind
          by_cases h1 : s(u, z) = s(s1, s2) ∨ (u ≠ s1 ∧ u ≠ s2 ∧ z ≠ s1 ∧ z ≠ s2)
          · exact hfin s1 s2 s3 hs12 hs13 hs23 hSeq h1
          by_cases h2 : s(u, z) = s(s1, s3) ∨ (u ≠ s1 ∧ u ≠ s3 ∧ z ≠ s1 ∧ z ≠ s3)
          · exact hfin s1 s3 s2 hs13 hs12 hs23.symm (by rw [hSeq]; ext x; simp; grind) h2
          exact hfin s2 s3 s1 hs23 hs12.symm hs13.symm (by rw [hSeq]; ext x; simp; grind) (by
            simp only [not_or, not_and_or, not_ne_iff, Sym2.eq_iff] at h1 h2 ⊢; grind)
      · exact ⟨s1, s2, s3, hs12, hs13, hs23, hSeq, fun a b ha hb hab hna => False.elim (hMN ⟨s(a, b),
          Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨hab, hna⟩, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨ha, hb⟩⟩⟩)⟩
    rcases hpick_pqr with ⟨p, q, r, hpq, hpr, hqr, hSpqr, hmiss_v⟩
    have hpS : p ∈ S := hSpqr ▸ by simp
    have hqS : q ∈ S := hSpqr ▸ by simp
    have hrS : r ∈ S := hSpqr ▸ by simp
    rcases deg5_closed_4packing_avoid hM hdv (Finset.mem_insert_of_mem (Finset.mem_inter.mp hpS).1)
      (Finset.mem_insert_of_mem (Finset.mem_inter.mp hqS).1) hpq hmiss_v with ⟨P0, hP0_pack, hP0_4, hP0_sub, hP0_no_pq⟩
    -- Build f : Fin 6 → Fin 10 on Nw with f 0 = r, f 1 = p, f 2 = q!
    have hsub3 : ({r, p, q} : Finset (Fin 10)) ⊆ Nw := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mp hrS).2
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mp hpS).2
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mp hqS).2
    have hrem3 : (Nw \ {r, p, q}).card = 3 := by
      rw [Finset.card_sdiff_of_subset hsub3, hNw6,
        Finset.card_insert_of_notMem (by simp [hpr.symm, hqr.symm]), Finset.card_pair hpq]
    rcases Finset.card_eq_three.mp hrem3 with ⟨d1, d2, d3, hd12, hd13, hd23, hrem_eq⟩
    have hd1m : d1 ∈ Nw \ {r, p, q} := hrem_eq ▸ by simp
    have hd1Nw : d1 ∈ Nw := (Finset.mem_sdiff.mp hd1m).1
    have hd1_not : d1 ≠ r ∧ d1 ≠ p ∧ d1 ≠ q := by
      have h := (Finset.mem_sdiff.mp hd1m).2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
    rcases exists_fin6_emb_of_four hNw6 (Finset.mem_insert_of_mem (Finset.mem_inter.mp hrS).2)
      (Finset.mem_insert_of_mem (Finset.mem_inter.mp hpS).2) (Finset.mem_insert_of_mem (Finset.mem_inter.mp hqS).2)
      hd1Nw hpr.symm hqr.symm hd1_not.1.symm hpq hd1_not.2.1.symm hd1_not.2.2.symm with
      ⟨fw, hfwi, hfwim, hfw0, hfw1, hfw2, _⟩
    -- Find the <=1 missing edge (a, b) in Fin 6 for fw, and pick Q ∈ Q3_pack avoiding (0, 1), (0, 2), (a, b)!
    let MNw := (missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ Nw ∧ b ∈ Nw), fun _ _ => by simp [and_comm]⟩ e)
    have hMNw_le1 : MNw.card ≤ 1 := card_missing_in_deg5_closed hM hdw
    have hex_ab : ∃ a b : Fin 6, ∀ x y : Fin 6, x ≠ y → ¬ G.Adj (fw x) (fw y) → s(x, y) = s(a, b) := by
      by_cases hMN : MNw.Nonempty
      · rcases hMN with ⟨e, he⟩
        have hMN_eq : MNw = {e} := Finset.eq_singleton_iff_unique_mem.mpr ⟨he, fun e' he' => by
          by_contra hne; have : ({e, e'} : Finset _).card ≤ MNw.card := Finset.card_le_card (by intro x hx; simp at hx; rcases hx with rfl | rfl; exact he; exact he')
          rw [Finset.card_pair (Ne.symm hne)] at this; omega⟩
        induction e using Sym2.ind with
        | _ u z =>
          have he' := he; rw [Finset.mem_filter, mem_missingEdges] at he'
          simp only [Sym2.lift_mk, decide_eq_true_eq] at he'
          rw [← hfwim] at he'
          rcases Finset.mem_image.mp he'.2.1 with ⟨a, _, rfl⟩
          rcases Finset.mem_image.mp he'.2.2 with ⟨b, _, rfl⟩
          refine ⟨a, b, fun x y hxy hna => ?_⟩
          have hm : s(fw x, fw y) ∈ MNw := Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨fun h => hxy (hfwi h), hna⟩,
            by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hfwim ▸ Finset.mem_image_of_mem fw (Finset.mem_univ _), hfwim ▸ Finset.mem_image_of_mem fw (Finset.mem_univ _)⟩⟩
          rw [hMN_eq, Finset.mem_singleton, Sym2.eq_iff] at hm
          rw [Sym2.eq_iff]; rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨hfwi h1, hfwi h2⟩
          · exact Or.inr ⟨hfwi h1, hfwi h2⟩
      · exact ⟨0, 1, fun x y hxy hna => False.elim (hMN ⟨s(fw x, fw y), Finset.mem_filter.mpr
          ⟨mem_missingEdges.mpr ⟨fun h => hxy (hfwi h), hna⟩,
           by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hfwim ▸ Finset.mem_image_of_mem fw (Finset.mem_univ _), hfwim ▸ Finset.mem_image_of_mem fw (Finset.mem_univ _)⟩⟩⟩)⟩
    rcases hex_ab with ⟨a, b, hab_miss⟩
    have hQex := List.any_eq_true.mp (Q3_pack_avoid_any a b)
    rcases hQex with ⟨Q, hQmem, hQun⟩
    have hQv := List.all_eq_true.mp Q3_pack_valid Q hQmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hQv
    have hP1_pack := pack_from_fin6_emb (G := G) Q hQv.1.1 fw hfwi
    have hQall : ∀ t ∈ Q, G.Adj (fw t.1) (fw t.2.1) ∧ G.Adj (fw t.1) (fw t.2.2) ∧ G.Adj (fw t.2.1) (fw t.2.2) := by
      have hnd := (validTriList_sound Q hQv.1.1).1
      intro t ht
      have htnd := hnd t ht
      simp only [unusedInTriList, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.all_eq_true] at hQun
      have hc := hQun.2.2 t ht; simp only [Bool.not_eq_true'] at hc
      refine ⟨?_, ?_, ?_⟩
      · by_contra hna; exact eqPair_eq_false_iff.mp hc.1.1 (hab_miss t.1 t.2.1 htnd.1 hna).symm
      · by_contra hna; exact eqPair_eq_false_iff.mp hc.2 (hab_miss t.1 t.2.2 htnd.2.1 hna).symm
      · by_contra hna; exact eqPair_eq_false_iff.mp hc.1.2 (hab_miss t.2.1 t.2.2 htnd.2.2 hna).symm
    have hQfilt : (Q.filter (fun t => decide (G.Adj (fw t.1) (fw t.2.1) ∧ G.Adj (fw t.1) (fw t.2.2) ∧ G.Adj (fw t.2.1) (fw t.2.2)))) = Q :=
      List.filter_eq_self.mpr (fun t ht => decide_eq_true (hQall t ht))
    let P1 := ((Q.filter (fun t => decide (G.Adj (fw t.1) (fw t.2.1) ∧ G.Adj (fw t.1) (fw t.2.2) ∧ G.Adj (fw t.2.1) (fw t.2.2)))).map
      (fun t => ({fw t.1, fw t.2.1, fw t.2.2} : Finset (Fin 10)))).toFinset
    have hP1_3 : P1.card = 3 := by rw [hP1_pack.2.1, hQfilt, hQv.1.2]
    have hNvNw : Nv ∩ Nw = {p, q, r} := by
      rw [← hSpqr]; ext z; simp only [Nv, Nw, S, Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hz1, rfl | hz2⟩
        · exact absurd rfl hvw
        · exact absurd ((G.mem_neighborFinset w z).mp hz2).symm hnadj
        · exact absurd ((G.mem_neighborFinset v z).mp hz1) hnadj
        · exact ⟨hz1, hz2⟩
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, Or.inr h2⟩
    have hQ_un01 : unusedInTriList Q [(0, 1)] = true := by
      have h := hQv.2; simp only [unusedInTriList, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h ⊢; exact h.1
    have hQ_un02 : unusedInTriList Q [(0, 2)] = true := by
      have h := hQv.2; simp only [unusedInTriList, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h ⊢; exact h.2
    have hcross : ∀ t1 ∈ P0, ∀ t2 ∈ P1, (t1 ∩ t2).card ≤ 1 := by
      intro t1 ht1 t2 ht2
      apply card_inter_triple_le_one
      intro x hx y hy hxy hx2 hy2
      have hxS : x ∈ ({p, q, r} : Finset (Fin 10)) := by
        rw [← hNvNw]; exact Finset.mem_inter.mpr ⟨hP0_sub t1 ht1 hx, hfwim ▸ hP1_pack.2.2.1 t2 ht2 hx2⟩
      have hyS : y ∈ ({p, q, r} : Finset (Fin 10)) := by
        rw [← hNvNw]; exact Finset.mem_inter.mpr ⟨hP0_sub t1 ht1 hy, hfwim ▸ hP1_pack.2.2.1 t2 ht2 hy2⟩
      have hno_rp : ¬ (r ∈ t2 ∧ p ∈ t2) := by rw [← hfw0, ← hfw1]; exact hP1_pack.2.2.2 0 1 (by decide) hQ_un01 t2 ht2
      have hno_rq : ¬ (r ∈ t2 ∧ q ∈ t2) := by rw [← hfw0, ← hfw2]; exact hP1_pack.2.2.2 0 2 (by decide) hQ_un02 t2 ht2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxS hyS
      rcases hxS with rfl | rfl | rfl <;> rcases hyS with rfl | rfl | rfl
      · exact hxy rfl
      · exact hP0_no_pq t1 ht1 ⟨hx, hy⟩
      · exact hno_rp ⟨hy2, hx2⟩
      · exact hP0_no_pq t1 ht1 ⟨hy, hx⟩
      · exact hxy rfl
      · exact hno_rq ⟨hy2, hx2⟩
      · exact hno_rp ⟨hx2, hy2⟩
      · exact hno_rq ⟨hx2, hy2⟩
      · exact hxy rfl
    rcases packing_union_of_edgeDisjoint hP0_pack hP1_pack.1 hcross with ⟨hUpack, hUcard⟩
    change (P0 ∪ P1).card = P0.card + P1.card at hUcard
    have := hM.hmax (P0 ∪ P1) hUpack
    omega
  -- Now k = 7! Every pair of distinct vertices in S ∪ A0 ∪ A1 MUST be adjacent (else some R_u gives <= 14 => k <= 6)!
  have hk7 : k = 7 := by omega
  have hall_adj : ∀ x y : Fin 10, x ∈ S ∪ A0 ∪ A1 → y ∈ S ∪ A0 ∪ A1 → x ≠ y → G.Adj x y := by
    intro x y hx hy hxy
    by_contra hna
    have hkill : ∀ u ∈ A0 ∪ A1,
        ((x ∈ insert u S ∧ y ∈ insert u S) ∨ (x ∉ insert u S ∧ y ∉ insert u S ∧ x ≠ v ∧ x ≠ w ∧ y ≠ v ∧ y ≠ w)) → False := by
      intro u hu hloc
      have h1 := bipartition_lower hM (insert u S)
      have h2 := (hbip_Ru u hu).2 x y hxy hna hloc
      omega
    have hnotvw : ∀ z ∈ S ∪ A0 ∪ A1, z ≠ v ∧ z ≠ w := by
      intro z hz; rcases Finset.mem_union.mp hz with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact ⟨(hv_ne_N z (Finset.mem_inter.mp h).1).symm, (hw_ne_N z (Finset.mem_inter.mp h).2).symm⟩
        · exact ⟨(hv_ne_N z (Finset.mem_sdiff.mp h).1).symm, (hw_ne_A0 z h).symm⟩
      · exact ⟨(hv_ne_A1 z h).symm, (hw_ne_N z (Finset.mem_sdiff.mp h).1).symm⟩
    have hxv := (hnotvw x hx).1; have hxw := (hnotvw x hx).2
    have hyv := (hnotvw y hy).1; have hyw := (hnotvw y hy).2
    rcases Finset.mem_union.mp hx with hx1 | hxA1 <;> rcases Finset.mem_union.mp hy with hy1 | hyA1
    · rcases Finset.mem_union.mp hx1 with hxS | hxA0 <;> rcases Finset.mem_union.mp hy1 with hyS | hyA0
      · exact hkill a0 (Finset.mem_union_left _ ha0) (Or.inl ⟨Finset.mem_insert_of_mem hxS, Finset.mem_insert_of_mem hyS⟩)
      · exact hkill y (Finset.mem_union_left _ hyA0) (Or.inl ⟨Finset.mem_insert_of_mem hxS, Finset.mem_insert_self _ _⟩)
      · exact hkill x (Finset.mem_union_left _ hxA0) (Or.inl ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hyS⟩)
      · exact hkill a1 (Finset.mem_union_right _ ha1) (Or.inr ⟨by rw [Finset.mem_insert, not_or]; exact ⟨hdisj_A0_A1 x hxA0 a1 ha1, (Finset.mem_sdiff.mp hxA0).2⟩,
          by rw [Finset.mem_insert, not_or]; exact ⟨hdisj_A0_A1 y hyA0 a1 ha1, (Finset.mem_sdiff.mp hyA0).2⟩, hxv, hxw, hyv, hyw⟩)
    · rcases Finset.mem_union.mp hx1 with hxS | hxA0
      · exact hkill y (Finset.mem_union_right _ hyA1) (Or.inl ⟨Finset.mem_insert_of_mem hxS, Finset.mem_insert_self _ _⟩)
      · -- x ∈ A0, y ∈ A1: pick the OTHER element u ∈ A0 \ {x}!
        have hu : ∃ u ∈ A0, u ≠ x := by
          rw [hA0eq] at hxA0; simp only [Finset.mem_insert, Finset.mem_singleton] at hxA0
          rcases hxA0 with rfl | rfl; exact ⟨b0, hb0, hab0.symm⟩; exact ⟨a0, ha0, hab0⟩
        rcases hu with ⟨u, huA0, hux⟩
        exact hkill u (Finset.mem_union_left _ huA0) (Or.inr ⟨by rw [Finset.mem_insert, not_or]; exact ⟨hux.symm, (Finset.mem_sdiff.mp hxA0).2⟩,
          by rw [Finset.mem_insert, not_or]; exact ⟨(hdisj_A0_A1 u huA0 y hyA1).symm, (Finset.mem_sdiff.mp hyA1).2⟩, hxv, hxw, hyv, hyw⟩)
    · rcases Finset.mem_union.mp hy1 with hyS | hyA0
      · exact hkill x (Finset.mem_union_right _ hxA1) (Or.inl ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hyS⟩)
      · have hu : ∃ u ∈ A0, u ≠ y := by
          rw [hA0eq] at hyA0; simp only [Finset.mem_insert, Finset.mem_singleton] at hyA0
          rcases hyA0 with rfl | rfl; exact ⟨b0, hb0, hab0.symm⟩; exact ⟨a0, ha0, hab0⟩
        rcases hu with ⟨u, huA0, huy⟩
        exact hkill u (Finset.mem_union_left _ huA0) (Or.inr ⟨by rw [Finset.mem_insert, not_or]; exact ⟨(hdisj_A0_A1 u huA0 x hxA1).symm, (Finset.mem_sdiff.mp hxA1).2⟩,
          by rw [Finset.mem_insert, not_or]; exact ⟨huy.symm, (Finset.mem_sdiff.mp hyA0).2⟩, hxv, hxw, hyv, hyw⟩)
    · exact hkill a0 (Finset.mem_union_left _ ha0) (Or.inr ⟨by rw [Finset.mem_insert, not_or]; exact ⟨(hdisj_A0_A1 a0 ha0 x hxA1).symm, (Finset.mem_sdiff.mp hxA1).2⟩,
        by rw [Finset.mem_insert, not_or]; exact ⟨(hdisj_A0_A1 a0 ha0 y hyA1).symm, (Finset.mem_sdiff.mp hyA1).2⟩, hxv, hxw, hyv, hyw⟩)
  -- Explicit 8-packing on {v, w, s1, s2, s3, a0, b0, a1, b1}!
  have hmemU : ∀ z, z ∈ ({s1, s2, s3, a0, b0, a1, b1} : Finset (Fin 10)) → z ∈ S ∪ A0 ∪ A1 := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hs1S)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hs2S)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hs3S)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ ha0)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hb0)
    · exact Finset.mem_union_right _ ha1
    · exact Finset.mem_union_right _ hb1
  -- Embed Fin 9 -> {v, w, s1, s2, s3, a0, b0, a1, b1} and check the 8-packing via validTriList!
  let L9 : List (Fin 10) := [v, w, s1, s2, s3, a0, b0, a1, b1]
  have hnd9 : L9.Nodup := by
    simp only [L9, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hvw, hv_ne_N _ (Finset.mem_inter.mp hs1S).1, hv_ne_N _ (Finset.mem_inter.mp hs2S).1,
        hv_ne_N _ (Finset.mem_inter.mp hs3S).1, hv_ne_N _ (Finset.mem_sdiff.mp ha0).1,
        hv_ne_N _ (Finset.mem_sdiff.mp hb0).1, hv_ne_A1 _ ha1, hv_ne_A1 _ hb1⟩,
      ⟨hw_ne_N _ (Finset.mem_inter.mp hs1S).2, hw_ne_N _ (Finset.mem_inter.mp hs2S).2,
        hw_ne_N _ (Finset.mem_inter.mp hs3S).2, hw_ne_A0 _ ha0, hw_ne_A0 _ hb0,
        hw_ne_N _ (Finset.mem_sdiff.mp ha1).1, hw_ne_N _ (Finset.mem_sdiff.mp hb1).1⟩,
      ⟨hs12, hs13, hdisj_S_A0 _ hs1S _ ha0, hdisj_S_A0 _ hs1S _ hb0, hdisj_S_A1 _ hs1S _ ha1, hdisj_S_A1 _ hs1S _ hb1⟩,
      ⟨hs23, hdisj_S_A0 _ hs2S _ ha0, hdisj_S_A0 _ hs2S _ hb0, hdisj_S_A1 _ hs2S _ ha1, hdisj_S_A1 _ hs2S _ hb1⟩,
      ⟨hdisj_S_A0 _ hs3S _ ha0, hdisj_S_A0 _ hs3S _ hb0, hdisj_S_A1 _ hs3S _ ha1, hdisj_S_A1 _ hs3S _ hb1⟩,
      ⟨hab0, hdisj_A0_A1 _ ha0 _ ha1, hdisj_A0_A1 _ ha0 _ hb1⟩,
      ⟨hdisj_A0_A1 _ hb0 _ ha1, hdisj_A0_A1 _ hb0 _ hb1⟩, hab1⟩
  let f9 : Fin 9 → Fin 10 := fun i => L9[i.val]'(by simp [L9])
  have hf9_inj : Function.Injective f9 := fn_of_nodup_list L9 rfl hnd9
  let L8 : List (Fin 9 × Fin 9 × Fin 9) :=
    [(0, 2, 3), (0, 4, 5), (1, 2, 4), (1, 3, 7), (2, 5, 6), (2, 7, 8), (3, 4, 6), (3, 5, 8)]
  have hval8 : validTriList L8 = true := by decide
  have hsound8 := validTriList_sound L8 hval8
  have hadj_K7 : ∀ x y, x ∈ ({s1, s2, s3, a0, b0, a1, b1} : Finset (Fin 10)) →
      y ∈ ({s1, s2, s3, a0, b0, a1, b1} : Finset (Fin 10)) → x ≠ y → G.Adj x y :=
    fun x y hx hy hne => hall_adj x y (hmemU x hx) (hmemU y hy) hne
  have hcliq8 : ∀ t ∈ L8.map (fun t => ({f9 t.1, f9 t.2.1, f9 t.2.2} : Finset (Fin 10))), G.IsNClique 3 t := by
    intro t ht; rcases List.mem_map.mp ht with ⟨p, hp, rfl⟩
    simp only [L8, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [f9, L9]
    · exact isNClique3_triple ((G.mem_neighborFinset v s1).mp (Finset.mem_inter.mp hs1S).1)
        (hadj_K7 s1 s2 (by simp) (by simp) hs12) ((G.mem_neighborFinset v s2).mp (Finset.mem_inter.mp hs2S).1)
    · exact isNClique3_triple ((G.mem_neighborFinset v s3).mp (Finset.mem_inter.mp hs3S).1)
        (hadj_K7 s3 a0 (by simp) (by simp) (hdisj_S_A0 _ hs3S _ ha0)) ((G.mem_neighborFinset v a0).mp (Finset.mem_sdiff.mp ha0).1)
    · exact isNClique3_triple ((G.mem_neighborFinset w s1).mp (Finset.mem_inter.mp hs1S).2)
        (hadj_K7 s1 s3 (by simp) (by simp) hs13) ((G.mem_neighborFinset w s3).mp (Finset.mem_inter.mp hs3S).2)
    · exact isNClique3_triple ((G.mem_neighborFinset w s2).mp (Finset.mem_inter.mp hs2S).2)
        (hadj_K7 s2 a1 (by simp) (by simp) (hdisj_S_A1 _ hs2S _ ha1)) ((G.mem_neighborFinset w a1).mp (Finset.mem_sdiff.mp ha1).1)
    · exact isNClique3_triple (hadj_K7 s1 a0 (by simp) (by simp) (hdisj_S_A0 _ hs1S _ ha0))
        (hadj_K7 a0 b0 (by simp) (by simp) hab0) (hadj_K7 s1 b0 (by simp) (by simp) (hdisj_S_A0 _ hs1S _ hb0))
    · exact isNClique3_triple (hadj_K7 s1 a1 (by simp) (by simp) (hdisj_S_A1 _ hs1S _ ha1))
        (hadj_K7 a1 b1 (by simp) (by simp) hab1) (hadj_K7 s1 b1 (by simp) (by simp) (hdisj_S_A1 _ hs1S _ hb1))
    · exact isNClique3_triple (hadj_K7 s2 s3 (by simp) (by simp) hs23)
        (hadj_K7 s3 b0 (by simp) (by simp) (hdisj_S_A0 _ hs3S _ hb0)) (hadj_K7 s2 b0 (by simp) (by simp) (hdisj_S_A0 _ hs2S _ hb0))
    · exact isNClique3_triple (hadj_K7 s2 a0 (by simp) (by simp) (hdisj_S_A0 _ hs2S _ ha0))
        (hadj_K7 a0 b1 (by simp) (by simp) (hdisj_A0_A1 _ ha0 _ hb1)) (hadj_K7 s2 b1 (by simp) (by simp) (hdisj_S_A1 _ hs2S _ hb1))
  have hpw8 : (L8.map (fun t => ({f9 t.1, f9 t.2.1, f9 t.2.2} : Finset (Fin 10)))).Pairwise (fun s t => (s ∩ t).card ≤ 1) := by
    rw [List.pairwise_map]
    refine hsound8.2.imp fun {p q} hle => ?_
    have himg : ({f9 p.1, f9 p.2.1, f9 p.2.2} : Finset (Fin 10)) ∩ {f9 q.1, f9 q.2.1, f9 q.2.2} =
        (({p.1, p.2.1, p.2.2} : Finset (Fin 9)) ∩ {q.1, q.2.1, q.2.2}).image f9 := by
      rw [Finset.image_inter _ _ hf9_inj]; simp [Finset.image_insert, Finset.image_singleton]
    rw [himg, Finset.card_image_of_injective _ hf9_inj]; exact hle
  have h8 := packing_of_list hM _ hcliq8 hpw8
  rw [List.length_map] at h8
  have hlen8 : L8.length = 8 := by decide
  omega

-- 12 explicit pairs of edge-disjoint 2-matchings in K5 covering ALL 3-edge deletions!
private def pairs5 : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

private def W5_match : List ((Fin 5 × Fin 5) × (Fin 5 × Fin 5) × (Fin 5 × Fin 5) × (Fin 5 × Fin 5)) :=
  [((0,1),(2,3),(0,2),(1,3)), ((0,3),(1,4),(0,4),(1,2)), ((0,1),(2,4),(1,2),(3,4)),
   ((0,2),(1,3),(0,3),(2,4)), ((0,2),(3,4),(0,4),(2,3)), ((0,1),(2,3),(0,3),(1,4)),
   ((0,1),(3,4),(0,4),(1,3)), ((0,4),(1,2),(1,3),(2,4)), ((0,2),(1,4),(1,2),(3,4)),
   ((0,1),(2,3),(0,4),(1,2)), ((0,3),(1,4),(1,3),(2,4)), ((0,1),(2,4),(0,2),(1,4))]

private def validW5Entry (w : (Fin 5 × Fin 5) × (Fin 5 × Fin 5) × (Fin 5 × Fin 5) × (Fin 5 × Fin 5)) : Bool :=
  let (f1, f2, g1, g2) := w
  decide (f1.1 ≠ f1.2 ∧ f2.1 ≠ f2.2 ∧ f1.1 ≠ f2.1 ∧ f1.1 ≠ f2.2 ∧ f1.2 ≠ f2.1 ∧ f1.2 ≠ f2.2 ∧
    g1.1 ≠ g1.2 ∧ g2.1 ≠ g2.2 ∧ g1.1 ≠ g2.1 ∧ g1.1 ≠ g2.2 ∧ g1.2 ≠ g2.1 ∧ g1.2 ≠ g2.2) &&
  !eqPair f1.1 f1.2 g1.1 g1.2 && !eqPair f1.1 f1.2 g2.1 g2.2 &&
  !eqPair f2.1 f2.2 g1.1 g1.2 && !eqPair f2.1 f2.2 g2.1 g2.2

private lemma W5_match_valid : W5_match.all validW5Entry = true := by decide

private def w5Avoids (w : (Fin 5 × Fin 5) × (Fin 5 × Fin 5) × (Fin 5 × Fin 5) × (Fin 5 × Fin 5))
    (e : Fin 5 × Fin 5) : Bool :=
  let (f1, f2, g1, g2) := w
  !eqPair f1.1 f1.2 e.1 e.2 && !eqPair f2.1 f2.2 e.1 e.2 &&
  !eqPair g1.1 g1.2 e.1 e.2 && !eqPair g2.1 g2.2 e.1 e.2

private lemma W5_match_covers :
    pairs5.all (fun e1 => pairs5.all (fun e2 => pairs5.all (fun e3 =>
      W5_match.any (fun w => w5Avoids w e1 && w5Avoids w e2 && w5Avoids w e3)))) = true := by decide

private lemma mem_pairs5_of_ne : ∀ a b : Fin 5, a ≠ b → (a, b) ∈ pairs5 ∨ (b, a) ∈ pairs5 := by decide

private lemma k5_minus3_two_2matchings (e1 e2 e3 : Fin 5 × Fin 5)
    (h1 : e1.1 ≠ e1.2) (h2 : e2.1 ≠ e2.2) (h3 : e3.1 ≠ e3.2) :
    ∃ f1 f2 g1 g2 : Fin 5 × Fin 5,
      f1.1 ≠ f1.2 ∧ f2.1 ≠ f2.2 ∧ f1.1 ≠ f2.1 ∧ f1.1 ≠ f2.2 ∧ f1.2 ≠ f2.1 ∧ f1.2 ≠ f2.2 ∧
      g1.1 ≠ g1.2 ∧ g2.1 ≠ g2.2 ∧ g1.1 ≠ g2.1 ∧ g1.1 ≠ g2.2 ∧ g1.2 ≠ g2.1 ∧ g1.2 ≠ g2.2 ∧
      s(f1.1, f1.2) ≠ s(g1.1, g1.2) ∧ s(f1.1, f1.2) ≠ s(g2.1, g2.2) ∧
      s(f2.1, f2.2) ≠ s(g1.1, g1.2) ∧ s(f2.1, f2.2) ≠ s(g2.1, g2.2) ∧
      (∀ e ∈ [e1, e2, e3], s(f1.1, f1.2) ≠ s(e.1, e.2) ∧ s(f2.1, f2.2) ≠ s(e.1, e.2) ∧
        s(g1.1, g1.2) ≠ s(e.1, e.2) ∧ s(g2.1, g2.2) ≠ s(e.1, e.2)) := by
  have hnorm : ∀ p : Fin 5 × Fin 5, p.1 ≠ p.2 → ∃ q ∈ pairs5, s(q.1, q.2) = s(p.1, p.2) := by
    intro p hp; rcases mem_pairs5_of_ne p.1 p.2 hp with h | h
    · exact ⟨(p.1, p.2), h, rfl⟩
    · exact ⟨(p.2, p.1), h, Sym2.eq_swap⟩
  rcases hnorm e1 h1 with ⟨q1, hq1, hsq1⟩
  rcases hnorm e2 h2 with ⟨q2, hq2, hsq2⟩
  rcases hnorm e3 h3 with ⟨q3, hq3, hsq3⟩
  have hcov := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp W5_match_covers q1 hq1) q2 hq2) q3 hq3
  rcases List.any_eq_true.mp hcov with ⟨⟨f1, f2, g1, g2⟩, hwmem, hwav⟩
  have hval := List.all_eq_true.mp W5_match_valid (f1, f2, g1, g2) hwmem
  simp only [validW5Entry, w5Avoids, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hval hwav
  refine ⟨f1, f2, g1, g2, hval.1.1.1.1.1, hval.1.1.1.1.2.1, hval.1.1.1.1.2.2.1, hval.1.1.1.1.2.2.2.1,
    hval.1.1.1.1.2.2.2.2.1, hval.1.1.1.1.2.2.2.2.2.1,
    hval.1.1.1.1.2.2.2.2.2.2.1, hval.1.1.1.1.2.2.2.2.2.2.2.1, hval.1.1.1.1.2.2.2.2.2.2.2.2.1,
    hval.1.1.1.1.2.2.2.2.2.2.2.2.2.1, hval.1.1.1.1.2.2.2.2.2.2.2.2.2.2.1, hval.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2,
    eqPair_eq_false_iff.mp hval.1.1.1.2, eqPair_eq_false_iff.mp hval.1.1.2,
    eqPair_eq_false_iff.mp hval.1.2, eqPair_eq_false_iff.mp hval.2, ?_⟩
  intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · rw [← hsq1]; exact ⟨eqPair_eq_false_iff.mp hwav.1.1.1.1.1, eqPair_eq_false_iff.mp hwav.1.1.1.1.2,
      eqPair_eq_false_iff.mp hwav.1.1.1.2, eqPair_eq_false_iff.mp hwav.1.1.2⟩
  · rw [← hsq2]; exact ⟨eqPair_eq_false_iff.mp hwav.1.2.1.1.1, eqPair_eq_false_iff.mp hwav.1.2.1.1.2,
      eqPair_eq_false_iff.mp hwav.1.2.1.2, eqPair_eq_false_iff.mp hwav.1.2.2⟩
  · rw [← hsq3]; exact ⟨eqPair_eq_false_iff.mp hwav.2.1.1.1, eqPair_eq_false_iff.mp hwav.2.1.1.2,
      eqPair_eq_false_iff.mp hwav.2.1.2, eqPair_eq_false_iff.mp hwav.2.2⟩

-- Lemma 4 for n=10, deg 5: two non-adjacent deg-5 vertices with |N(v) ∩ N(w)| = 5!
private lemma no_minimal_10_deg5_s5 {k : ℕ} {G : SimpleGraph (Fin 10)} [DecidableRel G.Adj]
    (hM : MinimalHyp 10 G k) {v w : Fin 10} (hvw : v ≠ w) (hnadj : ¬ G.Adj v w)
    (hdv : G.degree v = 5) (hdw : G.degree w = 5)
    (hS5 : (G.neighborFinset v ∩ G.neighborFinset w).card = 5) : False := by
  let S := G.neighborFinset v ∩ G.neighborFinset w
  have hNv_eq : G.neighborFinset v = S :=
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdv, hS5])).symm
  have hNw_eq : G.neighborFinset w = S :=
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdw, hS5])).symm
  let W := (Finset.univ : Finset (Fin 10)) \ insert v (insert w S)
  have hv_notS : v ∉ S := fun h => G.loopless.irrefl v ((G.mem_neighborFinset v v).mp (Finset.mem_inter.mp h).1)
  have hw_notS : w ∉ S := fun h => G.loopless.irrefl w ((G.mem_neighborFinset w w).mp (Finset.mem_inter.mp h).2)
  have hW3 : W.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem (by simp [hvw, hv_notS]), Finset.card_insert_of_notMem hw_notS, hS5]
  rcases Finset.card_eq_three.mp hW3 with ⟨z1, z2, z3, hz12, hz13, hz23, hWeq⟩
  have hz1W : z1 ∈ W := hWeq ▸ by simp
  have hz2W : z2 ∈ W := hWeq ▸ by simp
  have hz3W : z3 ∈ W := hWeq ▸ by simp
  -- Bipartition R = S: internalEdges G S = ES ∪ EW!
  let ES := G.edgeFinset.filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ S ∧ b ∈ S), fun _ _ => by simp [and_comm]⟩ e)
  let EW := G.edgeFinset.filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ W ∧ b ∈ W), fun _ _ => by simp [and_comm]⟩ e)
  have hbip_S : 2 * k + 1 ≤ ES.card + EW.card := by
    have hbip := bipartition_lower hM S
    have hsub : internalEdges G S ⊆ ES ∪ EW := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_internalEdges] at he
        by_cases ha : a ∈ S
        · have hb : b ∈ S := he.2.mp ha
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he.1, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨ha, hb⟩⟩)
        · have hb : b ∉ S := fun h => ha (he.2.mpr h)
          have hav : a ≠ v := fun h => by subst h; exact hb (hNv_eq ▸ (G.mem_neighborFinset a b).mpr he.1)
          have hbv : b ≠ v := fun h => by subst h; exact ha (hNv_eq ▸ (G.mem_neighborFinset b a).mpr he.1.symm)
          have haw : a ≠ w := fun h => by subst h; exact hb (hNw_eq ▸ (G.mem_neighborFinset a b).mpr he.1)
          have hbw : b ≠ w := fun h => by subst h; exact ha (hNw_eq ▸ (G.mem_neighborFinset b a).mpr he.1.symm)
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he.1, by
            simp only [Sym2.lift_mk, decide_eq_true_eq]
            exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hav, haw, ha]⟩,
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hbv, hbw, hb]⟩⟩⟩)
    exact hbip.trans ((Finset.card_le_card hsub).trans (Finset.card_union_le ES EW))
  have hES_le10 : ES.card ≤ 10 := by
    have h1 := card_edges_in_set_le_choose G S
    have hch5 : Nat.choose 5 2 = 10 := by decide
    rw [hS5, hch5] at h1; exact h1
  have hEW_le3 : EW.card ≤ 3 := by
    have h1 := card_edges_in_set_le_choose G W
    have hch3 : Nat.choose 3 2 = 3 := by decide
    rw [hW3, hch3] at h1; exact h1
  -- Identify S with Fin 5 via card_finset_eq_five!
  rcases card_finset_eq_five hS5 with ⟨u0, u1, u2, u3, u4, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, hSeq0⟩
  have hSeq : S = {u0, u1, u2, u3, u4} := hSeq0
  let L5 : List (Fin 10) := [u0, u1, u2, u3, u4]
  have hnd5 : L5.Nodup := by
    simp only [L5, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩
  let f5 : Fin 5 → Fin 10 := fun i => L5[i.val]'(by simp [L5])
  have hf5_inj : Function.Injective f5 := fn_of_nodup_list L5 rfl hnd5
  have hf5_im : Finset.univ.image f5 = S := by
    rw [hSeq]; ext z; constructor
    · intro hz; rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
      fin_cases i <;> simp [f5, L5]
    · intro hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨4, Finset.mem_univ _, rfl⟩
  -- At most 1 missing edge in S! Find e0 : Fin 5 × Fin 5 representing it (or (0, 1) if none)!
  let MS := (missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ S ∧ b ∈ S), fun _ _ => by simp [and_comm]⟩ e)
  have hMS_le1 : MS.card ≤ 1 := by
    have hcl := card_missing_in_deg5_closed hM hdv
    have hsub : MS ⊆ (missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ insert v (G.neighborFinset v) ∧ b ∈ insert v (G.neighborFinset v)), fun _ _ => by simp [and_comm]⟩ e) := by
      intro e he; rw [Finset.mem_filter] at he ⊢; refine ⟨he.1, ?_⟩
      induction e using Sym2.ind with
      | _ a b => simp only [Sym2.lift_mk, decide_eq_true_eq] at he ⊢; exact ⟨Finset.mem_insert_of_mem (hNv_eq ▸ he.2.1), Finset.mem_insert_of_mem (hNv_eq ▸ he.2.2)⟩
    exact (Finset.card_le_card hsub).trans hcl
  have hex_m0 : ∃ m0 : Fin 5 × Fin 5, m0.1 ≠ m0.2 ∧ ∀ x y : Fin 5, x ≠ y → ¬ G.Adj (f5 x) (f5 y) → s(x, y) = s(m0.1, m0.2) := by
    by_cases hMN : MS.Nonempty
    · rcases hMN with ⟨e, he⟩
      have hMN_eq : MS = {e} := Finset.eq_singleton_iff_unique_mem.mpr ⟨he, fun e' he' => by
        by_contra hne; have : ({e, e'} : Finset _).card ≤ MS.card := Finset.card_le_card (by intro x hx; simp at hx; rcases hx with rfl | rfl; exact he; exact he')
        rw [Finset.card_pair (Ne.symm hne)] at this; omega⟩
      induction e using Sym2.ind with
      | _ a b =>
        have he' := he; rw [Finset.mem_filter, mem_missingEdges] at he'
        simp only [Sym2.lift_mk, decide_eq_true_eq] at he'; rw [← hf5_im] at he'
        rcases Finset.mem_image.mp he'.2.1 with ⟨x0, _, rfl⟩
        rcases Finset.mem_image.mp he'.2.2 with ⟨y0, _, rfl⟩
        refine ⟨(x0, y0), fun h => he'.1.1 (by dsimp at h; rw [h]), fun x y hxy hna => ?_⟩
        have hm : s(f5 x, f5 y) ∈ MS := Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨fun h => hxy (hf5_inj h), hna⟩,
          by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hf5_im ▸ Finset.mem_image_of_mem f5 (Finset.mem_univ _), hf5_im ▸ Finset.mem_image_of_mem f5 (Finset.mem_univ _)⟩⟩
        rw [hMN_eq, Finset.mem_singleton, Sym2.eq_iff] at hm
        rw [Sym2.eq_iff]; rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨hf5_inj h1, hf5_inj h2⟩
        · exact Or.inr ⟨hf5_inj h1, hf5_inj h2⟩
    · exact ⟨(0, 1), by decide, fun x y hxy hna => False.elim (hMN ⟨s(f5 x, f5 y), Finset.mem_filter.mpr
        ⟨mem_missingEdges.mpr ⟨fun h => hxy (hf5_inj h), hna⟩,
         by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hf5_im ▸ Finset.mem_image_of_mem f5 (Finset.mem_univ _), hf5_im ▸ Finset.mem_image_of_mem f5 (Finset.mem_univ _)⟩⟩⟩)⟩
  rcases hex_m0 with ⟨m0, hm0_ne, hm0_only⟩
  -- Each z ∈ W has >= 3 neighbors in S, hence >= 2 edges of G[S] inside N(z) ∩ S!
  have hpick_z : ∀ z ∈ W, ∀ forb : Fin 5 × Fin 5,
      ∃ a b : Fin 5, a ≠ b ∧ G.Adj z (f5 a) ∧ G.Adj z (f5 b) ∧ G.Adj (f5 a) (f5 b) ∧ s(a, b) ≠ s(forb.1, forb.2) := by
    intro z hz forb
    have hdz : 5 ≤ G.degree z := deg_ge_5 hM z
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdz
    have hsub : G.neighborFinset z ⊆ (G.neighborFinset z ∩ S) ∪ (W.erase z) := by
      intro u hu
      by_cases huS : u ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, huS⟩)
      · have huv : u ≠ v := fun h => by subst h; exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hNv_eq ▸ (G.mem_neighborFinset u z).mpr ((G.mem_neighborFinset z u).mp hu).symm)))
        have huw : u ≠ w := fun h => by subst h; exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hNw_eq ▸ (G.mem_neighborFinset u z).mpr ((G.mem_neighborFinset z u).mp hu).symm)))
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset z u).mp hu)).symm,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [huv, huw, huS]⟩⟩)
    have hNS : 3 ≤ (G.neighborFinset z ∩ S).card := by
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le (G.neighborFinset z ∩ S) (W.erase z)
      rw [Finset.card_erase_of_mem hz, hW3] at h2; omega
    rcases Finset.exists_subset_card_eq hNS with ⟨T, hTsub, hT3⟩
    rcases Finset.card_eq_three.mp hT3 with ⟨t1, t2, t3, ht12, ht13, ht23, hTeq⟩
    have ht1 : t1 ∈ G.neighborFinset z ∩ S := hTsub (hTeq ▸ by simp)
    have ht2 : t2 ∈ G.neighborFinset z ∩ S := hTsub (hTeq ▸ by simp)
    have ht3 : t3 ∈ G.neighborFinset z ∩ S := hTsub (hTeq ▸ by simp)
    rw [Finset.mem_inter, ← hf5_im] at ht1 ht2 ht3
    rcases Finset.mem_image.mp ht1.2 with ⟨i1, _, rfl⟩
    rcases Finset.mem_image.mp ht2.2 with ⟨i2, _, rfl⟩
    rcases Finset.mem_image.mp ht3.2 with ⟨i3, _, rfl⟩
    have hi12 : i1 ≠ i2 := fun h => ht12 (by rw [h])
    have hi13 : i1 ≠ i3 := fun h => ht13 (by rw [h])
    have hi23 : i2 ≠ i3 := fun h => ht23 (by rw [h])
    -- Among the 3 pairs {i1, i2}, {i1, i3}, {i2, i3}, at most 1 is m0 and at most 1 is forb!
    by_cases h1 : G.Adj (f5 i1) (f5 i2) ∧ s(i1, i2) ≠ s(forb.1, forb.2)
    · exact ⟨i1, i2, hi12, (G.mem_neighborFinset z _).mp ht1.1, (G.mem_neighborFinset z _).mp ht2.1, h1.1, h1.2⟩
    by_cases h2 : G.Adj (f5 i1) (f5 i3) ∧ s(i1, i3) ≠ s(forb.1, forb.2)
    · exact ⟨i1, i3, hi13, (G.mem_neighborFinset z _).mp ht1.1, (G.mem_neighborFinset z _).mp ht3.1, h2.1, h2.2⟩
    by_cases h3 : G.Adj (f5 i2) (f5 i3) ∧ s(i2, i3) ≠ s(forb.1, forb.2)
    · exact ⟨i2, i3, hi23, (G.mem_neighborFinset z _).mp ht2.1, (G.mem_neighborFinset z _).mp ht3.1, h3.1, h3.2⟩
    exfalso
    have hd12 : s(i1, i2) ≠ s(i1, i3) := by intro h; rw [Sym2.eq_iff] at h; grind
    have hd13 : s(i1, i2) ≠ s(i2, i3) := by intro h; rw [Sym2.eq_iff] at h; grind
    have hd23 : s(i1, i3) ≠ s(i2, i3) := by intro h; rw [Sym2.eq_iff] at h; grind
    have hfail : ∀ a b : Fin 5, a ≠ b → ¬ (G.Adj (f5 a) (f5 b) ∧ s(a, b) ≠ s(forb.1, forb.2)) →
        s(a, b) = s(m0.1, m0.2) ∨ s(a, b) = s(forb.1, forb.2) := fun a b hab h => by
      by_cases ha : G.Adj (f5 a) (f5 b)
      · right; by_contra hne; exact h ⟨ha, hne⟩
      · exact Or.inl (hm0_only a b hab ha)
    rcases hfail i1 i2 hi12 h1 with p1 | p1 <;> rcases hfail i1 i3 hi13 h2 with p2 | p2 <;> rcases hfail i2 i3 hi23 h3 with p3 | p3
    all_goals first | exact hd12 (p1.trans p2.symm) | exact hd13 (p1.trans p3.symm) | exact hd23 (p2.trans p3.symm)
  rcases hpick_z z1 hz1W (0, 0) with ⟨a1, b1, hab1, hz1a, hz1b, hadj1, _⟩
  rcases hpick_z z2 hz2W (a1, b1) with ⟨a2, b2, hab2, hz2a, hz2b, hadj2, hne12⟩
  rcases k5_minus3_two_2matchings m0 (a1, b1) (a2, b2) hm0_ne hab1 hab2 with
    ⟨f1, f2, g1, g2, hf1n, hf2n, hf12a, hf12b, hf12c, hf12d, hg1n, hg2n, hg12a, hg12b, hg12c, hg12d,
     hfg11, hfg12, hfg21, hfg22, havoid⟩
  have hnot_m0 := havoid m0 (by simp)
  have hnot_1 := havoid (a1, b1) (by simp)
  have hnot_2 := havoid (a2, b2) (by simp)
  have hadj_f : ∀ p : Fin 5 × Fin 5, p.1 ≠ p.2 → s(p.1, p.2) ≠ s(m0.1, m0.2) → G.Adj (f5 p.1) (f5 p.2) := fun p hp hne => by
    by_contra hna; exact hne (hm0_only p.1 p.2 hp hna)
  have hnv_f : ∀ i : Fin 5, G.Adj v (f5 i) := fun i => (G.mem_neighborFinset v _).mp (hNv_eq ▸ hf5_im ▸ Finset.mem_image_of_mem f5 (Finset.mem_univ i))
  have hnw_f : ∀ i : Fin 5, G.Adj w (f5 i) := fun i => (G.mem_neighborFinset w _).mp (hNw_eq ▸ hf5_im ▸ Finset.mem_image_of_mem f5 (Finset.mem_univ i))
  have hz_not_f : ∀ z ∈ W, ∀ i : Fin 5, z ≠ f5 i := fun z hz i h =>
    (Finset.mem_sdiff.mp hz).2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h ▸ hf5_im ▸ Finset.mem_image_of_mem f5 (Finset.mem_univ i))))
  have hz_not_vw : ∀ z ∈ W, z ≠ v ∧ z ≠ w := fun z hz =>
    ⟨fun h => (Finset.mem_sdiff.mp hz).2 (h ▸ Finset.mem_insert_self _ _),
     fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_insert_of_mem (h ▸ Finset.mem_insert_self _ _))⟩
  have hv_not_f : ∀ i : Fin 5, v ≠ f5 i := fun i => G.ne_of_adj (hnv_f i)
  have hw_not_f : ∀ i : Fin 5, w ≠ f5 i := fun i => G.ne_of_adj (hnw_f i)
  have hsym_ne : ∀ p q : Fin 5 × Fin 5, s(p.1, p.2) ≠ s(q.1, q.2) → s(f5 p.1, f5 p.2) ≠ s(f5 q.1, f5 q.2) := by
    intro p q hne heq; rw [Sym2.eq_iff] at heq
    apply hne; rw [Sym2.eq_iff]; rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hf5_inj h1, hf5_inj h2⟩
    · exact Or.inr ⟨hf5_inj h1, hf5_inj h2⟩
  let L6 : List (Finset (Fin 10)) :=
    [{z1, f5 a1, f5 b1}, {z2, f5 a2, f5 b2},
     {v, f5 f1.1, f5 f1.2}, {v, f5 f2.1, f5 f2.2},
     {w, f5 g1.1, f5 g1.2}, {w, f5 g2.1, f5 g2.2}]
  have hcliq6 : ∀ t ∈ L6, G.IsNClique 3 t := by
    intro t ht; simp only [L6, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isNClique3_triple hz1a hadj1 hz1b
    · exact isNClique3_triple hz2a hadj2 hz2b
    · exact isNClique3_triple (hnv_f f1.1) (hadj_f f1 hf1n hnot_m0.1) (hnv_f f1.2)
    · exact isNClique3_triple (hnv_f f2.1) (hadj_f f2 hf2n hnot_m0.2.1) (hnv_f f2.2)
    · exact isNClique3_triple (hnw_f g1.1) (hadj_f g1 hg1n hnot_m0.2.2.1) (hnw_f g1.2)
    · exact isNClique3_triple (hnw_f g2.1) (hadj_f g2 hg2n hnot_m0.2.2.2) (hnw_f g2.2)
  have hpw6 : L6.Pairwise (fun s t => (s ∩ t).card ≤ 1) := by
    simp only [L6, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h⟩
    · rintro t (rfl | rfl | rfl | rfl | rfl)
      · exact card_inter_apex_le_one hz12 (hz_not_f z1 hz1W _) (hz_not_f z1 hz1W _) (hz_not_f z2 hz2W _) (hz_not_f z2 hz2W _) (hsym_ne (a1, b1) (a2, b2) hne12.symm)
      · exact card_inter_apex_le_one (hz_not_vw z1 hz1W).1 (hz_not_f z1 hz1W _) (hz_not_f z1 hz1W _) (hv_not_f _) (hv_not_f _) (hsym_ne (a1, b1) f1 hnot_1.1.symm)
      · exact card_inter_apex_le_one (hz_not_vw z1 hz1W).1 (hz_not_f z1 hz1W _) (hz_not_f z1 hz1W _) (hv_not_f _) (hv_not_f _) (hsym_ne (a1, b1) f2 hnot_1.2.1.symm)
      · exact card_inter_apex_le_one (hz_not_vw z1 hz1W).2 (hz_not_f z1 hz1W _) (hz_not_f z1 hz1W _) (hw_not_f _) (hw_not_f _) (hsym_ne (a1, b1) g1 hnot_1.2.2.1.symm)
      · exact card_inter_apex_le_one (hz_not_vw z1 hz1W).2 (hz_not_f z1 hz1W _) (hz_not_f z1 hz1W _) (hw_not_f _) (hw_not_f _) (hsym_ne (a1, b1) g2 hnot_1.2.2.2.symm)
    · rintro t (rfl | rfl | rfl | rfl)
      · exact card_inter_apex_le_one (hz_not_vw z2 hz2W).1 (hz_not_f z2 hz2W _) (hz_not_f z2 hz2W _) (hv_not_f _) (hv_not_f _) (hsym_ne (a2, b2) f1 hnot_2.1.symm)
      · exact card_inter_apex_le_one (hz_not_vw z2 hz2W).1 (hz_not_f z2 hz2W _) (hz_not_f z2 hz2W _) (hv_not_f _) (hv_not_f _) (hsym_ne (a2, b2) f2 hnot_2.2.1.symm)
      · exact card_inter_apex_le_one (hz_not_vw z2 hz2W).2 (hz_not_f z2 hz2W _) (hz_not_f z2 hz2W _) (hw_not_f _) (hw_not_f _) (hsym_ne (a2, b2) g1 hnot_2.2.2.1.symm)
      · exact card_inter_apex_le_one (hz_not_vw z2 hz2W).2 (hz_not_f z2 hz2W _) (hz_not_f z2 hz2W _) (hw_not_f _) (hw_not_f _) (hsym_ne (a2, b2) g2 hnot_2.2.2.2.symm)
    · rintro t (rfl | rfl | rfl)
      · exact card_inter_same_apex_le_one (fun h => hf12a (hf5_inj h)) (fun h => hf12b (hf5_inj h)) (fun h => hf12c (hf5_inj h)) (fun h => hf12d (hf5_inj h))
      · exact card_inter_apex_le_one hvw (hv_not_f _) (hv_not_f _) (hw_not_f _) (hw_not_f _) (hsym_ne f1 g1 hfg11)
      · exact card_inter_apex_le_one hvw (hv_not_f _) (hv_not_f _) (hw_not_f _) (hw_not_f _) (hsym_ne f1 g2 hfg12)
    · rintro t (rfl | rfl)
      · exact card_inter_apex_le_one hvw (hv_not_f _) (hv_not_f _) (hw_not_f _) (hw_not_f _) (hsym_ne f2 g1 hfg21)
      · exact card_inter_apex_le_one hvw (hv_not_f _) (hv_not_f _) (hw_not_f _) (hw_not_f _) (hsym_ne f2 g2 hfg22)
    · rintro t rfl
      exact card_inter_same_apex_le_one (fun h => hg12a (hf5_inj h)) (fun h => hg12b (hf5_inj h)) (fun h => hg12c (hf5_inj h)) (fun h => hg12d (hf5_inj h))
  by_cases hk5 : k ≤ 5
  · have h6 := packing_of_list hM L6 hcliq6 hpw6
    simp only [L6, List.length_cons, List.length_nil] at h6; omega
  -- Otherwise ES.card + EW.card = 13 => EW.card = 3, so {z1, z2, z3} is a triangle! Add it to L6 for a 7-packing!
  have hEW3 : EW.card = 3 := by omega
  have hW_adj : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → G.Adj x y := by
    intro x hx y hy hxy
    by_contra hna
    have hsub : EW.image (Sym2.lift ⟨fun a b => ({a, b} : Finset (Fin 10)), fun _ _ => Finset.pair_comm _ _⟩) ⊆
        (W.powersetCard 2).erase {x, y} := by
      intro s hs; rcases Finset.mem_image.mp hs with ⟨e, he, rfl⟩
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.lift_mk, decide_eq_true_eq] at he ⊢
        refine Finset.mem_erase.mpr ⟨fun heq => ?_, Finset.mem_powersetCard.mpr ⟨by intro z hz; simp at hz; rcases hz with rfl | rfl; exact he.2.1; exact he.2.2, Finset.card_pair (G.ne_of_adj he.1)⟩⟩
        have hxm : x ∈ ({a, b} : Finset (Fin 10)) := heq.symm ▸ by simp
        have hym : y ∈ ({a, b} : Finset (Fin 10)) := heq.symm ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxm hym
        rcases hxm with rfl | rfl <;> rcases hym with rfl | rfl
        · exact hxy rfl
        · exact hna he.1
        · exact hna he.1.symm
        · exact hxy rfl
    have hinj : Set.InjOn (Sym2.lift ⟨fun a b => ({a, b} : Finset (Fin 10)), fun _ _ => Finset.pair_comm _ _⟩) (EW : Set (Sym2 (Fin 10))) := by
      intro e1 _ e2 _ heq; induction e1 using Sym2.ind with | _ a b => induction e2 using Sym2.ind with | _ c d =>
      simp only [Sym2.lift_mk] at heq
      have ha : a ∈ ({c, d} : Finset (Fin 10)) := heq ▸ by simp
      have hb : b ∈ ({c, d} : Finset (Fin 10)) := heq ▸ by simp
      have hc : c ∈ ({a, b} : Finset (Fin 10)) := heq.symm ▸ by simp
      have hd : d ∈ ({a, b} : Finset (Fin 10)) := heq.symm ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd; rw [Sym2.eq_iff]; grind
    have hle := Finset.card_le_card hsub
    have hch3 : Nat.choose 3 2 = 3 := by decide
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_powersetCard.mpr ⟨by intro z hz; simp at hz; rcases hz with rfl | rfl; exact hx; exact hy, Finset.card_pair hxy⟩),
      Finset.card_powersetCard, hW3, hch3] at hle
    omega
  have h7 := packing_of_list hM ({z1, z2, z3} :: L6)
    (by
      intro t ht; simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact isNClique3_triple (hW_adj z1 hz1W z2 hz2W hz12) (hW_adj z2 hz2W z3 hz3W hz23) (hW_adj z1 hz1W z3 hz3W hz13)
      · exact hcliq6 t ht)
    (by
      rw [List.pairwise_cons]; refine ⟨?_, hpw6⟩
      intro t ht; simp only [L6, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (apply card_inter_triple_le_one; intro x hx y hy hxy hxt hyt;
         simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hxt hyt;
         rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
           first | exact hxy rfl
                 | (rcases hxt with h | h | h <;> rcases hyt with h' | h' | h' <;>
                    first | exact absurd h (hz_not_f _ (by assumption) _) | exact absurd h' (hz_not_f _ (by assumption) _)
                          | exact absurd h (hz_not_vw _ (by assumption)).1 | exact absurd h' (hz_not_vw _ (by assumption)).1
                          | exact absurd h (hz_not_vw _ (by assumption)).2 | exact absurd h' (hz_not_vw _ (by assumption)).2
                          | exact absurd (h.trans h'.symm) hxy)))
  simp only [L6, List.length_cons, List.length_nil] at h7
  omega

-- 12 explicit pairs of edge-disjoint 2-matchings for s = 4 (Fin 6: S = {0,1,2,3}, a0 = 4, a1 = 5)!
private def pairs6_S : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

private def pairs6_01 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5)]

private def validM01_s4 : List ((Fin 6 × Fin 6) × (Fin 6 × Fin 6)) :=
  [((0,1),(0,1)), ((0,2),(0,2)), ((0,3),(0,3)), ((1,2),(1,2)), ((1,3),(1,3)), ((2,3),(2,3)),
   ((0,4),(0,5)), ((0,4),(1,5)), ((0,4),(2,5)), ((0,4),(3,5)),
   ((1,4),(0,5)), ((1,4),(1,5)), ((1,4),(2,5)), ((1,4),(3,5)),
   ((2,4),(0,5)), ((2,4),(1,5)), ((2,4),(2,5)), ((2,4),(3,5)),
   ((3,4),(0,5)), ((3,4),(1,5)), ((3,4),(2,5)), ((3,4),(3,5))]

private def W4_match : List ((Fin 6 × Fin 6) × (Fin 6 × Fin 6) × (Fin 6 × Fin 6) × (Fin 6 × Fin 6)) :=
  [((0,1),(2,3),(0,2),(1,3)), ((0,3),(1,4),(0,5),(1,2)), ((0,1),(2,4),(0,3),(1,5)),
   ((0,2),(3,4),(1,2),(3,5)), ((0,4),(2,3),(1,3),(2,5)), ((0,2),(1,4),(0,1),(2,5)),
   ((1,3),(2,4),(1,5),(2,3)), ((1,2),(3,4),(0,1),(2,5)), ((0,3),(2,4),(0,2),(3,5)),
   ((0,4),(1,3),(0,1),(3,5)), ((0,2),(3,4),(0,3),(1,5)), ((0,1),(2,4),(0,5),(2,3))]

private def validW4Entry (w : (Fin 6 × Fin 6) × (Fin 6 × Fin 6) × (Fin 6 × Fin 6) × (Fin 6 × Fin 6)) : Bool :=
  let (f1, f2, g1, g2) := w
  decide (f1.1 ≠ 5 ∧ f1.2 ≠ 5 ∧ f2.1 ≠ 5 ∧ f2.2 ≠ 5 ∧ g1.1 ≠ 4 ∧ g1.2 ≠ 4 ∧ g2.1 ≠ 4 ∧ g2.2 ≠ 4 ∧
    f1.1 ≠ f1.2 ∧ f2.1 ≠ f2.2 ∧ f1.1 ≠ f2.1 ∧ f1.1 ≠ f2.2 ∧ f1.2 ≠ f2.1 ∧ f1.2 ≠ f2.2 ∧
    g1.1 ≠ g1.2 ∧ g2.1 ≠ g2.2 ∧ g1.1 ≠ g2.1 ∧ g1.1 ≠ g2.2 ∧ g1.2 ≠ g2.1 ∧ g1.2 ≠ g2.2) &&
  !eqPair f1.1 f1.2 g1.1 g1.2 && !eqPair f1.1 f1.2 g2.1 g2.2 &&
  !eqPair f2.1 f2.2 g1.1 g1.2 && !eqPair f2.1 f2.2 g2.1 g2.2

private lemma W4_match_valid : W4_match.all validW4Entry = true := by decide

private def w4Avoids (w : (Fin 6 × Fin 6) × (Fin 6 × Fin 6) × (Fin 6 × Fin 6) × (Fin 6 × Fin 6))
    (e : Fin 6 × Fin 6) : Bool :=
  let (f1, f2, g1, g2) := w
  !eqPair f1.1 f1.2 e.1 e.2 && !eqPair f2.1 f2.2 e.1 e.2 &&
  !eqPair g1.1 g1.2 e.1 e.2 && !eqPair g2.1 g2.2 e.1 e.2

private lemma W4_match_covers :
    validM01_s4.all (fun m => pairs6_01.all (fun e8 => pairs6_01.all (fun e9 =>
      W4_match.any (fun w => w4Avoids w m.1 && w4Avoids w m.2 && w4Avoids w e8 && w4Avoids w e9)))) = true := by decide

private lemma mem_pairs6_01_of_ne : ∀ a b : Fin 6, a ≠ b → ¬ (a = 4 ∧ b = 5) → ¬ (a = 5 ∧ b = 4) →
    (a, b) ∈ pairs6_01 ∨ (b, a) ∈ pairs6_01 := by decide

private lemma mem_pairs6_S_of_ne : ∀ a b : Fin 6, a ≠ b → a.val < 4 → b.val < 4 →
    (a, b) ∈ pairs6_S ∨ (b, a) ∈ pairs6_S := by decide

private lemma pairs6_S_in_valid : ∀ p ∈ pairs6_S, (p, p) ∈ validM01_s4 := by decide

private lemma pairs6_01_only_in_valid :
    ∀ i j : Fin 6, i.val < 4 → j.val < 4 → ((i, 4), (j, 5)) ∈ validM01_s4 := by decide

private lemma s4_two_2matchings (m0 m1 e8 e9 : Fin 6 × Fin 6)
    (hm : (m0, m1) ∈ validM01_s4)
    (he8 : e8.1 ≠ e8.2 ∧ ¬ (e8.1 = 4 ∧ e8.2 = 5) ∧ ¬ (e8.1 = 5 ∧ e8.2 = 4))
    (he9 : e9.1 ≠ e9.2 ∧ ¬ (e9.1 = 4 ∧ e9.2 = 5) ∧ ¬ (e9.1 = 5 ∧ e9.2 = 4)) :
    ∃ f1 f2 g1 g2 : Fin 6 × Fin 6,
      f1.1 ≠ 5 ∧ f1.2 ≠ 5 ∧ f2.1 ≠ 5 ∧ f2.2 ≠ 5 ∧
      g1.1 ≠ 4 ∧ g1.2 ≠ 4 ∧ g2.1 ≠ 4 ∧ g2.2 ≠ 4 ∧
      f1.1 ≠ f1.2 ∧ f2.1 ≠ f2.2 ∧ f1.1 ≠ f2.1 ∧ f1.1 ≠ f2.2 ∧ f1.2 ≠ f2.1 ∧ f1.2 ≠ f2.2 ∧
      g1.1 ≠ g1.2 ∧ g2.1 ≠ g2.2 ∧ g1.1 ≠ g2.1 ∧ g1.1 ≠ g2.2 ∧ g1.2 ≠ g2.1 ∧ g1.2 ≠ g2.2 ∧
      s(f1.1, f1.2) ≠ s(g1.1, g1.2) ∧ s(f1.1, f1.2) ≠ s(g2.1, g2.2) ∧
      s(f2.1, f2.2) ≠ s(g1.1, g1.2) ∧ s(f2.1, f2.2) ≠ s(g2.1, g2.2) ∧
      (∀ e ∈ [m0, m1, e8, e9], s(f1.1, f1.2) ≠ s(e.1, e.2) ∧ s(f2.1, f2.2) ≠ s(e.1, e.2) ∧
        s(g1.1, g1.2) ≠ s(e.1, e.2) ∧ s(g2.1, g2.2) ≠ s(e.1, e.2)) := by
  have hnorm : ∀ p : Fin 6 × Fin 6, p.1 ≠ p.2 → ¬ (p.1 = 4 ∧ p.2 = 5) → ¬ (p.1 = 5 ∧ p.2 = 4) →
      ∃ q ∈ pairs6_01, s(q.1, q.2) = s(p.1, p.2) := by
    intro p h1 h2 h3; rcases mem_pairs6_01_of_ne p.1 p.2 h1 h2 h3 with h | h
    · exact ⟨(p.1, p.2), h, rfl⟩
    · exact ⟨(p.2, p.1), h, Sym2.eq_swap⟩
  rcases hnorm e8 he8.1 he8.2.1 he8.2.2 with ⟨q8, hq8, hsq8⟩
  rcases hnorm e9 he9.1 he9.2.1 he9.2.2 with ⟨q9, hq9, hsq9⟩
  have hcov := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp W4_match_covers (m0, m1) hm) q8 hq8) q9 hq9
  rcases List.any_eq_true.mp hcov with ⟨⟨f1, f2, g1, g2⟩, hwmem, hwav⟩
  have hval := List.all_eq_true.mp W4_match_valid (f1, f2, g1, g2) hwmem
  simp only [validW4Entry, w4Avoids, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hval hwav
  rcases hval with ⟨⟨⟨⟨hv, hfg11⟩, hfg12⟩, hfg21⟩, hfg22⟩
  rcases hv with ⟨hf1a, hf1b, hf2a, hf2b, hg1a, hg1b, hg2a, hg2b,
    hf1n, hf2n, hf12a, hf12b, hf12c, hf12d, hg1n, hg2n, hg12a, hg12b, hg12c, hg12d⟩
  refine ⟨f1, f2, g1, g2, hf1a, hf1b, hf2a, hf2b, hg1a, hg1b, hg2a, hg2b,
    hf1n, hf2n, hf12a, hf12b, hf12c, hf12d, hg1n, hg2n, hg12a, hg12b, hg12c, hg12d,
    eqPair_eq_false_iff.mp hfg11, eqPair_eq_false_iff.mp hfg12,
    eqPair_eq_false_iff.mp hfg21, eqPair_eq_false_iff.mp hfg22, ?_⟩
  intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨eqPair_eq_false_iff.mp hwav.1.1.1.1.1.1, eqPair_eq_false_iff.mp hwav.1.1.1.1.1.2,
      eqPair_eq_false_iff.mp hwav.1.1.1.1.2, eqPair_eq_false_iff.mp hwav.1.1.1.2⟩
  · exact ⟨eqPair_eq_false_iff.mp hwav.1.1.2.1.1.1, eqPair_eq_false_iff.mp hwav.1.1.2.1.1.2,
      eqPair_eq_false_iff.mp hwav.1.1.2.1.2, eqPair_eq_false_iff.mp hwav.1.1.2.2⟩
  · rw [← hsq8]; exact ⟨eqPair_eq_false_iff.mp hwav.1.2.1.1.1, eqPair_eq_false_iff.mp hwav.1.2.1.1.2,
      eqPair_eq_false_iff.mp hwav.1.2.1.2, eqPair_eq_false_iff.mp hwav.1.2.2⟩
  · rw [← hsq9]; exact ⟨eqPair_eq_false_iff.mp hwav.2.1.1.1, eqPair_eq_false_iff.mp hwav.2.1.1.2,
      eqPair_eq_false_iff.mp hwav.2.1.2, eqPair_eq_false_iff.mp hwav.2.2⟩

-- Helper for s=4: given valid e8 != e9 in pairs6_01, construct the 6-packing (and 7-packing if tW is disjoint)!
private lemma no_minimal_10_deg5_s4_pack {k : ℕ} {G : SimpleGraph (Fin 10)} [DecidableRel G.Adj]
    (hM : MinimalHyp 10 G k) {v w z1 z2 : Fin 10} (hvw : v ≠ w) (hz12 : z1 ≠ z2)
    (f6 : Fin 6 → Fin 10) (hf6_inj : Function.Injective f6)
    (hnv : ∀ i : Fin 6, i ≠ 5 → G.Adj v (f6 i))
    (hnw : ∀ i : Fin 6, i ≠ 4 → G.Adj w (f6 i))
    (hv_not_f : ∀ i : Fin 6, v ≠ f6 i) (hw_not_f : ∀ i : Fin 6, w ≠ f6 i)
    (hz_not_f : ∀ z, (z = z1 ∨ z = z2) → ∀ i : Fin 6, z ≠ f6 i)
    (hz_not_vw : ∀ z, (z = z1 ∨ z = z2) → z ≠ v ∧ z ≠ w)
    (m0 m1 : Fin 6 × Fin 6) (hm : (m0, m1) ∈ validM01_s4)
    (hm0_only : ∀ a b : Fin 6, a ≠ 5 → b ≠ 5 → a ≠ b → ¬ G.Adj (f6 a) (f6 b) → s(a, b) = s(m0.1, m0.2))
    (hm1_only : ∀ a b : Fin 6, a ≠ 4 → b ≠ 4 → a ≠ b → ¬ G.Adj (f6 a) (f6 b) → s(a, b) = s(m1.1, m1.2))
    (e8 e9 : Fin 6 × Fin 6)
    (he8 : e8.1 ≠ e8.2 ∧ ¬ (e8.1 = 4 ∧ e8.2 = 5) ∧ ¬ (e8.1 = 5 ∧ e8.2 = 4))
    (he9 : e9.1 ≠ e9.2 ∧ ¬ (e9.1 = 4 ∧ e9.2 = 5) ∧ ¬ (e9.1 = 5 ∧ e9.2 = 4))
    (hne89 : s(e8.1, e8.2) ≠ s(e9.1, e9.2))
    (ht8 : G.Adj z1 (f6 e8.1) ∧ G.Adj z1 (f6 e8.2) ∧ G.Adj (f6 e8.1) (f6 e8.2))
    (ht9 : G.Adj z2 (f6 e9.1) ∧ G.Adj z2 (f6 e9.2) ∧ G.Adj (f6 e9.1) (f6 e9.2)) :
    6 ≤ k ∧ (∀ tW : Finset (Fin 10), G.IsNClique 3 tW →
      (tW ∩ {z1, f6 e8.1, f6 e8.2}).card ≤ 1 → (tW ∩ {z2, f6 e9.1, f6 e9.2}).card ≤ 1 →
      (∀ x ∈ tW, x ≠ v ∧ x ≠ w ∧ ∀ i : Fin 6, i.val < 4 → x ≠ f6 i) → 7 ≤ k) := by
  rcases s4_two_2matchings m0 m1 e8 e9 hm he8 he9 with
    ⟨f1, f2, g1, g2, hf1a, hf1b, hf2a, hf2b, hg1a, hg1b, hg2a, hg2b,
     hf1n, hf2n, hf12a, hf12b, hf12c, hf12d, hg1n, hg2n, hg12a, hg12b, hg12c, hg12d,
     hfg11, hfg12, hfg21, hfg22, havoid⟩
  have hnot_m0 := havoid m0 (by simp)
  have hnot_m1 := havoid m1 (by simp)
  have hnot_8 := havoid e8 (by simp)
  have hnot_9 := havoid e9 (by simp)
  have hadj0 : ∀ p : Fin 6 × Fin 6, p.1 ≠ 5 → p.2 ≠ 5 → p.1 ≠ p.2 → s(p.1, p.2) ≠ s(m0.1, m0.2) → G.Adj (f6 p.1) (f6 p.2) :=
    fun p h1 h2 h3 hne => by by_contra hna; exact hne (hm0_only p.1 p.2 h1 h2 h3 hna)
  have hadj1 : ∀ p : Fin 6 × Fin 6, p.1 ≠ 4 → p.2 ≠ 4 → p.1 ≠ p.2 → s(p.1, p.2) ≠ s(m1.1, m1.2) → G.Adj (f6 p.1) (f6 p.2) :=
    fun p h1 h2 h3 hne => by by_contra hna; exact hne (hm1_only p.1 p.2 h1 h2 h3 hna)
  have hsym_ne : ∀ p q : Fin 6 × Fin 6, s(p.1, p.2) ≠ s(q.1, q.2) → s(f6 p.1, f6 p.2) ≠ s(f6 q.1, f6 q.2) := by
    intro p q hne heq; rw [Sym2.eq_iff] at heq
    apply hne; rw [Sym2.eq_iff]; rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hf6_inj h1, hf6_inj h2⟩
    · exact Or.inr ⟨hf6_inj h1, hf6_inj h2⟩
  let L6 : List (Finset (Fin 10)) :=
    [{z1, f6 e8.1, f6 e8.2}, {z2, f6 e9.1, f6 e9.2},
     {v, f6 f1.1, f6 f1.2}, {v, f6 f2.1, f6 f2.2},
     {w, f6 g1.1, f6 g1.2}, {w, f6 g2.1, f6 g2.2}]
  have hcliq6 : ∀ t ∈ L6, G.IsNClique 3 t := by
    intro t ht; simp only [L6, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isNClique3_triple ht8.1 ht8.2.2 ht8.2.1
    · exact isNClique3_triple ht9.1 ht9.2.2 ht9.2.1
    · exact isNClique3_triple (hnv f1.1 hf1a) (hadj0 f1 hf1a hf1b hf1n hnot_m0.1) (hnv f1.2 hf1b)
    · exact isNClique3_triple (hnv f2.1 hf2a) (hadj0 f2 hf2a hf2b hf2n hnot_m0.2.1) (hnv f2.2 hf2b)
    · exact isNClique3_triple (hnw g1.1 hg1a) (hadj1 g1 hg1a hg1b hg1n hnot_m1.2.2.1) (hnw g1.2 hg1b)
    · exact isNClique3_triple (hnw g2.1 hg2a) (hadj1 g2 hg2a hg2b hg2n hnot_m1.2.2.2) (hnw g2.2 hg2b)
  have hpw6 : L6.Pairwise (fun s t => (s ∩ t).card ≤ 1) := by
    simp only [L6, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h⟩
    · rintro t (rfl | rfl | rfl | rfl | rfl)
      · exact card_inter_apex_le_one hz12 (hz_not_f z1 (Or.inl rfl) _) (hz_not_f z1 (Or.inl rfl) _) (hz_not_f z2 (Or.inr rfl) _) (hz_not_f z2 (Or.inr rfl) _) (hsym_ne e8 e9 hne89)
      · exact card_inter_apex_le_one (hz_not_vw z1 (Or.inl rfl)).1 (hz_not_f z1 (Or.inl rfl) _) (hz_not_f z1 (Or.inl rfl) _) (hv_not_f _) (hv_not_f _) (hsym_ne e8 f1 hnot_8.1.symm)
      · exact card_inter_apex_le_one (hz_not_vw z1 (Or.inl rfl)).1 (hz_not_f z1 (Or.inl rfl) _) (hz_not_f z1 (Or.inl rfl) _) (hv_not_f _) (hv_not_f _) (hsym_ne e8 f2 hnot_8.2.1.symm)
      · exact card_inter_apex_le_one (hz_not_vw z1 (Or.inl rfl)).2 (hz_not_f z1 (Or.inl rfl) _) (hz_not_f z1 (Or.inl rfl) _) (hw_not_f _) (hw_not_f _) (hsym_ne e8 g1 hnot_8.2.2.1.symm)
      · exact card_inter_apex_le_one (hz_not_vw z1 (Or.inl rfl)).2 (hz_not_f z1 (Or.inl rfl) _) (hz_not_f z1 (Or.inl rfl) _) (hw_not_f _) (hw_not_f _) (hsym_ne e8 g2 hnot_8.2.2.2.symm)
    · rintro t (rfl | rfl | rfl | rfl)
      · exact card_inter_apex_le_one (hz_not_vw z2 (Or.inr rfl)).1 (hz_not_f z2 (Or.inr rfl) _) (hz_not_f z2 (Or.inr rfl) _) (hv_not_f _) (hv_not_f _) (hsym_ne e9 f1 hnot_9.1.symm)
      · exact card_inter_apex_le_one (hz_not_vw z2 (Or.inr rfl)).1 (hz_not_f z2 (Or.inr rfl) _) (hz_not_f z2 (Or.inr rfl) _) (hv_not_f _) (hv_not_f _) (hsym_ne e9 f2 hnot_9.2.1.symm)
      · exact card_inter_apex_le_one (hz_not_vw z2 (Or.inr rfl)).2 (hz_not_f z2 (Or.inr rfl) _) (hz_not_f z2 (Or.inr rfl) _) (hw_not_f _) (hw_not_f _) (hsym_ne e9 g1 hnot_9.2.2.1.symm)
      · exact card_inter_apex_le_one (hz_not_vw z2 (Or.inr rfl)).2 (hz_not_f z2 (Or.inr rfl) _) (hz_not_f z2 (Or.inr rfl) _) (hw_not_f _) (hw_not_f _) (hsym_ne e9 g2 hnot_9.2.2.2.symm)
    · rintro t (rfl | rfl | rfl)
      · exact card_inter_same_apex_le_one (fun h => hf12a (hf6_inj h)) (fun h => hf12b (hf6_inj h)) (fun h => hf12c (hf6_inj h)) (fun h => hf12d (hf6_inj h))
      · exact card_inter_apex_le_one hvw (hv_not_f _) (hv_not_f _) (hw_not_f _) (hw_not_f _) (hsym_ne f1 g1 hfg11)
      · exact card_inter_apex_le_one hvw (hv_not_f _) (hv_not_f _) (hw_not_f _) (hw_not_f _) (hsym_ne f1 g2 hfg12)
    · rintro t (rfl | rfl)
      · exact card_inter_apex_le_one hvw (hv_not_f _) (hv_not_f _) (hw_not_f _) (hw_not_f _) (hsym_ne f2 g1 hfg21)
      · exact card_inter_apex_le_one hvw (hv_not_f _) (hv_not_f _) (hw_not_f _) (hw_not_f _) (hsym_ne f2 g2 hfg22)
    · rintro t rfl
      exact card_inter_same_apex_le_one (fun h => hg12a (hf6_inj h)) (fun h => hg12b (hf6_inj h)) (fun h => hg12c (hf6_inj h)) (fun h => hg12d (hf6_inj h))
  refine ⟨by have h := packing_of_list hM L6 hcliq6 hpw6; simp only [L6, List.length_cons, List.length_nil] at h; exact h, ?_⟩
  intro tW htW hW8 hW9 hW_avoid
  have hdisj_vw_tri : ∀ (u : Fin 10) (p : Fin 6 × Fin 6), (u = v ∨ u = w) → p.1 ≠ p.2 →
      ((p.1 ≠ 5 ∧ p.2 ≠ 5) ∨ (p.1 ≠ 4 ∧ p.2 ≠ 4)) → (tW ∩ {u, f6 p.1, f6 p.2}).card ≤ 1 := by
    intro u p hu hpn hp45
    apply card_inter_triple_le_one
    intro x hx y hy hxy hxt hyt
    have hx_av := hW_avoid x hx; have hy_av := hW_avoid y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxt hyt
    have hnot_u : ∀ z ∈ tW, z ≠ u := fun z hz => by rcases hu with rfl | rfl; exact (hW_avoid z hz).1; exact (hW_avoid z hz).2.1
    have hmust : ∀ i : Fin 6, f6 i ∈ tW → i = 4 ∨ i = 5 := fun i hi => by
      by_contra h; push Not at h; exact (hW_avoid _ hi).2.2 i (by omega) rfl
    rcases hxt with rfl | rfl | rfl
    · exact absurd rfl (hnot_u _ hx)
    · rcases hyt with rfl | rfl | rfl
      · exact absurd rfl (hnot_u _ hy)
      · exact hxy rfl
      · rcases hmust p.1 hx with h1 | h1 <;> rcases hmust p.2 hy with h2 | h2
        · exact hpn (h1.trans h2.symm)
        · rcases hp45 with ⟨_, h5⟩ | ⟨h4, _⟩; exact h5 h2; exact h4 h1
        · rcases hp45 with ⟨h5, _⟩ | ⟨_, h4⟩; exact h5 h1; exact h4 h2
        · exact hpn (h1.trans h2.symm)
    · rcases hyt with rfl | rfl | rfl
      · exact absurd rfl (hnot_u _ hy)
      · rcases hmust p.2 hx with h2 | h2 <;> rcases hmust p.1 hy with h1 | h1
        · exact hpn (h1.trans h2.symm)
        · rcases hp45 with ⟨h5, _⟩ | ⟨_, h4⟩; exact h5 h1; exact h4 h2
        · rcases hp45 with ⟨_, h5⟩ | ⟨h4, _⟩; exact h5 h2; exact h4 h1
        · exact hpn (h1.trans h2.symm)
      · exact hxy rfl
  have h7 := packing_of_list hM (tW :: L6)
    (fun t ht => by rcases List.mem_cons.mp ht with rfl | ht; exact htW; exact hcliq6 t ht)
    (by
      rw [List.pairwise_cons]; refine ⟨?_, hpw6⟩
      intro t ht; simp only [L6, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hW8
      · exact hW9
      · exact hdisj_vw_tri v f1 (Or.inl rfl) hf1n (Or.inl ⟨hf1a, hf1b⟩)
      · exact hdisj_vw_tri v f2 (Or.inl rfl) hf2n (Or.inl ⟨hf2a, hf2b⟩)
      · exact hdisj_vw_tri w g1 (Or.inr rfl) hg1n (Or.inr ⟨hg1a, hg1b⟩)
      · exact hdisj_vw_tri w g2 (Or.inr rfl) hg2n (Or.inr ⟨hg2a, hg2b⟩))
  simp only [L6, List.length_cons, List.length_nil] at h7; exact h7

private lemma exists_triangle_of_card4_edges5 {G : SimpleGraph (Fin 10)} [DecidableRel G.Adj]
    {a0 a1 z1 z2 : Fin 10}
    (ha01 : a0 ≠ a1) (ha0z1 : a0 ≠ z1) (ha0z2 : a0 ≠ z2) (ha1z1 : a1 ≠ z1) (ha1z2 : a1 ≠ z2) (hz12 : z1 ≠ z2)
    (hEU5 : 5 ≤ (G.edgeFinset.filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ ({a0, a1, z1, z2} : Finset (Fin 10)) ∧ b ∈ ({a0, a1, z1, z2} : Finset (Fin 10))), fun _ _ => by simp [and_comm]⟩ e)).card) :
    ∃ tW : Finset (Fin 10), tW ⊆ {a0, a1, z1, z2} ∧ G.IsNClique 3 tW := by
  let U : Finset (Fin 10) := {a0, a1, z1, z2}
  have hU4 : U.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [ha01, ha0z1, ha0z2]),
      Finset.card_insert_of_notMem (by simp [ha1z1, ha1z2]), Finset.card_pair hz12]
  let EU := G.edgeFinset.filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ U ∧ b ∈ U), fun _ _ => by simp [and_comm]⟩ e)
  let MU := (missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ U ∧ b ∈ U), fun _ _ => by simp [and_comm]⟩ e)
  have hMU_le1 : MU.card ≤ 1 := by
    have hdisj : Disjoint EU MU := by
      rw [Finset.disjoint_left]; intro e h1 h2; rw [Finset.mem_filter] at h1 h2
      induction e using Sym2.ind with | _ a b => exact (mem_missingEdges.mp h2.1).2 (SimpleGraph.mem_edgeFinset.mp h1.1)
    let g : Sym2 (Fin 10) → Finset (Fin 10) := Sym2.lift ⟨fun a b => {a, b}, fun _ _ => Finset.pair_comm _ _⟩
    have hsub : (EU ∪ MU).image g ⊆ U.powersetCard 2 := by
      intro s hs; rcases Finset.mem_image.mp hs with ⟨e, he, rfl⟩
      rcases Finset.mem_union.mp he with he | he <;>
        (rw [Finset.mem_filter] at he; induction e using Sym2.ind with
         | _ a b =>
           simp only [Sym2.lift_mk, decide_eq_true_eq, g] at he ⊢
           refine Finset.mem_powersetCard.mpr ⟨by intro z hz; simp at hz; rcases hz with rfl | rfl; exact he.2.1; exact he.2.2, Finset.card_pair ?_⟩
           first | exact G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he.1) | exact (mem_missingEdges.mp he.1).1)
    have hinj : Set.InjOn g ((EU ∪ MU : Finset (Sym2 (Fin 10))) : Set (Sym2 (Fin 10))) := by
      intro e1 _ e2 _ heq; induction e1 using Sym2.ind with | _ a b => induction e2 using Sym2.ind with | _ c d =>
      simp only [g, Sym2.lift_mk] at heq
      have ha : a ∈ ({c, d} : Finset (Fin 10)) := heq ▸ by simp
      have hb : b ∈ ({c, d} : Finset (Fin 10)) := heq ▸ by simp
      have hc : c ∈ ({a, b} : Finset (Fin 10)) := heq.symm ▸ by simp
      have hd : d ∈ ({a, b} : Finset (Fin 10)) := heq.symm ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd; rw [Sym2.eq_iff]; grind
    have hle := Finset.card_le_card hsub
    have hch4 : Nat.choose 4 2 = 6 := by decide
    rw [Finset.card_image_of_injOn hinj, Finset.card_union_of_disjoint hdisj, Finset.card_powersetCard, hU4, hch4] at hle
    change 5 ≤ EU.card at hEU5; omega
  have htry : ∀ x y z : Fin 10, x ∈ U → y ∈ U → z ∈ U → G.Adj x y → G.Adj y z → G.Adj x z →
      ∃ tW : Finset (Fin 10), tW ⊆ U ∧ G.IsNClique 3 tW := fun x y z hx hy hz h1 h2 h3 =>
    ⟨{x, y, z}, fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl <;> assumption, isNClique3_triple h1 h2 h3⟩
  by_cases h1 : G.Adj a0 a1 ∧ G.Adj a1 z1 ∧ G.Adj a0 z1
  · exact htry a0 a1 z1 (by simp [U]) (by simp [U]) (by simp [U]) h1.1 h1.2.1 h1.2.2
  by_cases h2 : G.Adj a0 a1 ∧ G.Adj a1 z2 ∧ G.Adj a0 z2
  · exact htry a0 a1 z2 (by simp [U]) (by simp [U]) (by simp [U]) h2.1 h2.2.1 h2.2.2
  by_cases h3 : G.Adj a0 z1 ∧ G.Adj z1 z2 ∧ G.Adj a0 z2
  · exact htry a0 z1 z2 (by simp [U]) (by simp [U]) (by simp [U]) h3.1 h3.2.1 h3.2.2
  by_cases h4 : G.Adj a1 z1 ∧ G.Adj z1 z2 ∧ G.Adj a1 z2
  · exact htry a1 z1 z2 (by simp [U]) (by simp [U]) (by simp [U]) h4.1 h4.2.1 h4.2.2
  exfalso
  have hmiss2 : ∀ x y : Fin 10, x ∈ U → y ∈ U → x ≠ y → ¬ G.Adj x y →
      ∀ p q : Fin 10, p ∈ U → q ∈ U → p ≠ q → ¬ G.Adj p q → s(x, y) = s(p, q) := by
    intro x y hx hy hxy hna p q hp hq hpq hnb; by_contra hne
    have hsub : ({s(x, y), s(p, q)} : Finset (Sym2 (Fin 10))) ⊆ MU := by
      intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨hxy, hna⟩, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hx, hy⟩⟩
      · exact Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨hpq, hnb⟩, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hp, hq⟩⟩
    have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; omega
  have hne_s : ∀ x y p q : Fin 10, (x ≠ p ∧ x ≠ q) ∨ (y ≠ p ∧ y ≠ q) → s(x, y) ≠ s(p, q) := by
    intro x y p q h heq; rw [Sym2.eq_iff] at heq; rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1 rfl
    · exact h2 rfl
    · exact h2 rfl
    · exact h1 rfl
  by_cases haa : G.Adj a0 a1
  · by_cases haz1 : G.Adj a0 z1
    · have hna1z1 : ¬ G.Adj a1 z1 := fun h => h1 ⟨haa, h, haz1⟩
      have hna0z2 : G.Adj a0 z2 := by by_contra h; exact hne_s a1 z1 a0 z2 (Or.inl ⟨ha01.symm, ha1z2⟩) (hmiss2 a1 z1 (by simp [U]) (by simp [U]) ha1z1 hna1z1 a0 z2 (by simp [U]) (by simp [U]) ha0z2 h)
      have hna1z2 : G.Adj a1 z2 := by by_contra h; exact hne_s a1 z1 a1 z2 (Or.inr ⟨ha1z1.symm, hz12⟩) (hmiss2 a1 z1 (by simp [U]) (by simp [U]) ha1z1 hna1z1 a1 z2 (by simp [U]) (by simp [U]) ha1z2 h)
      exact h2 ⟨haa, hna1z2, hna0z2⟩
    · have hna1z1 : G.Adj a1 z1 := by by_contra h; exact hne_s a0 z1 a1 z1 (Or.inl ⟨ha01, ha0z1⟩) (hmiss2 a0 z1 (by simp [U]) (by simp [U]) ha0z1 haz1 a1 z1 (by simp [U]) (by simp [U]) ha1z1 h)
      have hna1z2 : G.Adj a1 z2 := by by_contra h; exact hne_s a0 z1 a1 z2 (Or.inl ⟨ha01, ha0z2⟩) (hmiss2 a0 z1 (by simp [U]) (by simp [U]) ha0z1 haz1 a1 z2 (by simp [U]) (by simp [U]) ha1z2 h)
      have hnz1z2 : G.Adj z1 z2 := by by_contra h; exact hne_s a0 z1 z1 z2 (Or.inl ⟨ha0z1, ha0z2⟩) (hmiss2 a0 z1 (by simp [U]) (by simp [U]) ha0z1 haz1 z1 z2 (by simp [U]) (by simp [U]) hz12 h)
      exact h4 ⟨hna1z1, hnz1z2, hna1z2⟩
  · have hna0z1 : G.Adj a0 z1 := by by_contra h; exact hne_s a0 a1 a0 z1 (Or.inr ⟨ha01.symm, ha1z1⟩) (hmiss2 a0 a1 (by simp [U]) (by simp [U]) ha01 haa a0 z1 (by simp [U]) (by simp [U]) ha0z1 h)
    have hna0z2 : G.Adj a0 z2 := by by_contra h; exact hne_s a0 a1 a0 z2 (Or.inr ⟨ha01.symm, ha1z2⟩) (hmiss2 a0 a1 (by simp [U]) (by simp [U]) ha01 haa a0 z2 (by simp [U]) (by simp [U]) ha0z2 h)
    have hnz1z2 : G.Adj z1 z2 := by by_contra h; exact hne_s a0 a1 z1 z2 (Or.inl ⟨ha0z1, ha0z2⟩) (hmiss2 a0 a1 (by simp [U]) (by simp [U]) ha01 haa z1 z2 (by simp [U]) (by simp [U]) hz12 h)
    exact h3 ⟨hna0z1, hnz1z2, hna0z2⟩

-- Lemma 5 for n=10, deg 5: two non-adjacent deg-5 vertices with |N(v) ∩ N(w)| = 4!
private lemma no_minimal_10_deg5_s4 {k : ℕ} {G : SimpleGraph (Fin 10)} [DecidableRel G.Adj]
    (hM : MinimalHyp 10 G k) {v w : Fin 10} (hvw : v ≠ w) (hnadj : ¬ G.Adj v w)
    (hdv : G.degree v = 5) (hdw : G.degree w = 5)
    (hS4 : (G.neighborFinset v ∩ G.neighborFinset w).card = 4) : False := by
  let S := G.neighborFinset v ∩ G.neighborFinset w
  let A0 := G.neighborFinset v \ S
  let A1 := G.neighborFinset w \ S
  have hA0_1 : A0.card = 1 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, SimpleGraph.card_neighborFinset_eq_degree, hdv, hS4]
  have hA1_1 : A1.card = 1 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, SimpleGraph.card_neighborFinset_eq_degree, hdw, hS4]
  rcases card_finset_eq_four hS4 with ⟨s0, s1, s2, s3, hs01, hs02, hs03, hs12, hs13, hs23, hSeq0⟩
  have hSeq : S = {s0, s1, s2, s3} := hSeq0
  rcases Finset.card_eq_one.mp hA0_1 with ⟨a0, hA0eq⟩
  rcases Finset.card_eq_one.mp hA1_1 with ⟨a1, hA1eq⟩
  have hs0S : s0 ∈ S := hSeq ▸ by simp
  have hs1S : s1 ∈ S := hSeq ▸ by simp
  have hs2S : s2 ∈ S := hSeq ▸ by simp
  have hs3S : s3 ∈ S := hSeq ▸ by simp
  have ha0 : a0 ∈ A0 := hA0eq ▸ by simp
  have ha1 : a1 ∈ A1 := hA1eq ▸ by simp
  have ha0_notS : a0 ∉ S := (Finset.mem_sdiff.mp ha0).2
  have ha1_notS : a1 ∉ S := (Finset.mem_sdiff.mp ha1).2
  have ha01 : a0 ≠ a1 := fun h => ha0_notS (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp ha0).1, h ▸ (Finset.mem_sdiff.mp ha1).1⟩)
  have hv_ne_S : ∀ s ∈ S, v ≠ s := fun s hs => G.ne_of_adj ((G.mem_neighborFinset v s).mp (Finset.mem_inter.mp hs).1)
  have hw_ne_S : ∀ s ∈ S, w ≠ s := fun s hs => G.ne_of_adj ((G.mem_neighborFinset w s).mp (Finset.mem_inter.mp hs).2)
  have hv_ne_a0 : v ≠ a0 := G.ne_of_adj ((G.mem_neighborFinset v a0).mp (Finset.mem_sdiff.mp ha0).1)
  have hw_ne_a1 : w ≠ a1 := G.ne_of_adj ((G.mem_neighborFinset w a1).mp (Finset.mem_sdiff.mp ha1).1)
  have hv_ne_a1 : v ≠ a1 := fun h => hnadj ((G.mem_neighborFinset w v).mp (h ▸ (Finset.mem_sdiff.mp ha1).1)).symm
  have hw_ne_a0 : w ≠ a0 := fun h => hnadj ((G.mem_neighborFinset v w).mp (h ▸ (Finset.mem_sdiff.mp ha0).1))
  let F6set := insert a0 (insert a1 S)
  have hF6_card : F6set.card = 6 := by
    rw [Finset.card_insert_of_notMem (by simp [ha01, ha0_notS]), Finset.card_insert_of_notMem ha1_notS, hS4]
  let W := (Finset.univ : Finset (Fin 10)) \ insert v (insert w F6set)
  have hv_notF6 : v ∉ F6set := by
    simp only [F6set, Finset.mem_insert, not_or]; exact ⟨hv_ne_a0, hv_ne_a1, fun h => hv_ne_S v h rfl⟩
  have hw_notF6 : w ∉ F6set := by
    simp only [F6set, Finset.mem_insert, not_or]; exact ⟨hw_ne_a0, hw_ne_a1, fun h => hw_ne_S w h rfl⟩
  have hW2 : W.card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem (by simp [hvw, hv_notF6]), Finset.card_insert_of_notMem hw_notF6, hF6_card]
  rcases Finset.card_eq_two.mp hW2 with ⟨z1, z2, hz12, hWeq⟩
  have hz1W : z1 ∈ W := hWeq ▸ by simp
  have hz2W : z2 ∈ W := hWeq ▸ by simp
  let U : Finset (Fin 10) := {a0, a1, z1, z2}
  have hz_notF6 : ∀ z ∈ W, z ∉ F6set ∧ z ≠ v ∧ z ≠ w := fun z hz => by
    have h := (Finset.mem_sdiff.mp hz).2
    simp only [Finset.mem_insert, not_or] at h
    exact ⟨h.2.2, h.1, h.2.1⟩
  have hU4 : U.card = 4 := by
    have h1 := (hz_notF6 z1 hz1W).1; have h2 := (hz_notF6 z2 hz2W).1
    simp only [F6set, Finset.mem_insert, not_or] at h1 h2
    rw [Finset.card_insert_of_notMem (by simp [ha01, Ne.symm h1.1, Ne.symm h2.1]),
      Finset.card_insert_of_notMem (by simp [Ne.symm h1.2.1, Ne.symm h2.2.1]), Finset.card_pair hz12]
  -- Embed Fin 6 -> [s0, s1, s2, s3, a0, a1]!
  let L6v : List (Fin 10) := [s0, s1, s2, s3, a0, a1]
  have hnd6 : L6v.Nodup := by
    simp only [L6v, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hs01, hs02, hs03, fun h => ha0_notS (h ▸ hs0S), fun h => ha1_notS (h ▸ hs0S)⟩,
      ⟨hs12, hs13, fun h => ha0_notS (h ▸ hs1S), fun h => ha1_notS (h ▸ hs1S)⟩,
      ⟨hs23, fun h => ha0_notS (h ▸ hs2S), fun h => ha1_notS (h ▸ hs2S)⟩,
      ⟨fun h => ha0_notS (h ▸ hs3S), fun h => ha1_notS (h ▸ hs3S)⟩, ha01⟩
  let f6 : Fin 6 → Fin 10 := fun i => L6v[i.val]'(by simp [L6v])
  have hf6_inj : Function.Injective f6 := fn_of_nodup_list L6v rfl hnd6
  have hf6_im : Finset.univ.image f6 = F6set := by
    ext z; constructor
    · intro hz; rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
      fin_cases i <;> simp only [f6, L6v, F6set, Finset.mem_insert]
      · exact Or.inr (Or.inr hs0S)
      · exact Or.inr (Or.inr hs1S)
      · exact Or.inr (Or.inr hs2S)
      · exact Or.inr (Or.inr hs3S)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · intro hz; simp only [F6set, Finset.mem_insert] at hz
      rcases hz with rfl | rfl | hzS
      · exact Finset.mem_image.mpr ⟨4, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨5, Finset.mem_univ _, rfl⟩
      · rw [hSeq] at hzS; simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
        rcases hzS with rfl | rfl | rfl | rfl
        · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩
  have hf6_in_S : ∀ i : Fin 6, i.val < 4 → f6 i ∈ S := fun i hi => by
    fin_cases i <;> first | exact hs0S | exact hs1S | exact hs2S | exact hs3S | (exfalso; dsimp at hi; omega)
  have hnv6 : ∀ i : Fin 6, i ≠ 5 → G.Adj v (f6 i) := fun i hi => by
    fin_cases i
    · exact (G.mem_neighborFinset v s0).mp (Finset.mem_inter.mp hs0S).1
    · exact (G.mem_neighborFinset v s1).mp (Finset.mem_inter.mp hs1S).1
    · exact (G.mem_neighborFinset v s2).mp (Finset.mem_inter.mp hs2S).1
    · exact (G.mem_neighborFinset v s3).mp (Finset.mem_inter.mp hs3S).1
    · exact (G.mem_neighborFinset v a0).mp (Finset.mem_sdiff.mp ha0).1
    · exact absurd rfl hi
  have hnw6 : ∀ i : Fin 6, i ≠ 4 → G.Adj w (f6 i) := fun i hi => by
    fin_cases i
    · exact (G.mem_neighborFinset w s0).mp (Finset.mem_inter.mp hs0S).2
    · exact (G.mem_neighborFinset w s1).mp (Finset.mem_inter.mp hs1S).2
    · exact (G.mem_neighborFinset w s2).mp (Finset.mem_inter.mp hs2S).2
    · exact (G.mem_neighborFinset w s3).mp (Finset.mem_inter.mp hs3S).2
    · exact absurd rfl hi
    · exact (G.mem_neighborFinset w a1).mp (Finset.mem_sdiff.mp ha1).1
  have hv_not_f6 : ∀ i : Fin 6, v ≠ f6 i := fun i h => hv_notF6 (h ▸ hf6_im ▸ Finset.mem_image_of_mem f6 (Finset.mem_univ i))
  have hw_not_f6 : ∀ i : Fin 6, w ≠ f6 i := fun i h => hw_notF6 (h ▸ hf6_im ▸ Finset.mem_image_of_mem f6 (Finset.mem_univ i))
  have hz_not_f6 : ∀ z, (z = z1 ∨ z = z2) → ∀ i : Fin 6, z ≠ f6 i := fun z hz i h => by
    have hzW : z ∈ W := by rcases hz with rfl | rfl; exact hz1W; exact hz2W
    exact (hz_notF6 z hzW).1 (h ▸ hf6_im ▸ Finset.mem_image_of_mem f6 (Finset.mem_univ i))
  have hz_not_vw : ∀ z, (z = z1 ∨ z = z2) → z ≠ v ∧ z ≠ w := fun z hz => by
    have hzW : z ∈ W := by rcases hz with rfl | rfl; exact hz1W; exact hz2W
    exact (hz_notF6 z hzW).2
  -- Bipartition R = S: 2*k + 1 <= ES.card + EU.card + 2!
  let ES := G.edgeFinset.filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ S ∧ b ∈ S), fun _ _ => by simp [and_comm]⟩ e)
  let EU := G.edgeFinset.filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ U ∧ b ∈ U), fun _ _ => by simp [and_comm]⟩ e)
  have hES_le6 : ES.card ≤ 6 := by
    have h1 := card_edges_in_set_le_choose G S
    have hch4 : Nat.choose 4 2 = 6 := by decide
    rw [hS4, hch4] at h1; exact h1
  have hEU_le6 : EU.card ≤ 6 := by
    have h1 := card_edges_in_set_le_choose G U
    have hch4 : Nat.choose 4 2 = 6 := by decide
    rw [hU4, hch4] at h1; exact h1
  have hbip_S : 2 * k + 1 ≤ ES.card + EU.card + 2 := by
    have hbip := bipartition_lower hM S
    have hsub : internalEdges G S ⊆ (ES ∪ EU) ∪ {s(v, a0), s(w, a1)} := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_internalEdges] at he
        by_cases ha : a ∈ S
        · have hb : b ∈ S := he.2.mp ha
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he.1, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨ha, hb⟩⟩))
        · have hb : b ∉ S := fun h => ha (he.2.mpr h)
          have hneS_mem : ∀ x, x ∉ S → x ≠ v → x ≠ w → x ∈ U := fun x hxS hxv hxw => by
            by_cases hxF : x ∈ F6set
            · simp only [F6set, Finset.mem_insert] at hxF; rcases hxF with rfl | rfl | hxS'; simp [U]; simp [U]; exact absurd hxS' hxS
            · have hxW : x ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hxv, hxw, hxF]⟩
              rw [hWeq] at hxW; simp only [Finset.mem_insert, Finset.mem_singleton] at hxW
              rcases hxW with rfl | rfl <;> simp [U]
          by_cases hav : a = v
          · subst hav
            have hbA0 : b ∈ A0 := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset a b).mpr he.1, hb⟩
            rw [hA0eq, Finset.mem_singleton] at hbA0; subst hbA0; simp
          by_cases hbv : b = v
          · subst hbv
            have haA0 : a ∈ A0 := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset b a).mpr he.1.symm, ha⟩
            rw [hA0eq, Finset.mem_singleton] at haA0; subst haA0; rw [Sym2.eq_swap]; simp
          by_cases haw : a = w
          · subst haw
            have hbA1 : b ∈ A1 := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset a b).mpr he.1, hb⟩
            rw [hA1eq, Finset.mem_singleton] at hbA1; subst hbA1; simp
          by_cases hbw : b = w
          · subst hbw
            have haA1 : a ∈ A1 := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset b a).mpr he.1.symm, ha⟩
            rw [hA1eq, Finset.mem_singleton] at haA1; subst haA1; rw [Sym2.eq_swap]; simp
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he.1,
            by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hneS_mem a ha hav haw, hneS_mem b hb hbv hbw⟩⟩))
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (ES ∪ EU) {s(v, a0), s(w, a1)}
    have h3 := Finset.card_union_le ES EU
    have h4 : ({s(v, a0), s(w, a1)} : Finset (Sym2 (Fin 10))).card ≤ 2 := by
      have := Finset.card_insert_le s(v, a0) {s(w, a1)}; rw [Finset.card_singleton] at this; exact this
    omega
  -- Extract valid (m0, m1) ∈ validM01_s4 capturing the <=1 missing edges in N[v] and N[w]!
  let MNv := (missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ insert v (G.neighborFinset v) ∧ b ∈ insert v (G.neighborFinset v)), fun _ _ => by simp [and_comm]⟩ e)
  let MNw := (missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ insert w (G.neighborFinset w) ∧ b ∈ insert w (G.neighborFinset w)), fun _ _ => by simp [and_comm]⟩ e)
  have hMNv_le1 : MNv.card ≤ 1 := card_missing_in_deg5_closed hM hdv
  have hMNw_le1 : MNw.card ≤ 1 := card_missing_in_deg5_closed hM hdw
  have hmem_Nv_f6 : ∀ i : Fin 6, i ≠ 5 → f6 i ∈ insert v (G.neighborFinset v) := fun i hi =>
    Finset.mem_insert_of_mem ((G.mem_neighborFinset v _).mpr (hnv6 i hi))
  have hmem_Nw_f6 : ∀ i : Fin 6, i ≠ 4 → f6 i ∈ insert w (G.neighborFinset w) := fun i hi =>
    Finset.mem_insert_of_mem ((G.mem_neighborFinset w _).mpr (hnw6 i hi))
  have hex_m01 : ∃ m0 m1 : Fin 6 × Fin 6, (m0, m1) ∈ validM01_s4 ∧
      (∀ a b : Fin 6, a ≠ 5 → b ≠ 5 → a ≠ b → ¬ G.Adj (f6 a) (f6 b) → s(a, b) = s(m0.1, m0.2)) ∧
      (∀ a b : Fin 6, a ≠ 4 → b ≠ 4 → a ≠ b → ¬ G.Adj (f6 a) (f6 b) → s(a, b) = s(m1.1, m1.2)) := by
    have huniq_v : ∀ a b c d : Fin 6, a ≠ 5 → b ≠ 5 → c ≠ 5 → d ≠ 5 → a ≠ b → c ≠ d →
        ¬ G.Adj (f6 a) (f6 b) → ¬ G.Adj (f6 c) (f6 d) → s(a, b) = s(c, d) := by
      intro a b c d ha hb hc hd hab hcd hnab hncd
      by_contra hne
      have hne_f : s(f6 a, f6 b) ≠ s(f6 c, f6 d) := fun h => hne (by rw [Sym2.eq_iff] at h ⊢; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inl ⟨hf6_inj h1, hf6_inj h2⟩; exact Or.inr ⟨hf6_inj h1, hf6_inj h2⟩)
      have hsub : ({s(f6 a, f6 b), s(f6 c, f6 d)} : Finset (Sym2 (Fin 10))) ⊆ MNv := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨fun h => hab (hf6_inj h), hnab⟩, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hmem_Nv_f6 a ha, hmem_Nv_f6 b hb⟩⟩
        · exact Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨fun h => hcd (hf6_inj h), hncd⟩, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hmem_Nv_f6 c hc, hmem_Nv_f6 d hd⟩⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair hne_f] at this; omega
    have huniq_w : ∀ a b c d : Fin 6, a ≠ 4 → b ≠ 4 → c ≠ 4 → d ≠ 4 → a ≠ b → c ≠ d →
        ¬ G.Adj (f6 a) (f6 b) → ¬ G.Adj (f6 c) (f6 d) → s(a, b) = s(c, d) := by
      intro a b c d ha hb hc hd hab hcd hnab hncd
      by_contra hne
      have hne_f : s(f6 a, f6 b) ≠ s(f6 c, f6 d) := fun h => hne (by rw [Sym2.eq_iff] at h ⊢; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inl ⟨hf6_inj h1, hf6_inj h2⟩; exact Or.inr ⟨hf6_inj h1, hf6_inj h2⟩)
      have hsub : ({s(f6 a, f6 b), s(f6 c, f6 d)} : Finset (Sym2 (Fin 10))) ⊆ MNw := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨fun h => hab (hf6_inj h), hnab⟩, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hmem_Nw_f6 a ha, hmem_Nw_f6 b hb⟩⟩
        · exact Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨fun h => hcd (hf6_inj h), hncd⟩, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hmem_Nw_f6 c hc, hmem_Nw_f6 d hd⟩⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair hne_f] at this; omega
    by_cases hS_miss : ∃ p ∈ pairs6_S, ¬ G.Adj (f6 p.1) (f6 p.2)
    · rcases hS_miss with ⟨p, hp, hnp⟩
      have hplt_all : ∀ q ∈ pairs6_S, q.1 ≠ q.2 ∧ q.1 ≠ 5 ∧ q.2 ≠ 5 ∧ q.1 ≠ 4 ∧ q.2 ≠ 4 := by decide
      have hplt := hplt_all p hp
      refine ⟨p, p, pairs6_S_in_valid p hp,
        fun a b ha hb hab hna => huniq_v a b p.1 p.2 ha hb hplt.2.1 hplt.2.2.1 hab hplt.1 hna hnp,
        fun a b ha hb hab hna => huniq_w a b p.1 p.2 ha hb hplt.2.2.2.1 hplt.2.2.2.2 hab hplt.1 hna hnp⟩
    · push Not at hS_miss
      have hS_adj : ∀ a b : Fin 6, a.val < 4 → b.val < 4 → a ≠ b → G.Adj (f6 a) (f6 b) := by
        intro a b ha hb hab
        rcases mem_pairs6_S_of_ne a b hab ha hb with h | h
        · exact hS_miss (a, b) h
        · exact (hS_miss (b, a) h).symm
      have hex_i0 : ∃ i0 : Fin 6, i0.val < 4 ∧ ∀ a b : Fin 6, a ≠ 5 → b ≠ 5 → a ≠ b → ¬ G.Adj (f6 a) (f6 b) → s(a, b) = s(i0, 4) := by
        by_cases h : ∃ i : Fin 6, i.val < 4 ∧ ¬ G.Adj (f6 i) (f6 4)
        · rcases h with ⟨i0, hi0, hni0⟩
          exact ⟨i0, hi0, fun a b ha hb hab hna => huniq_v a b i0 4 ha hb (by omega) (by decide) hab (by omega) hna hni0⟩
        · push Not at h
          refine ⟨0, by decide, fun a b ha hb hab hna => False.elim ?_⟩
          by_cases ha4 : a = 4
          · subst ha4; exact hna (h b (by omega)).symm
          by_cases hb4 : b = 4
          · subst hb4; exact hna (h a (by omega))
          exact hna (hS_adj a b (by omega) (by omega) hab)
      have hex_i1 : ∃ i1 : Fin 6, i1.val < 4 ∧ ∀ a b : Fin 6, a ≠ 4 → b ≠ 4 → a ≠ b → ¬ G.Adj (f6 a) (f6 b) → s(a, b) = s(i1, 5) := by
        by_cases h : ∃ i : Fin 6, i.val < 4 ∧ ¬ G.Adj (f6 i) (f6 5)
        · rcases h with ⟨i1, hi1, hni1⟩
          exact ⟨i1, hi1, fun a b ha hb hab hna => huniq_w a b i1 5 ha hb (by omega) (by decide) hab (by omega) hna hni1⟩
        · push Not at h
          refine ⟨0, by decide, fun a b ha hb hab hna => False.elim ?_⟩
          by_cases ha5 : a = 5
          · subst ha5; exact hna (h b (by omega)).symm
          by_cases hb5 : b = 5
          · subst hb5; exact hna (h a (by omega))
          exact hna (hS_adj a b (by omega) (by omega) hab)
      rcases hex_i0 with ⟨i0, hi0, hm0⟩
      rcases hex_i1 with ⟨i1, hi1, hm1⟩
      exact ⟨(i0, 4), (i1, 5), pairs6_01_only_in_valid i0 i1 hi0 hi1, hm0, hm1⟩
  rcases hex_m01 with ⟨m0, m1, hm01, hm0_only, hm1_only⟩
  have hpack := no_minimal_10_deg5_s4_pack hM hvw hz12 f6 hf6_inj hnv6 hnw6 hv_not_f6 hw_not_f6 hz_not_f6 hz_not_vw m0 m1 hm01 hm0_only hm1_only
  -- Subcase A: ES.card + EU.card <= 10 => k <= 5, need 6 triangles!
  by_cases hle10 : ES.card + EU.card ≤ 10
  · have hpick_z : ∀ z ∈ W, ∀ forb : Fin 6 × Fin 6,
        ∃ e : Fin 6 × Fin 6, (e.1 ≠ e.2 ∧ ¬ (e.1 = 4 ∧ e.2 = 5) ∧ ¬ (e.1 = 5 ∧ e.2 = 4)) ∧
          G.Adj z (f6 e.1) ∧ G.Adj z (f6 e.2) ∧ G.Adj (f6 e.1) (f6 e.2) ∧ s(e.1, e.2) ≠ s(forb.1, forb.2) := by
      intro z hz forb
      have hdz : 5 ≤ G.degree z := deg_ge_5 hM z
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdz
      have hsub : G.neighborFinset z ⊆ (G.neighborFinset z ∩ F6set) ∪ (W.erase z) := by
        intro u hu
        by_cases huF : u ∈ F6set
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, huF⟩)
        · have huv : u ≠ v := fun h => by subst h; exact (hz_notF6 z hz).1 (by
            have hnv_z : z ∈ G.neighborFinset u := (G.mem_neighborFinset u z).mpr ((G.mem_neighborFinset z u).mp hu).symm
            by_cases hzS : z ∈ S
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzS)
            · have hzA0 : z ∈ A0 := Finset.mem_sdiff.mpr ⟨hnv_z, hzS⟩
              rw [hA0eq, Finset.mem_singleton] at hzA0; rw [hzA0]; exact Finset.mem_insert_self _ _)
          have huw : u ≠ w := fun h => by subst h; exact (hz_notF6 z hz).1 (by
            have hnw_z : z ∈ G.neighborFinset u := (G.mem_neighborFinset u z).mpr ((G.mem_neighborFinset z u).mp hu).symm
            by_cases hzS : z ∈ S
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzS)
            · have hzA1 : z ∈ A1 := Finset.mem_sdiff.mpr ⟨hnw_z, hzS⟩
              rw [hA1eq, Finset.mem_singleton] at hzA1; rw [hzA1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset z u).mp hu)).symm,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [huv, huw, huF]⟩⟩)
      have hNF4 : 4 ≤ (G.neighborFinset z ∩ F6set).card := by
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le (G.neighborFinset z ∩ F6set) (W.erase z)
        rw [Finset.card_erase_of_mem hz, hW2] at h2; omega
      rcases Finset.exists_subset_card_eq hNF4 with ⟨T, hTsub, hT4⟩
      rcases card_finset_eq_four hT4 with ⟨t1, t2, t3, t4, ht12, ht13, ht14, ht23, ht24, ht34, hTeq⟩
      have hmemT : ∀ t ∈ ({t1, t2, t3, t4} : Finset (Fin 10)), t ∈ G.neighborFinset z ∧ t ∈ Finset.univ.image f6 := fun t ht => by
        have h := hTsub (hTeq ▸ ht); rw [Finset.mem_inter, ← hf6_im] at h; exact h
      rcases Finset.mem_image.mp (hmemT t1 (by simp)).2 with ⟨i1, _, hi1⟩
      rcases Finset.mem_image.mp (hmemT t2 (by simp)).2 with ⟨i2, _, hi2⟩
      rcases Finset.mem_image.mp (hmemT t3 (by simp)).2 with ⟨i3, _, hi3⟩
      rcases Finset.mem_image.mp (hmemT t4 (by simp)).2 with ⟨i4, _, hi4⟩
      have hzi : ∀ i ∈ ({i1, i2, i3, i4} : Finset (Fin 6)), G.Adj z (f6 i) := fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · rw [hi1]; exact (G.mem_neighborFinset z _).mp (hmemT t1 (by simp)).1
        · rw [hi2]; exact (G.mem_neighborFinset z _).mp (hmemT t2 (by simp)).1
        · rw [hi3]; exact (G.mem_neighborFinset z _).mp (hmemT t3 (by simp)).1
        · rw [hi4]; exact (G.mem_neighborFinset z _).mp (hmemT t4 (by simp)).1
      have hI_card : ({i1, i2, i3, i4} : Finset (Fin 6)).card = 4 := by
        have h1 : i1 ≠ i2 := fun h => ht12 (by rw [← hi1, ← hi2, h])
        have h2 : i1 ≠ i3 := fun h => ht13 (by rw [← hi1, ← hi3, h])
        have h3 : i1 ≠ i4 := fun h => ht14 (by rw [← hi1, ← hi4, h])
        have h4 : i2 ≠ i3 := fun h => ht23 (by rw [← hi2, ← hi3, h])
        have h5 : i2 ≠ i4 := fun h => ht24 (by rw [← hi2, ← hi4, h])
        have h6 : i3 ≠ i4 := fun h => ht34 (by rw [← hi3, ← hi4, h])
        rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]),
          Finset.card_insert_of_notMem (by simp [h4, h5]), Finset.card_pair h6]
      -- Among the 6 pairs of {i1, i2, i3, i4}, at most 4 lie in {s(4,5), s(m0), s(m1), s(forb)}!
      let I4 : Finset (Fin 6) := {i1, i2, i3, i4}
      let Bad : Finset (Sym2 (Fin 6)) := {s(4, 5), s(m0.1, m0.2), s(m1.1, m1.2), s(forb.1, forb.2)}
      have hBad_le4 : Bad.card ≤ 4 := by
        have h1 := Finset.card_insert_le s(4, 5) {s(m0.1, m0.2), s(m1.1, m1.2), s(forb.1, forb.2)}
        have h2 := Finset.card_insert_le s(m0.1, m0.2) {s(m1.1, m1.2), s(forb.1, forb.2)}
        have h3 := Finset.card_insert_le s(m1.1, m1.2) {s(forb.1, forb.2)}
        rw [Finset.card_singleton] at h3; change ({s(4, 5), s(m0.1, m0.2), s(m1.1, m1.2), s(forb.1, forb.2)} : Finset _).card ≤ 4; omega
      let P6_I := (I4.powersetCard 2).image (fun s =>
        if h : s.card = 2 then s((Finset.card_eq_two.mp h).choose, (Finset.card_eq_two.mp h).choose_spec.choose) else s(0, 0))
      have hP6_I_card : P6_I.card = 6 := by
        have hinj : Set.InjOn (fun s : Finset (Fin 6) =>
            if h : s.card = 2 then s((Finset.card_eq_two.mp h).choose, (Finset.card_eq_two.mp h).choose_spec.choose) else s(0, 0))
            (I4.powersetCard 2 : Set (Finset (Fin 6))) := by
          intro s1 hs1 s2 hs2 heq; rw [Finset.mem_coe, Finset.mem_powersetCard] at hs1 hs2
          simp only [dif_pos hs1.2, dif_pos hs2.2, Sym2.eq_iff] at heq
          rw [(Finset.card_eq_two.mp hs1.2).choose_spec.choose_spec.2, (Finset.card_eq_two.mp hs2.2).choose_spec.choose_spec.2]
          rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact congrArg₂ (fun x y => ({x, y} : Finset (Fin 6))) ha hb
          · rw [Finset.pair_comm]; exact congrArg₂ (fun x y => ({x, y} : Finset (Fin 6))) hb ha
        have hch4 : Nat.choose 4 2 = 6 := by decide
        rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard, hI_card, hch4]
      have hpos : 0 < (P6_I \ Bad).card := by have := Finset.le_card_sdiff Bad P6_I; omega
      rcases Finset.card_pos.mp hpos with ⟨e, he⟩
      rw [Finset.mem_sdiff] at he
      rcases Finset.mem_image.mp he.1 with ⟨s, hs, rfl⟩
      rw [Finset.mem_powersetCard] at hs
      simp only [dif_pos hs.2] at he
      have hpq := (Finset.card_eq_two.mp hs.2).choose_spec.choose_spec
      have hmemI : ∀ x, x ∈ ({(Finset.card_eq_two.mp hs.2).choose, (Finset.card_eq_two.mp hs.2).choose_spec.choose} : Finset (Fin 6)) → x ∈ I4 :=
        fun x hx => hs.1 (hpq.2 ▸ hx)
      have haI : (Finset.card_eq_two.mp hs.2).choose ∈ I4 := hmemI _ (by simp)
      have hbI : (Finset.card_eq_two.mp hs.2).choose_spec.choose ∈ I4 := hmemI _ (by simp)
      have hnotBad : s((Finset.card_eq_two.mp hs.2).choose, (Finset.card_eq_two.mp hs.2).choose_spec.choose) ∉ Bad := he.2
      set a := (Finset.card_eq_two.mp hs.2).choose
      set b := (Finset.card_eq_two.mp hs.2).choose_spec.choose
      simp only [Bad, Finset.mem_insert, Finset.mem_singleton, not_or] at hnotBad
      have hnot45 : ¬ (a = 4 ∧ b = 5) ∧ ¬ (a = 5 ∧ b = 4) :=
        ⟨fun h => hnotBad.1 (by change s(a, b) = s(4, 5); rw [h.1, h.2]),
         fun h => hnotBad.1 (by change s(a, b) = s(4, 5); rw [h.1, h.2]; exact Sym2.eq_swap)⟩
      have hadj_ab : G.Adj (f6 a) (f6 b) := by
        by_contra hna
        by_cases ha5 : a = 5
        · have hb4 : b ≠ 4 := fun h => hnot45.2 ⟨ha5, h⟩
          exact hnotBad.2.2.1 (hm1_only a b (by omega) hb4 hpq.1 hna)
        by_cases hb5 : b = 5
        · have ha4 : a ≠ 4 := fun h => hnot45.1 ⟨h, hb5⟩
          exact hnotBad.2.2.1 (hm1_only a b ha4 (by omega) hpq.1 hna)
        exact hnotBad.2.1 (hm0_only a b ha5 hb5 hpq.1 hna)
      exact ⟨(a, b), ⟨hpq.1, hnot45.1, hnot45.2⟩, hzi a haI, hzi b hbI, hadj_ab, hnotBad.2.2.2⟩
    rcases hpick_z z1 hz1W (0, 0) with ⟨e8, he8, hz1a, hz1b, hab8, _⟩
    rcases hpick_z z2 hz2W e8 with ⟨e9, he9, hz2a, hz2b, hab9, hne89⟩
    have h6 := (hpack e8 e9 he8 he9 hne89.symm ⟨hz1a, hz1b, hab8⟩ ⟨hz2a, hz2b, hab9⟩).1
    omega
  -- Now Subcase B: ES.card + EU.card >= 11 (so k <= 6, need 7 triangles)!
  -- First note every z ∈ W has >= 2 neighbors in S!
  have hNS_ge2 : ∀ z ∈ W, 2 ≤ (G.neighborFinset z ∩ S).card := by
    intro z hz
    have hdz : 5 ≤ G.degree z := deg_ge_5 hM z
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdz
    have hsub : G.neighborFinset z ⊆ (G.neighborFinset z ∩ S) ∪ (U.erase z) := by
      intro u hu
      by_cases huS : u ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, huS⟩)
      · have huv : u ≠ v := fun h => by subst h; exact (hz_notF6 z hz).1 (by
          have hnv_z : z ∈ G.neighborFinset u := (G.mem_neighborFinset u z).mpr ((G.mem_neighborFinset z u).mp hu).symm
          by_cases hzS : z ∈ S; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzS)
          have hzA0 : z ∈ A0 := Finset.mem_sdiff.mpr ⟨hnv_z, hzS⟩; rw [hA0eq, Finset.mem_singleton] at hzA0; rw [hzA0]; simp [F6set])
        have huw : u ≠ w := fun h => by subst h; exact (hz_notF6 z hz).1 (by
          have hnw_z : z ∈ G.neighborFinset u := (G.mem_neighborFinset u z).mpr ((G.mem_neighborFinset z u).mp hu).symm
          by_cases hzS : z ∈ S; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzS)
          have hzA1 : z ∈ A1 := Finset.mem_sdiff.mpr ⟨hnw_z, hzS⟩; rw [hA1eq, Finset.mem_singleton] at hzA1; rw [hzA1]; simp [F6set])
        have huU : u ∈ U := by
          by_cases huF : u ∈ F6set
          · simp only [F6set, Finset.mem_insert] at huF; rcases huF with rfl | rfl | h; simp [U]; simp [U]; exact absurd h huS
          · have huW : u ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [huv, huw, huF]⟩
            rw [hWeq] at huW; simp only [Finset.mem_insert, Finset.mem_singleton] at huW
            rcases huW with rfl | rfl <;> simp [U]
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset z u).mp hu)).symm, huU⟩)
    have hzU : z ∈ U := by rw [hWeq] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> simp [U]
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (G.neighborFinset z ∩ S) (U.erase z)
    rw [Finset.card_erase_of_mem hzU, hU4] at h2; omega
  have hU_avoid : ∀ tW : Finset (Fin 10), tW ⊆ U → ∀ x ∈ tW, x ≠ v ∧ x ≠ w ∧ ∀ i : Fin 6, i.val < 4 → x ≠ f6 i := by
    intro tW htW x hx
    have hxU := htW hx; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hxU
    rcases hxU with hxU | hxU | hxU | hxU
    · rw [hxU]; exact ⟨hv_ne_a0.symm, hw_ne_a0.symm, fun i hi h => ha0_notS (h ▸ hf6_in_S i hi)⟩
    · rw [hxU]; exact ⟨hv_ne_a1.symm, hw_ne_a1.symm, fun i hi h => ha1_notS (h ▸ hf6_in_S i hi)⟩
    · rw [hxU]; exact ⟨(hz_not_vw z1 (Or.inl rfl)).1, (hz_not_vw z1 (Or.inl rfl)).2, fun i _ => hz_not_f6 z1 (Or.inl rfl) i⟩
    · rw [hxU]; exact ⟨(hz_not_vw z2 (Or.inr rfl)).1, (hz_not_vw z2 (Or.inr rfl)).2, fun i _ => hz_not_f6 z2 (Or.inr rfl) i⟩
  have hU_disj_z : ∀ z : Fin 10, (z = z1 ∨ z = z2) → ∀ tW : Finset (Fin 10), tW ⊆ U →
      ∀ a b : Fin 6, a.val < 4 → b.val < 4 → (tW ∩ {z, f6 a, f6 b}).card ≤ 1 := by
    intro z _ tW htW a b ha hb
    apply card_inter_triple_le_one
    intro x hx y hy hxy hxt hyt
    have hx_av := hU_avoid tW htW x hx; have hy_av := hU_avoid tW htW y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxt hyt
    rcases hxt with rfl | rfl | rfl <;> rcases hyt with rfl | rfl | rfl
    · exact hxy rfl
    · exact hy_av.2.2 a ha rfl
    · exact hy_av.2.2 b hb rfl
    · exact hx_av.2.2 a ha rfl
    · exact hx_av.2.2 a ha rfl
    · exact hx_av.2.2 a ha rfl
    · exact hx_av.2.2 b hb rfl
    · exact hx_av.2.2 b hb rfl
    · exact hx_av.2.2 b hb rfl
  have hdisj_U : a0 ≠ z1 ∧ a0 ≠ z2 ∧ a1 ≠ z1 ∧ a1 ≠ z2 := by
    have h1 := (hz_notF6 z1 hz1W).1; have h2 := (hz_notF6 z2 hz2W).1
    simp only [F6set, Finset.mem_insert, not_or] at h1 h2
    exact ⟨Ne.symm h1.1, Ne.symm h2.1, Ne.symm h1.2.1, Ne.symm h2.2.1⟩
  have hU_tri : 5 ≤ EU.card → ∃ tW : Finset (Fin 10), tW ⊆ U ∧ G.IsNClique 3 tW :=
    exists_triangle_of_card4_edges5 ha01 hdisj_U.1 hdisj_U.2.1 hdisj_U.2.2.1 hdisj_U.2.2.2 hz12
  -- Helper: get index i ∈ Fin 6 (i.val < 4) for any s ∈ S!
  have hS_to_i : ∀ s ∈ S, ∃ i : Fin 6, i.val < 4 ∧ f6 i = s := fun s hs => by
    rw [hSeq] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
  -- Split Subcase B into (B1) ES.card = 6 vs (B2) ES.card <= 5 (so EU.card = 6)!
  by_cases hES6 : ES.card = 6
  · have hS_all_adj : ∀ a b : Fin 6, a.val < 4 → b.val < 4 → a ≠ b → G.Adj (f6 a) (f6 b) := by
      intro a b ha hb hab
      by_contra hna
      have hsub : ES.image (Sym2.lift ⟨fun x y => ({x, y} : Finset (Fin 10)), fun _ _ => Finset.pair_comm _ _⟩) ⊆
          (S.powersetCard 2).erase {f6 a, f6 b} := by
        intro s hs; rcases Finset.mem_image.mp hs with ⟨e, he, rfl⟩
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ x y =>
          simp only [Sym2.lift_mk, decide_eq_true_eq] at he ⊢
          refine Finset.mem_erase.mpr ⟨fun heq => ?_, Finset.mem_powersetCard.mpr ⟨by intro z hz; simp at hz; rcases hz with rfl | rfl; exact he.2.1; exact he.2.2, Finset.card_pair (G.ne_of_adj he.1)⟩⟩
          have hx : f6 a ∈ ({x, y} : Finset (Fin 10)) := heq.symm ▸ by simp
          have hy : f6 b ∈ ({x, y} : Finset (Fin 10)) := heq.symm ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with hx | hx <;> rcases hy with hy | hy
          · exact hab (hf6_inj (hx.trans hy.symm))
          · exact hna (hx ▸ hy ▸ he.1)
          · exact hna (hx ▸ hy ▸ he.1.symm)
          · exact hab (hf6_inj (hx.trans hy.symm))
      have hinj : Set.InjOn (Sym2.lift ⟨fun x y => ({x, y} : Finset (Fin 10)), fun _ _ => Finset.pair_comm _ _⟩) (ES : Set (Sym2 (Fin 10))) := by
        intro e1 _ e2 _ heq; induction e1 using Sym2.ind with | _ x y => induction e2 using Sym2.ind with | _ c d =>
        simp only [Sym2.lift_mk] at heq
        have ha' : x ∈ ({c, d} : Finset (Fin 10)) := heq ▸ by simp
        have hb' : y ∈ ({c, d} : Finset (Fin 10)) := heq ▸ by simp
        have hc' : c ∈ ({x, y} : Finset (Fin 10)) := heq.symm ▸ by simp
        have hd' : d ∈ ({x, y} : Finset (Fin 10)) := heq.symm ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb' hc' hd'; rw [Sym2.eq_iff]; grind
      have hle := Finset.card_le_card hsub
      have hch4 : Nat.choose 4 2 = 6 := by decide
      rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_powersetCard.mpr ⟨by intro z hz; simp at hz; rcases hz with rfl | rfl; exact hf6_in_S a ha; exact hf6_in_S b hb, Finset.card_pair (fun h => hab (hf6_inj h))⟩),
        Finset.card_powersetCard, hS4, hch4] at hle
      omega
    rcases hU_tri (by omega) with ⟨tW, htW_sub, htW_cl⟩
    -- Check if there are TWO distinct edges in S for z1 and z2!
    by_cases h2e : ∃ a1 b1 a2 b2 : Fin 6, a1.val < 4 ∧ b1.val < 4 ∧ a2.val < 4 ∧ b2.val < 4 ∧
        a1 ≠ b1 ∧ a2 ≠ b2 ∧ s(a1, b1) ≠ s(a2, b2) ∧
        G.Adj z1 (f6 a1) ∧ G.Adj z1 (f6 b1) ∧ G.Adj z2 (f6 a2) ∧ G.Adj z2 (f6 b2)
    · rcases h2e with ⟨i1, j1, i2, j2, hi1, hj1, hi2, hj2, hne1, hne2, hse, h1, h2, h3, h4⟩
      have h7 := (hpack (i1, j1) (i2, j2)
        ⟨hne1, fun h => by have h' : i1 = 4 := h.1; rw [h'] at hi1; omega, fun h => by have h' : i1 = 5 := h.1; rw [h'] at hi1; omega⟩
        ⟨hne2, fun h => by have h' : i2 = 4 := h.1; rw [h'] at hi2; omega, fun h => by have h' : i2 = 5 := h.1; rw [h'] at hi2; omega⟩ hse
        ⟨h1, h2, hS_all_adj i1 j1 hi1 hj1 hne1⟩ ⟨h3, h4, hS_all_adj i2 j2 hi2 hj2 hne2⟩).2
        tW htW_cl (hU_disj_z z1 (Or.inl rfl) tW htW_sub i1 j1 hi1 hj1)
        (hU_disj_z z2 (Or.inr rfl) tW htW_sub i2 j2 hi2 hj2) (hU_avoid tW htW_sub)
      omega
    · -- (B1b): N_S(z1) = N_S(z2) = {f6 p, f6 q} (card 2)!
      have hNS1_le2 : (G.neighborFinset z1 ∩ S).card = 2 := by
        have hge := hNS_ge2 z1 hz1W
        by_contra hne
        have hge3 : 3 ≤ (G.neighborFinset z1 ∩ S).card := by omega
        rcases Finset.exists_subset_card_eq hge3 with ⟨T1, hT1s, hT1c⟩
        rcases Finset.card_eq_three.mp hT1c with ⟨x1, x2, x3, hx12, hx13, hx23, hT1e⟩
        rcases hS_to_i x1 (Finset.mem_inter.mp (hT1s (hT1e ▸ by simp))).2 with ⟨i1, hi1, rfl⟩
        rcases hS_to_i x2 (Finset.mem_inter.mp (hT1s (hT1e ▸ by simp))).2 with ⟨i2, hi2, rfl⟩
        rcases hS_to_i x3 (Finset.mem_inter.mp (hT1s (hT1e ▸ by simp))).2 with ⟨i3, hi3, rfl⟩
        rcases Finset.exists_subset_card_eq (hNS_ge2 z2 hz2W) with ⟨T2, hT2s, hT2c⟩
        rcases Finset.card_eq_two.mp hT2c with ⟨y1, y2, hy12, hT2e⟩
        rcases hS_to_i y1 (Finset.mem_inter.mp (hT2s (hT2e ▸ by simp))).2 with ⟨j1, hj1, rfl⟩
        rcases hS_to_i y2 (Finset.mem_inter.mp (hT2s (hT2e ▸ by simp))).2 with ⟨j2, hj2, rfl⟩
        have hz1_1 : G.Adj z1 (f6 i1) := (G.mem_neighborFinset z1 _).mp (Finset.mem_inter.mp (hT1s (hT1e ▸ by simp))).1
        have hz1_2 : G.Adj z1 (f6 i2) := (G.mem_neighborFinset z1 _).mp (Finset.mem_inter.mp (hT1s (hT1e ▸ by simp))).1
        have hz1_3 : G.Adj z1 (f6 i3) := (G.mem_neighborFinset z1 _).mp (Finset.mem_inter.mp (hT1s (hT1e ▸ by simp))).1
        have hz2_1 : G.Adj z2 (f6 j1) := (G.mem_neighborFinset z2 _).mp (Finset.mem_inter.mp (hT2s (hT2e ▸ by simp))).1
        have hz2_2 : G.Adj z2 (f6 j2) := (G.mem_neighborFinset z2 _).mp (Finset.mem_inter.mp (hT2s (hT2e ▸ by simp))).1
        have h12 : i1 ≠ i2 := fun h => hx12 (by rw [h])
        have h13 : i1 ≠ i3 := fun h => hx13 (by rw [h])
        have hjne : j1 ≠ j2 := fun h => hy12 (by rw [h])
        by_cases hs1 : s(i1, i2) ≠ s(j1, j2)
        · exact h2e ⟨i1, i2, j1, j2, hi1, hi2, hj1, hj2, h12, hjne, hs1, hz1_1, hz1_2, hz2_1, hz2_2⟩
        · exact h2e ⟨i1, i3, j1, j2, hi1, hi3, hj1, hj2, h13, hjne, fun h => by rw [not_not] at hs1; have := hs1.trans h.symm; rw [Sym2.eq_iff] at this; grind, hz1_1, hz1_3, hz2_1, hz2_2⟩
      have hNS2_le2 : (G.neighborFinset z2 ∩ S).card = 2 := by
        have hge := hNS_ge2 z2 hz2W
        by_contra hne
        have hge3 : 3 ≤ (G.neighborFinset z2 ∩ S).card := by omega
        rcases Finset.exists_subset_card_eq hge3 with ⟨T2, hT2s, hT2c⟩
        rcases Finset.card_eq_three.mp hT2c with ⟨y1, y2, y3, hy12, hy13, hy23, hT2e⟩
        rcases hS_to_i y1 (Finset.mem_inter.mp (hT2s (hT2e ▸ by simp))).2 with ⟨j1, hj1, rfl⟩
        rcases hS_to_i y2 (Finset.mem_inter.mp (hT2s (hT2e ▸ by simp))).2 with ⟨j2, hj2, rfl⟩
        rcases hS_to_i y3 (Finset.mem_inter.mp (hT2s (hT2e ▸ by simp))).2 with ⟨j3, hj3, rfl⟩
        rcases Finset.exists_subset_card_eq (hNS_ge2 z1 hz1W) with ⟨T1, hT1s, hT1c⟩
        rcases Finset.card_eq_two.mp hT1c with ⟨x1, x2, hx12, hT1e⟩
        rcases hS_to_i x1 (Finset.mem_inter.mp (hT1s (hT1e ▸ by simp))).2 with ⟨i1, hi1, rfl⟩
        rcases hS_to_i x2 (Finset.mem_inter.mp (hT1s (hT1e ▸ by simp))).2 with ⟨i2, hi2, rfl⟩
        have hz1_1 : G.Adj z1 (f6 i1) := (G.mem_neighborFinset z1 _).mp (Finset.mem_inter.mp (hT1s (hT1e ▸ by simp))).1
        have hz1_2 : G.Adj z1 (f6 i2) := (G.mem_neighborFinset z1 _).mp (Finset.mem_inter.mp (hT1s (hT1e ▸ by simp))).1
        have hz2_1 : G.Adj z2 (f6 j1) := (G.mem_neighborFinset z2 _).mp (Finset.mem_inter.mp (hT2s (hT2e ▸ by simp))).1
        have hz2_2 : G.Adj z2 (f6 j2) := (G.mem_neighborFinset z2 _).mp (Finset.mem_inter.mp (hT2s (hT2e ▸ by simp))).1
        have hz2_3 : G.Adj z2 (f6 j3) := (G.mem_neighborFinset z2 _).mp (Finset.mem_inter.mp (hT2s (hT2e ▸ by simp))).1
        have hine : i1 ≠ i2 := fun h => hx12 (by rw [h])
        have h12 : j1 ≠ j2 := fun h => hy12 (by rw [h])
        have h13 : j1 ≠ j3 := fun h => hy13 (by rw [h])
        by_cases hs1 : s(i1, i2) ≠ s(j1, j2)
        · exact h2e ⟨i1, i2, j1, j2, hi1, hi2, hj1, hj2, hine, h12, hs1, hz1_1, hz1_2, hz2_1, hz2_2⟩
        · exact h2e ⟨i1, i2, j1, j3, hi1, hi2, hj1, hj3, hine, h13, fun h => by rw [not_not] at hs1; have := hs1.symm.trans h; rw [Sym2.eq_iff] at this; grind, hz1_1, hz1_2, hz2_1, hz2_3⟩
      -- Since deg_S(z1) = deg_S(z2) = 2 and deg_G(z_i) >= 5, BOTH z1 and z2 are adjacent to ALL 3 other vertices of U!
      have hz_all_U : ∀ z ∈ W, (G.neighborFinset z ∩ S).card = 2 → ∀ u ∈ U, u ≠ z → G.Adj z u := by
        intro z hz hNS2 u hu huz
        have hzU : z ∈ U := by rw [hWeq] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> simp [U]
        have hsub : G.neighborFinset z ⊆ (G.neighborFinset z ∩ S) ∪ (G.neighborFinset z ∩ U.erase z) := by
          intro x hx; by_cases hxS : x ∈ S; exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxS⟩)
          have hxv : x ≠ v := fun h => by subst h; exact (hz_notF6 z hz).1 (by
            have hnv_z : z ∈ G.neighborFinset x := (G.mem_neighborFinset x z).mpr ((G.mem_neighborFinset z x).mp hx).symm
            by_cases hzS : z ∈ S; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzS)
            have hzA0 : z ∈ A0 := Finset.mem_sdiff.mpr ⟨hnv_z, hzS⟩; rw [hA0eq, Finset.mem_singleton] at hzA0; rw [hzA0]; simp [F6set])
          have hxw : x ≠ w := fun h => by subst h; exact (hz_notF6 z hz).1 (by
            have hnw_z : z ∈ G.neighborFinset x := (G.mem_neighborFinset x z).mpr ((G.mem_neighborFinset z x).mp hx).symm
            by_cases hzS : z ∈ S; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzS)
            have hzA1 : z ∈ A1 := Finset.mem_sdiff.mpr ⟨hnw_z, hzS⟩; rw [hA1eq, Finset.mem_singleton] at hzA1; rw [hzA1]; simp [F6set])
          have hxU : x ∈ U := by
            by_cases hxF : x ∈ F6set
            · simp only [F6set, Finset.mem_insert] at hxF; rcases hxF with rfl | rfl | h; simp [U]; simp [U]; exact absurd h hxS
            · have hxW : x ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hxv, hxw, hxF]⟩
              rw [hWeq] at hxW; simp only [Finset.mem_insert, Finset.mem_singleton] at hxW; rcases hxW with rfl | rfl <;> simp [U]
          exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset z x).mp hx)).symm, hxU⟩⟩)
        have hdz : 5 ≤ G.degree z := deg_ge_5 hM z
        rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdz
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le (G.neighborFinset z ∩ S) (G.neighborFinset z ∩ U.erase z)
        have h3 : (U.erase z).card = 3 := by rw [Finset.card_erase_of_mem hzU, hU4]
        have heq : G.neighborFinset z ∩ U.erase z = U.erase z :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        have hu_m : u ∈ G.neighborFinset z ∩ U.erase z := by rw [heq]; exact Finset.mem_erase.mpr ⟨huz, hu⟩
        exact (G.mem_neighborFinset z u).mp (Finset.mem_inter.mp hu_m).1
      have hcl_a0z : G.IsNClique 3 ({a0, z1, z2} : Finset (Fin 10)) :=
        isNClique3_triple (hz_all_U z1 hz1W hNS1_le2 a0 (by simp [U]) hdisj_U.1).symm
          (hz_all_U z1 hz1W hNS1_le2 z2 (by simp [U]) hz12.symm)
          (hz_all_U z2 hz2W hNS2_le2 a0 (by simp [U]) hdisj_U.2.1).symm
      have hz1a1 : G.Adj z1 a1 := hz_all_U z1 hz1W hNS1_le2 a1 (by simp [U]) hdisj_U.2.2.1
      -- Pick {p, q} = N_S(z1) = N_S(z2), and pick ip ∈ {p, q} with G.Adj a1 (f6 ip)!
      rcases Finset.card_eq_two.mp hNS1_le2 with ⟨x1, x2, hx12, hN1e⟩
      have hx1m : x1 ∈ G.neighborFinset z1 ∩ S := by rw [hN1e]; simp
      have hx2m : x2 ∈ G.neighborFinset z1 ∩ S := by rw [hN1e]; simp
      rcases hS_to_i x1 (Finset.mem_inter.mp hx1m).2 with ⟨p, hp4, hfp⟩
      rcases hS_to_i x2 (Finset.mem_inter.mp hx2m).2 with ⟨q, hq4, hfq⟩
      have hpq : p ≠ q := fun h => hx12 (hfp.symm.trans ((congrArg f6 h).trans hfq))
      have hz1p : G.Adj z1 (f6 p) := hfp.symm ▸ (G.mem_neighborFinset z1 _).mp (Finset.mem_inter.mp hx1m).1
      have hz1q : G.Adj z1 (f6 q) := hfq.symm ▸ (G.mem_neighborFinset z1 _).mp (Finset.mem_inter.mp hx2m).1
      rcases Finset.card_eq_two.mp hNS2_le2 with ⟨y1, y2, hy12, hN2e⟩
      have hy1m : y1 ∈ G.neighborFinset z2 ∩ S := by rw [hN2e]; simp
      have hy2m : y2 ∈ G.neighborFinset z2 ∩ S := by rw [hN2e]; simp
      rcases hS_to_i y1 (Finset.mem_inter.mp hy1m).2 with ⟨p2, hp24, hfp2⟩
      rcases hS_to_i y2 (Finset.mem_inter.mp hy2m).2 with ⟨q2, hq24, hfq2⟩
      have hp2q2 : p2 ≠ q2 := fun h => hy12 (hfp2.symm.trans ((congrArg f6 h).trans hfq2))
      have hz2p2 : G.Adj z2 (f6 p2) := hfp2.symm ▸ (G.mem_neighborFinset z2 _).mp (Finset.mem_inter.mp hy1m).1
      have hz2q2 : G.Adj z2 (f6 q2) := hfq2.symm ▸ (G.mem_neighborFinset z2 _).mp (Finset.mem_inter.mp hy2m).1
      -- One of p, q is adjacent to f6 5 = a1 (since MNw has <= 1 missing edge)!
      have hex_ip : ∃ ip : Fin 6, ip.val < 4 ∧ G.Adj z1 (f6 ip) ∧ G.Adj (f6 5) (f6 ip) := by
        by_cases ha : G.Adj (f6 5) (f6 p)
        · exact ⟨p, hp4, hz1p, ha⟩
        · refine ⟨q, hq4, hz1q, ?_⟩
          by_contra hb
          have h1 := hm1_only 5 p (by decide) (by omega) (by omega) ha
          have h2 := hm1_only 5 q (by decide) (by omega) (by omega) hb
          have := h1.trans h2.symm; rw [Sym2.eq_iff] at this; rcases this with ⟨_, h⟩ | ⟨h, _⟩; exact hpq h; omega
      rcases hex_ip with ⟨ip, hip4, hz1ip, ha1ip⟩
      have ha0z_sub : ({a0, z1, z2} : Finset (Fin 10)) ⊆ U := by
        intro x hx; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl <;> simp
      have hW8 : (({a0, z1, z2} : Finset (Fin 10)) ∩ {z1, f6 5, f6 ip}).card ≤ 1 := by
        refine (Finset.card_le_card (t := {z1}) ?_).trans (by simp)
        intro x hx; rw [Finset.mem_inter] at hx
        have hav := hU_avoid {a0, z1, z2} ha0z_sub x hx.1
        have hx2 : x ∈ ({z1, a1, f6 ip} : Finset (Fin 10)) := hx.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx2 ⊢
        rcases hx2 with rfl | rfl | rfl
        · rfl
        · exfalso; have hx1 := hx.1; simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
          rcases hx1 with h | h | h
          · exact ha01 h.symm
          · exact hdisj_U.2.2.1 h
          · exact hdisj_U.2.2.2 h
        · exact absurd rfl (hav.2.2 ip hip4)
      have h7 := (hpack (5, ip) (p2, q2)
        ⟨by dsimp only; omega, fun h => by have h' : (5 : Fin 6) = 4 := h.1; omega, fun h => by have h' : ip = 4 := h.2; rw [h'] at hip4; omega⟩
        ⟨hp2q2, fun h => by have h' : p2 = 4 := h.1; rw [h'] at hp24; omega, fun h => by have h' : p2 = 5 := h.1; rw [h'] at hp24; omega⟩
        (by intro h; dsimp only at h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega) ⟨hz1a1, hz1ip, ha1ip⟩ ⟨hz2p2, hz2q2, hS_all_adj p2 q2 hp24 hq24 hp2q2⟩).2
        {a0, z1, z2} hcl_a0z hW8 (hU_disj_z z2 (Or.inr rfl) {a0, z1, z2} ha0z_sub p2 q2 hp24 hq24) (hU_avoid {a0, z1, z2} ha0z_sub)
      omega
  · -- (B2): ES.card = 5 and EU.card = 6 (U = K4, and the unique missing edge of N[v] & N[w] is in S => a1 adj to ALL of S)!
    have hEU6 : EU.card = 6 := by omega
    have hES5 : ES.card = 5 := by omega
    have hU_all_adj : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → G.Adj x y := by
      intro x hx y hy hxy; by_contra hna
      have hsub : EU.image (Sym2.lift ⟨fun a b => ({a, b} : Finset (Fin 10)), fun _ _ => Finset.pair_comm _ _⟩) ⊆
          (U.powersetCard 2).erase {x, y} := by
        intro s hs; rcases Finset.mem_image.mp hs with ⟨e, he, rfl⟩
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ a b =>
          simp only [Sym2.lift_mk, decide_eq_true_eq] at he ⊢
          refine Finset.mem_erase.mpr ⟨fun heq => ?_, Finset.mem_powersetCard.mpr ⟨by intro z hz; simp at hz; rcases hz with rfl | rfl; exact he.2.1; exact he.2.2, Finset.card_pair (G.ne_of_adj he.1)⟩⟩
          have hxm : x ∈ ({a, b} : Finset (Fin 10)) := heq.symm ▸ by simp
          have hym : y ∈ ({a, b} : Finset (Fin 10)) := heq.symm ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxm hym
          rcases hxm with rfl | rfl <;> rcases hym with rfl | rfl
          · exact hxy rfl
          · exact hna he.1
          · exact hna he.1.symm
          · exact hxy rfl
      have hinj : Set.InjOn (Sym2.lift ⟨fun a b => ({a, b} : Finset (Fin 10)), fun _ _ => Finset.pair_comm _ _⟩) (EU : Set (Sym2 (Fin 10))) := by
        intro e1 _ e2 _ heq; induction e1 using Sym2.ind with | _ a b => induction e2 using Sym2.ind with | _ c d =>
        simp only [Sym2.lift_mk] at heq
        have ha : a ∈ ({c, d} : Finset (Fin 10)) := heq ▸ by simp
        have hb : b ∈ ({c, d} : Finset (Fin 10)) := heq ▸ by simp
        have hc : c ∈ ({a, b} : Finset (Fin 10)) := heq.symm ▸ by simp
        have hd : d ∈ ({a, b} : Finset (Fin 10)) := heq.symm ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd; rw [Sym2.eq_iff]; grind
      have hle := Finset.card_le_card hsub
      have hch4 : Nat.choose 4 2 = 6 := by decide
      rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_powersetCard.mpr ⟨by intro z hz; simp at hz; rcases hz with rfl | rfl; exact hx; exact hy, Finset.card_pair hxy⟩),
        Finset.card_powersetCard, hU4, hch4] at hle
      omega
    -- Since ES.card = 5 < 6, S has a missing edge, which is ALSO the unique missing edge in N[w]! So a1 = f6 5 is adj to ALL of S!
    have ha1_all_S : ∀ i : Fin 6, i.val < 4 → G.Adj (f6 5) (f6 i) := by
      intro i hi; by_contra hna
      -- Find a missing edge in S!
      have hex_mS : ∃ a b : Fin 6, a.val < 4 ∧ b.val < 4 ∧ a ≠ b ∧ ¬ G.Adj (f6 a) (f6 b) := by
        by_contra hall; push Not at hall
        have hsub : (S.powersetCard 2).image (fun s =>
            if h : s.card = 2 then s((Finset.card_eq_two.mp h).choose, (Finset.card_eq_two.mp h).choose_spec.choose) else s(v, v)) ⊆ ES := by
          intro e he; rcases Finset.mem_image.mp he with ⟨s, hs, rfl⟩
          rw [Finset.mem_powersetCard] at hs; simp only [dif_pos hs.2]
          have hpq := (Finset.card_eq_two.mp hs.2).choose_spec.choose_spec
          have hmemS : ∀ x, x ∈ ({(Finset.card_eq_two.mp hs.2).choose, (Finset.card_eq_two.mp hs.2).choose_spec.choose} : Finset (Fin 10)) → x ∈ S :=
            fun x hx => hs.1 (hpq.2 ▸ hx)
          have hpS : (Finset.card_eq_two.mp hs.2).choose ∈ S := hmemS _ (by simp)
          have hqS : (Finset.card_eq_two.mp hs.2).choose_spec.choose ∈ S := hmemS _ (by simp)
          rcases hS_to_i _ hpS with ⟨a, ha4, hae⟩; rcases hS_to_i _ hqS with ⟨b, hb4, hbe⟩
          have hadj : G.Adj (Finset.card_eq_two.mp hs.2).choose (Finset.card_eq_two.mp hs.2).choose_spec.choose := by
            have hne_ab : a ≠ b := fun h => hpq.1 (hae.symm.trans ((congrArg f6 h).trans hbe))
            have := hall a b ha4 hb4 hne_ab
            rwa [hae, hbe] at this
          exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨hpS, hqS⟩⟩
        have hinj : Set.InjOn (fun s : Finset (Fin 10) =>
            if h : s.card = 2 then s((Finset.card_eq_two.mp h).choose, (Finset.card_eq_two.mp h).choose_spec.choose) else s(v, v))
            (S.powersetCard 2 : Set (Finset (Fin 10))) := by
          intro s1 hs1 s2 hs2 heq; rw [Finset.mem_coe, Finset.mem_powersetCard] at hs1 hs2
          simp only [dif_pos hs1.2, dif_pos hs2.2, Sym2.eq_iff] at heq
          rw [(Finset.card_eq_two.mp hs1.2).choose_spec.choose_spec.2, (Finset.card_eq_two.mp hs2.2).choose_spec.choose_spec.2]
          rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact congrArg₂ (fun x y => ({x, y} : Finset (Fin 10))) ha hb
          · rw [Finset.pair_comm]; exact congrArg₂ (fun x y => ({x, y} : Finset (Fin 10))) hb ha
        have hle := Finset.card_le_card hsub
        have hch4 : Nat.choose 4 2 = 6 := by decide
        rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard, hS4, hch4] at hle; omega
      rcases hex_mS with ⟨a, b, ha4, hb4, hab, hnab⟩
      have h1 := hm1_only 5 i (by decide) (by omega) (by omega) hna
      have h2 := hm1_only a b (by omega) (by omega) hab hnab
      have := h1.trans h2.symm; rw [Sym2.eq_iff] at this; rcases this with ⟨h3, _⟩ | ⟨h3, _⟩ <;> omega
    -- Pick distinct i1 ∈ N_S(z1), i2 ∈ N_S(z2)!
    rcases Finset.card_pos.mp (by have := hNS_ge2 z1 hz1W; omega : 0 < (G.neighborFinset z1 ∩ S).card) with ⟨x1, hx1⟩
    rcases hS_to_i x1 (Finset.mem_inter.mp hx1).2 with ⟨i1, hi1, rfl⟩
    have hz1i1 : G.Adj z1 (f6 i1) := (G.mem_neighborFinset z1 _).mp (Finset.mem_inter.mp hx1).1
    have hrem : 0 < ((G.neighborFinset z2 ∩ S).erase (f6 i1)).card := by
      have := hNS_ge2 z2 hz2W; have := Finset.card_erase_le (s := G.neighborFinset z2 ∩ S) (a := f6 i1)
      by_cases hmem : f6 i1 ∈ G.neighborFinset z2 ∩ S
      · rw [Finset.card_erase_of_mem hmem]; omega
      · rw [Finset.erase_eq_of_notMem hmem]; omega
    rcases Finset.card_pos.mp hrem with ⟨x2, hx2⟩
    rw [Finset.mem_erase] at hx2
    rcases hS_to_i x2 (Finset.mem_inter.mp hx2.2).2 with ⟨i2, hi2, rfl⟩
    have hi12 : i1 ≠ i2 := fun h => hx2.1 (by rw [h])
    have hz2i2 : G.Adj z2 (f6 i2) := (G.mem_neighborFinset z2 _).mp (Finset.mem_inter.mp hx2.2).1
    have hcl_a0z : G.IsNClique 3 ({a0, z1, z2} : Finset (Fin 10)) :=
      isNClique3_triple (hU_all_adj a0 (by simp [U]) z1 (by simp [U]) hdisj_U.1)
        (hU_all_adj z1 (by simp [U]) z2 (by simp [U]) hz12)
        (hU_all_adj a0 (by simp [U]) z2 (by simp [U]) hdisj_U.2.1)
    have ha0z_sub : ({a0, z1, z2} : Finset (Fin 10)) ⊆ U := by
      intro x hx; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> simp
    have hW_disj_5 : ∀ (z : Fin 10) (j : Fin 6), (z = z1 ∨ z = z2) → j.val < 4 →
        (({a0, z1, z2} : Finset (Fin 10)) ∩ {z, f6 5, f6 j}).card ≤ 1 := by
      intro z j _ hj
      refine (Finset.card_le_card (t := {z}) ?_).trans (by simp)
      intro x hx; rw [Finset.mem_inter] at hx
      have hav := hU_avoid {a0, z1, z2} ha0z_sub x hx.1
      have hx2 : x ∈ ({z, a1, f6 j} : Finset (Fin 10)) := hx.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx2 ⊢
      rcases hx2 with rfl | rfl | rfl
      · rfl
      · exfalso; have hx1 := hx.1; simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
        rcases hx1 with h | h | h
        · exact ha01 h.symm
        · exact hdisj_U.2.2.1 h
        · exact hdisj_U.2.2.2 h
      · exact absurd rfl (hav.2.2 j hj)
    have h7 := (hpack (5, i1) (5, i2)
      ⟨by dsimp only; omega, fun h => by have h' : (5 : Fin 6) = 4 := h.1; omega, fun h => by have h' : i1 = 4 := h.2; rw [h'] at hi1; omega⟩
      ⟨by dsimp only; omega, fun h => by have h' : (5 : Fin 6) = 4 := h.1; omega, fun h => by have h' : i2 = 4 := h.2; rw [h'] at hi2; omega⟩
      (by intro h; dsimp only at h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hi12 h2; omega)
      ⟨hU_all_adj z1 (by simp [U]) a1 (by simp [U]) hdisj_U.2.2.1.symm, hz1i1, ha1_all_S i1 hi1⟩
      ⟨hU_all_adj z2 (by simp [U]) a1 (by simp [U]) hdisj_U.2.2.2.symm, hz2i2, ha1_all_S i2 hi2⟩).2
      {a0, z1, z2} hcl_a0z (hW_disj_5 z1 i1 (Or.inl rfl) hi1) (hW_disj_5 z2 i2 (Or.inr rfl) hi2) (hU_avoid {a0, z1, z2} ha0z_sub)
    omega

-- Helper: build permutation σ : Equiv.Perm (Fin 10) from distinct enumerations of X (4) and A (5)!
private lemma mk_perm_vXA {G : SimpleGraph (Fin 10)} [DecidableRel G.Adj]
    {v x1 x2 x3 x4 a5 a6 a7 a8 a9 : Fin 10}
    (hX : ({x1, x2, x3, x4} : Finset (Fin 10)) = (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v))
    (hA : ({a5, a6, a7, a8, a9} : Finset (Fin 10)) = G.neighborFinset v)
    (hx12 : x1 ≠ x2) (hx13 : x1 ≠ x3) (hx14 : x1 ≠ x4) (hx23 : x2 ≠ x3) (hx24 : x2 ≠ x4) (hx34 : x3 ≠ x4)
    (ha56 : a5 ≠ a6) (ha57 : a5 ≠ a7) (ha58 : a5 ≠ a8) (ha59 : a5 ≠ a9)
    (ha67 : a6 ≠ a7) (ha68 : a6 ≠ a8) (ha69 : a6 ≠ a9) (ha78 : a7 ≠ a8) (ha79 : a7 ≠ a9) (ha89 : a8 ≠ a9) :
    ∃ σ : Equiv.Perm (Fin 10),
      σ 0 = v ∧ σ 1 = x1 ∧ σ 2 = x2 ∧ σ 3 = x3 ∧ σ 4 = x4 ∧
      σ 5 = a5 ∧ σ 6 = a6 ∧ σ 7 = a7 ∧ σ 8 = a8 ∧ σ 9 = a9 := by
  have hdv : ∀ a ∈ G.neighborFinset v, v ≠ a := fun a ha => G.ne_of_adj ((G.mem_neighborFinset v a).mp ha)
  have hdx : ∀ x ∈ (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v),
      v ≠ x ∧ ∀ a ∈ G.neighborFinset v, x ≠ a := fun x hx =>
    ⟨fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ Finset.mem_insert_self _ _),
     fun a ha h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem (h ▸ ha))⟩
  have hx1m : x1 ∈ Finset.univ \ insert v (G.neighborFinset v) := hX ▸ by simp
  have hx2m : x2 ∈ Finset.univ \ insert v (G.neighborFinset v) := hX ▸ by simp
  have hx3m : x3 ∈ Finset.univ \ insert v (G.neighborFinset v) := hX ▸ by simp
  have hx4m : x4 ∈ Finset.univ \ insert v (G.neighborFinset v) := hX ▸ by simp
  have ha5m : a5 ∈ G.neighborFinset v := hA ▸ by simp
  have ha6m : a6 ∈ G.neighborFinset v := hA ▸ by simp
  have ha7m : a7 ∈ G.neighborFinset v := hA ▸ by simp
  have ha8m : a8 ∈ G.neighborFinset v := hA ▸ by simp
  have ha9m : a9 ∈ G.neighborFinset v := hA ▸ by simp
  have hnd : ([v, x1, x2, x3, x4, a5, a6, a7, a8, a9] : List (Fin 10)).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨(hdx x1 hx1m).1, (hdx x2 hx2m).1, (hdx x3 hx3m).1, (hdx x4 hx4m).1,
        hdv a5 ha5m, hdv a6 ha6m, hdv a7 ha7m, hdv a8 ha8m, hdv a9 ha9m⟩,
      ⟨hx12, hx13, hx14, (hdx x1 hx1m).2 _ ha5m, (hdx x1 hx1m).2 _ ha6m, (hdx x1 hx1m).2 _ ha7m, (hdx x1 hx1m).2 _ ha8m, (hdx x1 hx1m).2 _ ha9m⟩,
      ⟨hx23, hx24, (hdx x2 hx2m).2 _ ha5m, (hdx x2 hx2m).2 _ ha6m, (hdx x2 hx2m).2 _ ha7m, (hdx x2 hx2m).2 _ ha8m, (hdx x2 hx2m).2 _ ha9m⟩,
      ⟨hx34, (hdx x3 hx3m).2 _ ha5m, (hdx x3 hx3m).2 _ ha6m, (hdx x3 hx3m).2 _ ha7m, (hdx x3 hx3m).2 _ ha8m, (hdx x3 hx3m).2 _ ha9m⟩,
      ⟨(hdx x4 hx4m).2 _ ha5m, (hdx x4 hx4m).2 _ ha6m, (hdx x4 hx4m).2 _ ha7m, (hdx x4 hx4m).2 _ ha8m, (hdx x4 hx4m).2 _ ha9m⟩,
      ⟨ha56, ha57, ha58, ha59⟩, ⟨ha67, ha68, ha69⟩, ⟨ha78, ha79⟩, ha89⟩
  rcases exists_perm_from_nodup [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [v, x1, x2, x3, x4, a5, a6, a7, a8, a9]
    rfl (by decide) hnd with ⟨σ, hσ⟩
  exact ⟨σ, hσ 0 (by decide), hσ 1 (by decide), hσ 2 (by decide), hσ 3 (by decide), hσ 4 (by decide),
    hσ 5 (by decide), hσ 6 (by decide), hσ 7 (by decide), hσ 8 (by decide), hσ 9 (by decide)⟩

-- Three sharp bipartition upper bounds for Case 1 (deg v = 5): b_avg, b_cut, and b_2!
private lemma no_minimal_10_deg5_case1_bounds {k : ℕ} {G : SimpleGraph (Fin 10)} [DecidableRel G.Adj]
    (hM : MinimalHyp 10 G k) (v : Fin 10) (hdv : G.degree v = 5) :
    let A := G.neighborFinset v
    let X := (Finset.univ : Finset (Fin 10)) \ insert v A
    let MA := (missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ A ∧ b ∈ A), fun _ _ => by simp [and_comm]⟩ e)
    let MX := (missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ X ∧ b ∈ X), fun _ _ => by simp [and_comm]⟩ e)
    let MXA := (missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide ((a ∈ X ∧ b ∈ A) ∨ (a ∈ A ∧ b ∈ X)), fun _ _ => by simp [or_comm, and_comm]⟩ e)
    MA.card ≤ 1 ∧
    (missingEdges G).card = 4 + MA.card + MX.card + MXA.card ∧
    9 * (2 * k + 1) ≤ 4 * (41 - MA.card - MX.card - MXA.card) ∧
    2 * k + 1 ≤ 16 - MA.card - MX.card ∧
    6 * (2 * k + 1) ≤ 6 * (6 - MA.card) + 2 * (6 - MX.card) + 3 * (20 - MXA.card) := by
  let A := G.neighborFinset v
  have hA5 : A.card = 5 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hdv]
  let X := (Finset.univ : Finset (Fin 10)) \ insert v A
  have hNv6 : (insert v A).card = 6 := by rw [Finset.card_insert_of_notMem (by simp [A]), hA5]
  have hX4 : X.card = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hNv6]
  let MA := (missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ A ∧ b ∈ A), fun _ _ => by simp [and_comm]⟩ e)
  let MX := (missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ X ∧ b ∈ X), fun _ _ => by simp [and_comm]⟩ e)
  let MXA := (missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide ((a ∈ X ∧ b ∈ A) ∨ (a ∈ A ∧ b ∈ X)), fun _ _ => by simp [or_comm, and_comm]⟩ e)
  let M0 := X.image (fun x => s(v, x))
  have hMA_le1 : MA.card ≤ 1 := by
    have hcl := card_missing_in_deg5_closed hM hdv
    have hsub : MA ⊆ (missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ insert v A ∧ b ∈ insert v A), fun _ _ => by simp [and_comm]⟩ e) := by
      intro e he; rw [Finset.mem_filter] at he ⊢; refine ⟨he.1, ?_⟩
      induction e using Sym2.ind with | _ a b => simp only [Sym2.lift_mk, decide_eq_true_eq] at he ⊢; exact ⟨Finset.mem_insert_of_mem he.2.1, Finset.mem_insert_of_mem he.2.2⟩
    exact (Finset.card_le_card hsub).trans hcl
  have hM0_card : M0.card = 4 := by
    have hinj : Set.InjOn (fun x => s(v, x)) (X : Set (Fin 10)) := by
      intro x _ y _ heq; rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩; exact h; exact h2.trans h1
    rw [Finset.card_image_of_injOn hinj, hX4]
  have hM_part : missingEdges G = M0 ∪ MA ∪ MX ∪ MXA := by
    ext e; induction e using Sym2.ind with
    | _ a b =>
      constructor
      · intro he; have hab := mem_missingEdges.mp he
        by_cases hav : a = v
        · subst hav
          have hbX : b ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [Finset.mem_insert, not_or]; exact ⟨hab.1.symm, fun h => hab.2 ((G.mem_neighborFinset a b).mp h)⟩⟩
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hbX)))
        by_cases hbv : b = v
        · subst hbv
          have haX : a ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [Finset.mem_insert, not_or]; exact ⟨hab.1, fun h => hab.2 ((G.mem_neighborFinset b a).mp h).symm⟩⟩
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (by rw [Sym2.eq_swap]; exact Finset.mem_image_of_mem _ haX)))
        have ha : a ∈ A ∨ a ∈ X := by by_cases h : a ∈ A; exact Or.inl h; exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [Finset.mem_insert, not_or]; exact ⟨hav, h⟩⟩)
        have hb : b ∈ A ∨ b ∈ X := by by_cases h : b ∈ A; exact Or.inl h; exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [Finset.mem_insert, not_or]; exact ⟨hbv, h⟩⟩)
        rcases ha with haA | haX <;> rcases hb with hbA | hbX
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨haA, hbA⟩⟩)))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact Or.inr ⟨haA, hbX⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact Or.inl ⟨haX, hbA⟩⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨haX, hbX⟩⟩))
      · intro he; rcases Finset.mem_union.mp he with h | h
        · rcases Finset.mem_union.mp h with h | h
          · rcases Finset.mem_union.mp h with h | h
            · rcases Finset.mem_image.mp h with ⟨x, hx, hseq⟩
              rw [← hseq]; rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hx
              exact mem_missingEdges.mpr ⟨Ne.symm hx.2.1, fun hadj => hx.2.2 ((G.mem_neighborFinset v x).mpr hadj)⟩
            · exact (Finset.mem_filter.mp h).1
          · exact (Finset.mem_filter.mp h).1
        · exact (Finset.mem_filter.mp h).1
  have hnot_v_A : v ∉ A := by simp [A]
  have hnot_v_X : v ∉ X := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
  have hdisj_AX : ∀ z, z ∈ A → z ∉ X := fun z hz h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem hz)
  have hdisj1 : Disjoint M0 MA := by
    rw [Finset.disjoint_left]; intro e h1 h2; rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩
    rw [Finset.mem_filter] at h2; simp only [Sym2.lift_mk, decide_eq_true_eq] at h2; exact hnot_v_A h2.2.1
  have hdisj2 : Disjoint (M0 ∪ MA) MX := by
    rw [Finset.disjoint_left]; intro e h1 h2; rw [Finset.mem_filter] at h2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩; simp only [Sym2.lift_mk, decide_eq_true_eq] at h2; exact hnot_v_X h2.2.1
    · rw [Finset.mem_filter] at h1; induction e using Sym2.ind with | _ a b => simp only [Sym2.lift_mk, decide_eq_true_eq] at h1 h2; exact hdisj_AX a h1.2.1 h2.2.1
  have hdisj3 : Disjoint (M0 ∪ MA ∪ MX) MXA := by
    rw [Finset.disjoint_left]; intro e h1 h2; rw [Finset.mem_filter] at h2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · rcases Finset.mem_union.mp h1 with h1 | h1
      · rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩
        simp only [Sym2.lift_mk, decide_eq_true_eq] at h2
        rcases h2.2 with ⟨h, _⟩ | ⟨h, _⟩
        · exact hnot_v_X h
        · exact hnot_v_A h
      · rw [Finset.mem_filter] at h1
        induction e using Sym2.ind with
        | _ a b =>
          simp only [Sym2.lift_mk, decide_eq_true_eq] at h1 h2
          rcases h2.2 with ⟨h, _⟩ | ⟨_, h⟩
          · exact hdisj_AX a h1.2.1 h
          · exact hdisj_AX b h1.2.2 h
    · rw [Finset.mem_filter] at h1
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.lift_mk, decide_eq_true_eq] at h1 h2
        rcases h2.2 with ⟨_, h⟩ | ⟨h, _⟩
        · exact hdisj_AX b h h1.2.2
        · exact hdisj_AX a h h1.2.1
  have hm_sum : (missingEdges G).card = 4 + MA.card + MX.card + MXA.card := by
    rw [hM_part, Finset.card_union_of_disjoint hdisj3, Finset.card_union_of_disjoint hdisj2,
      Finset.card_union_of_disjoint hdisj1, hM0_card]
  have hadd := card_edgeFinset_add_missing G
  have hch10 : Nat.choose 10 2 = 45 := by decide
  have hbal_k : 9 * (2 * k + 1) ≤ 4 * (41 - MA.card - MX.card - MXA.card) := by
    have hbal := balanced_bipartition_bound hM 5 (by decide) (by decide)
    have h1 : Nat.choose 10 5 = 252 := by decide
    have h2 : Nat.choose (10 - 2) (5 - 2) + Nat.choose (10 - 2) 5 = 112 := by decide
    rw [h1, h2] at hbal; omega
  -- Exact edge counts in A, X, and X-A!
  let EA := G.edgeFinset.filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ A ∧ b ∈ A), fun _ _ => by simp [and_comm]⟩ e)
  let EX := G.edgeFinset.filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ X ∧ b ∈ X), fun _ _ => by simp [and_comm]⟩ e)
  let EXA := G.edgeFinset.filter (fun e => Sym2.lift ⟨fun a b => decide ((a ∈ X ∧ b ∈ A) ∨ (a ∈ A ∧ b ∈ X)), fun _ _ => by simp [or_comm, and_comm]⟩ e)
  have hpair_sum : ∀ (S : Finset (Fin 10)),
      (G.edgeFinset.filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ S ∧ b ∈ S), fun _ _ => by simp [and_comm]⟩ e)).card +
      ((missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ S ∧ b ∈ S), fun _ _ => by simp [and_comm]⟩ e)).card =
        Nat.choose S.card 2 := by
    intro S
    let ES := G.edgeFinset.filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ S ∧ b ∈ S), fun _ _ => by simp [and_comm]⟩ e)
    let MS := (missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ S ∧ b ∈ S), fun _ _ => by simp [and_comm]⟩ e)
    have hdisj : Disjoint ES MS := by
      rw [Finset.disjoint_left]; intro e h1 h2; rw [Finset.mem_filter] at h1 h2
      induction e using Sym2.ind with | _ a b => exact (mem_missingEdges.mp h2.1).2 (SimpleGraph.mem_edgeFinset.mp h1.1)
    let g : Sym2 (Fin 10) → Finset (Fin 10) := Sym2.lift ⟨fun a b => {a, b}, fun _ _ => Finset.pair_comm _ _⟩
    have him : (ES ∪ MS).image g = S.powersetCard 2 := by
      ext s; constructor
      · intro hs; rcases Finset.mem_image.mp hs with ⟨e, he, rfl⟩
        rcases Finset.mem_union.mp he with he | he <;>
          (rw [Finset.mem_filter] at he; induction e using Sym2.ind with
           | _ a b =>
             simp only [Sym2.lift_mk, decide_eq_true_eq, g] at he ⊢
             refine Finset.mem_powersetCard.mpr ⟨by intro z hz; simp at hz; rcases hz with rfl | rfl; exact he.2.1; exact he.2.2, Finset.card_pair ?_⟩
             first | exact G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he.1) | exact (mem_missingEdges.mp he.1).1)
      · intro hs; rw [Finset.mem_powersetCard] at hs
        rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
        have haS : a ∈ S := hs.1 (by simp); have hbS : b ∈ S := hs.1 (by simp)
        refine Finset.mem_image.mpr ⟨s(a, b), ?_, rfl⟩
        by_cases hadj : G.Adj a b
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨haS, hbS⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨hab, hadj⟩, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨haS, hbS⟩⟩)
    have hinj : Set.InjOn g ((ES ∪ MS : Finset (Sym2 (Fin 10))) : Set (Sym2 (Fin 10))) := by
      intro e1 _ e2 _ heq; induction e1 using Sym2.ind with | _ a b => induction e2 using Sym2.ind with | _ c d =>
      simp only [g, Sym2.lift_mk] at heq
      have ha : a ∈ ({c, d} : Finset (Fin 10)) := heq ▸ by simp
      have hb : b ∈ ({c, d} : Finset (Fin 10)) := heq ▸ by simp
      have hc : c ∈ ({a, b} : Finset (Fin 10)) := heq.symm ▸ by simp
      have hd : d ∈ ({a, b} : Finset (Fin 10)) := heq.symm ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd; rw [Sym2.eq_iff]; grind
    have hc := congrArg Finset.card him
    rw [Finset.card_image_of_injOn hinj, Finset.card_union_of_disjoint hdisj, Finset.card_powersetCard] at hc
    exact hc
  have hEA_eq : EA.card + MA.card = 10 := by
    have h := hpair_sum A
    have hch5 : Nat.choose 5 2 = 10 := by decide
    rw [hA5, hch5] at h; exact h
  have hEX_eq : EX.card + MX.card = 6 := by
    have h := hpair_sum X
    have hch4 : Nat.choose 4 2 = 6 := by decide
    rw [hX4, hch4] at h; exact h
  have hEXA_eq : EXA.card + MXA.card = 20 := by
    -- Partition G.edgeFinset into Ev (card 5), EA, EX, EXA!
    have hEv : (G.edgeFinset.filter (fun e => v ∈ e)).card = 5 := by
      have him : A.image (fun a => s(v, a)) = G.edgeFinset.filter (fun e => v ∈ e) := by
        ext e; induction e using Sym2.ind with
        | _ a b =>
          simp only [Finset.mem_image, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.mem_iff, Sym2.eq_iff]
          constructor
          · rintro ⟨x, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact ⟨(G.mem_neighborFinset v x).mp hx, Or.inl rfl⟩
            · exact ⟨((G.mem_neighborFinset v x).mp hx).symm, Or.inr rfl⟩
          · rintro ⟨hadj, rfl | rfl⟩
            · exact ⟨b, (G.mem_neighborFinset v b).mpr hadj, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨a, (G.mem_neighborFinset v a).mpr hadj.symm, Or.inr ⟨rfl, rfl⟩⟩
      have hinj : Set.InjOn (fun a => s(v, a)) (A : Set (Fin 10)) := by
        intro x _ y _ h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h1, h2⟩; exact h; exact h2.trans h1
      rw [← him, Finset.card_image_of_injOn hinj, hA5]
    let Ev := G.edgeFinset.filter (fun e => v ∈ e)
    have hpartE : G.edgeFinset = Ev ∪ EA ∪ EX ∪ EXA := by
      ext e; induction e using Sym2.ind with
      | _ a b =>
        constructor
        · intro he
          by_cases hav : a = v; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, by simp [hav]⟩)))
          by_cases hbv : b = v; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, by simp [hbv]⟩)))
          have ha : a ∈ A ∨ a ∈ X := by by_cases h : a ∈ A; exact Or.inl h; exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [Finset.mem_insert, not_or]; exact ⟨hav, h⟩⟩)
          have hb : b ∈ A ∨ b ∈ X := by by_cases h : b ∈ A; exact Or.inl h; exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [Finset.mem_insert, not_or]; exact ⟨hbv, h⟩⟩)
          rcases ha with haA | haX <;> rcases hb with hbA | hbX
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨haA, hbA⟩⟩)))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact Or.inr ⟨haA, hbX⟩⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact Or.inl ⟨haX, hbA⟩⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨haX, hbX⟩⟩))
        · intro he; rcases Finset.mem_union.mp he with h | h
          · rcases Finset.mem_union.mp h with h | h
            · rcases Finset.mem_union.mp h with h | h <;> exact (Finset.mem_filter.mp h).1
            · exact (Finset.mem_filter.mp h).1
          · exact (Finset.mem_filter.mp h).1
    have hdE1 : Disjoint Ev EA := by
      rw [Finset.disjoint_left]; intro e h1 h2; rw [Finset.mem_filter] at h1 h2
      induction e using Sym2.ind with | _ a b => simp only [Sym2.mem_iff, Sym2.lift_mk, decide_eq_true_eq] at h1 h2; rcases h1.2 with rfl | rfl; exact hnot_v_A h2.2.1; exact hnot_v_A h2.2.2
    have hdE2 : Disjoint (Ev ∪ EA) EX := by
      rw [Finset.disjoint_left]; intro e h1 h2; rw [Finset.mem_filter] at h2
      induction e using Sym2.ind with | _ a b =>
      simp only [Sym2.lift_mk, decide_eq_true_eq] at h2
      rcases Finset.mem_union.mp h1 with h1 | h1 <;> rw [Finset.mem_filter] at h1
      · simp only [Sym2.mem_iff] at h1; rcases h1.2 with rfl | rfl; exact hnot_v_X h2.2.1; exact hnot_v_X h2.2.2
      · simp only [Sym2.lift_mk, decide_eq_true_eq] at h1; exact hdisj_AX a h1.2.1 h2.2.1
    have hdE3 : Disjoint (Ev ∪ EA ∪ EX) EXA := by
      rw [Finset.disjoint_left]; intro e h1 h2; rw [Finset.mem_filter] at h2
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.lift_mk, decide_eq_true_eq] at h2
        rcases Finset.mem_union.mp h1 with h1 | h1
        · rcases Finset.mem_union.mp h1 with h1 | h1 <;> rw [Finset.mem_filter] at h1
          · simp only [Sym2.mem_iff] at h1
            rcases h1.2 with rfl | rfl
            · rcases h2.2 with ⟨h, _⟩ | ⟨h, _⟩
              · exact hnot_v_X h
              · exact hnot_v_A h
            · rcases h2.2 with ⟨_, h⟩ | ⟨_, h⟩
              · exact hnot_v_A h
              · exact hnot_v_X h
          · simp only [Sym2.lift_mk, decide_eq_true_eq] at h1
            rcases h2.2 with ⟨h, _⟩ | ⟨_, h⟩
            · exact hdisj_AX a h1.2.1 h
            · exact hdisj_AX b h1.2.2 h
        · rw [Finset.mem_filter] at h1
          simp only [Sym2.lift_mk, decide_eq_true_eq] at h1
          rcases h2.2 with ⟨_, h⟩ | ⟨h, _⟩
          · exact hdisj_AX b h h1.2.2
          · exact hdisj_AX a h h1.2.1
    have hE_sum : G.edgeFinset.card = 5 + EA.card + EX.card + EXA.card := by
      rw [hpartE, Finset.card_union_of_disjoint hdE3, Finset.card_union_of_disjoint hdE2, Finset.card_union_of_disjoint hdE1, hEv]
    omega
  -- Bound 2 (b_cut): internalEdges G A ⊆ EA ∪ EX => 2*k + 1 <= (10 - MA.card) + (6 - MX.card) = 16 - MA.card - MX.card!
  have hcut_k : 2 * k + 1 ≤ 16 - MA.card - MX.card := by
    have hbip := bipartition_lower hM A
    have hsub : internalEdges G A ⊆ EA ∪ EX := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_internalEdges] at he
        by_cases ha : a ∈ A
        · have hb : b ∈ A := he.2.mp ha
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he.1, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨ha, hb⟩⟩)
        · have hb : b ∉ A := fun h => ha (he.2.mpr h)
          have hav : a ≠ v := fun h => by subst h; exact hb ((G.mem_neighborFinset a b).mpr he.1)
          have hbv : b ≠ v := fun h => by subst h; exact ha ((G.mem_neighborFinset b a).mpr he.1.symm)
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he.1, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hav, ha]⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hbv, hb]⟩⟩⟩)
    have h1 := Finset.card_le_card hsub; have h2 := Finset.card_union_le EA EX; omega
  -- Bound 3 (b_2): pick H0 = {v, a1, a2} (containing the r=1 missing edge of A if any!) and sum bipartition_lower (H0 ∪ B) over B ∈ X.powersetCard 2!
  have hex_H0 : ∃ a1 a2 : Fin 10, a1 ∈ A ∧ a2 ∈ A ∧ a1 ≠ a2 ∧ (MA.card = 1 → ¬ G.Adj a1 a2) := by
    by_cases hMA1 : MA.card = 1
    · rcases Finset.card_pos.mp (by omega : 0 < MA.card) with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        rw [Finset.mem_filter, mem_missingEdges] at he; simp only [Sym2.lift_mk, decide_eq_true_eq] at he
        exact ⟨a, b, he.2.1, he.2.2, he.1.1, fun _ => he.1.2⟩
    · rcases card_finset_eq_five hA5 with ⟨u0, u1, _, _, _, h01, _, _, _, _, _, _, _, _, _, hAeq⟩
      exact ⟨u0, u1, hAeq ▸ by simp, hAeq ▸ by simp, h01, fun h => absurd h hMA1⟩
  rcases hex_H0 with ⟨a1, a2, ha1A, ha2A, ha12, hMA_miss⟩
  let H0 : Finset (Fin 10) := {v, a1, a2}
  let H1 : Finset (Fin 10) := insert v A \ H0
  have hH0_sub : H0 ⊆ insert v A := by intro z hz; simp only [H0, Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl; simp; exact Finset.mem_insert_of_mem ha1A; exact Finset.mem_insert_of_mem ha2A
  have hH0_card : H0.card = 3 := by
    have h1 : v ≠ a1 := G.ne_of_adj ((G.mem_neighborFinset v a1).mp ha1A)
    have h2 : v ≠ a2 := G.ne_of_adj ((G.mem_neighborFinset v a2).mp ha2A)
    rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair ha12]
  have hH1_card : H1.card = 3 := by rw [Finset.card_sdiff_of_subset hH0_sub, hNv6, hH0_card]
  have hH0_disj_X : Disjoint H0 X := by rw [Finset.disjoint_left]; intro z hz hX; exact (Finset.mem_sdiff.mp hX).2 (hH0_sub hz)
  let F := X.powersetCard 2
  have hF6 : F.card = 6 := by
    have hch4 : Nat.choose 4 2 = 6 := by decide
    rw [Finset.card_powersetCard, hX4, hch4]
  -- Count edges of G inside H0 or inside H1: at most 6 - MA.card!
  let EH01 := G.edgeFinset.filter (fun e => Sym2.lift ⟨fun a b => decide ((a ∈ H0 ∧ b ∈ H0) ∨ (a ∈ H1 ∧ b ∈ H1)), fun _ _ => by simp [and_comm]⟩ e)
  have hEH01_le : EH01.card ≤ 6 - MA.card := by
    let EH0 := G.edgeFinset.filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ H0 ∧ b ∈ H0), fun _ _ => by simp [and_comm]⟩ e)
    let EH1 := G.edgeFinset.filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ H1 ∧ b ∈ H1), fun _ _ => by simp [and_comm]⟩ e)
    have hsub : EH01 ⊆ EH0 ∪ EH1 := by
      intro e he; rw [Finset.mem_filter] at he; induction e using Sym2.ind with | _ a b =>
      simp only [Sym2.lift_mk, decide_eq_true_eq] at he
      rcases he.2 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he.1, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he.1, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact h⟩)
    have hEH1_le3 : EH1.card ≤ 3 := by
      have h := card_edges_in_set_le_choose G H1
      have hch3 : Nat.choose 3 2 = 3 := by decide
      rw [hH1_card, hch3] at h; exact h
    have hEH0_le : EH0.card ≤ 3 - MA.card := by
      have h3 := hpair_sum H0
      have hch3 : Nat.choose 3 2 = 3 := by decide
      rw [hH0_card, hch3] at h3
      change EH0.card + ((missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ H0 ∧ b ∈ H0), fun _ _ => by simp [and_comm]⟩ e)).card = 3 at h3
      by_cases h1 : MA.card = 1
      · have hm : s(a1, a2) ∈ (missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ H0 ∧ b ∈ H0), fun _ _ => by simp [and_comm]⟩ e) :=
          Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨ha12, hMA_miss h1⟩, by simp only [Sym2.lift_mk, decide_eq_true_eq, H0]; simp⟩
        have hpos := Finset.card_pos.mpr ⟨_, hm⟩; omega
      · omega
    have h1 := Finset.card_le_card hsub; have h2 := Finset.card_union_le EH0 EH1; omega
  -- Sum bipartition_lower (H0 ∪ B) over all 6 subsets B ∈ F!
  have hb2_k : 6 * (2 * k + 1) ≤ 6 * (6 - MA.card) + 2 * (6 - MX.card) + 3 * (20 - MXA.card) := by
    have hsum_lo : 6 * (2 * k + 1) ≤ ∑ B ∈ F, (internalEdges G (H0 ∪ B)).card := by
      calc 6 * (2 * k + 1) = ∑ _B ∈ F, (2 * k + 1) := by rw [Finset.sum_const, hF6, smul_eq_mul]
        _ ≤ ∑ B ∈ F, (internalEdges G (H0 ∪ B)).card := Finset.sum_le_sum (fun B _ => bipartition_lower hM (H0 ∪ B))
    have hsum_swap : ∑ B ∈ F, (internalEdges G (H0 ∪ B)).card =
        ∑ e ∈ G.edgeFinset, (F.filter (fun B => e ∈ internalEdges G (H0 ∪ B))).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun B _ => ?_)
      rw [← Finset.card_filter]
      congr 1; ext e; simp [internalEdges]
    -- For each e ∈ G.edgeFinset, bound (F.filter (fun B => e ∈ internalEdges G (H0 ∪ B))).card!
    have hwt : ∀ e ∈ G.edgeFinset,
        (F.filter (fun B => e ∈ internalEdges G (H0 ∪ B))).card ≤
          (if e ∈ EH01 then 6 else 0) + (if e ∈ EX then 2 else 0) + (if e ∈ EXA then 3 else 0) := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
        have hmem_F_iff : ∀ B ∈ F, s(a, b) ∈ internalEdges G (H0 ∪ B) ↔ (a ∈ H0 ∪ B ↔ b ∈ H0 ∪ B) := fun B _ => by
          rw [mem_internalEdges]; exact ⟨fun h => h.2, fun h => ⟨SimpleGraph.mem_edgeFinset.mp he, h⟩⟩
        by_cases haX : a ∈ X <;> by_cases hbX : b ∈ X
        · -- Both in X: e ∈ EX! Same side iff B = {a, b} or B = X \ {a, b} => card <= 2!
          have heEX : s(a, b) ∈ EX := Finset.mem_filter.mpr ⟨he, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨haX, hbX⟩⟩
          have hsub : F.filter (fun B => s(a, b) ∈ internalEdges G (H0 ∪ B)) ⊆ {{a, b}, X \ {a, b}} := by
            intro B hB; rw [Finset.mem_filter] at hB
            have hB2 := (Finset.mem_powersetCard.mp hB.1)
            have hiff := (hmem_F_iff B hB.1).mp hB.2
            have haH0 : a ∉ H0 := fun h => Finset.disjoint_left.mp hH0_disj_X h haX
            have hbH0 : b ∉ H0 := fun h => Finset.disjoint_left.mp hH0_disj_X h hbX
            simp only [Finset.mem_union, haH0, hbH0, false_or] at hiff
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_cases haB : a ∈ B
            · left; have hbB : b ∈ B := hiff.mp haB
              exact (Finset.eq_of_subset_of_card_le (by intro z hz; simp at hz; rcases hz with rfl | rfl; exact haB; exact hbB) (by rw [Finset.card_pair hab, hB2.2])).symm
            · right; have hbB : b ∉ B := fun h => haB (hiff.mpr h)
              have hsubB : B ⊆ X \ {a, b} := fun z hz => Finset.mem_sdiff.mpr ⟨hB2.1 hz, by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨fun h => haB (h ▸ hz), fun h => hbB (h ▸ hz)⟩⟩
              have hcard_sd : (X \ {a, b}).card = 2 := by rw [Finset.card_sdiff_of_subset (by intro z hz; simp at hz; rcases hz with rfl | rfl; exact haX; exact hbX), hX4, Finset.card_pair hab]
              exact Finset.eq_of_subset_of_card_le hsubB (by rw [hcard_sd, hB2.2])
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_insert_le ({a, b} : Finset (Fin 10)) {X \ {a, b}}; rw [Finset.card_singleton] at h2
          simp only [if_pos heEX]; omega
        · -- a ∈ X, b ∉ X: since G.Adj a b and v ∉ N(a), b ∈ A! So e ∈ EXA!
          have hbv : b ≠ v := fun h => by subst h; exact (Finset.mem_sdiff.mp haX).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset b a).mpr (SimpleGraph.mem_edgeFinset.mp he).symm))
          have hbA : b ∈ A := by by_contra h; exact hbX (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [Finset.mem_insert, not_or]; exact ⟨hbv, h⟩⟩)
          have heEXA : s(a, b) ∈ EXA := Finset.mem_filter.mpr ⟨he, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact Or.inl ⟨haX, hbA⟩⟩
          have haH0 : a ∉ H0 := fun h => Finset.disjoint_left.mp hH0_disj_X h haX
          have hb_notX : ∀ B ∈ F, b ∉ B := fun B hB hbB => hbX ((Finset.mem_powersetCard.mp hB).1 hbB)
          have h3 : (F.filter (fun B => s(a, b) ∈ internalEdges G (H0 ∪ B))).card = 3 := by
            by_cases hbH0 : b ∈ H0
            · have hfeq : F.filter (fun B => s(a, b) ∈ internalEdges G (H0 ∪ B)) = ((X.erase a).powersetCard 1).image (insert a) := by
                ext B; constructor
                · intro hB; rw [Finset.mem_filter] at hB
                  have hiff := (hmem_F_iff B hB.1).mp hB.2
                  have haB : a ∈ B := by have := hiff.mpr (Finset.mem_union_left _ hbH0); simp [haH0] at this; exact this
                  have hB2 := Finset.mem_powersetCard.mp hB.1
                  exact Finset.mem_image.mpr ⟨B.erase a, Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase a hB2.1, by rw [Finset.card_erase_of_mem haB, hB2.2]⟩, Finset.insert_erase haB⟩
                · intro hB; rcases Finset.mem_image.mp hB with ⟨C, hC, rfl⟩
                  rw [Finset.mem_powersetCard] at hC
                  have haC : a ∉ C := fun h => (Finset.mem_erase.mp (hC.1 h)).1 rfl
                  have hBF : insert a C ∈ F := Finset.mem_powersetCard.mpr ⟨by intro z hz; rw [Finset.mem_insert] at hz; rcases hz with rfl | hz; exact haX; exact Finset.mem_of_mem_erase (hC.1 hz), by rw [Finset.card_insert_of_notMem haC, hC.2]⟩
                  exact Finset.mem_filter.mpr ⟨hBF, (hmem_F_iff _ hBF).mpr (by simp [hbH0])⟩
              have hinj : Set.InjOn (insert a) (((X.erase a).powersetCard 1 : Finset (Finset (Fin 10))) : Set (Finset (Fin 10))) := by
                intro C1 hC1 C2 hC2 h; rw [Finset.mem_coe, Finset.mem_powersetCard] at hC1 hC2
                have h1 : a ∉ C1 := fun hm => (Finset.mem_erase.mp (hC1.1 hm)).1 rfl
                have h2 : a ∉ C2 := fun hm => (Finset.mem_erase.mp (hC2.1 hm)).1 rfl
                have := congrArg (fun S => S.erase a) h; rwa [Finset.erase_insert h1, Finset.erase_insert h2] at this
              have hch31 : Nat.choose 3 1 = 3 := by decide
              rw [hfeq, Finset.card_image_of_injOn hinj, Finset.card_powersetCard, Finset.card_erase_of_mem haX, hX4, hch31]
            · have hfeq : F.filter (fun B => s(a, b) ∈ internalEdges G (H0 ∪ B)) = (X.erase a).powersetCard 2 := by
                ext B; rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powersetCard]
                constructor
                · rintro ⟨⟨hBX, hB2⟩, hmem⟩
                  have hiff := (hmem_F_iff B (Finset.mem_powersetCard.mpr ⟨hBX, hB2⟩)).mp hmem
                  have haB : a ∉ B := fun h => by
                    have hbU := hiff.mp (Finset.mem_union_right _ h)
                    rcases Finset.mem_union.mp hbU with h1 | h1; exact hbH0 h1; exact hb_notX B (Finset.mem_powersetCard.mpr ⟨hBX, hB2⟩) h1
                  exact ⟨fun z hz => Finset.mem_erase.mpr ⟨fun h => haB (h ▸ hz), hBX hz⟩, hB2⟩
                · rintro ⟨hBXe, hB2⟩
                  have hBX : B ⊆ X := hBXe.trans (Finset.erase_subset _ _)
                  have haB : a ∉ B := fun h => (Finset.mem_erase.mp (hBXe h)).1 rfl
                  have hBF : B ∈ F := Finset.mem_powersetCard.mpr ⟨hBX, hB2⟩
                  exact ⟨⟨hBX, hB2⟩, (hmem_F_iff B hBF).mpr (by simp [haH0, haB, hbH0, hb_notX B hBF])⟩
              have hch32 : Nat.choose 3 2 = 3 := by decide
              rw [hfeq, Finset.card_powersetCard, Finset.card_erase_of_mem haX, hX4, hch32]
          simp only [if_pos heEXA]; omega
        · -- a ∉ X, b ∈ X: symmetric to above! e ∈ EXA!
          have hav : a ≠ v := fun h => by subst h; exact (Finset.mem_sdiff.mp hbX).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset a b).mpr (SimpleGraph.mem_edgeFinset.mp he)))
          have haA : a ∈ A := by by_contra h; exact haX (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [Finset.mem_insert, not_or]; exact ⟨hav, h⟩⟩)
          have heEXA : s(a, b) ∈ EXA := Finset.mem_filter.mpr ⟨he, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact Or.inr ⟨haA, hbX⟩⟩
          have hbH0 : b ∉ H0 := fun h => Finset.disjoint_left.mp hH0_disj_X h hbX
          have ha_notX : ∀ B ∈ F, a ∉ B := fun B hB haB => haX ((Finset.mem_powersetCard.mp hB).1 haB)
          have h3 : (F.filter (fun B => s(a, b) ∈ internalEdges G (H0 ∪ B))).card = 3 := by
            by_cases haH0 : a ∈ H0
            · have hfeq : F.filter (fun B => s(a, b) ∈ internalEdges G (H0 ∪ B)) = ((X.erase b).powersetCard 1).image (insert b) := by
                ext B; constructor
                · intro hB; rw [Finset.mem_filter] at hB
                  have hiff := (hmem_F_iff B hB.1).mp hB.2
                  have hbB : b ∈ B := by have := hiff.mp (Finset.mem_union_left _ haH0); simp [hbH0] at this; exact this
                  have hB2 := Finset.mem_powersetCard.mp hB.1
                  exact Finset.mem_image.mpr ⟨B.erase b, Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase b hB2.1, by rw [Finset.card_erase_of_mem hbB, hB2.2]⟩, Finset.insert_erase hbB⟩
                · intro hB; rcases Finset.mem_image.mp hB with ⟨C, hC, rfl⟩
                  rw [Finset.mem_powersetCard] at hC
                  have hbC : b ∉ C := fun h => (Finset.mem_erase.mp (hC.1 h)).1 rfl
                  have hBF : insert b C ∈ F := Finset.mem_powersetCard.mpr ⟨by intro z hz; rw [Finset.mem_insert] at hz; rcases hz with rfl | hz; exact hbX; exact Finset.mem_of_mem_erase (hC.1 hz), by rw [Finset.card_insert_of_notMem hbC, hC.2]⟩
                  exact Finset.mem_filter.mpr ⟨hBF, (hmem_F_iff _ hBF).mpr (by simp [haH0])⟩
              have hinj : Set.InjOn (insert b) (((X.erase b).powersetCard 1 : Finset (Finset (Fin 10))) : Set (Finset (Fin 10))) := by
                intro C1 hC1 C2 hC2 h; rw [Finset.mem_coe, Finset.mem_powersetCard] at hC1 hC2
                have h1 : b ∉ C1 := fun hm => (Finset.mem_erase.mp (hC1.1 hm)).1 rfl
                have h2 : b ∉ C2 := fun hm => (Finset.mem_erase.mp (hC2.1 hm)).1 rfl
                have := congrArg (fun S => S.erase b) h; rwa [Finset.erase_insert h1, Finset.erase_insert h2] at this
              have hch31 : Nat.choose 3 1 = 3 := by decide
              rw [hfeq, Finset.card_image_of_injOn hinj, Finset.card_powersetCard, Finset.card_erase_of_mem hbX, hX4, hch31]
            · have hfeq : F.filter (fun B => s(a, b) ∈ internalEdges G (H0 ∪ B)) = (X.erase b).powersetCard 2 := by
                ext B; rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powersetCard]
                constructor
                · rintro ⟨⟨hBX, hB2⟩, hmem⟩
                  have hiff := (hmem_F_iff B (Finset.mem_powersetCard.mpr ⟨hBX, hB2⟩)).mp hmem
                  have hbB : b ∉ B := fun h => by
                    have haU := hiff.mpr (Finset.mem_union_right _ h)
                    rcases Finset.mem_union.mp haU with h1 | h1; exact haH0 h1; exact ha_notX B (Finset.mem_powersetCard.mpr ⟨hBX, hB2⟩) h1
                  exact ⟨fun z hz => Finset.mem_erase.mpr ⟨fun h => hbB (h ▸ hz), hBX hz⟩, hB2⟩
                · rintro ⟨hBXe, hB2⟩
                  have hBX : B ⊆ X := hBXe.trans (Finset.erase_subset _ _)
                  have hbB : b ∉ B := fun h => (Finset.mem_erase.mp (hBXe h)).1 rfl
                  have hBF : B ∈ F := Finset.mem_powersetCard.mpr ⟨hBX, hB2⟩
                  exact ⟨⟨hBX, hB2⟩, (hmem_F_iff B hBF).mpr (by simp [haH0, hbH0, hbB, ha_notX B hBF])⟩
              have hch32 : Nat.choose 3 2 = 3 := by decide
              rw [hfeq, Finset.card_powersetCard, Finset.card_erase_of_mem hbX, hX4, hch32]
          simp only [if_pos heEXA]; omega
        · -- Both in insert v A: weight <= 6 if in EH01, else 0!
          have haN : a ∈ insert v A := by by_contra h; exact haX (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
          have hbN : b ∈ insert v A := by by_contra h; exact hbX (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
          by_cases h01 : s(a, b) ∈ EH01
          · have hle : (F.filter (fun B => s(a, b) ∈ internalEdges G (H0 ∪ B))).card ≤ 6 :=
              (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [hF6])
            simp only [if_pos h01]; omega
          · have h0 : F.filter (fun B => s(a, b) ∈ internalEdges G (H0 ∪ B)) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro B hBF hm
              have hiff := (hmem_F_iff B hBF).mp hm
              have haB : a ∉ B := fun h => haX ((Finset.mem_powersetCard.mp hBF).1 h)
              have hbB : b ∉ B := fun h => hbX ((Finset.mem_powersetCard.mp hBF).1 h)
              simp only [Finset.mem_union, haB, hbB, or_false] at hiff
              apply h01; refine Finset.mem_filter.mpr ⟨he, ?_⟩
              simp only [Sym2.lift_mk, decide_eq_true_eq]
              by_cases ha0 : a ∈ H0
              · exact Or.inl ⟨ha0, hiff.mp ha0⟩
              · exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨haN, ha0⟩, Finset.mem_sdiff.mpr ⟨hbN, fun h => ha0 (hiff.mpr h)⟩⟩
            rw [h0, Finset.card_empty]; omega
    have hsum_hi : ∑ e ∈ G.edgeFinset, (F.filter (fun B => e ∈ internalEdges G (H0 ∪ B))).card ≤
        6 * EH01.card + 2 * EX.card + 3 * EXA.card := by
      calc _ ≤ ∑ e ∈ G.edgeFinset, ((if e ∈ EH01 then 6 else 0) + (if e ∈ EX then 2 else 0) + (if e ∈ EXA then 3 else 0)) :=
            Finset.sum_le_sum hwt
        _ = (∑ e ∈ G.edgeFinset, if e ∈ EH01 then 6 else 0) + (∑ e ∈ G.edgeFinset, if e ∈ EX then 2 else 0) +
            (∑ e ∈ G.edgeFinset, if e ∈ EXA then 3 else 0) := by simp only [Finset.sum_add_distrib]
        _ = 6 * EH01.card + 2 * EX.card + 3 * EXA.card := by
            have h1 : (G.edgeFinset.filter (fun e => e ∈ EH01)) = EH01 := Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
            have h2 : (G.edgeFinset.filter (fun e => e ∈ EX)) = EX := Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
            have h3 : (G.edgeFinset.filter (fun e => e ∈ EXA)) = EXA := Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
            simp only [Finset.sum_ite, Finset.sum_const, smul_eq_mul, h1, h2, h3, mul_comm, zero_mul, add_zero]
    omega
  exact ⟨hMA_le1, hm_sum, hbal_k, hcut_k, hb2_k⟩

-- General packing-saving inequality for P12 and its 11-triangle variants!
private lemma no_minimal_10_deg5_case1_pack {k : ℕ} {G : SimpleGraph (Fin 10)} [DecidableRel G.Adj]
    (hM : MinimalHyp 10 G k) (v : Fin 10)
    (P : List (Fin 10 × Fin 10 × Fin 10)) (hval : validTriList P = true)
    (U : List (Fin 10 × Fin 10)) (hun : unusedInTriList P U = true)
    (h01 : s((0 : Fin 10), 1) ∈ (U.map (fun p => s(p.1, p.2))).toFinset)
    (h02 : s((0 : Fin 10), 2) ∈ (U.map (fun p => s(p.1, p.2))).toFinset)
    (h03 : s((0 : Fin 10), 3) ∈ (U.map (fun p => s(p.1, p.2))).toFinset)
    (h04 : s((0 : Fin 10), 4) ∈ (U.map (fun p => s(p.1, p.2))).toFinset)
    (σ : Equiv.Perm (Fin 10)) (hσ0 : σ 0 = v)
    (hX4 : ((Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v)).card = 4)
    (hσX : ∀ x ∈ (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v),
      σ.symm x = 1 ∨ σ.symm x = 2 ∨ σ.symm x = 3 ∨ σ.symm x = 4)
    (hm_sum : (missingEdges G).card = 4 +
      ((missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ G.neighborFinset v ∧ b ∈ G.neighborFinset v), fun _ _ => by simp [and_comm]⟩ e)).card +
      ((missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ Finset.univ \ insert v (G.neighborFinset v) ∧ b ∈ Finset.univ \ insert v (G.neighborFinset v)), fun _ _ => by simp [and_comm]⟩ e)).card +
      ((missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide ((a ∈ Finset.univ \ insert v (G.neighborFinset v) ∧ b ∈ G.neighborFinset v) ∨ (a ∈ G.neighborFinset v ∧ b ∈ Finset.univ \ insert v (G.neighborFinset v))), fun _ _ => by simp [or_comm, and_comm]⟩ e)).card)
    (Saved : Finset (Sym2 (Fin 10)))
    (hSaved_sub : Saved ⊆ missingEdges G)
    (hSaved_notv : ∀ e ∈ Saved, v ∉ e)
    (hSaved_U : ∀ e ∈ Saved, Sym2.map σ.symm e ∈ (U.map (fun p => s(p.1, p.2))).toFinset) :
    P.length + Saved.card ≤ k +
      ((missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ G.neighborFinset v ∧ b ∈ G.neighborFinset v), fun _ _ => by simp [and_comm]⟩ e)).card +
      ((missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ Finset.univ \ insert v (G.neighborFinset v) ∧ b ∈ Finset.univ \ insert v (G.neighborFinset v)), fun _ _ => by simp [and_comm]⟩ e)).card +
      ((missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide ((a ∈ Finset.univ \ insert v (G.neighborFinset v) ∧ b ∈ G.neighborFinset v) ∨ (a ∈ G.neighborFinset v ∧ b ∈ Finset.univ \ insert v (G.neighborFinset v))), fun _ _ => by simp [or_comm, and_comm]⟩ e)).card := by
  let X := (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v)
  let M0 := X.image (fun x => s(v, x))
  have hM0_sub : M0 ⊆ missingEdges G := by
    intro e he; rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
    rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hx
    exact mem_missingEdges.mpr ⟨Ne.symm hx.2.1, fun h => hx.2.2 ((G.mem_neighborFinset v x).mpr h)⟩
  have hM0_U : ∀ e ∈ M0, Sym2.map σ.symm e ∈ (U.map (fun p => s(p.1, p.2))).toFinset := by
    intro e he; rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
    have h0 : σ.symm v = 0 := by rw [← hσ0, Equiv.symm_apply_apply]
    simp only [Sym2.map_mk, h0]
    rcases hσX x hx with h | h | h | h <;> rw [h]
    · exact h01
    · exact h02
    · exact h03
    · exact h04
  have hdisj : Disjoint M0 Saved := by
    rw [Finset.disjoint_left]; intro e h1 h2; rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩
    exact hSaved_notv _ h2 (by simp)
  have hM0_card : M0.card = 4 := by
    have hinj : Set.InjOn (fun x => s(v, x)) (X : Set (Fin 10)) := by
      intro x _ y _ h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h1, h2⟩; exact h; exact h2.trans h1
    rw [Finset.card_image_of_injOn hinj]; exact hX4
  have hsub2 : (missingEdges G).image (Sym2.map σ.symm) \ (U.map (fun p => s(p.1, p.2))).toFinset ⊆
      (missingEdges G \ (M0 ∪ Saved)).image (Sym2.map σ.symm) := by
    intro e he; rw [Finset.mem_sdiff] at he
    rcases Finset.mem_image.mp he.1 with ⟨e', he', rfl⟩
    refine Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨he', fun hu => he.2 ?_⟩)
    rcases Finset.mem_union.mp hu with h | h; exact hM0_U e' h; exact hSaved_U e' h
  have hp := packing_from_perm_avoid hM P hval U hun σ
  have hle := Finset.card_le_card hsub2
  rw [card_image_sym2_perm, Finset.card_sdiff_of_subset (Finset.union_subset hM0_sub hSaved_sub),
    Finset.card_union_of_disjoint hdisj, hM0_card] at hle
  have hsub_le : (M0 ∪ Saved).card ≤ (missingEdges G).card := Finset.card_le_card (Finset.union_subset hM0_sub hSaved_sub)
  rw [Finset.card_union_of_disjoint hdisj, hM0_card] at hsub_le
  omega

-- Helper: enumerate a 5-element set A putting 2 distinct elements a5, a6 first (and optionally a7, a8, a9)!
private lemma enum5_first2 {A : Finset (Fin 10)} (hA5 : A.card = 5)
    {a5 a6 : Fin 10} (h5 : a5 ∈ A) (h6 : a6 ∈ A) (h56 : a5 ≠ a6) :
    ∃ a7 a8 a9 : Fin 10, ({a5, a6, a7, a8, a9} : Finset (Fin 10)) = A ∧
      a5 ≠ a7 ∧ a5 ≠ a8 ∧ a5 ≠ a9 ∧ a6 ≠ a7 ∧ a6 ≠ a8 ∧ a6 ≠ a9 ∧ a7 ≠ a8 ∧ a7 ≠ a9 ∧ a8 ≠ a9 := by
  have hsub : ({a5, a6} : Finset (Fin 10)) ⊆ A := by intro z hz; simp at hz; rcases hz with rfl | rfl; exact h5; exact h6
  have h3 : (A \ {a5, a6}).card = 3 := by rw [Finset.card_sdiff_of_subset hsub, hA5, Finset.card_pair h56]
  rcases Finset.card_eq_three.mp h3 with ⟨a7, a8, a9, h78, h79, h89, heq⟩
  have hm7 : a7 ∈ A \ {a5, a6} := heq ▸ by simp
  have hm8 : a8 ∈ A \ {a5, a6} := heq ▸ by simp
  have hm9 : a9 ∈ A \ {a5, a6} := heq ▸ by simp
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hm7 hm8 hm9
  refine ⟨a7, a8, a9, ?_, Ne.symm hm7.2.1, Ne.symm hm8.2.1, Ne.symm hm9.2.1, Ne.symm hm7.2.2, Ne.symm hm8.2.2, Ne.symm hm9.2.2, h78, h79, h89⟩
  ext z; constructor
  · intro hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl; exact h5; exact h6; exact hm7.1; exact hm8.1; exact hm9.1
  · intro hz; by_cases h1 : z = a5; simp [h1]; by_cases h2 : z = a6; simp [h2]
    have : z ∈ A \ {a5, a6} := Finset.mem_sdiff.mpr ⟨hz, by simp [h1, h2]⟩
    rw [heq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; grind

private lemma enum5_first3 {A : Finset (Fin 10)} (hA5 : A.card = 5)
    {a5 a6 a7 : Fin 10} (h5 : a5 ∈ A) (h6 : a6 ∈ A) (h7 : a7 ∈ A)
    (h56 : a5 ≠ a6) (h57 : a5 ≠ a7) (h67 : a6 ≠ a7) :
    ∃ a8 a9 : Fin 10, ({a5, a6, a7, a8, a9} : Finset (Fin 10)) = A ∧
      a5 ≠ a8 ∧ a5 ≠ a9 ∧ a6 ≠ a8 ∧ a6 ≠ a9 ∧ a7 ≠ a8 ∧ a7 ≠ a9 ∧ a8 ≠ a9 := by
  have hsub : ({a5, a6, a7} : Finset (Fin 10)) ⊆ A := by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> assumption
  have h2 : (A \ {a5, a6, a7}).card = 2 := by
    rw [Finset.card_sdiff_of_subset hsub, hA5, Finset.card_insert_of_notMem (by simp [h56, h57]), Finset.card_pair h67]
  rcases Finset.card_eq_two.mp h2 with ⟨a8, a9, h89, heq⟩
  have hm8 : a8 ∈ A \ {a5, a6, a7} := heq ▸ by simp
  have hm9 : a9 ∈ A \ {a5, a6, a7} := heq ▸ by simp
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, not_or, not_or] at hm8 hm9
  refine ⟨a8, a9, ?_, Ne.symm hm8.2.1, Ne.symm hm9.2.1, Ne.symm hm8.2.2.1, Ne.symm hm9.2.2.1, Ne.symm hm8.2.2.2, Ne.symm hm9.2.2.2, h89⟩
  ext z; constructor
  · intro hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl; exact h5; exact h6; exact h7; exact hm8.1; exact hm9.1
  · intro hz; by_cases h1 : z = a5; simp [h1]; by_cases h2 : z = a6; simp [h2]; by_cases h3 : z = a7; simp [h3]
    have : z ∈ A \ {a5, a6, a7} := Finset.mem_sdiff.mpr ⟨hz, by simp [h1, h2, h3]⟩
    rw [heq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; grind

private lemma enum5_first4 {A : Finset (Fin 10)} (hA5 : A.card = 5)
    {a5 a6 a7 a8 : Fin 10} (h5 : a5 ∈ A) (h6 : a6 ∈ A) (h7 : a7 ∈ A) (h8 : a8 ∈ A)
    (h56 : a5 ≠ a6) (h57 : a5 ≠ a7) (h58 : a5 ≠ a8) (h67 : a6 ≠ a7) (h68 : a6 ≠ a8) (h78 : a7 ≠ a8) :
    ∃ a9 : Fin 10, ({a5, a6, a7, a8, a9} : Finset (Fin 10)) = A ∧
      a5 ≠ a9 ∧ a6 ≠ a9 ∧ a7 ≠ a9 ∧ a8 ≠ a9 := by
  have hsub : ({a5, a6, a7, a8} : Finset (Fin 10)) ⊆ A := by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have h1 : (A \ {a5, a6, a7, a8}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hA5, Finset.card_insert_of_notMem (by simp [h56, h57, h58]),
      Finset.card_insert_of_notMem (by simp [h67, h68]), Finset.card_pair h78]
  rcases Finset.card_eq_one.mp h1 with ⟨a9, heq⟩
  have hm9 : a9 ∈ A \ {a5, a6, a7, a8} := heq ▸ by simp
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, not_or, not_or, not_or] at hm9
  refine ⟨a9, ?_, Ne.symm hm9.2.1, Ne.symm hm9.2.2.1, Ne.symm hm9.2.2.2.1, Ne.symm hm9.2.2.2.2⟩
  ext z; constructor
  · intro hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl; exact h5; exact h6; exact h7; exact h8; exact hm9.1
  · intro hz; by_cases h1' : z = a5; simp [h1']; by_cases h2' : z = a6; simp [h2']; by_cases h3' : z = a7; simp [h3']; by_cases h4' : z = a8; simp [h4']
    have : z ∈ A \ {a5, a6, a7, a8} := Finset.mem_sdiff.mpr ⟨hz, by simp [h1', h2', h3', h4']⟩
    rw [heq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; grind

private lemma enum4_last2 {X : Finset (Fin 10)} (hX4 : X.card = 4)
    {x3 x4 : Fin 10} (h3 : x3 ∈ X) (h4 : x4 ∈ X) (h34 : x3 ≠ x4) :
    ∃ x1 x2 : Fin 10, ({x1, x2, x3, x4} : Finset (Fin 10)) = X ∧
      x1 ≠ x2 ∧ x1 ≠ x3 ∧ x1 ≠ x4 ∧ x2 ≠ x3 ∧ x2 ≠ x4 := by
  have hsub : ({x3, x4} : Finset (Fin 10)) ⊆ X := by intro z hz; simp at hz; rcases hz with rfl | rfl; exact h3; exact h4
  have h2 : (X \ {x3, x4}).card = 2 := by rw [Finset.card_sdiff_of_subset hsub, hX4, Finset.card_pair h34]
  rcases Finset.card_eq_two.mp h2 with ⟨x1, x2, h12, heq⟩
  have hm1 : x1 ∈ X \ {x3, x4} := heq ▸ by simp
  have hm2 : x2 ∈ X \ {x3, x4} := heq ▸ by simp
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hm1 hm2
  refine ⟨x1, x2, ?_, h12, hm1.2.1, hm1.2.2, hm2.2.1, hm2.2.2⟩
  ext z; constructor
  · intro hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl; exact hm1.1; exact hm2.1; exact h3; exact h4
  · intro hz; by_cases h1 : z = x3; simp [h1]; by_cases h2 : z = x4; simp [h2]
    have : z ∈ X \ {x3, x4} := Finset.mem_sdiff.mpr ⟨hz, by simp [h1, h2]⟩
    rw [heq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; grind

-- Case B of Case 1: m_X = 0, m_XA = 8 (every x ∈ X misses 2 vertices of A), and when r = 1, at most one x misses rEdge!
private lemma no_minimal_10_deg5_case1_m8 {k : ℕ} {G : SimpleGraph (Fin 10)} [DecidableRel G.Adj]
    (hM : MinimalHyp 10 G k) (v : Fin 10) (hdv : G.degree v = 5) (hk6 : k ≤ 6)
    (hm_sum : (missingEdges G).card = 4 +
      ((missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ G.neighborFinset v ∧ b ∈ G.neighborFinset v), fun _ _ => by simp [and_comm]⟩ e)).card +
      ((missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ Finset.univ \ insert v (G.neighborFinset v) ∧ b ∈ Finset.univ \ insert v (G.neighborFinset v)), fun _ _ => by simp [and_comm]⟩ e)).card +
      ((missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide ((a ∈ Finset.univ \ insert v (G.neighborFinset v) ∧ b ∈ G.neighborFinset v) ∨ (a ∈ G.neighborFinset v ∧ b ∈ Finset.univ \ insert v (G.neighborFinset v))), fun _ _ => by simp [or_comm, and_comm]⟩ e)).card)
    (hMA_le1 : ((missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ G.neighborFinset v ∧ b ∈ G.neighborFinset v), fun _ _ => by simp [and_comm]⟩ e)).card ≤ 1)
    (hMX0 : ((missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ Finset.univ \ insert v (G.neighborFinset v) ∧ b ∈ Finset.univ \ insert v (G.neighborFinset v)), fun _ _ => by simp [and_comm]⟩ e)).card = 0)
    (hMXA8 : ((missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide ((a ∈ Finset.univ \ insert v (G.neighborFinset v) ∧ b ∈ G.neighborFinset v) ∨ (a ∈ G.neighborFinset v ∧ b ∈ Finset.univ \ insert v (G.neighborFinset v))), fun _ _ => by simp [or_comm, and_comm]⟩ e)).card = 8)
    (heach2 : ∀ x ∈ (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v), (G.neighborFinset v \ G.neighborFinset x).card = 2)
    (hnotA : ∀ a b : Fin 10, a ∈ G.neighborFinset v → b ∈ G.neighborFinset v → a ≠ b → ¬ G.Adj a b →
      ¬ ∃ x y : Fin 10, x ∈ (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v) ∧
        y ∈ (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v) ∧ x ≠ y ∧
        ¬ G.Adj x a ∧ ¬ G.Adj x b ∧ ¬ G.Adj y a ∧ ¬ G.Adj y b) : False := by
  let A := G.neighborFinset v
  have hA5 : A.card = 5 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hdv]
  let X := (Finset.univ : Finset (Fin 10)) \ insert v A
  have hNv6 : (insert v A).card = 6 := by rw [Finset.card_insert_of_notMem (by simp [A]), hA5]
  have hX4 : X.card = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hNv6]
  have hne_vA : ∀ a ∈ A, v ≠ a := fun a ha => G.ne_of_adj ((G.mem_neighborFinset v a).mp ha)
  have hne_vX : ∀ x ∈ X, v ≠ x := fun x hx h => (Finset.mem_sdiff.mp hx).2 (h ▸ Finset.mem_insert_self _ _)
  have hne_XA : ∀ x ∈ X, ∀ a ∈ A, x ≠ a := fun x hx a ha h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem (h ▸ ha))
  change ((missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ A ∧ b ∈ A), fun _ _ => by simp [and_comm]⟩ e)).card ≤ 1 at hMA_le1
  -- Clean kill helper for any 11-triangle packing P12_noT with 4 saved edges (r=0) or 5 saved edges (r=1)!
  have hkill_P11 : ∀ (P : List (Fin 10 × Fin 10 × Fin 10)) (U : List (Fin 10 × Fin 10)),
      validTriList P = true → unusedInTriList P U = true → P.length = 11 →
      s((0 : Fin 10), 1) ∈ (U.map (fun p => s(p.1, p.2))).toFinset →
      s((0 : Fin 10), 2) ∈ (U.map (fun p => s(p.1, p.2))).toFinset →
      s((0 : Fin 10), 3) ∈ (U.map (fun p => s(p.1, p.2))).toFinset →
      s((0 : Fin 10), 4) ∈ (U.map (fun p => s(p.1, p.2))).toFinset →
      ∀ (x1 x2 x3 x4 a5 a6 a7 a8 a9 : Fin 10),
      ({x1, x2, x3, x4} : Finset (Fin 10)) = X → ({a5, a6, a7, a8, a9} : Finset (Fin 10)) = A →
      x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 →
      a5 ≠ a6 → a5 ≠ a7 → a5 ≠ a8 → a5 ≠ a9 → a6 ≠ a7 → a6 ≠ a8 → a6 ≠ a9 → a7 ≠ a8 → a7 ≠ a9 → a8 ≠ a9 →
      ∀ (Saved : Finset (Sym2 (Fin 10))),
      Saved ⊆ missingEdges G → (∀ e ∈ Saved, v ∉ e) →
      4 + ((missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ A ∧ b ∈ A), fun _ _ => by simp [and_comm]⟩ e)).card ≤ Saved.card →
      (∀ σ : Equiv.Perm (Fin 10), σ 0 = v → σ 1 = x1 → σ 2 = x2 → σ 3 = x3 → σ 4 = x4 →
        σ 5 = a5 → σ 6 = a6 → σ 7 = a7 → σ 8 = a8 → σ 9 = a9 →
        ∀ e ∈ Saved, Sym2.map σ.symm e ∈ (U.map (fun p => s(p.1, p.2))).toFinset) → False := by
    intro P U hval hun hlen h01 h02 h03 h04 x1 x2 x3 x4 a5 a6 a7 a8 a9 hXe hAe
      hx12 hx13 hx14 hx23 hx24 hx34 ha56 ha57 ha58 ha59 ha67 ha68 ha69 ha78 ha79 ha89 Saved hSsub hSnv hSc hSU
    rcases mk_perm_vXA hXe hAe hx12 hx13 hx14 hx23 hx24 hx34 ha56 ha57 ha58 ha59 ha67 ha68 ha69 ha78 ha79 ha89 with
      ⟨σ, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9⟩
    have hσX : ∀ x ∈ (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v),
        σ.symm x = 1 ∨ σ.symm x = 2 ∨ σ.symm x = 3 ∨ σ.symm x = 4 := by
      intro x hx; change x ∈ X at hx; rw [← hXe] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl (by rw [← hs1, Equiv.symm_apply_apply])
      · exact Or.inr (Or.inl (by rw [← hs2, Equiv.symm_apply_apply]))
      · exact Or.inr (Or.inr (Or.inl (by rw [← hs3, Equiv.symm_apply_apply])))
      · exact Or.inr (Or.inr (Or.inr (by rw [← hs4, Equiv.symm_apply_apply])))
    have hp := no_minimal_10_deg5_case1_pack hM v P hval U hun h01 h02 h03 h04 σ hs0 hX4 hσX hm_sum Saved hSsub hSnv
      (hSU σ hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9)
    rw [hlen] at hp; change 4 + ((missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ G.neighborFinset v ∧ b ∈ G.neighborFinset v), fun _ _ => by simp [and_comm]⟩ e)).card ≤ Saved.card at hSc
    omega
  -- Helper: given x4 != y in X, M(x4) = {a5, a6}, and a5..a9 enumerating A such that M(y) ∈ {{a5,a6},{a5,a7},{a7,a8},{a6,a8}},
  -- PLUS optionally rEdge ∈ {s(a6, a7), s(a8, a9)} when r = 1, kill by one of P12_no356/257/378/168!
  have hkill_4targets : ∀ (x4 y a5 a6 a7 a8 a9 : Fin 10),
      x4 ∈ X → y ∈ X → x4 ≠ y → ({a5, a6, a7, a8, a9} : Finset (Fin 10)) = A →
      a5 ≠ a6 → a5 ≠ a7 → a5 ≠ a8 → a5 ≠ a9 → a6 ≠ a7 → a6 ≠ a8 → a6 ≠ a9 → a7 ≠ a8 → a7 ≠ a9 → a8 ≠ a9 →
      ¬ G.Adj x4 a5 → ¬ G.Adj x4 a6 →
      ((¬ G.Adj y a5 ∧ ¬ G.Adj y a6) ∨ (¬ G.Adj y a5 ∧ ¬ G.Adj y a7) ∨ (¬ G.Adj y a7 ∧ ¬ G.Adj y a8) ∨ (¬ G.Adj y a6 ∧ ¬ G.Adj y a8)) →
      (((missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ A ∧ b ∈ A), fun _ _ => by simp [and_comm]⟩ e)).card = 0 ∨
        ¬ G.Adj a6 a7 ∨ ¬ G.Adj a8 a9) → False := by
    intro x4 y a5 a6 a7 a8 a9 hx4 hy hxy hAe ha56 ha57 ha58 ha59 ha67 ha68 ha69 ha78 ha79 ha89 h45 h46 hy_t hr_ok
    rcases enum4_last2 hX4 hy hx4 hxy.symm with ⟨x1, x2, hXe, hx12, hx13, hx14, hx23, hx24⟩
    have hmA : ∀ a ∈ ({a5, a6, a7, a8, a9} : Finset (Fin 10)), a ∈ A := fun a ha => hAe ▸ ha
    have h4edges_card : ∀ (p q : Fin 10), p ∈ A → q ∈ A → p ≠ q →
        ({s(x4, a5), s(x4, a6), s(y, p), s(y, q)} : Finset (Sym2 (Fin 10))).card = 4 := by
      intro p q hp hq hpq
      have hx4A := hne_XA x4 hx4; have hyA := hne_XA y hy
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, not_or]; refine ⟨by grind, by have := hx4A p hp; have := hyA a5 (hmA a5 (by simp)); grind, by have := hx4A q hq; have := hyA a5 (hmA a5 (by simp)); grind⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, not_or]; refine ⟨by have := hx4A p hp; have := hyA a6 (hmA a6 (by simp)); grind, by have := hx4A q hq; have := hyA a6 (hmA a6 (by simp)); grind⟩),
        Finset.card_pair (by intro h; rw [Sym2.eq_iff] at h; have := hyA p hp; have := hyA q hq; grind)]
    have h5edges_card : ∀ (p q u w : Fin 10), p ∈ A → q ∈ A → u ∈ A → w ∈ A → p ≠ q → u ≠ w →
        ({s(u, w), s(x4, a5), s(x4, a6), s(y, p), s(y, q)} : Finset (Sym2 (Fin 10))).card = 5 := by
      intro p q u w hp hq hu hw hpq huw
      have hnot : s(u, w) ∉ ({s(x4, a5), s(x4, a6), s(y, p), s(y, q)} : Finset (Sym2 (Fin 10))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, not_or]
        have hx4u := hne_XA x4 hx4 u hu; have hx4w := hne_XA x4 hx4 w hw
        have hyu := hne_XA y hy u hu; have hyw := hne_XA y hy w hw
        grind
      rw [Finset.card_insert_of_notMem hnot, h4edges_card p q hp hq hpq]
    have hfinish : ∀ (P : List (Fin 10 × Fin 10 × Fin 10)) (U : List (Fin 10 × Fin 10)),
        validTriList P = true → unusedInTriList P U = true → P.length = 11 →
        s((0 : Fin 10), 1) ∈ (U.map (fun p => s(p.1, p.2))).toFinset →
        s((0 : Fin 10), 2) ∈ (U.map (fun p => s(p.1, p.2))).toFinset →
        s((0 : Fin 10), 3) ∈ (U.map (fun p => s(p.1, p.2))).toFinset →
        s((0 : Fin 10), 4) ∈ (U.map (fun p => s(p.1, p.2))).toFinset →
        s((4 : Fin 10), 5) ∈ (U.map (fun p => s(p.1, p.2))).toFinset →
        s((4 : Fin 10), 6) ∈ (U.map (fun p => s(p.1, p.2))).toFinset →
        s((6 : Fin 10), 7) ∈ (U.map (fun p => s(p.1, p.2))).toFinset →
        s((8 : Fin 10), 9) ∈ (U.map (fun p => s(p.1, p.2))).toFinset →
        ∀ (z1 z2 z3 : Fin 10), ({z1, z2, z3, x4} : Finset (Fin 10)) = X →
        z1 ≠ z2 → z1 ≠ z3 → z1 ≠ x4 → z2 ≠ z3 → z2 ≠ x4 → z3 ≠ x4 →
        ∀ (p q : Fin 10), p ∈ A → q ∈ A → p ≠ q → ¬ G.Adj y p → ¬ G.Adj y q →
        (∀ σ : Equiv.Perm (Fin 10), σ 0 = v → σ 1 = z1 → σ 2 = z2 → σ 3 = z3 → σ 4 = x4 →
          σ 5 = a5 → σ 6 = a6 → σ 7 = a7 → σ 8 = a8 → σ 9 = a9 →
          Sym2.map σ.symm s(y, p) ∈ (U.map (fun r => s(r.1, r.2))).toFinset ∧
          Sym2.map σ.symm s(y, q) ∈ (U.map (fun r => s(r.1, r.2))).toFinset) → False := by
      intro P U hval hun hlen h01 h02 h03 h04 h45u h46u h67u h89u z1 z2 z3 hZe hz12 hz13 hz14 hz23 hz24 hz34 p q hp hq hpq hyp hyq hUypq
      rcases hr_ok with hr0 | hna67 | hna89
      · refine hkill_P11 P U hval hun hlen h01 h02 h03 h04 z1 z2 z3 x4 a5 a6 a7 a8 a9 hZe hAe
          hz12 hz13 hz14 hz23 hz24 hz34 ha56 ha57 ha58 ha59 ha67 ha68 ha69 ha78 ha79 ha89
          {s(x4, a5), s(x4, a6), s(y, p), s(y, q)} ?_ ?_ (by rw [hr0, h4edges_card p q hp hq hpq]) ?_
        · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl
          · exact mem_missingEdges.mpr ⟨hne_XA x4 hx4 a5 (hmA a5 (by simp)), h45⟩
          · exact mem_missingEdges.mpr ⟨hne_XA x4 hx4 a6 (hmA a6 (by simp)), h46⟩
          · exact mem_missingEdges.mpr ⟨hne_XA y hy p hp, hyp⟩
          · exact mem_missingEdges.mpr ⟨hne_XA y hy q hq, hyq⟩
        · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl
          · rw [Sym2.mem_iff, not_or]; exact ⟨hne_vX x4 hx4, hne_vA a5 (hmA a5 (by simp))⟩
          · rw [Sym2.mem_iff, not_or]; exact ⟨hne_vX x4 hx4, hne_vA a6 (hmA a6 (by simp))⟩
          · rw [Sym2.mem_iff, not_or]; exact ⟨hne_vX y hy, hne_vA p hp⟩
          · rw [Sym2.mem_iff, not_or]; exact ⟨hne_vX y hy, hne_vA q hq⟩
        · intro σ hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl
          · rw [← hs4, ← hs5]; simp only [Sym2.map_mk, Equiv.symm_apply_apply]; exact h45u
          · rw [← hs4, ← hs6]; simp only [Sym2.map_mk, Equiv.symm_apply_apply]; exact h46u
          · exact (hUypq σ hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9).1
          · exact (hUypq σ hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9).2
      · refine hkill_P11 P U hval hun hlen h01 h02 h03 h04 z1 z2 z3 x4 a5 a6 a7 a8 a9 hZe hAe
          hz12 hz13 hz14 hz23 hz24 hz34 ha56 ha57 ha58 ha59 ha67 ha68 ha69 ha78 ha79 ha89
          {s(a6, a7), s(x4, a5), s(x4, a6), s(y, p), s(y, q)} ?_ ?_ (by rw [h5edges_card p q a6 a7 hp hq (hmA a6 (by simp)) (hmA a7 (by simp)) hpq ha67]; omega) ?_
        · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl | rfl
          · exact mem_missingEdges.mpr ⟨ha67, hna67⟩
          · exact mem_missingEdges.mpr ⟨hne_XA x4 hx4 a5 (hmA a5 (by simp)), h45⟩
          · exact mem_missingEdges.mpr ⟨hne_XA x4 hx4 a6 (hmA a6 (by simp)), h46⟩
          · exact mem_missingEdges.mpr ⟨hne_XA y hy p hp, hyp⟩
          · exact mem_missingEdges.mpr ⟨hne_XA y hy q hq, hyq⟩
        · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl | rfl
          · rw [Sym2.mem_iff, not_or]; exact ⟨hne_vA a6 (hmA a6 (by simp)), hne_vA a7 (hmA a7 (by simp))⟩
          · rw [Sym2.mem_iff, not_or]; exact ⟨hne_vX x4 hx4, hne_vA a5 (hmA a5 (by simp))⟩
          · rw [Sym2.mem_iff, not_or]; exact ⟨hne_vX x4 hx4, hne_vA a6 (hmA a6 (by simp))⟩
          · rw [Sym2.mem_iff, not_or]; exact ⟨hne_vX y hy, hne_vA p hp⟩
          · rw [Sym2.mem_iff, not_or]; exact ⟨hne_vX y hy, hne_vA q hq⟩
        · intro σ hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl | rfl
          · rw [← hs6, ← hs7]; simp only [Sym2.map_mk, Equiv.symm_apply_apply]; exact h67u
          · rw [← hs4, ← hs5]; simp only [Sym2.map_mk, Equiv.symm_apply_apply]; exact h45u
          · rw [← hs4, ← hs6]; simp only [Sym2.map_mk, Equiv.symm_apply_apply]; exact h46u
          · exact (hUypq σ hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9).1
          · exact (hUypq σ hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9).2
      · refine hkill_P11 P U hval hun hlen h01 h02 h03 h04 z1 z2 z3 x4 a5 a6 a7 a8 a9 hZe hAe
          hz12 hz13 hz14 hz23 hz24 hz34 ha56 ha57 ha58 ha59 ha67 ha68 ha69 ha78 ha79 ha89
          {s(a8, a9), s(x4, a5), s(x4, a6), s(y, p), s(y, q)} ?_ ?_ (by rw [h5edges_card p q a8 a9 hp hq (hmA a8 (by simp)) (hmA a9 (by simp)) hpq ha89]; omega) ?_
        · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl | rfl
          · exact mem_missingEdges.mpr ⟨ha89, hna89⟩
          · exact mem_missingEdges.mpr ⟨hne_XA x4 hx4 a5 (hmA a5 (by simp)), h45⟩
          · exact mem_missingEdges.mpr ⟨hne_XA x4 hx4 a6 (hmA a6 (by simp)), h46⟩
          · exact mem_missingEdges.mpr ⟨hne_XA y hy p hp, hyp⟩
          · exact mem_missingEdges.mpr ⟨hne_XA y hy q hq, hyq⟩
        · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl | rfl
          · rw [Sym2.mem_iff, not_or]; exact ⟨hne_vA a8 (hmA a8 (by simp)), hne_vA a9 (hmA a9 (by simp))⟩
          · rw [Sym2.mem_iff, not_or]; exact ⟨hne_vX x4 hx4, hne_vA a5 (hmA a5 (by simp))⟩
          · rw [Sym2.mem_iff, not_or]; exact ⟨hne_vX x4 hx4, hne_vA a6 (hmA a6 (by simp))⟩
          · rw [Sym2.mem_iff, not_or]; exact ⟨hne_vX y hy, hne_vA p hp⟩
          · rw [Sym2.mem_iff, not_or]; exact ⟨hne_vX y hy, hne_vA q hq⟩
        · intro σ hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl | rfl
          · rw [← hs8, ← hs9]; simp only [Sym2.map_mk, Equiv.symm_apply_apply]; exact h89u
          · rw [← hs4, ← hs5]; simp only [Sym2.map_mk, Equiv.symm_apply_apply]; exact h45u
          · rw [← hs4, ← hs6]; simp only [Sym2.map_mk, Equiv.symm_apply_apply]; exact h46u
          · exact (hUypq σ hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9).1
          · exact (hUypq σ hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9).2
    rcases hy_t with ⟨hy5, hy6⟩ | ⟨hy5, hy7⟩ | ⟨hy7, hy8⟩ | ⟨hy6, hy8⟩
    · exact hfinish P12_no356 U12_no356 valid_P12_no356 unused_U12_no356 (by decide)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        x1 x2 y hXe hx12 hx13 hx14 hx23 hx24 hxy.symm a5 a6 (hmA a5 (by simp)) (hmA a6 (by simp)) ha56 hy5 hy6
        (fun σ _ _ _ hs3 _ hs5 hs6 _ _ _ => ⟨by rw [← hs3, ← hs5]; simp only [Sym2.map_mk, Equiv.symm_apply_apply]; decide, by rw [← hs3, ← hs6]; simp only [Sym2.map_mk, Equiv.symm_apply_apply]; decide⟩)
    · exact hfinish P12_no257 U12_no257 valid_P12_no257 unused_U12_no257 (by decide)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        x1 y x2 (by rw [← hXe]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
        hx13 hx12 hx14 hx23.symm hxy.symm hx24 a5 a7 (hmA a5 (by simp)) (hmA a7 (by simp)) ha57 hy5 hy7
        (fun σ _ _ hs2 _ _ hs5 _ hs7 _ _ => ⟨by rw [← hs2, ← hs5]; simp only [Sym2.map_mk, Equiv.symm_apply_apply]; decide, by rw [← hs2, ← hs7]; simp only [Sym2.map_mk, Equiv.symm_apply_apply]; decide⟩)
    · exact hfinish P12_no378 U12_no378 valid_P12_no378 unused_U12_no378 (by decide)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        x1 x2 y hXe hx12 hx13 hx14 hx23 hx24 hxy.symm a7 a8 (hmA a7 (by simp)) (hmA a8 (by simp)) ha78 hy7 hy8
        (fun σ _ _ _ hs3 _ _ _ hs7 hs8 _ => ⟨by rw [← hs3, ← hs7]; simp only [Sym2.map_mk, Equiv.symm_apply_apply]; decide, by rw [← hs3, ← hs8]; simp only [Sym2.map_mk, Equiv.symm_apply_apply]; decide⟩)
    · exact hfinish P12_no168 U12_no168 valid_P12_no168 unused_U12_no168 (by decide)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        y x1 x2 (by rw [← hXe]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
        hx13.symm hx23.symm hxy.symm hx12 hx14 hx24 a6 a8 (hmA a6 (by simp)) (hmA a8 (by simp)) ha68 hy6 hy8
        (fun σ _ hs1 _ _ _ _ hs6 _ hs8 _ => ⟨by rw [← hs1, ← hs6]; simp only [Sym2.map_mk, Equiv.symm_apply_apply]; decide, by rw [← hs1, ← hs8]; simp only [Sym2.map_mk, Equiv.symm_apply_apply]; decide⟩)
  -- Helper: extract the 2 missing A-neighbors of any x ∈ X!
  have hex_M : ∀ x ∈ X, ∃ p q : Fin 10, p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ ¬ G.Adj x p ∧ ¬ G.Adj x q := fun x hx => by
    rcases Finset.card_eq_two.mp (heach2 x hx) with ⟨p, q, hpq, heq⟩
    have hp : p ∈ A \ G.neighborFinset x := heq ▸ by simp
    have hq : q ∈ A \ G.neighborFinset x := heq ▸ by simp
    rw [Finset.mem_sdiff] at hp hq
    exact ⟨p, q, hp.1, hq.1, hpq, fun h => hp.2 ((G.mem_neighborFinset x p).mpr h), fun h => hq.2 ((G.mem_neighborFinset x q).mpr h)⟩
  -- Split r = 0 vs r = 1!
  let MA := (missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ A ∧ b ∈ A), fun _ _ => by simp [and_comm]⟩ e)
  have hMA_le1' : MA.card ≤ 1 := hMA_le1
  by_cases hMA0 : MA.card = 0
  · -- r = 0: pick any two distinct x4, y ∈ X!
    rcases card_finset_eq_four hX4 with ⟨x4, y, _, _, hxy, _, _, _, _, _, hXeq⟩
    have hx4 : x4 ∈ X := hXeq ▸ by simp
    have hy : y ∈ X := hXeq ▸ by simp
    rcases hex_M x4 hx4 with ⟨a5, a6, ha5, ha6, ha56, h45, h46⟩
    rcases hex_M y hy with ⟨p, q, hp, hq, hpq, hyp, hyq⟩
    -- Case split on how {p, q} meets {a5, a6}!
    by_cases hp56 : p = a5 ∨ p = a6 <;> by_cases hq56 : q = a5 ∨ q = a6
    · -- {p, q} = {a5, a6}!
      rcases enum5_first2 hA5 ha5 ha6 ha56 with ⟨a7, a8, a9, hAe, h57, h58, h59, h67, h68, h69, h78, h79, h89⟩
      have hy56 : ¬ G.Adj y a5 ∧ ¬ G.Adj y a6 := by rcases hp56 with rfl | rfl <;> rcases hq56 with rfl | rfl <;> first | exact absurd rfl hpq | exact ⟨hyp, hyq⟩ | exact ⟨hyq, hyp⟩
      exact hkill_4targets x4 y a5 a6 a7 a8 a9 hx4 hy hxy hAe ha56 h57 h58 h59 h67 h68 h69 h78 h79 h89 h45 h46 (Or.inl hy56) (Or.inl hMA0)
    · -- p ∈ {a5, a6}, q ∉ {a5, a6}! Put p -> 5, other -> 6, q -> 7!
      push Not at hq56
      rcases hp56 with rfl | rfl
      · rcases enum5_first3 hA5 ha5 ha6 hq ha56 hq56.1.symm hq56.2.symm with ⟨a8, a9, hAe, h58, h59, h68, h69, h78, h79, h89⟩
        exact hkill_4targets x4 y p a6 q a8 a9 hx4 hy hxy hAe ha56 hq56.1.symm h58 h59 hq56.2.symm h68 h69 h78 h79 h89 h45 h46 (Or.inr (Or.inl ⟨hyp, hyq⟩)) (Or.inl hMA0)
      · rcases enum5_first3 hA5 ha6 ha5 hq ha56.symm hq56.2.symm hq56.1.symm with ⟨a8, a9, hAe, h58, h59, h68, h69, h78, h79, h89⟩
        exact hkill_4targets x4 y p a5 q a8 a9 hx4 hy hxy hAe ha56.symm hq56.2.symm h58 h59 hq56.1.symm h68 h69 h78 h79 h89 h46 h45 (Or.inr (Or.inl ⟨hyp, hyq⟩)) (Or.inl hMA0)
    · -- q ∈ {a5, a6}, p ∉ {a5, a6}! Put q -> 5, other -> 6, p -> 7!
      push Not at hp56
      rcases hq56 with rfl | rfl
      · rcases enum5_first3 hA5 ha5 ha6 hp ha56 hp56.1.symm hp56.2.symm with ⟨a8, a9, hAe, h58, h59, h68, h69, h78, h79, h89⟩
        exact hkill_4targets x4 y q a6 p a8 a9 hx4 hy hxy hAe ha56 hp56.1.symm h58 h59 hp56.2.symm h68 h69 h78 h79 h89 h45 h46 (Or.inr (Or.inl ⟨hyq, hyp⟩)) (Or.inl hMA0)
      · rcases enum5_first3 hA5 ha6 ha5 hp ha56.symm hp56.2.symm hp56.1.symm with ⟨a8, a9, hAe, h58, h59, h68, h69, h78, h79, h89⟩
        exact hkill_4targets x4 y q a5 p a8 a9 hx4 hy hxy hAe ha56.symm hp56.2.symm h58 h59 hp56.1.symm h68 h69 h78 h79 h89 h46 h45 (Or.inr (Or.inl ⟨hyq, hyp⟩)) (Or.inl hMA0)
    · -- {p, q} disjoint from {a5, a6}! Put p -> 7, q -> 8!
      push Not at hp56 hq56
      rcases enum5_first4 hA5 ha5 ha6 hp hq ha56 hp56.1.symm hq56.1.symm hp56.2.symm hq56.2.symm hpq with ⟨a9, hAe, h59, h69, h79, h89⟩
      exact hkill_4targets x4 y a5 a6 p q a9 hx4 hy hxy hAe ha56 hp56.1.symm hq56.1.symm h59 hp56.2.symm hq56.2.symm h69 hpq h79 h89 h45 h46 (Or.inr (Or.inr (Or.inl ⟨hyp, hyq⟩))) (Or.inl hMA0)
  -- Now r = 1! Extract rEdge = s(ra, rb) ∈ MA!
  have hMA1 : MA.card = 1 := by omega
  rcases Finset.card_eq_one.mp hMA1 with ⟨re, hMAeq⟩
  have hre_m : re ∈ MA := hMAeq ▸ by simp
  induction re using Sym2.ind with
  | _ ra rb =>
    rw [Finset.mem_filter, mem_missingEdges] at hre_m; simp only [Sym2.lift_mk, decide_eq_true_eq] at hre_m
    rcases hre_m with ⟨⟨hrab, hnrab⟩, ⟨hraA, hrbA⟩⟩
    -- By hnotA, at most ONE vertex in X misses both ra and rb! So >= 3 vertices in X do NOT miss {ra, rb}!
    let Xgood := X.filter (fun x => decide (G.Adj x ra ∨ G.Adj x rb))
    have hXgood_ge3 : 3 ≤ Xgood.card := by
      have hbad_le1 : (X \ Xgood).card ≤ 1 := by
        by_contra hgt
        rcases Finset.one_lt_card.mp (by omega : 1 < (X \ Xgood).card) with ⟨x, hx, y, hy, hxy⟩
        rw [Finset.mem_sdiff, Finset.mem_filter, not_and, decide_eq_true_eq, not_or] at hx hy
        exact hnotA ra rb hraA hrbA hrab hnrab ⟨x, y, hx.1, hy.1, hxy, (hx.2 hx.1).1, (hx.2 hx.1).2, (hy.2 hy.1).1, (hy.2 hy.1).2⟩
      have hsd : (X \ Xgood).card = X.card - Xgood.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ X)
      have hle : Xgood.card ≤ X.card := Finset.card_le_card (Finset.filter_subset _ X)
      omega
    -- Case 1: exists x4 ∈ Xgood whose M(x4) is disjoint from {ra, rb}!
    by_cases hdisj_ex : ∃ x4 ∈ Xgood, G.Adj x4 ra ∧ G.Adj x4 rb
    · rcases hdisj_ex with ⟨x4, hx4g, h4ra, h4rb⟩
      have hx4 : x4 ∈ X := (Finset.mem_filter.mp hx4g).1
      -- Pick another y ∈ Xgood \ {x4}!
      rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx4g]; omega : 0 < (Xgood.erase x4).card) with ⟨y, hy_e⟩
      rw [Finset.mem_erase] at hy_e
      have hxy : x4 ≠ y := hy_e.1.symm
      have hy : y ∈ X := (Finset.mem_filter.mp hy_e.2).1
      have hy_good : G.Adj y ra ∨ G.Adj y rb := of_decide_eq_true (Finset.mem_filter.mp hy_e.2).2
      rcases hex_M x4 hx4 with ⟨a5, a6, ha5, ha6, ha56, h45, h46⟩
      have h5_ne_r : a5 ≠ ra ∧ a5 ≠ rb := ⟨fun h => h45 (h ▸ h4ra), fun h => h45 (h ▸ h4rb)⟩
      have h6_ne_r : a6 ≠ ra ∧ a6 ≠ rb := ⟨fun h => h46 (h ▸ h4ra), fun h => h46 (h ▸ h4rb)⟩
      rcases enum5_first4 hA5 ha5 ha6 hraA hrbA ha56 h5_ne_r.1 h5_ne_r.2 h6_ne_r.1 h6_ne_r.2 hrab with ⟨a7, hAe0, h57, h67, hr7a, hr7b⟩
      have hAe_perm : ∀ u5 u6 u8 u9 : Fin 10, ({u5, u6} : Finset (Fin 10)) = {a5, a6} → ({u8, u9} : Finset (Fin 10)) = {ra, rb} →
          ({u5, u6, a7, u8, u9} : Finset (Fin 10)) = A := by
        intro u5 u6 u8 u9 h1 h2; rw [← hAe0]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        have h1' : z = u5 ∨ z = u6 ↔ z = a5 ∨ z = a6 := by simpa using congrArg (fun S => z ∈ S) h1
        have h2' : z = u8 ∨ z = u9 ↔ z = ra ∨ z = rb := by simpa using congrArg (fun S => z ∈ S) h2
        grind
      rcases hex_M y hy with ⟨p, q, hp, hq, hpq, hyp, hyq⟩
      have hp_m : p ∈ ({a5, a6, ra, rb, a7} : Finset (Fin 10)) := hAe0.symm ▸ hp
      have hq_m : q ∈ ({a5, a6, ra, rb, a7} : Finset (Fin 10)) := hAe0.symm ▸ hq
      -- Helper: given u5, u6 swapping a5,a6 and u8,u9 swapping ra,rb, apply hkill_4targets!
      have hrun : ∀ (u5 u6 u8 u9 : Fin 10), ((u5 = a5 ∧ u6 = a6) ∨ (u5 = a6 ∧ u6 = a5)) →
          ((u8 = ra ∧ u9 = rb) ∨ (u8 = rb ∧ u9 = ra)) →
          ((¬ G.Adj y u5 ∧ ¬ G.Adj y u6) ∨ (¬ G.Adj y u5 ∧ ¬ G.Adj y a7) ∨ (¬ G.Adj y a7 ∧ ¬ G.Adj y u8) ∨ (¬ G.Adj y u6 ∧ ¬ G.Adj y u8)) →
          False := by
        intro u5 u6 u8 u9 h56s h89s ht
        have h56eq : ({u5, u6} : Finset (Fin 10)) = {a5, a6} := by rcases h56s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact Finset.pair_comm _ _
        have h89eq : ({u8, u9} : Finset (Fin 10)) = {ra, rb} := by rcases h89s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact Finset.pair_comm _ _
        have h4u5 : ¬ G.Adj x4 u5 := by rcases h56s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h45; exact h46
        have h4u6 : ¬ G.Adj x4 u6 := by rcases h56s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h46; exact h45
        have hn89 : ¬ G.Adj u8 u9 := by rcases h89s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hnrab; exact fun h => hnrab h.symm
        exact hkill_4targets x4 y u5 u6 a7 u8 u9 hx4 hy hxy (hAe_perm u5 u6 u8 u9 h56eq h89eq)
          (by rcases h56s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ha56; exact ha56.symm)
          (by rcases h56s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h57; exact h67)
          (by rcases h56s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h89s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact h5_ne_r.1 | exact h5_ne_r.2 | exact h6_ne_r.1 | exact h6_ne_r.2)
          (by rcases h56s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h89s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact h5_ne_r.1 | exact h5_ne_r.2 | exact h6_ne_r.1 | exact h6_ne_r.2)
          (by rcases h56s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h67; exact h57)
          (by rcases h56s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h89s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact h5_ne_r.1 | exact h5_ne_r.2 | exact h6_ne_r.1 | exact h6_ne_r.2)
          (by rcases h56s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h89s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact h5_ne_r.1 | exact h5_ne_r.2 | exact h6_ne_r.1 | exact h6_ne_r.2)
          (by rcases h89s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hr7a.symm; exact hr7b.symm)
          (by rcases h89s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hr7b.symm; exact hr7a.symm)
          (by rcases h89s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hrab; exact hrab.symm)
          h4u5 h4u6 ht (Or.inr (Or.inr hn89))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp_m hq_m
      rcases hp_m with hp_m | hp_m | hp_m | hp_m | hp_m <;> (subst p; rcases hq_m with hq_m | hq_m | hq_m | hq_m | hq_m <;> subst q)
      · exact hpq rfl
      · exact hrun a5 a6 ra rb (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨hyp, hyq⟩)
      · exact hrun a6 a5 ra rb (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr (Or.inr ⟨hyp, hyq⟩)))
      · exact hrun a6 a5 rb ra (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr (Or.inr (Or.inr ⟨hyp, hyq⟩)))
      · exact hrun a5 a6 ra rb (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨hyp, hyq⟩))
      · exact hrun a5 a6 ra rb (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨hyq, hyp⟩)
      · exact hpq rfl
      · exact hrun a5 a6 ra rb (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr (Or.inr ⟨hyp, hyq⟩)))
      · exact hrun a5 a6 rb ra (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr (Or.inr (Or.inr ⟨hyp, hyq⟩)))
      · exact hrun a6 a5 ra rb (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨hyp, hyq⟩))
      · exact hrun a6 a5 ra rb (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr (Or.inr ⟨hyq, hyp⟩)))
      · exact hrun a5 a6 ra rb (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr (Or.inr ⟨hyq, hyp⟩)))
      · exact hpq rfl
      · rcases hy_good with h | h; exact hyp h; exact hyq h
      · exact hrun a5 a6 ra rb (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr (Or.inl ⟨hyq, hyp⟩)))
      · exact hrun a6 a5 rb ra (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr (Or.inr (Or.inr ⟨hyq, hyp⟩)))
      · exact hrun a5 a6 rb ra (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr (Or.inr (Or.inr ⟨hyq, hyp⟩)))
      · rcases hy_good with h | h; exact hyq h; exact hyp h
      · exact hpq rfl
      · exact hrun a5 a6 rb ra (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr (Or.inr (Or.inl ⟨hyq, hyp⟩)))
      · exact hrun a5 a6 ra rb (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨hyq, hyp⟩))
      · exact hrun a6 a5 ra rb (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨hyq, hyp⟩))
      · exact hrun a5 a6 ra rb (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr (Or.inl ⟨hyp, hyq⟩)))
      · exact hrun a5 a6 rb ra (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr (Or.inr (Or.inl ⟨hyp, hyq⟩)))
      · exact hpq rfl
    · -- Case 2: EVERY x ∈ Xgood misses EXACTLY ONE of {ra, rb} and ONE of A \ {ra, rb}!
      push Not at hdisj_ex
      rcases Finset.one_lt_card.mp (by omega : 1 < Xgood.card) with ⟨x4, hx4g, y, hyg, hxy⟩
      have hx4 : x4 ∈ X := (Finset.mem_filter.mp hx4g).1
      have hy : y ∈ X := (Finset.mem_filter.mp hyg).1
      have h4g : G.Adj x4 ra ∨ G.Adj x4 rb := of_decide_eq_true (Finset.mem_filter.mp hx4g).2
      have hyg' : G.Adj y ra ∨ G.Adj y rb := of_decide_eq_true (Finset.mem_filter.mp hyg).2
      have hsplit_one : ∀ z ∈ Xgood, ∃ c r1 r2 : Fin 10, c ∈ A ∧ c ≠ ra ∧ c ≠ rb ∧
          ((r1 = ra ∧ r2 = rb) ∨ (r1 = rb ∧ r2 = ra)) ∧ ¬ G.Adj z c ∧ ¬ G.Adj z r1 := by
        intro z hzg
        have hzX : z ∈ X := (Finset.mem_filter.mp hzg).1
        have hzg' : G.Adj z ra ∨ G.Adj z rb := of_decide_eq_true (Finset.mem_filter.mp hzg).2
        have hnot_both : ¬ (G.Adj z ra ∧ G.Adj z rb) := fun h => hdisj_ex z hzg h.1 h.2
        rcases hex_M z hzX with ⟨p, q, hp, hq, hpq, hzp, hzq⟩
        by_cases hna : ¬ G.Adj z ra
        · have hzb : G.Adj z rb := hzg'.resolve_left hna
          have hne_b : p ≠ rb ∧ q ≠ rb := ⟨fun h => hzp (h ▸ hzb), fun h => hzq (h ▸ hzb)⟩
          have hmem_ra : ra ∈ A \ G.neighborFinset z := Finset.mem_sdiff.mpr ⟨hraA, fun h => hna ((G.mem_neighborFinset z ra).mp h)⟩
          have hpeq : A \ G.neighborFinset z = {p, q} :=
            (Finset.eq_of_subset_of_card_le (by intro u hu; simp at hu; rcases hu with rfl | rfl <;> exact Finset.mem_sdiff.mpr ⟨by assumption, fun h => by first | exact hzp ((G.mem_neighborFinset z _).mp h) | exact hzq ((G.mem_neighborFinset z _).mp h)⟩) (by rw [heach2 z hzX, Finset.card_pair hpq])).symm
          rw [hpeq] at hmem_ra; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_ra
          rcases hmem_ra with rfl | rfl
          · exact ⟨q, ra, rb, hq, hpq.symm, hne_b.2, Or.inl ⟨rfl, rfl⟩, hzq, hzp⟩
          · exact ⟨p, ra, rb, hp, hpq, hne_b.1, Or.inl ⟨rfl, rfl⟩, hzp, hzq⟩
        · push Not at hna
          have hnb : ¬ G.Adj z rb := fun h => hnot_both ⟨hna, h⟩
          have hne_a : p ≠ ra ∧ q ≠ ra := ⟨fun h => hzp (h ▸ hna), fun h => hzq (h ▸ hna)⟩
          have hmem_rb : rb ∈ A \ G.neighborFinset z := Finset.mem_sdiff.mpr ⟨hrbA, fun h => hnb ((G.mem_neighborFinset z rb).mp h)⟩
          have hpeq : A \ G.neighborFinset z = {p, q} :=
            (Finset.eq_of_subset_of_card_le (by intro u hu; simp at hu; rcases hu with rfl | rfl <;> exact Finset.mem_sdiff.mpr ⟨by assumption, fun h => by first | exact hzp ((G.mem_neighborFinset z _).mp h) | exact hzq ((G.mem_neighborFinset z _).mp h)⟩) (by rw [heach2 z hzX, Finset.card_pair hpq])).symm
          rw [hpeq] at hmem_rb; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_rb
          rcases hmem_rb with rfl | rfl
          · exact ⟨q, rb, ra, hq, hne_a.2, hpq.symm, Or.inr ⟨rfl, rfl⟩, hzq, hzp⟩
          · exact ⟨p, rb, ra, hp, hne_a.1, hpq, Or.inr ⟨rfl, rfl⟩, hzp, hzq⟩
      rcases hsplit_one x4 hx4g with ⟨a5, a6, a7, ha5A, h5a, h5b, hr67, h45, h46⟩
      rcases hsplit_one y hyg with ⟨cy, ry, _, hcyA, hcya, hcyb, hry, hyc, hyr⟩
      have ha6A : a6 ∈ A := by rcases hr67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hraA; exact hrbA
      have ha7A : a7 ∈ A := by rcases hr67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hrbA; exact hraA
      have ha67 : a6 ≠ a7 := by rcases hr67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hrab; exact hrab.symm
      have ha56 : a5 ≠ a6 := by rcases hr67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h5a; exact h5b
      have ha57 : a5 ≠ a7 := by rcases hr67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h5b; exact h5a
      have hna67 : ¬ G.Adj a6 a7 := by rcases hr67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hnrab; exact fun h => hnrab h.symm
      have hry_eq : ry = a6 ∨ ry = a7 := by rcases hr67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hry with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      rcases enum5_first3 hA5 ha5A ha6A ha7A ha56 ha57 ha67 with ⟨b8, b9, hAe0, h58, h59, h68, h69, h78, h79, h89⟩
      have hcy_m : cy ∈ ({a5, a6, a7, b8, b9} : Finset (Fin 10)) := hAe0.symm ▸ hcyA
      have hcy_ne6 : cy ≠ a6 := by rcases hr67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hcya; exact hcyb
      have hcy_ne7 : cy ≠ a7 := by rcases hr67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hcyb; exact hcya
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcy_m
      rcases hcy_m with rfl | h6 | h7 | rfl | rfl
      · rcases hry_eq with rfl | rfl
        · exact hkill_4targets x4 y cy ry a7 b8 b9 hx4 hy hxy hAe0 ha56 ha57 h58 h59 ha67 h68 h69 h78 h79 h89 h45 h46 (Or.inl ⟨hyc, hyr⟩) (Or.inr (Or.inl hna67))
        · exact hkill_4targets x4 y cy a6 ry b8 b9 hx4 hy hxy hAe0 ha56 ha57 h58 h59 ha67 h68 h69 h78 h79 h89 h45 h46 (Or.inr (Or.inl ⟨hyc, hyr⟩)) (Or.inr (Or.inl hna67))
      · exact absurd h6 hcy_ne6
      · exact absurd h7 hcy_ne7
      · rcases hry_eq with rfl | rfl
        · exact hkill_4targets x4 y a5 ry a7 cy b9 hx4 hy hxy hAe0 ha56 ha57 h58 h59 ha67 h68 h69 h78 h79 h89 h45 h46 (Or.inr (Or.inr (Or.inr ⟨hyr, hyc⟩))) (Or.inr (Or.inl hna67))
        · exact hkill_4targets x4 y a5 a6 ry cy b9 hx4 hy hxy hAe0 ha56 ha57 h58 h59 ha67 h68 h69 h78 h79 h89 h45 h46 (Or.inr (Or.inr (Or.inl ⟨hyr, hyc⟩))) (Or.inr (Or.inl hna67))
      · have hAe_sw : ({a5, a6, a7, cy, b8} : Finset (Fin 10)) = A := by
          rw [← hAe0]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
        rcases hry_eq with rfl | rfl
        · exact hkill_4targets x4 y a5 ry a7 cy b8 hx4 hy hxy hAe_sw ha56 ha57 h59 h58 ha67 h69 h68 h79 h78 h89.symm h45 h46 (Or.inr (Or.inr (Or.inr ⟨hyr, hyc⟩))) (Or.inr (Or.inl hna67))
        · exact hkill_4targets x4 y a5 a6 ry cy b8 hx4 hy hxy hAe_sw ha56 ha57 h59 h58 ha67 h69 h68 h79 h78 h89.symm h45 h46 (Or.inr (Or.inr (Or.inl ⟨hyr, hyc⟩))) (Or.inr (Or.inl hna67))

-- Pure-ℕ arithmetic contradiction for Case 1 (zero Finset isDefEq overhead)!
private lemma case1_arith {k r mX mXA sav : ℕ} (hr : r ≤ 1) (hmX : mX ≤ 3) (h2m : 2 * mX + mXA ≤ 8)
    (hbal : 9 * (2 * k + 1) ≤ 4 * (41 - r - mX - mXA))
    (hcut : 2 * k + 1 ≤ 16 - r - mX)
    (hb2 : 6 * (2 * k + 1) ≤ 6 * (6 - r) + 2 * (6 - mX) + 3 * (20 - mXA))
    (hpack : 12 + sav ≤ k + r + mX + mXA)
    (hbranch : (r = 1 ∧ sav = 4) ∨
      (¬ (mX = 0 ∧ mXA = 8) ∧
       ((r = 0 ∧ (sav = 2 ∨ (sav = 1 ∧ mXA ≤ 4) ∨ (sav = 0 ∧ mXA = 0))) ∨
        (r = 1 ∧ (sav = 3 ∨ (sav = 2 ∧ mXA ≤ 5) ∨ (sav = 1 ∧ mXA = 0)))))) : False := by
  interval_cases r <;> interval_cases mX <;> omega

-- Lemma 6 for n=10, deg 5: Case I (e_X >= 3 AND ∀ x ∈ X, 6 <= G.degree x)!
private lemma no_minimal_10_deg5_case1 {k : ℕ} {G : SimpleGraph (Fin 10)} [DecidableRel G.Adj]
    (hM : MinimalHyp 10 G k) (v : Fin 10) (hdv : G.degree v = 5)
    (heX3 : 3 ≤ (G.edgeFinset.filter (fun e =>
      Sym2.lift ⟨fun a b => decide (a ∈ (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v) ∧
        b ∈ (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v)),
        fun _ _ => by simp [and_comm]⟩ e)).card)
    (hx6 : ∀ x ∈ (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v), 6 ≤ G.degree x) : False := by
  let A := G.neighborFinset v
  have hA5 : A.card = 5 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hdv]
  let X := (Finset.univ : Finset (Fin 10)) \ insert v A
  have hNv6 : (insert v A).card = 6 := by rw [Finset.card_insert_of_notMem (by simp [A]), hA5]
  have hX4 : X.card = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hNv6]
  let MA := (missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ A ∧ b ∈ A), fun _ _ => by simp [and_comm]⟩ e)
  let MX := (missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ X ∧ b ∈ X), fun _ _ => by simp [and_comm]⟩ e)
  let MXA := (missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide ((a ∈ X ∧ b ∈ A) ∨ (a ∈ A ∧ b ∈ X)), fun _ _ => by simp [or_comm, and_comm]⟩ e)
  rcases no_minimal_10_deg5_case1_bounds hM v hdv with ⟨hMA_le1, hm_sum, hbal_k, hcut_k, hb2_k⟩
  change MA.card ≤ 1 at hMA_le1
  change (missingEdges G).card = 4 + MA.card + MX.card + MXA.card at hm_sum
  change 9 * (2 * k + 1) ≤ 4 * (41 - MA.card - MX.card - MXA.card) at hbal_k
  change 2 * k + 1 ≤ 16 - MA.card - MX.card at hcut_k
  change 6 * (2 * k + 1) ≤ 6 * (6 - MA.card) + 2 * (6 - MX.card) + 3 * (20 - MXA.card) at hb2_k
  have hne_vA : ∀ a ∈ A, v ≠ a := fun a ha => G.ne_of_adj ((G.mem_neighborFinset v a).mp ha)
  have hne_vX : ∀ x ∈ X, v ≠ x := fun x hx h => (Finset.mem_sdiff.mp hx).2 (h ▸ Finset.mem_insert_self _ _)
  have hne_XA : ∀ x ∈ X, ∀ a ∈ A, x ≠ a := fun x hx a ha h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem (h ▸ ha))
  change ((missingEdges G).filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ A ∧ b ∈ A), fun _ _ => by simp [and_comm]⟩ e)).card ≤ 1 at hMA_le1
  -- Degree-missing relation on X: each x ∈ X has (A \ N(x)).card + (X.erase x \ N(x)).card <= 2!
  have hMX_le3 : MX.card ≤ 3 := by
    -- EX.card + MX.card <= 6 (actually = 6), and EX.card >= 3!
    let EX := G.edgeFinset.filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ X ∧ b ∈ X), fun _ _ => by simp [and_comm]⟩ e)
    have hdisj : Disjoint EX MX := by
      rw [Finset.disjoint_left]; intro e h1 h2; rw [Finset.mem_filter] at h1 h2
      induction e using Sym2.ind with | _ a b => exact (mem_missingEdges.mp h2.1).2 (SimpleGraph.mem_edgeFinset.mp h1.1)
    let g : Sym2 (Fin 10) → Finset (Fin 10) := Sym2.lift ⟨fun a b => {a, b}, fun _ _ => Finset.pair_comm _ _⟩
    have hsub : (EX ∪ MX).image g ⊆ X.powersetCard 2 := by
      intro s hs; rcases Finset.mem_image.mp hs with ⟨e, he, rfl⟩
      rcases Finset.mem_union.mp he with he | he <;>
        (rw [Finset.mem_filter] at he; induction e using Sym2.ind with | _ a b =>
         simp only [Sym2.lift_mk, decide_eq_true_eq, g] at he ⊢
         refine Finset.mem_powersetCard.mpr ⟨by intro z hz; simp at hz; rcases hz with rfl | rfl; exact he.2.1; exact he.2.2, Finset.card_pair ?_⟩
         first | exact G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he.1) | exact (mem_missingEdges.mp he.1).1)
    have hinj : Set.InjOn g ((EX ∪ MX : Finset (Sym2 (Fin 10))) : Set (Sym2 (Fin 10))) := by
      intro e1 _ e2 _ heq; induction e1 using Sym2.ind with | _ a b => induction e2 using Sym2.ind with | _ c d =>
      simp only [g, Sym2.lift_mk] at heq
      have ha : a ∈ ({c, d} : Finset (Fin 10)) := heq ▸ by simp
      have hb : b ∈ ({c, d} : Finset (Fin 10)) := heq ▸ by simp
      have hc : c ∈ ({a, b} : Finset (Fin 10)) := heq.symm ▸ by simp
      have hd : d ∈ ({a, b} : Finset (Fin 10)) := heq.symm ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd; rw [Sym2.eq_iff]; grind
    have hle := Finset.card_le_card hsub; have hch4 : Nat.choose 4 2 = 6 := by decide
    rw [Finset.card_image_of_injOn hinj, Finset.card_union_of_disjoint hdisj, Finset.card_powersetCard, hX4, hch4] at hle
    change 3 ≤ EX.card at heX3; omega
  have hmiss_x_le2 : ∀ x ∈ X, (MX.filter (fun e => x ∈ e)).card + (A \ G.neighborFinset x).card ≤ 2 := by
    intro x hx
    have htot : ((missingEdges G).filter (fun e => x ∈ e)).card ≤ 3 := by
      rw [card_missing_at]; have := hx6 x hx; omega
    let MxX := MX.filter (fun e => x ∈ e)
    let MxA := (A \ G.neighborFinset x).image (fun a => s(x, a))
    have hMxA_c : MxA.card = (A \ G.neighborFinset x).card := by
      apply Finset.card_image_of_injOn; intro a _ b _ h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h1, h2⟩; exact h; exact h2.trans h1
    have hdisj : Disjoint MxX MxA := by
      rw [Finset.disjoint_left]; intro e h1 h2; rcases Finset.mem_image.mp h2 with ⟨a, ha, rfl⟩
      rw [Finset.mem_filter, Finset.mem_filter] at h1; simp only [Sym2.lift_mk, decide_eq_true_eq] at h1
      exact (Finset.mem_sdiff.mp h1.1.2.2).2 (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp ha).1)
    have hnotv : s(v, x) ∉ MxX ∪ MxA := by
      intro h; rcases Finset.mem_union.mp h with h | h
      · rw [Finset.mem_filter, Finset.mem_filter] at h; simp only [Sym2.lift_mk, decide_eq_true_eq] at h
        exact (Finset.mem_sdiff.mp h.1.2.1).2 (Finset.mem_insert_self _ _)
      · rcases Finset.mem_image.mp h with ⟨a, ha, heq⟩; rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact hne_vX x hx h1.symm
        · exact hne_vA a (Finset.mem_sdiff.mp ha).1 h2.symm
    have hsub : insert s(v, x) (MxX ∪ MxA) ⊆ (missingEdges G).filter (fun e => x ∈ e) := by
      intro e he; rw [Finset.mem_insert] at he; rcases he with rfl | he
      · exact Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨hne_vX x hx, fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset v x).mpr h))⟩, by simp⟩
      · rcases Finset.mem_union.mp he with h | h
        · rw [Finset.mem_filter, Finset.mem_filter] at h; exact Finset.mem_filter.mpr ⟨h.1.1, h.2⟩
        · rcases Finset.mem_image.mp h with ⟨a, ha, rfl⟩; rw [Finset.mem_sdiff] at ha
          exact Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨hne_XA x hx a ha.1, fun hadj => ha.2 ((G.mem_neighborFinset x a).mpr hadj)⟩, by simp⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnotv, Finset.card_union_of_disjoint hdisj, hMxA_c] at hle
    change MxX.card + (A \ G.neighborFinset x).card ≤ 2; omega
  have hsum_A : ∑ x ∈ X, (A \ G.neighborFinset x).card = MXA.card := by
    have heq : ∀ x ∈ X, (A \ G.neighborFinset x).card = (MXA.filter (fun e => x ∈ e)).card := by
      intro x hx
      have him : (A \ G.neighborFinset x).image (fun a => s(x, a)) = MXA.filter (fun e => x ∈ e) := by
        ext e; induction e using Sym2.ind with
        | _ a b =>
          constructor
          · intro h; rcases Finset.mem_image.mp h with ⟨u, hu, hsu⟩; rw [← hsu]; rw [Finset.mem_sdiff] at hu
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨hne_XA x hx u hu.1, fun hadj => hu.2 ((G.mem_neighborFinset x u).mpr hadj)⟩,
              by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact Or.inl ⟨hx, hu.1⟩⟩, by simp⟩
          · intro h; rw [Finset.mem_filter, Finset.mem_filter, mem_missingEdges, Sym2.mem_iff] at h
            simp only [Sym2.lift_mk, decide_eq_true_eq] at h
            rcases h.2 with rfl | rfl
            · have hbA : b ∈ A := by rcases h.1.2 with ⟨_, hb⟩ | ⟨ha, _⟩; exact hb; exact absurd (Finset.mem_insert_of_mem ha) (Finset.mem_sdiff.mp hx).2
              exact Finset.mem_image.mpr ⟨b, Finset.mem_sdiff.mpr ⟨hbA, fun hadj => h.1.1.2 ((G.mem_neighborFinset x b).mp hadj)⟩, rfl⟩
            · have haA : a ∈ A := by rcases h.1.2 with ⟨_, hb⟩ | ⟨ha, _⟩; exact absurd (Finset.mem_insert_of_mem hb) (Finset.mem_sdiff.mp hx).2; exact ha
              exact Finset.mem_image.mpr ⟨a, Finset.mem_sdiff.mpr ⟨haA, fun hadj => h.1.1.2 ((G.mem_neighborFinset x a).mp hadj).symm⟩, Sym2.eq_swap⟩
      have hinj : Set.InjOn (fun a => s(x, a)) ((A \ G.neighborFinset x : Finset (Fin 10)) : Set (Fin 10)) := by
        intro u _ w _ h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h1, h2⟩; exact h; exact h2.trans h1
      rw [← him, Finset.card_image_of_injOn hinj]
    rw [Finset.sum_congr rfl heq]; simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    have h1 : ∀ e ∈ MXA, ∑ x ∈ X, (if x ∈ e then 1 else 0) = 1 := by
      intro e he; induction e using Sym2.ind with | _ a b =>
      rw [Finset.mem_filter] at he; simp only [Sym2.lift_mk, decide_eq_true_eq] at he
      rw [← Finset.card_filter]
      rcases he.2 with ⟨haX, hbA⟩ | ⟨haA, hbX⟩
      · have hfeq : X.filter (fun x => x ∈ s(a, b)) = {a} := by
          ext z; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
          exact ⟨fun ⟨hz, h⟩ => by rcases h with rfl | rfl; rfl; exact absurd (Finset.mem_insert_of_mem hbA) (Finset.mem_sdiff.mp hz).2, fun h => ⟨h ▸ haX, Or.inl h⟩⟩
        rw [hfeq, Finset.card_singleton]
      · have hfeq : X.filter (fun x => x ∈ s(a, b)) = {b} := by
          ext z; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
          exact ⟨fun ⟨hz, h⟩ => by rcases h with rfl | rfl; exact absurd (Finset.mem_insert_of_mem haA) (Finset.mem_sdiff.mp hz).2; rfl, fun h => ⟨h ▸ hbX, Or.inr h⟩⟩
        rw [hfeq, Finset.card_singleton]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hsum_X : ∑ x ∈ X, (MX.filter (fun e => x ∈ e)).card = 2 * MX.card := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    have h2 : ∀ e ∈ MX, ∑ x ∈ X, (if x ∈ e then 1 else 0) = 2 := by
      intro e he; induction e using Sym2.ind with | _ a b =>
      rw [Finset.mem_filter, mem_missingEdges] at he; simp only [Sym2.lift_mk, decide_eq_true_eq] at he
      rw [← Finset.card_filter]
      have hfeq : X.filter (fun x => x ∈ s(a, b)) = {a, b} := by
        ext z; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl; exact he.2.1; exact he.2.2, h⟩⟩
      rw [hfeq, Finset.card_pair he.1.1]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have h2m_le8 : 2 * MX.card + MXA.card ≤ 8 := by
    have h := Finset.sum_le_sum hmiss_x_le2
    rw [Finset.sum_add_distrib, hsum_X, hsum_A, Finset.sum_const, hX4] at h; omega
  -- Case A: r = 1 AND two distinct x3, x4 ∈ X BOTH miss rEdge = s(ra, rb)! Kill by P12_no356 (saves 5 edges => 16 <= k + 1 + m_X + m_XA)!
  by_cases hCaseA : ∃ a b : Fin 10, a ∈ A ∧ b ∈ A ∧ a ≠ b ∧ ¬ G.Adj a b ∧
      ∃ x3 x4 : Fin 10, x3 ∈ X ∧ x4 ∈ X ∧ x3 ≠ x4 ∧ ¬ G.Adj x3 a ∧ ¬ G.Adj x3 b ∧ ¬ G.Adj x4 a ∧ ¬ G.Adj x4 b
  · rcases hCaseA with ⟨a5, a6, ha5, ha6, ha56, hna56, x3, x4, hx3, hx4, hx34, h35, h36, h45, h46⟩
    rcases enum4_last2 hX4 hx3 hx4 hx34 with ⟨x1, x2, hXe, hx12, hx13, hx14, hx23, hx24⟩
    rcases enum5_first2 hA5 ha5 ha6 ha56 with ⟨a7, a8, a9, hAe, h57, h58, h59, h67, h68, h69, h78, h79, h89⟩
    rcases mk_perm_vXA hXe hAe hx12 hx13 hx14 hx23 hx24 hx34 ha56 h57 h58 h59 h67 h68 h69 h78 h79 h89 with
      ⟨σ, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9⟩
    have hσX : ∀ x ∈ (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v),
        σ.symm x = 1 ∨ σ.symm x = 2 ∨ σ.symm x = 3 ∨ σ.symm x = 4 := by
      intro x hx; change x ∈ X at hx; rw [← hXe] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl (by rw [← hs1, Equiv.symm_apply_apply])
      · exact Or.inr (Or.inl (by rw [← hs2, Equiv.symm_apply_apply]))
      · exact Or.inr (Or.inr (Or.inl (by rw [← hs3, Equiv.symm_apply_apply])))
      · exact Or.inr (Or.inr (Or.inr (by rw [← hs4, Equiv.symm_apply_apply])))
    let S5 : Finset (Sym2 (Fin 10)) := {s(a5, a6), s(x4, a5), s(x4, a6), s(x3, a5), s(x3, a6)}
    have hS5_c : S5.card = 5 := by
      have h45n := hne_XA x4 hx4 a5 ha5; have h46n := hne_XA x4 hx4 a6 ha6
      have h35n := hne_XA x3 hx3 a5 ha5; have h36n := hne_XA x3 hx3 a6 ha6
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, not_or]; grind),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, not_or]; grind),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, not_or]; grind),
        Finset.card_pair (by intro h; rw [Sym2.eq_iff] at h; grind)]
    have hp := no_minimal_10_deg5_case1_pack hM v P12_no356 valid_P12_no356 U12_no356 unused_U12_no356
      (by decide) (by decide) (by decide) (by decide)
      σ hs0 hX4 hσX hm_sum S5
      (by intro e he; simp only [S5, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl | rfl
          · exact mem_missingEdges.mpr ⟨ha56, hna56⟩
          · exact mem_missingEdges.mpr ⟨hne_XA x4 hx4 a5 ha5, h45⟩
          · exact mem_missingEdges.mpr ⟨hne_XA x4 hx4 a6 ha6, h46⟩
          · exact mem_missingEdges.mpr ⟨hne_XA x3 hx3 a5 ha5, h35⟩
          · exact mem_missingEdges.mpr ⟨hne_XA x3 hx3 a6 ha6, h36⟩)
      (by intro e he; simp only [S5, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl | rfl
          · rw [Sym2.mem_iff, not_or]; exact ⟨hne_vA a5 ha5, hne_vA a6 ha6⟩
          · rw [Sym2.mem_iff, not_or]; exact ⟨hne_vX x4 hx4, hne_vA a5 ha5⟩
          · rw [Sym2.mem_iff, not_or]; exact ⟨hne_vX x4 hx4, hne_vA a6 ha6⟩
          · rw [Sym2.mem_iff, not_or]; exact ⟨hne_vX x3 hx3, hne_vA a5 ha5⟩
          · rw [Sym2.mem_iff, not_or]; exact ⟨hne_vX x3 hx3, hne_vA a6 ha6⟩)
      (by intro e he; simp only [S5, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl | rfl
          · rw [← hs5, ← hs6]; simp only [Sym2.map_mk, Equiv.symm_apply_apply]; decide
          · rw [← hs4, ← hs5]; simp only [Sym2.map_mk, Equiv.symm_apply_apply]; decide
          · rw [← hs4, ← hs6]; simp only [Sym2.map_mk, Equiv.symm_apply_apply]; decide
          · rw [← hs3, ← hs5]; simp only [Sym2.map_mk, Equiv.symm_apply_apply]; decide
          · rw [← hs3, ← hs6]; simp only [Sym2.map_mk, Equiv.symm_apply_apply]; decide)
    have hMA1 : MA.card = 1 := by
      have hm : s(a5, a6) ∈ MA := Finset.mem_filter.mpr ⟨mem_missingEdges.mpr ⟨ha56, hna56⟩, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact ⟨ha5, ha6⟩⟩
      have hpos : 0 < MA.card := Finset.card_pos.mpr ⟨_, hm⟩
      exact le_antisymm hMA_le1 hpos
    have hlen11 : P12_no356.length = 11 := by decide
    have hp' : 12 + 4 ≤ k + MA.card + MX.card + MXA.card := by
      rw [hlen11, hS5_c] at hp; exact hp
    exact case1_arith hMA_le1 hMX_le3 h2m_le8 hbal_k hcut_k hb2_k hp' (Or.inl ⟨hMA1, rfl⟩)
  -- Case B: m_X = 0 AND m_XA = 8!
  by_cases hCaseB : MX.card = 0 ∧ MXA.card = 8
  · have heach2 : ∀ x ∈ X, (A \ G.neighborFinset x).card = 2 := by
      intro x hx; by_contra hne
      have hle2 := hmiss_x_le2 x hx
      have hlt : (A \ G.neighborFinset x).card ≤ 1 := by omega
      have hrest : ∑ y ∈ X.erase x, (A \ G.neighborFinset y).card ≤ 6 := by
        calc _ ≤ ∑ _y ∈ X.erase x, 2 := Finset.sum_le_sum (fun y hy => by have := hmiss_x_le2 y (Finset.mem_of_mem_erase hy); omega)
          _ = 6 := by rw [Finset.sum_const, Finset.card_erase_of_mem hx, hX4]; decide
      have := Finset.add_sum_erase X (fun y => (A \ G.neighborFinset y).card) hx
      omega
    have hk6 : k ≤ 6 := by
      have : 9 * (2 * k + 1) ≤ 4 * (41 - MA.card - 0 - 8) := by rw [← hCaseB.1, ← hCaseB.2]; exact hbal_k
      omega
    exact no_minimal_10_deg5_case1_m8 hM v hdv hk6 hm_sum hMA_le1 hCaseB.1 hCaseB.2 heach2
      (fun a b ha hb hab hnab hex => hCaseA ⟨a, b, ha, hb, hab, hnab, hex⟩)
  -- Case C: single P12 placement kills EVERYTHING else!
  have hP12_save : ∀ (x4 a5 a6 a7 a8 a9 : Fin 10), x4 ∈ X → ({a5, a6, a7, a8, a9} : Finset (Fin 10)) = A →
      a5 ≠ a6 → a5 ≠ a7 → a5 ≠ a8 → a5 ≠ a9 → a6 ≠ a7 → a6 ≠ a8 → a6 ≠ a9 → a7 ≠ a8 → a7 ≠ a9 → a8 ≠ a9 →
      ∀ (Saved : Finset (Sym2 (Fin 10))), Saved ⊆ missingEdges G → (∀ e ∈ Saved, v ∉ e) →
      (∀ e ∈ Saved, e = s(x4, a5) ∨ e = s(x4, a6) ∨ e = s(a6, a7) ∨ e = s(a8, a9)) →
      12 + Saved.card ≤ k + MA.card + MX.card + MXA.card := by
    intro x4 a5 a6 a7 a8 a9 hx4 hAe ha56 ha57 ha58 ha59 ha67 ha68 ha69 ha78 ha79 ha89 Saved hSsub hSnv hSform
    rcases Finset.card_eq_three.mp (by rw [Finset.card_erase_of_mem hx4, hX4] : (X.erase x4).card = 3) with ⟨x1, x2, x3, hx12, hx13, hx23, heq⟩
    have hm1 : x1 ∈ X.erase x4 := heq ▸ by simp
    have hm2 : x2 ∈ X.erase x4 := heq ▸ by simp
    have hm3 : x3 ∈ X.erase x4 := heq ▸ by simp
    rw [Finset.mem_erase] at hm1 hm2 hm3
    have hXe : ({x1, x2, x3, x4} : Finset (Fin 10)) = X := by
      ext z; constructor
      · intro hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl; exact hm1.2; exact hm2.2; exact hm3.2; exact hx4
      · intro hz; by_cases h4 : z = x4; simp [h4]
        have : z ∈ X.erase x4 := Finset.mem_erase.mpr ⟨h4, hz⟩; rw [heq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; grind
    rcases mk_perm_vXA hXe hAe hx12 hx13 hm1.1 hx23 hm2.1 hm3.1 ha56 ha57 ha58 ha59 ha67 ha68 ha69 ha78 ha79 ha89 with
      ⟨σ, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9⟩
    have hσX : ∀ x ∈ (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v),
        σ.symm x = 1 ∨ σ.symm x = 2 ∨ σ.symm x = 3 ∨ σ.symm x = 4 := by
      intro x hx; change x ∈ X at hx; rw [← hXe] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl (by rw [← hs1, Equiv.symm_apply_apply])
      · exact Or.inr (Or.inl (by rw [← hs2, Equiv.symm_apply_apply]))
      · exact Or.inr (Or.inr (Or.inl (by rw [← hs3, Equiv.symm_apply_apply])))
      · exact Or.inr (Or.inr (Or.inr (by rw [← hs4, Equiv.symm_apply_apply])))
    have hp := no_minimal_10_deg5_case1_pack hM v P12 valid_P12 U12 unused_U12
      (by decide) (by decide) (by decide) (by decide)
      σ hs0 hX4 hσX hm_sum Saved hSsub hSnv
      (fun e he => by
        rcases hSform e he with rfl | rfl | rfl | rfl
        · rw [← hs4, ← hs5]; simp only [Sym2.map_mk, Equiv.symm_apply_apply]; decide
        · rw [← hs4, ← hs6]; simp only [Sym2.map_mk, Equiv.symm_apply_apply]; decide
        · rw [← hs6, ← hs7]; simp only [Sym2.map_mk, Equiv.symm_apply_apply]; decide
        · rw [← hs8, ← hs9]; simp only [Sym2.map_mk, Equiv.symm_apply_apply]; decide)
    have hlen12 : P12.length = 12 := by decide
    rw [hlen12] at hp; exact hp
  -- Pick x4 ∈ X maximizing (A \ G.neighborFinset x).card!
  have hex_max : ∃ x4 ∈ X, ∀ x ∈ X, (A \ G.neighborFinset x).card ≤ (A \ G.neighborFinset x4).card := by
    have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
    rcases Finset.exists_max_image X (fun x => (A \ G.neighborFinset x).card) hXne with ⟨x4, hx4, hmax⟩
    exact ⟨x4, hx4, hmax⟩
  rcases hex_max with ⟨x4, hx4, hx4_max⟩
  have h4d4 : MXA.card ≤ 4 * (A \ G.neighborFinset x4).card := by
    rw [← hsum_A]
    calc _ ≤ ∑ _x ∈ X, (A \ G.neighborFinset x4).card := Finset.sum_le_sum hx4_max
      _ = 4 * (A \ G.neighborFinset x4).card := by rw [Finset.sum_const, hX4, smul_eq_mul]
  by_cases hMA0 : MA.card = 0
  · -- Case C (r = 0): save d4 = (A \ G.neighborFinset x4).card edges in U12!
    have hd4_le2 : (A \ G.neighborFinset x4).card ≤ 2 := by have := hmiss_x_le2 x4 hx4; omega
    by_cases hd2 : (A \ G.neighborFinset x4).card = 2
    · rcases Finset.card_eq_two.mp hd2 with ⟨a5, a6, ha56, heq⟩
      have hm5 : a5 ∈ A \ G.neighborFinset x4 := heq ▸ by simp
      have hm6 : a6 ∈ A \ G.neighborFinset x4 := heq ▸ by simp
      rw [Finset.mem_sdiff] at hm5 hm6
      rcases enum5_first2 hA5 hm5.1 hm6.1 ha56 with ⟨a7, a8, a9, hAe, h57, h58, h59, h67, h68, h69, h78, h79, h89⟩
      have hp := hP12_save x4 a5 a6 a7 a8 a9 hx4 hAe ha56 h57 h58 h59 h67 h68 h69 h78 h79 h89 {s(x4, a5), s(x4, a6)}
        (by intro e he; simp at he; rcases he with rfl | rfl; exact mem_missingEdges.mpr ⟨hne_XA x4 hx4 a5 hm5.1, fun h => hm5.2 ((G.mem_neighborFinset x4 a5).mpr h)⟩; exact mem_missingEdges.mpr ⟨hne_XA x4 hx4 a6 hm6.1, fun h => hm6.2 ((G.mem_neighborFinset x4 a6).mpr h)⟩)
        (by intro e he; simp at he; rcases he with rfl | rfl; rw [Sym2.mem_iff, not_or]; exact ⟨hne_vX x4 hx4, hne_vA a5 hm5.1⟩; rw [Sym2.mem_iff, not_or]; exact ⟨hne_vX x4 hx4, hne_vA a6 hm6.1⟩)
        (by intro e he; simp at he; rcases he with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
      rw [Finset.card_pair (by intro h; rw [Sym2.eq_iff] at h; have := hne_XA x4 hx4 a5 hm5.1; have := hne_XA x4 hx4 a6 hm6.1; grind)] at hp
      exact case1_arith hMA_le1 hMX_le3 h2m_le8 hbal_k hcut_k hb2_k hp (Or.inr ⟨hCaseB, Or.inl ⟨hMA0, Or.inl rfl⟩⟩)
    · by_cases hd1 : (A \ G.neighborFinset x4).card = 1
      · rcases Finset.card_eq_one.mp hd1 with ⟨a5, heq⟩
        have hm5 : a5 ∈ A \ G.neighborFinset x4 := heq ▸ by simp
        rw [Finset.mem_sdiff] at hm5
        rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hm5.1, hA5]; omega : 0 < (A.erase a5).card) with ⟨a6, hm6⟩
        rw [Finset.mem_erase] at hm6
        rcases enum5_first2 hA5 hm5.1 hm6.2 hm6.1.symm with ⟨a7, a8, a9, hAe, h57, h58, h59, h67, h68, h69, h78, h79, h89⟩
        have hp := hP12_save x4 a5 a6 a7 a8 a9 hx4 hAe hm6.1.symm h57 h58 h59 h67 h68 h69 h78 h79 h89 {s(x4, a5)}
          (by intro e he; simp at he; subst he; exact mem_missingEdges.mpr ⟨hne_XA x4 hx4 a5 hm5.1, fun h => hm5.2 ((G.mem_neighborFinset x4 a5).mpr h)⟩)
          (by intro e he; simp at he; subst he; rw [Sym2.mem_iff, not_or]; exact ⟨hne_vX x4 hx4, hne_vA a5 hm5.1⟩)
          (by intro e he; simp at he; exact Or.inl he)
        rw [Finset.card_singleton] at hp
        exact case1_arith hMA_le1 hMX_le3 h2m_le8 hbal_k hcut_k hb2_k hp (Or.inr ⟨hCaseB, Or.inl ⟨hMA0, Or.inr (Or.inl ⟨rfl, by rw [hd1] at h4d4; exact h4d4⟩)⟩⟩)
      · -- d4 = 0 => MXA.card = 0!
        have hd0 : (A \ G.neighborFinset x4).card = 0 := by omega
        rcases card_finset_eq_five hA5 with ⟨a5, a6, a7, a8, a9, ha56, h57, h58, h59, h67, h68, h69, h78, h79, h89, hAe⟩
        have hp := hP12_save x4 a5 a6 a7 a8 a9 hx4 hAe.symm ha56 h57 h58 h59 h67 h68 h69 h78 h79 h89 ∅ (by simp) (by simp) (by simp)
        rw [Finset.card_empty] at hp
        exact case1_arith hMA_le1 hMX_le3 h2m_le8 hbal_k hcut_k hb2_k hp (Or.inr ⟨hCaseB, Or.inl ⟨hMA0, Or.inr (Or.inr ⟨rfl, by rw [hd0] at h4d4; exact Nat.eq_zero_of_le_zero h4d4⟩)⟩⟩)
  -- Case C (r = 1): extract rEdge = s(ra, rb) ∈ MA!
  have hMA1 : MA.card = 1 := le_antisymm hMA_le1 (Nat.pos_of_ne_zero hMA0)
  rcases Finset.card_eq_one.mp hMA1 with ⟨re, hMAeq⟩
  have hre_m : re ∈ MA := hMAeq ▸ by simp
  induction re using Sym2.ind with
  | _ ra rb =>
    rw [Finset.mem_filter, mem_missingEdges] at hre_m; simp only [Sym2.lift_mk, decide_eq_true_eq] at hre_m
    rcases hre_m with ⟨⟨hrab, hnrab⟩, ⟨hraA, hrbA⟩⟩
    -- Subcase C1: exists y ∈ X with (A \ N(y)).card = 2 AND (G.Adj y ra ∨ G.Adj y rb) => saves 3!
    by_cases hC1 : ∃ y ∈ X, (A \ G.neighborFinset y).card = 2 ∧ (G.Adj y ra ∨ G.Adj y rb)
    · rcases hC1 with ⟨y, hy, hy2, hygood⟩
      rcases Finset.card_eq_two.mp hy2 with ⟨p, q, hpq, heq⟩
      have hmp : p ∈ A \ G.neighborFinset y := heq ▸ by simp
      have hmq : q ∈ A \ G.neighborFinset y := heq ▸ by simp
      rw [Finset.mem_sdiff] at hmp hmq
      have hyp : ¬ G.Adj y p := fun h => hmp.2 ((G.mem_neighborFinset y p).mpr h)
      have hyq : ¬ G.Adj y q := fun h => hmq.2 ((G.mem_neighborFinset y q).mpr h)
      have hkill3 : ∀ (a5 a6 a7 a8 a9 : Fin 10), ({a5, a6, a7, a8, a9} : Finset (Fin 10)) = A →
          a5 ≠ a6 → a5 ≠ a7 → a5 ≠ a8 → a5 ≠ a9 → a6 ≠ a7 → a6 ≠ a8 → a6 ≠ a9 → a7 ≠ a8 → a7 ≠ a9 → a8 ≠ a9 →
          ¬ G.Adj y a5 → ¬ G.Adj y a6 → (s(ra, rb) = s(a6, a7) ∨ s(ra, rb) = s(a8, a9)) → False := by
        intro a5 a6 a7 a8 a9 hAe ha56 h57 h58 h59 h67 h68 h69 h78 h79 h89 hy5 hy6 hreq
        have hmA : ∀ a ∈ ({a5, a6, a7, a8, a9} : Finset (Fin 10)), a ∈ A := fun a ha => hAe ▸ ha
        have hp := hP12_save y a5 a6 a7 a8 a9 hy hAe ha56 h57 h58 h59 h67 h68 h69 h78 h79 h89 {s(ra, rb), s(y, a5), s(y, a6)}
          (by intro e he; simp at he; rcases he with rfl | rfl | rfl; exact mem_missingEdges.mpr ⟨hrab, hnrab⟩; exact mem_missingEdges.mpr ⟨hne_XA y hy a5 (hmA a5 (by simp)), hy5⟩; exact mem_missingEdges.mpr ⟨hne_XA y hy a6 (hmA a6 (by simp)), hy6⟩)
          (by intro e he; simp at he; rcases he with rfl | rfl | rfl; rw [Sym2.mem_iff, not_or]; exact ⟨hne_vA ra hraA, hne_vA rb hrbA⟩; rw [Sym2.mem_iff, not_or]; exact ⟨hne_vX y hy, hne_vA a5 (hmA a5 (by simp))⟩; rw [Sym2.mem_iff, not_or]; exact ⟨hne_vX y hy, hne_vA a6 (hmA a6 (by simp))⟩)
          (by intro e he; simp at he; rcases he with rfl | rfl | rfl; rcases hreq with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h)); exact Or.inl rfl; exact Or.inr (Or.inl rfl))
        have h3c : ({s(ra, rb), s(y, a5), s(y, a6)} : Finset (Sym2 (Fin 10))).card = 3 := by
          have hyra := hne_XA y hy ra hraA; have hyrb := hne_XA y hy rb hrbA
          have hy5n := hne_XA y hy a5 (hmA a5 (by simp)); have hy6n := hne_XA y hy a6 (hmA a6 (by simp))
          rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, not_or]; grind),
            Finset.card_pair (by intro h; rw [Sym2.eq_iff] at h; grind)]
        rw [h3c] at hp
        exact case1_arith hMA_le1 hMX_le3 h2m_le8 hbal_k hcut_k hb2_k hp (Or.inr ⟨hCaseB, Or.inr ⟨hMA1, Or.inl rfl⟩⟩)
      by_cases hp_r : p = ra ∨ p = rb
      · have hq_nr : q ≠ ra ∧ q ≠ rb := ⟨fun h => by rcases hp_r with rfl | rfl; exact hpq h.symm; rcases hygood with h' | h'; exact hyq (h ▸ h'); exact hyp h',
          fun h => by rcases hp_r with rfl | rfl; rcases hygood with h' | h'; exact hyp h'; exact hyq (h ▸ h'); exact hpq h.symm⟩
        rcases hp_r with rfl | rfl
        · rcases enum5_first3 hA5 hmq.1 hmp.1 hrbA hpq.symm hq_nr.2 hrab with ⟨a8, a9, hAe, h58, h59, h68, h69, h78, h79, h89⟩
          exact hkill3 q p rb a8 a9 hAe hpq.symm hq_nr.2 h58 h59 hrab h68 h69 h78 h79 h89 hyq hyp (Or.inl rfl)
        · rcases enum5_first3 hA5 hmq.1 hmp.1 hraA hpq.symm hq_nr.1 hrab.symm with ⟨a8, a9, hAe, h58, h59, h68, h69, h78, h79, h89⟩
          exact hkill3 q p ra a8 a9 hAe hpq.symm hq_nr.1 h58 h59 hrab.symm h68 h69 h78 h79 h89 hyq hyp (Or.inl Sym2.eq_swap)
      · push Not at hp_r
        by_cases hq_r : q = ra ∨ q = rb
        · rcases hq_r with rfl | rfl
          · rcases enum5_first3 hA5 hmp.1 hmq.1 hrbA hpq hp_r.2 hrab with ⟨a8, a9, hAe, h58, h59, h68, h69, h78, h79, h89⟩
            exact hkill3 p q rb a8 a9 hAe hpq hp_r.2 h58 h59 hrab h68 h69 h78 h79 h89 hyp hyq (Or.inl rfl)
          · rcases enum5_first3 hA5 hmp.1 hmq.1 hraA hpq hp_r.1 hrab.symm with ⟨a8, a9, hAe, h58, h59, h68, h69, h78, h79, h89⟩
            exact hkill3 p q ra a8 a9 hAe hpq hp_r.1 h58 h59 hrab.symm h68 h69 h78 h79 h89 hyp hyq (Or.inl Sym2.eq_swap)
        · push Not at hq_r
          rcases enum5_first4 hA5 hmp.1 hmq.1 hraA hrbA hpq hp_r.1 hp_r.2 hq_r.1 hq_r.2 hrab with ⟨a7, hAe, h57, h67, hr7a, hr7b⟩
          have hAe' : ({p, q, a7, ra, rb} : Finset (Fin 10)) = A := by
            rw [← hAe]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
          exact hkill3 p q a7 ra rb hAe' hpq h57 hp_r.1 hp_r.2 h67 hq_r.1 hq_r.2 hr7a.symm hr7b.symm hrab hyp hyq (Or.inr rfl)
    · -- Not C1 AND Not Case A: at most ONE vertex of X has (A \ N(x)).card = 2 (and it misses {ra, rb})!
      push Not at hC1
      by_cases hd2 : (A \ G.neighborFinset x4).card = 2
      · -- Subcase C2: x4 misses {ra, rb}, every other x ∈ X has (A \ N(x)).card <= 1 => MXA.card <= 5!
        have h4ab : ¬ G.Adj x4 ra ∧ ¬ G.Adj x4 rb := hC1 x4 hx4 hd2
        have hother_le1 : ∀ y ∈ X.erase x4, (A \ G.neighborFinset y).card ≤ 1 := by
          intro y hy; rw [Finset.mem_erase] at hy
          have hle2 := hmiss_x_le2 y hy.2
          by_contra hgt; have hy2 : (A \ G.neighborFinset y).card = 2 := by omega
          have hyab := hC1 y hy.2 hy2
          exact hCaseA ⟨ra, rb, hraA, hrbA, hrab, hnrab, x4, y, hx4, hy.2, hy.1.symm, h4ab.1, h4ab.2, hyab.1, hyab.2⟩
        have hMXA_le5 : MXA.card ≤ 5 := by
          have hsum_e : ∑ y ∈ X.erase x4, (A \ G.neighborFinset y).card ≤ 3 := by
            calc _ ≤ ∑ _y ∈ X.erase x4, 1 := Finset.sum_le_sum hother_le1
              _ = 3 := by rw [Finset.sum_const, Finset.card_erase_of_mem hx4, hX4]; decide
          have := Finset.add_sum_erase X (fun y => (A \ G.neighborFinset y).card) hx4
          omega
        rcases enum5_first2 hA5 hraA hrbA hrab with ⟨a7, a8, a9, hAe, h57, h58, h59, h67, h68, h69, h78, h79, h89⟩
        have hp := hP12_save x4 ra rb a7 a8 a9 hx4 hAe hrab h57 h58 h59 h67 h68 h69 h78 h79 h89 {s(x4, ra), s(x4, rb)}
          (by intro e he; simp at he; rcases he with rfl | rfl; exact mem_missingEdges.mpr ⟨hne_XA x4 hx4 ra hraA, h4ab.1⟩; exact mem_missingEdges.mpr ⟨hne_XA x4 hx4 rb hrbA, h4ab.2⟩)
          (by intro e he; simp at he; rcases he with rfl | rfl; rw [Sym2.mem_iff, not_or]; exact ⟨hne_vX x4 hx4, hne_vA ra hraA⟩; rw [Sym2.mem_iff, not_or]; exact ⟨hne_vX x4 hx4, hne_vA rb hrbA⟩)
          (by intro e he; simp at he; rcases he with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
        rw [Finset.card_pair (by intro h; rw [Sym2.eq_iff] at h; have := hne_XA x4 hx4 ra hraA; have := hne_XA x4 hx4 rb hrbA; grind)] at hp
        exact case1_arith hMA_le1 hMX_le3 h2m_le8 hbal_k hcut_k hb2_k hp (Or.inr ⟨hCaseB, Or.inr ⟨hMA1, Or.inr (Or.inl ⟨rfl, hMXA_le5⟩)⟩⟩)
      · -- Subcase C3: ALL x ∈ X have (A \ N(x)).card <= 1 => MXA.card <= 4!
        have hd4_le1 : (A \ G.neighborFinset x4).card ≤ 1 := by have := hmiss_x_le2 x4 hx4; omega
        by_cases hd1 : (A \ G.neighborFinset x4).card = 1
        · rcases Finset.card_eq_one.mp hd1 with ⟨p, heq⟩
          have hmp : p ∈ A \ G.neighborFinset x4 := heq ▸ by simp
          rw [Finset.mem_sdiff] at hmp
          have h4p : ¬ G.Adj x4 p := fun h => hmp.2 ((G.mem_neighborFinset x4 p).mpr h)
          -- Put p -> 6, ra/rb -> {6, 7} or {8, 9} => saves {s(ra, rb), s(x4, p)} (card 2)!
          have hkill2 : ∀ (a5 a6 a7 a8 a9 : Fin 10), ({a5, a6, a7, a8, a9} : Finset (Fin 10)) = A →
              a5 ≠ a6 → a5 ≠ a7 → a5 ≠ a8 → a5 ≠ a9 → a6 ≠ a7 → a6 ≠ a8 → a6 ≠ a9 → a7 ≠ a8 → a7 ≠ a9 → a8 ≠ a9 →
              (p = a5 ∨ p = a6) → (s(ra, rb) = s(a6, a7) ∨ s(ra, rb) = s(a8, a9)) → False := by
            intro a5 a6 a7 a8 a9 hAe ha56 h57 h58 h59 h67 h68 h69 h78 h79 h89 hpeq hreq
            have hp := hP12_save x4 a5 a6 a7 a8 a9 hx4 hAe ha56 h57 h58 h59 h67 h68 h69 h78 h79 h89 {s(ra, rb), s(x4, p)}
              (by intro e he; simp at he; rcases he with rfl | rfl; exact mem_missingEdges.mpr ⟨hrab, hnrab⟩; exact mem_missingEdges.mpr ⟨hne_XA x4 hx4 p hmp.1, h4p⟩)
              (by intro e he; simp at he; rcases he with rfl | rfl; rw [Sym2.mem_iff, not_or]; exact ⟨hne_vA ra hraA, hne_vA rb hrbA⟩; rw [Sym2.mem_iff, not_or]; exact ⟨hne_vX x4 hx4, hne_vA p hmp.1⟩)
              (by intro e he; simp at he; rcases he with rfl | rfl; rcases hreq with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h)); rcases hpeq with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
            rw [Finset.card_pair (by intro h; rw [Sym2.eq_iff] at h; have := hne_XA x4 hx4 ra hraA; have := hne_XA x4 hx4 rb hrbA; grind)] at hp
            exact case1_arith hMA_le1 hMX_le3 h2m_le8 hbal_k hcut_k hb2_k hp (Or.inr ⟨hCaseB, Or.inr ⟨hMA1, Or.inr (Or.inl ⟨rfl, by rw [hd1] at h4d4; omega⟩)⟩⟩)
          by_cases hpr : p = ra ∨ p = rb
          · rcases Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (by intro z hz; simp at hz; rcases hz with rfl | rfl; exact hraA; exact hrbA : ({ra, rb} : Finset (Fin 10)) ⊆ A), hA5, Finset.card_pair hrab]; omega : 0 < (A \ {ra, rb}).card) with ⟨c, hc⟩
            rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
            rcases hpr with rfl | rfl
            · rcases enum5_first3 hA5 hc.1 hraA hrbA hc.2.1 hc.2.2 hrab with ⟨a8, a9, hAe, h58, h59, h68, h69, h78, h79, h89⟩
              exact hkill2 c p rb a8 a9 hAe hc.2.1 hc.2.2 h58 h59 hrab h68 h69 h78 h79 h89 (Or.inr rfl) (Or.inl rfl)
            · rcases enum5_first3 hA5 hc.1 hrbA hraA hc.2.2 hc.2.1 hrab.symm with ⟨a8, a9, hAe, h58, h59, h68, h69, h78, h79, h89⟩
              exact hkill2 c p ra a8 a9 hAe hc.2.2 hc.2.1 h58 h59 hrab.symm h68 h69 h78 h79 h89 (Or.inr rfl) (Or.inl Sym2.eq_swap)
          · push Not at hpr
            rcases enum5_first3 hA5 hmp.1 hraA hrbA hpr.1 hpr.2 hrab with ⟨a6, a7, hAe, h56, h57, h86, h87, h96, h97, h67⟩
            have hAe' : ({p, a6, a7, ra, rb} : Finset (Fin 10)) = A := by
              rw [← hAe]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
            exact hkill2 p a6 a7 ra rb hAe' h56 h57 hpr.1 hpr.2 h67 h86.symm h96.symm h87.symm h97.symm hrab (Or.inl rfl) (Or.inr rfl)
        · -- d4 = 0 => MXA.card = 0! Save s(ra, rb) at (8, 9)!
          have hd0 : (A \ G.neighborFinset x4).card = 0 := by omega
          rcases enum5_first2 hA5 hraA hrbA hrab with ⟨a5, a6, a7, hAe, h85, h86, h87, h95, h96, h97, h56, h57, h67⟩
          have hAe' : ({a5, a6, a7, ra, rb} : Finset (Fin 10)) = A := by
            rw [← hAe]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
          have hp := hP12_save x4 a5 a6 a7 ra rb hx4 hAe' h56 h57 h85.symm h95.symm h67 h86.symm h96.symm h87.symm h97.symm hrab {s(ra, rb)}
            (by intro e he; simp at he; subst he; exact mem_missingEdges.mpr ⟨hrab, hnrab⟩)
            (by intro e he; simp at he; subst he; rw [Sym2.mem_iff, not_or]; exact ⟨hne_vA ra hraA, hne_vA rb hrbA⟩)
            (by intro e he; simp at he; exact Or.inr (Or.inr (Or.inr he)))
          rw [Finset.card_singleton] at hp
          exact case1_arith hMA_le1 hMX_le3 h2m_le8 hbal_k hcut_k hb2_k hp (Or.inr ⟨hCaseB, Or.inr ⟨hMA1, Or.inr (Or.inr ⟨rfl, by rw [hd0] at h4d4; exact Nat.eq_zero_of_le_zero h4d4⟩)⟩⟩)

-- Main n = 10 impossibility theorem!
private lemma no_minimal_10 {k : ℕ} {G : SimpleGraph (Fin 10)} [DecidableRel G.Adj]
    (hM : MinimalHyp 10 G k) : False := by
  have hbal : 252 * (2 * k + 1) ≤ 112 * G.edgeFinset.card := by
    have h := balanced_bipartition_bound hM 5 (by decide) (by decide)
    have h1 : Nat.choose 10 5 = 252 := by decide
    have h2 : Nat.choose (10 - 2) (5 - 2) + Nat.choose (10 - 2) 5 = 112 := by decide
    rw [h1, h2] at h; exact h
  have hadd := card_edgeFinset_add_missing G
  have hch : Nat.choose 10 2 = 45 := by decide
  by_cases hdeg7 : ∀ v : Fin 10, 7 ≤ G.degree v
  · exact no_minimal_10_delta_ge7 hM hbal hadd hch hdeg7
  by_cases hdeg6 : ∀ v : Fin 10, 6 ≤ G.degree v
  · push Not at hdeg7; rcases hdeg7 with ⟨v, hv⟩
    exact no_minimal_10_delta_6 hM hbal hadd hch hdeg6 v (by have := hdeg6 v; omega)
  · push Not at hdeg6; rcases hdeg6 with ⟨v, hv⟩
    have hdv : G.degree v = 5 := by have := deg_ge_5 hM v; omega
    let X := (Finset.univ : Finset (Fin 10)) \ insert v (G.neighborFinset v)
    let EX := G.edgeFinset.filter (fun e => Sym2.lift ⟨fun a b => decide (a ∈ X ∧ b ∈ X), fun _ _ => by simp [and_comm]⟩ e)
    by_cases heX2 : EX.card ≤ 2
    · exact no_minimal_10_deg5_c_le2 hM v hdv heX2
    by_cases hx6 : ∀ x ∈ X, 6 ≤ G.degree x
    · exact no_minimal_10_deg5_case1 hM v hdv (by change 3 ≤ EX.card; omega) hx6
    · push Not at hx6; rcases hx6 with ⟨w, hwX, hdw_lt⟩
      have hdw : G.degree w = 5 := by have := deg_ge_5 hM w; omega
      have hvw : v ≠ w := fun h => (Finset.mem_sdiff.mp hwX).2 (h ▸ Finset.mem_insert_self _ _)
      have hnadj : ¬ G.Adj v w := fun h => (Finset.mem_sdiff.mp hwX).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset v w).mpr h))
      have hU_sub : G.neighborFinset v ∪ G.neighborFinset w ⊆ (Finset.univ : Finset (Fin 10)) \ {v, w} := by
        intro u hu; refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        rcases Finset.mem_union.mp hu with h | h
        · exact ⟨(G.ne_of_adj ((G.mem_neighborFinset v u).mp h)).symm, fun heq => hnadj (heq ▸ (G.mem_neighborFinset v u).mp h)⟩
        · exact ⟨fun heq => hnadj ((heq ▸ (G.mem_neighborFinset w u).mp h).symm), (G.ne_of_adj ((G.mem_neighborFinset w u).mp h)).symm⟩
      have hU_le8 : (G.neighborFinset v ∪ G.neighborFinset w).card ≤ 8 := by
        have h1 := Finset.card_le_card hU_sub
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, Finset.card_pair hvw] at h1
        exact h1
      have hadd_inter := Finset.card_union_add_card_inter (G.neighborFinset v) (G.neighborFinset w)
      rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree, hdv, hdw] at hadd_inter
      have hs_le5 : (G.neighborFinset v ∩ G.neighborFinset w).card ≤ 5 := by
        have := Finset.card_le_card (Finset.inter_subset_left (s₁ := G.neighborFinset v) (s₂ := G.neighborFinset w))
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdv] at this; exact this
      have hs_ge2 : 2 ≤ (G.neighborFinset v ∩ G.neighborFinset w).card := by omega
      have hcases : (G.neighborFinset v ∩ G.neighborFinset w).card = 2 ∨
          (G.neighborFinset v ∩ G.neighborFinset w).card = 3 ∨
          (G.neighborFinset v ∩ G.neighborFinset w).card = 4 ∨
          (G.neighborFinset v ∩ G.neighborFinset w).card = 5 := by omega
      rcases hcases with h2 | h3 | h4 | h5
      · exact no_minimal_10_deg5_s2 hM hvw hnadj hdv hdw h2
      · exact no_minimal_10_deg5_s3 hM hvw hnadj hdv hdw h3
      · exact no_minimal_10_deg5_s4 hM hvw hnadj hdv hdw h4
      · exact no_minimal_10_deg5_s5 hM hvw hnadj hdv hdw h5

/- ============================================================
   Block 8: Main Tuza theorem for |V| <= 10 and OMA.solution
   ============================================================ -/

lemma tuza_of_hPD_le10
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (hcard : Fintype.card V ≤ 10)
    (hmax : ∀ T : Finset (Finset V), (∀ t ∈ T, G.IsNClique 3 t) →
      (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1) → T.card ≤ k)
    (hPD : ∀ (P : Finset (Finset V)) (D : Finset (Sym2 V)),
      (∀ t ∈ P, (G.deleteEdges (D : Set (Sym2 V))).IsNClique 3 t) →
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) →
      ∃ T : Finset (Finset V), P ⊆ T ∧ k ≤ T.card + (P.card + D.card - 1) / 2 ∧
        (∀ t ∈ T, (G.deleteEdges (D : Set (Sym2 V))).IsNClique 3 t) ∧
        (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1)) :
    ∃ S : Finset (Sym2 V), S.card ≤ 2 * k ∧
      (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3 := by
  classical
  by_cases hk0 : k = 0
  · refine ⟨∅, by simp, ?_⟩
    intro t ht
    have hG : G.IsNClique 3 t := isNClique3_of_deleteEdges ht
    have h1 := hmax {t} (fun u hu => by simp at hu; rwa [hu])
      (fun u hu w hw hne => by simp at hu hw; exact absurd (hu.trans hw.symm) hne)
    simp at h1; omega
  · exfalso
    have hk1 : 1 ≤ k := by omega
    have hPD0 : ∀ D : Finset (Sym2 V),
        ∃ T : Finset (Finset V), IsPacking (G.deleteEdges (D : Set (Sym2 V))) T ∧ k ≤ T.card + (D.card - 1) / 2 := by
      intro D
      rcases hPD ∅ D (by simp) (by simp) with ⟨T, _, hle, hc, hpw⟩
      simp only [Finset.card_empty, zero_add] at hle
      exact ⟨T, ⟨hc, hpw⟩, hle⟩
    rcases reduce_to_minimal_fin G k hcard hk1 (fun T hT => hmax T hT.1 hT.2) hPD0 with ⟨n, H, hM⟩
    match n, H, hM with
    | 0, _, hM => exact no_minimal_le_5 hM (by omega)
    | 1, _, hM => exact no_minimal_le_5 hM (by omega)
    | 2, _, hM => exact no_minimal_le_5 hM (by omega)
    | 3, _, hM => exact no_minimal_le_5 hM (by omega)
    | 4, _, hM => exact no_minimal_le_5 hM (by omega)
    | 5, _, hM => exact no_minimal_le_5 hM (by omega)
    | 6, _, hM => exact no_minimal_6 hM
    | 7, _, hM => exact no_minimal_7 hM
    | 8, _, hM => exact no_minimal_8 hM
    | 9, _, hM => exact no_minimal_9 hM
    | 10, _, hM => exact no_minimal_10 hM
    | _ + 11, _, hM => have := hM.hn; omega

end OMA.P_Tuza_R3_Le10

theorem OMA.solution : OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R3_H2_R1.H1 := by
  intro V _ _ G k hcard hmax hPD _
  exact OMA.P_Tuza_R3_Le10.tuza_of_hPD_le10 V G k hcard hmax hPD
