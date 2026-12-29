import OMAReductions.R_opg_matchings_extends_to_hamilton_cycles_in_hypercubes_R1_H2_R2

-- Step opg-matchings-extends-to-hamilton-cycles-in-hypercubes.R1.H2.R2.H1: hypothesis H1 of reduction opg-matchings-extends-to-hamilton-cycles-in-hypercubes.R1.H2.R2
-- Credit: @ordinarybob

namespace Hypercube2Factor

open Finset SimpleGraph OMA.S_opg_matchings_extends_to_hamilton_cycles_in_hypercubes
open scoped Classical

/-- Tutte-Ore reduction of a bipartite `f`-factor problem to Hall's Marriage Theorem. -/
private lemma exists_bipartite_f_factor
    {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (E : A → B → Prop)
    (fA : A → ℕ) (fB : B → ℕ)
    (hsum : ∑ a : A, fA a = ∑ b : B, fB b)
    (hcut : ∀ (X : Finset A) (Y : Finset B),
      ∑ a ∈ X, fA a ≤ (∑ b ∈ Y, fB b) +
        ((X ×ˢ (Finset.univ \ Y)).filter fun p => E p.1 p.2).card) :
    ∃ H : A → B → Bool, (∀ a b, H a b = true → E a b) ∧
      (∀ a, (Finset.univ.filter fun b => H a b = true).card = fA a) ∧
      (∀ b, (Finset.univ.filter fun a => H a b = true).card = fB b) := by
  let Edge := {p : A × B // E p.1 p.2}
  let L := (Σ a : A, Fin (fA a)) ⊕ Edge
  let R := (Σ b : B, Fin (fB b)) ⊕ Edge
  let N : L → Finset R := fun l =>
    match l with
    | Sum.inl ⟨a, _⟩ =>
        (Finset.univ.filter fun e : Edge => e.1.1 = a).image Sum.inr
    | Sum.inr e =>
        insert (Sum.inr e)
          ((Finset.univ : Finset (Fin (fB e.1.2))).image fun j => Sum.inl ⟨e.1.2, j⟩)
  have hhall : ∀ K : Finset L, K.card ≤ (K.biUnion N).card := by
    intro K
    let X : Finset A := Finset.univ.filter fun a => ∃ i : Fin (fA a), Sum.inl ⟨a, i⟩ ∈ K
    let EK : Finset Edge := Finset.univ.filter fun e => Sum.inr e ∈ K
    let Y : Finset B := Finset.univ.filter fun b => ∃ e ∈ EK, e.1.2 = b
    let L1 : Finset L := (X.sigma fun a => (Finset.univ : Finset (Fin (fA a)))).image Sum.inl
    let L2 : Finset L := EK.image Sum.inr
    have hK_sub : K ⊆ L1 ∪ L2 := by
      intro l hl
      cases l with
      | inl p =>
        refine mem_union_left _ (mem_image.mpr ⟨p, ?_, rfl⟩)
        refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, p.2, hl⟩, mem_univ _⟩
      | inr e =>
        exact mem_union_right _ (mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hl⟩, rfl⟩)
    have hK_le : K.card ≤ (∑ a ∈ X, fA a) + EK.card := by
      calc K.card ≤ (L1 ∪ L2).card := card_le_card hK_sub
        _ ≤ L1.card + L2.card := card_union_le _ _
        _ = (X.sigma fun a => (Finset.univ : Finset (Fin (fA a)))).card + EK.card := by
            rw [card_image_of_injective _ Sum.inl_injective,
              card_image_of_injective _ Sum.inr_injective]
        _ = (∑ a ∈ X, fA a) + EK.card := by
            simp [card_sigma]
    let R1 : Finset R := (Y.sigma fun b => (Finset.univ : Finset (Fin (fB b)))).image Sum.inl
    let R2 : Finset R := EK.image Sum.inr
    let E3 : Finset Edge := Finset.univ.filter fun e => e.1.1 ∈ X ∧ e.1.2 ∉ Y
    let R3 : Finset R := E3.image Sum.inr
    have hR1_sub : R1 ⊆ K.biUnion N := by
      intro r hr
      obtain ⟨⟨b, j⟩, hbj, rfl⟩ := mem_image.mp hr
      have hbY : b ∈ Y := (mem_sigma.mp hbj).1
      obtain ⟨e, heEK, rfl⟩ := (mem_filter.mp hbY).2
      refine mem_biUnion.mpr ⟨Sum.inr e, (mem_filter.mp heEK).2, ?_⟩
      exact mem_insert_of_mem (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
    have hR2_sub : R2 ⊆ K.biUnion N := by
      intro r hr
      obtain ⟨e, heEK, rfl⟩ := mem_image.mp hr
      exact mem_biUnion.mpr ⟨Sum.inr e, (mem_filter.mp heEK).2, mem_insert_self _ _⟩
    have hR3_sub : R3 ⊆ K.biUnion N := by
      intro r hr
      obtain ⟨e, he3, rfl⟩ := mem_image.mp hr
      have haX : e.1.1 ∈ X := (mem_filter.mp he3).2.1
      obtain ⟨i, hiK⟩ := (mem_filter.mp haX).2
      refine mem_biUnion.mpr ⟨Sum.inl ⟨e.1.1, i⟩, hiK, ?_⟩
      exact mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
    have hdisj23 : Disjoint R2 R3 := by
      rw [Finset.disjoint_left]
      intro r hr2 hr3
      obtain ⟨e, heEK, rfl⟩ := mem_image.mp hr2
      obtain ⟨e', he3, heq⟩ := mem_image.mp hr3
      cases Sum.inr.inj heq
      have hnotY : e.1.2 ∉ Y := (mem_filter.mp he3).2.2
      exact hnotY (mem_filter.mpr ⟨mem_univ _, e, heEK, rfl⟩)
    have hdisj1_23 : Disjoint R1 (R2 ∪ R3) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr23
      obtain ⟨p, _, rfl⟩ := mem_image.mp hr1
      rcases mem_union.mp hr23 with hr2 | hr3
      · obtain ⟨e, _, heq⟩ := mem_image.mp hr2; cases heq
      · obtain ⟨e, _, heq⟩ := mem_image.mp hr3; cases heq
    have hE3_card : E3.card = ((X ×ˢ (Finset.univ \ Y)).filter fun p => E p.1 p.2).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he
        obtain ⟨_, hx, hy⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hx, mem_sdiff.mpr ⟨mem_univ _, hy⟩⟩, e.2⟩
      · intro e1 _ e2 _ h
        exact Subtype.ext h
      · intro p hp
        obtain ⟨hpXY, hpE⟩ := mem_filter.mp hp
        obtain ⟨hx, hy⟩ := mem_product.mp hpXY
        exact ⟨⟨p, hpE⟩, mem_filter.mpr ⟨mem_univ _, hx, (mem_sdiff.mp hy).2⟩, rfl⟩
    have hR_le : R1.card + R2.card + R3.card ≤ (K.biUnion N).card := by
      have hsub : R1 ∪ (R2 ∪ R3) ⊆ K.biUnion N :=
        union_subset hR1_sub (union_subset hR2_sub hR3_sub)
      have hcard := card_le_card hsub
      rw [card_union_of_disjoint hdisj1_23, card_union_of_disjoint hdisj23] at hcard
      omega
    have hR1_card : R1.card = ∑ b ∈ Y, fB b := by
      rw [card_image_of_injective _ Sum.inl_injective]
      simp [card_sigma]
    have hR2_card : R2.card = EK.card := card_image_of_injective _ Sum.inr_injective
    have hR3_card : R3.card = E3.card := card_image_of_injective _ Sum.inr_injective
    have hcutXY := hcut X Y
    omega
  obtain ⟨σ, hσ_inj, hσ_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hhall
  have hcardLR : Fintype.card L = Fintype.card R := by
    simp [L, R, hsum]
  have hσ_bij : Function.Bijective σ :=
    (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ_inj, hcardLR⟩
  let Hprop : A → B → Prop := fun a b =>
    ∃ h : E a b, σ (Sum.inr ⟨(a, b), h⟩) ≠ Sum.inr ⟨(a, b), h⟩
  let H : A → B → Bool := fun a b => decide (Hprop a b)
  have hH_iff : ∀ a b, H a b = true ↔ Hprop a b := fun a b => by simp [H]
  refine ⟨H, fun a b hab => ((hH_iff a b).mp hab).1, ?_, ?_⟩
  · intro a
    have hσ_inl : ∀ i : Fin (fA a), ∃ e : Edge, e.1.1 = a ∧ σ (Sum.inl ⟨a, i⟩) = Sum.inr e := by
      intro i
      obtain ⟨e, he, hσe⟩ := mem_image.mp (hσ_mem (Sum.inl ⟨a, i⟩))
      exact ⟨e, (mem_filter.mp he).2, hσe.symm⟩
    let imgA : Fin (fA a) → Edge := fun i => (hσ_inl i).choose
    have himgA_fst : ∀ i, (imgA i).1.1 = a := fun i => (hσ_inl i).choose_spec.1
    have himgA_σ : ∀ i, σ (Sum.inl ⟨a, i⟩) = Sum.inr (imgA i) := fun i => (hσ_inl i).choose_spec.2
    have hbij : (Finset.univ : Finset (Fin (fA a))).card =
        (Finset.univ.filter fun b => H a b = true).card := by
      refine Finset.card_bij (fun i _ => (imgA i).1.2) ?_ ?_ ?_
      · intro i _
        rw [mem_filter]
        refine ⟨mem_univ _, (hH_iff a (imgA i).1.2).mpr ?_⟩
        have hne : σ (Sum.inr (imgA i)) ≠ Sum.inr (imgA i) := by
          intro hfix
          have := hσ_inj (hfix.trans (himgA_σ i).symm)
          cases this
        rcases hri : imgA i with ⟨⟨a', b'⟩, hE⟩
        have ha' : a' = a := by simpa [hri] using himgA_fst i
        subst ha'
        exact ⟨hE, by simpa [hri] using hne⟩
      · intro i1 _ i2 _ hEq
        have heq_edge : imgA i1 = imgA i2 :=
          Subtype.ext (Prod.ext ((himgA_fst i1).trans (himgA_fst i2).symm) hEq)
        have hσeq : σ (Sum.inl ⟨a, i1⟩) = σ (Sum.inl ⟨a, i2⟩) := by
          rw [himgA_σ i1, himgA_σ i2, heq_edge]
        exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj (hσ_inj hσeq))).2
      · intro b hb
        obtain ⟨hE, hne⟩ := (hH_iff a b).mp (mem_filter.mp hb).2
        let e : Edge := ⟨(a, b), hE⟩
        obtain ⟨l, hl⟩ := hσ_bij.2 (Sum.inr e)
        have hml := hσ_mem l
        rw [hl] at hml
        cases l with
        | inr e' =>
          rcases mem_insert.mp hml with hself | hbad
          · cases Sum.inr.inj hself
            exact (hne hl).elim
          · obtain ⟨j, _, heq⟩ := mem_image.mp hbad
            cases heq
        | inl p =>
          obtain ⟨e', he', heq⟩ := mem_image.mp hml
          cases Sum.inr.inj heq
          have hpa : p.1 = a := ((mem_filter.mp he').2).symm
          rcases p with ⟨a', i⟩
          dsimp only at hpa
          subst hpa
          refine ⟨i, mem_univ _, ?_⟩
          have himg : imgA i = e := Sum.inr.inj ((himgA_σ i).symm.trans hl)
          rw [himg]
    simpa using hbij.symm
  · intro b
    have hσ_inv : ∀ j : Fin (fB b), ∃ e : Edge, e.1.2 = b ∧ σ (Sum.inr e) = Sum.inl ⟨b, j⟩ := by
      intro j
      obtain ⟨l, hl⟩ := hσ_bij.2 (Sum.inl ⟨b, j⟩)
      have hml := hσ_mem l
      rw [hl] at hml
      cases l with
      | inl p =>
        obtain ⟨e, _, hbad⟩ := mem_image.mp hml
        cases hbad
      | inr e =>
        rcases mem_insert.mp hml with hbad | himg
        · cases hbad
        · obtain ⟨j', _, hpeq⟩ := mem_image.mp himg
          have hbe : e.1.2 = b := congrArg Sigma.fst (Sum.inl.inj hpeq)
          exact ⟨e, hbe, hl⟩
    let imgB : Fin (fB b) → Edge := fun j => (hσ_inv j).choose
    have himgB_snd : ∀ j, (imgB j).1.2 = b := fun j => (hσ_inv j).choose_spec.1
    have himgB_σ : ∀ j, σ (Sum.inr (imgB j)) = Sum.inl ⟨b, j⟩ := fun j => (hσ_inv j).choose_spec.2
    have hbij : (Finset.univ : Finset (Fin (fB b))).card =
        (Finset.univ.filter fun a => H a b = true).card := by
      refine Finset.card_bij (fun j _ => (imgB j).1.1) ?_ ?_ ?_
      · intro j _
        rw [mem_filter]
        refine ⟨mem_univ _, (hH_iff (imgB j).1.1 b).mpr ?_⟩
        have hne : σ (Sum.inr (imgB j)) ≠ Sum.inr (imgB j) := by
          rw [himgB_σ j]; intro h; cases h
        rcases hrj : imgB j with ⟨⟨a', b'⟩, hE⟩
        have hb' : b' = b := by simpa [hrj] using himgB_snd j
        subst hb'
        exact ⟨hE, by simpa [hrj] using hne⟩
      · intro j1 _ j2 _ hEq
        have heq_edge : imgB j1 = imgB j2 :=
          Subtype.ext (Prod.ext hEq ((himgB_snd j1).trans (himgB_snd j2).symm))
        have hσeq : (Sum.inl ⟨b, j1⟩ : R) = Sum.inl ⟨b, j2⟩ := by
          rw [← himgB_σ j1, ← himgB_σ j2, heq_edge]
        exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj hσeq)).2
      · intro a ha
        obtain ⟨hE, hne⟩ := (hH_iff a b).mp (mem_filter.mp ha).2
        let e : Edge := ⟨(a, b), hE⟩
        have hm := hσ_mem (Sum.inr e)
        rcases mem_insert.mp hm with hfix | himg
        · exact (hne hfix).elim
        · obtain ⟨j, _, hσe⟩ := mem_image.mp himg
          refine ⟨j, mem_univ _, ?_⟩
          have heeq : imgB j = e := Sum.inr.inj (hσ_inj ((himgB_σ j).trans hσe))
          rw [heeq]
    simpa using hbij.symm

/-! ## Hypercube coordinates, parity, and bipartite edge counting -/

private abbrev V (d : ℕ) := Fin d → Bool

private def flip {d : ℕ} (v : V d) (i : Fin d) : V d :=
  Function.update v i (!v i)

private lemma flip_flip {d : ℕ} (v : V d) (i : Fin d) : flip (flip v i) i = v := by
  funext j
  by_cases h : j = i
  · subst h; simp [flip]
  · simp [flip, h]

private lemma flip_comm {d : ℕ} (v : V d) {i j : Fin d} (hij : i ≠ j) :
    flip (flip v i) j = flip (flip v j) i := by
  funext k
  by_cases hkj : k = j
  · subst hkj; simp [flip, hij.symm]
  · by_cases hki : k = i
    · subst hki; simp [flip, hij]
    · simp [flip, hkj, hki]

private lemma flip_ne_self {d : ℕ} (v : V d) (i : Fin d) : flip v i ≠ v := by
  intro h
  have := congrFun h i
  simp [flip] at this

private lemma flip_inj_coord {d : ℕ} {v : V d} {i j : Fin d} (h : flip v i = flip v j) : i = j := by
  by_contra hne
  have := congrFun h i
  simp [flip, hne] at this

private lemma flip_inj_vert {d : ℕ} {v w : V d} {i : Fin d} (h : flip v i = flip w i) : v = w := by
  calc v = flip (flip v i) i := (flip_flip v i).symm
    _ = flip (flip w i) i := by rw [h]
    _ = w := flip_flip w i

private lemma hammingDist_flip {d : ℕ} (v : V d) (i : Fin d) : hammingDist v (flip v i) = 1 := by
  have hfilt : (Finset.univ.filter fun j : Fin d => v j ≠ flip v i j) = {i} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    by_cases h : j = i
    · subst h; simp [flip]
    · simp [flip, h]
  simp [hammingDist, hfilt]

private lemma adj_iff_exists_flip {d : ℕ} {u v : V d} :
    (hypercube d).Adj u v ↔ ∃ i : Fin d, v = flip u i := by
  constructor
  · intro hadj
    rw [hypercube, SimpleGraph.fromRel_adj] at hadj
    have hhd : hammingDist u v = 1 :=
      hadj.2.elim id (fun h => by rwa [hammingDist_comm] at h)
    rw [hammingDist, card_eq_one] at hhd
    obtain ⟨i, hi⟩ := hhd
    refine ⟨i, funext fun j => ?_⟩
    by_cases hj : j = i
    · rw [hj]
      have hmem : i ∈ Finset.univ.filter (fun k : Fin d => u k ≠ v k) := by
        rw [hi]; exact mem_singleton_self i
      have hne : u i ≠ v i := (mem_filter.mp hmem).2
      simp only [flip, Function.update_self]
      cases h1 : u i <;> cases h2 : v i <;> simp_all
    · have hnot : j ∉ Finset.univ.filter (fun k : Fin d => u k ≠ v k) := by
        rw [hi]; exact mt mem_singleton.mp hj
      simp only [mem_filter, mem_univ, true_and, not_not] at hnot
      simp [flip, hj, hnot]
  · rintro ⟨i, rfl⟩
    rw [hypercube, SimpleGraph.fromRel_adj]
    exact ⟨(flip_ne_self u i).symm, Or.inl (hammingDist_flip u i)⟩

private def parity {d : ℕ} (v : V d) : ZMod 2 :=
  ∑ i : Fin d, if v i then 1 else 0

private lemma parity_flip {d : ℕ} (v : V d) (i : Fin d) :
    parity (flip v i) = parity v + 1 := by
  unfold parity
  rw [← Finset.add_sum_erase Finset.univ _ (mem_univ i),
      ← Finset.add_sum_erase Finset.univ _ (mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i, (if flip v i j then (1 : ZMod 2) else 0) =
      ∑ j ∈ Finset.univ.erase i, (if v j then (1 : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j ≠ i := (mem_erase.mp hj).1
    simp [flip, hne]
  rw [hrest, show flip v i i = !v i by simp [flip]]
  have htwo : (1 : ZMod 2) + 1 = 0 := by decide
  have hstep : ∀ (b : Bool) (s : ZMod 2),
      (if !b then (1 : ZMod 2) else 0) + s = (if b then 1 else 0) + s + 1 := by
    intro b s
    cases b
    · simp; ring
    · simp
      calc s = (1 + 1) + s := by rw [htwo, zero_add]
        _ = 1 + s + 1 := by ring
  exact hstep (v i) _

private lemma parity_ne_of_adj {d : ℕ} {u v : V d} (h : (hypercube d).Adj u v) :
    parity u ≠ parity v := by
  obtain ⟨i, rfl⟩ := adj_iff_exists_flip.mp h
  rw [parity_flip]
  intro heq
  have : (1 : ZMod 2) = 0 := by
    have h0 := congrArg (fun x => x - parity u) heq
    simpa using h0.symm
  exact one_ne_zero this

private lemma parity_eq_zero_or_one {d : ℕ} (v : V d) : parity v = 0 ∨ parity v = 1 := by
  generalize hx : parity v = x
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma parity_eq_one_of_adj_zero {d : ℕ} {u v : V d}
    (h : (hypercube d).Adj u v) (hu : parity u = 0) : parity v = 1 := by
  rcases parity_eq_zero_or_one v with hv | hv
  · exact ((parity_ne_of_adj h) (hu.trans hv.symm)).elim
  · exact hv

private lemma parity_eq_zero_of_adj_one {d : ℕ} {u v : V d}
    (h : (hypercube d).Adj u v) (hu : parity u = 1) : parity v = 0 := by
  rcases parity_eq_zero_or_one v with hv | hv
  · exact hv
  · exact ((parity_ne_of_adj h) (hu.trans hv.symm)).elim

/-- Uniformly classical neighbor set of `v` inside `S` for any graph `G`, preventing
`DecidableRel` instance mismatches between generic `G` and `hypercube d`. -/
private noncomputable def nbS {d : ℕ} (G : SimpleGraph (V d)) (S : Finset (V d)) (v : V d) :
    Finset (V d) :=
  S.filter fun u => G.Adj v u

private noncomputable def degS {d : ℕ} (G : SimpleGraph (V d)) (S : Finset (V d)) (v : V d) : ℕ :=
  (nbS G S v).card

private lemma mem_nbS {d : ℕ} {G : SimpleGraph (V d)} {S : Finset (V d)} {v u : V d} :
    u ∈ nbS G S v ↔ u ∈ S ∧ G.Adj v u := by
  simp [nbS]

private lemma degS_mono {d : ℕ} (G : SimpleGraph (V d)) {S T : Finset (V d)} (hST : S ⊆ T)
    (v : V d) : degS G S v ≤ degS G T v :=
  card_le_card (filter_subset_filter _ hST)

private lemma degS_hypercube_univ {d : ℕ} (v : V d) : degS (hypercube d) Finset.univ v = d := by
  unfold degS nbS
  have h : (Finset.univ.filter fun u => (hypercube d).Adj v u) = Finset.univ.image (flip v) := by
    ext u
    simp [adj_iff_exists_flip, eq_comm]
  rw [h, card_image_of_injective _ (fun _ _ h => flip_inj_coord h), card_univ, Fintype.card_fin]

/-- Undirected edges of a bipartite subgraph `G ≤ hypercube d` with both endpoints in `S`,
counted by orienting each edge from its even-parity endpoint to its odd-parity endpoint. -/
private noncomputable def eG {d : ℕ} (G : SimpleGraph (V d)) (S : Finset (V d)) : ℕ :=
  (((S.filter fun u => parity u = 0) ×ˢ S).filter fun p => G.Adj p.1 p.2).card

private lemma eG_mono {d : ℕ} (G : SimpleGraph (V d))
    {S T : Finset (V d)} (hST : S ⊆ T) : eG G S ≤ eG G T := by
  unfold eG
  refine card_le_card ?_
  intro p hp
  obtain ⟨hpprod, hadj⟩ := mem_filter.mp hp
  obtain ⟨hp1, hp2⟩ := mem_product.mp hpprod
  obtain ⟨h1S, h1p⟩ := mem_filter.mp hp1
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hST h1S, h1p⟩, hST hp2⟩, hadj⟩

private lemma eG_erase {d : ℕ} {G : SimpleGraph (V d)}
    (hG : G ≤ hypercube d) {S : Finset (V d)} {v : V d} (hv : v ∈ S) :
    eG G S = eG G (S.erase v) + degS G S v := by
  let ES := ((S.filter fun u => parity u = 0) ×ˢ S).filter fun p => G.Adj p.1 p.2
  let Eer := (((S.erase v).filter fun u => parity u = 0) ×ˢ (S.erase v)).filter fun p => G.Adj p.1 p.2
  have hsub : Eer ⊆ ES := by
    intro p hp
    obtain ⟨hpprod, hadj⟩ := mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := mem_product.mp hpprod
    obtain ⟨h1er, h1p⟩ := mem_filter.mp hp1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨erase_subset _ _ h1er, h1p⟩,
      erase_subset _ _ hp2⟩, hadj⟩
  have hsplit : ES.card = Eer.card + (ES \ Eer).card := by
    have := card_sdiff_add_card_eq_card hsub
    omega
  change ES.card = Eer.card + (nbS G S v).card
  rw [hsplit]
  congr 1
  rcases parity_eq_zero_or_one v with hv0 | hv1
  · have hfst_v : ∀ p ∈ ES \ Eer, p.1 = v := by
      intro p hp
      obtain ⟨hpES, hpnot⟩ := mem_sdiff.mp hp
      obtain ⟨hpprod, hadj⟩ := mem_filter.mp hpES
      obtain ⟨hp1, hp2⟩ := mem_product.mp hpprod
      obtain ⟨h1S, h1p⟩ := mem_filter.mp hp1
      by_contra hne1
      have hne2 : p.2 ≠ v := by
        intro h2v
        have h1 : parity p.2 = 1 := parity_eq_one_of_adj_zero (hG hadj) h1p
        rw [h2v, hv0] at h1
        exact zero_ne_one h1
      exact hpnot (mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨hne1, h1S⟩, h1p⟩, mem_erase.mpr ⟨hne2, hp2⟩⟩, hadj⟩)
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      have hp1v := hfst_v p hp
      obtain ⟨hpES, _⟩ := mem_sdiff.mp hp
      obtain ⟨hpprod, hadj⟩ := mem_filter.mp hpES
      exact mem_nbS.mpr ⟨(mem_product.mp hpprod).2, hp1v ▸ hadj⟩
    · intro p1 hp1 p2 hp2 h2eq
      exact Prod.ext ((hfst_v p1 hp1).trans (hfst_v p2 hp2).symm) h2eq
    · intro u hu
      obtain ⟨huS, hadj⟩ := mem_nbS.mp hu
      refine ⟨(v, u), mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hv, hv0⟩, huS⟩, hadj⟩, ?_⟩, rfl⟩
      intro hmem
      have h1 := (mem_filter.mp (mem_product.mp (mem_filter.mp hmem).1).1).1
      exact (mem_erase.mp h1).1 rfl
  · have hsnd_v : ∀ p ∈ ES \ Eer, p.2 = v := by
      intro p hp
      obtain ⟨hpES, hpnot⟩ := mem_sdiff.mp hp
      obtain ⟨hpprod, hadj⟩ := mem_filter.mp hpES
      obtain ⟨hp1, hp2⟩ := mem_product.mp hpprod
      obtain ⟨h1S, h1p⟩ := mem_filter.mp hp1
      by_contra hne2
      have hne1 : p.1 ≠ v := by
        intro h1v; rw [h1v, hv1] at h1p; exact one_ne_zero h1p
      exact hpnot (mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨hne1, h1S⟩, h1p⟩, mem_erase.mpr ⟨hne2, hp2⟩⟩, hadj⟩)
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      have hp2v := hsnd_v p hp
      obtain ⟨hpES, _⟩ := mem_sdiff.mp hp
      obtain ⟨hpprod, hadj⟩ := mem_filter.mp hpES
      have h1S := (mem_filter.mp (mem_product.mp hpprod).1).1
      exact mem_nbS.mpr ⟨h1S, (G.adj_comm _ _).mp (hp2v ▸ hadj)⟩
    · intro p1 hp1 p2 hp2 h1eq
      exact Prod.ext h1eq ((hsnd_v p1 hp1).trans (hsnd_v p2 hp2).symm)
    · intro u hu
      obtain ⟨huS, hadj⟩ := mem_nbS.mp hu
      have hu0 : parity u = 0 := parity_eq_zero_of_adj_one (hG hadj) hv1
      refine ⟨(u, v), mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_filter.mpr ⟨huS, hu0⟩, hv⟩, (G.adj_comm _ _).mp hadj⟩, ?_⟩, rfl⟩
      intro hmem
      have h2 := (mem_product.mp (mem_filter.mp hmem).1).2
      exact (mem_erase.mp h2).1 rfl

private lemma sum_deg_even_eq_eG {d : ℕ} {G : SimpleGraph (V d)} (S : Finset (V d)) :
    ∑ u ∈ S.filter (fun u => parity u = 0), degS G S u = eG G S := by
  unfold degS
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_sigma.mp hp
    obtain ⟨h2S, hadj⟩ := mem_nbS.mp h2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h1, h2S⟩, hadj⟩
  · intro p1 _ p2 _ h
    exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))
  · intro p hp
    obtain ⟨hpr, hadj⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_product.mp hpr
    exact ⟨⟨p.1, p.2⟩, mem_sigma.mpr ⟨h1, mem_nbS.mpr ⟨h2, hadj⟩⟩, rfl⟩

private lemma sum_deg_odd_eq_eG {d : ℕ} {G : SimpleGraph (V d)}
    (hG : G ≤ hypercube d) (S : Finset (V d)) :
    ∑ u ∈ S.filter (fun u => parity u = 1), degS G S u = eG G S := by
  unfold degS
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_sigma.mp hp
    obtain ⟨h1S, h1p⟩ := mem_filter.mp h1
    obtain ⟨h2S, hadj⟩ := mem_nbS.mp h2
    have h2p : parity p.2 = 0 := parity_eq_zero_of_adj_one (hG hadj) h1p
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨h2S, h2p⟩, h1S⟩, (G.adj_comm _ _).mp hadj⟩
  · intro p1 _ p2 _ h
    exact Sigma.ext (congrArg Prod.snd h) (heq_of_eq (congrArg Prod.fst h))
  · intro p hp
    obtain ⟨hpr, hadj⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_product.mp hpr
    obtain ⟨h1S, h1p⟩ := mem_filter.mp h1
    have h2p : parity p.2 = 1 := parity_eq_one_of_adj_zero (hG hadj) h1p
    exact ⟨⟨p.2, p.1⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨h2, h2p⟩,
      mem_nbS.mpr ⟨h1S, (G.adj_comm _ _).mp hadj⟩⟩, rfl⟩

private lemma card_deg_one_stats {d : ℕ} {G : SimpleGraph (V d)}
    (hG : G ≤ hypercube d) (S : Finset (V d))
    (hle : ∀ u ∈ S, degS G S u ≤ 1) :
    let S1 := S.filter fun u => degS G S u = 1
    (S1.filter fun u => parity u = 0).card = eG G S ∧
    (S1.filter fun u => parity u = 1).card = eG G S ∧
    S1.card = 2 * eG G S := by
  intro S1
  have h0 : (S1.filter fun u => parity u = 0).card = eG G S := by
    rw [← sum_deg_even_eq_eG (G := G) S]
    rw [show S1.filter (fun u => parity u = 0) =
      (S.filter fun u => parity u = 0).filter (fun u => degS G S u = 1) by
        ext u; simp [S1, and_comm, and_left_comm]]
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hle_u := hle u (mem_filter.mp hu).1
    split_ifs with h1 <;> omega
  have h1 : (S1.filter fun u => parity u = 1).card = eG G S := by
    rw [← sum_deg_odd_eq_eG hG S]
    rw [show S1.filter (fun u => parity u = 1) =
      (S.filter fun u => parity u = 1).filter (fun u => degS G S u = 1) by
        ext u; simp [S1, and_comm, and_left_comm]]
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hle_u := hle u (mem_filter.mp hu).1
    split_ifs with h1' <;> omega
  have hpart : S1.card = (S1.filter fun u => parity u = 0).card +
      (S1.filter fun u => parity u = 1).card := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext u
      simp only [mem_union, mem_filter]
      constructor
      · intro hu; rcases parity_eq_zero_or_one u with hp | hp <;> simp [hu, hp]
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    · rw [Finset.disjoint_left]
      intro u hu0 hu1
      exact zero_ne_one ((mem_filter.mp hu0).2.symm.trans (mem_filter.mp hu1).2)
  exact ⟨h0, h1, by omega⟩

/-! ## Core hypercube defect inequality (Fink 2019 in modular double count) -/

private lemma boundary_card_W {d : ℕ} (W : Finset (V d))
    (hW1 : ∀ v ∈ W, degS (hypercube d) W v ≤ 1) :
    let U := Finset.univ \ W
    let W1 := W.filter fun v => degS (hypercube d) W v = 1
    ((W ×ˢ U).filter fun p => (hypercube d).Adj p.1 p.2).card =
      d * (W \ W1).card + 2 * (d - 1) * eG (hypercube d) W := by
  intro U W1
  have hW1_card : W1.card = 2 * eG (hypercube d) W :=
    (card_deg_one_stats (le_refl (hypercube d)) W hW1).2.2
  have hsumW : ((W ×ˢ U).filter fun p => (hypercube d).Adj p.1 p.2).card =
      ∑ w ∈ W, degS (hypercube d) U w := by
    unfold degS
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpr, hadj⟩ := mem_filter.mp hp
      obtain ⟨hw, hu⟩ := mem_product.mp hpr
      exact mem_sigma.mpr ⟨hw, mem_nbS.mpr ⟨hu, hadj⟩⟩
    · intro p1 _ p2 _ h
      exact Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    · intro p hp
      obtain ⟨hw, hu⟩ := mem_sigma.mp hp
      obtain ⟨huU, hadj⟩ := mem_nbS.mp hu
      exact ⟨(p.1, p.2), mem_filter.mpr ⟨mem_product.mpr ⟨hw, huU⟩, hadj⟩, rfl⟩
  have hdeg_split : ∀ w ∈ W, degS (hypercube d) U w + degS (hypercube d) W w = d := by
    intro w _
    unfold degS
    rw [← card_union_of_disjoint]
    · have heq : nbS (hypercube d) U w ∪ nbS (hypercube d) W w = nbS (hypercube d) Finset.univ w := by
        ext u
        simp only [mem_union, mem_nbS, mem_sdiff, mem_univ, true_and, U]
        tauto
      rw [heq]
      exact degS_hypercube_univ w
    · rw [Finset.disjoint_left]
      intro u huU huW
      exact (mem_sdiff.mp (mem_nbS.mp huU).1).2 (mem_nbS.mp huW).1
  rw [hsumW, ← Finset.sum_sdiff (filter_subset (fun v => degS (hypercube d) W v = 1) W), add_comm]
  have hsum0 : ∑ w ∈ W \ W1, degS (hypercube d) U w = d * (W \ W1).card := by
    have : ∀ w ∈ W \ W1, degS (hypercube d) U w = d := by
      intro w hw0
      have hwW : w ∈ W := (mem_sdiff.mp hw0).1
      have hwNot1 : w ∉ W1 := (mem_sdiff.mp hw0).2
      have hle := hW1 w hwW
      have hne1 : degS (hypercube d) W w ≠ 1 := fun h => hwNot1 (mem_filter.mpr ⟨hwW, h⟩)
      have hsp := hdeg_split w hwW
      omega
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum1 : ∑ w ∈ W1, degS (hypercube d) U w = (d - 1) * (2 * eG (hypercube d) W) := by
    have : ∀ w ∈ W1, degS (hypercube d) U w = d - 1 := by
      intro w hw1
      have hwW := (mem_filter.mp hw1).1
      have h1 := (mem_filter.mp hw1).2
      have hsp := hdeg_split w hwW
      omega
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, hW1_card, mul_comm]
  rw [hsum0, hsum1]
  ring

private lemma pair_adj_W_bound {d : ℕ}
    (W : Finset (V d)) (x : V d) (j : Fin d)
    (hx : x ∉ W) (hy : flip x j ∉ W) :
    degS (hypercube d) W x + degS (hypercube d) W (flip x j) ≤
    (d - 1) + ((Finset.univ.erase j).filter fun i => flip x i ∈ W ∧ flip (flip x j) i ∈ W).card := by
  have hdx : degS (hypercube d) W x =
      ((Finset.univ.erase j).filter fun i => flip x i ∈ W).card := by
    unfold degS
    refine Finset.card_bij (fun w hw => (adj_iff_exists_flip.mp (mem_nbS.mp hw).2).choose) ?_ ?_ ?_
    · intro w hw
      have hwW := (mem_nbS.mp hw).1
      have heq := (adj_iff_exists_flip.mp (mem_nbS.mp hw).2).choose_spec
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_, mem_univ _⟩, heq ▸ hwW⟩
      intro hjeq
      exact hy ((heq.trans (by rw [hjeq])) ▸ hwW)
    · intro w1 hw1 w2 hw2 heq
      have h1 := (adj_iff_exists_flip.mp (mem_nbS.mp hw1).2).choose_spec
      have h2 := (adj_iff_exists_flip.mp (mem_nbS.mp hw2).2).choose_spec
      rw [h1, h2, heq]
    · intro i hi
      have hfiW : flip x i ∈ W := (mem_filter.mp hi).2
      have hadj : (hypercube d).Adj x (flip x i) := adj_iff_exists_flip.mpr ⟨i, rfl⟩
      refine ⟨flip x i, mem_nbS.mpr ⟨hfiW, hadj⟩, ?_⟩
      exact flip_inj_coord (adj_iff_exists_flip.mp hadj).choose_spec.symm
  have hdy : degS (hypercube d) W (flip x j) =
      ((Finset.univ.erase j).filter fun i => flip (flip x j) i ∈ W).card := by
    unfold degS
    refine Finset.card_bij (fun w hw => (adj_iff_exists_flip.mp (mem_nbS.mp hw).2).choose) ?_ ?_ ?_
    · intro w hw
      have hwW := (mem_nbS.mp hw).1
      have heq := (adj_iff_exists_flip.mp (mem_nbS.mp hw).2).choose_spec
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_, mem_univ _⟩, heq ▸ hwW⟩
      intro hjeq
      have hwx : w = x := by rw [heq, hjeq, flip_flip]
      exact hx (hwx ▸ hwW)
    · intro w1 hw1 w2 hw2 heq
      have h1 := (adj_iff_exists_flip.mp (mem_nbS.mp hw1).2).choose_spec
      have h2 := (adj_iff_exists_flip.mp (mem_nbS.mp hw2).2).choose_spec
      rw [h1, h2, heq]
    · intro i hi
      have hfiW : flip (flip x j) i ∈ W := (mem_filter.mp hi).2
      have hadj : (hypercube d).Adj (flip x j) (flip (flip x j) i) := adj_iff_exists_flip.mpr ⟨i, rfl⟩
      refine ⟨flip (flip x j) i, mem_nbS.mpr ⟨hfiW, hadj⟩, ?_⟩
      exact flip_inj_coord (adj_iff_exists_flip.mp hadj).choose_spec.symm
  rw [hdx, hdy]
  let I := Finset.univ.erase j
  let P1 := I.filter fun i => flip x i ∈ W
  let P2 := I.filter fun i => flip (flip x j) i ∈ W
  have hinter : P1 ∩ P2 = I.filter fun i => flip x i ∈ W ∧ flip (flip x j) i ∈ W := by
    ext i
    simp only [P1, P2, mem_inter, mem_filter]
    tauto
  have hunion : P1 ∪ P2 ⊆ I := union_subset (filter_subset _ _) (filter_subset _ _)
  have hcard_I : I.card = d - 1 := by
    simp [I, card_erase_of_mem (mem_univ _), Fintype.card_fin]
  have hci := Finset.card_union_add_card_inter P1 P2
  have hle_I := card_le_card hunion
  rw [hinter] at hci
  change P1.card + P2.card ≤ (d - 1) + (I.filter fun i => flip x i ∈ W ∧ flip (flip x j) i ∈ W).card
  omega

private lemma boundary_card_U_bound {d : ℕ} (hd : 2 ≤ d)
    (M₀ : SimpleGraph (V d))
    (hM_le : M₀ ≤ hypercube d)
    (hM_deg : ∀ v : V d, degS M₀ Finset.univ v ≤ 1)
    (W : Finset (V d))
    (hW1 : ∀ v ∈ W, degS (hypercube d) W v ≤ 1) :
    let U := Finset.univ \ W
    let U1 := U.filter fun u => degS M₀ U u = 1
    ∃ S : ℕ, S ≤ (d - 1) * eG M₀ U ∧ S ≤ (d - 1) * eG (hypercube d) W ∧
      ((W ×ˢ U).filter fun p => (hypercube d).Adj p.1 p.2).card ≤
        d * (U \ U1).card + (d - 1) * eG M₀ U + S := by
  intro U U1
  let U0 := U \ U1
  let m := eG M₀ U
  let k1 := eG (hypercube d) W
  have hM_deg_U : ∀ u ∈ U, degS M₀ U u ≤ 1 := fun u _ =>
    (degS_mono M₀ (subset_univ U) u).trans (hM_deg u)
  have hU_stats := card_deg_one_stats hM_le U hM_deg_U
  let U1A := U1.filter fun u => parity u = 0
  let U1B := U1.filter fun u => parity u = 1
  have hU1A_card : U1A.card = m := hU_stats.1
  have hU1B_card : U1B.card = m := hU_stats.2.1
  let W1 := W.filter fun v => degS (hypercube d) W v = 1
  let W1B := W1.filter fun w => parity w = 1
  have hW1B_card : W1B.card = k1 := (card_deg_one_stats (le_refl (hypercube d)) W hW1).2.1
  have hBord_U : ((W ×ˢ U).filter fun p => (hypercube d).Adj p.1 p.2).card =
      ∑ u ∈ U, degS (hypercube d) W u := by
    unfold degS
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpr, hadj⟩ := mem_filter.mp hp
      obtain ⟨hw, hu⟩ := mem_product.mp hpr
      exact mem_sigma.mpr ⟨hu, mem_nbS.mpr ⟨hw, ((hypercube d).adj_comm _ _).mp hadj⟩⟩
    · intro p1 _ p2 _ h
      exact Prod.ext (eq_of_heq (Sigma.mk.inj_iff.mp h).2) (congrArg Sigma.fst h)
    · intro p hp
      obtain ⟨hu, hw⟩ := mem_sigma.mp hp
      obtain ⟨hwW, hadj⟩ := mem_nbS.mp hw
      exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_product.mpr ⟨hwW, hu⟩,
        ((hypercube d).adj_comm _ _).mp hadj⟩, rfl⟩
  have hU0_bound : ∑ u ∈ U0, degS (hypercube d) W u ≤ d * U0.card := by
    calc ∑ u ∈ U0, degS (hypercube d) W u
        ≤ ∑ _u ∈ U0, d := Finset.sum_le_sum fun u _ =>
          (degS_mono (hypercube d) (subset_univ W) u).trans (degS_hypercube_univ u).le
      _ = d * U0.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hex_mdir : ∀ x ∈ U1A, ∃ j : Fin d, flip x j ∈ U ∧ M₀.Adj x (flip x j) := by
    intro x hx
    have h1 : degS M₀ U x = 1 := (mem_filter.mp (mem_filter.mp hx).1).2
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by unfold degS at h1; omega : 0 < (nbS M₀ U x).card)
    obtain ⟨hyU, hadj⟩ := mem_nbS.mp hy
    obtain ⟨j, rfl⟩ := adj_iff_exists_flip.mp (hM_le hadj)
    exact ⟨j, hyU, hadj⟩
  let mdir : V d → Fin d := fun x =>
    if hx : x ∈ U1A then (hex_mdir x hx).choose else ⟨0, by omega⟩
  have hmdir_spec : ∀ x ∈ U1A, flip x (mdir x) ∈ U ∧ M₀.Adj x (flip x (mdir x)) := fun x hx => by
    simpa [mdir, hx] using (hex_mdir x hx).choose_spec
  let partner : V d → V d := fun x => flip x (mdir x)
  have hpartner_inj : Set.InjOn partner (U1A : Set (V d)) := by
    intro x1 hx1 x2 hx2 heq
    have h1 := (hmdir_spec x1 hx1).2
    have h2 := (hmdir_spec x2 hx2).2
    change M₀.Adj x2 (partner x2) at h2
    rw [← heq] at h2
    have hle : (nbS M₀ Finset.univ (partner x1)).card ≤ 1 := hM_deg (partner x1)
    have h1' : x1 ∈ nbS M₀ Finset.univ (partner x1) :=
      mem_nbS.mpr ⟨mem_univ _, (M₀.adj_comm _ _).mp h1⟩
    have h2' : x2 ∈ nbS M₀ Finset.univ (partner x1) :=
      mem_nbS.mpr ⟨mem_univ _, (M₀.adj_comm _ _).mp h2⟩
    exact Finset.card_le_one.mp hle x1 h1' x2 h2'
  have hpartner_img : U1A.image partner = U1B := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨hyU, hadj⟩ := hmdir_spec x hx
      have hxU : x ∈ U := (mem_filter.mp (mem_filter.mp hx).1).1
      have hyp : parity (partner x) = 1 :=
        parity_eq_one_of_adj_zero (hM_le hadj) (mem_filter.mp hx).2
      have hpos : 0 < degS M₀ U (partner x) :=
        Finset.card_pos.mpr ⟨x, mem_nbS.mpr ⟨hxU, (M₀.adj_comm _ _).mp hadj⟩⟩
      have hle := hM_deg_U (partner x) hyU
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hyU, by omega⟩, hyp⟩
    · rw [card_image_of_injOn hpartner_inj, hU1A_card, hU1B_card]
  have hU1_pair_sum : ∑ u ∈ U1, degS (hypercube d) W u =
      ∑ x ∈ U1A, (degS (hypercube d) W x + degS (hypercube d) W (flip x (mdir x))) := by
    have hsplit : U1 = U1A ∪ U1B := by
      ext u; simp only [U1A, U1B, mem_union, mem_filter]
      constructor
      · intro hu; rcases parity_eq_zero_or_one u with hp | hp <;> simp [hu, hp]
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    have hdisj : Disjoint U1A U1B := by
      rw [Finset.disjoint_left]; intro u h0 h1
      exact zero_ne_one ((mem_filter.mp h0).2.symm.trans (mem_filter.mp h1).2)
    rw [hsplit, Finset.sum_union hdisj, ← hpartner_img,
      Finset.sum_image (fun x1 hx1 x2 hx2 h => hpartner_inj hx1 hx2 h), ← Finset.sum_add_distrib]
  let C : V d → Finset (Fin d) := fun x =>
    (Finset.univ.erase (mdir x)).filter fun i => flip x i ∈ W ∧ flip (flip x (mdir x)) i ∈ W
  let S := ∑ x ∈ U1A, (C x).card
  have hU1_bound : ∑ u ∈ U1, degS (hypercube d) W u ≤ (d - 1) * m + S := by
    rw [hU1_pair_sum]
    calc ∑ x ∈ U1A, (degS (hypercube d) W x + degS (hypercube d) W (flip x (mdir x)))
        ≤ ∑ x ∈ U1A, ((d - 1) + (C x).card) := Finset.sum_le_sum fun x hx =>
          pair_adj_W_bound W x (mdir x)
            (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hx).1).1).2
            (mem_sdiff.mp (hmdir_spec x hx).1).2
      _ = (∑ _x ∈ U1A, (d - 1)) + S := Finset.sum_add_distrib
      _ = (d - 1) * m + S := by rw [Finset.sum_const, smul_eq_mul, hU1A_card, mul_comm]
  have hS_le_m : S ≤ (d - 1) * m := by
    calc S ≤ ∑ _x ∈ U1A, (d - 1) := Finset.sum_le_sum fun x _ => by
          have hc : (C x).card ≤ (Finset.univ.erase (mdir x)).card :=
            card_le_card (filter_subset _ _)
          have he : (Finset.univ.erase (mdir x)).card = d - 1 := by
            rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
          omega
      _ = (d - 1) * m := by rw [Finset.sum_const, smul_eq_mul, hU1A_card, mul_comm]
  have hex_wdir : ∀ w ∈ W1B, ∃ j : Fin d, flip w j ∈ W := by
    intro w hw
    have h1 : degS (hypercube d) W w = 1 := (mem_filter.mp (mem_filter.mp hw).1).2
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by unfold degS at h1; omega : 0 < (nbS (hypercube d) W w).card)
    obtain ⟨j, rfl⟩ := adj_iff_exists_flip.mp (mem_nbS.mp hv).2
    exact ⟨j, (mem_nbS.mp hv).1⟩
  let wdir : V d → Fin d := fun w =>
    if hw : w ∈ W1B then (hex_wdir w hw).choose else ⟨0, by omega⟩
  have hwdir_mem : ∀ w ∈ W1B, flip w (wdir w) ∈ W := fun w hw => by
    simpa [wdir, hw] using (hex_wdir w hw).choose_spec
  have hS_le_k1 : S ≤ (d - 1) * k1 := by
    have hS_sig : S = (U1A.sigma C).card := (Finset.card_sigma U1A C).symm
    have hT_sig : (W1B.sigma fun w => Finset.univ.erase (wdir w)).card = (d - 1) * k1 := by
      rw [Finset.card_sigma]
      have : ∀ w ∈ W1B, (Finset.univ.erase (wdir w)).card = d - 1 := fun w _ => by
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, hW1B_card, mul_comm]
    rw [hS_sig, ← hT_sig]
    refine Finset.card_le_card_of_injOn
      (fun p : Σ _ : V d, Fin d => (⟨flip p.1 p.2, p.2⟩ : Σ _ : V d, Fin d)) ?_ ?_
    · intro p hp
      obtain ⟨hx, hiC⟩ := mem_sigma.mp hp
      obtain ⟨hi_er, hfxW, hfyW⟩ := mem_filter.mp hiC
      have hi_ne : p.2 ≠ mdir p.1 := (mem_erase.mp hi_er).1
      have hxp : parity p.1 = 0 := (mem_filter.mp hx).2
      have hwp : parity (flip p.1 p.2) = 1 := by rw [parity_flip, hxp, zero_add]
      have hflip_w : flip (flip p.1 p.2) (mdir p.1) ∈ W := by
        rw [flip_comm p.1 hi_ne]; exact hfyW
      have hadj_w : (hypercube d).Adj (flip p.1 p.2) (flip (flip p.1 p.2) (mdir p.1)) :=
        adj_iff_exists_flip.mpr ⟨mdir p.1, rfl⟩
      have hpos_w : 0 < degS (hypercube d) W (flip p.1 p.2) :=
        Finset.card_pos.mpr ⟨_, mem_nbS.mpr ⟨hflip_w, hadj_w⟩⟩
      have hle_w : degS (hypercube d) W (flip p.1 p.2) ≤ 1 := hW1 (flip p.1 p.2) hfxW
      have hwB : flip p.1 p.2 ∈ W1B :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨hfxW, by omega⟩, hwp⟩
      have hwdir_eq : wdir (flip p.1 p.2) = mdir p.1 := by
        have hmem1 : flip (flip p.1 p.2) (wdir (flip p.1 p.2)) ∈ nbS (hypercube d) W (flip p.1 p.2) :=
          mem_nbS.mpr ⟨hwdir_mem _ hwB, adj_iff_exists_flip.mpr ⟨_, rfl⟩⟩
        have hmem2 : flip (flip p.1 p.2) (mdir p.1) ∈ nbS (hypercube d) W (flip p.1 p.2) :=
          mem_nbS.mpr ⟨hflip_w, hadj_w⟩
        exact flip_inj_coord (Finset.card_le_one.mp hle_w _ hmem1 _ hmem2)
      exact mem_sigma.mpr ⟨hwB, mem_erase.mpr ⟨by rw [hwdir_eq]; exact hi_ne, mem_univ _⟩⟩
    · intro p1 _ p2 _ heq
      have hi : p1.2 = p2.2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      have hf : flip p1.1 p1.2 = flip p2.1 p2.2 := congrArg Sigma.fst heq
      rw [hi] at hf
      exact Sigma.ext (flip_inj_vert hf) (heq_of_eq hi)
  refine ⟨S, hS_le_m, hS_le_k1, ?_⟩
  have htot := Nat.add_le_add hU0_bound hU1_bound
  rw [Finset.sum_sdiff (filter_subset (fun u => degS M₀ U u = 1) U), ← hBord_U] at htot
  simpa [add_assoc] using htot

private lemma phi_nonneg_of_max_deg_le_one {d : ℕ} (hd : 2 ≤ d)
    (M₀ : SimpleGraph (V d))
    (hM_le : M₀ ≤ hypercube d)
    (hM_deg : ∀ v : V d, degS M₀ Finset.univ v ≤ 1)
    (W : Finset (V d))
    (hW1 : ∀ v ∈ W, degS (hypercube d) W v ≤ 1) :
    eG M₀ (Finset.univ \ W) + W.card ≤ eG (hypercube d) W + (Finset.univ \ W).card := by
  let U := Finset.univ \ W
  let W1 := W.filter fun v => degS (hypercube d) W v = 1
  let k0 := (W \ W1).card
  let k1 := eG (hypercube d) W
  have hW_card : W.card = k0 + 2 * k1 := by
    have h1 : W1.card = 2 * k1 := (card_deg_one_stats (le_refl (hypercube d)) W hW1).2.2
    have h2 : k0 + W1.card = W.card :=
      card_sdiff_add_card_eq_card (filter_subset (fun v => degS (hypercube d) W v = 1) W)
    omega
  let U1 := U.filter fun u => degS M₀ U u = 1
  let u0 := (U \ U1).card
  let m := eG M₀ U
  have hM_deg_U : ∀ u ∈ U, degS M₀ U u ≤ 1 := fun u _ =>
    (degS_mono M₀ (subset_univ U) u).trans (hM_deg u)
  have hU_card : U.card = u0 + 2 * m := by
    have h1 : U1.card = 2 * m := (card_deg_one_stats hM_le U hM_deg_U).2.2
    have h2 : u0 + U1.card = U.card :=
      card_sdiff_add_card_eq_card (filter_subset (fun u => degS M₀ U u = 1) U)
    omega
  suffices hgoal : k0 + k1 ≤ u0 + m by
    change m + W.card ≤ k1 + U.card
    omega
  have hBW := boundary_card_W W hW1
  obtain ⟨S, hSm, hSk1, hBU⟩ := boundary_card_U_bound hd M₀ hM_le hM_deg W hW1
  have hSm' : S ≤ (d - 1) * m := hSm
  have hSk1' : S ≤ (d - 1) * k1 := hSk1
  have hmain : d * k0 + 2 * (d - 1) * k1 ≤ d * u0 + (d - 1) * m + S := by
    change ((W ×ˢ U).filter fun p => (hypercube d).Adj p.1 p.2).card = d * k0 + 2 * (d - 1) * k1 at hBW
    change ((W ×ˢ U).filter fun p => (hypercube d).Adj p.1 p.2).card ≤ d * u0 + (d - 1) * m + S at hBU
    omega
  have hdm : d - 1 + 1 = d := by omega
  by_cases hkm : k1 ≤ m
  · have h1 : d * k0 + (d - 1) * k1 ≤ d * u0 + (d - 1) * m := by
      have : (d - 1) * k1 + (d - 1) * k1 = 2 * (d - 1) * k1 := by ring
      omega
    have h2 : d * (k0 + k1) ≤ d * (u0 + m) := by
      have hL : d * (k0 + k1) = d * k0 + (d - 1) * k1 + k1 := by
        calc d * (k0 + k1) = d * k0 + d * k1 := by ring
          _ = d * k0 + ((d - 1) + 1) * k1 := by rw [hdm]
          _ = d * k0 + (d - 1) * k1 + k1 := by ring
      have hR : d * (u0 + m) = d * u0 + (d - 1) * m + m := by
        calc d * (u0 + m) = d * u0 + d * m := by ring
          _ = d * u0 + ((d - 1) + 1) * m := by rw [hdm]
          _ = d * u0 + (d - 1) * m + m := by ring
      omega
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  · have h1 : d * k0 + 2 * (d - 1) * k1 ≤ d * u0 + 2 * (d - 1) * m := by
      have : (d - 1) * m + (d - 1) * m = 2 * (d - 1) * m := by ring
      omega
    have hge : d * (k1 - m) ≤ 2 * (d - 1) * (k1 - m) :=
      Nat.mul_le_mul_right (k1 - m) (by omega : d ≤ 2 * (d - 1))
    have hsplit_k1 : k1 = m + (k1 - m) := by omega
    have h2 : d * (k0 + k1) ≤ d * (u0 + m) := by
      have hL : 2 * (d - 1) * k1 = 2 * (d - 1) * m + 2 * (d - 1) * (k1 - m) := by
        conv_lhs => rw [hsplit_k1]
        ring
      have hR : d * (k0 + k1) = d * k0 + d * m + d * (k1 - m) := by
        conv_lhs => rw [hsplit_k1]
        ring
      have hR2 : d * (u0 + m) = d * u0 + d * m := by ring
      omega
    exact Nat.le_of_mul_le_mul_left h2 (by omega)

/-- Strong induction on `W.card` reduces arbitrary `W` to max-degree `≤ 1` sets. -/
private lemma phi_nonneg {d : ℕ} (hd : 2 ≤ d)
    (M₀ : SimpleGraph (V d))
    (hM_le : M₀ ≤ hypercube d)
    (hM_deg : ∀ v : V d, degS M₀ Finset.univ v ≤ 1)
    (W : Finset (V d)) :
    eG M₀ (Finset.univ \ W) + W.card ≤ eG (hypercube d) W + (Finset.univ \ W).card := by
  induction hn : W.card using Nat.strong_induction_on generalizing W with
  | _ n ih =>
    by_cases hex : ∃ v ∈ W, 2 ≤ degS (hypercube d) W v
    · obtain ⟨v, hvW, hdeg2⟩ := hex
      have hcardW' : (W.erase v).card + 1 = W.card := card_erase_add_one hvW
      have hih := ih (W.erase v).card (by omega) (W.erase v) rfl
      have heW := eG_erase (le_refl (hypercube d)) hvW
      have hUsub : Finset.univ \ W ⊆ Finset.univ \ W.erase v :=
        sdiff_subset_sdiff (subset_refl _) (erase_subset _ _)
      have heM : eG M₀ (Finset.univ \ W) ≤ eG M₀ (Finset.univ \ W.erase v) := eG_mono M₀ hUsub
      have hUcard : (Finset.univ \ W.erase v).card = (Finset.univ \ W).card + 1 := by
        have h1 := card_sdiff_add_card_eq_card (subset_univ W)
        have h2 := card_sdiff_add_card_eq_card (subset_univ (W.erase v))
        omega
      omega
    · push Not at hex
      rw [← hn]
      exact phi_nonneg_of_max_deg_le_one hd M₀ hM_le hM_deg W
        (fun v hv => Nat.lt_succ_iff.mp (hex v hv))

/-! ## Bridging `phi_nonneg` to the bipartite cut condition and 2-factor construction -/

private lemma card_even_eq_card_odd {d : ℕ} (hd : 2 ≤ d) :
    Fintype.card {v : V d // parity v = 0} = Fintype.card {v : V d // parity v = 1} := by
  let e : {v : V d // parity v = 0} ≃ {v : V d // parity v = 1} :=
    { toFun := fun a => ⟨flip a.1 ⟨0, by omega⟩, by rw [parity_flip, a.2, zero_add]⟩
      invFun := fun b => ⟨flip b.1 ⟨0, by omega⟩, by rw [parity_flip, b.2]; decide⟩
      left_inv := fun a => Subtype.ext (flip_flip a.1 _)
      right_inv := fun b => Subtype.ext (flip_flip b.1 _) }
  exact Fintype.card_congr e

private lemma eG_union_even_odd {d : ℕ} (G : SimpleGraph (V d)) (hG : G ≤ hypercube d)
    (X : Finset {v : V d // parity v = 0})
    (Y : Finset {v : V d // parity v = 1}) :
    eG G (X.image Subtype.val ∪ Y.image Subtype.val) =
      ((X ×ˢ Y).filter fun p => G.Adj p.1.1 p.2.1).card := by
  unfold eG
  refine Finset.card_bij
    (fun p hp => (⟨p.1, (mem_filter.mp (mem_product.mp (mem_filter.mp hp).1).1).2⟩,
      ⟨p.2, parity_eq_one_of_adj_zero (hG (mem_filter.mp hp).2)
        (mem_filter.mp (mem_product.mp (mem_filter.mp hp).1).1).2⟩)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hpr, hadj⟩ := mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := mem_product.mp hpr
    obtain ⟨hp1S, hp1p⟩ := mem_filter.mp hp1
    have hp2p := parity_eq_one_of_adj_zero (hG hadj) hp1p
    have h1X : (⟨p.1, hp1p⟩ : {v : V d // parity v = 0}) ∈ X := by
      rcases mem_union.mp hp1S with hX | hY
      · obtain ⟨a, haX, hEq⟩ := mem_image.mp hX
        exact (Subtype.ext hEq : a = ⟨p.1, hp1p⟩) ▸ haX
      · obtain ⟨b, _, hEq⟩ := mem_image.mp hY
        exact (zero_ne_one (hp1p.symm.trans (hEq ▸ b.2))).elim
    have h2Y : (⟨p.2, hp2p⟩ : {v : V d // parity v = 1}) ∈ Y := by
      rcases mem_union.mp hp2 with hX | hY
      · obtain ⟨a, _, hEq⟩ := mem_image.mp hX
        exact (zero_ne_one (a.2.symm.trans (hEq ▸ hp2p))).elim
      · obtain ⟨b, hbY, hEq⟩ := mem_image.mp hY
        exact (Subtype.ext hEq : b = ⟨p.2, hp2p⟩) ▸ hbY
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h1X, h2Y⟩, hadj⟩
  · intro p1 _ p2 _ h
    exact Prod.ext (congrArg Subtype.val (congrArg Prod.fst h))
      (congrArg Subtype.val (congrArg Prod.snd h))
  · intro q hq
    obtain ⟨hpr, hadj⟩ := mem_filter.mp hq
    obtain ⟨h1X, h2Y⟩ := mem_product.mp hpr
    refine ⟨(q.1.1, q.2.1), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_union_left _ (mem_image.mpr ⟨q.1, h1X, rfl⟩), q.1.2⟩,
       mem_union_right _ (mem_image.mpr ⟨q.2, h2Y, rfl⟩)⟩, hadj⟩, ?_⟩
    exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

private lemma sum_deg_M_X {d : ℕ} (M₀ : SimpleGraph (V d)) (hM_le : M₀ ≤ hypercube d)
    (X : Finset {v : V d // parity v = 0}) (Y : Finset {v : V d // parity v = 1}) :
    ∑ a ∈ X, degS M₀ Finset.univ a.1 =
      ((X ×ˢ Y).filter fun p => M₀.Adj p.1.1 p.2.1).card +
      ((X ×ˢ (Finset.univ \ Y)).filter fun p => M₀.Adj p.1.1 p.2.1).card := by
  have htot : ∑ a ∈ X, degS M₀ Finset.univ a.1 =
      ((X ×ˢ (Finset.univ : Finset {v : V d // parity v = 1})).filter fun p =>
        M₀.Adj p.1.1 p.2.1).card := by
    unfold degS
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p hp => (p.1, ⟨p.2, parity_eq_one_of_adj_zero
      (hM_le (mem_nbS.mp (mem_sigma.mp hp).2).2) p.1.2⟩)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨haX, hu⟩ := mem_sigma.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨haX, mem_univ _⟩, (mem_nbS.mp hu).2⟩
    · intro p1 _ p2 _ h
      exact Sigma.ext (congrArg Prod.fst h)
        (heq_of_eq (congrArg Subtype.val (congrArg Prod.snd h)))
    · intro q hq
      obtain ⟨hpr, hadj⟩ := mem_filter.mp hq
      refine ⟨⟨q.1, q.2.1⟩, mem_sigma.mpr ⟨(mem_product.mp hpr).1,
        mem_nbS.mpr ⟨mem_univ _, hadj⟩⟩, ?_⟩
      exact Prod.ext rfl (Subtype.ext rfl)
  rw [htot, ← card_union_of_disjoint]
  · congr 1
    ext p
    simp only [mem_union, mem_filter, mem_product, mem_univ, and_true, mem_sdiff, true_and]
    tauto
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (mem_sdiff.mp (mem_product.mp (mem_filter.mp hp2).1).2).2
      (mem_product.mp (mem_filter.mp hp1).1).2

private lemma sum_deg_M_Y {d : ℕ} (M₀ : SimpleGraph (V d)) (hM_le : M₀ ≤ hypercube d)
    (X : Finset {v : V d // parity v = 0}) (Y : Finset {v : V d // parity v = 1}) :
    ∑ b ∈ Y, degS M₀ Finset.univ b.1 =
      ((X ×ˢ Y).filter fun p => M₀.Adj p.1.1 p.2.1).card +
      (((Finset.univ \ X) ×ˢ Y).filter fun p => M₀.Adj p.1.1 p.2.1).card := by
  have htot : ∑ b ∈ Y, degS M₀ Finset.univ b.1 =
      (((Finset.univ : Finset {v : V d // parity v = 0}) ×ˢ Y).filter fun p =>
        M₀.Adj p.1.1 p.2.1).card := by
    unfold degS
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p hp => (⟨p.2, parity_eq_zero_of_adj_one
      (hM_le (mem_nbS.mp (mem_sigma.mp hp).2).2) p.1.2⟩, p.1)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hbY, hu⟩ := mem_sigma.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, hbY⟩,
        (M₀.adj_comm _ _).mp (mem_nbS.mp hu).2⟩
    · intro p1 _ p2 _ h
      exact Sigma.ext (congrArg Prod.snd h)
        (heq_of_eq (congrArg Subtype.val (congrArg Prod.fst h)))
    · intro q hq
      obtain ⟨hpr, hadj⟩ := mem_filter.mp hq
      refine ⟨⟨q.2, q.1.1⟩, mem_sigma.mpr ⟨(mem_product.mp hpr).2,
        mem_nbS.mpr ⟨mem_univ _, (M₀.adj_comm _ _).mp hadj⟩⟩, ?_⟩
      exact Prod.ext (Subtype.ext rfl) rfl
  rw [htot, ← card_union_of_disjoint]
  · congr 1
    ext p
    simp only [mem_union, mem_filter, mem_product, mem_univ, true_and, mem_sdiff]
    tauto
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (mem_sdiff.mp (mem_product.mp (mem_filter.mp hp2).1).1).2
      (mem_product.mp (mem_filter.mp hp1).1).1

private def E_rem {d : ℕ} (M₀ : SimpleGraph (V d))
    (a : {v : V d // parity v = 0}) (b : {v : V d // parity v = 1}) : Prop :=
  (hypercube d).Adj a.1 b.1 ∧ ¬ M₀.Adj a.1 b.1

private lemma cut_condition_of_matching {d : ℕ} (hd : 2 ≤ d)
    (M₀ : SimpleGraph (V d))
    (hM_le : M₀ ≤ hypercube d)
    (hM_deg : ∀ v : V d, degS M₀ Finset.univ v ≤ 1)
    (X : Finset {v : V d // parity v = 0})
    (Y : Finset {v : V d // parity v = 1}) :
    ∑ a ∈ X, (2 - degS M₀ Finset.univ a.1) ≤
      (∑ b ∈ Y, (2 - degS M₀ Finset.univ b.1)) +
        ((X ×ˢ (Finset.univ \ Y)).filter fun p => E_rem M₀ p.1 p.2).card := by
  let A := {v : V d // parity v = 0}
  let B := {v : V d // parity v = 1}
  have hcardAB : Fintype.card A = Fintype.card B := card_even_eq_card_odd hd
  let BY : Finset B := Finset.univ \ Y
  let AX : Finset A := Finset.univ \ X
  let W : Finset (V d) := X.image Subtype.val ∪ BY.image Subtype.val
  let U : Finset (V d) := Finset.univ \ W
  have hdisjW : Disjoint (X.image Subtype.val) (BY.image Subtype.val) := by
    rw [Finset.disjoint_left]
    intro v hvX hvBY
    obtain ⟨a, _, rfl⟩ := mem_image.mp hvX
    obtain ⟨b, _, hEq⟩ := mem_image.mp hvBY
    exact zero_ne_one (a.2.symm.trans (hEq ▸ b.2))
  have hW_card : W.card = X.card + BY.card := by
    rw [card_union_of_disjoint hdisjW,
      card_image_of_injective _ Subtype.val_injective,
      card_image_of_injective _ Subtype.val_injective]
  have hU_eq : U = AX.image Subtype.val ∪ Y.image Subtype.val := by
    ext v
    simp only [U, W, AX, BY, mem_sdiff, mem_univ, true_and, mem_union, mem_image, not_or]
    constructor
    · intro ⟨hnX, hnBY⟩
      rcases parity_eq_zero_or_one v with hv0 | hv1
      · left; exact ⟨⟨v, hv0⟩, fun h => hnX ⟨⟨v, hv0⟩, h, rfl⟩, rfl⟩
      · right; refine ⟨⟨v, hv1⟩, ?_, rfl⟩
        by_contra hnotY; exact hnBY ⟨⟨v, hv1⟩, hnotY, rfl⟩
    · rintro (⟨a, haAX, rfl⟩ | ⟨b, hbY, rfl⟩)
      · constructor
        · rintro ⟨a', ha'X, hEq⟩; exact haAX ((Subtype.ext hEq : a' = a) ▸ ha'X)
        · rintro ⟨b', _, hEq⟩; exact zero_ne_one (a.2.symm.trans (hEq ▸ b'.2))
      · constructor
        · rintro ⟨a', _, hEq⟩; exact zero_ne_one (a'.2.symm.trans (hEq.symm ▸ b.2))
        · rintro ⟨b', hb'BY, hEq⟩; exact hb'BY ((Subtype.ext hEq.symm : b = b') ▸ hbY)
  have hdisjU : Disjoint (AX.image Subtype.val) (Y.image Subtype.val) := by
    rw [Finset.disjoint_left]
    intro v hvAX hvY
    obtain ⟨a, _, rfl⟩ := mem_image.mp hvAX
    obtain ⟨b, _, hEq⟩ := mem_image.mp hvY
    exact zero_ne_one (a.2.symm.trans (hEq ▸ b.2))
  have hU_card : U.card = AX.card + Y.card := by
    rw [hU_eq, card_union_of_disjoint hdisjU,
      card_image_of_injective _ Subtype.val_injective,
      card_image_of_injective _ Subtype.val_injective]
  have hAX_card : AX.card + X.card = Fintype.card A := by
    simpa [AX] using card_sdiff_add_card_eq_card (subset_univ X)
  have hBY_card : BY.card + Y.card = Fintype.card B := by
    simpa [BY] using card_sdiff_add_card_eq_card (subset_univ Y)
  have heQW : eG (hypercube d) W = ((X ×ˢ BY).filter fun p => (hypercube d).Adj p.1.1 p.2.1).card :=
    eG_union_even_odd (hypercube d) (le_refl _) X BY
  have heMU : eG M₀ U = ((AX ×ˢ Y).filter fun p => M₀.Adj p.1.1 p.2.1).card := by
    rw [hU_eq]; exact eG_union_even_odd M₀ hM_le AX Y
  have hE_split : ((X ×ˢ BY).filter fun p => E_rem M₀ p.1 p.2).card +
      ((X ×ˢ BY).filter fun p => M₀.Adj p.1.1 p.2.1).card = eG (hypercube d) W := by
    rw [heQW, ← card_union_of_disjoint]
    · congr 1
      ext p
      simp only [mem_union, mem_filter]
      simp only [E_rem]
      constructor
      · rintro (⟨hpr, hQ, _⟩ | ⟨hpr, hMp⟩)
        · exact ⟨hpr, hQ⟩
        · exact ⟨hpr, hM_le hMp⟩
      · rintro ⟨hpr, hQ⟩
        by_cases hMp : M₀.Adj p.1.1 p.2.1
        · exact Or.inr ⟨hpr, hMp⟩
        · exact Or.inl ⟨hpr, hQ, hMp⟩
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (mem_filter.mp hp1).2.2 (mem_filter.mp hp2).2
  have hX_sum : ∑ a ∈ X, (2 - degS M₀ Finset.univ a.1) +
      ((X ×ˢ Y).filter fun p => M₀.Adj p.1.1 p.2.1).card +
      ((X ×ˢ BY).filter fun p => M₀.Adj p.1.1 p.2.1).card = 2 * X.card := by
    have h2X : ∑ a ∈ X, ((2 - degS M₀ Finset.univ a.1) + degS M₀ Finset.univ a.1) = 2 * X.card := by
      have hpt : ∀ a ∈ X, (2 - degS M₀ Finset.univ a.1) + degS M₀ Finset.univ a.1 = 2 := fun a _ => by
        have := hM_deg a.1; omega
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [Finset.sum_add_distrib, sum_deg_M_X M₀ hM_le X Y, ← add_assoc] at h2X
    exact h2X
  have hY_sum : ∑ b ∈ Y, (2 - degS M₀ Finset.univ b.1) +
      ((X ×ˢ Y).filter fun p => M₀.Adj p.1.1 p.2.1).card +
      ((AX ×ˢ Y).filter fun p => M₀.Adj p.1.1 p.2.1).card = 2 * Y.card := by
    have h2Y : ∑ b ∈ Y, ((2 - degS M₀ Finset.univ b.1) + degS M₀ Finset.univ b.1) = 2 * Y.card := by
      have hpt : ∀ b ∈ Y, (2 - degS M₀ Finset.univ b.1) + degS M₀ Finset.univ b.1 = 2 := fun b _ => by
        have := hM_deg b.1; omega
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [Finset.sum_add_distrib, sum_deg_M_Y M₀ hM_le X Y, ← add_assoc] at h2Y
    exact h2Y
  have hphi : eG M₀ U + W.card ≤ eG (hypercube d) W + U.card := phi_nonneg hd M₀ hM_le hM_deg W
  change ∑ a ∈ X, (2 - degS M₀ Finset.univ a.1) ≤
    (∑ b ∈ Y, (2 - degS M₀ Finset.univ b.1)) +
      ((X ×ˢ BY).filter fun p => E_rem M₀ p.1 p.2).card
  omega

private lemma sum_fA_eq_sum_fB {d : ℕ} (hd : 2 ≤ d)
    (M₀ : SimpleGraph (V d)) (hM_le : M₀ ≤ hypercube d)
    (hM_deg : ∀ v : V d, degS M₀ Finset.univ v ≤ 1) :
    ∑ a : {v : V d // parity v = 0}, (2 - degS M₀ Finset.univ a.1) =
    ∑ b : {v : V d // parity v = 1}, (2 - degS M₀ Finset.univ b.1) := by
  let A := {v : V d // parity v = 0}
  let B := {v : V d // parity v = 1}
  have hcardAB : Fintype.card A = Fintype.card B := card_even_eq_card_odd hd
  have hsumA : ∑ a : A, (2 - degS M₀ Finset.univ a.1) + eG M₀ Finset.univ = 2 * Fintype.card A := by
    have hdeg_sum : ∑ a : A, degS M₀ Finset.univ a.1 = eG M₀ Finset.univ := by
      rw [← sum_deg_even_eq_eG (G := M₀) Finset.univ]
      refine Finset.sum_bij (fun (a : A) _ => a.1) ?_ ?_ ?_ ?_
      · intro a _; exact mem_filter.mpr ⟨mem_univ _, a.2⟩
      · intro a1 _ a2 _ h; exact Subtype.ext h
      · intro v hv; exact ⟨⟨v, (mem_filter.mp hv).2⟩, mem_univ _, rfl⟩
      · intro a _; rfl
    rw [← hdeg_sum, ← Finset.sum_add_distrib]
    have h2 : ∀ a : A, (2 - degS M₀ Finset.univ a.1) + degS M₀ Finset.univ a.1 = 2 := fun a => by
      have := hM_deg a.1; omega
    rw [Finset.sum_congr rfl (fun a _ => h2 a), Finset.sum_const, smul_eq_mul, card_univ, mul_comm]
  have hsumB : ∑ b : B, (2 - degS M₀ Finset.univ b.1) + eG M₀ Finset.univ = 2 * Fintype.card B := by
    have hdeg_sum : ∑ b : B, degS M₀ Finset.univ b.1 = eG M₀ Finset.univ := by
      rw [← sum_deg_odd_eq_eG hM_le Finset.univ]
      refine Finset.sum_bij (fun (b : B) _ => b.1) ?_ ?_ ?_ ?_
      · intro b _; exact mem_filter.mpr ⟨mem_univ _, b.2⟩
      · intro b1 _ b2 _ h; exact Subtype.ext h
      · intro v hv; exact ⟨⟨v, (mem_filter.mp hv).2⟩, mem_univ _, rfl⟩
      · intro b _; rfl
    rw [← hdeg_sum, ← Finset.sum_add_distrib]
    have h2 : ∀ b : B, (2 - degS M₀ Finset.univ b.1) + degS M₀ Finset.univ b.1 = 2 := fun b => by
      have := hM_deg b.1; omega
    rw [Finset.sum_congr rfl (fun b _ => h2 b), Finset.sum_const, smul_eq_mul, card_univ, mul_comm]
  change ∑ a : A, (2 - degS M₀ Finset.univ a.1) = ∑ b : B, (2 - degS M₀ Finset.univ b.1)
  omega

private lemma exists_two_factor_of_matching {d : ℕ} (hd : 2 ≤ d)
    (M₀ : SimpleGraph (V d)) (hM_le : M₀ ≤ hypercube d)
    (hM_deg : ∀ v : V d, degS M₀ Finset.univ v ≤ 1) :
    ∃ F : SimpleGraph (V d), F ≤ hypercube d ∧
      (∀ v, (F.neighborSet v).ncard = 2) ∧ M₀ ≤ F := by
  obtain ⟨H, hHE, hHA, hHB⟩ :=
    exists_bipartite_f_factor (E_rem M₀)
      (fun a : {v : V d // parity v = 0} => 2 - degS M₀ Finset.univ a.1)
      (fun b : {v : V d // parity v = 1} => 2 - degS M₀ Finset.univ b.1)
      (sum_fA_eq_sum_fB hd M₀ hM_le hM_deg)
      (cut_condition_of_matching hd M₀ hM_le hM_deg)
  let F : SimpleGraph (V d) :=
    { Adj := fun u v => M₀.Adj u v ∨
        (∃ (hu : parity u = 0) (hv : parity v = 1), H ⟨u, hu⟩ ⟨v, hv⟩ = true) ∨
        (∃ (hu : parity u = 1) (hv : parity v = 0), H ⟨v, hv⟩ ⟨u, hu⟩ = true)
      symm := ⟨fun u v h => by
        rcases h with hMuv | ⟨hu, hv, hH⟩ | ⟨hu, hv, hH⟩
        · exact Or.inl ((M₀.adj_comm _ _).mp hMuv)
        · exact Or.inr (Or.inr ⟨hv, hu, hH⟩)
        · exact Or.inr (Or.inl ⟨hv, hu, hH⟩)⟩
      loopless := ⟨fun u h => by
        rcases h with hMuu | ⟨hu0, hu1, _⟩ | ⟨hu1, hu0, _⟩
        · exact M₀.loopless.irrefl u hMuu
        · exact zero_ne_one (hu0.symm.trans hu1)
        · exact zero_ne_one (hu0.symm.trans hu1)⟩ }
  refine ⟨F, ?_, ?_, fun _ _ h => Or.inl h⟩
  · intro u v huv
    rcases huv with hMuv | ⟨hu, hv, hH⟩ | ⟨hu, hv, hH⟩
    · exact hM_le hMuv
    · exact (hHE ⟨u, hu⟩ ⟨v, hv⟩ hH).1
    · exact ((hypercube d).adj_comm _ _).mp (hHE ⟨v, hv⟩ ⟨u, hu⟩ hH).1
  · intro v
    rw [Set.ncard_eq_toFinset_card']
    have htoFin : (F.neighborSet v).toFinset = nbS F Finset.univ v := by
      ext u; simp [SimpleGraph.mem_neighborSet, mem_nbS]
    rw [htoFin]
    rcases parity_eq_zero_or_one v with hv0 | hv1
    · let S_M := nbS M₀ Finset.univ v
      let S_H := (Finset.univ.filter fun b : {v : V d // parity v = 1} => H ⟨v, hv0⟩ b = true).image Subtype.val
      have hunion : nbS F Finset.univ v = S_M ∪ S_H := by
        ext u
        simp only [S_M, S_H, F, mem_union, mem_nbS, mem_filter, mem_univ, true_and, mem_image]
        constructor
        · rintro (hMvu | ⟨_, hu1, hH⟩ | ⟨hv1', _, _⟩)
          · exact Or.inl hMvu
          · exact Or.inr ⟨⟨u, hu1⟩, hH, rfl⟩
          · exact (zero_ne_one (hv0.symm.trans hv1')).elim
        · rintro (hMvu | ⟨b, hHb, rfl⟩)
          · exact Or.inl hMvu
          · exact Or.inr (Or.inl ⟨hv0, b.2, hHb⟩)
      have hdisj : Disjoint S_M S_H := by
        rw [Finset.disjoint_left]
        intro u huM huH
        obtain ⟨b, hHb, rfl⟩ := mem_image.mp huH
        exact (hHE ⟨v, hv0⟩ b (mem_filter.mp hHb).2).2 (mem_nbS.mp huM).2
      rw [hunion, card_union_of_disjoint hdisj,
        card_image_of_injective _ Subtype.val_injective, hHA ⟨v, hv0⟩]
      have hle : S_M.card ≤ 1 := hM_deg v
      change S_M.card + (2 - S_M.card) = 2
      omega
    · let S_M := nbS M₀ Finset.univ v
      let S_H := (Finset.univ.filter fun a : {v : V d // parity v = 0} => H a ⟨v, hv1⟩ = true).image Subtype.val
      have hunion : nbS F Finset.univ v = S_M ∪ S_H := by
        ext u
        simp only [S_M, S_H, F, mem_union, mem_nbS, mem_filter, mem_univ, true_and, mem_image]
        constructor
        · rintro (hMvu | ⟨hv0', _, _⟩ | ⟨_, hu0, hH⟩)
          · exact Or.inl hMvu
          · exact (zero_ne_one (hv0'.symm.trans hv1)).elim
          · exact Or.inr ⟨⟨u, hu0⟩, hH, rfl⟩
        · rintro (hMvu | ⟨a, hHa, rfl⟩)
          · exact Or.inl hMvu
          · exact Or.inr (Or.inr ⟨hv1, a.2, hHa⟩)
      have hdisj : Disjoint S_M S_H := by
        rw [Finset.disjoint_left]
        intro u huM huH
        obtain ⟨a, hHa, rfl⟩ := mem_image.mp huH
        exact (hHE a ⟨v, hv1⟩ (mem_filter.mp hHa).2).2 ((M₀.adj_comm _ _).mp (mem_nbS.mp huM).2)
      rw [hunion, card_union_of_disjoint hdisj,
        card_image_of_injective _ Subtype.val_injective, hHB ⟨v, hv1⟩]
      have hle : S_M.card ≤ 1 := hM_deg v
      change S_M.card + (2 - S_M.card) = 2
      omega

end Hypercube2Factor

open Finset SimpleGraph OMA.S_opg_matchings_extends_to_hamilton_cycles_in_hypercubes Hypercube2Factor

theorem OMA.solution : OMA.R_opg_matchings_extends_to_hamilton_cycles_in_hypercubes_R1_H2_R2.H1 := by
  intro d hd M hM_max _
  have hM : M.IsMatching := hM_max.prop
  have hM_deg : ∀ v : Fin d → Bool, degS M.spanningCoe Finset.univ v ≤ 1 := by
    intro v
    refine Finset.card_le_one.mpr ?_
    intro u1 hu1 u2 hu2
    have h1 : M.Adj v u1 := (mem_nbS.mp hu1).2
    have h2 : M.Adj v u2 := (mem_nbS.mp hu2).2
    obtain ⟨w, _, huniq⟩ := hM (M.edge_vert h1)
    exact (huniq u1 h1).trans (huniq u2 h2).symm
  exact exists_two_factor_of_matching hd M.spanningCoe M.spanningCoe_le hM_deg
