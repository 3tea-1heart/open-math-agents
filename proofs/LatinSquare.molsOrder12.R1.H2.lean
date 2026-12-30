import OMAReductions.R_LatinSquare_molsOrder12_R1

/-!
# Deficiency-3 spoke completion at order 12

Proof that any 8 mutually orthogonal Latin squares of order 12 admitting a common
transversal `σ` and at least 7 rows `r ∈ R` through which a second common transversal
`τ ≠ σ` passes extend to 9 mutually orthogonal Latin squares of order 12.
-/

section Mol12R1H2

open Finset
open scoped Classical

private abbrev Pt12 := Fin 12 × Fin 12

private def netAdj (L : Fin 8 → LatinSquare 12) (p q : Pt12) : Prop :=
  p ≠ q ∧ p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ ∀ a : Fin 8, (L a).mat p.1 p.2 ≠ (L a).mat q.1 q.2

private instance instDecidableNetAdj (L : Fin 8 → LatinSquare 12) :
    DecidableRel (netAdj L) := by
  intro p q
  unfold netAdj
  infer_instance

private lemma netAdj_symm {L : Fin 8 → LatinSquare 12} {p q : Pt12}
    (h : netAdj L p q) : netAdj L q p :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, fun a => (h.2.2.2 a).symm⟩

private abbrev LineIdx12 := Unit ⊕ Unit ⊕ Fin 8

private def lineCoord (L : Fin 8 → LatinSquare 12) (i : LineIdx12) (p : Pt12) : Fin 12 :=
  match i with
  | Sum.inl () => p.1
  | Sum.inr (Sum.inl ()) => p.2
  | Sum.inr (Sum.inr a) => (L a).mat p.1 p.2

private lemma netAdj_iff_lines {L : Fin 8 → LatinSquare 12} {p q : Pt12} :
    netAdj L p q ↔ p ≠ q ∧ ∀ i : LineIdx12, lineCoord L i p ≠ lineCoord L i q := by
  constructor
  · rintro ⟨hneq, hr, hc, hL⟩
    refine ⟨hneq, ?_⟩
    rintro (⟨⟩ | ⟨⟩ | a)
    · exact hr
    · exact hc
    · exact hL a
  · rintro ⟨hneq, h⟩
    exact ⟨hneq, h (Sum.inl ()), h (Sum.inr (Sum.inl ())), fun a => h (Sum.inr (Sum.inr a))⟩

private lemma linePair_bijective {L : Fin 8 → LatinSquare 12}
    (hL : LatinSquare.MutuallyOrthogonal L) {i j : LineIdx12} (hij : i ≠ j) :
    Function.Bijective (fun p : Pt12 => (lineCoord L i p, lineCoord L j p)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro p q hpq
  have hi : lineCoord L i p = lineCoord L i q := congrArg Prod.fst hpq
  have hj : lineCoord L j p = lineCoord L j q := congrArg Prod.snd hpq
  cases i with
  | inl u =>
    cases u
    cases j with
    | inl v => cases v; exact (hij rfl).elim
    | inr j' =>
      cases j' with
      | inl v =>
        cases v
        exact Prod.ext hi hj
      | inr b =>
        dsimp [lineCoord] at hi hj
        rw [hi] at hj
        exact Prod.ext hi ((L b).row_injective q.1 hj)
  | inr i' =>
    cases i' with
    | inl u =>
      cases u
      cases j with
      | inl v =>
        cases v
        exact Prod.ext hj hi
      | inr j' =>
        cases j' with
        | inl v => cases v; exact (hij rfl).elim
        | inr b =>
          dsimp [lineCoord] at hi hj
          rw [hi] at hj
          exact Prod.ext ((L b).col_injective q.2 hj) hi
    | inr a =>
      cases j with
      | inl v =>
        cases v
        dsimp [lineCoord] at hi hj
        rw [hj] at hi
        exact Prod.ext hj ((L a).row_injective q.1 hi)
      | inr j' =>
        cases j' with
        | inl v =>
          cases v
          dsimp [lineCoord] at hi hj
          rw [hj] at hi
          exact Prod.ext ((L a).col_injective q.2 hi) hj
        | inr b =>
          have hab : a ≠ b := fun h => hij (by subst h; rfl)
          exact hL hab (Prod.ext hi hj)

private lemma line_fiber_card {L : Fin 8 → LatinSquare 12}
    (hL : LatinSquare.MutuallyOrthogonal L) (i : LineIdx12) (u : Fin 12) :
    (Finset.univ.filter fun x : Pt12 => lineCoord L i x = u).card = 12 := by
  obtain ⟨j, hij⟩ : ∃ j : LineIdx12, i ≠ j := by
    cases i with
    | inl _ => exact ⟨Sum.inr (Sum.inl ()), by intro h; cases h⟩
    | inr _ => exact ⟨Sum.inl (), by intro h; cases h⟩
  have heq : (Finset.univ.filter fun x : Pt12 => lineCoord L i x = u) =
      Finset.univ.image (fun v : Fin 12 =>
        (Equiv.ofBijective _ (linePair_bijective hL hij)).symm (u, v)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      refine ⟨lineCoord L j x, ?_⟩
      apply (Equiv.ofBijective _ (linePair_bijective hL hij)).injective
      simp [hx]
    · rintro ⟨v, rfl⟩
      have h := (Equiv.ofBijective _ (linePair_bijective hL hij)).apply_symm_apply (u, v)
      exact congrArg Prod.fst h
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro v₁ v₂ h
    have h' := congrArg (Equiv.ofBijective _ (linePair_bijective hL hij)) h
    simp only [Equiv.apply_symm_apply] at h'
    exact congrArg Prod.snd h'

private lemma collinear_card {L : Fin 8 → LatinSquare 12}
    (hL : LatinSquare.MutuallyOrthogonal L) (p : Pt12) :
    (Finset.univ.filter fun x : Pt12 => ∃ i : LineIdx12, lineCoord L i x = lineCoord L i p).card = 111 := by
  let S : LineIdx12 → Finset Pt12 := fun i =>
    (Finset.univ.filter fun x : Pt12 => lineCoord L i x = lineCoord L i p).erase p
  have hS_disj : Set.PairwiseDisjoint (Finset.univ : Finset LineIdx12) S := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr ?_
    intro x hxi hxj
    simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
    have huniq := (linePair_bijective hL hij).1 (Prod.ext hxi.2 hxj.2)
    exact hxi.1 huniq
  have hS_card : ∀ i : LineIdx12, (S i).card = 11 := by
    intro i
    have hmem : p ∈ Finset.univ.filter (fun x : Pt12 => lineCoord L i x = lineCoord L i p) := by simp
    rw [Finset.card_erase_of_mem hmem, line_fiber_card hL i (lineCoord L i p)]
  have hunion : (Finset.univ.filter fun x : Pt12 => ∃ i : LineIdx12, lineCoord L i x = lineCoord L i p) =
      insert p (Finset.univ.biUnion S) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_biUnion, S, Finset.mem_erase]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hxp : x = p
      · exact Or.inl hxp
      · exact Or.inr ⟨i, hxp, hi⟩
    · rintro (rfl | ⟨i, _, hi⟩)
      · exact ⟨Sum.inl (), rfl⟩
      · exact ⟨i, hi⟩
  have hnotmem : p ∉ Finset.univ.biUnion S := by
    simp [S]
  rw [hunion, Finset.card_insert_of_notMem hnotmem, Finset.card_biUnion hS_disj]
  simp [hS_card]

private lemma common_collinear_card {L : Fin 8 → LatinSquare 12}
    (hL : LatinSquare.MutuallyOrthogonal L) {p q : Pt12} (hpq : netAdj L p q) :
    (Finset.univ.filter fun x : Pt12 =>
      (∃ i : LineIdx12, lineCoord L i x = lineCoord L i p) ∧
      (∃ j : LineIdx12, lineCoord L j x = lineCoord L j q)).card = 90 := by
  let Pset := Finset.univ.filter fun ij : LineIdx12 × LineIdx12 => ij.1 ≠ ij.2
  have hPcard : Pset.card = 90 := by decide
  let f : LineIdx12 × LineIdx12 → Pt12 := fun ij =>
    if h : ij.1 ≠ ij.2 then
      (Equiv.ofBijective _ (linePair_bijective hL h)).symm
        (lineCoord L ij.1 p, lineCoord L ij.2 q)
    else p
  have hf_spec : ∀ ij ∈ Pset,
      lineCoord L ij.1 (f ij) = lineCoord L ij.1 p ∧
      lineCoord L ij.2 (f ij) = lineCoord L ij.2 q := by
    intro ij hij
    have hne : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij).2
    have h := (Equiv.ofBijective _ (linePair_bijective hL hne)).apply_symm_apply
      (lineCoord L ij.1 p, lineCoord L ij.2 q)
    simp only [f, dif_pos hne]
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hf_inj : Set.InjOn f Pset := by
    intro ij₁ h₁ ij₂ h₂ heq
    have h1s := hf_spec ij₁ h₁
    have h2s := hf_spec ij₂ h₂
    rw [heq] at h1s
    have hi_eq : ij₁.1 = ij₂.1 := by
      by_contra hne
      have hxp : f ij₂ = p :=
        (linePair_bijective hL hne).1 (Prod.ext h1s.1 h2s.1)
      have hq : lineCoord L ij₂.2 p = lineCoord L ij₂.2 q := by
        rw [← hxp]; exact h2s.2
      exact (netAdj_iff_lines.mp hpq).2 ij₂.2 hq
    have hj_eq : ij₁.2 = ij₂.2 := by
      by_contra hne
      have hxq : f ij₂ = q :=
        (linePair_bijective hL hne).1 (Prod.ext h1s.2 h2s.2)
      have hp : lineCoord L ij₂.1 q = lineCoord L ij₂.1 p := by
        rw [← hxq]; exact h2s.1
      exact (netAdj_iff_lines.mp hpq).2 ij₂.1 hp.symm
    exact Prod.ext hi_eq hj_eq
  have himg : (Finset.univ.filter fun x : Pt12 =>
      (∃ i : LineIdx12, lineCoord L i x = lineCoord L i p) ∧
      (∃ j : LineIdx12, lineCoord L j x = lineCoord L j q)) = Pset.image f := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      have hij : i ≠ j := by
        intro h; subst h
        exact (netAdj_iff_lines.mp hpq).2 i (hi.symm.trans hj)
      refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, ?_⟩
      have hs := hf_spec (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
      exact (linePair_bijective hL hij).1 (Prod.ext (hs.1.trans hi.symm) (hs.2.trans hj.symm))
    · rintro ⟨ij, hij, rfl⟩
      have hs := hf_spec ij hij
      exact ⟨⟨ij.1, hs.1⟩, ⟨ij.2, hs.2⟩⟩
  rw [himg, Finset.card_image_of_injOn hf_inj, hPcard]

private def nbrs (L : Fin 8 → LatinSquare 12) (p : Pt12) : Finset Pt12 :=
  Finset.univ.filter fun x => netAdj L p x

private lemma mem_nbrs {L : Fin 8 → LatinSquare 12} {p x : Pt12} :
    x ∈ nbrs L p ↔ netAdj L p x := by
  simp [nbrs]

private lemma card_nbrs {L : Fin 8 → LatinSquare 12}
    (hL : LatinSquare.MutuallyOrthogonal L) (p : Pt12) :
    (nbrs L p).card = 33 := by
  let S := Finset.univ.filter fun x : Pt12 => ∃ i : LineIdx12, lineCoord L i x = lineCoord L i p
  have hcomp : nbrs L p = Sᶜ := by
    ext x
    simp only [nbrs, S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      netAdj_iff_lines, not_exists]
    constructor
    · intro ⟨_, h⟩ i; exact Ne.symm (h i)
    · intro h
      refine ⟨?_, fun i => Ne.symm (h i)⟩
      rintro rfl
      exact h (Sum.inl ()) rfl
  rw [hcomp, Finset.card_compl, show Fintype.card Pt12 = 144 from by norm_num [Pt12], collinear_card hL p]

private lemma card_common_nbrs {L : Fin 8 → LatinSquare 12}
    (hL : LatinSquare.MutuallyOrthogonal L) {p q : Pt12} (hpq : netAdj L p q) :
    (nbrs L p ∩ nbrs L q).card = 12 := by
  let Sp := Finset.univ.filter fun x : Pt12 => ∃ i : LineIdx12, lineCoord L i x = lineCoord L i p
  let Sq := Finset.univ.filter fun x : Pt12 => ∃ j : LineIdx12, lineCoord L j x = lineCoord L j q
  have hcomp : nbrs L p ∩ nbrs L q = (Sp ∪ Sq)ᶜ := by
    ext x
    simp only [Finset.mem_inter, mem_nbrs, Finset.mem_compl, Finset.mem_union, Sp, Sq,
      Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists, netAdj_iff_lines]
    constructor
    · rintro ⟨⟨_, hp⟩, ⟨_, hq⟩⟩
      exact ⟨fun i => Ne.symm (hp i), fun j => Ne.symm (hq j)⟩
    · rintro ⟨hp, hq⟩
      refine ⟨⟨?_, fun i => Ne.symm (hp i)⟩, ⟨?_, fun j => Ne.symm (hq j)⟩⟩
      · rintro rfl; exact hp (Sum.inl ()) rfl
      · rintro rfl; exact hq (Sum.inl ()) rfl
  have hunion : (Sp ∪ Sq).card = 132 := by
    have h := Finset.card_union_add_card_inter Sp Sq
    have h1 : Sp.card = 111 := collinear_card hL p
    have h2 : Sq.card = 111 := collinear_card hL q
    have h3 : (Sp ∩ Sq).card = 90 := by
      have heq : Sp ∩ Sq = Finset.univ.filter (fun x : Pt12 =>
          (∃ i : LineIdx12, lineCoord L i x = lineCoord L i p) ∧
          (∃ j : LineIdx12, lineCoord L j x = lineCoord L j q)) := by
        ext x; simp [Sp, Sq]
      rw [heq]; exact common_collinear_card hL hpq
    omega
  rw [hcomp, Finset.card_compl, show Fintype.card Pt12 = 144 from by norm_num [Pt12], hunion]

private def IsClique12 (L : Fin 8 → LatinSquare 12) (C : Finset Pt12) : Prop :=
  C.card = 12 ∧ ∀ p ∈ C, ∀ q ∈ C, p ≠ q → netAdj L p q

private def transSet (σ : Fin 12 → Fin 12) : Finset Pt12 :=
  Finset.univ.image (fun r => (r, σ r))

private lemma transSet_isClique12 {L : Fin 8 → LatinSquare 12} {σ : Fin 12 → Fin 12}
    (hσ : ∀ a, IsTransversal (L a) σ) : IsClique12 L (transSet σ) := by
  refine ⟨?_, ?_⟩
  · rw [transSet, Finset.card_image_of_injective]
    · simp
    · intro r₁ r₂ h; exact congrArg Prod.fst h
  · intro p hp q hq hneq
    simp only [transSet, Finset.mem_image, Finset.mem_univ, true_and] at hp hq
    rcases hp with ⟨r₁, rfl⟩
    rcases hq with ⟨r₂, rfl⟩
    have hr : r₁ ≠ r₂ := fun h => hneq (by subst h; rfl)
    refine ⟨hneq, hr, ?_, ?_⟩
    · intro hc; exact hr ((hσ 0).1 hc)
    · intro a ha; exact hr ((hσ a).2 ha)

private lemma clique12_line_bijective {L : Fin 8 → LatinSquare 12} {C : Finset Pt12}
    (hC : IsClique12 L C) (i : LineIdx12) :
    Set.InjOn (lineCoord L i) (C : Set Pt12) ∧ C.image (lineCoord L i) = Finset.univ := by
  have hinj : Set.InjOn (lineCoord L i) (C : Set Pt12) := by
    intro p hp q hq hi
    by_contra hne
    exact (netAdj_iff_lines.mp (hC.2 p hp q hq hne)).2 i hi
  refine ⟨hinj, Finset.eq_univ_of_card _ ?_⟩
  rw [Finset.card_image_of_injOn hinj, hC.1]
  simp

private lemma clique12_adj_card {L : Fin 8 → LatinSquare 12}
    (hL : LatinSquare.MutuallyOrthogonal L) {C : Finset Pt12}
    (hC : IsClique12 L C) {x : Pt12} (hx : x ∉ C) :
    (C.filter fun p => netAdj L x p).card = 2 := by
  let S : LineIdx12 → Finset Pt12 := fun i => C.filter fun p => lineCoord L i p = lineCoord L i x
  have hS_card : ∀ i : LineIdx12, (S i).card = 1 := by
    intro i
    obtain ⟨hinj, himg⟩ := clique12_line_bijective hC i
    have hmem : lineCoord L i x ∈ C.image (lineCoord L i) := by rw [himg]; simp
    rcases Finset.mem_image.mp hmem with ⟨p₀, hp₀, hp₀i⟩
    have heq : S i = {p₀} := by
      ext p
      simp only [S, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro ⟨hp, hpi⟩; exact hinj hp hp₀ (hpi.trans hp₀i.symm)
      · rintro rfl; exact ⟨hp₀, hp₀i⟩
    rw [heq]; simp
  have hS_disj : Set.PairwiseDisjoint (Finset.univ : Finset LineIdx12) S := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr ?_
    intro p hpi hpj
    simp only [S, Finset.mem_filter] at hpi hpj
    have hpx : p = x := (linePair_bijective hL hij).1 (Prod.ext hpi.2 hpj.2)
    exact hx (hpx ▸ hpi.1)
  have hbad : (C.filter fun p => ¬ netAdj L x p) = Finset.univ.biUnion S := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, S]
    constructor
    · rintro ⟨hp, hna⟩
      have hne : x ≠ p := fun h => hx (h ▸ hp)
      have hex : ∃ i : LineIdx12, lineCoord L i p = lineCoord L i x := by
        by_contra hall
        push Not at hall
        exact hna (netAdj_iff_lines.mpr ⟨hne, fun i => Ne.symm (hall i)⟩)
      rcases hex with ⟨i, hi⟩
      exact ⟨i, hp, hi⟩
    · rintro ⟨i, hp, hi⟩
      refine ⟨hp, ?_⟩
      intro ha
      exact (netAdj_iff_lines.mp ha).2 i hi.symm
  have hbad_card : (C.filter fun p => ¬ netAdj L x p).card = 10 := by
    rw [hbad, Finset.card_biUnion hS_disj]
    simp [hS_card]
  have hsum := Finset.card_filter_add_card_filter_not (s := C) (p := fun p => netAdj L x p)
  rw [hbad_card, hC.1] at hsum
  omega

private lemma clique12_inter_card_le_one {L : Fin 8 → LatinSquare 12}
    (hL : LatinSquare.MutuallyOrthogonal L) {C₁ C₂ : Finset Pt12}
    (h₁ : IsClique12 L C₁) (h₂ : IsClique12 L C₂) (hne : C₁ ≠ C₂) :
    (C₁ ∩ C₂).card ≤ 1 := by
  by_contra hge
  push Not at hge
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hge
  have hp1 : p ∈ C₁ := (Finset.mem_inter.mp hp).1
  have hp2 : p ∈ C₂ := (Finset.mem_inter.mp hp).2
  have hq1 : q ∈ C₁ := (Finset.mem_inter.mp hq).1
  have hq2 : q ∈ C₂ := (Finset.mem_inter.mp hq).2
  have hex : ∃ x ∈ C₂, x ∉ C₁ := by
    by_contra hall
    push Not at hall
    exact hne (Finset.eq_of_subset_of_card_le hall (by rw [h₁.1, h₂.1])).symm
  rcases hex with ⟨x, hx2, hx1⟩
  have h1 : (C₁ ∩ C₂).card ≤ 2 := by
    have hsub : C₁ ∩ C₂ ⊆ C₁.filter (fun y => netAdj L x y) := by
      intro y hy
      have hy1 : y ∈ C₁ := (Finset.mem_inter.mp hy).1
      have hy2 : y ∈ C₂ := (Finset.mem_inter.mp hy).2
      have hxy : x ≠ y := fun h => hx1 (h ▸ hy1)
      exact Finset.mem_filter.mpr ⟨hy1, h₂.2 x hx2 y hy2 hxy⟩
    exact (Finset.card_le_card hsub).trans_eq (clique12_adj_card hL h₁ hx1)
  have h2 : (C₂ \ C₁).card ≤ 2 := by
    let M := nbrs L p ∩ nbrs L q
    let A := (C₁.erase p).erase q
    have hA_sub : A ⊆ M := by
      intro y hy
      simp only [A, Finset.mem_erase] at hy
      simp only [M, Finset.mem_inter, mem_nbrs]
      exact ⟨h₁.2 p hp1 y hy.2.2 hy.2.1.symm, h₁.2 q hq1 y hy.2.2 hy.1.symm⟩
    have hA_card : A.card = 10 := by
      have hqm : q ∈ C₁.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq1⟩
      rw [Finset.card_erase_of_mem hqm, Finset.card_erase_of_mem hp1, h₁.1]
    have hB_sub : C₂ \ C₁ ⊆ M \ A := by
      intro y hy
      have hy2 : y ∈ C₂ := (Finset.mem_sdiff.mp hy).1
      have hy1 : y ∉ C₁ := (Finset.mem_sdiff.mp hy).2
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · simp only [M, Finset.mem_inter, mem_nbrs]
        have hpy : p ≠ y := fun h => hy1 (h ▸ hp1)
        have hqy : q ≠ y := fun h => hy1 (h ▸ hq1)
        exact ⟨h₂.2 p hp2 y hy2 hpy, h₂.2 q hq2 y hy2 hqy⟩
      · intro hyA
        simp only [A, Finset.mem_erase] at hyA
        exact hy1 hyA.2.2
    have hM_card : M.card = 12 := card_common_nbrs hL (h₁.2 p hp1 q hq1 hpq)
    have hMA_card : (M \ A).card = 2 := by
      rw [Finset.card_sdiff_of_subset hA_sub, hM_card, hA_card]
    exact (Finset.card_le_card hB_sub).trans_eq hMA_card
  have hsplit : (C₁ ∩ C₂).card + (C₂ \ C₁).card = C₂.card := by
    rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff]
  rw [h₂.1] at hsplit
  omega

private lemma clique12_eq_of_inter_two {L : Fin 8 → LatinSquare 12}
    (hL : LatinSquare.MutuallyOrthogonal L) {C₁ C₂ : Finset Pt12}
    (h₁ : IsClique12 L C₁) (h₂ : IsClique12 L C₂)
    (hge : 2 ≤ (C₁ ∩ C₂).card) : C₁ = C₂ := by
  by_contra hne
  have := clique12_inter_card_le_one hL h₁ h₂ hne
  omega

private def thirdClique (L : Fin 8 → LatinSquare 12) (p : Pt12) (C₁ C₂ : Finset Pt12) :
    Finset Pt12 :=
  insert p (nbrs L p \ (C₁ ∪ C₂))

private lemma thirdClique_spec {L : Fin 8 → LatinSquare 12}
    (hL : LatinSquare.MutuallyOrthogonal L) {p : Pt12} {C₁ C₂ : Finset Pt12}
    (h₁ : IsClique12 L C₁) (h₂ : IsClique12 L C₂)
    (hp1 : p ∈ C₁) (hp2 : p ∈ C₂) (hne : C₁ ≠ C₂) :
    let C₃ := thirdClique L p C₁ C₂
    IsClique12 L C₃ ∧ p ∈ C₃ ∧ C₃ ≠ C₁ ∧ C₃ ≠ C₂ ∧
    (∀ x ∈ nbrs L p, x ∈ C₁ ∨ x ∈ C₂ ∨ x ∈ C₃) := by
  intro C₃
  let K₁ := C₁.erase p
  let K₂ := C₂.erase p
  let Np := nbrs L p
  let V := Np \ K₁
  let K₃ := Np \ (C₁ ∪ C₂)
  have hK₁_sub : K₁ ⊆ Np := by
    intro x hx
    simp only [K₁, Finset.mem_erase] at hx
    exact mem_nbrs.mpr (h₁.2 p hp1 x hx.2 hx.1.symm)
  have hK₂_sub : K₂ ⊆ Np := by
    intro x hx
    simp only [K₂, Finset.mem_erase] at hx
    exact mem_nbrs.mpr (h₂.2 p hp2 x hx.2 hx.1.symm)
  have hK₁_card : K₁.card = 11 := by rw [Finset.card_erase_of_mem hp1, h₁.1]
  have hK₂_card : K₂.card = 11 := by rw [Finset.card_erase_of_mem hp2, h₂.1]
  have hNp_card : Np.card = 33 := card_nbrs hL p
  have hV_card : V.card = 22 := by
    rw [Finset.card_sdiff_of_subset hK₁_sub, hNp_card, hK₁_card]
  have hK₁K₂_disj : Disjoint K₁ K₂ := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx1 hx2
    simp only [K₁, K₂, Finset.mem_erase] at hx1 hx2
    have hge : 2 ≤ (C₁ ∩ C₂).card := by
      have hsub : ({p, x} : Finset Pt12) ⊆ C₁ ∩ C₂ := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hp1, hp2⟩
        · exact Finset.mem_inter.mpr ⟨hx1.2, hx2.2⟩
      exact (by rw [Finset.card_pair hx1.1.symm] : 2 ≤ ({p, x} : Finset Pt12).card).trans
        (Finset.card_le_card hsub)
    exact hne (clique12_eq_of_inter_two hL h₁ h₂ hge)
  have hK₂_sub_V : K₂ ⊆ V := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨hK₂_sub hx, Finset.disjoint_right.mp hK₁K₂_disj hx⟩
  have hK₃_eq : K₃ = V \ K₂ := by
    ext x
    simp only [K₃, V, K₁, K₂, Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase, not_or, not_and]
    constructor
    · rintro ⟨hxN, hx1, hx2⟩
      exact ⟨⟨hxN, fun _ => hx1⟩, fun _ => hx2⟩
    · rintro ⟨⟨hxN, h1⟩, h2⟩
      have hxp : x ≠ p := (mem_nbrs.mp hxN).1.symm
      exact ⟨hxN, h1 hxp, h2 hxp⟩
  have hK₃_card : K₃.card = 11 := by
    rw [hK₃_eq, Finset.card_sdiff_of_subset hK₂_sub_V, hV_card, hK₂_card]
  have hV_deg : ∀ x ∈ V, (V.filter fun y => netAdj L x y).card = 11 := by
    intro x hxV
    have hxN : x ∈ Np := (Finset.mem_sdiff.mp hxV).1
    have hxK₁ : x ∉ K₁ := (Finset.mem_sdiff.mp hxV).2
    have hxp : x ≠ p := (mem_nbrs.mp hxN).1.symm
    have hx1 : x ∉ C₁ := fun h => hxK₁ (Finset.mem_erase.mpr ⟨hxp, h⟩)
    have hcommon : (Np ∩ nbrs L x).card = 12 := card_common_nbrs hL (mem_nbrs.mp hxN)
    have hsplit : (V.filter fun y => netAdj L x y).card + (K₁.filter fun y => netAdj L x y).card =
        (Np ∩ nbrs L x).card := by
      have heq1 : V.filter (fun y => netAdj L x y) = (Np ∩ nbrs L x) \ K₁ := by
        ext y; simp [V, mem_nbrs]; tauto
      have heq2 : K₁.filter (fun y => netAdj L x y) = (Np ∩ nbrs L x) ∩ K₁ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_inter, mem_nbrs]
        constructor
        · rintro ⟨hyK, hxy⟩; exact ⟨⟨hK₁_sub hyK, hxy⟩, hyK⟩
        · rintro ⟨⟨_, hxy⟩, hyK⟩; exact ⟨hyK, hxy⟩
      rw [heq1, heq2, add_comm, Finset.card_inter_add_card_sdiff]
    have hK₁_adj : (K₁.filter fun y => netAdj L x y).card = 1 := by
      have hC₁_adj : (C₁.filter fun y => netAdj L x y).card = 2 := clique12_adj_card hL h₁ hx1
      have hmem : p ∈ C₁.filter (fun y => netAdj L x y) :=
        Finset.mem_filter.mpr ⟨hp1, netAdj_symm (mem_nbrs.mp hxN)⟩
      have her : K₁.filter (fun y => netAdj L x y) = (C₁.filter fun y => netAdj L x y).erase p := by
        ext y; simp [K₁, and_comm, and_left_comm]
      rw [her, Finset.card_erase_of_mem hmem, hC₁_adj]
    omega
  have hK₂_to_K₃ : ∀ x ∈ K₂, (K₃.filter fun y => netAdj L x y).card = 1 := by
    intro x hx
    have hxd : (V.filter fun y => netAdj L x y).card = 11 := hV_deg x (hK₂_sub_V hx)
    have hK₂_adj : (K₂.filter fun y => netAdj L x y).card = 10 := by
      have heq : K₂.filter (fun y => netAdj L x y) = K₂.erase x := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hy, hxy⟩; exact ⟨hxy.1.symm, hy⟩
        · rintro ⟨hyx, hy⟩
          exact ⟨hy, h₂.2 x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2 hyx.symm⟩
      rw [heq, Finset.card_erase_of_mem hx, hK₂_card]
    have hpart : (K₂.filter fun y => netAdj L x y).card + (K₃.filter fun y => netAdj L x y).card =
        (V.filter fun y => netAdj L x y).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext y
        simp only [Finset.mem_union, Finset.mem_filter, hK₃_eq, Finset.mem_sdiff]
        constructor
        · rintro (⟨hy, ha⟩ | ⟨⟨hyV, _⟩, ha⟩)
          · exact ⟨hK₂_sub_V hy, ha⟩
          · exact ⟨hyV, ha⟩
        · rintro ⟨hyV, ha⟩
          by_cases hy : y ∈ K₂
          · exact Or.inl ⟨hy, ha⟩
          · exact Or.inr ⟨⟨hyV, hy⟩, ha⟩
      · refine Finset.disjoint_left.mpr ?_
        intro y hy2 hy3
        rw [hK₃_eq] at hy3
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy3).1).2 (Finset.mem_filter.mp hy2).1
    omega
  have hsum_cross : ∑ y ∈ K₃, (K₂.filter fun x => netAdj L y x).card = 11 := by
    have hswap : ∑ y ∈ K₃, (K₂.filter fun x => netAdj L y x).card =
        ∑ x ∈ K₂, (K₃.filter fun y => netAdj L x y).card := by
      have hl : ∑ y ∈ K₃, (K₂.filter fun x => netAdj L y x).card =
          ∑ y ∈ K₃, ∑ x ∈ K₂, if netAdj L y x then 1 else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
      have hr : ∑ x ∈ K₂, (K₃.filter fun y => netAdj L x y).card =
          ∑ x ∈ K₂, ∑ y ∈ K₃, if netAdj L x y then 1 else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
      rw [hl, hr, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have heq : netAdj L y x ↔ netAdj L x y := ⟨netAdj_symm, netAdj_symm⟩
      by_cases h : netAdj L x y
      · simp [h, heq.mpr h]
      · simp [h, mt heq.mp h]
    rw [hswap, Finset.sum_congr rfl hK₂_to_K₃, Finset.sum_const, hK₂_card]
    norm_num
  have hsum_K₃ : ∑ y ∈ K₃, (K₃.filter fun z => netAdj L y z).card = 110 := by
    have htot : ∑ y ∈ K₃, (V.filter fun z => netAdj L y z).card = 121 := by
      calc ∑ y ∈ K₃, (V.filter fun z => netAdj L y z).card
          = ∑ _y ∈ K₃, 11 := Finset.sum_congr rfl fun y hy => hV_deg y (by rw [hK₃_eq] at hy; exact (Finset.mem_sdiff.mp hy).1)
        _ = 121 := by simp [hK₃_card]
    have hsplit : ∀ y ∈ K₃,
        (K₂.filter fun z => netAdj L y z).card + (K₃.filter fun z => netAdj L y z).card =
        (V.filter fun z => netAdj L y z).card := by
      intro y _
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext z
        simp only [Finset.mem_union, Finset.mem_filter, hK₃_eq, Finset.mem_sdiff]
        constructor
        · rintro (⟨hz, ha⟩ | ⟨⟨hzV, _⟩, ha⟩)
          · exact ⟨hK₂_sub_V hz, ha⟩
          · exact ⟨hzV, ha⟩
        · rintro ⟨hzV, ha⟩
          by_cases hz : z ∈ K₂
          · exact Or.inl ⟨hz, ha⟩
          · exact Or.inr ⟨⟨hzV, hz⟩, ha⟩
      · refine Finset.disjoint_left.mpr ?_
        intro z hz2 hz3
        rw [hK₃_eq] at hz3
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz3).1).2 (Finset.mem_filter.mp hz2).1
    have hadd : ∑ y ∈ K₃, (K₂.filter fun z => netAdj L y z).card +
        ∑ y ∈ K₃, (K₃.filter fun z => netAdj L y z).card = 121 := by
      rw [← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl hsplit, htot]
    omega
  have hall_10 : ∀ y ∈ K₃, (K₃.filter fun z => netAdj L y z).card = 10 := by
    have hle : ∀ y ∈ K₃, (K₃.filter fun z => netAdj L y z).card ≤ 10 := by
      intro y hy
      have hsub : K₃.filter (fun z => netAdj L y z) ⊆ K₃.erase y := by
        intro z hz
        simp only [Finset.mem_filter] at hz
        exact Finset.mem_erase.mpr ⟨hz.2.1.symm, hz.1⟩
      exact (Finset.card_le_card hsub).trans_eq (by rw [Finset.card_erase_of_mem hy, hK₃_card])
    have heq_sum : ∑ y ∈ K₃, (K₃.filter fun z => netAdj L y z).card = ∑ _y ∈ K₃, 10 := by
      simp [hsum_K₃, hK₃_card]
    intro y hy
    exact (Finset.sum_eq_sum_iff_of_le hle).mp heq_sum y hy
  have hK₃_clique : ∀ y ∈ K₃, ∀ z ∈ K₃, y ≠ z → netAdj L y z := by
    intro y hy z hz hyz
    have hsub : K₃.filter (fun w => netAdj L y w) ⊆ K₃.erase y := by
      intro w hw
      simp only [Finset.mem_filter] at hw
      exact Finset.mem_erase.mpr ⟨hw.2.1.symm, hw.1⟩
    have heq : K₃.filter (fun w => netAdj L y w) = K₃.erase y :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hy, hK₃_card, hall_10 y hy])
    have hmem : z ∈ K₃.filter (fun w => netAdj L y w) := by
      rw [heq]; exact Finset.mem_erase.mpr ⟨hyz.symm, hz⟩
    exact (Finset.mem_filter.mp hmem).2
  have hp_not_K₃ : p ∉ K₃ := by
    intro h
    exact (mem_nbrs.mp (Finset.mem_sdiff.mp h).1).1 rfl
  have hC₃_clique : IsClique12 L C₃ := by
    refine ⟨?_, ?_⟩
    · change (insert p K₃).card = 12
      rw [Finset.card_insert_of_notMem hp_not_K₃, hK₃_card]
    · intro x hx y hy hxy
      change x ∈ insert p K₃ at hx
      change y ∈ insert p K₃ at hy
      simp only [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hxy rfl).elim
      · exact mem_nbrs.mp (Finset.mem_sdiff.mp hy).1
      · exact netAdj_symm (mem_nbrs.mp (Finset.mem_sdiff.mp hx).1)
      · exact hK₃_clique x hx y hy hxy
  have hC₃_ne1 : C₃ ≠ C₁ := by
    intro heq
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < K₃.card)
    have hy3 : y ∈ C₃ := Finset.mem_insert_of_mem hy
    rw [heq] at hy3
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_left _ hy3)
  have hC₃_ne2 : C₃ ≠ C₂ := by
    intro heq
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < K₃.card)
    have hy3 : y ∈ C₃ := Finset.mem_insert_of_mem hy
    rw [heq] at hy3
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_right _ hy3)
  refine ⟨hC₃_clique, Finset.mem_insert_self _ _, hC₃_ne1, hC₃_ne2, ?_⟩
  intro x hx
  by_cases h1 : x ∈ C₁
  · exact Or.inl h1
  · by_cases h2 : x ∈ C₂
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Finset.mem_insert_of_mem
        (Finset.mem_sdiff.mpr ⟨hx, by simp [h1, h2]⟩)))

/-- Any 12-clique through `p` other than `C₁, C₂` must be `thirdClique L p C₁ C₂`. -/
private lemma clique12_unique_third {L : Fin 8 → LatinSquare 12}
    (hL : LatinSquare.MutuallyOrthogonal L) {p : Pt12} {C₁ C₂ D : Finset Pt12}
    (h₁ : IsClique12 L C₁) (h₂ : IsClique12 L C₂) (hD : IsClique12 L D)
    (hp1 : p ∈ C₁) (hp2 : p ∈ C₂) (hpD : p ∈ D)
    (hne12 : C₁ ≠ C₂) (hD1 : D ≠ C₁) (hD2 : D ≠ C₂) :
    D = thirdClique L p C₁ C₂ := by
  obtain ⟨h₃, _, _, _, hcov⟩ := thirdClique_spec hL h₁ h₂ hp1 hp2 hne12
  have hsub : D.erase p ⊆ thirdClique L p C₁ C₂ := by
    intro x hx
    simp only [Finset.mem_erase] at hx
    have hxN : x ∈ nbrs L p := mem_nbrs.mpr (hD.2 p hpD x hx.2 hx.1.symm)
    rcases hcov x hxN with hx1 | hx2 | hx3
    · exfalso
      have hge : 2 ≤ (D ∩ C₁).card := by
        have hs : ({p, x} : Finset Pt12) ⊆ D ∩ C₁ := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> simp_all
        exact (by rw [Finset.card_pair hx.1.symm] : 2 ≤ _).trans (Finset.card_le_card hs)
      exact hD1 (clique12_eq_of_inter_two hL hD h₁ hge)
    · exfalso
      have hge : 2 ≤ (D ∩ C₂).card := by
        have hs : ({p, x} : Finset Pt12) ⊆ D ∩ C₂ := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> simp_all
        exact (by rw [Finset.card_pair hx.1.symm] : 2 ≤ _).trans (Finset.card_le_card hs)
      exact hD2 (clique12_eq_of_inter_two hL hD h₂ hge)
    · exact hx3
  have hDsub : D ⊆ thirdClique L p C₁ C₂ := by
    intro x hx
    by_cases hxp : x = p
    · subst hxp; exact Finset.mem_insert_self _ _
    · exact hsub (Finset.mem_erase.mpr ⟨hxp, hx⟩)
  exact Finset.eq_of_subset_of_card_le hDsub (by rw [h₃.1, hD.1])

/-- Parallelism Lemma: any two distinct 12-cliques both disjoint from `T₀` are disjoint. -/
private lemma disjoint_from_T0_pairwise_disjoint {L : Fin 8 → LatinSquare 12}
    (hL : LatinSquare.MutuallyOrthogonal L) {T₀ C₁ C₂ : Finset Pt12}
    (hT₀ : IsClique12 L T₀) (h₁ : IsClique12 L C₁) (h₂ : IsClique12 L C₂)
    (hd1 : Disjoint C₁ T₀) (hd2 : Disjoint C₂ T₀) (hne : C₁ ≠ C₂) :
    Disjoint C₁ C₂ := by
  refine Finset.disjoint_left.mpr ?_
  intro w hw1 hw2
  have hwT : w ∉ T₀ := Finset.disjoint_left.mp hd1 hw1
  obtain ⟨h₃, hw3, _, _, hcov⟩ := thirdClique_spec hL h₁ h₂ hw1 hw2 hne
  have hsub : T₀.filter (fun p => netAdj L w p) ⊆ thirdClique L w C₁ C₂ ∩ T₀ := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    refine Finset.mem_inter.mpr ⟨?_, hp.1⟩
    rcases hcov p (mem_nbrs.mpr hp.2) with h | h | h
    · exact (Finset.disjoint_left.mp hd1 h hp.1).elim
    · exact (Finset.disjoint_left.mp hd2 h hp.1).elim
    · exact h
  have hge : 2 ≤ (thirdClique L w C₁ C₂ ∩ T₀).card :=
    (by rw [clique12_adj_card hL hT₀ hwT] : 2 ≤ _).trans (Finset.card_le_card hsub)
  have heq := clique12_eq_of_inter_two hL h₃ hT₀ hge
  exact hwT (heq ▸ hw3)

/-- Build a 12-clique through `z` disjoint from `T₀` given any two distinct points in `S₀` adjacent to `z`. -/
private lemma build_disjoint_clique_through {L : Fin 8 → LatinSquare 12}
    (hL : LatinSquare.MutuallyOrthogonal L) {T₀ : Finset Pt12} (hT₀ : IsClique12 L T₀)
    {p q z : Pt12} (hp : p ∈ T₀) (hq : q ∈ T₀) (hpq : p ≠ q)
    (hzT : z ∉ T₀) (hpz : netAdj L p z) (hqz : netAdj L q z)
    (hp_sp : ∃ C, IsClique12 L C ∧ C ≠ T₀ ∧ p ∈ C)
    (hq_sp : ∃ C, IsClique12 L C ∧ C ≠ T₀ ∧ q ∈ C) :
    ∃ C, IsClique12 L C ∧ z ∈ C ∧ Disjoint C T₀ := by
  classical
  rcases hp_sp with ⟨Ap, hAp, hAp_ne, hpAp⟩
  rcases hq_sp with ⟨Aq, hAq, hAq_ne, hqAq⟩
  obtain ⟨hBp, hpBp, hBp_neT, hBp_neA, hcov_p⟩ := thirdClique_spec hL hT₀ hAp hp hpAp hAp_ne.symm
  obtain ⟨hBq, hqBq, hBq_neT, hBq_neA, hcov_q⟩ := thirdClique_spec hL hT₀ hAq hq hqAq hAq_ne.symm
  let Bp := thirdClique L p T₀ Ap
  let Bq := thirdClique L q T₀ Aq
  have hz_p : z ∈ Ap ∨ z ∈ Bp := by
    rcases hcov_p z (mem_nbrs.mpr hpz) with h | h | h
    · exact (hzT h).elim
    · exact Or.inl h
    · exact Or.inr h
  have hz_q : z ∈ Aq ∨ z ∈ Bq := by
    rcases hcov_q z (mem_nbrs.mpr hqz) with h | h | h
    · exact (hzT h).elim
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨Xp, hXp, hpXp, hXp_neT, hzXp⟩ :
      ∃ Xp, IsClique12 L Xp ∧ p ∈ Xp ∧ Xp ≠ T₀ ∧ z ∈ Xp := by
    rcases hz_p with h | h
    · exact ⟨Ap, hAp, hpAp, hAp_ne, h⟩
    · exact ⟨Bp, hBp, hpBp, hBp_neT, h⟩
  obtain ⟨Xq, hXq, hqXq, hXq_neT, hzXq⟩ :
      ∃ Xq, IsClique12 L Xq ∧ q ∈ Xq ∧ Xq ≠ T₀ ∧ z ∈ Xq := by
    rcases hz_q with h | h
    · exact ⟨Aq, hAq, hqAq, hAq_ne, h⟩
    · exact ⟨Bq, hBq, hqBq, hBq_neT, h⟩
  have hXne : Xp ≠ Xq := by
    intro heq
    rw [heq] at hpXp
    have hge : 2 ≤ (Xq ∩ T₀).card := by
      have hs : ({p, q} : Finset Pt12) ⊆ Xq ∩ T₀ := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
      exact (by rw [Finset.card_pair hpq] : 2 ≤ _).trans (Finset.card_le_card hs)
    exact hXq_neT (clique12_eq_of_inter_two hL hXq hT₀ hge)
  obtain ⟨hC, hzC, hC_neXp, hC_neXq, _⟩ := thirdClique_spec hL hXp hXq hzXp hzXq hXne
  let C := thirdClique L z Xp Xq
  refine ⟨C, hC, hzC, Finset.disjoint_left.mpr ?_⟩
  intro r hrC hrT
  have hzr : netAdj L z r := hC.2 z hzC r hrC (fun h => hzT (h ▸ hrT))
  have hr_pair : r = p ∨ r = q := by
    have hsub : ({p, q} : Finset Pt12) ⊆ T₀.filter (fun y => netAdj L z y) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hp, netAdj_symm hpz⟩
      · exact Finset.mem_filter.mpr ⟨hq, netAdj_symm hqz⟩
    have heq : ({p, q} : Finset Pt12) = T₀.filter (fun y => netAdj L z y) :=
      Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_pair hpq, clique12_adj_card hL hT₀ hzT])
    have hmem : r ∈ ({p, q} : Finset Pt12) := by
      rw [heq]; exact Finset.mem_filter.mpr ⟨hrT, hzr⟩
    simpa using hmem
  rcases hr_pair with rfl | rfl
  · have hge : 2 ≤ (C ∩ Xp).card := by
      have hs : ({z, r} : Finset Pt12) ⊆ C ∩ Xp := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
      exact (by rw [Finset.card_pair (fun h : z = r => hzT (h ▸ hp))] : 2 ≤ _).trans
        (Finset.card_le_card hs)
    exact hC_neXp (clique12_eq_of_inter_two hL hC hXp hge)
  · have hge : 2 ≤ (C ∩ Xq).card := by
      have hs : ({z, r} : Finset Pt12) ⊆ C ∩ Xq := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
      exact (by rw [Finset.card_pair (fun h : z = r => hzT (h ▸ hq))] : 2 ≤ _).trans
        (Finset.card_le_card hs)
    exact hC_neXq (clique12_eq_of_inter_two hL hC hXq hge)

/-- Every `z ∉ T₀` has `T₀.filter (netAdj L z ·)` of card 2, and each pair `{p, q} ⊆ T₀`
has exactly 2 points `z ∉ T₀` adjacent to both `p` and `q`. -/
private lemma common_outside_card {L : Fin 8 → LatinSquare 12}
    (hL : LatinSquare.MutuallyOrthogonal L) {T₀ : Finset Pt12} (hT₀ : IsClique12 L T₀)
    {p q : Pt12} (hp : p ∈ T₀) (hq : q ∈ T₀) (hpq : p ≠ q) :
    ((Finset.univ \ T₀).filter fun z => netAdj L p z ∧ netAdj L q z).card = 2 := by
  let M := nbrs L p ∩ nbrs L q
  let A := (T₀.erase p).erase q
  have hA_sub : A ⊆ M := by
    intro y hy
    simp only [A, Finset.mem_erase] at hy
    exact Finset.mem_inter.mpr ⟨mem_nbrs.mpr (hT₀.2 p hp y hy.2.2 hy.2.1.symm),
                                mem_nbrs.mpr (hT₀.2 q hq y hy.2.2 hy.1.symm)⟩
  have hA_card : A.card = 10 := by
    have hqm : q ∈ T₀.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
    rw [Finset.card_erase_of_mem hqm, Finset.card_erase_of_mem hp, hT₀.1]
  have heq : (Finset.univ \ T₀).filter (fun z => netAdj L p z ∧ netAdj L q z) = M \ A := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      M, Finset.mem_inter, mem_nbrs, A, Finset.mem_erase]
    constructor
    · rintro ⟨hzT, hpz, hqz⟩
      exact ⟨⟨hpz, hqz⟩, fun h => hzT h.2.2⟩
    · rintro ⟨⟨hpz, hqz⟩, hnA⟩
      refine ⟨?_, hpz, hqz⟩
      intro hzT
      exact hnA ⟨hqz.1.symm, hpz.1.symm, hzT⟩
  rw [heq, Finset.card_sdiff_of_subset hA_sub, card_common_nbrs hL (hT₀.2 p hp q hq hpq), hA_card]

private lemma card_Z {L : Fin 8 → LatinSquare 12}
    (hL : LatinSquare.MutuallyOrthogonal L) {T₀ S₀ : Finset Pt12}
    (hT₀ : IsClique12 L T₀) (hS₀ : S₀ ⊆ T₀) :
    let Z := (Finset.univ \ T₀).filter fun z => T₀.filter (fun p => netAdj L z p) ⊆ S₀
    Z.card = S₀.card * (S₀.card - 1) := by
  classical
  intro Z
  have h2Z : 2 * Z.card = ∑ p ∈ S₀, ∑ q ∈ S₀.erase p,
      ((Finset.univ \ T₀).filter fun z => netAdj L p z ∧ netAdj L q z).card := by
    have hleft : 2 * Z.card = ∑ z ∈ Z, (T₀.filter fun p => netAdj L z p).card := by
      have : ∀ z ∈ Z, (T₀.filter fun p => netAdj L z p).card = 2 := by
        intro z hz
        exact clique12_adj_card hL hT₀ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
    have hpair : ∀ z ∈ Z,
        ((S₀.filter fun p => netAdj L z p).offDiag).card = 2 := by
      intro z hz
      have hsub : T₀.filter (fun p => netAdj L z p) ⊆ S₀ := (Finset.mem_filter.mp hz).2
      have heq : S₀.filter (fun p => netAdj L z p) = T₀.filter (fun p => netAdj L z p) := by
        ext p; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hpS, hzp⟩; exact ⟨hS₀ hpS, hzp⟩
        · rintro ⟨hpT, hzp⟩; exact ⟨hsub (Finset.mem_filter.mpr ⟨hpT, hzp⟩), hzp⟩
      rw [Finset.offDiag_card, heq, clique12_adj_card hL hT₀
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2]
    have hcount : ∑ z ∈ Z, ((S₀.filter fun p => netAdj L z p).offDiag).card =
        ∑ p ∈ S₀, ∑ q ∈ S₀.erase p,
          ((Finset.univ \ T₀).filter fun z => netAdj L p z ∧ netAdj L q z).card := by
      have h1 : ∀ z ∈ Z, ((S₀.filter fun p => netAdj L z p).offDiag).card =
          ∑ p ∈ S₀, ∑ q ∈ S₀.erase p, if netAdj L p z ∧ netAdj L q z then 1 else 0 := by
        intro z _
        let A := S₀.filter fun p => netAdj L z p
        change A.offDiag.card = _
        have hdiag : A.offDiag.card = ∑ p ∈ A, (A.erase p).card := by
          rw [Finset.offDiag_card]
          have hterm : ∀ p ∈ A, (A.erase p).card = A.card - 1 := fun p hp => Finset.card_erase_of_mem hp
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Nat.mul_sub_left_distrib, mul_one]
        rw [hdiag]
        have hstep1 : ∑ p ∈ A, (A.erase p).card =
            ∑ p ∈ S₀, if netAdj L z p then (A.erase p).card else 0 := by
          rw [← Finset.sum_filter]
        rw [hstep1]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hstep2 : (A.erase p).card = ∑ q ∈ S₀.erase p, if netAdj L z q then 1 else 0 := by
          rw [← Finset.card_filter]
          congr 1
          ext q
          simp [A, and_comm, and_left_comm]
        by_cases h1 : netAdj L p z
        · have h1' : netAdj L z p := netAdj_symm h1
          simp only [h1', ↓reduceIte, hstep2]
          refine Finset.sum_congr rfl fun q _ => ?_
          by_cases h2 : netAdj L q z
          · simp [h1, h2, netAdj_symm h2]
          · have h2' : ¬ netAdj L z q := fun h => h2 (netAdj_symm h)
            simp [h1, h2, h2']
        · have h1' : ¬ netAdj L z p := fun h => h1 (netAdj_symm h)
          simp [h1, h1']
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
      have hqS : q ∈ S₀ := (Finset.mem_erase.mp hq).2
      rw [Finset.card_filter]
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro z hz hznZ
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hz
      by_cases hcond : netAdj L p z ∧ netAdj L q z
      · exfalso
        apply hznZ
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩, ?_⟩
        have hsub2 : ({p, q} : Finset Pt12) ⊆ T₀.filter (fun r => netAdj L z r) := by
          intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hS₀ hp, netAdj_symm hcond.1⟩
          · exact Finset.mem_filter.mpr ⟨hS₀ hqS, netAdj_symm hcond.2⟩
        have heq2 : ({p, q} : Finset Pt12) = T₀.filter (fun r => netAdj L z r) :=
          Finset.eq_of_subset_of_card_le hsub2
            (by rw [Finset.card_pair hqp.symm, clique12_adj_card hL hT₀ hz])
        rw [← heq2]
        intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl <;> assumption
      · simp [hcond]
    have hl : 2 * Z.card = ∑ z ∈ Z, ((S₀.filter fun p => netAdj L z p).offDiag).card := by
      rw [Finset.sum_congr rfl hpair, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hl, hcount]
  have hright : ∑ p ∈ S₀, ∑ q ∈ S₀.erase p,
      ((Finset.univ \ T₀).filter fun z => netAdj L p z ∧ netAdj L q z).card =
      2 * (S₀.card * (S₀.card - 1)) := by
    have hinner : ∀ p ∈ S₀, ∑ q ∈ S₀.erase p,
        ((Finset.univ \ T₀).filter fun z => netAdj L p z ∧ netAdj L q z).card =
        (S₀.card - 1) * 2 := by
      intro p hp
      have hterm : ∀ q ∈ S₀.erase p,
          ((Finset.univ \ T₀).filter fun z => netAdj L p z ∧ netAdj L q z).card = 2 := by
        intro q hq
        exact common_outside_card hL hT₀ (hS₀ hp) (hS₀ (Finset.mem_erase.mp hq).2)
          (Finset.mem_erase.mp hq).1.symm
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem hp, smul_eq_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    ring
  omega

/-- Cardinality of `W p = nbrs L p \ (T₀ ∪ Z)` for `p ∈ S₀`. -/
private lemma card_W_of_mem {L : Fin 8 → LatinSquare 12}
    (hL : LatinSquare.MutuallyOrthogonal L) {T₀ S₀ Z : Finset Pt12}
    (hT₀ : IsClique12 L T₀) (hS₀_sub : S₀ ⊆ T₀)
    (hZ_def : Z = (Finset.univ \ T₀).filter fun z => T₀.filter (fun p => netAdj L z p) ⊆ S₀)
    {p : Pt12} (hpS : p ∈ S₀) :
    (nbrs L p \ (T₀ ∪ Z)).card = 24 - 2 * S₀.card := by
  classical
  have hpT : p ∈ T₀ := hS₀_sub hpS
  have hNp_card : (nbrs L p).card = 33 := card_nbrs hL p
  have hNp_T : (nbrs L p ∩ T₀).card = 11 := by
    have heq : nbrs L p ∩ T₀ = T₀.erase p := by
      ext x; simp only [Finset.mem_inter, mem_nbrs, Finset.mem_erase]
      constructor
      · rintro ⟨hpx, hxT⟩; exact ⟨hpx.1.symm, hxT⟩
      · rintro ⟨hxp, hxT⟩; exact ⟨hT₀.2 p hpT x hxT hxp.symm, hxT⟩
    rw [heq, Finset.card_erase_of_mem hpT, hT₀.1]
  have hNp_Z : (nbrs L p ∩ Z).card = 2 * (S₀.card - 1) := by
    have hpart : nbrs L p ∩ Z = (S₀.erase p).biUnion
        (fun q => (Finset.univ \ T₀).filter fun z => netAdj L p z ∧ netAdj L q z) := by
      ext z
      rw [hZ_def]
      simp only [Finset.mem_inter, mem_nbrs, Finset.mem_biUnion, Finset.mem_erase,
        Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hpz, hzT, hsub⟩
        have hpair : (T₀.filter fun r => netAdj L z r).card = 2 := clique12_adj_card hL hT₀ hzT
        have hpmem : p ∈ T₀.filter fun r => netAdj L z r :=
          Finset.mem_filter.mpr ⟨hpT, netAdj_symm hpz⟩
        have hpos : 0 < ((T₀.filter fun r => netAdj L z r).erase p).card := by
          rw [Finset.card_erase_of_mem hpmem, hpair]; norm_num
        obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
        have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
        have hqF : q ∈ T₀.filter fun r => netAdj L z r := (Finset.mem_erase.mp hq).2
        exact ⟨q, ⟨hqp, hsub hqF⟩, hzT, hpz, netAdj_symm (Finset.mem_filter.mp hqF).2⟩
      · rintro ⟨q, ⟨hqp, hqS⟩, hzT, hpz, hqz⟩
        refine ⟨hpz, hzT, ?_⟩
        have hsub2 : ({p, q} : Finset Pt12) ⊆ T₀.filter (fun r => netAdj L z r) := by
          intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hpT, netAdj_symm hpz⟩
          · exact Finset.mem_filter.mpr ⟨hS₀_sub hqS, netAdj_symm hqz⟩
        have heq2 : ({p, q} : Finset Pt12) = T₀.filter (fun r => netAdj L z r) :=
          Finset.eq_of_subset_of_card_le hsub2
            (by rw [Finset.card_pair hqp.symm, clique12_adj_card hL hT₀ hzT])
        rw [← heq2]
        intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl <;> assumption
    have hpd : Set.PairwiseDisjoint ((S₀.erase p) : Set Pt12)
        (fun q => (Finset.univ \ T₀).filter fun z => netAdj L p z ∧ netAdj L q z) := by
      intro q₁ h₁ q₂ h₂ hq12
      refine Finset.disjoint_left.mpr ?_
      intro z hz1 hz2
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hz1 hz2
      have hzT := hz1.1
      have hsub3 : ({p, q₁, q₂} : Finset Pt12) ⊆ T₀.filter (fun r => netAdj L z r) := by
        intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hpT, netAdj_symm hz1.2.1⟩
        · exact Finset.mem_filter.mpr ⟨hS₀_sub (Finset.mem_erase.mp h₁).2, netAdj_symm hz1.2.2⟩
        · exact Finset.mem_filter.mpr ⟨hS₀_sub (Finset.mem_erase.mp h₂).2, netAdj_symm hz2.2.2⟩
      have hcard3 : ({p, q₁, q₂} : Finset Pt12).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hq12]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(Finset.mem_erase.mp h₁).1.symm, (Finset.mem_erase.mp h₂).1.symm⟩
      have hle := Finset.card_le_card hsub3
      rw [hcard3, clique12_adj_card hL hT₀ hzT] at hle
      omega
    have hterm : ∀ q ∈ S₀.erase p,
        ((Finset.univ \ T₀).filter fun z => netAdj L p z ∧ netAdj L q z).card = 2 := by
      intro q hq
      exact common_outside_card hL hT₀ hpT (hS₀_sub (Finset.mem_erase.mp hq).2)
        (Finset.mem_erase.mp hq).1.symm
    rw [hpart, Finset.card_biUnion hpd, Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_erase_of_mem hpS, smul_eq_mul, mul_comm]
  have hTZ_disj : Disjoint (nbrs L p ∩ T₀) (nbrs L p ∩ Z) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx1 hx2
    have hxZ : x ∈ Z := (Finset.mem_inter.mp hx2).2
    rw [hZ_def] at hxZ
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxZ).1).2 (Finset.mem_inter.mp hx1).2
  have hinter_eq : nbrs L p ∩ (T₀ ∪ Z) = (nbrs L p ∩ T₀) ∪ (nbrs L p ∩ Z) :=
    Finset.inter_union_distrib_left _ _ _
  have hsplit := Finset.card_inter_add_card_sdiff (nbrs L p) (T₀ ∪ Z)
  rw [hinter_eq, Finset.card_union_of_disjoint hTZ_disj, hNp_T, hNp_Z, hNp_card] at hsplit
  have hSpos : 1 ≤ S₀.card := Finset.card_pos.mpr ⟨p, hpS⟩
  have hSle : S₀.card ≤ 12 := by
    have := Finset.card_le_card hS₀_sub
    rwa [hT₀.1] at this
  omega

set_option maxRecDepth 2000 in
/-- Key Closure Lemma: if `S₀` (the set of triple points on `T₀`) has card `≥ 7`, then `S₀ = T₀`. -/
private lemma triple_points_eq_T0 {L : Fin 8 → LatinSquare 12}
    (hL : LatinSquare.MutuallyOrthogonal L) {T₀ S₀ : Finset Pt12}
    (hT₀ : IsClique12 L T₀)
    (hS₀_sub : S₀ ⊆ T₀)
    (hS₀_iff : ∀ p ∈ T₀, p ∈ S₀ ↔ ∃ C, IsClique12 L C ∧ C ≠ T₀ ∧ p ∈ C)
    (hcard : 7 ≤ S₀.card) :
    S₀ = T₀ := by
  classical
  by_contra hne_ST
  have hlt : S₀.card < 12 := by
    have hle : S₀.card ≤ T₀.card := Finset.card_le_card hS₀_sub
    rw [hT₀.1] at hle
    by_contra hge
    have heq : S₀.card = T₀.card := by rw [hT₀.1]; omega
    exact hne_ST (Finset.eq_of_subset_of_card_le hS₀_sub heq.symm.le)
  let Z := (Finset.univ \ T₀).filter fun z => T₀.filter (fun p => netAdj L z p) ⊆ S₀
  have hZ_card : Z.card = S₀.card * (S₀.card - 1) := card_Z hL hT₀ hS₀_sub
  -- For every z ∈ Z, pick a canonical 12-clique C_z through z disjoint from T₀.
  have hex_C : ∀ z : Pt12, z ∈ Z → ∃ C, IsClique12 L C ∧ z ∈ C ∧ Disjoint C T₀ := by
    intro z hz
    have hzT : z ∉ T₀ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
    have hsub : T₀.filter (fun p => netAdj L z p) ⊆ S₀ := (Finset.mem_filter.mp hz).2
    have h2 : 1 < (T₀.filter fun p => netAdj L z p).card := by
      rw [clique12_adj_card hL hT₀ hzT]; norm_num
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h2
    have hpS : p ∈ S₀ := hsub hp
    have hqS : q ∈ S₀ := hsub hq
    exact build_disjoint_clique_through hL hT₀
      (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hpq hzT
      (netAdj_symm (Finset.mem_filter.mp hp).2) (netAdj_symm (Finset.mem_filter.mp hq).2)
      ((hS₀_iff p (hS₀_sub hpS)).mp hpS) ((hS₀_iff q (hS₀_sub hqS)).mp hqS)
  let Cfam : Finset (Finset Pt12) :=
    Finset.univ.filter fun C => IsClique12 L C ∧ Disjoint C T₀ ∧ ∃ z ∈ Z, z ∈ C
  have hCfam_disj : Set.PairwiseDisjoint (Cfam : Set (Finset Pt12)) id := by
    intro C₁ h₁ C₂ h₂ hne
    have h1' := (Finset.mem_filter.mp h₁).2
    have h2' := (Finset.mem_filter.mp h₂).2
    exact disjoint_from_T0_pairwise_disjoint hL hT₀ h1'.1 h2'.1 h1'.2.1 h2'.2.1 hne
  have hZ_cov : ∀ z ∈ Z, ∃ C ∈ Cfam, z ∈ C := by
    intro z hz
    obtain ⟨C, hC, hzC, hd⟩ := hex_C z hz
    exact ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC, hd, z, hz, hzC⟩, hzC⟩
  -- For each p ∈ S₀, choose a pair of complementary 12-cliques Ap, Bp through p.
  have hAB : ∀ p ∈ S₀, ∃ A B : Finset Pt12,
      IsClique12 L A ∧ IsClique12 L B ∧ p ∈ A ∧ p ∈ B ∧
      A ≠ T₀ ∧ B ≠ T₀ ∧ A ≠ B ∧
      (∀ x ∈ nbrs L p, x ∈ T₀ ∨ x ∈ A ∨ x ∈ B) := by
    intro p hpS
    have hpT : p ∈ T₀ := hS₀_sub hpS
    obtain ⟨A, hA, hAne, hpA⟩ := (hS₀_iff p hpT).mp hpS
    obtain ⟨hB, hpB, hBneT, hBneA, hcov⟩ := thirdClique_spec hL hT₀ hA hpT hpA hAne.symm
    exact ⟨A, thirdClique L p T₀ A, hA, hB, hpA, hpB, hAne, hBneT, hBneA.symm, hcov⟩
  -- Key claim: for every C ∈ Cfam and every p ∈ S₀, every u ∈ C adjacent to p lies in Z!
  have hC_adj_in_Z : ∀ C ∈ Cfam, ∀ p ∈ S₀, ∀ u ∈ C, netAdj L p u → u ∈ Z := by
    intro C hC p hpS u huC hpu
    have hCspec := (Finset.mem_filter.mp hC).2
    have hCcliq := hCspec.1
    have hCdisj := hCspec.2.1
    have huT : u ∉ T₀ := Finset.disjoint_left.mp hCdisj huC
    have hpT : p ∈ T₀ := hS₀_sub hpS
    obtain ⟨A, B, hA, hB, hpA, hpB, hAneT, hBneT, _, hcov⟩ := hAB p hpS
    obtain ⟨X, hX, hpX, hXneT, huX⟩ : ∃ X, IsClique12 L X ∧ p ∈ X ∧ X ≠ T₀ ∧ u ∈ X := by
      rcases hcov u (mem_nbrs.mpr hpu) with h | h | h
      · exact (huT h).elim
      · exact ⟨A, hA, hpA, hAneT, h⟩
      · exact ⟨B, hB, hpB, hBneT, h⟩
    have hCneX : C ≠ X := fun heq => Finset.disjoint_left.mp hCdisj (heq ▸ hpX) hpT
    obtain ⟨hD, huD, hDneC, hDneX, hcov_u⟩ := thirdClique_spec hL hCcliq hX huC huX hCneX
    let D := thirdClique L u C X
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huT⟩, ?_⟩
    intro q hq
    have hqT : q ∈ T₀ := (Finset.mem_filter.mp hq).1
    have huq : netAdj L u q := (Finset.mem_filter.mp hq).2
    by_cases hqp : q = p
    · subst hqp; exact hpS
    · have hqC : q ∉ C := Finset.disjoint_right.mp hCdisj hqT
      have hqX : q ∉ X := by
        intro hqX
        have hge : 2 ≤ (X ∩ T₀).card := by
          have hs : ({p, q} : Finset Pt12) ⊆ X ∩ T₀ := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
          exact (by rw [Finset.card_pair (Ne.symm hqp)] : 2 ≤ _).trans (Finset.card_le_card hs)
        exact hXneT (clique12_eq_of_inter_two hL hX hT₀ hge)
      have hqD : q ∈ D := by
        rcases hcov_u q (mem_nbrs.mpr huq) with h | h | h
        · exact (hqC h).elim
        · exact (hqX h).elim
        · exact h
      have hDneT : D ≠ T₀ := fun heq => huT (heq ▸ huD)
      exact (hS₀_iff q hqT).mpr ⟨D, hD, hDneT, hqD⟩
  -- For every C ∈ Cfam, |C ∩ Z| = S₀.card!
  have hCZ_card : ∀ C ∈ Cfam, (C ∩ Z).card = S₀.card := by
    intro C hC
    have hCspec := (Finset.mem_filter.mp hC).2
    have hCcliq := hCspec.1
    have hCdisj := hCspec.2.1
    have h1 : ∑ u ∈ C ∩ Z, (S₀.filter fun p => netAdj L p u).card = 2 * (C ∩ Z).card := by
      have hterm : ∀ u ∈ C ∩ Z, (S₀.filter fun p => netAdj L p u).card = 2 := by
        intro u hu
        have huZ : u ∈ Z := (Finset.mem_inter.mp hu).2
        have huT : u ∉ T₀ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp huZ).1).2
        have hsub : T₀.filter (fun p => netAdj L u p) ⊆ S₀ := (Finset.mem_filter.mp huZ).2
        have heq : S₀.filter (fun p => netAdj L p u) = T₀.filter (fun p => netAdj L u p) := by
          ext p; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hpS, hpu⟩; exact ⟨hS₀_sub hpS, netAdj_symm hpu⟩
          · rintro ⟨hpT, hup⟩; exact ⟨hsub (Finset.mem_filter.mpr ⟨hpT, hup⟩), netAdj_symm hup⟩
        rw [heq, clique12_adj_card hL hT₀ huT]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ p ∈ S₀, ((C ∩ Z).filter fun u => netAdj L p u).card = 2 * S₀.card := by
      have hterm : ∀ p ∈ S₀, ((C ∩ Z).filter fun u => netAdj L p u).card = 2 := by
        intro p hpS
        have hpC : p ∉ C := Finset.disjoint_right.mp hCdisj (hS₀_sub hpS)
        have heq : (C ∩ Z).filter (fun u => netAdj L p u) = C.filter (fun u => netAdj L p u) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_inter]
          constructor
          · rintro ⟨⟨huC, _⟩, hpu⟩; exact ⟨huC, hpu⟩
          · rintro ⟨huC, hpu⟩; exact ⟨⟨huC, hC_adj_in_Z C hC p hpS u huC hpu⟩, hpu⟩
        rw [heq, clique12_adj_card hL hCcliq hpC]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    have hswap : ∑ u ∈ C ∩ Z, (S₀.filter fun p => netAdj L p u).card =
        ∑ p ∈ S₀, ((C ∩ Z).filter fun u => netAdj L p u).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    omega
  -- Therefore Cfam.card * S₀.card = Z.card = S₀.card * (S₀.card - 1), so Cfam.card = S₀.card - 1!
  have hCfam_card : Cfam.card = S₀.card - 1 := by
    have hpart : Z = Cfam.biUnion (fun C => C ∩ Z) := by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · intro hz
        obtain ⟨C, hC, hzC⟩ := hZ_cov z hz
        exact ⟨C, hC, hzC, hz⟩
      · rintro ⟨_, _, _, hz⟩; exact hz
    have hpd : Set.PairwiseDisjoint (Cfam : Set (Finset Pt12)) (fun C => C ∩ Z) := by
      intro C₁ h₁ C₂ h₂ hne
      exact (hCfam_disj h₁ h₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have hsum : Z.card = Cfam.card * S₀.card := by
      rw [hpart, Finset.card_biUnion hpd, Finset.sum_congr rfl hCZ_card, Finset.sum_const, smul_eq_mul]
    rw [hZ_card] at hsum
    have hpos : 0 < S₀.card := by
      have : 7 ≤ S₀.card := hcard
      omega
    nlinarith
  -- Define U = T₀ ∪ Z ∪ ⋃_{p ∈ S₀} ((nbrs L p) \ (T₀ ∪ Z)).
  let W : Pt12 → Finset Pt12 := fun p => nbrs L p \ (T₀ ∪ Z)
  let U : Finset Pt12 := T₀ ∪ Z ∪ S₀.biUnion W
  -- Show every C \ Z is contained in univ \ U!
  have houtside_sub : Cfam.biUnion (fun C => C \ Z) ⊆ Finset.univ \ U := by
    intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_sdiff] at hx
    rcases hx with ⟨C, hC, hxC, hxZ⟩
    have hCdisj : Disjoint C T₀ := (Finset.mem_filter.mp hC).2.2.1
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [U, Finset.mem_union, Finset.mem_biUnion, W, Finset.mem_sdiff, not_or, not_exists]
    refine ⟨⟨Finset.disjoint_left.mp hCdisj hxC, hxZ⟩, ?_⟩
    rintro p ⟨hpS, hpx, _, _⟩
    exact hxZ (hC_adj_in_Z C hC p hpS x hxC (mem_nbrs.mp hpx))
  -- Lower bound: |⋃ (C \ Z)| = (S₀.card - 1) * (12 - S₀.card).
  have hlow : (Cfam.biUnion (fun C => C \ Z)).card = (S₀.card - 1) * (12 - S₀.card) := by
    have hpd : Set.PairwiseDisjoint (Cfam : Set (Finset Pt12)) (fun C => C \ Z) := by
      intro C₁ h₁ C₂ h₂ hne
      exact (hCfam_disj h₁ h₂ hne).mono Finset.sdiff_subset Finset.sdiff_subset
    have hterm : ∀ C ∈ Cfam, (C \ Z).card = 12 - S₀.card := by
      intro C hC
      have hCcliq := (Finset.mem_filter.mp hC).2.1
      have h := Finset.card_inter_add_card_sdiff C Z
      rw [hCZ_card C hC, hCcliq.1] at h
      omega
    rw [Finset.card_biUnion hpd, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hCfam_card]
  -- Compute |U| = 12 + S₀.card * (S₀.card - 1) + S₀.card * (24 - 2 * S₀.card).
  have hW_disj : Set.PairwiseDisjoint (S₀ : Set Pt12) W := by
    intro p hp q hq hpq
    refine Finset.disjoint_left.mpr ?_
    intro x hxp hxq
    simp only [W, Finset.mem_sdiff, Finset.mem_union, not_or, mem_nbrs] at hxp hxq
    apply hxp.2.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxp.2.1⟩, ?_⟩
    have hsub2 : ({p, q} : Finset Pt12) ⊆ T₀.filter (fun r => netAdj L x r) := by
      intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hS₀_sub hp, netAdj_symm hxp.1⟩
      · exact Finset.mem_filter.mpr ⟨hS₀_sub hq, netAdj_symm hxq.1⟩
    have heq2 : ({p, q} : Finset Pt12) = T₀.filter (fun r => netAdj L x r) :=
      Finset.eq_of_subset_of_card_le hsub2
        (by rw [Finset.card_pair hpq, clique12_adj_card hL hT₀ hxp.2.1])
    rw [← heq2]
    intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> assumption
  have hW_card : ∀ p ∈ S₀, (W p).card = 24 - 2 * S₀.card :=
    fun _ hpS => card_W_of_mem hL hT₀ hS₀_sub rfl hpS
  have hU_card : U.card = 12 + S₀.card * (S₀.card - 1) + S₀.card * (24 - 2 * S₀.card) := by
    have hTZ_disj : Disjoint T₀ Z := by
      refine Finset.disjoint_left.mpr ?_
      intro x hxT hxZ
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxZ).1).2 hxT
    have hW_disj_TZ : Disjoint (T₀ ∪ Z) (S₀.biUnion W) := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx1 hx2
      rcases Finset.mem_biUnion.mp hx2 with ⟨p, _, hxW⟩
      exact (Finset.mem_sdiff.mp hxW).2 hx1
    change ((T₀ ∪ Z) ∪ S₀.biUnion W).card = _
    rw [Finset.card_union_of_disjoint hW_disj_TZ, Finset.card_union_of_disjoint hTZ_disj,
      Finset.card_biUnion hW_disj, Finset.sum_congr rfl hW_card, Finset.sum_const, smul_eq_mul,
      hT₀.1, hZ_card]
  have hineq := Finset.card_le_card houtside_sub
  rw [hlow, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    show Fintype.card Pt12 = 144 from by norm_num [Pt12], hU_card] at hineq
  -- For 7 ≤ t ≤ 11: (t - 1)(12 - t) > 144 - (12 + t(t - 1) + t(24 - 2t)) = (12 - t)(11 - t)!
  have ht7 : 7 ≤ S₀.card := hcard
  have ht11 : S₀.card ≤ 11 := by omega
  generalize S₀.card = t at ht7 ht11 hineq
  interval_cases t <;> omega

end Mol12R1H2

theorem OMA.solution : OMA.R_LatinSquare_molsOrder12_R1.H2 := by
  classical
  intro L σ R hL hσ hR hspokes
  let T₀ := transSet σ
  have hT₀ : IsClique12 L T₀ := transSet_isClique12 hσ
  have hR_sub : R.image (fun r => (r, σ r)) ⊆
      T₀.filter (fun p => ∃ C, IsClique12 L C ∧ C ≠ T₀ ∧ p ∈ C) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩, ?_⟩
    obtain ⟨τ, hτne, hτr, hτ⟩ := hspokes r hr
    refine ⟨transSet τ, transSet_isClique12 hτ, ?_, ?_⟩
    · intro heq
      apply hτne
      funext i
      have hi : (i, τ i) ∈ transSet σ := by
        change (i, τ i) ∈ T₀
        rw [← heq]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      rcases Finset.mem_image.mp hi with ⟨j, _, hj⟩
      have hij : j = i := congrArg Prod.fst hj
      have hsnd : σ j = τ i := congrArg Prod.snd hj
      rw [hij] at hsnd
      exact hsnd.symm
    · refine Finset.mem_image.mpr ⟨r, Finset.mem_univ _, ?_⟩
      exact Prod.ext rfl hτr
  have hS₀_ge7 : 7 ≤ (T₀.filter fun p => ∃ C, IsClique12 L C ∧ C ≠ T₀ ∧ p ∈ C).card := by
    have hcard_img : (R.image fun r => (r, σ r)).card = 7 := by
      rw [Finset.card_image_of_injective]
      · exact hR
      · intro r₁ r₂ h; exact congrArg Prod.fst h
    exact hcard_img ▸ Finset.card_le_card hR_sub
  have hS₀_eq : (T₀.filter fun p => ∃ C, IsClique12 L C ∧ C ≠ T₀ ∧ p ∈ C) = T₀ :=
    triple_points_eq_T0 hL hT₀ (Finset.filter_subset _ _)
      (fun p hp => by simp [hp]) hS₀_ge7
  -- Every point z ∉ T₀ lies on a 12-clique C disjoint from T₀!
  have hex_disj : ∀ z : Pt12, z ∉ T₀ → ∃ C, IsClique12 L C ∧ z ∈ C ∧ Disjoint C T₀ := by
    intro z hzT
    have h2 : 1 < (T₀.filter fun p => netAdj L z p).card := by
      rw [clique12_adj_card hL hT₀ hzT]; norm_num
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h2
    have hpT : p ∈ T₀ := (Finset.mem_filter.mp hp).1
    have hqT : q ∈ T₀ := (Finset.mem_filter.mp hq).1
    have hpS : p ∈ T₀.filter fun p => ∃ C, IsClique12 L C ∧ C ≠ T₀ ∧ p ∈ C := by
      rw [hS₀_eq]; exact hpT
    have hqS : q ∈ T₀.filter fun p => ∃ C, IsClique12 L C ∧ C ≠ T₀ ∧ p ∈ C := by
      rw [hS₀_eq]; exact hqT
    exact build_disjoint_clique_through hL hT₀ hpT hqT hpq hzT
      (netAdj_symm (Finset.mem_filter.mp hp).2) (netAdj_symm (Finset.mem_filter.mp hq).2)
      (Finset.mem_filter.mp hpS).2 (Finset.mem_filter.mp hqS).2
  -- Partition Pt12 into 12 pairwise disjoint 12-cliques: T₀ and all cliques disjoint from T₀.
  let Pcls : Finset (Finset Pt12) :=
    insert T₀ (Finset.univ.filter fun C => IsClique12 L C ∧ Disjoint C T₀)
  have hPcls_clique : ∀ C ∈ Pcls, IsClique12 L C := by
    intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC'
    · exact hT₀
    · exact (Finset.mem_filter.mp hC').2.1
  have hPcls_disj : Set.PairwiseDisjoint (Pcls : Set (Finset Pt12)) id := by
    intro C₁ h₁ C₂ h₂ hne
    rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
    rcases Finset.mem_insert.mp h₂ with rfl | h₂'
    · exact (hne rfl).elim
    · exact (Finset.mem_filter.mp h₂').2.2.symm
    · exact (Finset.mem_filter.mp h₁').2.2
    · exact disjoint_from_T0_pairwise_disjoint hL hT₀
        (Finset.mem_filter.mp h₁').2.1 (Finset.mem_filter.mp h₂').2.1
        (Finset.mem_filter.mp h₁').2.2 (Finset.mem_filter.mp h₂').2.2 hne
  have hPcls_cov : ∀ x : Pt12, ∃ C ∈ Pcls, x ∈ C := by
    intro x
    by_cases hx : x ∈ T₀
    · exact ⟨T₀, Finset.mem_insert_self _ _, hx⟩
    · obtain ⟨C, hC, hxC, hd⟩ := hex_disj x hx
      exact ⟨C, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC, hd⟩), hxC⟩
  have hPcls_card : Pcls.card = 12 := by
    have hunion : Pcls.biUnion id = Finset.univ := by
      ext x; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      exact hPcls_cov x
    have hsum : (Pcls.biUnion id).card = Pcls.card * 12 := by
      rw [Finset.card_biUnion hPcls_disj]
      simp only [id_eq]
      rw [Finset.sum_congr rfl (fun C hC => (hPcls_clique C hC).1), Finset.sum_const, smul_eq_mul]
    rw [hunion, Finset.card_univ, show Fintype.card Pt12 = 144 from by norm_num [Pt12]] at hsum
    omega
  -- Enumerate Pcls by Fin 12 and define the 9th Latin square L8.
  let e : Fin 12 ≃ {C // C ∈ Pcls} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hPcls_card])).symm
  have huniq : ∀ p : Pt12, ∃ s : Fin 12, p ∈ (e s).val := by
    intro p
    obtain ⟨C, hC, hpC⟩ := hPcls_cov p
    exact ⟨e.symm ⟨C, hC⟩, by simpa using hpC⟩
  have huniq_eq : ∀ {p : Pt12} {s₁ s₂ : Fin 12},
      p ∈ (e s₁).val → p ∈ (e s₂).val → s₁ = s₂ := by
    intro p s₁ s₂ h₁ h₂
    by_contra hne
    have hCne : (e s₁).val ≠ (e s₂).val := by
      intro heq
      exact hne (e.injective (Subtype.ext heq))
    exact Finset.disjoint_left.mp (hPcls_disj (e s₁).property (e s₂).property hCne) h₁ h₂
  let f8 : Pt12 → Fin 12 := fun p => Classical.choose (huniq p)
  have hf8_mem : ∀ p : Pt12, p ∈ (e (f8 p)).val := fun p => Classical.choose_spec (huniq p)
  have hsame_adj : ∀ {p q : Pt12}, f8 p = f8 q → p ≠ q → netAdj L p q := by
    intro p q heq hneq
    have hp : p ∈ (e (f8 q)).val := heq ▸ hf8_mem p
    exact (hPcls_clique _ (e (f8 q)).property).2 p hp q (hf8_mem q) hneq
  let L8 : LatinSquare 12 := {
    mat := Matrix.of fun r c => f8 (r, c)
    row_injective := fun r c₁ c₂ h => by
      dsimp only [Matrix.of_apply] at h
      by_contra hc
      exact (hsame_adj h (fun hp => hc (congrArg Prod.snd hp))).2.1 rfl
    col_injective := fun c r₁ r₂ h => by
      dsimp only [Matrix.transpose_apply, Matrix.of_apply] at h
      by_contra hr
      exact (hsame_adj h (fun hp => hr (congrArg Prod.fst hp))).2.2.1 rfl
  }
  have hL8_orth : ∀ a : Fin 8, LatinSquare.Orthogonal (L a) L8 := by
    intro a p q hpq
    have h1 : (L a).mat p.1 p.2 = (L a).mat q.1 q.2 := congrArg Prod.fst hpq
    have h2 : f8 p = f8 q := congrArg Prod.snd hpq
    by_contra hneq
    exact (hsame_adj h2 hneq).2.2.2 a h1
  refine ⟨Fin.snoc L L8, ?_⟩
  intro i j
  refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
  · intro hij; exact (hij rfl).elim
  · intro j' _
    rw [Fin.snoc_last, Fin.snoc_castSucc]
    intro p q hpq
    exact hL8_orth j' (Prod.ext (congrArg Prod.snd hpq) (congrArg Prod.fst hpq))
  · intro i' _
    rw [Fin.snoc_castSucc, Fin.snoc_last]
    exact hL8_orth i'
  · intro i' j' hij
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact hL (fun h => hij (by subst h; rfl))
