import OMAReductions.R_opg_strong_colorability_R1_H1_R1_H2_R1

open Finset SimpleGraph OMA.S_opg_strong_colorability

section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- A small block always extends. For a larger block it suffices that
-- each color is used at most once on the previously colored set.
private lemma fitBlock (B C : Finset V) (c : V → Fin (2 * G.maxDegree))
    (bound : B.card ≤ 2 * G.maxDegree)
    (inj : G.maxDegree < B.card → ∀ x ∈ C, ∀ y ∈ C, c x = c y → x = y) :
    ∃ f : B → Fin (2 * G.maxDegree), Function.Injective f ∧
      ∀ w : B, ∀ x ∈ C, G.Adj w.val x → f w ≠ c x := by
  let bad (w : B) := ((G.neighborFinset w.val) ∩ C).image c
  let avail (w : B) := univ \ bad w
  have deg (x : V) : (G.neighborFinset x).card ≤ G.maxDegree := by
    rw [G.card_neighborFinset_eq_degree]
    exact G.degree_le_maxDegree x
  have room (w : B) : G.maxDegree ≤ (avail w).card := by
    have lim : (bad w).card ≤ G.maxDegree :=
      card_image_le.trans ((card_le_card inter_subset_left).trans (deg w.val))
    dsimp only [avail]
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have hall : ∀ s : Finset B, s.card ≤ (s.biUnion avail).card := by
    intro s
    by_cases empty : s.card = 0
    · omega
    obtain ⟨w,hw⟩ := card_pos.mp (Nat.pos_of_ne_zero empty)
    by_cases few : s.card ≤ G.maxDegree
    · exact few.trans ((room w).trans (card_le_card (subset_biUnion_of_mem avail hw)))
    have size : s.card ≤ B.card := by simpa using s.card_le_univ
    have all : univ ⊆ s.biUnion avail := by
      intro a ha
      by_contra absent
      have forbidden : ∀ u ∈ s, a ∈ bad u := by
        intro u hu
        by_contra allowed
        exact absent (mem_biUnion.mpr ⟨u,hu,mem_sdiff.mpr ⟨ha,allowed⟩⟩)
      obtain ⟨x,hx,eqx⟩ := mem_image.mp (forbidden w hw)
      have sub : s.image Subtype.val ⊆ G.neighborFinset x := by
        intro z hz
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
        obtain ⟨y,hy,eqy⟩ := mem_image.mp (forbidden u hu)
        have e := inj (by omega) y (mem_inter.mp hy).2 x (mem_inter.mp hx).2
          (eqy.trans eqx.symm)
        subst y
        exact (G.mem_neighborFinset _ _).mpr
          ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1).symm
      have lim := (card_le_card sub).trans (deg x)
      rw [card_image_of_injective _ Subtype.val_injective] at lim
      omega
    have enough := card_le_card all
    rw [card_univ,Fintype.card_fin] at enough
    exact size.trans (bound.trans enough)
  obtain ⟨f,hf,allowed⟩ := (all_card_le_biUnion_card_iff_existsInjective' avail).mp hall
  refine ⟨f,hf,?_⟩
  intro w x hx adj eq
  exact (mem_sdiff.mp (allowed w)).2 (mem_image.mpr
    ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj,hx⟩,eq.symm⟩)

private lemma smallOrder (pos : 0 < G.maxDegree)
    (size : Fintype.card V ≤ 3 * G.maxDegree + 1) :
    IsStronglyColorable G (2 * G.maxDegree) := by
  intro part bound
  let r := 2 * G.maxDegree
  let base : Fin r := ⟨0,by dsimp [r]; omega⟩
  let Good (S : Finset V) (c : V → Fin r) : Prop :=
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v ∨ part u = part v → c u ≠ c v
  have color : ∀ S : Finset V, ∃ c, Good S c := by
    intro S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      rcases S.eq_empty_or_nonempty with e | ⟨a,ha⟩
      · exact ⟨fun _ => base,fun u hu => (show False by simp [e] at hu).elim⟩
      let B := S.filter (fun x => part x = part a)
      let C := S \ B
      have bsub : B ⊆ S := filter_subset _ _
      have bc : B.card ≤ 2 * G.maxDegree := by
        apply le_trans _ (bound (part a))
        exact card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
      have smaller : C ⊂ S := sdiff_ssubset bsub ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
      obtain ⟨c,good,inject⟩ : ∃ c, Good C c ∧
          (G.maxDegree < B.card → ∀ x ∈ C, ∀ y ∈ C, c x = c y → x = y) := by
        by_cases big : G.maxDegree < B.card
        · have lim : Fintype.card C ≤ Fintype.card (Fin r) := by
            rw [Fintype.card_coe,Fintype.card_fin]
            dsimp only [C,r]
            rw [card_sdiff_of_subset bsub]
            have := S.card_le_univ
            omega
          obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le lim
          let c : V → Fin r := fun v => if h : v ∈ C then f ⟨v,h⟩ else base
          have one : ∀ x ∈ C, ∀ y ∈ C, c x = c y → x = y := by
            intro x hx y hy h
            simp only [c,dif_pos hx,dif_pos hy] at h
            exact congrArg Subtype.val (f.injective h)
          exact ⟨c,fun x hx y hy ne _ h => ne (one x hx y hy h),fun _ => one⟩
        · obtain ⟨c,hc⟩ := ih C smaller
          exact ⟨c,hc,fun h => (big h).elim⟩
      obtain ⟨f,hf,free⟩ := fitBlock G B C c bc inject
      have cross : ∀ x ∈ B, ∀ y ∈ S, y ∉ B → part x ≠ part y := by
        intro x hx y hy no eq
        exact no (mem_filter.mpr ⟨hy,eq.symm.trans (mem_filter.mp hx).2⟩)
      refine ⟨fun x => if hx : x ∈ B then f ⟨x,hx⟩ else c x,?_⟩
      intro x hx y hy ne rel
      dsimp only
      by_cases xb : x ∈ B <;> by_cases yb : y ∈ B
      · rw [dif_pos xb,dif_pos yb]
        exact fun h => ne (congrArg Subtype.val (hf h))
      · rw [dif_pos xb,dif_neg yb]
        exact free ⟨x,xb⟩ y (mem_sdiff.mpr ⟨hy,yb⟩) (rel.resolve_right (cross x xb y hy yb))
      · rw [dif_neg xb,dif_pos yb]
        have adj := rel.resolve_right (cross y yb x hx xb).symm
        exact (free ⟨y,yb⟩ x (mem_sdiff.mpr ⟨hx,xb⟩) adj.symm).symm
      · rw [dif_neg xb,dif_neg yb]
        exact good x (mem_sdiff.mpr ⟨hx,xb⟩) y (mem_sdiff.mpr ⟨hy,yb⟩) ne rel
  obtain ⟨c,hc⟩ := color univ
  exact ⟨c,fun x y h => hc x (mem_univ x) y (mem_univ y) h.ne (.inl h),
    fun x y h ne => hc x (mem_univ x) y (mem_univ y) ne (.inr h)⟩
end

theorem OMA.solution : OMA.R_opg_strong_colorability_R1_H1_R1_H2_R1.H1 := by
  intro V _ _ G _ size deg _ _ _
  exact smallOrder G (by omega) (by omega)

