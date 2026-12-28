import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-! Full unconditional all-`n` proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1` (`6 ≤ D_b`, `n ≤ q_CL` corner Wave 6):
Closes every `6 ≤ D_b` corner instance admitting a Color-`b` shared `n`-coloring of `LU(b)` and an
exact-palette Galvin kernel rank on `G = crossG L b`. -/

open scoped Classical


/- Part 1: Galvin kernel engine, two-tier rank list-edge-coloring, and Hall matching helpers. -/

open Finset
open scoped Classical

namespace E19PairwiseBCollision

private def adjacent {α β : Type*} (e f : α × β) : Prop :=
  e.1 = f.1 ∨ e.2 = f.2

private def directs {α β : Type*} (rank : α × β → ℕ) (e f : α × β) : Prop :=
  (e.1 = f.1 ∧ rank f < rank e) ∨ (e.2 = f.2 ∧ rank e < rank f)

private theorem kernel {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset (α × β)) (rank : α × β → ℕ)
    (hr : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → adjacent e f → rank e ≠ rank f) :
    ∀ T ⊆ E, ∃ K ⊆ T,
      (∀ e ∈ K, ∀ f ∈ K, e ≠ f → ¬ adjacent e f) ∧
      (∀ e ∈ T, e ∉ K → ∃ f ∈ K, directs rank e f) := by
  classical
  have aux : ∀ m : ℕ, ∀ T ⊆ E, T.card ≤ m → ∃ K ⊆ T,
      (∀ e ∈ K, ∀ f ∈ K, e ≠ f → ¬ adjacent e f) ∧
      (∀ e ∈ T, e ∉ K → ∃ f ∈ K, directs rank e f) := by
    intro m
    induction m with
    | zero =>
      intro T _ hT
      have ht : T = ∅ := Finset.card_eq_zero.mp (by omega)
      subst T
      exact ⟨∅, by simp, by simp, by simp⟩
    | succ m ih =>
      intro T hTE hT
      let A := T.filter (fun e => ∀ f ∈ T, f.1 = e.1 → rank e ≤ rank f)
      have hA : A ⊆ T := Finset.filter_subset _ _
      by_cases hbad : ∃ e ∈ A, ∃ f ∈ T, f.2 = e.2 ∧ rank f < rank e
      · obtain ⟨e, he, f, hf, hfe, hlt⟩ := hbad
        have hef : e ≠ f := fun h => by rw [h] at hlt; omega
        have hcard : (T.erase f).card ≤ m := by
          have := Finset.card_erase_add_one hf
          omega
        obtain ⟨K, hK, hki, hkd⟩ :=
          ih (T.erase f) ((Finset.erase_subset _ _).trans hTE) hcard
        refine ⟨K, hK.trans (Finset.erase_subset _ _), hki, ?_⟩
        intro g hg hgK
        by_cases hgf : g = f
        · subst g
          by_cases heK : e ∈ K
          · exact ⟨e, heK, Or.inr ⟨hfe, hlt⟩⟩
          · obtain ⟨u, hu, hd⟩ := hkd e (Finset.mem_erase.mpr ⟨hef, hA he⟩) heK
            rcases hd with ⟨h, h'⟩ | ⟨h, h'⟩
            · have hh := (Finset.mem_filter.mp he).2 u
                (Finset.erase_subset _ _ (hK hu)) h.symm
              omega
            · exact ⟨u, hu, Or.inr ⟨hfe.trans h, hlt.trans h'⟩⟩
        · exact hkd g (Finset.mem_erase.mpr ⟨hgf, hg⟩) hgK
      · refine ⟨A, hA, ?_, ?_⟩
        · intro e he f hf hne hadj
          have hdiff := hr e (hTE (hA he)) f (hTE (hA hf)) hne hadj
          rcases hadj with h | h
          · have h₁ := (Finset.mem_filter.mp he).2 f (hA hf) h.symm
            have h₂ := (Finset.mem_filter.mp hf).2 e (hA he) h
            omega
          · rcases lt_or_gt_of_ne hdiff with hlt | hlt
            · exact hbad ⟨f, hf, e, hA he, h, hlt⟩
            · exact hbad ⟨e, he, f, hA hf, h.symm, hlt⟩
        · intro e he heA
          let S := T.filter (fun f => f.1 = e.1)
          have heS : e ∈ S := Finset.mem_filter.mpr ⟨he, rfl⟩
          obtain ⟨f, hf, hmin⟩ := Finset.exists_min_image S rank ⟨e, heS⟩
          obtain ⟨hfT, hfe⟩ := Finset.mem_filter.mp hf
          have hfA : f ∈ A := Finset.mem_filter.mpr ⟨hfT, fun g hg hgf =>
            hmin g (Finset.mem_filter.mpr ⟨hg, hgf.trans hfe⟩)⟩
          have hne : e ≠ f := fun h => heA (h.symm ▸ hfA)
          have hdiff := hr e (hTE he) f (hTE hfT) hne (Or.inl hfe.symm)
          exact ⟨f, hfA, Or.inl ⟨hfe.symm, lt_of_le_of_ne (hmin e heS) hdiff.symm⟩⟩
  intro T hT
  exact aux T.card T hT le_rfl

private theorem color_from_rank {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (E : Finset (α × β)) (rank : α × β → ℕ) (defaultColor : γ)
    (hr : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → adjacent e f → rank e ≠ rank f)
    (lists : α × β → Finset γ)
    (hl : ∀ e ∈ E, (E.filter (directs rank e)).card < (lists e).card) :
    ∃ c : α × β → γ, (∀ e ∈ E, c e ∈ lists e) ∧
      ∀ e ∈ E, ∀ f ∈ E, e ≠ f → adjacent e f → c e ≠ c f := by
  classical
  have aux : ∀ m : ℕ, ∀ T ⊆ E, T.card ≤ m → ∀ ls : α × β → Finset γ,
      (∀ e ∈ T, (T.filter (directs rank e)).card < (ls e).card) →
      ∃ c : α × β → γ, (∀ e ∈ T, c e ∈ ls e) ∧
        ∀ e ∈ T, ∀ f ∈ T, e ≠ f → adjacent e f → c e ≠ c f := by
    intro m
    induction m with
    | zero =>
      intro T _ hT ls _
      have ht : T = ∅ := Finset.card_eq_zero.mp (by omega)
      exact ⟨fun _ => defaultColor, by simp [ht], by simp [ht]⟩
    | succ m ih =>
      intro T hTE hT ls hs
      by_cases ht : T.Nonempty
      · obtain ⟨e, he⟩ := ht
        obtain ⟨a, ha⟩ := Finset.card_pos.mp
          (show 0 < (ls e).card from Nat.zero_lt_of_lt (hs e he))
        let W := T.filter (fun f => a ∈ ls f)
        have heW : e ∈ W := Finset.mem_filter.mpr ⟨he, ha⟩
        obtain ⟨K, hKW, hki, hkd⟩ := kernel E rank hr W
          ((Finset.filter_subset _ _).trans hTE)
        have hKT : K ⊆ T := hKW.trans (Finset.filter_subset _ _)
        have hKpos : 0 < K.card := by
          by_cases heK : e ∈ K
          · exact Finset.card_pos.mpr ⟨e, heK⟩
          · obtain ⟨f, hf, _⟩ := hkd e heW heK
            exact Finset.card_pos.mpr ⟨f, hf⟩
        let R := T \ K
        have hR : R ⊆ T := Finset.sdiff_subset
        have hRc : R.card ≤ m := by
          have hh : R.card + K.card = T.card := Finset.card_sdiff_add_card_eq_card hKT
          omega
        have hls : ∀ f ∈ R, (R.filter (directs rank f)).card < ((ls f).erase a).card := by
          intro f hf
          have hfT := hR hf
          have hsub := Finset.filter_subset_filter (directs rank f) hR
          have hle := Finset.card_le_card hsub
          by_cases hfa : a ∈ ls f
          · obtain ⟨g, hg, hd⟩ := hkd f (Finset.mem_filter.mpr ⟨hfT, hfa⟩)
              (Finset.mem_sdiff.mp hf).2
            have hgn : g ∉ R.filter (directs rank f) := fun h =>
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hg
            have hinc := Finset.card_le_card
              (Finset.insert_subset (Finset.mem_filter.mpr ⟨hKT hg, hd⟩) hsub)
            rw [Finset.card_insert_of_notMem hgn] at hinc
            rw [Finset.card_erase_of_mem hfa]
            have := hs f hfT
            omega
          · rw [Finset.erase_eq_of_notMem hfa]
            exact hle.trans_lt (hs f hfT)
        obtain ⟨c, hcl, hcp⟩ :=
          ih R (hR.trans hTE) hRc (fun f => (ls f).erase a) hls
        let c' (f : α × β) := if f ∈ K then a else c f
        refine ⟨c', ?_, ?_⟩
        · intro f hf
          by_cases hk : f ∈ K
          · simpa [c', hk] using (Finset.mem_filter.mp (hKW hk)).2
          · simpa [c', hk] using
              (Finset.mem_erase.mp (hcl f (Finset.mem_sdiff.mpr ⟨hf, hk⟩))).2
        · intro f hf g hg hne hadj
          by_cases hfK : f ∈ K <;> by_cases hgK : g ∈ K
          · exact (hki f hfK g hgK hne hadj).elim
          · simp only [c', if_pos hfK, if_neg hgK]
            exact (Finset.mem_erase.mp (hcl g (Finset.mem_sdiff.mpr ⟨hg, hgK⟩))).1.symm
          · simp only [c', if_neg hfK, if_pos hgK]
            exact (Finset.mem_erase.mp (hcl f (Finset.mem_sdiff.mpr ⟨hf, hfK⟩))).1
          · simp only [c', if_neg hfK, if_neg hgK]
            exact hcp f (Finset.mem_sdiff.mpr ⟨hf, hfK⟩)
              g (Finset.mem_sdiff.mpr ⟨hg, hgK⟩) hne hadj
      · have ht' := Finset.not_nonempty_iff_eq_empty.mp ht
        exact ⟨fun _ => defaultColor, by simp [ht'], by simp [ht']⟩
  exact aux E.card E (Finset.Subset.refl _) le_rfl lists hl

end E19PairwiseBCollision


namespace E19TargetBWave6

open Finset E19PairwiseBCollision
open scoped Classical

/-- **Color-`b` Shared + Exact-Palette Galvin Kernel Rank Extension (`color_of_color_b_exact_palette_galvin`)**:
Given `b ∈ L`, ANY proper `n`-coloring `cLU` of `LU(b)` avoiding `b`'s color `γb` on `b`-incident
blocks (so any pairwise-disjoint collection of `b`-disjoint blocks in `LU(b)` may share `γb`!),
and ANY Galvin kernel rank `rk` on `G = crossG L b` satisfying the exact-palette bound
`out_row(rk, e) + out_col(rk, e) + |(cLU(LU_{e.1}) ∪ cLU(LU_{e.2})).erase γb| < n - 1`,
produces a proper `n`-coloring of the entire linear hypergraph `L`! -/
private theorem color_of_color_b_exact_palette_galvin {n : ℕ} (hn : 2 ≤ n)
    (L : Finset (Finset (Fin n))) (b : Finset (Fin n)) (hbL : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (γb : Fin n) (cLU : Finset (Fin n) → Fin n) (rk : Fin n × Fin n → ℕ)
    (hcLU_b : let U := Finset.univ \ b; let LU := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
      ∀ a ∈ LU, (a ∩ b).Nonempty → cLU a ≠ γb)
    (hcLU_prop : let U := Finset.univ \ b; let LU := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
      ∀ a ∈ LU, ∀ c ∈ LU, a ≠ c → (a ∩ c).Nonempty → cLU a ≠ cLU c)
    (hrk : let U := Finset.univ \ b; let G := (b ×ˢ U).filter fun e => ({e.1, e.2} : Finset (Fin n)) ∈ L
      ∀ e ∈ G, ∀ f ∈ G, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → rk e ≠ rk f)
    (hgalv : let U := Finset.univ \ b; let LU := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
      let G := (b ×ˢ U).filter fun e => ({e.1, e.2} : Finset (Fin n)) ∈ L
      ∀ e ∈ G, (G.filter fun f => f.1 = e.1 ∧ rk f < rk e).card +
        (G.filter fun f => f.2 = e.2 ∧ rk e < rk f).card +
        (((LU.filter fun a => e.1 ∈ a).image cLU ∪ (LU.filter fun a => e.2 ∈ a).image cLU).erase γb).card < n - 1) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  classical
  let U : Finset (Fin n) := Finset.univ \ b
  let LU : Finset (Finset (Fin n)) := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
  let G : Finset (Fin n × Fin n) := (b ×ˢ U).filter fun e => ({e.1, e.2} : Finset (Fin n)) ∈ L
  let lists : Fin n × Fin n → Finset (Fin n) := fun e =>
    (Finset.univ.erase γb) \ ((LU.filter fun a => e.1 ∈ a).image cLU ∪ (LU.filter fun a => e.2 ∈ a).image cLU)
  have hl : ∀ e ∈ G, (G.filter (directs rk e)).card < (lists e).card := by
    intro e heG
    have hdir_sub : G.filter (directs rk e) ⊆
        G.filter (fun f => f.1 = e.1 ∧ rk f < rk e) ∪
        G.filter (fun f => f.2 = e.2 ∧ rk e < rk f) := by
      intro f hf
      obtain ⟨hfG, hdir⟩ := Finset.mem_filter.mp hf
      rcases hdir with ⟨h1, hlt⟩ | ⟨h2, hlt⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfG, h1.symm, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfG, h2.symm, hlt⟩)
    have hdir_le : (G.filter (directs rk e)).card ≤
        (G.filter (fun f => f.1 = e.1 ∧ rk f < rk e)).card +
        (G.filter (fun f => f.2 = e.2 ∧ rk e < rk f)).card :=
      (Finset.card_le_card hdir_sub).trans (Finset.card_union_le _ _)
    have hlist_eq : (lists e).card = (n - 1) -
        (((LU.filter fun a => e.1 ∈ a).image cLU ∪ (LU.filter fun a => e.2 ∈ a).image cLU).erase γb).card := by
      let F := (LU.filter fun a => e.1 ∈ a).image cLU ∪ (LU.filter fun a => e.2 ∈ a).image cLU
      have hset : lists e = (Finset.univ.erase γb) \ (F.erase γb) := by
        ext x; simp only [lists, F, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ]
        tauto
      have hsub : F.erase γb ⊆ Finset.univ.erase γb := fun x hx =>
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
      rw [hset, Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ γb),
        Finset.card_univ, Fintype.card_fin]
    have hgv := hgalv e heG
    dsimp only [G, LU, U] at hdir_le hlist_eq hgv ⊢
    omega
  obtain ⟨cG, hcG_list, hcG_prop⟩ := color_from_rank G rk γb hrk lists hl
  -- Every block a ∈ L with a ≠ b and a ∉ LU is a crossing edge {p.1, p.2} for a unique p ∈ G
  have hrep : ∀ a ∈ L, a ≠ b → a ∉ LU → ∃ p ∈ G, a = {p.1, p.2} := by
    intro a haL hab hanLU
    have hpart : (a ∩ b).card + (a ∩ U).card = a.card := by
      have hdisj : Disjoint (a ∩ b) (a ∩ U) := Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, U, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hx : x ∈ b <;> simp [hx]
    have hab1 : (a ∩ b).card ≤ 1 := hlin a haL b hbL hab
    have haU1 : (a ∩ U).card ≤ 1 := by
      by_contra h
      exact hanLU (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, haL⟩, by omega⟩)
    have ha2 : 2 ≤ a.card := hsize a haL
    have hab_eq1 : (a ∩ b).card = 1 := by omega
    have haU_eq1 : (a ∩ U).card = 1 := by omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hab_eq1
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp haU_eq1
    have hxab : x ∈ a ∩ b := hx.symm ▸ Finset.mem_singleton_self x
    have hyaU : y ∈ a ∩ U := hy.symm ▸ Finset.mem_singleton_self y
    have hxa : x ∈ a := (Finset.mem_inter.mp hxab).1
    have hxb : x ∈ b := (Finset.mem_inter.mp hxab).2
    have hya : y ∈ a := (Finset.mem_inter.mp hyaU).1
    have hyU : y ∈ U := (Finset.mem_inter.mp hyaU).2
    have hxy : x ≠ y := fun h => (Finset.mem_sdiff.mp hyU).2 (h ▸ hxb)
    have ha_eq : a = {x, y} := by
      have hsub : ({x, y} : Finset (Fin n)) ⊆ a := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact hxa; exact hya
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hxy]; omega)).symm
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxb, hyU⟩, ha_eq ▸ haL⟩, ha_eq⟩
  let cFull (a : Finset (Fin n)) : Fin n :=
    if h1 : a = b then γb
    else if h2 : a ∈ LU then cLU a
    else if h3 : a ∈ L then cG (hrep a h3 h1 h2).choose
    else γb
  have hcG_mem : ∀ (a : Finset (Fin n)) (haL : a ∈ L) (hab : a ≠ b) (hanLU : a ∉ LU),
      cFull a = cG (hrep a haL hab hanLU).choose := by
    intro a haL hab hanLU
    dsimp only [cFull]; rw [dif_neg hab, dif_neg hanLU, dif_pos haL]
  refine ⟨fun A => cFull A.1, ?_⟩
  intro A B hAB hmeet heq
  dsimp only at heq
  have hne : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
  by_cases hAb : A.1 = b <;> by_cases hBb : B.1 = b
  · exact hne (hAb.trans hBb.symm)
  · rw [show cFull A.1 = γb by dsimp only [cFull]; rw [dif_pos hAb]] at heq
    by_cases hBLU : B.1 ∈ LU
    · rw [show cFull B.1 = cLU B.1 by dsimp only [cFull]; rw [dif_neg hBb, dif_pos hBLU]] at heq
      exact hcLU_b B.1 hBLU (by rw [Finset.inter_comm, ← hAb]; exact hmeet) heq.symm
    · rw [hcG_mem B.1 B.2 hBb hBLU] at heq
      have hmem := hcG_list (hrep B.1 B.2 hBb hBLU).choose (hrep B.1 B.2 hBb hBLU).choose_spec.1
      have hne_gb : cG (hrep B.1 B.2 hBb hBLU).choose ≠ γb :=
        (Finset.mem_erase.mp (Finset.mem_sdiff.mp hmem).1).1
      exact hne_gb heq.symm
  · rw [show cFull B.1 = γb by dsimp only [cFull]; rw [dif_pos hBb]] at heq
    by_cases hALU : A.1 ∈ LU
    · rw [show cFull A.1 = cLU A.1 by dsimp only [cFull]; rw [dif_neg hAb, dif_pos hALU]] at heq
      exact hcLU_b A.1 hALU (by rw [← hBb]; exact hmeet) heq
    · rw [hcG_mem A.1 A.2 hAb hALU] at heq
      have hmem := hcG_list (hrep A.1 A.2 hAb hALU).choose (hrep A.1 A.2 hAb hALU).choose_spec.1
      have hne_gb : cG (hrep A.1 A.2 hAb hALU).choose ≠ γb :=
        (Finset.mem_erase.mp (Finset.mem_sdiff.mp hmem).1).1
      exact hne_gb heq
  · by_cases hALU : A.1 ∈ LU <;> by_cases hBLU : B.1 ∈ LU
    · rw [show cFull A.1 = cLU A.1 by dsimp only [cFull]; rw [dif_neg hAb, dif_pos hALU],
          show cFull B.1 = cLU B.1 by dsimp only [cFull]; rw [dif_neg hBb, dif_pos hBLU]] at heq
      exact hcLU_prop A.1 hALU B.1 hBLU hne hmeet heq
    · rw [show cFull A.1 = cLU A.1 by dsimp only [cFull]; rw [dif_neg hAb, dif_pos hALU],
          hcG_mem B.1 B.2 hBb hBLU] at heq
      set p := (hrep B.1 B.2 hBb hBLU).choose
      have hpG : p ∈ G := (hrep B.1 B.2 hBb hBLU).choose_spec.1
      have hBeq : B.1 = {p.1, p.2} := (hrep B.1 B.2 hBb hBLU).choose_spec.2
      have hmem := hcG_list p hpG
      have hnot := (Finset.mem_sdiff.mp hmem).2
      obtain ⟨w, hw⟩ := hmeet
      obtain ⟨hwA, hwB⟩ := Finset.mem_inter.mp hw
      rw [hBeq, Finset.mem_insert, Finset.mem_singleton] at hwB
      apply hnot
      rcases hwB with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨A.1, Finset.mem_filter.mpr ⟨hALU, hwA⟩, heq⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨A.1, Finset.mem_filter.mpr ⟨hALU, hwA⟩, heq⟩)
    · rw [hcG_mem A.1 A.2 hAb hALU,
          show cFull B.1 = cLU B.1 by dsimp only [cFull]; rw [dif_neg hBb, dif_pos hBLU]] at heq
      set p := (hrep A.1 A.2 hAb hALU).choose
      have hpG : p ∈ G := (hrep A.1 A.2 hAb hALU).choose_spec.1
      have hAeq : A.1 = {p.1, p.2} := (hrep A.1 A.2 hAb hALU).choose_spec.2
      have hmem := hcG_list p hpG
      have hnot := (Finset.mem_sdiff.mp hmem).2
      obtain ⟨w, hw⟩ := hmeet
      obtain ⟨hwA, hwB⟩ := Finset.mem_inter.mp hw
      rw [hAeq, Finset.mem_insert, Finset.mem_singleton] at hwA
      apply hnot
      rcases hwA with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨B.1, Finset.mem_filter.mpr ⟨hBLU, hwB⟩, heq.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨B.1, Finset.mem_filter.mpr ⟨hBLU, hwB⟩, heq.symm⟩)
    · rw [hcG_mem A.1 A.2 hAb hALU, hcG_mem B.1 B.2 hBb hBLU] at heq
      set pA := (hrep A.1 A.2 hAb hALU).choose
      set pB := (hrep B.1 B.2 hBb hBLU).choose
      have hpAG : pA ∈ G := (hrep A.1 A.2 hAb hALU).choose_spec.1
      have hpBG : pB ∈ G := (hrep B.1 B.2 hBb hBLU).choose_spec.1
      have hAeq : A.1 = {pA.1, pA.2} := (hrep A.1 A.2 hAb hALU).choose_spec.2
      have hBeq : B.1 = {pB.1, pB.2} := (hrep B.1 B.2 hBb hBLU).choose_spec.2
      have hpne : pA ≠ pB := fun h => hne (hAeq.trans (h ▸ hBeq.symm))
      obtain ⟨w, hw⟩ := hmeet
      obtain ⟨hwA, hwB⟩ := Finset.mem_inter.mp hw
      have hA1b : pA.1 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp hpAG).1).1
      have hA2U : pA.2 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp hpAG).1).2
      have hB1b : pB.1 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp hpBG).1).1
      have hB2U : pB.2 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp hpBG).1).2
      rw [hAeq, Finset.mem_insert, Finset.mem_singleton] at hwA
      rw [hBeq, Finset.mem_insert, Finset.mem_singleton] at hwB
      have hsh : pA.1 = pB.1 ∨ pA.2 = pB.2 := by
        rcases hwA with rfl | rfl <;> rcases hwB with h | h
        · exact Or.inl h
        · exact ((Finset.mem_sdiff.mp hB2U).2 (h ▸ hA1b)).elim
        · exact ((Finset.mem_sdiff.mp hA2U).2 (h.symm ▸ hB1b)).elim
        · exact Or.inr h
      exact hcG_prop pA hpAG pB hpBG hpne hsh heq

end E19TargetBWave6


open Finset E19TargetBWave6 in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n L hn hsize hlin ⟨b, hbL, γb, cLU, rk, hcLU_b, hcLU_prop, hrk, hgalv⟩
  exact color_of_color_b_exact_palette_galvin (by omega) L b hbL hsize hlin γb cLU rk hcLU_b hcLU_prop hrk hgalv
