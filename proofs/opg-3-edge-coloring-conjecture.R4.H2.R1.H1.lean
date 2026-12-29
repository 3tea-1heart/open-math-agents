import OMAReductions.R_opg_3_edge_coloring_conjecture_R4_H2_R1

open OMA.S_opg_3_edge_coloring_conjecture

theorem OMA.solution : OMA.R_opg_3_edge_coloring_conjecture_R4_H2_R1.H1 := by
  classical
  intro V E _ _ _ src tgt hcard10 _hconn hcard4 _heven hloop hsimple hno3 hno4 hcubic _hflow
    ⟨c, hc⟩ hnoReach
  exfalso
  have huniq : ∀ (v : V) (k : Fin 3), ∃! e : E, (src e = v ∨ tgt e = v) ∧ c e = k := by
    intro v k
    let s1 : Finset E := Finset.univ.filter fun e => src e = v
    let s2 : Finset E := Finset.univ.filter fun e => tgt e = v
    let inc : Finset E := Finset.univ.filter fun e => src e = v ∨ tgt e = v
    have hdisj : Disjoint s1 s2 :=
      Finset.disjoint_filter.mpr fun e _ h1 h2 => hloop e (h1.trans h2.symm)
    have hinc_eq : inc = s1 ∪ s2 := by
      ext e
      simp [inc, s1, s2]
    have hinc_card : inc.card = 3 := by
      rw [hinc_eq, Finset.card_union_of_disjoint hdisj]
      exact hcubic v
    have hinj : Set.InjOn c (inc : Set E) := by
      intro e₁ he₁ e₂ he₂ hceq
      by_contra hne
      have h1 : src e₁ = v ∨ tgt e₁ = v := (Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).2
      have h2 : src e₂ = v ∨ tgt e₂ = v := (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).2
      have hshare : src e₁ = src e₂ ∨ src e₁ = tgt e₂ ∨ tgt e₁ = src e₂ ∨ tgt e₁ = tgt e₂ := by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · left; exact h1.trans h2.symm
        · right; left; exact h1.trans h2.symm
        · right; right; left; exact h1.trans h2.symm
        · right; right; right; exact h1.trans h2.symm
      exact hc e₁ e₂ hne hshare hceq
    have himg_card : (inc.image c).card = 3 := by
      rw [Finset.card_image_of_injOn hinj, hinc_card]
    have himg_univ : inc.image c = Finset.univ :=
      Finset.eq_univ_of_card (inc.image c) (by simpa using himg_card)
    have hk_mem : k ∈ inc.image c := by rw [himg_univ]; exact Finset.mem_univ k
    obtain ⟨e, he_inc, he_col⟩ := Finset.mem_image.mp hk_mem
    refine ⟨e, ⟨(Finset.mem_filter.mp he_inc).2, he_col⟩, ?_⟩
    intro e' ⟨he'_inc, he'_col⟩
    exact hinj (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ e', he'_inc⟩))
      (Finset.mem_coe.mpr he_inc) (he'_col.trans he_col.symm)
  let edgeAt : V → Fin 3 → E := fun v k => (huniq v k).choose
  have hedgeAt_inc : ∀ v k, src (edgeAt v k) = v ∨ tgt (edgeAt v k) = v :=
    fun v k => (huniq v k).choose_spec.1.1
  have hedgeAt_col : ∀ v k, c (edgeAt v k) = k :=
    fun v k => (huniq v k).choose_spec.1.2
  have hedgeAt_uniq : ∀ v k e, (src e = v ∨ tgt e = v) → c e = k → e = edgeAt v k :=
    fun v k e hi hce => (huniq v k).choose_spec.2 e ⟨hi, hce⟩
  let step : Fin 3 → V → V := fun k v =>
    if src (edgeAt v k) = v then tgt (edgeAt v k) else src (edgeAt v k)
  have step_ends : ∀ k v,
      (src (edgeAt v k) = v ∧ tgt (edgeAt v k) = step k v) ∨
      (tgt (edgeAt v k) = v ∧ src (edgeAt v k) = step k v) := by
    intro k v
    dsimp only [step]
    by_cases hs : src (edgeAt v k) = v
    · left; simp [hs]
    · right
      have ht : tgt (edgeAt v k) = v := (hedgeAt_inc v k).resolve_left hs
      simp [hs, ht]
  have step_ne : ∀ k v, step k v ≠ v := by
    intro k v hEq
    rcases step_ends k v with ⟨hs, ht⟩ | ⟨ht, hs⟩
    · exact hloop (edgeAt v k) (hs.trans (hEq.symm.trans ht.symm))
    · exact hloop (edgeAt v k) (hs.trans (hEq.trans ht.symm))
  have step_invol : ∀ k v, step k (step k v) = v := by
    intro k v
    have hinc' : src (edgeAt v k) = step k v ∨ tgt (edgeAt v k) = step k v := by
      rcases step_ends k v with ⟨_, ht⟩ | ⟨_, hs⟩
      · exact Or.inr ht
      · exact Or.inl hs
    have heq : edgeAt v k = edgeAt (step k v) k :=
      hedgeAt_uniq (step k v) k (edgeAt v k) hinc' (hedgeAt_col v k)
    change (if src (edgeAt (step k v) k) = step k v then tgt (edgeAt (step k v) k)
      else src (edgeAt (step k v) k)) = v
    rw [← heq]
    rcases step_ends k v with ⟨hs, ht⟩ | ⟨ht, hs⟩
    · exact (if_neg (by rw [hs]; exact (step_ne k v).symm)).trans hs
    · exact (if_pos hs).trans ht
  have step_adj : ∀ k v, (underlying src tgt).Adj v (step k v) := by
    intro k v
    rw [underlying, SimpleGraph.fromRel_adj]
    refine ⟨(step_ne k v).symm, ?_⟩
    rcases step_ends k v with ⟨hs, ht⟩ | ⟨ht, hs⟩
    · exact Or.inl ⟨edgeAt v k, hs, ht⟩
    · exact Or.inr ⟨edgeAt v k, hs, ht⟩
  have step_neq_color : ∀ {k₁ k₂ : Fin 3}, k₁ ≠ k₂ → ∀ v, step k₁ v ≠ step k₂ v := by
    intro k₁ k₂ hkne v hEq
    have hed_ne : edgeAt v k₁ ≠ edgeAt v k₂ := fun h =>
      hkne ((hedgeAt_col v k₁).symm.trans ((congrArg c h).trans (hedgeAt_col v k₂)))
    have h1 := step_ends k₁ v
    have h2 := step_ends k₂ v
    rw [← hEq] at h2
    rcases h1 with ⟨hs1, ht1⟩ | ⟨ht1, hs1⟩ <;> rcases h2 with ⟨hs2, ht2⟩ | ⟨ht2, hs2⟩
    · exact hsimple _ _ hed_ne (Or.inl ⟨hs1.trans hs2.symm, ht1.trans ht2.symm⟩)
    · exact hsimple _ _ hed_ne (Or.inr ⟨hs1.trans ht2.symm, ht1.trans hs2.symm⟩)
    · exact hsimple _ _ hed_ne (Or.inr ⟨hs1.trans ht2.symm, ht1.trans hs2.symm⟩)
    · exact hsimple _ _ hed_ne (Or.inl ⟨hs1.trans hs2.symm, ht1.trans ht2.symm⟩)
  let H : SimpleGraph V := SimpleGraph.fromRel fun u₁ u₂ => ∃ d, c d ≠ (2 : Fin 3) ∧ src d = u₁ ∧ tgt d = u₂
  have step_H_adj : ∀ {k : Fin 3}, k ≠ 2 → ∀ v, H.Adj v (step k v) := by
    intro k hk2 v
    rw [SimpleGraph.fromRel_adj]
    refine ⟨(step_ne k v).symm, ?_⟩
    rcases step_ends k v with ⟨hs, ht⟩ | ⟨ht, hs⟩
    · exact Or.inl ⟨edgeAt v k, by rw [hedgeAt_col]; exact hk2, hs, ht⟩
    · exact Or.inr ⟨edgeAt v k, by rw [hedgeAt_col]; exact hk2, hs, ht⟩
  have six_reach : ∀ v : V, ∃ S : Finset V, S.card = 6 ∧ ∀ z ∈ S, H.Reachable v z := by
    intro v
    let x0 : V := v
    let x1 : V := step 0 x0
    let x2 : V := step 1 x1
    let x3 : V := step 0 x2
    let x4 : V := step 1 x3
    let x5 : V := step 0 x4
    have h01 : x0 ≠ x1 := (step_ne 0 x0).symm
    have h12 : x1 ≠ x2 := (step_ne 1 x1).symm
    have h23 : x2 ≠ x3 := (step_ne 0 x2).symm
    have h34 : x3 ≠ x4 := (step_ne 1 x3).symm
    have h45 : x4 ≠ x5 := (step_ne 0 x4).symm
    have h02 : x0 ≠ x2 := fun h =>
      step_neq_color (by decide : (0 : Fin 3) ≠ 1) x1 ((step_invol 0 x0).trans h)
    have h13 : x1 ≠ x3 := fun h =>
      step_neq_color (by decide : (1 : Fin 3) ≠ 0) x2 ((step_invol 1 x1).trans h)
    have h24 : x2 ≠ x4 := fun h =>
      step_neq_color (by decide : (0 : Fin 3) ≠ 1) x3 ((step_invol 0 x2).trans h)
    have h35 : x3 ≠ x5 := fun h =>
      step_neq_color (by decide : (1 : Fin 3) ≠ 0) x4 ((step_invol 1 x3).trans h)
    have h03 : x0 ≠ x3 := fun h =>
      hno3 x0 x1 x2 (step_adj 0 x0) (step_adj 1 x1) (by rw [h]; exact step_adj 0 x2)
    have h14 : x1 ≠ x4 := fun h =>
      hno3 x1 x2 x3 (step_adj 1 x1) (step_adj 0 x2) (by rw [h]; exact step_adj 1 x3)
    have h25 : x2 ≠ x5 := fun h =>
      hno3 x2 x3 x4 (step_adj 0 x2) (step_adj 1 x3) (by rw [h]; exact step_adj 0 x4)
    have h04 : x0 ≠ x4 := fun h =>
      hno4 ⟨x0, x1, x2, x3, h02, h13, step_adj 0 x0, step_adj 1 x1, step_adj 0 x2,
        by rw [h]; exact step_adj 1 x3⟩
    have h15 : x1 ≠ x5 := fun h =>
      hno4 ⟨x1, x2, x3, x4, h13, h24, step_adj 1 x1, step_adj 0 x2, step_adj 1 x3,
        by rw [h]; exact step_adj 0 x4⟩
    have h05 : x0 ≠ x5 := fun h =>
      h14 ((congrArg (step 0) h).trans (step_invol 0 x4))
    let f : Fin 6 → V
      | ⟨0, _⟩ => x0
      | ⟨1, _⟩ => x1
      | ⟨2, _⟩ => x2
      | ⟨3, _⟩ => x3
      | ⟨4, _⟩ => x4
      | ⟨5, _⟩ => x5
    have hfinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only [f] at hij ⊢
      all_goals first
        | rfl
        | exact absurd hij h01 | exact absurd hij.symm h01
        | exact absurd hij h02 | exact absurd hij.symm h02
        | exact absurd hij h03 | exact absurd hij.symm h03
        | exact absurd hij h04 | exact absurd hij.symm h04
        | exact absurd hij h05 | exact absurd hij.symm h05
        | exact absurd hij h12 | exact absurd hij.symm h12
        | exact absurd hij h13 | exact absurd hij.symm h13
        | exact absurd hij h14 | exact absurd hij.symm h14
        | exact absurd hij h15 | exact absurd hij.symm h15
        | exact absurd hij h23 | exact absurd hij.symm h23
        | exact absurd hij h24 | exact absurd hij.symm h24
        | exact absurd hij h25 | exact absurd hij.symm h25
        | exact absurd hij h34 | exact absurd hij.symm h34
        | exact absurd hij h35 | exact absurd hij.symm h35
        | exact absurd hij h45 | exact absurd hij.symm h45
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    · intro z hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
      have r0 : H.Reachable v x0 := SimpleGraph.Reachable.refl v
      have r1 : H.Reachable v x1 := r0.trans (step_H_adj (by decide : (0 : Fin 3) ≠ 2) x0).reachable
      have r2 : H.Reachable v x2 := r1.trans (step_H_adj (by decide : (1 : Fin 3) ≠ 2) x1).reachable
      have r3 : H.Reachable v x3 := r2.trans (step_H_adj (by decide : (0 : Fin 3) ≠ 2) x2).reachable
      have r4 : H.Reachable v x4 := r3.trans (step_H_adj (by decide : (1 : Fin 3) ≠ 2) x3).reachable
      have r5 : H.Reachable v x5 := r4.trans (step_H_adj (by decide : (0 : Fin 3) ≠ 2) x4).reachable
      fin_cases i
      · exact r0
      · exact r1
      · exact r2
      · exact r3
      · exact r4
      · exact r5
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let e : E := edgeAt v₀ 2
  have hce : c e = 2 := hedgeAt_col v₀ 2
  obtain ⟨Su, hSu_card, hSu_reach⟩ := six_reach (src e)
  obtain ⟨Sw, hSw_card, hSw_reach⟩ := six_reach (tgt e)
  have hnd : ¬ Disjoint Su Sw := by
    intro hdisj
    have hsum : (Su ∪ Sw).card = 12 := by
      rw [Finset.card_union_of_disjoint hdisj, hSu_card, hSw_card]
    have hle : (Su ∪ Sw).card ≤ Fintype.card V := Finset.card_le_univ (Su ∪ Sw)
    omega
  obtain ⟨z, hzu, hzw⟩ := Finset.not_disjoint_iff.mp hnd
  have hreach : H.Reachable (src e) (tgt e) :=
    (hSu_reach z hzu).trans (hSw_reach z hzw).symm
  have hbad := hnoReach c hc e
  rw [hce] at hbad
  exact hbad hreach
