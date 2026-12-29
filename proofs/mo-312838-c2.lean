import OMAStatements.S_mo_312838_c2

namespace OMA.P_mo_312838_c2

open Cardinal OMA.S_mo_312838_c2

variable {B : Type} [CompleteBooleanAlgebra B]

theorem family (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ)
    (atomless : ∀ b : B, b ≠ ⊥ → ∃ c, ⊥ < c ∧ c < b)
    (D : Set B) (hD : IsClosedDense κ D) (b : B) (hb : b ≠ ⊥) :
    ∃ c : κ.ord.ToType → B, (∀ i, c i ≠ ⊥) ∧ (∀ i j, i ≠ j → c i ⊓ c j = ⊥) ∧ ∀ i, c i ≤ b := by
  classical
  obtain ⟨hD0, hD1, hD2⟩ := hD
  let F : (α : Ordinal.{0}) → ((β : Ordinal.{0}) → β < α → B) → B := fun α ih =>
    if h : ∃ e ∈ D, e < b ∧ ∀ β (hβ : β < α), e < ih β hβ then h.choose else ⊥
  let d : Ordinal.{0} → B := (Ordinal.lt_wf).fix F
  have hd : ∀ α, d α = if h : ∃ e ∈ D, e < b ∧ ∀ β, β < α → e < d β then h.choose else ⊥ :=
    fun α => (Ordinal.lt_wf).fix_eq F α
  have step : ∀ e : B, e ≠ ⊥ → ∃ f ∈ D, f < e := by
    intro e he
    obtain ⟨c, hc, hce⟩ := atomless e he
    obtain ⟨f, hf, hfc⟩ := hD1 c hc.ne'
    exact ⟨f, hf, hfc.trans_lt hce⟩
  have key : ∀ α, α < κ.ord → d α ∈ D ∧ d α < b ∧ ∀ β, β < α → d α < d β := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro hα
      have hex : ∃ e ∈ D, e < b ∧ ∀ β, β < α → e < d β := by
        rcases eq_or_ne α 0 with rfl | h0
        · obtain ⟨f, hf, hfb⟩ := step b hb
          exact ⟨f, hf, hfb, fun β hβ => absurd hβ (not_lt.2 zero_le)⟩
        · obtain ⟨e, he, hle⟩ := hD2 α hα d (fun β hβ => (ih β hβ (hβ.trans hα)).1) (by
            intro β γ hβγ hγ
            rcases hβγ.eq_or_lt with rfl | h
            · exact le_rfl
            · exact ((ih γ hγ (hγ.trans hα)).2.2 β h).le)
          obtain ⟨f, hf, hfe⟩ := step e (fun h => hD0 (h ▸ he))
          have hpos : 0 < α := pos_iff_ne_zero.2 h0
          exact ⟨f, hf, (hfe.trans_le (hle 0 hpos)).trans (ih 0 hpos (hpos.trans hα)).2.1,
            fun β hβ => hfe.trans_le (hle β hβ)⟩
      rw [hd α, dif_pos hex]
      exact hex.choose_spec
  have hlim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκ
  let t : κ.ord.ToType → Ordinal.{0} := fun i => (Ordinal.ToType.toOrd i).1
  have ht : ∀ i, t i < κ.ord := fun i => (Ordinal.ToType.toOrd i).2
  have ht' : ∀ i, Order.succ (t i) < κ.ord := fun i => hlim.succ_lt (ht i)
  have hdis : ∀ i j, t i < t j →
      (d (t i) \ d (Order.succ (t i))) ⊓ (d (t j) \ d (Order.succ (t j))) = ⊥ := by
    intro i j hij
    have h1 : d (t j) ≤ d (Order.succ (t i)) := by
      rcases (Order.succ_le_of_lt hij).eq_or_lt with h | h
      · rw [h]
      · exact ((key _ (ht j)).2.2 _ h).le
    exact (disjoint_sdiff_self_left.mono_right (sdiff_le.trans h1)).eq_bot
  refine ⟨fun i => d (t i) \ d (Order.succ (t i)), ?_, ?_, ?_⟩
  · intro i h
    exact absurd (sdiff_eq_bot_iff.1 h) (not_le_of_gt ((key _ (ht' i)).2.2 _ (Order.lt_succ _)))
  · intro i j hij
    have hne : t i ≠ t j := fun h => hij (Ordinal.ToType.mk.symm.injective (Subtype.ext h))
    rcases lt_or_gt_of_ne hne with h | h
    · exact hdis i j h
    · rw [inf_comm]; exact hdis j i h
  · intro i
    exact sdiff_le.trans (key _ (ht i)).2.1.le

theorem recover {I : Type} (c : I → B) (hc : ∀ i j, i ≠ j → c i ⊓ c j = ⊥)
    (x : ∀ i, Set.Iic (c i)) (i : I) : c i ⊓ ⨆ j, (x j).1 = (x i).1 := by
  apply le_antisymm
  · rw [inf_iSup_eq]
    refine iSup_le fun j => ?_
    rcases eq_or_ne i j with rfl | h
    · exact inf_le_right
    · exact ((inf_le_inf_left _ (x j).2).trans (hc i j h).le).trans bot_le
  · exact le_inf (x i).2 (le_iSup (fun j => (x j).1) i)

theorem sup_inj {I : Type} (c : I → B) (hc : ∀ i j, i ≠ j → c i ⊓ c j = ⊥) :
    Function.Injective (fun x : ∀ i, Set.Iic (c i) => ⨆ j, (x j).1) := by
  intro x y h
  funext i
  apply Subtype.ext
  rw [← recover c hc x i, ← recover c hc y i]
  exact congrArg (c i ⊓ ·) h

def Homog (b : B) : Prop := b ≠ ⊥ ∧ ∀ c, c ≠ ⊥ → c ≤ b → #(Set.Iic c) = #(Set.Iic b)

theorem homog_dense (a : B) (ha : a ≠ ⊥) : ∃ b, b ≤ a ∧ Homog b := by
  obtain ⟨b, ⟨hb0, hba⟩, hmin⟩ := (InvImage.wf (fun b : B => #(Set.Iic b)) Cardinal.lt_wf).has_min
    {b | b ≠ ⊥ ∧ b ≤ a} ⟨a, ha, le_rfl⟩
  refine ⟨b, hba, hb0, fun c hc hcb => le_antisymm ?_ ?_⟩
  · exact Cardinal.mk_le_mk_of_subset (Set.Iic_subset_Iic.2 hcb)
  · exact not_lt.1 (hmin c ⟨hc, hcb.trans hba⟩)

theorem homog_emb {K : Type} (b : B) (hb : Homog b)
    (c : K → B) (h0 : ∀ i, c i ≠ ⊥) (hc : ∀ i j, i ≠ j → c i ⊓ c j = ⊥) (hcb : ∀ i, c i ≤ b) :
    Nonempty ((K → Set.Iic b) ↪ Set.Iic b) := by
  have e : ∀ i, Nonempty (Set.Iic b ≃ Set.Iic (c i)) := fun i =>
    Cardinal.eq.1 (hb.2 (c i) (h0 i) (hcb i)).symm
  let E : (K → Set.Iic b) ≃ (∀ i, Set.Iic (c i)) := Equiv.piCongrRight fun i => (e i).some
  refine ⟨E.toEmbedding.trans ⟨fun x => ⟨⨆ j, (x j).1, iSup_le fun j => (x j).2.trans (hcb j)⟩, ?_⟩⟩
  intro x y h
  exact sup_inj c hc (congrArg Subtype.val h)

theorem exists_partition : ∃ M : Set B, (∀ m ∈ M, Homog m) ∧
    (∀ m ∈ M, ∀ n ∈ M, m ≠ n → m ⊓ n = ⊥) ∧ sSup M = ⊤ := by
  obtain ⟨M, hM⟩ := zorn_subset
    {S : Set B | (∀ m ∈ S, Homog m) ∧ (∀ m ∈ S, ∀ n ∈ S, m ≠ n → m ⊓ n = ⊥)} (by
      intro C hC hch
      refine ⟨⋃₀ C, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
      · rintro m ⟨s, hs, hm⟩
        exact (hC hs).1 m hm
      · rintro m ⟨s, hs, hm⟩ n ⟨t, ht, hn⟩ hne
        rcases hch.total hs ht with h | h
        · exact (hC ht).2 m (h hm) n hn hne
        · exact (hC hs).2 m hm n (h hn) hne)
  refine ⟨M, hM.prop.1, hM.prop.2, ?_⟩
  by_contra hne
  obtain ⟨b, hb, hbh⟩ := homog_dense (sSup M)ᶜ (fun h => hne (compl_eq_bot.1 h))
  have hdj : ∀ m ∈ M, m ⊓ b = ⊥ := fun m hm =>
    ((disjoint_compl_right (a := sSup M)).mono (le_sSup hm) hb).eq_bot
  have hins : insert b M ⊆ M := hM.le_of_ge (y := insert b M) (by
    refine ⟨?_, ?_⟩
    · rintro m (rfl | hm)
      · exact hbh
      · exact hM.prop.1 m hm
    · rintro m (rfl | hm) n (rfl | hn) hmn
      · exact absurd rfl hmn
      · rw [inf_comm]; exact hdj n hn
      · exact hdj m hm
      · exact hM.prop.2 m hm n hn hmn) (Set.subset_insert b M)
  have := hdj b (hins (Set.mem_insert b M))
  rw [inf_idem] at this
  exact hbh.1 this

theorem pow_le (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ)
    (atomless : ∀ b : B, b ≠ ⊥ → ∃ c, ⊥ < c ∧ c < b)
    (D : Set B) (hD : IsClosedDense κ D) : #B ^ κ ≤ #B := by
  obtain ⟨M, hM1, hM2, hM3⟩ := exists_partition (B := B)
  have e : ∀ m : M, Nonempty ((κ.ord.ToType → Set.Iic m.1) ↪ Set.Iic m.1) := by
    intro m
    obtain ⟨c, h0, h1, h2⟩ := family κ hκ atomless D hD m.1 (hM1 m.1 m.2).1
    exact homog_emb m.1 (hM1 m.1 m.2) c h0 h1 h2
  let r : B → ∀ m : M, Set.Iic m.1 := fun x m => ⟨x ⊓ m.1, inf_le_right⟩
  have hr : Function.Injective r := by
    intro x y h
    have hx : ∀ z : B, z = ⨆ m : M, z ⊓ m.1 := by
      intro z
      rw [← inf_iSup_eq, ← sSup_eq_iSup', hM3, inf_top_eq]
    rw [hx x, hx y]
    exact iSup_congr fun m => congrArg Subtype.val (congrFun h m)
  let g : (κ.ord.ToType → B) → B := fun f =>
    ⨆ m : M, ((e m).some (fun k => r (f k) m)).1
  have hg : Function.Injective g := by
    intro f f' h
    have h1 := sup_inj (fun m : M => m.1)
      (fun m n hmn => hM2 m.1 m.2 n.1 n.2 (fun h => hmn (Subtype.ext h))) h
    funext k
    apply hr
    funext m
    exact congrFun ((e m).some.injective (congrFun h1 m)) k
  have := Cardinal.mk_le_of_injective hg
  rwa [← Cardinal.power_def, Cardinal.mk_ord_toType] at this

theorem singles (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ) (opt : Prop) (a : B) (ha : a ≠ ⊤)
    (μ : Cardinal.{0}) (h : CC (Ext (B := B) (κ := κ) (opt := opt)) μ) : #(Set.Iic a) < μ := by
  classical
  have key : ∀ x : Set.Iic a, a \ x.1 ≠ ⊤ := fun x h => ha (top_le_iff.1 (h ▸ sdiff_le))
  have key' : ∀ x : Set.Iic a, x.1 ≠ ⊤ := fun x h => ha (top_le_iff.1 (h ▸ x.2))
  let f : Set.Iic a → Cond B κ opt := fun x => ⟨fun b => if b = ⟨a, ha⟩ then some (⟨x.1, key' x⟩, ⟨a \ x.1, key x⟩) else none, by
    refine ⟨lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset (t := {⟨a, ha⟩}) ?_) (lt_of_lt_of_le (by simp) hκ), ?_, ?_⟩
    · intro b hb; by_contra h'; simp_all
    · intro b c u v hu hv _
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hu hv
      obtain ⟨_, rfl⟩ := hu; obtain ⟨_, rfl⟩ := hv
      simp [inf_sdiff_self_right, inf_sdiff_self_left]
    · intro _ b u hu
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      have hx : x.1 ≤ a := x.2
      show x.1 ⊔ a \ x.1 = a
      rw [sup_sdiff_self_right, sup_eq_right.2 hx]⟩
  have hf : ∀ x y s, Ext s (f x) → Ext s (f y) → x = y := by
    intro x y s h1 h2
    have e1 := h1 ⟨a, ha⟩ _ (if_pos rfl)
    have e2 := h2 ⟨a, ha⟩ _ (if_pos rfl)
    rw [e1] at e2
    simp only [Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at e2
    exact Subtype.ext e2.1
  have hinj : Function.Injective f := fun x y h => hf x y (f x) (fun _ _ h => h) (h ▸ fun _ _ h => h)
  have := h (Set.range f) (by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne ⟨s, h1, h2⟩
    exact hne (congrArg f (hf x y s h1 h2)))
  rwa [Cardinal.mk_range_eq f hinj] at this

theorem mk_le_split (c : B) : #B ≤ #(Set.Iic c) * #(Set.Iic cᶜ) := by
  rw [Cardinal.mul_def]
  refine Cardinal.mk_le_of_injective
    (f := fun x : B => ((⟨x ⊓ c, inf_le_right⟩, ⟨x ⊓ cᶜ, inf_le_right⟩) : Set.Iic c × Set.Iic cᶜ)) ?_
  intro x y h
  have h1 : x ⊓ c = y ⊓ c := congrArg (fun p => p.1.1) h
  have h2 : x ⊓ cᶜ = y ⊓ cᶜ := congrArg (fun p => p.2.1) h
  rw [← inf_top_eq x, ← inf_top_eq y, ← sup_compl_eq_top (x := c), inf_sup_left, inf_sup_left,
    h1, h2]

theorem mk_cond_le (κ : Cardinal.{0}) (opt : Prop) (hB : ℵ₀ ≤ #B) (hp : #B ^ κ ≤ #B) :
    #(Cond B κ opt) ≤ #B := by
  let G : Cond B κ opt → {t : Set (Bm B × (Bm B × Bm B)) // #t ≤ κ} := fun p =>
    ⟨{z | p.1 z.1 = some z.2}, by
      refine le_trans ?_ p.2.1.le
      refine Cardinal.mk_le_of_injective (f := fun z => ⟨z.1.1, by
        have := z.2
        simp only [Set.mem_ofPred_eq] at this ⊢
        rw [this]; exact Option.some_ne_none _⟩) ?_
      rintro ⟨⟨a, u⟩, hu⟩ ⟨⟨b, v⟩, hv⟩ h
      have hab : a = b := congrArg Subtype.val h
      subst hab
      simp only [Set.mem_ofPred_eq] at hu hv
      rw [hu] at hv
      cases hv
      rfl⟩
  have hG : Function.Injective G := by
    intro p q h
    apply Subtype.ext
    funext a
    apply Option.ext
    intro u
    have h' := congrArg Subtype.val h
    exact Set.ext_iff.1 h' (a, u)
  have hα : #(Bm B × (Bm B × Bm B)) ≤ #B := by
    have h1 : #(Bm B) ≤ #B := Cardinal.mk_subtype_le _
    rw [Cardinal.mk_prod, Cardinal.mk_prod]
    simp only [Cardinal.lift_id]
    calc _ ≤ #B * (#B * #B) := by gcongr
      _ = #B := by rw [Cardinal.mul_eq_self hB, Cardinal.mul_eq_self hB]
  calc #(Cond B κ opt) ≤ _ := Cardinal.mk_le_of_injective hG
    _ ≤ _ := Cardinal.mk_bounded_set_le _ κ
    _ ≤ #B ^ κ := Cardinal.power_le_power_right (max_le hα hB)
    _ ≤ #B := hp

end OMA.P_mo_312838_c2

open Cardinal OMA.S_mo_312838_c2 OMA.P_mo_312838_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_312838_c2.main := by
  intro B _ _ κ hκ atomless closed _ opt
  obtain ⟨D, hD⟩ := closed
  have hp := pow_le κ hκ atomless D hD
  have hlt : κ < #B := by
    have h2 : (2 : Cardinal.{0}) ≤ #B := Cardinal.two_le_iff.2 (exists_pair_ne B)
    exact (Cardinal.cantor κ).trans_le ((Cardinal.power_le_power_right h2).trans hp)
  have hB : ℵ₀ < #B := hκ.trans_lt hlt
  have main : ∀ μ : Cardinal.{0}, CC (Ext (B := B) (κ := κ) (opt := opt)) μ ↔ #B < μ := by
    intro μ
    constructor
    · intro h
      obtain ⟨c, hc0, hc1⟩ := atomless (⊤ : B) top_ne_bot
      have h1 := singles κ hκ opt c hc1.ne μ h
      have h2 := singles κ hκ opt cᶜ (fun h => hc0.ne' (compl_eq_top.1 h)) μ h
      have h3 := (mk_le_split c).trans (Cardinal.mul_le_max _ _)
      rcases le_max_iff.1 h3 with h4 | h4
      · exact h4.trans_lt (max_lt h1 h2)
      · exact absurd h4 (not_le.2 hB)
    · intro h A _
      exact ((Cardinal.mk_set_le A).trans (mk_cond_le κ opt hB.le hp)).trans_lt h
  refine ⟨main, fun h => ?_⟩
  exact absurd (Order.lt_succ_iff.1 ((main _).1 h)) (not_le.2 hlt)
