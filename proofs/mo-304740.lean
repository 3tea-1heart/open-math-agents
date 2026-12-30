import OMAStatements.S_mo_304740

open Cardinal Set

namespace OMA.S_mo_304740

private abbrev Color := (ℵ₁ : Cardinal.{0}).out

variable {T : Type} [PartialOrder T] {S U : Set T}

private lemma special_subset (h : Special S) (hU : U ⊆ S) : Special U := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun x hx y hy => hc x (hU hx) y (hU hy)⟩

private lemma special_of_coloring (c : S → Color)
    (hc : ∀ x y : S, x.val < y.val → c x ≠ c y) : Special S := by
  classical
  let d : Color := Classical.choice (nonempty_out (aleph_pos 1).ne')
  refine ⟨fun x => if h : x ∈ S then c ⟨x, h⟩ else d, ?_⟩
  intro x hx y hy hxy
  simpa only [dif_pos hx, dif_pos hy] using
    hc ⟨x, hx⟩ ⟨y, hy⟩ hxy

private lemma special_of_small (h : #S ≤ ℵ₁) : Special S := by
  have hle : #S ≤ #Color := h.trans_eq (mk_out _).symm
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hle
  exact special_of_coloring e fun _ _ hxy he => hxy.ne (congrArg Subtype.val (e.injective he))

-- 两个色盘取不交和，仍只需 ℵ₁ 种颜色。
private lemma special_union (hs : Special S) (hu : Special U) : Special (S ∪ U) := by
  classical
  have hle : #(Color ⊕ Color) ≤ #Color := by
    rw [mk_sum, lift_id, show #Color = ℵ₁ from mk_out _,
      Cardinal.add_eq_self (aleph0_le_aleph 1)]
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hle
  obtain ⟨c, hc⟩ := hs
  obtain ⟨d, hd⟩ := hu
  refine ⟨fun x => e (if x ∈ S then Sum.inl (c x) else Sum.inr (d x)), ?_⟩
  intro x hx y hy hxy he
  have he' := e.injective he
  by_cases hxs : x ∈ S <;> by_cases hys : y ∈ S
  · exact hc x hxs y hys hxy (by simpa [hxs, hys] using he')
  · simp [hxs, hys] at he'
  · simp [hxs, hys] at he'
  · exact hd x (hx.resolve_left hxs) y (hy.resolve_left hys) hxy
      (by simpa [hxs, hys] using he')

private lemma nonspecial_diff (hs : ¬ Special S) (hu : Special U) :
    ¬ Special (S \ U) := by
  intro h
  exact hs (special_subset (special_union h hu) (by
    intro x hx
    by_cases hxu : x ∈ U
    · exact Or.inr hxu
    · exact Or.inl ⟨hx, hxu⟩))

-- 若每个节点在 S 内的上锥都特殊，则按最小前驱拼接各锥的着色。
private lemma glue_cones (ht : TreeWithoutLongChains T)
    (h : ∀ x ∈ S, Special (S ∩ Ici x)) : Special S := by
  have first : ∀ x : S, ∃ m : S, m.val ≤ x.val ∧
      ∀ z : S, z.val ≤ m.val → z = m := by
    intro x
    obtain ⟨m, hm, hmin⟩ := ht.2.1.has_min (S ∩ Iic x.val) ⟨x.val, x.property, le_rfl⟩
    refine ⟨⟨m, hm.1⟩, hm.2, ?_⟩
    intro z hz
    apply Subtype.ext
    exact hz.eq_or_lt.resolve_right (hmin z.val ⟨z.property, hz.trans hm.2⟩)
  choose r hr hmin using first
  have same : ∀ x y : S, x.val ≤ y.val → r x = r y := by
    intro x y hxy
    rcases (ht.2.2.1 y.val).total (show (r x).val ∈ Iic y.val from (hr x).trans hxy)
        (show (r y).val ∈ Iic y.val from hr y) with hle | hle
    · exact hmin y (r x) hle
    · exact (hmin x (r y) hle).symm
  have colors : ∀ m : S, Special (S ∩ Ici m.val) := fun m => h m.val m.property
  unfold Special at colors
  choose c hc using colors
  refine special_of_coloring (fun x => c (r x) x.val) ?_
  intro x y hxy
  rw [← same x y hxy.le]
  exact hc (r x) x.val ⟨x.property, hr x⟩ y.val ⟨y.property, (hr x).trans hxy.le⟩ hxy

-- 非特殊子集的诱导序仍有 ℵ₂ 个节点，且继承前驱良序和链的大小限制。
private lemma induced_tree (ht : TreeWithoutLongChains T) (hs : ¬ Special S) :
    TreeWithoutLongChains S := by
  refine ⟨?_, InvImage.wf (fun x : S => x.val) ht.2.1, ?_, ?_⟩
  · exact le_antisymm ((mk_set_le S).trans_eq ht.1)
      (Order.succ_le_iff.mpr (lt_of_not_ge fun h => hs (special_of_small h)))
  · intro t x hx y hy _
    exact (ht.2.2.1 t.val).total (show x.val ∈ Iic t.val from hx)
      (show y.val ∈ Iic t.val from hy)
  · intro B hB
    have hi : IsChain (· ≤ ·) (Subtype.val '' B : Set T) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _
      exact hB.total hx hy
    have hb := ht.2.2.2 _ hi
    rw [mk_image_eq Subtype.val_injective] at hb
    exact hb

-- 对整棵树的特殊着色应用基数抽屉原理。
private lemma large_fiber (ht : TreeWithoutLongChains T) (h : Special (univ : Set T)) :
    ∃ A : Set T, IsAntichain (· ≤ ·) A ∧ #A = Order.succ ℵ₁ := by
  obtain ⟨c, hc⟩ := h
  have big : ∃ i : Color, ℵ₁ < #(c ⁻¹' {i}) := by
    by_contra! hsmall
    have hle := mk_le_mk_mul_of_mk_preimage_le c hsmall
    rw [ht.1, mk_out, Cardinal.mul_eq_self (aleph0_le_aleph 1)] at hle
    exact (Order.lt_succ _).not_ge hle
  obtain ⟨i, hi⟩ := big
  refine ⟨c ⁻¹' {i}, ?_, le_antisymm ((mk_set_le _).trans_eq ht.1)
    (Order.succ_le_iff.mpr hi)⟩
  intro x hx y hy hne hle
  exact hc x (mem_univ _) y (mem_univ _) (lt_of_le_of_ne hle hne)
    ((show c x = i from hx).trans (show c y = i from hy).symm)

end OMA.S_mo_304740

open OMA.S_mo_304740

theorem OMA.solution : type_of% @OMA.S_mo_304740.main := by
  classical
  constructor
  · intro sh T _ ht S hs
    let K := {x ∈ S | ¬ Special (S ∩ Ici x)}
    have hKS : K ⊆ S := fun _ hx => hx.1
    have hrest : Special (S \ K) := by
      apply glue_cones ht
      intro x hx
      have h : Special (S ∩ Ici x) := by
        by_contra hn
        exact hx.2 ⟨hx.1, hn⟩
      exact special_subset h fun _ hy => ⟨hy.1.1, hy.2⟩
    have hk : ¬ Special K := by
      intro h
      apply nonspecial_diff hs hrest
      exact special_subset h fun x hx => by
        by_contra hn
        exact hx.2 ⟨hx.1, hn⟩
    refine ⟨K, hKS, hk, hrest, ?_, ?_⟩
    · intro x hx y hy hxy
      exact ⟨hx, fun h => hy.2 (special_subset h fun z hz => ⟨hz.1, hxy.trans hz.2⟩)⟩
    intro x hx
    have hcone : ¬ Special (K ∩ Ioi x) := by
      have hsing : Special ({x} : Set T) :=
        special_of_small ((mk_singleton x).trans_le (one_le_aleph0.trans (aleph0_le_aleph 1)))
      intro h
      apply nonspecial_diff hx.2 (special_union hrest hsing)
      apply special_subset h
      intro y hy
      have hyK : y ∈ K := by
        by_contra hn
        exact hy.2 (Or.inl ⟨hy.1.1, hn⟩)
      exact ⟨hyK, lt_of_le_of_ne hy.1.2 (fun he => hy.2 (Or.inr he.symm))⟩
    refine ⟨hcone, ?_⟩
    intro D hd
    let U := (K ∩ Ioi x) \ D
    obtain ⟨A, ha, hsize⟩ := sh U (induced_tree ht (nonspecial_diff hcone hd))
    refine ⟨Subtype.val '' A, ?_, ?_, (mk_image_eq Subtype.val_injective).trans hsize⟩
    · rintro _ ⟨a, _, rfl⟩
      exact a.property
    · exact ha.image Subtype.val fun _ _ h => h
  · intro split T _ ht
    by_cases h : Special (univ : Set T)
    · exact large_fiber ht h
    obtain ⟨K, _, hk, _, _, hcones⟩ := split T ht univ h
    have hempty : Special (∅ : Set T) := special_of_small (by simp)
    have hne : K.Nonempty := by
      by_contra hn
      exact hk ((Set.not_nonempty_iff_eq_empty.mp hn).symm ▸ hempty)
    obtain ⟨x, hx⟩ := hne
    obtain ⟨A, _, ha, hsize⟩ := (hcones x hx).2 ∅ hempty
    exact ⟨A, ha, hsize⟩
