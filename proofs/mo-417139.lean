import OMAStatements.S_mo_417139

open CategoryTheory LowerSet

namespace OMA.S_mo_417139

variable {X : Type} {A : X → Type} {e : ∀ x, A x}
variable {F G : LowerSet (Finset X) ⥤ Type}

private theorem outside (s : Finset X) (f : (labels A e).obj (Iic s)) (x : X)
    (hx : x ∉ s) : f.val x = e x := by
  obtain ⟨t, ht, he⟩ := f.property
  exact he x (fun h => hx ((show t ⊆ s from ht) h))

open Classical in
private noncomputable def restrictLabels (A : X → Type) (e : ∀ x, A x) (s : Finset X) :
    (labels A e).obj (Iic s) ≃ (∀ x : ↥s, A x.val) where
  toFun f x := f.val x.val
  invFun a := ⟨fun x => if h : x ∈ s then a ⟨x, h⟩ else e x,
    s, mem_Iic_iff.mpr le_rfl, fun x h => dif_neg h⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    by_cases h : x ∈ s
    · exact dif_pos h
    · exact (dif_neg h).trans (outside s f x h).symm
  right_inv a := by
    funext x
    exact dif_pos x.property

-- 两个支撑的交仍是支撑，因此同一标记的两种局部表示可在交上比较。
private theorem labels_cosheaf (A : X → Type) (e : ∀ x, A x) :
    IsCosheaf (labels A e) := by
  classical
  intro U ι V inc cover Z g compat
  have rep : ∀ y : (labels A e).obj U, ∃ i, ∃ z : (labels A e).obj (V i),
      (labels A e).map (homOfLE (inc i)) z = y := by
    intro y
    obtain ⟨s, hs, he⟩ := y.property
    obtain ⟨i, hi⟩ := cover s hs
    exact ⟨i, ⟨y.val, s, hi, he⟩, rfl⟩
  have agree (i j : ι) (z : (labels A e).obj (V i)) (w : (labels A e).obj (V j))
      (h : (labels A e).map (homOfLE (inc i)) z =
        (labels A e).map (homOfLE (inc j)) w) : g i z = g j w := by
    have eq : z.val = w.val := congrArg Subtype.val h
    obtain ⟨s, hs, hz⟩ := z.property
    obtain ⟨t, ht, hw⟩ := w.property
    let a : (labels A e).obj (V i ⊓ V j) := ⟨z.val, s ∩ t,
      ⟨(V i).lower Finset.inter_subset_left hs, (V j).lower Finset.inter_subset_right ht⟩, by
        intro x hx
        by_cases hxs : x ∈ s
        · rw [eq]
          exact hw x (fun hxt => hx (Finset.mem_inter.mpr ⟨hxs, hxt⟩))
        · exact hz x hxs⟩
    have hw' : (labels A e).map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)) a = w :=
      Subtype.ext eq
    exact (compat i j _ inf_le_left inf_le_right a).trans (congrArg (g j) hw')
  choose i z hz using rep
  refine ⟨fun y => g (i y) (z y), fun j w => agree _ j _ w (hz _), ?_⟩
  intro k hk
  funext y
  exact (congrArg k (hz y)).symm.trans (hk (i y) (z y))

private theorem cosheaf_of_iso (E : F ≅ G) (hG : IsCosheaf G) : IsCosheaf F := by
  intro U ι V inc cover Z g compat
  obtain ⟨k, hk, unique⟩ := hG U ι V inc cover Z
    (fun i z => g i (E.inv.app (V i) z)) (by
      intro i j W p q z
      rw [E.inv.naturality_apply, E.inv.naturality_apply]
      exact compat i j W p q _)
  refine ⟨fun z => k (E.hom.app U z), ?_, ?_⟩
  · intro i z
    dsimp only
    rw [E.hom.naturality_apply, hk]
    exact congrArg (g i) ((E.app (V i)).hom_inv_id_apply z)
  · intro l hl
    have h := unique (fun z => l (E.inv.app U z)) (by
      intro i z
      dsimp only
      rw [E.inv.naturality_apply, hl])
    funext z
    exact (congrArg l ((E.app U).hom_inv_id_apply z)).symm.trans
      (congrFun h (E.hom.app U z))

-- 主开集覆盖每个开集，故从余层取值出发的函数可在主开集上判等。
private theorem basis_ext (hF : IsCosheaf F) (U : LowerSet (Finset X)) {Z : Type}
    (k l : F.obj U → Z)
    (h : ∀ (s : Finset X) (hs : Iic s ≤ U) (z : F.obj (Iic s)),
      k (F.map (homOfLE hs) z) = l (F.map (homOfLE hs) z)) : k = l := by
  let inc : ∀ s : ↥U, Iic s.val ≤ U := fun s => Iic_le.mpr s.property
  obtain ⟨_, _, unique⟩ := hF U (↥U) (fun s => Iic s.val) inc
    (fun s hs => ⟨⟨s, hs⟩, mem_Iic_iff.mpr le_rfl⟩)
    Z (fun s z => l (F.map (homOfLE (inc s)) z)) (by
      intro i j W p q z
      rw [← F.map_comp_apply, ← F.map_comp_apply, homOfLE_comp, homOfLE_comp])
  exact (unique k (fun s z => h s.val (inc s) z)).trans (unique l (fun _ _ => rfl)).symm

-- 公共子开集包含在由两个有限配置的交生成的主开集中。
private theorem descend (hF : IsCosheaf F)
    (b : ∀ s : Finset X, F.obj (Iic s) → G.obj (Iic s))
    (hb : ∀ (s t : Finset X) (p : Iic s ≤ Iic t) (z : F.obj (Iic s)),
      b t (F.map (homOfLE p) z) = G.map (homOfLE p) (b s z))
    (U : LowerSet (Finset X)) :
    ∃ k : F.obj U → G.obj U, ∀ (s : Finset X) (hs : Iic s ≤ U) (z : F.obj (Iic s)),
      k (F.map (homOfLE hs) z) = G.map (homOfLE hs) (b s z) := by
  classical
  let inc : ∀ s : ↥U, Iic s.val ≤ U := fun s => Iic_le.mpr s.property
  obtain ⟨k, hk, _⟩ := hF U (↥U) (fun s => Iic s.val) inc
    (fun s hs => ⟨⟨s, hs⟩, mem_Iic_iff.mpr le_rfl⟩)
    (G.obj U) (fun s z => G.map (homOfLE (inc s)) (b s.val z)) (by
      intro i j W p q z
      let r := i.val ⊓ j.val
      have pr : W ≤ Iic r := by
        rw [show r = i.val ⊓ j.val from rfl, Iic_inf]
        exact le_inf p q
      have pi : Iic r ≤ Iic i.val := Iic_le.mpr (mem_Iic_iff.mpr inf_le_left)
      have pj : Iic r ≤ Iic j.val := Iic_le.mpr (mem_Iic_iff.mpr inf_le_right)
      have hi : homOfLE p = homOfLE pr ≫ homOfLE pi := rfl
      have hj : homOfLE q = homOfLE pr ≫ homOfLE pj := rfl
      rw [hi, hj, F.map_comp_apply, F.map_comp_apply, hb, hb,
        ← G.map_comp_apply, ← G.map_comp_apply, homOfLE_comp, homOfLE_comp])
  exact ⟨k, fun s hs z => hk ⟨s, Iic_le.mp hs⟩ z⟩

private theorem glue_iso (hF : IsCosheaf F) (hG : IsCosheaf G)
    (b : ∀ s : Finset X, F.obj (Iic s) ≃ G.obj (Iic s))
    (hb : ∀ (s t : Finset X) (p : Iic s ≤ Iic t) (z : F.obj (Iic s)),
      b t (F.map (homOfLE p) z) = G.map (homOfLE p) (b s z)) :
    Nonempty (F ≅ G) := by
  have hb' (s t : Finset X) (p : Iic s ≤ Iic t) (z : G.obj (Iic s)) :
      (b t).symm (G.map (homOfLE p) z) = F.map (homOfLE p) ((b s).symm z) := by
    apply (b t).injective
    rw [Equiv.apply_symm_apply, hb, Equiv.apply_symm_apply]
  choose k hk using descend (G := G) hF (fun s => b s) hb
  choose l hl using descend (G := F) hG (fun s => (b s).symm) hb'
  let E (U : LowerSet (Finset X)) : F.obj U ≃ G.obj U :=
    { toFun := k U
      invFun := l U
      left_inv := by
        have eq := basis_ext hF U (fun z => l U (k U z)) id (by
          intro s hs z
          simp only [hk, hl, Equiv.symm_apply_apply, id_eq])
        exact fun z => congrFun eq z
      right_inv := by
        have eq := basis_ext hG U (fun z => k U (l U z)) id (by
          intro s hs z
          simp only [hl, hk, Equiv.apply_symm_apply, id_eq])
        exact fun z => congrFun eq z }
  refine ⟨NatIso.ofComponents (fun U => (E U).toIso) ?_⟩
  intro U V f
  apply ConcreteCategory.coe_ext
  change (fun z => k V (F.map f z)) = (fun z => G.map f (k U z))
  apply basis_ext hF U
  intro s hs z
  dsimp only
  rw [hk, ← F.map_comp_apply, ← G.map_comp_apply]
  exact hk V s (hs.trans f.le) z

end OMA.S_mo_417139

open OMA.S_mo_417139

theorem OMA.solution : type_of% @OMA.S_mo_417139.main := by
  classical
  intro X A e F
  constructor
  · rintro ⟨E⟩
    refine ⟨cosheaf_of_iso E (labels_cosheaf A e),
      fun s => (E.app (Iic s)).toEquiv.trans (restrictLabels A e s), ?_⟩
    intro s t h z x
    let p : Iic s ≤ Iic t := Iic_le.mpr (mem_Iic_iff.mpr h)
    change (E.hom.app (Iic t) (F.map (homOfLE p) z)).val x.val =
      if _ : x.val ∈ s then (E.hom.app (Iic s) z).val x.val else e x.val
    rw [E.hom.naturality_apply]
    by_cases hx : x.val ∈ s
    · rw [dif_pos hx]
      rfl
    · rw [dif_neg hx]
      exact outside s (E.hom.app (Iic s) z) x.val hx
  · rintro ⟨hF, b, hb⟩
    let c (s : Finset X) := (b s).trans (restrictLabels A e s).symm
    have hc (s : Finset X) (z : F.obj (Iic s)) (x : X) :
        (c s z).val x = if hx : x ∈ s then b s z ⟨x, hx⟩ else e x := rfl
    apply glue_iso hF (labels_cosheaf A e) c
    intro s t p z
    have h : s ≤ t := mem_Iic_iff.mp (Iic_le.mp p)
    apply Subtype.ext
    funext x
    change (c t (F.map (homOfLE p) z)).val x = (c s z).val x
    rw [hc, hc]
    by_cases hx : x ∈ t
    · rw [dif_pos hx]
      exact hb s t h z ⟨x, hx⟩
    · have hs : x ∉ s := fun hxs => hx (h hxs)
      rw [dif_neg hx, dif_neg hs]
