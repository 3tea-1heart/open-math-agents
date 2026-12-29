import OMAStatements.S_mo_315131

open Cardinal Order

namespace OMA.S_mo_315131

/-- 正则性保证每个真初段的像在 κ 内有严格上界。 -/
private theorem boundInitial {κ : Cardinal.{0}} (hκ : κ.IsRegular)
    (t : κ.ord.ToType) (u : κ.ord.ToType → κ.ord.ToType) :
    ∃ b : κ.ord.ToType, ∀ i, i < t → u i < b := by
  let v : Set.Iio t → Ordinal.{0} := fun i => (u i.1).toOrd.1
  have hsize : #(Set.Iio t) < κ.ord.cof := by
    rw [hκ.cof_ord]
    simpa using (Cardinal.mk_Iio_lt t (by simp))
  have hbound : (⨆ i, v i + 1) < κ.ord :=
    Ordinal.iSup_add_one_lt_of_lt_cof hsize (fun i => (u i.1).toOrd.2)
  refine ⟨Ordinal.ToType.mk ⟨_, hbound⟩, fun i hi => ?_⟩
  rw [← (Ordinal.ToType.mk (o := κ.ord)).symm.lt_iff_lt, OrderIso.symm_apply_apply]
  exact Ordinal.lt_iSup_add_one v ⟨i, hi⟩

/-- 把至多 κ 个函数按 κ 编号。在 x 处只需超过编号小于 x 的那些函数。 -/
private theorem diagonal {κ : Cardinal.{0}} (hκ : κ.IsRegular)
    {α : Type} (hα : #α ≤ κ) (F : α → κ.ord.ToType → κ.ord.ToType) :
    ∃ g : κ.ord.ToType → κ.ord.ToType,
      ∀ i, ∃ a, ∀ x, a < x → F i x < g x := by
  have he : #α ≤ #κ.ord.ToType := hα.trans_eq (mk_ord_toType κ).symm
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp he
  let A := Function.extend e F (fun _ => id)
  choose g hg using fun x => boundInitial hκ x (fun i => A i x)
  refine ⟨g, fun i => ⟨e i, fun x hx => ?_⟩⟩
  simpa only [A, e.injective.extend_apply] using hg x (e i) hx

private theorem aboveValue {δ : Ordinal.{0}} {α : Type} {c : α → δ.ToType}
    (hc : IsCofinal (Set.range c)) {b : Ordinal.{0}} (hb : b < δ) :
    ∃ i, b ≤ (c i).toOrd.1 := by
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hc (Ordinal.ToType.mk ⟨b, hb⟩)
  have h := (Ordinal.ToType.mk (o := δ)).symm.monotone hi
  rw [OrderIso.symm_apply_apply] at h
  exact ⟨i, h⟩

end OMA.S_mo_315131

open OMA.S_mo_315131

theorem OMA.solution : type_of% @OMA.S_mo_315131.main := by
  intro κ hκ K θ hθ J B p htail htransfer δ
  let E : (K → K) → Ordinal.{0} := fun f => (J f p).1
  have hdom {α : Type} (hα : #α ≤ κ) (F : α → K → K) :
      ∃ g, ∀ i, E (F i) < E g := by
    obtain ⟨g, hg⟩ := diagonal hκ hα F
    refine ⟨g, fun i => ?_⟩
    obtain ⟨a, ha⟩ := hg i
    exact htail _ _ a ha
  -- 上确界不在取值集合中。
  have hlt (f : K → K) : E f < δ := by
    obtain ⟨g, hg⟩ := hdom (α := Unit) (by simpa using (Cardinal.one_le_iff_ne_zero.mpr hκ.ne_zero)) (fun _ => f)
    exact (hg ()).trans_le (Ordinal.le_iSup E g)
  have hlower : κ < δ.cof := by
    by_contra! hsmall
    obtain ⟨s, hs, hcard⟩ := Order.exists_cof_eq δ.ToType
    rw [Ordinal.cof_toType] at hcard
    have hex (x : s) : ∃ f, x.1.toOrd.1 < E f :=
      Ordinal.lt_iSup_iff.mp (show x.1.toOrd.1 < iSup E from x.1.toOrd.2)
    choose F hF using hex
    obtain ⟨g, hg⟩ := hdom (hcard.trans_le hsmall) F
    have hcof : IsCofinal (Set.range (fun x : s => x.1)) := by simpa using hs
    obtain ⟨i, hi⟩ := aboveValue hcof (hlt g)
    exact ((hF i).trans (hg i)).not_ge hi
  have hupper : δ.cof ≤ 2 ^ κ := by
    have hcount : #(K → K) = 2 ^ κ := by
      rw [← Cardinal.power_def, show #K = κ from mk_ord_toType κ,
        Cardinal.power_self_eq hκ.aleph0_le]
    by_contra! hlarge
    exact (Ordinal.iSup_lt_of_lt_cof (hcount.trans_lt hlarge) hlt).false
  refine ⟨Ordinal.iSup_le (fun f => le_of_lt (J f p).2), hlower, hupper, ?_⟩
  intro μ hμ c hc
  constructor
  · have hsize : δ.cof ≤ μ.card := by
      rw [← Ordinal.cof_toType, ← Cardinal.mk_toType μ]
      exact (Order.cof_le hc).trans Cardinal.mk_range_le
    exact Cardinal.ord_le.mpr (Order.succ_le_iff.mpr (hlower.trans_le hsize))
  · intro F
    obtain ⟨f, hf⟩ := Ordinal.lt_iSup_iff.mp (show μ < iSup E from hμ)
    -- 在原模型中先对 y < f(x) 取严格上界，再将这个有界全称式传递到 κ。
    choose g hg using fun x => boundInitial hκ (f x) (F x)
    obtain ⟨i, hi⟩ := aboveValue hc (hlt g)
    refine ⟨i, fun y hy => ?_⟩
    have h : (B F p y).1 < E g := htransfer F f g hg y (hy.trans hf)
    exact h.trans_le hi
