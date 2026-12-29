import OMAStatements.S_mo_463296

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal Set
open OMA.S_mo_463296

namespace OMA.S_mo_463296

variable {L : FirstOrder.Language.{0, 0}} {M : Type 1} [L.Structure M]

private theorem comp_pair (j : M ↪ₑ[L] M) (x y : M) :
    j ∘ ![x, y] = ![j x, j y] := by
  funext i
  fin_cases i <;> rfl

-- 在模型语言中写出“长度 d 的枚举在 k 以下的部分共终于 k”。
-- 保留 F(y,i) ∈ k 这个条件，允许覆盖集中也有大于等于 k 的元素。
private theorem transfer_cofinal (E : L.Relations 2) (F : L.Functions 2)
    (j : M ↪ₑ[L] M) (k d y : M)
    (h : ∀ x : M, RelMap E ![x, k] → ∃ i : M, RelMap E ![i, d] ∧
      RelMap E ![x, funMap F ![y, i] ] ∧ RelMap E ![funMap F ![y, i], k]) :
    ∀ x : M, RelMap E ![x, j k] → ∃ i : M, RelMap E ![i, j d] ∧
      RelMap E ![x, funMap F ![j y, i] ] ∧ RelMap E ![funMap F ![j y, i], j k] := by
  let φ : L.Formula (Fin 3) :=
    ∀' (E.boundedFormula₂ (&0) (var (.inl 0)) ⟹
      ∃' (E.boundedFormula₂ (&1) (var (.inl 1)) ⊓
        (E.boundedFormula₂ (&0) (F.apply₂ (var (.inl 2)) (&1)) ⊓
         E.boundedFormula₂ (F.apply₂ (var (.inl 2)) (&1)) (var (.inl 0)))))
  have ht := j.map_formula φ ![k, d, y]
  simp only [φ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_rel₂,
    Term.realize_functions_apply₂, Term.realize_var, Function.comp_apply,
    Sum.elim_inl, Sum.elim_inr] at ht
  exact ht.mpr h

-- 如果 δ 小于临界点，则枚举的所有下标都不动。
-- 转移后的共终性要求某个值落入 [κ,j(κ))，但此区间与 j 的值域不交。
private theorem length_bound (E : L.Relations 2) (F : L.Functions 2) (o : Ordinal.{0} ↪ M)
    (ho : ∀ (x : M) (α : Ordinal.{0}), RelMap E ![x, o α] ↔ ∃ β < α, x = o β)
    (κ δ : Ordinal.{0}) (j : M ↪ₑ[L] M)
    (hfix : ∀ α < κ, j (o α) = o α) (hmove : RelMap E ![o κ, j (o κ)])
    (y : M) (e : Iio δ ≃o ordTrace E o y)
    (he : ∀ i : Iio δ, funMap F ![y, o i.val] = o (e i).val)
    (hc : ∀ β < κ, ∃ γ ∈ ordTrace E o y, β < γ ∧ γ < κ) :
    κ ≤ δ := by
  by_contra! hd
  have h : ∀ x : M, RelMap E ![x, o κ] → ∃ i : M, RelMap E ![i, o δ] ∧
      RelMap E ![x, funMap F ![y, i] ] ∧ RelMap E ![funMap F ![y, i], o κ] := by
    intro x hx
    obtain ⟨β, hβ, rfl⟩ := (ho x κ).mp hx
    obtain ⟨γ, hγ, hβγ, hγκ⟩ := hc β hβ
    obtain ⟨i, hi⟩ := e.surjective ⟨γ, hγ⟩
    refine ⟨o i.val, (ho _ _).mpr ⟨i.val, i.property, rfl⟩, ?_⟩
    rw [he i, hi]
    exact ⟨(ho _ _).mpr ⟨β, hβγ, rfl⟩, (ho _ _).mpr ⟨γ, hγκ, rfl⟩⟩
  obtain ⟨i, hi, hlo, hhi⟩ := transfer_cofinal E F j (o κ) (o δ) y h (o κ) hmove
  rw [hfix δ hd] at hi
  obtain ⟨ξ, hξ, rfl⟩ := (ho i δ).mp hi
  have hv : j (funMap F ![y, o ξ]) = funMap F ![j y, o ξ] := by
    rw [j.map_fun, comp_pair, hfix ξ (hξ.trans hd)]
  rw [← hv] at hlo hhi
  have hm := j.map_rel E ![funMap F ![y, o ξ], o κ]
  rw [comp_pair] at hm
  obtain ⟨β, hβ, hb⟩ := (ho _ κ).mp (hm.mp hhi)
  rw [hb, hfix β hβ] at hlo
  obtain ⟨α, hα, ha⟩ := (ho _ β).mp hlo
  exact (hα.trans hβ).ne (o.injective ha).symm

end OMA.S_mo_463296

theorem OMA.solution : type_of% @OMA.S_mo_463296.main := by
  intro L M inst E F o ho hen κ hκ hj μ ν hμ
  -- 从 ν 的后继基数对应的初始序数开始，截取 μ 个临界点。
  let b := (Order.succ ν).ord
  let g : Ordinal.{0} → Ordinal.{0} := κ ∘ (b + ·)
  have hg : Order.IsNormal g := hκ.comp (Ordinal.isNormal_add_right b)
  let f : Iio μ.ord → Ordinal.{0} := fun i => g i.val
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (hg.strictMono.injective h)
  refine ⟨range f, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨b + i.val, rfl⟩
  · rw [mk_range_eq f hf, mk_Iio_ordinal, card_ord]
  intro y hy
  let t := b + μ.ord
  obtain ⟨δ, e, he⟩ := hen y
  obtain ⟨j, hfix, hjt⟩ := hj t
  have hmove : RelMap E ![o (κ t), j (o (κ t))] := by
    rw [hjt]
    exact (ho _ _).mpr ⟨κ t, hκ.strictMono (lt_add_one t), rfl⟩
  have hc : ∀ β < κ t, ∃ γ ∈ ordTrace E o y, β < γ ∧ γ < κ t := by
    intro β hβ
    obtain ⟨i, hi, hβi⟩ := (hg.lt_iff_exists_lt (isSuccLimit_ord hμ)).mp hβ
    exact ⟨g i, hy ⟨⟨i, hi⟩, rfl⟩, hβi, hg.strictMono hi⟩
  have hδ := length_bound E F o ho (κ t) δ j hfix hmove y e he hc
  have hbt : b ≤ t := le_add_of_nonneg_right (bot_le : (⊥ : Ordinal.{0}) ≤ μ.ord)
  have hν : Order.succ ν ≤ δ.card :=
    ord_le.mp (hbt.trans (hκ.strictMono.le_apply.trans hδ))
  rw [← mk_congr e.toEquiv, mk_Iio_ordinal, lift_lt]
  exact (Order.lt_succ ν).trans_le hν
