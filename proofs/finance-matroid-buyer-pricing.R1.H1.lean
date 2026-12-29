import OMAReductions.R_finance_matroid_buyer_pricing_R1

-- Credit: @ckpxgfnksd-max
-- Parent: @zebramaster, #394563.
-- Pricing idea: Bérczi, Kakimura and Kobayashi, arXiv:2007.08759, §3, (1) and Claim 12.
open OMA.S_finance_matroid_buyer_pricing
open scoped Classical

private theorem swap_complement {α : Type} {S X : Set α} {x y : α}
    (hx : x ∈ S) (hne : x ≠ y) :
    S \ insert y (X \ {x}) = insert x ((S \ X) \ {y}) := by
  ext a
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  grind

/-- Dual exchange lets us prescribe the incoming element. -/
private theorem bring_in {α : Type} {M : Matroid α} {X B : Set α} {x : α}
    (hX : M.IsBase X) (hB : M.IsBase B) (hx : x ∈ B \ X) :
    ∃ y ∈ X \ B, M.IsBase (insert x (X \ {y})) := by
  have xE := hB.subset_ground hx.1
  obtain ⟨y,hy,h⟩ := hX.compl_isBase_dual.exchange hB.compl_isBase_dual
    (e := x) ⟨⟨xE,hx.2⟩,fun a => a.2 hx.1⟩
  have yX : y ∈ X := by
    by_contra hn
    exact hy.2 ⟨hy.1.1,hn⟩
  have he := h.compl_isBase_of_dual
  rw [swap_complement xE (show x ≠ y by rintro rfl; exact hx.2 yX),
    Set.sdiff_sdiff_cancel_left hX.subset_ground] at he
  exact ⟨y,⟨yX,hy.1.2⟩,he⟩

private theorem price_add {α : Type} [Fintype α] (p : α → ℝ)
    {x : α} {T : Set α} (hx : x ∉ T) : price p (insert x T) = p x + price p T := by
  unfold price
  have hn : x ∉ Finset.univ.filter (· ∈ T) := by simp [hx]
  rw [← Finset.sum_insert hn]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext z
  simp

/-- If all single exchanges out of B raise its price, B is the only possible
cheapest base. Choose the cheapest missing element, then use exchange twice.
The two exchanges need not remove and add the same pair. -/
private theorem force_base {α : Type} [Fintype α] {M : Matroid α} {p : α → ℝ}
    {B X : Set α} (hB : M.IsBase B)
    (strict : ∀ x ∈ B, ∀ y ∈ M.E \ B, M.IsBase (insert y (B \ {x})) → p x < p y)
    (hX : IsCheapestBase M p X) : X = B := by
  by_contra hne
  have ne : (B \ X).Nonempty := Set.not_subset.mp fun sub =>
    hne (hB.eq_of_subset_isBase hX.1 sub).symm
  obtain ⟨x,hx,hmin⟩ := Set.exists_min_image _ p (Set.toFinite _) ne
  obtain ⟨y,hy,h⟩ := bring_in hX.1 hB hx
  obtain ⟨z,hz,h'⟩ := bring_in hB hX.1 hy
  have lt := lt_of_le_of_lt (hmin z hz)
    (strict z hz.1 y ⟨hX.1.subset_ground hy.1,hy.2⟩ h')
  have le := hX.2 _ h
  have px := price_add p (show x ∉ X \ {y} from fun a => hx.2 a.1)
  have py := price_add p (show y ∉ X \ {y} by simp)
  rw [Set.insert_sdiff_self_of_mem hy.1] at py
  rw [py, px] at le
  exact (not_lt_of_ge le) (add_lt_add_left lt _)

/-- Rank by strict predecessor count. Low and high elements receive
prices outside the entire range of these ranks. -/
private theorem rank_prices {α : Type} [Fintype α] (L U : Set α) (R : α → α → Prop)
    (acyclic : ∀ x, ¬ Relation.TransGen R x x) :
    ∃ p : α → ℝ, ∀ x y, x ∉ U → y ∉ L → (x ∈ L ∨ y ∈ U ∨ R x y) → p x < p y := by
  let pred (x : α) := {z | Relation.TransGen R z x}
  let rank (x : α) := ((pred x).ncard : ℝ)
  let top := ((Set.univ : Set α).ncard : ℝ) + 1
  have small (x : α) : -1 < rank x := by
    have h : 0 ≤ rank x := Nat.cast_nonneg _
    linarith
  have big (x : α) : rank x < top := by
    have h := Set.ncard_le_ncard (pred x).subset_univ
    exact lt_of_le_of_lt (Nat.cast_le.mpr h) (lt_add_one _)
  have mono {x y : α} (e : R x y) : rank x < rank y := by
    have sub : pred x ⊂ pred y :=
      ⟨fun _ h => Relation.TransGen.tail h e,
       fun back => acyclic x (back (show x ∈ pred y from .single e))⟩
    exact Nat.cast_lt.mpr (Set.ncard_lt_ncard sub)
  refine ⟨fun x => if x ∈ L then -1 else if x ∈ U then top else rank x, ?_⟩
  intro x y hx hy h
  simp only [if_neg hx, if_neg hy]
  by_cases a : x ∈ L <;> by_cases b : y ∈ U <;> simp only [a, b, ↓reduceIte]
  · exact lt_trans (small x) (big x)
  · exact small y
  · exact big x
  · exact mono ((h.resolve_left a).resolve_left b)

theorem OMA.solution : OMA.R_finance_matroid_buyer_pricing_R1.H1 := by
  intro α inst S M N hM hN C D hC hC' hD hD' acyclic
  let R (u v : α) :=
    (u ∈ C ∩ D ∧ v ∈ S \ (C ∪ D) ∧ M.IsBase (insert v (C \ {u}))) ∨
    (u ∈ S \ (C ∪ D) ∧ v ∈ C ∩ D ∧ N.dual.IsBase (insert u (D \ {v})))
  obtain ⟨p,hp⟩ := rank_prices (C \ D) (D \ C) R acyclic
  have dS : D ⊆ S := hM ▸ hD.subset_ground
  have nd : N.IsBase (S \ D) := hN ▸ hD'.compl_isBase_of_dual
  refine ⟨p,?_,?_⟩
  · intro X hX
    have eq : X = C := by
      refine force_base hC ?_ hX
      intro x hx y hy h
      rw [hM] at hy
      apply hp x y (fun a => a.2 hx) (fun a => hy.2 a.1)
      by_cases xd : x ∈ D
      · by_cases yd : y ∈ D
        · exact .inr (.inl ⟨yd,hy.2⟩)
        · exact .inr (.inr (.inl ⟨⟨hx,xd⟩,⟨hy.1,fun a => a.elim hy.2 yd⟩,h⟩))
      · exact .inl ⟨hx,xd⟩
    rw [eq, ← hN]
    exact hC'.compl_isBase_of_dual
  · intro Y hY
    have eq : Y = S \ D := by
      refine force_base nd ?_ hY
      intro x hx y hy h
      rw [hN] at hy
      have yd : y ∈ D := by
        by_contra hn
        exact hy.2 ⟨hy.1,hn⟩
      apply hp x y (fun a => hx.2 a.1) (fun a => a.2 yd)
      by_cases xc : x ∈ C
      · exact .inl ⟨xc,hx.2⟩
      by_cases yc : y ∈ C
      · have hb := h.compl_isBase_dual
        rw [hN, swap_complement hx.1 (show x ≠ y by rintro rfl; exact hx.2 yd),
          Set.sdiff_sdiff_cancel_left dS] at hb
        exact .inr (.inr (.inr ⟨⟨hx.1,fun a => a.elim xc hx.2⟩,⟨yc,yd⟩,hb⟩))
      · exact .inr (.inl ⟨yd,yc⟩)
    rw [eq, Set.sdiff_sdiff_cancel_left dS]
    exact hD
