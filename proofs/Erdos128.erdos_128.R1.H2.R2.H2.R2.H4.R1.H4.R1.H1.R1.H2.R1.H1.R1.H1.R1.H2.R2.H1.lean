import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2

/-!
A missing consecutive edge has two endpoints outside the fixed cycle.
Count the seven cycle edges and the two edges from each other residual
vertex to its neighboring cycle representatives.
-/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2.H1 := by
  intro V _ G R f c hf hcycle hc ha hmissing
  obtain ⟨x, y, hxy, hne⟩ := hmissing
  have xy : x ≠ y := by
    intro h
    have h' : ∀ i : Fin 7, i + 1 ≠ i := by decide
    exact h' (c x) (hxy.trans (congrArg c h).symm)
  have hx (i : Fin 7) : f i ≠ x := by
    intro h
    have hi : i = c y - 1 := by
      rw [← hxy, add_sub_cancel_right, ← h, hc]
    exact hne (h ▸ (ha y i).2 (Or.inl hi))
  have hy (i : Fin 7) : f i ≠ y := by
    intro h
    have hi : i = c x + 1 := (hc i).symm.trans ((congrArg c h).trans hxy.symm)
    exact hne (h ▸ ((ha x i).2 (Or.inr hi)).symm)
  let g : Fin 7 ⊕ Bool → R := Sum.elim f (fun b => if b then x else y)
  have hg : Function.Injective g := by
    intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (hf hab)
      | inr j =>
        cases j
        · exact (hy i hab).elim
        · exact (hx i hab).elim
    | inr i =>
      cases b with
      | inl j =>
        cases i
        · exact (hy j hab.symm).elim
        · exact (hx j hab.symm).elim
      | inr j =>
        cases i <;> cases j
        · rfl
        · exact (xy hab.symm).elim
        · exact (xy hab).elim
        · rfl
  have hcard := Nat.card_le_card_of_injective g hg
  refine ⟨?_, ?_⟩
  · simpa [Nat.card_eq_fintype_card (α := Fin 7 ⊕ Bool)] using hcard
  let U : Set R := (Set.range f)ᶜ
  let j (z : U) (b : Bool) := if b then c z.1 + 1 else c z.1 - 1
  have hj (z : U) : Function.Injective (j z) := by
    have sep : ∀ i : Fin 7, i + 1 ≠ i - 1 := by decide
    intro a b h
    cases a <;> cases b
    · rfl
    · exact (sep (c z.1) h.symm).elim
    · exact (sep (c z.1) h).elim
    · rfl
  have out (z : U) (i : Fin 7) : f i ≠ z.1 := fun he => z.2 ⟨i, he⟩
  let E := (G.induce R).edgeSet
  let arc (i : Fin 7) : E := ⟨s(f i, f (i+1)), ((G.induce R).mem_edgeSet).2 (hcycle i)⟩
  let spoke (p : U × Bool) : E := ⟨s(f (j p.1 p.2), p.1.1),
    ((G.induce R).mem_edgeSet).2 ((ha p.1.1 _).2 (by cases p.2 <;> simp [j]))⟩
  let mapEdge : Fin 7 ⊕ (U × Bool) → E := Sum.elim arc spoke
  have arc_inj : Function.Injective arc := by
    intro i k h
    rcases Sym2.eq_iff.1 (congrArg Subtype.val h) with h | h
    · exact hf h.1
    · have hno : ∀ a b : Fin 7, a = b + 1 → a + 1 = b → False := by decide
      exact (hno i k (hf h.1) (hf h.2)).elim
  have sepEdge (i : Fin 7) (p : U × Bool) : arc i ≠ spoke p := by
    intro h
    rcases Sym2.eq_iff.1 (congrArg Subtype.val h) with h | h
    · exact out p.1 (i+1) h.2
    · exact out p.1 i h.1
  have spoke_inj : Function.Injective spoke := by
    rintro ⟨z,b⟩ ⟨w,a⟩ h
    rcases Sym2.eq_iff.1 (congrArg Subtype.val h) with h | h
    · have hzw : z = w := Subtype.ext h.2
      subst w
      exact congrArg (Prod.mk z) (hj z (hf h.1))
    · exact (out w (j z b) h.1).elim
  have hm : Function.Injective mapEdge := by
    intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl k => exact congrArg Sum.inl (arc_inj hab)
      | inr p => exact (sepEdge i p hab).elim
    | inr p =>
      cases b with
      | inl i => exact (sepEdge i p hab.symm).elim
      | inr q => exact congrArg Sum.inr (spoke_inj hab)
  have count := Nat.card_le_card_of_injective mapEdge hm
  rw [Nat.card_sum, Nat.card_prod] at count
  have count' : 7 + U.ncard * 2 ≤ E.ncard := by
    simpa [Nat.card_eq_fintype_card (α := Fin 7), Nat.card_eq_fintype_card (α := Bool)] using count
  have split : 7 + U.ncard = R.ncard := by
    simpa [U, Set.ncard_range_of_injective hf, Nat.card_eq_fintype_card (α := Fin 7)]
      using Set.ncard_add_ncard_compl (Set.range f)
  change 2*R.ncard≤E.ncard+7
  omega
