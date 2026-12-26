import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H1_R2

-- Step Erdos1160.erdos_1160.variants.sum.R2.H1.R2.H2: hypothesis H2 of reduction Erdos1160.erdos_1160.variants.sum.R2.H1.R2
-- Credit: @Stewasev

private lemma finiteGrp_iso_of_mulEquiv {G H : FiniteGrp.{0}} (e : G ≃* H) : Nonempty (G ≅ H) :=
  ⟨{ hom := FiniteGrp.ofHom e.toMonoidHom
     inv := FiniteGrp.ofHom e.symm.toMonoidHom
     hom_inv_id := by ext x; exact e.symm_apply_apply x
     inv_hom_id := by ext x; exact e.apply_symm_apply x }⟩

private lemma mulEquiv_of_finiteGrp_iso {G H : FiniteGrp.{0}} (e : G ≅ H) : Nonempty (G ≃* H) :=
  ⟨{ toFun := e.hom.hom.hom
     invFun := e.inv.hom.hom
     left_inv := fun x => congrArg (fun f : G ⟶ G => f.hom.hom x) e.hom_inv_id
     right_inv := fun x => congrArg (fun f : H ⟶ H => f.hom.hom x) e.inv_hom_id
     map_mul' := e.hom.hom.hom.map_mul }⟩

private lemma finite_groups_of_order (k : ℕ) :
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = k}).Finite := by
  classical
  let mkQ : (Fin k → Fin k → Fin k) → Set (Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})) :=
    fun m => if h : ∃ g : Group (Fin k), g.mul = m then
      {Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) (@FiniteGrp.of (Fin k) h.choose _)}
    else ∅
  have hfin : (⋃ m : Fin k → Fin k → Fin k, mkQ m).Finite :=
    Set.finite_iUnion fun m => by
      dsimp only [mkQ]
      split_ifs
      · exact Set.finite_singleton _
      · exact Set.finite_empty
  refine hfin.subset ?_
  rintro _ ⟨G, hG, rfl⟩
  have e : G ≃ Fin k := Finite.equivFinOfCardEq hG
  let gFin : Group (Fin k) := e.symm.group
  have hex : ∃ g : Group (Fin k), g.mul = gFin.mul := ⟨gFin, rfl⟩
  refine Set.mem_iUnion.mpr ⟨gFin.mul, ?_⟩
  dsimp only [mkQ]
  rw [dif_pos hex, Set.mem_singleton_iff]
  apply Quotient.sound
  have iso : G ≃* @FiniteGrp.of (Fin k) hex.choose _ :=
    { toEquiv := e
      map_mul' := fun x y => by
        change e (x * y) = hex.choose.mul (e x) (e y)
        rw [hex.choose_spec]
        change e (x * y) = e (e.symm (e x) * e.symm (e y))
        simp }
  exact finiteGrp_iso_of_mulEquiv iso

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H1_R2.H2 := by
  intro n
  classical
  let q := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})
  let S : Set (Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})) :=
    q '' {G : FiniteGrp.{0} | Nat.card G = n}
  have hfin : S.Finite := finite_groups_of_order n
  haveI : Finite S := hfin.to_subtype
  have hcard : Nat.card S = Erdos1160.g n := by
    change Nat.card S = S.ncard
    exact (Nat.card_coe_set_eq S).symm
  let e : Fin (Erdos1160.g n) ≃ S := (Finite.equivFinOfCardEq hcard).symm
  refine ⟨fun j => (e j).2.choose, fun j => (e j).2.choose_spec.1, fun B hB => ?_⟩
  let s : S := ⟨q B, ⟨B, hB, rfl⟩⟩
  refine ⟨e.symm s, ?_⟩
  have hq : q (e (e.symm s)).2.choose = q B := by
    have h1 := (e (e.symm s)).2.choose_spec.2
    simpa [s] using h1
  have hiso : Nonempty ((e (e.symm s)).2.choose ≅ B) := Quotient.exact hq
  obtain ⟨iso⟩ := hiso
  obtain ⟨me⟩ := mulEquiv_of_finiteGrp_iso iso
  exact ⟨me.symm⟩
