import OMAStatements.S_mo_34987

namespace OMA_mo_34987_Proof

open OMA.S_mo_34987

variable {G A B E F : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace F]

noncomputable def iterLoopZero : IterLoop 0 G ≃ₜ G where
  toFun f := f.1 1
  invFun g := ⟨.const _ g, fun _ ⟨i, _⟩ => i.elim0⟩
  left_inv f := by ext x; simp [Subsingleton.elim x 1]
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := ContinuousMap.continuous_const'.subtype_mk _

noncomputable def splitIterLoop (k : ℕ) :
    C(Circle, IterLoop k G) ≃ₜ IterLoop k G × IterLoop (k + 1) G where
  toFun f :=
    (f 1,
      ⟨⟨fun x => (f (x 0)).1 (Fin.tail x) * ((f 1).1 (Fin.tail x))⁻¹, by fun_prop⟩,
      fun x ⟨i, hi⟩ => by
        cases i using Fin.cases with
        | zero => simp [hi]
        | succ j => simp [(f (x 0)).2 (Fin.tail x) ⟨j, hi⟩, (f 1).2 (Fin.tail x) ⟨j, hi⟩]⟩)
  invFun p :=
    ⟨fun s =>
      ⟨⟨fun y => p.2.1 (Fin.cons s y) * p.1.1 y, by fun_prop⟩,
      fun y ⟨j, hj⟩ => by simp [p.2.2 (Fin.cons s y) ⟨j.succ, hj⟩, p.1.2 y ⟨j, hj⟩]⟩,
    (ContinuousMap.continuous_of_continuous_uncurry _ (by dsimp [Function.uncurry]; fun_prop)).subtype_mk _⟩
  left_inv f := by
    ext s y
    simp
  right_inv p := by
    have h y : p.2.1 (Fin.cons 1 y) = 1 := p.2.2 _ ⟨0, rfl⟩
    refine Prod.ext ?_ ?_ <;> ext x <;> simp [h, Fin.cons_self_tail]
  continuous_toFun := (continuous_eval_const 1).prodMk
    ((ContinuousMap.continuous_of_continuous_uncurry _ (by dsimp [Function.uncurry]; fun_prop)).subtype_mk _)
  continuous_invFun := ContinuousMap.continuous_of_continuous_uncurry _
    ((ContinuousMap.continuous_of_continuous_uncurry _ (by dsimp [Function.uncurry]; fun_prop)).subtype_mk _)

noncomputable def pair (a : C(Circle, A) ≃ₜ E) (b : C(Circle, B) ≃ₜ F) :
    C(Circle, A × B) ≃ₜ E × F :=
  Homeomorph.trans ⟨⟨fun f => (.comp .fst f, .comp .snd f), fun p => p.1.prodMk p.2,
    fun _ => rfl, fun _ => rfl⟩, by fun_prop,
    ContinuousMap.continuous_of_continuous_uncurry _ ((continuous_fst.fst.eval continuous_snd).prodMk
      (continuous_fst.snd.eval continuous_snd))⟩ (a.prodCongr b)

noncomputable def lift {Z : Type} [TopologicalSpace Z] [LocallyCompactSpace Z]
    (e : C(Z, G) ≃ₜ A) (f : C(Circle, A) ≃ₜ B) : C(Circle × Z, G) ≃ₜ B :=
  Homeomorph.curry.trans <| ((Homeomorph.refl _).arrowCongr e).trans f

noncomputable def first : C(Circle, G) ≃ₜ G × IterLoop 1 G :=
  ((Homeomorph.refl _).arrowCongr iterLoopZero.symm).trans <|
    (splitIterLoop 0).trans <| iterLoopZero.prodCongr (.refl _)

end OMA_mo_34987_Proof

open OMA_mo_34987_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_34987.main := by
  intro G _ _ _
  have s := splitIterLoop (G := G)
  have a := pair (first (G := G)) (s 1)
  have r := pair (s 1) (s 2)
  have b := pair a r
  exact ⟨(lift (lift (lift first a) b) (pair b (pair r (pair (s 2) (s 3))))).trans
    ⟨⟨fun ⟨⟨⟨⟨a, b⟩, c, d⟩, ⟨e, f⟩, g, h⟩, ⟨⟨i, j⟩, k, l⟩, ⟨m, n⟩, o, p⟩ =>
        (a, (b, c, e, i), (d, f, g, j, k, m), (h, l, n, o), p),
      fun ⟨a, ⟨b, c, e, i⟩, ⟨d, f, g, j, k, m⟩, ⟨h, l, n, o⟩, p⟩ =>
        ((((a, b), c, d), (e, f), g, h), ((i, j), k, l), (m, n), o, p),
      fun _ => rfl, fun _ => rfl⟩, by fun_prop, by fun_prop⟩⟩
