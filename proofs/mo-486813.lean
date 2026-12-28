import OMAStatements.S_mo_486813
import Mathlib

open CategoryTheory CategoryTheory.Limits OMA.S_mo_486813

private theorem indicators {Z : Type} (x y : Z) (hne : x ≠ y) :
    ∃ f : Type → Type → Z, Function.Injective f := by
  classical
  refine ⟨fun i j => if i = j then x else y, ?_⟩
  intro i j h
  by_contra hij
  have e := congrFun h j
  simp [hij, Ne.symm hne] at e

private theorem separateSupport (A : Type) (G : A → LargeSetProd)
    (hs : IsSeparatingFamily A G) (i : Type) :
    ∃ a, (fun j => Nonempty (G a j)) = (fun j => i = j) := by
  classical
  let X : LargeSetProd := fun j => PLift (i = j)
  let Y : LargeSetProd := fun _ => Bool
  by_contra hn
  have h := hs X Y (fun _ _ => true) (fun _ _ => false) (by
    intro a u
    funext j x
    exfalso
    apply hn
    refine ⟨a, ?_⟩
    funext k
    apply propext
    constructor
    · exact fun ⟨z⟩ => (u k z).down
    · intro hik
      have hj : i = j := (u j x).down
      exact (hj.symm.trans hik) ▸ Nonempty.intro x)
  exact (by decide : true ≠ false) (congrFun (congrFun h i) ⟨rfl⟩)

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_486813.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A B C D _ _ _ _ i F U S α hp hU
    let β : i ⋙ (S ⋙ U) ⟶ F ⋙ U := Functor.whiskerRight α U
    have pw : IsPointwiseRightKan i (F ⋙ U) (S ⋙ U) β := by
      intro b
      let this := hU b
      have l := isLimitOfPreserves U (hp b).some
      exact ⟨IsLimit.ofIsoLimit l (Cone.ext (Iso.refl _) (by
        intro j
        simp [pointwiseCone, β]
        exact U.map_comp _ _))⟩
    have hpt : (Functor.RightExtension.mk (S ⋙ U) β).IsPointwiseRightKanExtension :=
      fun b => (pw b).some
    let this : (S ⋙ U).IsRightKanExtension β := hpt.isRightKanExtension
    have g : IsRightKan i (F ⋙ U) (S ⋙ U) β := by
      intro T γ
      refine ⟨_, (S ⋙ U).liftOfIsRightKanExtension_fac β T γ, ?_⟩
      intro f hf
      exact (S ⋙ U).hom_ext_of_isRightKanExtension β _ _
        (hf.trans ((S ⋙ U).liftOfIsRightKanExtension_fac β T γ).symm)
    refine ⟨pw, g, ?_⟩
    intro R γ h
    obtain ⟨f, hf, _⟩ := g R γ
    obtain ⟨r, hr, _⟩ := h _ β
    obtain ⟨_, _, u⟩ := h R γ
    obtain ⟨_, _, v⟩ := g _ β
    exact ⟨⟨f, r, (u _ (by simp [hr, hf])).trans (u _ (by simp)).symm,
      (v _ (by simp [hf, hr])).trans (v _ (by simp)).symm⟩⟩
  · intro J E D _ _ _ Q _ P h K c hc hk
    exact h (K.op ⋙ Q) _ (isLimitOfPreserves Q (isLimitConeOfCoconeUnop K.op hc))
      (fun j => hk j.unop)
  · intro C _ h X Y
    constructor
    intro f g
    by_contra hn
    obtain ⟨d, hd⟩ := indicators f g hn
    apply not_small_type.{0,0}
    rcases h with h | h
    · obtain ⟨P, π, l⟩ := h (fun _ => Y)
      exact small_of_injective_of_exists (fun u : X ⟶ P => fun j => u ≫ π j)
        hd (fun i => ⟨_, funext (l X (d i)).choose_spec.1⟩)
    · obtain ⟨P, ι, l⟩ := h (fun _ => X)
      exact small_of_injective_of_exists (fun u : P ⟶ Y => fun j => ι j ≫ u)
        hd (fun i => ⟨_, funext (l Y (d i)).choose_spec.1⟩)
  · refine ⟨fun _ => Unit, fun _ => Bool, ?_⟩
    intro h
    obtain ⟨d, hd⟩ := indicators true false (by decide : true ≠ false)
    apply not_small_type.{0,0}
    exact small_of_injective (f := fun i => (show LargeSetProdHom (fun _ => Unit)
      (fun _ => Bool) from fun j _ => d i j))
      (fun _ _ e => hd (funext fun j => congrFun (congrFun e j) ()))
  · intro A G h
    apply not_small_type.{0,0}
    exact small_of_injective_of_exists (fun a j => Nonempty (G a j))
      (g := fun i j : Type => i = j)
      (fun i j e => (congrFun e j).mpr rfl) (separateSupport A G h)

