import OMAStatements.S_mo_113812
import Mathlib

-- Problem: mo-113812
-- Upstream: https://mathoverflow.net/questions/113812
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

section
open CategoryTheory Limits TopologicalSpace OMA.S_mo_113812 ZeroObject

namespace OMA.P113812

variable {A : Type 1} [Category.{0} A] [Abelian A] {B : Type 1} [Category.{0} B] [Abelian B]

lemma sesE {X M : A} (i : X ⟶ M) [Mono i] :
    (ShortComplex.mk _ _ (cokernel.condition i)).ShortExact :=
  ⟨ShortComplex.exact_cokernel i⟩

lemma step (T S : CohomologicalDeltaFunctor A B) (hT : IsEffaceable T) (n : ℕ)
    (η : T.obj n ⟶ S.obj n) :
    ∃ θ : T.obj (n + 1) ⟶ S.obj (n + 1), ∀ (E : ShortComplex A) (hE : E.ShortExact),
      η.app E.X₃ ≫ S.δ n E hE = T.δ n E hE ≫ θ.app E.X₁ := by
  have desc : ∀ {E : ShortComplex A} (hE : E.ShortExact), (T.obj (n + 1)).map E.f = 0 →
      Epi (T.δ n E hE) ∧ ∃ a, T.δ n E hE ≫ a = η.app E.X₃ ≫ S.δ n E hE := fun {E} hE h => by
    have := (ShortComplex.exact_iff_epi _ h).1 (T.exact_right n E hE)
    exact ⟨this, _, (T.exact_left n E hE).g_desc (η.app E.X₃ ≫ S.δ n E hE)
      (by simp [S.zero_left])⟩
  have gen : ∀ {D F : ShortComplex A} (hF : F.ShortExact) b,
      T.δ n F hF ≫ b = η.app F.X₃ ≫ S.δ n F hF → ∀ (hD : D.ShortExact) (θ : D ⟶ F),
      T.δ n D hD ≫ (T.obj (n + 1)).map θ.τ₁ ≫ b =
        η.app D.X₃ ≫ S.δ n D hD ≫ (S.obj (n + 1)).map θ.τ₁ := fun hF b hb hD θ => by
    rw [← reassoc_of% T.δ_natural n hD hF θ, hb, η.naturality_assoc, S.δ_natural n hD hF θ]
  choose M i hi h0 using hT n
  choose a ha using fun X => (desc (sesE (i X)) (h0 X)).2
  have key : ∀ (E : ShortComplex A) (hE : E.ShortExact) Y (f : E.X₁ ⟶ Y),
      T.δ n E hE ≫ (T.obj (n + 1)).map f ≫ a Y =
        η.app E.X₃ ≫ S.δ n E hE ≫ (S.obj (n + 1)).map f := by
    intro E hE Y f
    have := hE.mono_f
    have := hE.epi_g
    obtain ⟨b, hb⟩ := (desc (sesE (i Y ≫ pushout.inr E.f (f ≫ i Y)))
      (by rw [Functor.map_comp, h0, zero_comp])).2
    have h2 := gen _ _ hb (sesE (i Y)) (ShortComplex.homMk (𝟙 Y) (pushout.inr _ _)
      (cokernel.map _ _ (𝟙 _) (pushout.inr _ _) (by simp)) (by simp) (by simp))
    simp at h2
    have := (desc (sesE (i Y)) (h0 Y)).1
    rw [(cancel_epi _).1 ((ha Y).trans h2.symm)]
    exact gen _ _ hb hE (ShortComplex.homMk f (pushout.inl _ _)
      (hE.exact.desc (pushout.inl _ _ ≫ cokernel.π _)
        (by rw [pushout.condition_assoc, Category.assoc, ← Category.assoc (i Y),
          cokernel.condition, comp_zero]))
      (by rw [pushout.condition, Category.assoc]) (hE.exact.g_desc _ _).symm)
  refine ⟨⟨a, fun X Y f => ?_⟩, fun E hE => ?_⟩
  · have := (desc (sesE (i X)) (h0 X)).1
    rw [← cancel_epi (T.δ n _ (sesE (i X))), key _ (sesE (i X)) _ f, reassoc_of% (ha X)]
  · simpa using (key E hE _ (𝟙 _)).symm

lemma uniq {T S : CohomologicalDeltaFunctor A B} (hT : IsEffaceable T)
    (f g : DeltaFunctorMorphism T S) (h : f.app 0 = g.app 0) : f = g := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  congr
  funext n
  induction n with
  | zero => exact h
  | succ n ih =>
    ext X
    obtain ⟨M, i, hi, h0⟩ := hT n X
    have := (ShortComplex.exact_iff_epi _ h0).1 (T.exact_right n _ (sesE i))
    rw [← cancel_epi (T.δ n _ (sesE i)), ← hf, ← hg, ih]

lemma univ (T S : CohomologicalDeltaFunctor A B) (hT : IsEffaceable T)
    (η₀ : T.obj 0 ⟶ S.obj 0) : ∃! (η : DeltaFunctorMorphism T S), η.app 0 = η₀ := by
  choose st hst using step T S hT
  exact ⟨⟨fun n => Nat.rec η₀ st n, fun n => hst n _⟩, rfl, fun g hg => uniq hT _ _ hg⟩

lemma inv {T S : CohomologicalDeltaFunctor A B} (hT : IsEffaceable T) (f : DeltaFunctorMorphism T S)
    (g : DeltaFunctorMorphism S T) (h : f.app 0 ≫ g.app 0 = 𝟙 _) (n) : f.app n ≫ g.app n = 𝟙 _ :=
  congrArg (·.app n) (uniq hT
    ⟨fun n => f.app n ≫ g.app n, fun n E hE => by simp [g.comm_δ, reassoc_of% f.comm_δ n E hE]⟩
    ⟨fun _ => 𝟙 _, fun n E hE => by simp⟩ h)

/-! Sums and shifts -/

noncomputable abbrev sumF (F G : A ⥤ B) : A ⥤ B where
  obj X := F.obj X ⊞ G.obj X
  map f := biprod.map (F.map f) (G.map f)

lemma sum_exact {S T : ShortComplex B} (h : S.Exact) (h' : T.Exact) :
    (ShortComplex.mk (biprod.map S.f T.f) (biprod.map S.g T.g) (by ext <;> simp)).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements] at h h' ⊢
  intro P x hx
  dsimp at x hx
  obtain ⟨P1, p1, hp1, y1, hy1⟩ := h (x ≫ biprod.fst) (by simpa using hx =≫ biprod.fst)
  obtain ⟨P2, p2, hp2, y2, hy2⟩ := h' (p1 ≫ x ≫ biprod.snd)
    (by simpa using p1 ≫= hx =≫ biprod.snd)
  exact ⟨P2, p2 ≫ p1, epi_comp _ _, biprod.lift (p2 ≫ y1) y2, by ext <;> simp [hy1, ← hy2]⟩

noncomputable def sumT (T S : CohomologicalDeltaFunctor A B) : CohomologicalDeltaFunctor A B where
  obj n := sumF (T.obj n) (S.obj n)
  additive n := have := T.additive n; have := S.additive n
    ⟨by intros; ext <;> simp [sumF, Functor.map_add]⟩
  δ n E hE := biprod.map (T.δ n E hE) (S.δ n E hE)
  δ_natural n _ _ h₁ h₂ φ := by
    ext <;> simp [sumF, T.δ_natural n h₁ h₂ φ, S.δ_natural n h₁ h₂ φ]
  exact_mid n E hE := have := T.additive n; have := S.additive n
    sum_exact (T.exact_mid n E hE) (S.exact_mid n E hE)
  zero_left n E hE := by ext <;> simp [sumF, T.zero_left, S.zero_left]
  exact_left n E hE := sum_exact (T.exact_left n E hE) (S.exact_left n E hE)
  zero_right n E hE := by ext <;> simp [sumF, T.zero_right, S.zero_right]
  exact_right n E hE := sum_exact (T.exact_right n E hE) (S.exact_right n E hE)

noncomputable def shift (T : CohomologicalDeltaFunctor A B)
    (hm : ∀ {X Y : A} (i : X ⟶ Y), Mono i → Mono ((T.obj 0).map i)) :
    CohomologicalDeltaFunctor A B where
  obj n := Nat.casesOn n 0 T.obj
  additive n := by cases n; exacts [inferInstanceAs (0 : A ⥤ B).Additive, T.additive _]
  δ n E hE := match n with
    | 0 => 0
    | n + 1 => T.δ n E hE
  δ_natural n _ _ h₁ h₂ φ := by cases n; exacts [by simp, T.δ_natural _ h₁ h₂ φ]
  exact_mid n E hE := by
    cases n
    exacts [ShortComplex.exact_of_isZero_X₂ _ ((isZero_zero _).obj _), T.exact_mid _ E hE]
  zero_left n E hE := by cases n; exacts [comp_zero, T.zero_left _ E hE]
  exact_left n E hE := by
    cases n
    exacts [ShortComplex.exact_of_isZero_X₂ _ ((isZero_zero _).obj _), T.exact_left _ E hE]
  zero_right n E hE := by cases n; exacts [zero_comp, T.zero_right _ E hE]
  exact_right n E hE := by
    cases n
    exacts [(ShortComplex.exact_iff_mono _ rfl).2 (hm E.f hE.mono_f), T.exact_right _ E hE]

lemma extra (T : CohomologicalDeltaFunctor A B)
    (hm : ∀ {X Y : A} (i : X ⟶ Y), Mono i → Mono ((T.obj 0).map i)) :
    ∃ (E : CohomologicalDeltaFunctor A B),
      Nonempty (E.obj 0 ≅ T.obj 0) ∧
      ((∃ X : A, ¬ IsZero ((T.obj 0).obj X)) →
        ¬ IsEffaceable E ∧ (IsEffaceable T → IsEmpty (DeltaFunctorIso E T))) := by
  refine ⟨sumT T (shift T hm), ⟨NatIso.ofComponents
    (fun X => (isoBiprodZero ((isZero_zero _).obj X)).symm) fun _ => biprod.map_fst _ _⟩,
    fun ⟨X, hX⟩ => ?_⟩
  have hne : ¬ IsEffaceable (sumT T (shift T hm)) := fun h => by
    obtain ⟨M, i, hi, h0⟩ := h 0 X
    have := hm i hi
    exact hX (IsZero.of_mono_eq_zero ((T.obj 0).map i) (by
      simpa [shift] using congrArg (biprod.inr ≫ · ≫ biprod.snd)
        (show biprod.map ((T.obj 1).map i) ((T.obj 0).map i) = 0 from h0)))
  refine ⟨hne, fun hT => ⟨fun e => hne fun n X => ?_⟩⟩
  obtain ⟨M, i, hi, h0⟩ := hT n X
  exact ⟨M, i, hi, by
    simp [← NatIso.naturality_1 ⟨_, _, e.inv_hom_id (n + 1), e.hom_inv_id (n + 1)⟩ i, h0]⟩

/-! Sheaves -/

instance (X : TopCat.{0}) : (globalSections X).Additive := ⟨rfl⟩

instance (X : TopCat.{0}) : PreservesLimitsOfSize.{0, 0} (globalSections X) :=
  inferInstanceAs (PreservesLimitsOfSize.{0, 0}
    (sheafToPresheaf (Opens.grothendieckTopology X) _ ⋙
      (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{0}).obj (Opposite.op ⊤)))

noncomputable def ord : CohomologicalDeltaFunctor
    (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of PUnit.{1})) AddCommGrpCat.{0} where
  obj n := Nat.casesOn n (globalSections _) fun _ => 0
  additive n := by cases n; exacts [inferInstanceAs (globalSections _).Additive, inferInstance]
  δ _ _ _ := 0
  δ_natural := by simp
  exact_mid n E hE := by
    cases n
    exacts [hE.exact.map_of_mono_of_preservesKernel (globalSections _) hE.mono_f inferInstance,
      ShortComplex.exact_of_isZero_X₂ _ ((isZero_zero _).obj _)]
  zero_left _ _ _ := comp_zero
  exact_left n E hE := by
    cases n
    · refine (ShortComplex.exact_iff_epi _ rfl).2
        ((AddCommGrpCat.epi_iff_surjective _).2 fun t => ?_)
      obtain ⟨V, hV, ⟨s, hs⟩, hx⟩ := (TopCat.Presheaf.isLocallySurjective_iff _).1
        ((TopCat.Sheaf.isLocallySurjective_iff_epi E.g).2 hE.epi_g) ⊤ t PUnit.unit trivial
      obtain rfl : V = ⊤ := by ext ⟨⟩; simpa
      exact ⟨s, hs.trans (TopCat.Presheaf.restrict_self _)⟩
    · exact ShortComplex.exact_of_isZero_X₂ _ ((isZero_zero _).obj _)
  zero_right _ _ _ := zero_comp
  exact_right _ _ _ := ShortComplex.exact_of_isZero_X₂ _ ((isZero_zero _).obj _)

end OMA.P113812

open OMA.P113812

theorem OMA.solution : type_of% @OMA.S_mo_113812.main := by
  refine ⟨fun A _ _ B _ _ T S hT η₀ => univ T S hT η₀,
    fun X U => ⟨⟨equalizer.hom_ext (by
      unfold relSections; simp; exact Preadditive.comp_add _ _ _ _ _ _)⟩, fun i hi => ?_⟩,
    fun X => ⟨NatIso.ofComponents (fun F => @asIso _ _ _ _ (kernel.ι _)
      (kernel.ι_of_zero ((TopCat.Sheaf.isTerminalOfEmpty F).hom_ext _ _)))
      fun f => kernel.lift_ι _ _ _⟩,
    ⟨fun X U F => equalizer.hom_ext ?_,
      fun f g _ _ _ hUV hVW _ _ _ φ ψ => equalizer.hom_ext ?_⟩,
    fun X U T S hT hS eT eS => ?_,
    fun A _ _ B _ _ T hm => extra T hm, ?_⟩
  · have : Mono (i.hom.app (Opposite.op ⊤)) :=
      inferInstanceAs (Mono ((globalSections X).map i))
    unfold relSections
    infer_instance
  · erw [kernel.lift_ι, Category.id_comp]
    exact Category.comp_id _
  · erw [Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc, kernel.lift_ι]
    rfl
  · obtain ⟨f, hf, -⟩ := univ T S hT (eT.hom ≫ eS.inv)
    obtain ⟨g, hg, -⟩ := univ S T hS (eS.hom ≫ eT.inv)
    refine ⟨⟨f, g, inv hT f g (by simp [hf, hg]), inv hS g f (by simp [hf, hg])⟩, ⟨hf, hg⟩, ?_⟩
    rintro ⟨f', g', _, _⟩ ⟨hf', hg'⟩
    cases uniq hT f' f (hf'.trans hf.symm)
    cases uniq hS g' g (hg'.trans hg.symm)
    rfl
  · have hT : IsEffaceable ord := fun n X =>
      ⟨X, 𝟙 X, inferInstance, ((isZero_zero _).obj X).eq_of_src _ _⟩
    obtain ⟨E, hE, h⟩ := extra ord fun i hi =>
      inferInstanceAs (Mono ((globalSections _).map i))
    obtain ⟨h1, h2⟩ := h (by
      classical
      refine ⟨skyscraperSheaf (X := TopCat.of PUnit.{1}) PUnit.unit (AddCommGrpCat.of ℤ),
        fun h => ?_⟩
      have := AddCommGrpCat.subsingleton_of_isZero (show IsZero (AddCommGrpCat.of ℤ) by
        simpa [ord, globalSections, skyscraperSheaf] using h)
      exact zero_ne_one (Subsingleton.elim (α := ℤ) 0 1))
    exact ⟨ord, E, ⟨Iso.refl _⟩, hE, hT, h1,
      ⟨fun e => (h2 hT).false ⟨e.inv, e.hom, e.inv_hom_id, e.hom_inv_id⟩⟩⟩

end
