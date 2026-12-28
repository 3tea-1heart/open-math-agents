import OMAStatements.S_mo_415566
import Mathlib

namespace OMA.X_mo_415566
open OMA.S_mo_415566 CategoryTheory Opposite
open CategoryTheory.Limits hiding pullback

instance (k : ℤ) : (pullback k).IsEquivalence :=
  (shiftOrder k).equivalence.symm.op.congrLeft.isEquivalence_functor

lemma no_common (c d : Cell) (h1 : incidence d c) (h2 : incidence d (move (-3) c)) : False := by
  cases c <;> cases d <;> simp only [move, incidence] at * <;> omega

/-! Part B: no geometric point is fixed -/

section
variable (P : Presheaves ⥤ Type) [P.IsLeftAdjoint]

lemma rep (F : Presheaves) (z : P.obj F) :
    ∃ c, Nonempty (F.obj (op c)) ∧ Nonempty (P.obj (yoneda.obj c)) := by
  obtain ⟨j, y, -⟩ := Types.jointly_surjective _
    (isColimitOfPreserves P (Presheaf.isColimitTautologicalCocone F)) z
  exact ⟨j.left, ⟨yonedaEquiv j.hom⟩, ⟨y⟩⟩

variable [PreservesFiniteLimits P]

lemma no_fixed : IsEmpty (P ≅ pullback 3 ⋙ P) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨c, -, ⟨x⟩⟩ := rep P (⊤_ _) ((PreservesTerminal.iso P).inv (Types.terminalIso.inv ⟨⟩))
  obtain ⟨d, ⟨f⟩, ⟨y⟩⟩ := rep P _ (e.hom.app (yoneda.obj c) x)
  obtain ⟨b, ⟨w⟩, -⟩ := rep P (yoneda.obj c ⨯ yoneda.obj d)
    ((PreservesLimitPair.iso P _ _).inv ((Types.binaryProductIso _ _).inv (x, y)))
  exact no_common c b (leOfHom ((prod.fst : _ ⟶ yoneda.obj c).app _ w))
    ((leOfHom ((prod.snd : _ ⟶ yoneda.obj d).app _ w)).trans
      ((shiftOrder 3).le_symm_apply.2 (leOfHom f)))

end

/-! Part C: global sections and endomorphisms of the unit -/

lemma evalOne_bijective (F : QPresheaves) : Function.Bijective (evalOne F) := by
  refine ⟨fun f g h => ?_, fun s => ⟨{ app := fun x => ModuleCat.ofHom (.toSpanSingleton ℚ _ (s.1 x))
                                       naturality := fun x y u => ?_ }, ?_⟩⟩
  · ext x
    exact congrFun (congrArg Subtype.val h) x
  · ext
    simpa using (s.2 u).symm
  · exact Subtype.ext (funext fun x => one_smul ℚ (s.1 x))

lemma vle (i : ℤ) : Cell.vertex i ≤ Cell.edge i := show incidence _ _ from Or.inl rfl
lemma vle' (i : ℤ) : Cell.vertex (i + 1) ≤ Cell.edge i := show incidence _ _ from Or.inr rfl

lemma unit_const (f : rationalUnit ⟶ rationalUnit) (x : Cellᵒᵖ) :
    f.app x (1 : ℚ) = f.app (op (.vertex 0)) (1 : ℚ) := by
  have h {c c' : Cell} (h : c' ≤ c) : f.app (op c') (1 : ℚ) = f.app (op c) (1 : ℚ) :=
    ((evalOne rationalUnit f).2 (homOfLE h).op).symm
  let g (i : ℤ) : ℚ := f.app (op (.vertex i)) (1 : ℚ)
  have p : Function.Periodic g 1 := fun i => (h (vle' i)).trans (h (vle i)).symm
  have q (i : ℤ) : g i = g 0 := by simpa using p.int_mul_eq i
  obtain ⟨i | i⟩ := x
  exacts [q i, (h (vle i)).symm.trans (q i)]

lemma trace_part : ∃ e : ℚ ≃ₗ[ℚ] (rationalUnit ⟶ rationalUnit),
      (∀ a : ℚ, e a = scalarMap a) ∧
      ∃ t : ℚ →ₗ[ℚ] ℚ,
        (∀ a : ℚ, t a = e.symm ((shiftRational 3).map (e a))) ∧
        t = LinearMap.id ∧ LinearMap.trace ℚ ℚ t = 1 := by
  let e : ℚ ≃ₗ[ℚ] (rationalUnit ⟶ rationalUnit) :=
    { toFun := scalarMap
      map_add' := fun a b => by ext; exact add_mul a b (1 : ℚ)
      map_smul' := fun r a => by ext; exact mul_assoc r a (1 : ℚ)
      invFun := fun f => f.app (op (.vertex 0)) (1 : ℚ)
      left_inv := mul_one
      right_inv := fun f => by ext x; exact (mul_one (M := ℚ) _).trans (unit_const f x).symm }
  exact ⟨e, fun _ => rfl, .id, fun a => (e.symm_apply_apply a).symm, rfl, by simp⟩

/-! Part D: cofree presheaves, injectives, and the vanishing of Ext -/

/-- The cofree presheaf on a family of rational vector spaces. -/
def cofree (M : Cell → ModuleCat.{0} ℚ) : QPresheaves where
  obj c := .of ℚ (∀ t : {t : Cell // t ≤ c.unop}, M t.1)
  map {c _} u := ModuleCat.ofHom (LinearMap.pi fun t =>
    LinearMap.proj (φ := fun s : {s // s ≤ c.unop} => M s.1) ⟨t.1, t.2.trans (leOfHom u.unop)⟩)

/-- The map into a cofree presheaf determined by a family of linear maps. -/
def toCofree (M : Cell → ModuleCat.{0} ℚ) (X : QPresheaves)
    (l : ∀ t : Cell, X.obj (op t) →ₗ[ℚ] M t) : X ⟶ cofree M where
  app _ := ModuleCat.ofHom (LinearMap.pi fun t => l t.1 ∘ₗ (X.map (homOfLE t.2).op).hom)
  naturality _ _ u := by
    ext x
    funext t
    exact congrArg (l t.1) (ConcreteCategory.congr_hom (X.map_comp u (homOfLE t.2).op) x).symm

lemma cofree_apply {M : Cell → ModuleCat.{0} ℚ} {X : QPresheaves} (η : X ⟶ cofree M)
    {c : Cellᵒᵖ} {t : Cell} (h : t ≤ c.unop) (x : X.obj c) :
    η.app (op t) (X.map (homOfLE h).op x) ⟨t, le_rfl⟩ = η.app c x ⟨t, h⟩ :=
  congrFun (ConcreteCategory.congr_hom (η.naturality (homOfLE h).op) x) _

instance (M : Cell → ModuleCat.{0} ℚ) : Injective (cofree M) where
  factors {X Y} g f _ := by
    choose r hr using fun t => LinearMap.exists_leftInverse_of_injective (f.app (op t)).hom
      (LinearMap.ker_eq_bot.2 ((ModuleCat.mono_iff_injective _).1 inferInstance))
    refine ⟨toCofree M Y fun t =>
      LinearMap.proj (φ := fun s : {s // s ≤ t} => M s.1) ⟨t, le_rfl⟩ ∘ₗ (g.app (op t)).hom ∘ₗ r t, ?_⟩
    ext c x
    funext ⟨t, ht⟩
    rw [← cofree_apply g, ← cofree_apply]
    have h : r t (f.app (op t) (X.map (homOfLE ht).op x)) = X.map (homOfLE ht).op x :=
      LinearMap.congr_fun (hr t) _
    change g.app (op t) (r t (Y.map (𝟙 (op t)) (f.app (op t) (X.map (homOfLE ht).op x)))) _ = _
    rw [Y.map_id]
    exact congr(g.app (op t) $h _)

instance : IsGrothendieckAbelian.{0} QPresheaves :=
  .of_equivalence (sheafBotEquivalence (C := Cell) _)

/-! The resolution `0 → ℚ → I0 → I1 → 0` -/

def M0 : Cell → ModuleCat.{0} ℚ
  | .vertex _ => .of ℚ ℚ
  | .edge _ => .of ℚ PUnit

def M1 : Cell → ModuleCat.{0} ℚ
  | .vertex _ => .of ℚ PUnit
  | .edge _ => .of ℚ ℚ

def bump (m : ℤ → ℚ) : ∀ t : Cell, M0 t
  | .vertex j => m j
  | .edge _ => PUnit.unit

def lm (m : ℤ → ℚ) (t : Cell) : ℚ →ₗ[ℚ] M0 t := .toSpanSingleton ℚ _ (bump m t)

def l1 : ∀ t : Cell, (cofree M0).obj (op t) →ₗ[ℚ] M1 t
  | .vertex _ => (0 : _ →ₗ[ℚ] PUnit)
  | .edge i =>
    let p (j) (h : .vertex j ≤ Cell.edge i) : (cofree M0).obj (op (.edge i)) →ₗ[ℚ] ℚ :=
      LinearMap.proj (φ := fun s : {s // s ≤ Cell.edge i} => M0 s.1) ⟨.vertex j, h⟩
    p i (vle i) - p (i + 1) (vle' i)

abbrev SC : ShortComplex QPresheaves :=
  .mk (toCofree M0 rationalUnit (lm 1)) (toCofree M1 (cofree M0) l1) (by
    ext c
    funext ⟨t, _⟩
    cases t
    exacts [Subsingleton.elim (α := PUnit) _ _, sub_self _])

lemma SC_shortExact : SC.ShortExact := by
  have hm (c) : Mono (SC.f.app c) := by
    refine (ModuleCat.mono_iff_injective _).2 fun a b hab => ?_
    obtain ⟨i | i⟩ := c
    all_goals
      have h := congrFun hab ⟨.vertex i, by first | exact le_rfl | exact vle i⟩
      exact (mul_one (M := ℚ) a).symm.trans (h.trans (mul_one (M := ℚ) b))
  have he (c) : Epi (SC.g.app c) := by
    refine (ModuleCat.epi_iff_surjective _).2 fun y => ?_
    obtain ⟨i | i⟩ := c
    · refine ⟨0, funext fun ⟨t, ht⟩ => ?_⟩
      cases t
      exacts [Subsingleton.elim (α := PUnit) _ _, ht.elim]
    · let a : ℚ := y ⟨.edge i, le_rfl⟩
      refine ⟨fun t => bump (fun j => if j = i then a else 0) t.1, funext fun ⟨t, ht⟩ => ?_⟩
      cases t with
      | vertex j => exact Subsingleton.elim (α := PUnit) _ _
      | edge j =>
        obtain rfl : j = i := ht
        change (if j = j then a else 0) - (if j + 1 = j then a else 0) = a
        simp
  have := NatTrans.mono_of_mono_app SC.f
  have := NatTrans.epi_of_epi_app SC.g
  refine { exact := ?_ }
  rw [ShortComplex.exact_iff_isZero_homology]
  refine Functor.isZero _ fun c =>
    IsZero.of_iso ?_ (SC.mapHomologyIso ((evaluation _ _).obj c)).symm
  rw [← ShortComplex.exact_iff_isZero_homology, ShortComplex.moduleCat_exact_iff]
  intro x hx
  obtain ⟨i | i⟩ := c
  · refine ⟨x ⟨.vertex i, le_rfl⟩, funext fun ⟨t, ht⟩ => ?_⟩
    cases t with
    | vertex j =>
      obtain rfl : j = i := ht
      exact mul_one (M := ℚ) _
    | edge j => exact ht.elim
  · refine ⟨x ⟨.vertex i, vle i⟩, funext fun ⟨t, ht⟩ => ?_⟩
    cases t with
    | vertex j =>
      obtain rfl | rfl : j = i ∨ j = i + 1 := ht
      · exact mul_one (M := ℚ) _
      · exact (mul_one (M := ℚ) _).trans (sub_eq_zero.1 (congrFun hx ⟨.edge i, le_rfl⟩))
    | edge j => exact Subsingleton.elim (α := PUnit) _ _

lemma antiderivative (b : ℤ → ℚ) : ∃ m : ℤ → ℚ, ∀ i, m i - m (i + 1) = b i := by
  refine ⟨fun i => ∑ j ∈ .Ico i 0, b j - ∑ j ∈ .Ico 0 i, b j, fun i => ?_⟩
  obtain h | h := le_or_gt 0 i
  · dsimp only
    rw [Finset.Ico_eq_empty (a := i) (by omega), Finset.Ico_eq_empty (a := i + 1) (by omega),
      ← Finset.insert_Ico_right_eq_Ico_add_one h, Finset.sum_insert (by simp)]
    ring
  · dsimp only
    rw [Finset.Ico_eq_empty (b := i) (by omega), Finset.Ico_eq_empty (b := i + 1) (by omega),
      ← Finset.insert_Ico_add_one_left_eq_Ico h, Finset.sum_insert (by simp)]
    ring

lemma ext_vanish (n : ℕ) : Subsingleton (Abelian.Ext.{0} rationalUnit rationalUnit (n + 1)) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := Abelian.Ext.covariant_sequence_exact₁ rationalUnit SC_shortExact
    x (Abelian.Ext.eq_zero_of_injective _) (n₀ := n) rfl
  cases n with
  | zero =>
    obtain ⟨φ, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 y
    obtain ⟨ψ, rfl⟩ : ∃ ψ : rationalUnit ⟶ SC.X₂, ψ ≫ SC.g = φ := by
      obtain ⟨m, hm⟩ := antiderivative fun i => φ.app (op (.edge i)) (1 : ℚ) ⟨.edge i, le_rfl⟩
      refine ⟨toCofree M0 rationalUnit (lm m), ?_⟩
      ext c
      funext ⟨t, ht⟩
      cases t with
      | vertex i => exact Subsingleton.elim (α := PUnit) _ _
      | edge i =>
        refine Eq.trans ?_ (cofree_apply φ ht (1 : ℚ))
        change 1 * m i - 1 * m (i + 1) = _
        rw [one_mul, one_mul, hm]
        rfl
    rw [← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.comp_assoc_of_second_deg_zero,
      SC_shortExact.comp_extClass, Abelian.Ext.comp_zero]
  | succ n => rw [Abelian.Ext.eq_zero_of_injective y, Abelian.Ext.zero_comp]

end OMA.X_mo_415566

open OMA.S_mo_415566 OMA.X_mo_415566 CategoryTheory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_415566.main :=
  ⟨inferInstance, inferInstance, inferInstance, rfl,
    ⟨(evaluation Cellᵒᵖ Type).obj (op (.vertex 0)), inferInstance, inferInstance⟩,
    fun P _ _ => no_fixed P, evalOne_bijective, fun _ _ _ => rfl, trace_part, inferInstance,
    ext_vanish⟩
