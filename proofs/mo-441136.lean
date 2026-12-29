import OMAStatements.S_mo_441136
import Mathlib

-- Source: https://mathoverflow.net/questions/441136
-- Statement: @drdedge, PR #396701


open CategoryTheory MonoidalCategory OMA.S_mo_441136
open scoped MonObj ComonObj
open DaggerMonoidalCategory
noncomputable section
namespace Wat
variable {C : Type} [Category.{0} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

section Unitary
variable [DaggerMonoidalCategory C] {A B : C} [UnitaryFrobeniusObj A] [UnitaryFrobeniusObj B]

lemma from_sub (i : B ⟶ A) (h : IsUnitaryFrobeniusSubalgebra i) :
    IsUnitaryBiprojection A (dagger i ≫ i) := by
  have hη : η[A] ≫ dagger i = η[B] := by
    rw [← h.map_one, Category.assoc, h.isometry, Category.comp_id]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [h.isometry, Category.assoc, ← Category.assoc i (dagger i)]
  · rw [dagger_comp, dagger_dagger]
  · rw [← Category.assoc, hη, h.map_one]
  · rw [comp_whiskerRight, Category.assoc, ← Category.assoc _ _ i, ← Category.assoc (i ▷ A), h.left_condExp]
    simp only [Category.assoc, h.map_mul, ← MonoidalCategory.tensorHom_def_assoc,
      tensorHom_comp_tensorHom_assoc]
  · rw [whiskerLeft_comp, Category.assoc, ← Category.assoc _ _ i, ← Category.assoc (A ◁ i), h.right_condExp]
    simp only [Category.assoc, h.map_mul, ← MonoidalCategory.tensorHom_def'_assoc,
      tensorHom_comp_tensorHom_assoc]

lemma top_bip (A : C) [UnitaryFrobeniusObj A] : IsUnitaryBiprojection A (𝟙 A) := by
  constructor <;> simp [dagger_id]

lemma forget (p : A ⟶ A) (hp : IsUnitaryBiprojection A p) : IsBiprojection A p := by
  refine ⟨hp.idem, hp.unit, ?_, hp.left_exchange, hp.right_exchange, ?_, ?_⟩
  · have h := congrArg dagger hp.unit
    simpa only [dagger_comp, hp.selfAdj, UnitaryFrobeniusObj.counit_eq_dagger_one] using h
  · have h := congrArg dagger hp.left_exchange
    simpa only [dagger_comp, hp.selfAdj, UnitaryFrobeniusObj.comul_eq_dagger_mul,
      ← tensorHom_id, dagger_tensorHom, dagger_id, Category.assoc] using h
  · have h := congrArg dagger hp.right_exchange
    simpa only [dagger_comp, hp.selfAdj, UnitaryFrobeniusObj.comul_eq_dagger_mul,
      ← id_tensorHom, dagger_tensorHom, dagger_id, Category.assoc] using h

end Unitary


section Conv
variable {A : C} [FrobeniusObj A]

def L (x : A ⟶ A) : A ⟶ A := Δ[A] ≫ (x ▷ A) ≫ μ[A]
def R (x : A ⟶ A) : A ⟶ A := Δ[A] ≫ (A ◁ x) ≫ μ[A]
def cv (x y : A ⟶ A) : A ⟶ A := Δ[A] ≫ (x ⊗ₘ y) ≫ μ[A]

lemma L_comm (x : A ⟶ A) : μ[A] ≫ L x = (L x ▷ A) ≫ μ[A] := by
  unfold L
  rw [← Category.assoc, ← FrobeniusObj.frob_right]
  simp only [comp_whiskerRight, Category.assoc]
  rw [whisker_exchange_assoc, ← associator_naturality_left_assoc, MonObj.mul_assoc]

lemma R_comm (x : A ⟶ A) : μ[A] ≫ R x = (A ◁ R x) ≫ μ[A] := by
  unfold R
  rw [← Category.assoc, ← FrobeniusObj.frob_left]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc, MonObj.mul_assoc_flip]


lemma skL (ha : IsConnected A) (hne : η[A] ≠ 0) (x : A ⟶ A) :
    ∃ c : ℂ, L x = c • 𝟙 A := by
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' η[A] hne).mp ha (η[A] ≫ L x)
  refine ⟨c, ?_⟩
  apply (cancel_epi (λ_ A).hom).mp
  rw [← MonObj.one_mul, Category.assoc, L_comm, ← Category.assoc, ← comp_whiskerRight,
    ← hc, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, Category.comp_id]

lemma skR (ha : IsConnected A) (hne : η[A] ≠ 0) (x : A ⟶ A) :
    ∃ c : ℂ, R x = c • 𝟙 A := by
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' η[A] hne).mp ha (η[A] ≫ R x)
  refine ⟨c, ?_⟩
  apply (cancel_epi (ρ_ A).hom).mp
  rw [← MonObj.mul_one, Category.assoc, R_comm, ← Category.assoc, ← whiskerLeft_comp,
    ← hc, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, Category.comp_id]

lemma cv_diag {p : A ⟶ A} (hp : IsBiprojection A p) : cv p p = L p ≫ p := by
  simp only [cv, L, Category.assoc, hp.left_exchange]


lemma squeeze {p y : A ⟶ A} (hp : p ≫ p = p)
    (h : ∃ c : ℂ, p ≫ y = c • p) (k : ∃ c : ℂ, y ≫ p = c • p) : p ≫ y = y ≫ p := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := k
  calc
    _ = (p ≫ y) ≫ p := by rw [ha, Linear.smul_comp, hp]
    _ = _ := by rw [Category.assoc, hb, Linear.comp_smul, hp]

lemma cp (ha : IsConnected A) (hne : η[A] ≠ 0) {p : A ⟶ A}
    (hp : IsBiprojection A p) (x : A ⟶ A) : p ≫ cv p x = cv p x ≫ p := by
  apply squeeze hp.idem
  · obtain ⟨c,h⟩ := skR ha hne (p ≫ x)
    refine ⟨c, ?_⟩
    have he : p ≫ cv p x = p ≫ R (p ≫ x) := by
      unfold cv R
      rw [tensorHom_def_assoc, whiskerLeft_comp, Category.assoc]
      simp only [← Category.assoc, hp.left_coexchange, hp.right_coexchange]
    rw [he, h, Linear.comp_smul, Category.comp_id]
  · obtain ⟨c,h⟩ := skR ha hne (x ≫ p)
    refine ⟨c, ?_⟩
    have he : cv p x ≫ p = R (x ≫ p) ≫ p := by
      simp only [cv, R, whiskerLeft_comp, tensorHom_def', Category.assoc,
        hp.left_exchange, hp.right_exchange]
    rw [he, h, Linear.smul_comp, Category.id_comp]

lemma pc (ha : IsConnected A) (hne : η[A] ≠ 0) {p : A ⟶ A}
    (hp : IsBiprojection A p) (x : A ⟶ A) : p ≫ cv x p = cv x p ≫ p := by
  apply squeeze hp.idem
  · obtain ⟨c,h⟩ := skL ha hne (p ≫ x)
    refine ⟨c, ?_⟩
    have he : p ≫ cv x p = p ≫ L (p ≫ x) := by
      unfold cv L
      rw [tensorHom_def'_assoc, comp_whiskerRight, Category.assoc]
      simp only [← Category.assoc, hp.left_coexchange, hp.right_coexchange]
    rw [he, h, Linear.comp_smul, Category.comp_id]
  · obtain ⟨c,h⟩ := skL ha hne (x ≫ p)
    refine ⟨c, ?_⟩
    have he : cv x p ≫ p = L (x ≫ p) ≫ p := by
      simp only [cv, L, comp_whiskerRight, MonoidalCategory.tensorHom_def, Category.assoc,
        hp.left_exchange, hp.right_exchange]
    rw [he, h, Linear.smul_comp, Category.id_comp]

open MonoidalPreadditive MonoidalLinear Preadditive
lemma cv_sub (a b x : A ⟶ A) : cv (a-b) x = cv a x - cv b x := by
  symm
  rw [sub_eq_iff_eq_add]
  conv_lhs => rw [← sub_add_cancel a b]
  simp only [cv, MonoidalCategory.tensorHom_def, add_whiskerRight, add_comp, comp_add]

lemma cv_sub' (a b x : A ⟶ A) : cv x (a-b) = cv x a - cv x b := by
  symm
  rw [sub_eq_iff_eq_add]
  conv_lhs => rw [← sub_add_cancel a b]
  simp only [cv, MonoidalCategory.tensorHom_def, whiskerLeft_add, add_comp, comp_add]


def cm (p x : A ⟶ A) := p ≫ x - x ≫ p

lemma cm_cv (ha : IsConnected A) (hne : η[A] ≠ 0) {p q : A ⟶ A}
    (hp : IsBiprojection A p) (hq : IsBiprojection A q)
    {c : ℂ} (hc : L q = c • 𝟙 A) :
    cm p (cv (q-p) (q-p)) = c • cm p q := by
  rw [cv_sub, cv_sub', cv_diag hq, hc, Linear.smul_comp, Category.id_comp]
  simp only [cm, comp_sub, sub_comp, cp ha hne hp, pc ha hne hp,
    Linear.smul_comp, Linear.comp_smul, smul_sub]
  abel

def shift (p d x : A ⟶ A) := x ≫ d - (p ≫ x ≫ d + p ≫ x ≫ d)

lemma idem_key {p q : A ⟶ A} (hp : p ≫ p = p) (hq : q ≫ q = q) :
    q - p - shift p (q-p) (q-p) = cm p (cm p q) := by
  simp only [shift, cm, sub_comp, comp_sub, Category.assoc, hq, hp,
    ← Category.assoc p p]
  abel

end Conv
end Wat
namespace Wat
section
variable {S : Type}
def sm (f : S → S → ℂ) := ∃ V : Submodule ℂ (S → ℂ), V.FG ∧ ∀ p, f p ∈ V

lemma row (f : S → ℂ) : sm (fun _ : S => f) :=
  ⟨_, Submodule.fg_span_singleton f, fun _ => Submodule.mem_span_singleton_self _⟩

lemma col (f : S → ℂ) : sm (fun p => fun _ : S => f p) := by
  refine ⟨_, Submodule.fg_span_singleton (1 : S → ℂ), fun p => ?_⟩
  exact Submodule.mem_span_singleton.mpr ⟨f p, by ext; simp⟩

variable {f g : S → S → ℂ}

lemma sm.mul (hf : sm f) (hg : sm g) : sm (fun p q => f p q * g p q) := by
  obtain ⟨V,hV,hf⟩ := hf
  obtain ⟨W,hW,hg⟩ := hg
  exact ⟨_, hV.mul hW, fun p => Submodule.mul_mem_mul (hf p) (hg p)⟩

lemma sm.add (hf : sm f) (hg : sm g) : sm (fun p q => f p q + g p q) := by
  obtain ⟨V,hV,hf⟩ := hf
  obtain ⟨W,hW,hg⟩ := hg
  exact ⟨_, hV.sup hW, fun p => (V ⊔ W).add_mem
    (Submodule.mem_sup_left (hf p)) (Submodule.mem_sup_right (hg p))⟩

lemma sm.sub (hf : sm f) (hg : sm g) : sm (fun p q => f p q - g p q) := by
  obtain ⟨V,hV,hf⟩ := hf
  obtain ⟨W,hW,hg⟩ := hg
  exact ⟨_, hV.sup hW, fun p => (V ⊔ W).sub_mem
    (Submodule.mem_sup_left (hf p)) (Submodule.mem_sup_right (hg p))⟩

lemma sm_sum {I : Type} (t : Finset I) (F : I → S → S → ℂ) (h : ∀ i, sm (F i)) :
    sm (fun p q => ∑ i ∈ t, F i p q) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact row _
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

lemma sm_prod {I : Type} (t : Finset I) (F : I → S → S → ℂ) (h : ∀ i, sm (F i)) :
    sm (fun p q => ∏ i ∈ t, F i p q) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact row _
  | @insert i s hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

variable {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
lemma sm_diff (v : S → E) (l : S → E →ₗ[ℂ] ℂ) :
    sm (fun p q => l p (v q - v p)) := by
  simp only [map_sub]
  refine sm.sub ?_ (col _)
  let T : (E →ₗ[ℂ] ℂ) →ₗ[ℂ] (S → ℂ) :=
    ⟨⟨fun L q => L (v q), by intros; rfl⟩, by intros; rfl⟩
  exact ⟨_, Module.Finite.fg_top.map T, fun p => ⟨l p, Submodule.mem_top, rfl⟩⟩

lemma sm_finite (hf : sm f) (hd : ∀ p, f p p ≠ 0) (ho : ∀ p q, p ≠ q → f p q = 0) :
    Finite S := by
  classical
  obtain ⟨V,hV,h⟩ := hf
  haveI : Module.Finite ℂ V := Module.Finite.of_fg hV
  let G : S → V := fun p => ⟨_,h p⟩
  suffices LinearIndependent ℂ G from this.finite
  refine linearIndependent_iff'.mpr fun t a ha i hi => ?_
  have e := congrArg (fun y : V => (y : S → ℂ) i) ha
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, G] at e
  rw [Finset.sum_eq_single_of_mem i hi (fun j _ hji => by rw [ho j i hji, mul_zero])] at e
  exact (mul_eq_zero.mp e).resolve_right (hd i)

end
end Wat
namespace Wat
open MonoidalPreadditive MonoidalLinear Preadditive
variable {C : Type} [Category.{0} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {A : C} [FrobeniusObj A]

def sh (p x : A ⟶ A) : (A ⟶ A) →ₗ[ℂ] (A ⟶ A) where
  toFun d := shift p d x
  map_add' a b := by simp only [shift, comp_add]; abel
  map_smul' a b := by simp only [shift, Linear.comp_smul, RingHom.id_apply, smul_sub, smul_add]

def br (p x : A ⟶ A) : (A ⟶ A) →ₗ[ℂ] (A ⟶ A) where
  toFun d := cm p (cm p (cv d x))
  map_add' a b := by
    simp only [comp_sub, sub_comp, cm, cv, MonoidalCategory.tensorHom_def, add_whiskerRight,
      add_comp, comp_add]; abel
  map_smul' a b := by
    simp only [comp_sub, sub_comp, cm, cv, MonoidalCategory.tensorHom_def, smul_whiskerRight,
      Linear.comp_smul, Linear.smul_comp, RingHom.id_apply, smul_sub]

def T (p q : A ⟶ A) (c : ℂ) : (A ⟶ A) →ₗ[ℂ] (A ⟶ A) where
  toFun x := c • (x - shift p (q-p) x) - cm p (cm p (cv (q-p) x))
  map_add' a b := by
    simp only [comp_sub, sub_comp, shift, cm, cv, MonoidalCategory.tensorHom_def, whiskerLeft_add,
      add_comp, comp_add, smul_sub, smul_add]; abel
  map_smul' a b := by
    simp only [comp_sub, sub_comp, shift, cm, cv, MonoidalCategory.tensorHom_def, whiskerLeft_smul,
      Linear.comp_smul, Linear.smul_comp, RingHom.id_apply, smul_sub, smul_add,
      smul_comm c a]

variable [FiniteDimensional ℂ (A ⟶ A)]

lemma sm_det {S : Type} (v : S → (A ⟶ A)) (c : S → ℂ) :
    sm (fun p q => LinearMap.det (T (v p) (v q) (c q))) := by
  classical
  let b := Module.finBasis ℂ (A ⟶ A)
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply']
  apply sm_sum
  intro σ
  apply sm.mul (row _)
  apply sm_prod
  intro i
  simp only [LinearMap.toMatrix_apply, ← Module.Basis.coord_apply]
  let l := b.coord (σ i)
  change sm (fun p q => l (c q • (b i - sh (v p) (b i) (v q - v p)) -
    br (v p) (b i) (v q - v p)))
  simp only [map_sub (f := l), map_smul, smul_eq_mul]
  exact ((row c).mul ((row (fun _ => l (b i))).sub
    (sm_diff v (fun p => l.comp (sh (v p) (b i)))))).sub
    (sm_diff v (fun p => l.comp (br (v p) (b i))))

lemma fin (ha : IsConnected A) (hne : η[A] ≠ 0)
    (S : Set (A ⟶ A)) (hb : ∀ p ∈ S, IsBiprojection A p)
    (hl : ∀ p ∈ S, L p ≠ 0) : S.Finite := by
  classical
  choose c hc using fun q : S => skL ha hne q.val
  apply Set.finite_coe_iff.mp
  apply sm_finite (sm_det (fun q : S => q.val) c)
  · intro p
    have hn : c p ≠ 0 := by
      intro hz
      apply hl _ p.property
      rw [hc, hz, zero_smul]
    have ht : T p.val p.val (c p) = c p • LinearMap.id := by
      ext x
      simp [T, shift, cm, cv, MonoidalCategory.tensorHom_def]
    rw [ht, LinearMap.det_smul]
    simp [hn]
  · intro p q hne'
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
    have h := hb p.val p.property
    have k := hb q.val q.property
    have he : q.val - p.val ∈ LinearMap.ker (T p.val q.val (c q)) := by
      rw [LinearMap.mem_ker]
      change c q • (q.val - p.val - shift p.val (q.val-p.val) (q.val-p.val)) - cm p.val (cm p.val (cv (q.val-p.val) (q.val-p.val))) = 0
      rw [idem_key h.idem k.idem, cm_cv ha hne h k (hc q)]
      simp only [cm, comp_sub, sub_comp, Linear.comp_smul, Linear.smul_comp, smul_sub, sub_self]
    intro hk
    rw [hk, Submodule.mem_bot, sub_eq_zero] at he
    exact hne' (Subtype.ext he.symm)
end Wat
namespace Wat
open CategoryTheory.Limits MonoidalPreadditive MonoidalLinear Preadditive
variable {C : Type} [Category.{0} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

lemma idne (h : Module.finrank ℂ (𝟙_ C ⟶ 𝟙_ C) = 1) : 𝟙 (𝟙_ C) ≠ 0 := by
  obtain ⟨f,hf,_⟩ := finrank_eq_one_iff'.mp h
  intro he
  exact hf (by rw [← Category.comp_id f, he, comp_zero])

lemma tr_fin {A : C} [FrobeniusObj A] [FiniteDimensional ℂ (A ⟶ A)]
    (h : Module.finrank ℂ (𝟙_ C ⟶ 𝟙_ C) = 1) (ha : IsConnected A) (he : η[A] ≫ ε[A] ≠ 0)
    (S : Set (A ⟶ A)) (hb : ∀ p ∈ S, IsBiprojection A p)
    (ht : ∀ p : A ⟶ A, p ≫ p = p → p ≠ 0 → (frobTrace A p).im = 0 ∧ 0 < (frobTrace A p).re) :
    S.Finite := by
  have hn : η[A] ≠ 0 := fun h => he (by rw [h, zero_comp])
  refine fin ha hn S hb fun p hp hz => ?_
  have hn' : p ≠ 0 := fun k => hn (by rw [← (hb p hp).unit, k, comp_zero])
  have t := (ht p (hb p hp).idem hn').2
  have e : frobTraceEnd A p = 0 := by
    have u := congrArg (fun f => η[A] ≫ f ≫ ε[A]) hz
    simpa only [frobTraceEnd, L, Category.assoc, zero_comp, comp_zero] using u
  have eq : frobTrace A p = 0 := by
    unfold frobTrace unitScalar
    split
    · rename_i hs
      exact (smul_eq_zero.mp ((Classical.choose_spec hs).symm.trans e)).resolve_right (idne h)
    · rfl
  simp [eq] at t

variable [DaggerMonoidalCategory C] {A : C} [UnitaryFrobeniusObj A]

lemma eta_ne (ha : IsConnected A) : η[A] ≠ 0 := by
  obtain ⟨f,hf,_⟩ := finrank_eq_one_iff'.mp ha
  intro hz
  have ht : 𝟙 A = 0 := by
    rw [← Iso.inv_hom_id (λ_ A), ← MonObj.one_mul, hz, zero_whiskerRight, zero_comp, comp_zero]
  exact hf (by rw [← Category.comp_id f, ht, comp_zero])

lemma Lsq (x : A ⟶ A) :
    L (x ≫ dagger x) = (Δ[A] ≫ x ▷ A) ≫ dagger (Δ[A] ≫ x ▷ A) := by
  have hd : dagger Δ[A] = μ[A] := by rw [UnitaryFrobeniusObj.comul_eq_dagger_mul, dagger_dagger]
  rw [dagger_comp, hd, ← tensorHom_id, dagger_tensorHom, dagger_id]
  simp only [L, tensorHom_id, comp_whiskerRight, Category.assoc]

lemma Lfaith (x : A ⟶ A) (h : L (x ≫ dagger x) = 0) : x = 0 := by
  rw [Lsq] at h
  have hz := dagger_faithful _ h
  have u := congrArg (fun f => f ≫ A ◁ ε[A]) hz
  change (Δ[A] ≫ x ▷ A) ≫ A ◁ ε[A] = _ at u
  rw [Category.assoc, ← whisker_exchange, ← Category.assoc, ComonObj.comul_counit,
    zero_comp] at u
  apply (cancel_mono (ρ_ A).inv).mp
  rw [zero_comp, rightUnitor_inv_naturality]
  exact u

lemma u_fin [FiniteDimensional ℂ (A ⟶ A)] (ha : IsConnected A) :
    {p : A ⟶ A | IsUnitaryBiprojection A p}.Finite := by
  refine fin ha (eta_ne ha) _ (fun p hp => forget p hp) ?_
  intro p hp hz
  change IsUnitaryBiprojection A p at hp
  have he := Lfaith p (by rw [hp.selfAdj, hp.idem, hz])
  exact eta_ne ha (by rw [← hp.unit, he, comp_zero])

lemma dag_zero {X Y : C} : dagger (0 : X ⟶ Y) = 0 := by
  simpa using dagger_smul (0 : ℂ) (0 : X ⟶ Y)

lemma dag_sub {X Y : C} (x y : X ⟶ Y) : dagger (x-y) = dagger x - dagger y := by
  rw [eq_sub_iff_add_eq, ← dagger_add, sub_add_cancel]

lemma l_zero (ha : IsConnected A) (h1 : 𝟙 (𝟙_ C) ≠ 0)
    (x y : A ⟶ A) (he : x ≫ dagger x + y ≫ dagger y = 0) : x = 0 := by
  have h : L (x ≫ dagger x) + L (y ≫ dagger y) = 0 := by
    rw [← show L (x ≫ dagger x + y ≫ dagger y) = L (x ≫ dagger x) + L (y ≫ dagger y) from
      by simp only [L, add_whiskerRight, add_comp, comp_add], he]
    simp [L]
  let f := η[A] ≫ Δ[A] ≫ x ▷ A
  let g := η[A] ≫ Δ[A] ≫ y ▷ A
  obtain ⟨a,ha',ea⟩ := dagger_pos_unit f
  obtain ⟨b,hb',eb⟩ := dagger_pos_unit g
  have hh : f ≫ dagger f + g ≫ dagger g = 0 := by
    have h' := congrArg (fun m => η[A] ≫ m ≫ dagger η[A]) h
    simpa only [f, g, Lsq, dagger_comp, add_comp, comp_add, Category.assoc,
      zero_comp, comp_zero] using h'
  rw [ea, eb, ← add_smul] at hh
  have eab : a + b = 0 := by exact_mod_cast (smul_eq_zero.mp hh).resolve_right h1
  have hf : f = 0 := dagger_faithful f (by rw [ea, show a = 0 by linarith, Complex.ofReal_zero, zero_smul])
  obtain ⟨c,hc⟩ := skL ha (eta_ne ha) (x ≫ dagger x)
  have hz : c • η[A] = 0 := by
    rw [← Category.comp_id η[A], ← Linear.comp_smul, ← hc, Lsq, ← Category.assoc]
    exact (congrArg (fun m => m ≫ dagger (Δ[A] ≫ x ▷ A)) hf).trans zero_comp
  apply Lfaith
  rw [hc, (smul_eq_zero.mp hz).resolve_right (eta_ne ha), zero_smul]

def gap (p q : A ⟶ A) := (𝟙 A - p) + (𝟙 A - q)

lemma aux_sq {p : A ⟶ A} (hp : IsUnitaryBiprojection A p) (x : A ⟶ A) :
    (x ≫ (𝟙 A - p)) ≫ dagger (x ≫ (𝟙 A - p)) = x ≫ (𝟙 A - p) ≫ dagger x := by
  rw [dagger_comp, dag_sub, dagger_id, hp.selfAdj, Category.assoc, ← Category.assoc (𝟙 A - p)]
  simp [sub_comp, comp_sub, hp.idem]

lemma gapKer (ha : IsConnected A) (h1 : 𝟙 (𝟙_ C) ≠ 0) {p q : A ⟶ A}
    (hp : IsUnitaryBiprojection A p) (hq : IsUnitaryBiprojection A q)
    (x : A ⟶ A) (h : x ≫ gap p q = 0) : x ≫ p = x := by
  unfold gap at h
  have he := l_zero ha h1 (x ≫ (𝟙 A - p)) (x ≫ (𝟙 A - q)) (by
    rw [aux_sq hp, aux_sq hq, ← comp_add, ← add_comp, ← Category.assoc, h, zero_comp])
  rw [comp_sub, Category.comp_id, sub_eq_zero] at he
  exact he.symm

section Split
variable [FiniteDimensional ℂ (A ⟶ A)]

lemma split_aux (d : A ⟶ A) (hd : dagger d = d) :
    ∃ r, (r ≫ d) ≫ d = d := by
  let M : (A ⟶ A) →ₗ[ℂ] (A ⟶ A) :=
    ⟨⟨fun x => x ≫ d, fun x y => by simp only [add_comp]⟩, fun a x => by simp only [Linear.smul_comp, RingHom.id_apply]⟩
  have hk : LinearMap.ker (M.comp M) = LinearMap.ker M := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.comp_apply]
    constructor
    · intro hx
      change (x ≫ d) ≫ d = 0 at hx
      apply dagger_faithful (x ≫ d)
      rw [dagger_comp, hd, ← Category.assoc, hx, zero_comp]
    · intro hx
      rw [hx, map_zero]
  have hr : LinearMap.range (M.comp M) = LinearMap.range M := by
    apply Submodule.eq_of_le_of_finrank_eq (LinearMap.range_comp_le_range M M)
    have h := (M.comp M).finrank_range_add_finrank_ker
    rw [hk] at h
    exact Nat.add_right_cancel (h.trans M.finrank_range_add_finrank_ker.symm)
  have he : d ∈ LinearMap.range (M.comp M) := hr.symm ▸
    (show d ∈ LinearMap.range M from ⟨𝟙 A, Category.id_comp d⟩)
  exact he

lemma proj (d : A ⟶ A) (hd : dagger d = d) :
    ∃ s r, dagger s = s ∧ s ≫ d = 0 ∧ d ≫ s = 0 ∧ s = 𝟙 A - r ≫ d ∧
      s = 𝟙 A - d ≫ dagger r := by
  obtain ⟨r,hr⟩ := split_aux d hd
  let s := 𝟙 A - r ≫ d
  have hs : s ≫ d = 0 := by rw [show s = _ from rfl, sub_comp, Category.id_comp, hr, sub_self]
  have ht : d ≫ dagger s = 0 := by rw [← hd, ← dagger_comp, hs, dag_zero]
  have e : s ≫ dagger s = dagger s := by
    conv_lhs => lhs; unfold s
    rw [sub_comp, Category.id_comp, Category.assoc, ht, comp_zero, sub_zero]
  have he := congrArg dagger e
  rw [dagger_comp, dagger_dagger, e] at he
  exact ⟨s, r, he, hs, he ▸ ht, rfl, by
    conv_lhs => rw [← he]; unfold s
    rw [dag_sub, dagger_id, dagger_comp, hd]⟩

end Split

lemma universal {X : C} {s d r : A ⟶ A} (hr : s = 𝟙 A - d ≫ r) {y : X ⟶ A}
    (h : y ≫ d = 0) : y ≫ s = y := by
  rw [hr, comp_sub, Category.comp_id, ← Category.assoc, h, zero_comp, sub_zero]

lemma intertwine {X : C} {a t b : X ⟶ X} {d s r : A ⟶ A}
    (ht : t = 𝟙 X - b ≫ a) (hs : s = 𝟙 A - d ≫ r)
    (ha : t ≫ a = 0) (hd : d ≫ s = 0) {F : X ⟶ A} (h : F ≫ d = a ≫ F) :
    F ≫ s = t ≫ F := by
  have h1 : t ≫ F ≫ s = F ≫ s := by
    rw [ht, sub_comp, Category.id_comp, Category.assoc, ← Category.assoc a, ← h,
      Category.assoc F, hd, comp_zero, comp_zero, sub_zero]
  have h2 : (t ≫ F) ≫ d = 0 := by rw [Category.assoc, h, ← Category.assoc, ha, zero_comp]
  rw [← h1, ← Category.assoc, universal hs h2]

lemma wsub (a b : A ⟶ A) : A ◁ (a-b) = A ◁ a - A ◁ b := by
  rw [eq_sub_iff_add_eq, ← whiskerLeft_add, sub_add_cancel]

lemma subw (a b : A ⟶ A) : (a-b) ▷ A = a ▷ A - b ▷ A := by
  rw [eq_sub_iff_add_eq, ← add_whiskerRight, sub_add_cancel]

lemma leftF {s p : A ⟶ A} (hp : IsUnitaryBiprojection A p) (hs : s ≫ p = s) :
    (s ▷ A ≫ μ[A]) ≫ p = A ◁ p ≫ s ▷ A ≫ μ[A] := by
  rw [Category.assoc, whisker_exchange_assoc]
  have h := congrArg (fun f => s ▷ A ≫ f) hp.left_exchange
  simpa only [← Category.assoc, MonoidalCategory.tensorHom_def, ← comp_whiskerRight, hs] using h

lemma rightF {s p : A ⟶ A} (hp : IsUnitaryBiprojection A p) (hs : s ≫ p = s) :
    (A ◁ s ≫ μ[A]) ≫ p = p ▷ A ≫ A ◁ s ≫ μ[A] := by
  rw [Category.assoc, ← whisker_exchange_assoc]
  have h := congrArg (fun f => A ◁ s ≫ f) hp.right_exchange
  simpa only [← Category.assoc, MonoidalCategory.tensorHom_def', ← whiskerLeft_comp, hs] using h

lemma dual_le {s p : A ⟶ A} (hs : dagger s = s) (hp : dagger p = p) (h : s ≫ p = s) :
    IdemLE s p := by
  refine ⟨h, ?_⟩
  simpa only [dagger_comp, hp, hs] using congrArg dagger h

lemma meet [FiniteDimensional ℂ (A ⟶ A)] (ha : IsConnected A) (h1 : 𝟙 (𝟙_ C) ≠ 0)
    (p q : A ⟶ A) (hp : IsUnitaryBiprojection A p) (hq : IsUnitaryBiprojection A q) :
    ∃ s, IsUnitaryBiprojection A s ∧ IdemLE s p ∧ IdemLE s q ∧
      ∀ w, IsUnitaryBiprojection A w → IdemLE w p → IdemLE w q → IdemLE w s := by
  let d := gap p q
  have hd : dagger d = d := by simp only [d, gap, dagger_add, dag_sub, dagger_id, hp.selfAdj, hq.selfAdj]
  obtain ⟨s,r,sa,sd,ds,h,k⟩ := proj d hd
  have sp := gapKer ha h1 hp hq s sd
  have sq := gapKer ha h1 hq hp s (by simpa only [d, gap, add_comm] using sd)
  refine ⟨s, ⟨universal k sd, sa, universal k ?_, ?_, ?_⟩, dual_le sa hp.selfAdj sp,
    dual_le sa hq.selfAdj sq, fun w hw wp wq => dual_le hw.selfAdj sa (universal k ?_)⟩
  · simp [d, gap, comp_add, comp_sub, hp.unit, hq.unit]
  · have ht : A ◁ s = 𝟙 (A ⊗ A) - A ◁ r ≫ A ◁ d := by rw [h, wsub, whiskerLeft_comp, whiskerLeft_id]
    have hu : A ◁ s ≫ A ◁ d = 0 := by rw [← whiskerLeft_comp, sd, whiskerLeft_zero]
    have hl : (s ▷ A ≫ μ[A]) ≫ d = A ◁ d ≫ s ▷ A ≫ μ[A] := by
      simp only [d, gap, comp_add, comp_sub, whiskerLeft_add, wsub, add_comp, sub_comp,
        whiskerLeft_id, Category.id_comp, Category.comp_id, leftF hp sp, leftF hq sq]
    rw [← Category.assoc, intertwine ht k hu ds hl, MonoidalCategory.tensorHom_def'_assoc]
  · have ht : s ▷ A = 𝟙 (A ⊗ A) - r ▷ A ≫ d ▷ A := by rw [h, subw, comp_whiskerRight, id_whiskerRight]
    have hu : s ▷ A ≫ d ▷ A = 0 := by rw [← comp_whiskerRight, sd, zero_whiskerRight]
    have hl : (A ◁ s ≫ μ[A]) ≫ d = d ▷ A ≫ A ◁ s ≫ μ[A] := by
      simp only [d, gap, comp_add, comp_sub, add_whiskerRight, subw, add_comp, sub_comp,
        id_whiskerRight, Category.id_comp, Category.comp_id, rightF hp sp, rightF hq sq]
    rw [← Category.assoc, intertwine ht k hu ds hl, MonoidalCategory.tensorHom_def_assoc]
  · simp [d, gap, comp_add, comp_sub, wp.1, wq.1]

lemma le_trans' {a b c : A ⟶ A} (ha : IdemLE a b) (hb : IdemLE b c) : IdemLE a c := by
  constructor
  · calc
      _ = (a ≫ b) ≫ c := by rw [ha.1]
      _ = a := by rw [Category.assoc, hb.1, ha.1]
  · calc
      _ = c ≫ b ≫ a := by rw [ha.2]
      _ = a := by rw [← Category.assoc, hb.2, ha.2]

lemma bottom [FiniteDimensional ℂ (A ⟶ A)] (ha : IsConnected A) (h1 : 𝟙 (𝟙_ C) ≠ 0) :
    ∃ e : A ⟶ A, IsUnitaryBiprojection A e ∧
      ∀ p, IsUnitaryBiprojection A p → IdemLE e p := by
  classical
  have aux (t : Finset (A ⟶ A)) : ∃ e : A ⟶ A, IsUnitaryBiprojection A e ∧
      ∀ p ∈ t, IsUnitaryBiprojection A p → IdemLE e p := by
    induction t using Finset.induction_on with
    | empty => exact ⟨_, top_bip A, by simp⟩
    | @insert x t _ ih =>
      obtain ⟨e,he,hle⟩ := ih
      by_cases hx : IsUnitaryBiprojection A x
      · obtain ⟨s,hs,hx',he',_⟩ := meet ha h1 x e hx he
        refine ⟨s,hs,fun p hp h => ?_⟩
        rcases Finset.mem_insert.mp hp with rfl|hp
        · exact hx'
        · exact le_trans' he' (hle _ hp h)
      · refine ⟨e,he,fun p hp h => ?_⟩
        rcases Finset.mem_insert.mp hp with rfl|hp
        · contradiction
        · exact hle _ hp h
  obtain ⟨e,he,hle⟩ := aux (u_fin ha).toFinset
  exact ⟨e,he,fun p hp => hle p ((u_fin ha).mem_toFinset.mpr hp) hp⟩
end Wat
open Wat

theorem OMA.solution : type_of% @OMA.S_mo_441136.main := by
  constructor
  · intro C _ _ _ _ _ _ _ h A _ _ ha
    exact ⟨u_fin ha, fun i hi => from_sub i hi, top_bip A,
      bottom ha (idne h), meet ha (idne h)⟩
  · intro C _ _ _ _ _ _ h A _ _ ha _ he S hb ht _ _
    exact tr_fin h ha he S hb ht
