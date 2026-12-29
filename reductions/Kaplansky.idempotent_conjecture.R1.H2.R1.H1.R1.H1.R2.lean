import OMAReductions.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H1_R1
import Mathlib

/-!
-- Source: https://github.com/openai/math/tree/3344da5/lean/OAI/RingTheory/BassTrace
-- Credit: OpenAI (openai/math, commit 3344da5, Apache License 2.0)
Adapted under Apache License 2.0 into a 1-level 2-hypothesis reduction tree (3 files total, each < 512 KiB).
Ported from Lean v4.34.1 to Lean v4.33.1.
-/

section Mod_TraceCoefficients
namespace OAI
namespace BassTrace
open scoped Classical
public noncomputable def classCoefficient {G : Type*} [Group G]
    (g : G) (a : MonoidAlgebra ℂ G) : ℂ := by
  classical
  exact a.coeff.sum fun h z => if IsConj h g then z else 0
public noncomputable def idempotentTraceCoefficient {G : Type*} [Group G]
    {q : ℕ} (e : Matrix (Fin q) (Fin q) (MonoidAlgebra ℂ G)) (g : G) : ℂ :=
  classCoefficient g (Matrix.trace e)
variable {G : Type*} [Group G]
@[simp] theorem classCoefficient_zero (g : G) :
    classCoefficient g 0 = 0 := by
  simp [classCoefficient]
@[simp] theorem classCoefficient_single (g h : G) (z : ℂ) :
    classCoefficient g (MonoidAlgebra.single h z) = if IsConj h g then z else 0 := by
  classical
  simp [classCoefficient, Finsupp.sum_single_index]
@[simp] theorem classCoefficient_add (g : G) (a b : MonoidAlgebra ℂ G) :
    classCoefficient g (a + b) = classCoefficient g a + classCoefficient g b := by
  classical
  apply Finsupp.sum_add_index
  · intro h _
    simp
  · intro h _ z w
    split_ifs <;> simp
@[simp] theorem classCoefficient_smul (g : G) (z : ℂ) (a : MonoidAlgebra ℂ G) :
    classCoefficient g (z • a) = z * classCoefficient g a := by
  classical
  unfold classCoefficient
  rw [MonoidAlgebra.coeff_smul, Finsupp.sum_smul_index (fun _ => by simp)]
  rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  split_ifs <;> simp
@[simp] theorem classCoefficient_sum {ι : Type*} (g : G) (s : Finset ι)
    (f : ι → MonoidAlgebra ℂ G) :
    classCoefficient g (∑ i ∈ s, f i) = ∑ i ∈ s, classCoefficient g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]
theorem classCoefficient_mul_comm (g : G) (a b : MonoidAlgebra ℂ G) :
    classCoefficient g (a * b) = classCoefficient g (b * a) := by
  induction a using MonoidAlgebra.induction_on with
  | of h =>
      induction b using MonoidAlgebra.induction_on with
      | of k =>
          have hconj : IsConj (h * k) (k * h) := by
            apply isConj_iff.mpr
            exact ⟨k, by simp [mul_assoc]⟩
          have hiff : IsConj (h * k) g ↔ IsConj (k * h) g :=
            ⟨hconj.symm.trans, hconj.trans⟩
          change classCoefficient g (MonoidAlgebra.single h 1 * MonoidAlgebra.single k 1) =
            classCoefficient g (MonoidAlgebra.single k 1 * MonoidAlgebra.single h 1)
          simp only [MonoidAlgebra.single_mul_single, classCoefficient_single, hiff]
      | add b c hb hc => simp only [mul_add, add_mul, classCoefficient_add, hb, hc]
      | smul z b hb => simp only [mul_smul_comm, smul_mul_assoc, classCoefficient_smul, hb]
  | add a c ha hc => simp only [add_mul, mul_add, classCoefficient_add, ha, hc]
  | smul z a ha => simp only [mul_smul_comm, smul_mul_assoc, classCoefficient_smul, ha]
theorem classCoefficient_matrix_mul_comm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (g : G) (a : Matrix ι κ (MonoidAlgebra ℂ G))
    (b : Matrix κ ι (MonoidAlgebra ℂ G)) :
    classCoefficient g (Matrix.trace (a * b)) =
      classCoefficient g (Matrix.trace (b * a)) := by
  classical
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, classCoefficient_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact classCoefficient_mul_comm g _ _
end BassTrace
end OAI
end Mod_TraceCoefficients

section Mod_ExteriorChains
namespace OAI
noncomputable section
namespace BassTrace
namespace Chains
open scoped BigOperators
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]
public abbrev contraction (α : M →ₗ[R] R) : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) α
lemma contraction_square (α : M →ₗ[R] R) (x : ExteriorAlgebra R M) :
    contraction α (contraction α x) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft α x
@[simp] lemma contraction_one (α : M →ₗ[R] R) :
    contraction α (1 : ExteriorAlgebra R M) = 0 :=
  CliffordAlgebra.contractLeft_one _ α
@[simp] lemma contraction_ι (α : M →ₗ[R] R) (v : M) :
    contraction α (ExteriorAlgebra.ι R v) = algebraMap R _ (α v) :=
  CliffordAlgebra.contractLeft_ι _ α v
lemma contraction_ι_mul (α : M →ₗ[R] R) (v : M) (x : ExteriorAlgebra R M) :
    contraction α (ExteriorAlgebra.ι R v * x) =
      α v • x - ExteriorAlgebra.ι R v * contraction α x :=
  CliffordAlgebra.contractLeft_ι_mul α v x
lemma cone_contraction (α : M →ₗ[R] R) {v : M} (hv : α v = 1)
    (x : ExteriorAlgebra R M) :
    contraction α (ExteriorAlgebra.ι R v * x) +
      ExteriorAlgebra.ι R v * contraction α x = x := by
  rw [contraction_ι_mul, hv, one_smul, sub_add_cancel]
lemma contraction_map (α : M →ₗ[R] R) (β : N →ₗ[R] R) (f : M →ₗ[R] N)
    (hf : ∀ v, β (f v) = α v) (x : ExteriorAlgebra R M) :
    contraction β (ExteriorAlgebra.map f x) =
      ExteriorAlgebra.map f (contraction α x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp [contraction, AlgHom.commutes]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x v hx =>
    change contraction β (ExteriorAlgebra.map f (ExteriorAlgebra.ι R v * x)) = _
    rw [map_mul, ExteriorAlgebra.map_apply_ι, contraction_ι_mul, contraction_ι_mul,
      hf, hx, map_sub, map_smul, map_mul, ExteriorAlgebra.map_apply_ι]
lemma contraction_ιMulti_succ (α : M →ₗ[R] R) {n : ℕ} (v : Fin (n+1) → M) :
    contraction α (ExteriorAlgebra.ιMulti R (n+1) v) =
      α (v 0) • ExteriorAlgebra.ιMulti R n (fun i => v i.succ) -
        ExteriorAlgebra.ι R (v 0) *
          contraction α (ExteriorAlgebra.ιMulti R n (fun i => v i.succ)) := by
  rw [ExteriorAlgebra.ιMulti_succ_apply, contraction_ι_mul]
  rfl
lemma contraction_ιMulti (α : M →ₗ[R] R) (n : ℕ) (v : Fin (n+1) → M) :
    contraction α (ExteriorAlgebra.ιMulti R (n+1) v) =
      ∑ i : Fin (n+1), ((-1 : R)^i.val * α (v i)) •
        ExteriorAlgebra.ιMulti R n (fun j => v (i.succAbove j)) := by
  induction n with
  | zero =>
    rw [contraction_ιMulti_succ]
    simp
  | succ n ih =>
    rw [contraction_ιMulti_succ, ih]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    rw [sub_eq_add_neg]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    simp only [Fin.val_succ, pow_succ, Matrix.vecTail, Function.comp_def, Fin.succ_succAbove_succ,
      Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero i), mul_smul_comm,
      mul_neg, mul_one, neg_mul, neg_smul]
lemma contraction_mem_exteriorPower (α : M →ₗ[R] R) (n : ℕ)
    {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^(n+1) M) :
    contraction α x ∈ ⋀[R]^n M := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree R (n+1)] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    induction n with
    | zero =>
      rw [contraction_ιMulti_succ]
      simp only [ExteriorAlgebra.ιMulti_zero_apply, contraction_one, mul_zero, sub_zero]
      exact Submodule.smul_mem _ _ (by simp [ExteriorAlgebra.exteriorPower])
    | succ n ih =>
      rw [contraction_ιMulti_succ]
      apply Submodule.sub_mem
      · exact Submodule.smul_mem _ _ (ExteriorAlgebra.ιMulti_range R (n+1) ⟨_, rfl⟩)
      · have ht := ih (fun i => v i.succ)
        rw [ExteriorAlgebra.exteriorPower, pow_succ' ]
        exact Submodule.mul_mem_mul (LinearMap.mem_range.mpr ⟨v 0, rfl⟩) ht
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | smul a x _ hx => simpa only [map_smul] using Submodule.smul_mem _ a hx
variable (Y : Type*)
public abbrev Vectors := Y →₀ ℂ
public abbrev Algebra := ExteriorAlgebra ℂ (Vectors Y)
public abbrev Degree (n : ℕ) := ⋀[ℂ]^n (Vectors Y)
public noncomputable def augmentation : Vectors Y →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (fun _ : Y => (1 : ℂ))
public noncomputable def boundary : Algebra Y →ₗ[ℂ] Algebra Y :=
  contraction (augmentation Y)
@[simp] lemma augmentation_single (y : Y) (c : ℂ) :
    augmentation Y (Finsupp.single y c) = c := by
  simp [augmentation]
lemma boundary_square (x : Algebra Y) : boundary Y (boundary Y x) = 0 :=
  contraction_square _ x
lemma vertex_contraction (y : Y) (x : Algebra Y) :
    boundary Y (ExteriorAlgebra.ι ℂ (Finsupp.single y 1) * x) +
      ExteriorAlgebra.ι ℂ (Finsupp.single y 1) * boundary Y x = x :=
  cone_contraction _ (augmentation_single Y y 1) x
lemma exists_filler [Nonempty Y] (n : ℕ) {x : Algebra Y} (hx : x ∈ Degree Y n)
    (hcycle : boundary Y x = 0) :
    ∃ z ∈ Degree Y (n+1), boundary Y z = x := by
  classical
  let y : Y := Classical.choice inferInstance
  refine ⟨ExteriorAlgebra.ι ℂ (Finsupp.single y 1) * x, ?_, ?_⟩
  · change _ ∈ (ExteriorAlgebra.ι ℂ).range ^ (n+1)
    rw [pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range.mpr ⟨_, rfl⟩) hx
  · have h := vertex_contraction Y y x
    simpa only [hcycle, mul_zero, add_zero] using h
end Chains
namespace Oriented
open scoped BigOperators
variable {Y A : Type*} [AddCommGroup A] [Module ℂ A]
public abbrev Degree (Y : Type*) (n : ℕ) := ⋀[ℂ]^n (Y →₀ ℂ)
public def wedge (n : ℕ) (v : Fin n → Y) : Degree Y n :=
  exteriorPower.ιMulti ℂ n (fun i => Finsupp.single (v i) 1)
lemma wedge_perm (n : ℕ) (v : Fin n → Y) (σ : Equiv.Perm (Fin n)) :
    wedge n (v ∘ σ) = Equiv.Perm.sign σ • wedge n v :=
  by simpa only [wedge, Function.comp_def] using
    (exteriorPower.ιMulti ℂ n).map_perm (fun i => Finsupp.single (v i) 1) σ
lemma wedge_eq_zero_of_not_injective (n : ℕ) {v : Fin n → Y}
    (hv : ¬ Function.Injective v) : wedge n v = 0 := by
  apply (exteriorPower.ιMulti ℂ n).map_eq_zero_of_not_injective
  intro h
  exact hv fun i j hij => h (by simpa only using congrArg (fun y => Finsupp.single y (1 : ℂ)) hij)
public structure AltFunction (Y : Type*) (n : ℕ) (A : Type*) [AddCommGroup A] where
  toFun : (Fin n → Y) → A
  perm : ∀ v (σ : Equiv.Perm (Fin n)), toFun (v ∘ σ) = Equiv.Perm.sign σ • toFun v
  zero : ∀ v, ¬ Function.Injective v → toFun v = 0
public instance {n : ℕ} : CoeFun (AltFunction Y n A) (fun _ => (Fin n → Y) → A) :=
  ⟨AltFunction.toFun⟩
variable [LinearOrder Y]
public abbrev basis (n : ℕ) : Module.Basis (Set.powersetCard Y n) ℂ (Degree Y n) :=
  (Finsupp.basisSingleOne : Module.Basis Y ℂ (Y →₀ ℂ)).exteriorPower n
lemma basis_eq_wedge (n : ℕ) (s : Set.powersetCard Y n) :
    basis n s = wedge n (Set.powersetCard.ofFinEmbEquiv.symm s) := by
  rw [exteriorPower.basis_apply]
  rfl
lemma exists_sorted_perm {n : ℕ} (v : Fin n → Y) (hv : Function.Injective v) :
    ∃ (s : Set.powersetCard Y n) (σ : Equiv.Perm (Fin n)),
      v = (Set.powersetCard.ofFinEmbEquiv.symm s) ∘ σ := by
  classical
  let s : Set.powersetCard Y n :=
    ⟨Finset.univ.image v, by simpa using Finset.card_image_of_injective Finset.univ hv⟩
  let w : Fin n ↪o Y := Set.powersetCard.ofFinEmbEquiv.symm s
  have hs (i : Fin n) : v i ∈ s := by simp [s]
  have hw (i : Fin n) : ∃ j, w j = v i :=
    (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s (v i)).mpr (hs i)
  let f : Fin n → Fin n := fun i => (hw i).choose
  have hf (i : Fin n) : w (f i) = v i := (hw i).choose_spec
  have hfinj : Function.Injective f := by
    intro i j hij
    apply hv
    rw [← hf i, ← hf j, hij]
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
  refine ⟨s, σ, ?_⟩
  funext i
  exact (hf i).symm
public def AltFunction.lift {n : ℕ} (f : AltFunction Y n A) : Degree Y n →ₗ[ℂ] A :=
  (basis n).constr ℂ fun s => f (Set.powersetCard.ofFinEmbEquiv.symm s)
@[simp] lemma AltFunction.lift_wedge {n : ℕ} (f : AltFunction Y n A)
    (v : Fin n → Y) : f.lift (wedge n v) = f v := by
  classical
  by_cases hv : Function.Injective v
  · obtain ⟨s, σ, rfl⟩ := exists_sorted_perm v hv
    rw [wedge_perm, f.perm, ← basis_eq_wedge]
    simp only [Units.smul_def, map_zsmul, AltFunction.lift, Module.Basis.constr_basis]
  · rw [wedge_eq_zero_of_not_injective n hv, map_zero, f.zero v hv]
lemma linearMap_ext_wedge {n : ℕ} {f g : Degree Y n →ₗ[ℂ] A}
    (h : ∀ v, f (wedge n v) = g (wedge n v)) : f = g := by
  apply (basis n).ext
  intro s
  rw [basis_eq_wedge]
  exact h _
lemma span_wedges (n : ℕ) :
    Submodule.span ℂ (Set.range (wedge (Y := Y) n)) = ⊤ := by
  apply top_unique
  rw [← (basis n).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨s, rfl⟩
  exact ⟨_, (basis_eq_wedge n s).symm⟩
end Oriented
namespace ChainHomotopy
open scoped BigOperators
open Oriented
variable {Y : Type*}
public def average (n : ℕ) (v : Fin n → Y) : Y →₀ ℂ :=
  (n : ℂ)⁻¹ • ∑ i, Finsupp.single (v i) 1
lemma average_perm (n : ℕ) (v : Fin n → Y) (σ : Equiv.Perm (Fin n)) :
    average n (v ∘ σ) = average n v := by
  unfold average
  congr 1
  exact Equiv.sum_comp σ (fun y => Finsupp.single (v y) (1 : ℂ))
lemma average_augmentation {n : ℕ} (hn : n ≠ 0) (v : Fin n → Y) :
    Chains.augmentation Y (average n v) = 1 := by
  simp [average, Nat.cast_ne_zero.mpr hn]
public def cone (n : ℕ) (v : Y →₀ ℂ) : Degree Y n →ₗ[ℂ] Degree Y (n+1) where
  toFun x := ⟨ExteriorAlgebra.ι ℂ v * x, by
    change _ ∈ (ExteriorAlgebra.ι ℂ).range ^ (n+1)
    rw [pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range.mpr ⟨v, rfl⟩) x.property⟩
  map_add' a b := by ext; exact mul_add _ _ _
  map_smul' a x := by ext; exact mul_smul_comm _ _ _
@[simp] lemma cone_coe (n : ℕ) (v : Y →₀ ℂ) (x : Degree Y n) :
    (cone n v x : Chains.Algebra Y) = ExteriorAlgebra.ι ℂ v * x := rfl
public def d (n : ℕ) : Degree Y (n+1) →ₗ[ℂ] Degree Y n :=
  ((Chains.boundary Y).comp (Degree Y (n+1)).subtype).codRestrict _ fun x =>
    Chains.contraction_mem_exteriorPower (Chains.augmentation Y) n x.property
@[simp] lemma d_coe (n : ℕ) (x : Degree Y (n+1)) :
    (d n x : Chains.Algebra Y) = Chains.boundary Y x := rfl
lemma d_square (n : ℕ) (x : Degree Y (n+2)) : d n (d (n+1) x) = 0 := by
  ext
  exact Chains.boundary_square _ _
lemma d_cone_cycle (n : ℕ) (v : Y →₀ ℂ) (hv : Chains.augmentation Y v = 1)
    (x : Degree Y n) (hx : Chains.boundary Y x = 0) :
    d n (cone n v x) = x := by
  ext
  change Chains.boundary Y (ExteriorAlgebra.ι ℂ v * (x : Chains.Algebra Y)) = _
  have he : Chains.boundary Y (ExteriorAlgebra.ι ℂ v * (x : Chains.Algebra Y)) +
      ExteriorAlgebra.ι ℂ v * Chains.boundary Y x = (x : Chains.Algebra Y) :=
    Chains.cone_contraction (Chains.augmentation Y) hv (x : Chains.Algebra Y)
  simpa only [hx, mul_zero, add_zero] using he
public def coneFunction {n : ℕ} (r : Degree Y n →ₗ[ℂ] Degree Y n) :
    AltFunction Y n (Degree Y (n+1)) where
  toFun v := cone n (average n v) (r (wedge n v))
  perm v σ := by
    rw [average_perm, wedge_perm]
    simp only [Units.smul_def, map_zsmul]
  zero v hv := by
    rw [wedge_eq_zero_of_not_injective n hv, map_zero, map_zero]
variable [LinearOrder Y]
public def coneLift {n : ℕ} (r : Degree Y n →ₗ[ℂ] Degree Y n) :
    Degree Y n →ₗ[ℂ] Degree Y (n+1) := (coneFunction r).lift
@[simp] lemma coneLift_wedge {n : ℕ} (r : Degree Y n →ₗ[ℂ] Degree Y n)
    (v : Fin n → Y) :
    coneLift r (wedge n v) = cone n (average n v) (r (wedge n v)) :=
  (coneFunction r).lift_wedge v
lemma d_coneLift {n : ℕ} (hn : n ≠ 0) (r : Degree Y n →ₗ[ℂ] Degree Y n)
    (hr : ∀ x, Chains.boundary Y (r x : Chains.Algebra Y) = 0) :
    (d n).comp (coneLift r) = r := by
  apply linearMap_ext_wedge
  intro v
  simp only [LinearMap.comp_apply, coneLift_wedge]
  exact d_cone_cycle n _ (average_augmentation hn v) _ (hr _)
omit [LinearOrder Y] in
lemma d_wedge (n : ℕ) (v : Fin (n+1) → Y) :
    d n (wedge (n+1) v) =
      ∑ i : Fin (n+1), (-1 : ℂ)^i.val • wedge n (fun j => v (i.succAbove j)) := by
  apply Subtype.ext
  change Chains.boundary Y (ExteriorAlgebra.ιMulti ℂ (n+1)
      (fun i => Finsupp.single (v i) 1)) = _
  rw [Chains.boundary, Chains.contraction_ιMulti]
  simp only [Chains.augmentation_single, mul_one, Submodule.coe_sum,
    Submodule.coe_smul, wedge, exteriorPower.ιMulti_apply_coe]
end ChainHomotopy
end BassTrace
end
end OAI
end Mod_ExteriorChains

section Mod_Incidence
namespace OAI
noncomputable section
namespace BassTrace
namespace OrientedIncidence
section
open scoped BigOperators
open Oriented ChainHomotopy
variable {V : Type*} [LinearOrder V]
public abbrev vertices {n : ℕ} (s : Set.powersetCard V n) : Fin n ↪o V :=
  Set.powersetCard.ofFinEmbEquiv.symm s
lemma vertices_mem {n : ℕ} (s : Set.powersetCard V n) (i : Fin n) : vertices s i ∈ s.val :=
  Finset.orderEmbOfFin_mem s.val s.property i
lemma vertices_range {n : ℕ} (s : Set.powersetCard V n) : Set.range (vertices s) = s.val :=
  Finset.range_orderEmbOfFin s.val s.property
public def eraseFace {n : ℕ} (s : Set.powersetCard V (n+1)) (i : Fin (n+1)) :
    Set.powersetCard V n :=
  ⟨s.val.erase (vertices s i), by simp [Finset.card_erase_of_mem (vertices_mem s i)]⟩
@[simp] lemma eraseFace_val {n : ℕ} (s : Set.powersetCard V (n+1)) (i : Fin (n+1)) :
    (eraseFace s i).val = s.val.erase (vertices s i) := rfl
lemma vertices_eraseFace {n : ℕ} (s : Set.powersetCard V (n+1)) (i : Fin (n+1)) :
    vertices (eraseFace s i) = i.succAboveOrderEmb.comp (vertices s) := by
  symm
  apply Finset.orderEmbOfFin_unique' (eraseFace s i).property
  intro j
  apply Finset.mem_erase.mpr
  exact ⟨fun h => Fin.succAbove_ne i j ((vertices s).injective h),vertices_mem s _⟩
lemma boundary_basis (n : ℕ) (s : Set.powersetCard V (n+1)) :
    d n (basis (Y := V) (n+1) s) =
      ∑ i : Fin (n+1), (-1 : ℂ)^i.val • basis n (eraseFace s i) := by
  rw [basis_eq_wedge,d_wedge]
  apply Finset.sum_congr rfl
  intro i _
  rw [basis_eq_wedge]
  congr 2
  exact congrArg (fun e : Fin n ↪o V => (e : Fin n → V)) (vertices_eraseFace s i).symm
lemma boundary_basis_coefficient (n : ℕ) (s : Set.powersetCard V (n+1))
    (t : Set.powersetCard V n) :
    (basis n).repr (d n (basis (Y := V) (n+1) s)) t =
      ∑ i : Fin (n+1), if eraseFace s i = t then (-1 : ℂ)^i.val else 0 := by
  simp only [boundary_basis,map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,
    Module.Basis.repr_self,Finsupp.single_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp_all
end
open scoped BigOperators
open Oriented ChainHomotopy
variable {V : Type*} [LinearOrder V] {n : ℕ}
lemma insert_eraseFace (s : Set.powersetCard V (n+1)) (i : Fin (n+1)) :
    insert (vertices s i) (eraseFace s i).val = s.val :=
  Finset.insert_erase (vertices_mem s i)
lemma eraseFace_neq (s : Set.powersetCard V (n+1)) (i : Fin (n+1)) :
    vertices s i ∉ (eraseFace s i).val := Finset.notMem_erase _ _
lemma incidence_pair_injective (t : Set.powersetCard V n)
    {a b : Set.powersetCard V (n+1) × Fin (n+1)}
    (ha : eraseFace a.1 a.2 = t) (hb : eraseFace b.1 b.2 = t)
    (he : vertices a.1 a.2 = vertices b.1 b.2) : a = b := by
  have hs : a.1 = b.1 := by
    apply Subtype.ext
    rw [← insert_eraseFace a.1 a.2,← insert_eraseFace b.1 b.2,ha,hb,he]
  apply Prod.ext hs
  exact (vertices b.1).injective (by simpa only [hs] using he)
public def incidencePairs (F : Finset (Set.powersetCard V (n+1))) (t : Set.powersetCard V n) :
    Finset (Set.powersetCard V (n+1) × Fin (n+1)) :=
  (F ×ˢ Finset.univ).filter fun p => eraseFace p.1 p.2 = t
public def apexes (F : Finset (Set.powersetCard V (n+1))) (t : Set.powersetCard V n) : Finset V :=
  (incidencePairs F t).image fun p => vertices p.1 p.2
lemma mem_apexes (F : Finset (Set.powersetCard V (n+1))) (t : Set.powersetCard V n) (u : V) :
    u ∈ apexes F t ↔ u ∉ t.val ∧ ∃ s ∈ F, s.val = insert u t.val := by
  constructor
  · intro h
    obtain ⟨⟨s,i⟩,hp,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hp,ht⟩ := Finset.mem_filter.mp hp
    have hs := (Finset.mem_product.mp hp).1
    refine ⟨ht ▸ eraseFace_neq s i,s,hs,?_⟩
    rw [← insert_eraseFace s i,ht]
  · rintro ⟨hu,s,hs,he⟩
    have hus : u ∈ s.val := he ▸ Finset.mem_insert_self _ _
    obtain ⟨i,rfl⟩ := (show u ∈ Set.range (vertices s) from (vertices_range s).symm ▸ hus)
    apply Finset.mem_image.mpr
    refine ⟨(s,i),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs,Finset.mem_univ _⟩,?_⟩,rfl⟩
    apply Subtype.ext
    simp only [eraseFace_val,he,Finset.erase_insert hu]
lemma sum_incidencePairs (F : Finset (Set.powersetCard V (n+1))) (t : Set.powersetCard V n)
    {A : Type*} [AddCommMonoid A] (f : V → A) :
    ∑ p ∈ incidencePairs F t, f (vertices p.1 p.2) = ∑ u ∈ apexes F t, f u := by
  symm
  apply Finset.sum_image
  intro a ha b hb he
  exact incidence_pair_injective t (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 he
lemma boundary_sum_coefficient (F : Finset (Set.powersetCard V (n+1)))
    (w : Set.powersetCard V (n+1) → ℂ) (t : Set.powersetCard V n) :
    (basis n).repr (d n (∑ s ∈ F, w s • basis (n+1) s)) t =
      ∑ p ∈ incidencePairs F t, w p.1 * (-1 : ℂ)^p.2.val := by
  simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,
    boundary_basis_coefficient,Finset.mul_sum]
  rw [incidencePairs,Finset.sum_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp
end OrientedIncidence
namespace Sparse.Orientation
section
open scoped BigOperators
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
lemma linearIndependent_of_normalized {I : Type*} {v : I → E}
    (hv : AffineIndependent ℝ v) (α : E →ₗ[ℝ] ℝ) (hα : ∀ i, α (v i) = 1) :
    LinearIndependent ℝ v := by
  classical
  rw [linearIndependent_iff']
  intro s w hw
  have hs : ∑ i ∈ s, w i = 0 := by
    have hh := congrArg α hw
    simpa only [map_sum,map_smul,hα,smul_eq_mul,mul_one,map_zero] using hh
  exact hv.eq_zero_of_sum_eq_zero hs hw
lemma det_ne_zero_of_normalized {n : ℕ} {v : Fin n → (Fin n → ℝ)}
    (hv : AffineIndependent ℝ v) (hα : ∀ i, ∑ j, v i j = 1) : Matrix.det v ≠ 0 := by
  let α : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ j, LinearMap.proj j
  have hi := linearIndependent_of_normalized hv α (by intro i; simpa [α] using hα i)
  exact Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.Nonsingular.of_linearIndependent_row hi)
public def facetForm (n : ℕ) (v : Fin n → (Fin (n+1) → ℝ)) : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ :=
  { toFun := fun x => Matrix.detRowAlternating.curryLeft x v
    map_add' := fun x y => by simp
    map_smul' := fun c x => by simp }
@[simp] lemma facetForm_apply (n : ℕ) (v : Fin n → (Fin (n+1) → ℝ))
    (x : Fin (n+1) → ℝ) : facetForm n v x = Matrix.det (Fin.cons x v) := rfl
lemma facetForm_vertex (n : ℕ) (v : Fin n → (Fin (n+1) → ℝ)) (j : Fin n) :
    facetForm n v (v j) = 0 := by
  rw [facetForm_apply]
  apply Matrix.det_zero_of_row_eq (i := 0) (j := j.succ) (Fin.succ_ne_zero j).symm
  simp
lemma facetForm_convexHull (n : ℕ) (v : Fin n → (Fin (n+1) → ℝ)) :
    ∀ x ∈ convexHull ℝ (Set.range v), facetForm n v x = 0 := by
  apply convexHull_min
  · rintro _ ⟨i,rfl⟩
    exact facetForm_vertex n v i
  · exact (facetForm n v).ker.convex
end
lemma det_cons_delete {n : ℕ} (v : Fin (n+1) → (Fin (n+1) → ℝ)) (i : Fin (n+1)) :
    Matrix.det (Fin.cons (v i) (fun j => v (i.succAbove j))) =
      (-1 : ℝ)^i.val * Matrix.det v := by
  have h := Matrix.detRowAlternating.neg_one_pow_smul_map_insertNth i (v i) (i.removeNth v)
  rw [Fin.insertNth_removeNth,Function.update_eq_self] at h
  change (-1 : ℤ) ^ i.val • Matrix.det v =
    Matrix.det (Fin.cons (v i) (fun j => v (i.succAbove j))) at h
  simpa only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] using h.symm
lemma realSign_negOnePow_mul (k : ℕ) (a : ℝ) :
    Real.sign ((-1 : ℝ)^k * a) = (-1 : ℝ)^k * Real.sign a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_neg_one,neg_mul,Real.sign_neg,ih,neg_mul]
lemma determinant_deletion_orientation {n : ℕ}
    (v : Fin (n+1) → (Fin (n+1) → ℝ)) (i : Fin (n+1)) :
    (Real.sign (Matrix.det v) : ℂ) * (-1 : ℂ)^i.val =
      (Real.sign (Matrix.det (Fin.cons (v i) (fun j => v (i.succAbove j)))) : ℂ) := by
  rw [det_cons_delete,realSign_negOnePow_mul]
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one]
  exact mul_comm _ _
open scoped BigOperators
lemma det_cons_unit {n : ℕ} (v : Fin n → (Fin (n+1) → ℝ)) (i : Fin (n+1)) :
    Matrix.det (Fin.cons (Pi.single i 1) v) =
      (-1 : ℝ)^i.val * Matrix.det (fun j k => v j (i.succAbove k)) := by
  calc
    _ = ∑ j : Fin (n+1), (-1 : ℝ)^j.val * (if j = i then 1 else 0) *
        Matrix.det (fun a b => v a (j.succAbove b)) :=
      by
        have h := Matrix.det_succ_row_zero (Fin.cons (Pi.single i 1) v)
        change Matrix.det (Fin.cons (Pi.single i 1) v) =
          ∑ j : Fin (n+1), (-1 : ℝ)^j.val *
            (Pi.single i (1 : ℝ) : Fin (n+1) → ℝ) j *
            Matrix.det (fun a b => v a (j.succAbove b)) at h
        simpa only [Pi.single_apply] using h
    _ = _ := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      · simp
lemma facetForm_on_unit {n : ℕ} (v : Fin n → (Fin (n+1) → ℝ)) (i : Fin (n+1)) :
    facetForm n v (Pi.single i 1) =
      (-1 : ℝ)^i.val * Matrix.det (fun j k => v j (i.succAbove k)) :=
  det_cons_unit v i
lemma facetForm_column_zero {n : ℕ} (v : Fin n → (Fin (n+1) → ℝ))
    (i : Fin (n+1)) (hi : ∀ j, v j i = 0) (k : Fin (n+1)) (hki : k ≠ i) :
    facetForm n v (Pi.single k 1) = 0 := by
  rw [facetForm_apply]
  apply Matrix.det_eq_zero_of_column_eq_zero i
  intro j
  cases j using Fin.cases with
  | zero => simp [hki.symm]
  | succ j => exact hi j
lemma linearMap_eq_coord_of_units {n : ℕ} (f : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (i : Fin n) (hf : ∀ k, k ≠ i → f (Pi.single k 1) = 0) (x : Fin n → ℝ) :
    f x = x i * f (Pi.single i 1) := by
  have hx : x = ∑ k : Fin n, x k • Pi.single k 1 := by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  have hh := congrArg f hx
  rw [map_sum] at hh
  simp only [map_smul,smul_eq_mul] at hh
  rw [hh,Finset.sum_eq_single i]
  · intro k _ hki
    simp [hf k hki]
  · simp
lemma facet_boundary_term {n : ℕ} (v : Fin n → (Fin (n+1) → ℝ)) (i : Fin (n+1)) :
    (if ∀ k, k ≠ i → facetForm n v (Pi.single k 1) = 0
       then Real.sign (facetForm n v (Pi.single i 1)) else 0) =
    (if ∀ j, v j i = 0 then
       (-1 : ℝ)^i.val * Real.sign (Matrix.det (fun j k => v j (i.succAbove k))) else 0) := by
  by_cases hi : ∀ j, v j i = 0
  · rw [if_pos hi,if_pos (fun k hki => facetForm_column_zero v i hi k hki),
      facetForm_on_unit,realSign_negOnePow_mul]
  · rw [if_neg hi]
    split_ifs with hf
    · have hz : facetForm n v (Pi.single i 1) = 0 := by
        by_contra hn
        apply hi
        intro j
        have h := linearMap_eq_coord_of_units (facetForm n v) i hf (v j)
        rw [facetForm_vertex] at h
        exact (mul_eq_zero.mp h.symm).resolve_right hn
      simp only [hz,Real.sign_zero]
    · rfl
end Sparse.Orientation
namespace Fundamental
open scoped BigOperators
open OrientedIncidence Oriented ChainHomotopy Sparse.Orientation
variable {V : Type*} [LinearOrder V] {n : ℕ}
public def chain (F : Finset (Set.powersetCard V (n+1))) (p : V → (Fin (n+1) → ℝ)) :
    Oriented.Degree V (n+1) :=
  ∑ s ∈ F, (Real.sign (Matrix.det (fun i => p (vertices s i))) : ℂ) • basis (n+1) s
lemma boundary_coefficient (F : Finset (Set.powersetCard V (n+1)))
    (p : V → (Fin (n+1) → ℝ)) (t : Set.powersetCard V n) :
    (basis n).repr (d n (chain F p)) t =
      ∑ u ∈ apexes F t, (Real.sign (facetForm n (fun i => p (vertices t i)) (p u)) : ℂ) := by
  rw [chain,boundary_sum_coefficient]
  rw [← sum_incidencePairs F t]
  apply Finset.sum_congr rfl
  intro a ha
  have ht := (Finset.mem_filter.mp ha).2
  rw [determinant_deletion_orientation]
  congr 2
  rw [facetForm_apply]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    simp only [Fin.cons_succ]
    have h := congrArg (fun e : Fin n ↪o V => e i) (vertices_eraseFace a.1 a.2)
    rw [ht] at h
    exact congrArg p h.symm
end Fundamental
end BassTrace
end
end OAI
end Mod_Incidence

section Mod_FacetGeometry
namespace OAI
noncomputable section
namespace BassTrace.Sparse
section
open Set Finset
open scoped Topology
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
lemma exists_weights_of_mem_affineSpan {s : Finset E} {v : E}
    (hv : v ∈ affineSpan ℝ (s : Set E)) :
    ∃ w : E → ℝ, ∑ x ∈ s, w x = 1 ∧ v = ∑ x ∈ s, w x • x := by
  classical
  have hv' : v ∈ affineSpan ℝ (Set.range (fun x : s => (x : E))) := by simpa using hv
  obtain ⟨w, hw, hvw⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hv'
  let w' : E → ℝ := fun x => if h : x ∈ s then w ⟨x, h⟩ else 0
  have hsum : ∑ x ∈ s, w' x = ∑ x : s, w x := by
    rw [← Finset.sum_attach]
    simp [w']
  refine ⟨w', hsum.trans hw, ?_⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at hvw
  rw [← Finset.sum_attach]
  simpa [w'] using hvw
lemma exists_small_positive_weights {I : Type*} (s : Finset I) (w : I → ℝ)
    {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ i ∈ s, 0 < δ * w i + (1-δ) * c := by
  have he : ∀ᶠ δ : ℝ in 𝓝 0, ∀ i ∈ s, 0 < δ * w i + (1-δ) * c := by
    apply (s.eventually_all).mpr
    intro i _
    have hcont : Continuous (fun δ : ℝ => δ * w i + (1-δ) * c) := by fun_prop
    exact hcont.continuousAt.eventually (eventually_gt_nhds (by simpa using hc))
  have he' := he.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hlt := (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  exact (hpos.and (hlt.and he')).exists
lemma sum_weights_mem_convexHull (s : Finset E) {w : E → ℝ}
    (hw : ∀ x ∈ s, 0 ≤ w x) (hsum : ∑ x ∈ s, w x = 1) :
    ∑ x ∈ s, w x • x ∈ convexHull ℝ (s : Set E) :=
  (convex_convexHull ℝ (s : Set E)).sum_mem hw hsum
    (fun _ hx => subset_convexHull ℝ (s : Set E) hx)
end
section
open Set Finset
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
lemma same_side_cone_overlap [DecidableEq E] {F : Finset E} (hF : F.Nonempty) {u v : E}
    (huF : u ∉ F) (hvspan : v ∈ affineSpan ℝ ((insert u F : Finset E) : Set E))
    (f : E →ₗ[ℝ] ℝ) (b : ℝ) (hFb : ∀ x ∈ F, f x = b)
    (hu : b < f u) (hv : b < f v) :
    ∃ p, p ∈ convexHull ℝ ((insert u F : Finset E) : Set E) ∧
      p ∈ convexHull ℝ ((insert v F : Finset E) : Set E) ∧ b < f p := by
  classical
  obtain ⟨w, hw, hvw⟩ := exists_weights_of_mem_affineSpan hvspan
  have hsum : w u + ∑ x ∈ F, w x = 1 := by simpa [Finset.sum_insert huF] using hw
  have hfv : f v = w u * f u + (∑ x ∈ F, w x) * b := by
    rw [hvw, map_sum, Finset.sum_insert huF]
    simp only [map_smul, smul_eq_mul]
    rw [Finset.sum_congr rfl (fun x hx => congrArg (w x * ·) (hFb x hx))]
    rw [Finset.sum_mul]
  have hwu : 0 < w u := by
    have he : f v - b = w u * (f u - b) := by linear_combination hfv + b * hsum
    have hm : 0 < w u * (f u - b) := he ▸ sub_pos.mpr hv
    exact (mul_pos_iff_of_pos_right (sub_pos.mpr hu)).mp hm
  let c : ℝ := (F.card : ℝ)⁻¹
  have hc : 0 < c := inv_pos.mpr (Nat.cast_pos.mpr hF.card_pos)
  have hcsum : ∑ _x ∈ F, c = 1 := by
    simp [c, ne_of_gt (Nat.cast_pos.mpr hF.card_pos : (0 : ℝ) < F.card)]
  let q : E := ∑ x ∈ F, c • x
  have hq : q ∈ convexHull ℝ (F : Set E) :=
    sum_weights_mem_convexHull F (fun _ _ => hc.le) hcsum
  have hfq : f q = b := by
    change f (∑ x ∈ F, c • x) = b
    simp only [map_sum, map_smul, smul_eq_mul]
    rw [Finset.sum_congr rfl (fun x hx => congrArg (c * ·) (hFb x hx)),
      ← Finset.sum_mul, hcsum, one_mul]
  obtain ⟨δ, hδ, hδ1, hδw⟩ := exists_small_positive_weights F w hc
  let r : E → ℝ := fun x => if x = u then 0 else c
  have hrF (x : E) (hx : x ∈ F) : r x = c := by
    simp [r, ne_of_mem_of_not_mem hx huF]
  have hru : r u = 0 := by simp [r]
  have hrsum : ∑ x ∈ insert u F, r x = 1 := by
    rw [Finset.sum_insert huF, hru, zero_add]
    rw [Finset.sum_congr rfl hrF]
    exact hcsum
  have hrq : ∑ x ∈ insert u F, r x • x = q := by
    rw [Finset.sum_insert huF, hru, zero_smul, zero_add]
    exact Finset.sum_congr rfl (fun x hx => by rw [hrF x hx])
  let z : E → ℝ := fun x => δ * w x + (1-δ) * r x
  have hz : ∀ x ∈ insert u F, 0 ≤ z x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp only [z, hru, mul_zero, add_zero]
      exact (mul_pos hδ hwu).le
    · simpa only [z, hrF x hx] using (hδw x hx).le
  have hzsum : ∑ x ∈ insert u F, z x = 1 := by
    simp only [z, Finset.sum_add_distrib, ← Finset.mul_sum, hw, hrsum]
    ring
  have hzp : ∑ x ∈ insert u F, z x • x = δ • v + (1-δ) • q := by
    simp only [z, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [← hvw, hrq]
  refine ⟨δ • v + (1-δ) • q, ?_, ?_, ?_⟩
  · rw [← hzp]
    exact sum_weights_mem_convexHull _ hz hzsum
  · apply (convex_convexHull ℝ ((insert v F : Finset E) : Set E))
      (subset_convexHull ℝ _ (Finset.mem_insert_self v F))
      ((convexHull_mono (show (F : Set E) ⊆ ((insert v F : Finset E) : Set E) from
        Finset.subset_insert _ _)) hq) hδ.le (sub_nonneg.mpr hδ1.le)
    ring
  · simp only [map_add, map_smul, smul_eq_mul, hfq]
    nlinarith [mul_pos hδ (sub_pos.mpr hv)]
end
section
open Set Finset
open scoped Classical
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
lemma apex_notMem_affineSpan {F : Finset E} {u : E} (hu : u ∉ F)
    (h : AffineIndependent ℝ ((↑) : ↥(insert u F) → E)) :
    u ∉ affineSpan ℝ (F : Set E) := by
  let i : ↥(insert u F) := ⟨u, Finset.mem_insert_self _ _⟩
  have hnot := h.notMem_affineSpan_sdiff i Set.univ
  have he : ((↑) : ↥(insert u F) → E) '' (Set.univ \ {i}) = (F : Set E) := by
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases Finset.mem_insert.mp j.property with hj' | hj'
      · exact False.elim (hj.2 (Set.mem_singleton_iff.mpr (Subtype.ext hj')))
      · exact hj'
    · intro hx
      refine ⟨⟨x, Finset.mem_insert_of_mem hx⟩, ⟨Set.mem_univ _, ?_⟩, rfl⟩
      intro hi
      have hxu : x = u := congrArg Subtype.val (Set.mem_singleton_iff.mp hi)
      exact hu (hxu ▸ hx)
  simpa only [he] using hnot
lemma exists_facet_form {F : Finset E} (hF : F.Nonempty) {u : E}
    (hu : u ∉ affineSpan ℝ (F : Set E)) :
    ∃ (f : E →ₗ[ℝ] ℝ) (b : ℝ), (∀ x ∈ F, f x = b) ∧ f u ≠ b := by
  obtain ⟨a, ha⟩ := hF
  have has : a ∈ affineSpan ℝ (F : Set E) := subset_affineSpan ℝ _ ha
  have hua : u - a ∉ (affineSpan ℝ (F : Set E)).direction := by
    simpa only [← AffineSubspace.vsub_right_mem_direction_iff_mem has u,
      vsub_eq_sub] using hu
  obtain ⟨f, hfu, hfker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hua inferInstance
  refine ⟨f, f a, ?_, ?_⟩
  · intro x hx
    have hxa : x - a ∈ (affineSpan ℝ (F : Set E)).direction :=
      (AffineSubspace.vsub_right_mem_direction_iff_mem has x).mpr
        (subset_affineSpan ℝ _ hx)
    have hz : f (x-a) = 0 := by
      have hm : f (x-a) ∈ (affineSpan ℝ (F : Set E)).direction.map f :=
        Submodule.mem_map.mpr ⟨x-a, hxa, rfl⟩
      rw [hfker, Submodule.mem_bot] at hm
      exact hm
    simpa only [map_sub, sub_eq_zero] using hz
  · simpa only [map_sub, sub_ne_zero] using hfu
lemma affineForm_eq_on_convexHull {F : Finset E} (f : E →ₗ[ℝ] ℝ) (b : ℝ)
    (h : ∀ x ∈ F, f x = b) {p : E} (hp : p ∈ convexHull ℝ (F : Set E)) : f p = b := by
  have he : (F : Set E).EqOn f.toAffineMap (AffineMap.const ℝ E b) := h
  exact AffineMap.eqOn_affineSpan he (convexHull_subset_affineSpan _ hp)
lemma eq_of_facet_same_side (K : Geometry.SimplicialComplex ℝ E)
    {F : Finset E} (hF : F.Nonempty) {u v : E} (huF : u ∉ F) (hvF : v ∉ F)
    (huK : insert u F ∈ K.faces) (hvK : insert v F ∈ K.faces)
    (hspan : v ∈ affineSpan ℝ ((insert u F : Finset E) : Set E))
    (f : E →ₗ[ℝ] ℝ) (b : ℝ) (hFb : ∀ x ∈ F, f x = b)
    (hu : b < f u) (hv : b < f v) : u = v := by
  by_contra huv
  obtain ⟨p, hpu, hpv, hp⟩ := same_side_cone_overlap hF huF hspan f b hFb hu hv
  have hinter : ((insert u F : Finset E) : Set E) ∩
      ((insert v F : Finset E) : Set E) = (F : Set E) := by
    ext x
    simp only [Finset.coe_insert, Set.mem_inter_iff, Set.mem_insert_iff]
    aesop
  have hpf := K.inter_subset_convexHull huK hvK ⟨hpu, hpv⟩
  rw [hinter] at hpf
  exact (ne_of_gt hp) (affineForm_eq_on_convexHull f b hFb hpf)
lemma facet_apex_card_le_two (K : Geometry.SimplicialComplex ℝ E)
    {F A : Finset E} (hF : F.Nonempty)
    (hAK : ∀ u ∈ A, insert u F ∈ K.faces) (hAF : ∀ u ∈ A, u ∉ F)
    (hcarrier : ∀ u ∈ A, ∀ v ∈ A,
      affineSpan ℝ ((insert u F : Finset E) : Set E) =
        affineSpan ℝ ((insert v F : Finset E) : Set E)) : A.card ≤ 2 := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  obtain ⟨f, b, hFb, hab⟩ := exists_facet_form hF
    (apex_notMem_affineSpan (hAF a ha) (K.indep (hAK a ha)))
  have hne (u : E) (hu : u ∈ A) : f u ≠ b := by
    intro hub
    have hon : ((insert u F : Finset E) : Set E).EqOn
        f.toAffineMap (AffineMap.const ℝ E b) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hub
      · exact hFb x hx
    have he := AffineMap.eqOn_affineSpan hon
    apply hab
    apply he
    rw [hcarrier u hu a ha]
    exact subset_affineSpan ℝ _ (Finset.mem_insert_self _ _)
  let side : A → Bool := fun u => decide (b < f u)
  have hinj : Function.Injective side := by
    intro u v huv
    apply Subtype.ext
    have hs : (b < f u) ↔ (b < f v) := by
      exact decide_eq_decide.mp huv
    have hspan : (v : E) ∈ affineSpan ℝ ((insert (u : E) F : Finset E) : Set E) := by
      rw [hcarrier u u.property v v.property]
      exact subset_affineSpan ℝ _ (Finset.mem_insert_self _ _)
    by_cases hu : b < f u
    · exact eq_of_facet_same_side K hF (hAF u u.property) (hAF v v.property)
        (hAK u u.property) (hAK v v.property) hspan f b hFb hu (hs.mp hu)
    · have hv : ¬ b < f v := fun hv => hu (hs.mpr hv)
      have hul : f u < b := lt_of_le_of_ne (le_of_not_gt hu) (hne u u.property)
      have hvl : f v < b := lt_of_le_of_ne (le_of_not_gt hv) (hne v v.property)
      exact eq_of_facet_same_side K hF (hAF u u.property) (hAF v v.property)
        (hAK u u.property) (hAK v v.property) hspan (-f) (-b)
        (fun x hx => congrArg Neg.neg (hFb x hx))
        (neg_lt_neg hul) (neg_lt_neg hvl)
  simpa using Fintype.card_le_of_injective side hinj
lemma affineSpan_eq_of_card_eq {s t : Finset E}
    (ht : AffineIndependent ℝ ((↑) : t → E))
    (hst : (t : Set E) ⊆ convexHull ℝ (s : Set E)) (hc : t.card = s.card) :
    affineSpan ℝ (t : Set E) = affineSpan ℝ (s : Set E) := by
  have hle : affineSpan ℝ (t : Set E) ≤ affineSpan ℝ (s : Set E) :=
    affineSpan_le.mpr (hst.trans (convexHull_subset_affineSpan _))
  by_contra hne
  have hlt := ht.card_lt_card_of_affineSpan_lt_affineSpan (lt_of_le_of_ne hle hne)
  omega
lemma facet_coface_card_le_two (K : Geometry.SimplicialComplex ℝ E)
    {F S : Finset E} {B : Finset (Finset E)} (hF : F.Nonempty)
    (hS : S.card = F.card + 1) (hB : ∀ t ∈ B, t ∈ K.faces)
    (hFB : ∀ t ∈ B, F ⊆ t ∧ t.card = F.card + 1)
    (hBS : ∀ t ∈ B, (t : Set E) ⊆ convexHull ℝ (S : Set E)) : B.card ≤ 2 := by
  have hex (t : B) : ∃ u ∉ F, insert u F = (t : Finset E) :=
    Finset.exists_eq_insert_iff.mpr ⟨(hFB t t.property).1, (hFB t t.property).2.symm⟩
  let apex : B → E := fun t => (hex t).choose
  have ha (t : B) : apex t ∉ F ∧ insert (apex t) F = (t : Finset E) :=
    (hex t).choose_spec
  let A : Finset E := Finset.univ.image apex
  have hAK : ∀ u ∈ A, insert u F ∈ K.faces := by
    intro u hu
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu
    rw [(ha t).2]
    exact hB t t.property
  have hAF : ∀ u ∈ A, u ∉ F := by
    intro u hu
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu
    exact (ha t).1
  have hsp (u : E) (hu : u ∈ A) :
      affineSpan ℝ ((insert u F : Finset E) : Set E) = affineSpan ℝ (S : Set E) := by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu
    rw [(ha t).2]
    exact affineSpan_eq_of_card_eq (K.indep (hB t t.property)) (hBS t t.property)
      ((hFB t t.property).2.trans hS.symm)
  have hA := facet_apex_card_le_two K hF hAK hAF
    (fun u hu v hv => (hsp u hu).trans (hsp v hv).symm)
  have hinj : Function.Injective apex := by
    intro t t' he
    apply Subtype.ext
    calc (t : Finset E) = insert (apex t) F := (ha t).2.symm
         _ = insert (apex t') F := by rw [he]
         _ = (t' : Finset E) := (ha t').2
  have hc : A.card = B.card := by simp [A, Finset.card_image_of_injective _ hinj]
  rwa [hc] at hA
end
section
open Set Finset
open scoped Topology Classical
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma positiveCombination_carrier {F T : Finset E}
    (hF : AffineIndependent ℝ ((↑) : F → E)) (hTF : T ⊆ F)
    (w : E → ℝ) (hw : ∀ x ∈ F, 0 < w x) (hws : ∑ x ∈ F, w x = 1)
    (hq : (∑ x ∈ F, w x • x) ∈ convexHull ℝ (T : Set E)) : F ⊆ T := by
  classical
  obtain ⟨a,_,has,hap⟩ := Finset.mem_convexHull'.mp hq
  let a' : E → ℝ := fun x => if x ∈ T then a x else 0
  have hs : ∑ x ∈ F, a' x = 1 := by
    calc
      _ = ∑ x ∈ T, a' x := (Finset.sum_subset hTF (fun x _ hx => by simp [a',hx])).symm
      _ = ∑ x ∈ T, a x := Finset.sum_congr rfl (fun x hx => by simp [a',hx])
      _ = 1 := has
  have hp : ∑ x ∈ F, a' x • x = ∑ x ∈ F, w x • x := by
    calc
      _ = ∑ x ∈ T, a' x • x :=
        (Finset.sum_subset hTF (fun x _ hx => by simp [a',hx])).symm
      _ = ∑ x ∈ T, a x • x := Finset.sum_congr rfl (fun x hx => by simp [a',hx])
      _ = _ := hap
  have he := hF.eq_of_sum_eq_sum_subtype (hs.trans hws.symm) hp
  intro x hx
  by_contra hxt
  have hzero : w x = 0 := by simpa [a',hxt] using (he x hx).symm
  exact (ne_of_gt (hw x hx)) hzero
lemma simplex_contains_positivePoint (K : Geometry.SimplicialComplex ℝ E)
    {F T : Finset E} (hF : F ∈ K.faces) (hT : T ∈ K.faces)
    (w : E → ℝ) (hw : ∀ x ∈ F, 0 < w x) (hws : ∑ x ∈ F, w x = 1)
    (hq : (∑ x ∈ F, w x • x) ∈ convexHull ℝ (T : Set E)) : F ⊆ T := by
  classical
  have hqF := sum_weights_mem_convexHull F (fun x hx => (hw x hx).le) hws
  have hqI := K.inter_subset_convexHull hF hT ⟨hqF,hq⟩
  have hs := positiveCombination_carrier (K.indep hF) Finset.inter_subset_left w hw hws
    (by simpa only [Finset.coe_inter] using hqI)
  exact hs.trans Finset.inter_subset_right
lemma eventually_coface_at_positivePoint (K : Geometry.SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {F : Finset E} (hF : F ∈ K.faces)
    (w : E → ℝ) (hw : ∀ x ∈ F, 0 < w x) (hws : ∑ x ∈ F, w x = 1) :
    ∀ᶠ q in 𝓝 (∑ x ∈ F, w x • x),
      ∀ T ∈ K.faces, q ∈ convexHull ℝ (T : Set E) → F ⊆ T := by
  classical
  apply (hK.eventually_all).mpr
  intro T hT
  by_cases hFT : F ⊆ T
  · exact Filter.Eventually.of_forall (fun _ _ => hFT)
  · have hnot : (∑ x ∈ F, w x • x) ∉ convexHull ℝ (T : Set E) := by
      intro hq
      exact hFT (simplex_contains_positivePoint K hF hT w hw hws hq)
    have hc : IsClosed (convexHull ℝ (T : Set E)) := (T.finite_toSet.isCompact_convexHull ℝ).isClosed
    have he : ∀ᶠ q in 𝓝 (∑ x ∈ F, w x • x), q ∉ convexHull ℝ (T : Set E) :=
      hc.isOpen_compl.mem_nhds hnot
    exact he.mono (fun _ hq hh => False.elim (hq hh))
end
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem exists_facet_coface_on_side (K : Geometry.SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (hconv : Convex ℝ K.space)
    {F : Finset E} (hF : F ∈ K.faces)
    (hdim : ∀ T ∈ K.faces, T.card ≤ F.card+1)
    (f : E →ₗ[ℝ] ℝ) (b : ℝ) (hFb : ∀ x ∈ F, f x = b)
    {v : E} (hv : v ∈ K.space) (hfv : b < f v) :
    ∃ u ∉ F, insert u F ∈ K.faces ∧ b < f u := by
  classical
  have hFn := K.nonempty_of_mem_faces hF
  let c : ℝ := (F.card : ℝ)⁻¹
  have hc : 0 < c := inv_pos.mpr (Nat.cast_pos.mpr hFn.card_pos)
  have hcs : ∑ _x ∈ F, c = 1 := by
    simp [c,ne_of_gt (Nat.cast_pos.mpr hFn.card_pos : (0:ℝ) < F.card)]
  let q : E := ∑ x ∈ F, c • x
  have hqF : q ∈ convexHull ℝ (F : Set E) :=
    sum_weights_mem_convexHull F (fun _ _ => hc.le) hcs
  have hfq : f q = b := affineForm_eq_on_convexHull f b hFb hqF
  have hev := eventually_coface_at_positivePoint K hK hF (fun _ => c) (fun _ _ => hc) hcs
  have hcont : Continuous (fun δ : ℝ => δ • v + (1-δ) • q) := by fun_prop
  have hlim : Filter.Tendsto (fun δ : ℝ => δ • v + (1-δ) • q) (𝓝 0) (𝓝 q) := by
    simpa using hcont.continuousAt.tendsto (x := 0)
  have he := (hlim.eventually hev).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have hlt := (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hδ1,hδK⟩ := (hpos.and (hlt.and he)).exists
  have hδq : δ • v + (1-δ) • q ∈ K.space :=
    hconv hv (K.convexHull_subset_space hF hqF) hδ.le (sub_nonneg.mpr hδ1.le) (by ring)
  have hfδ : b < f (δ • v + (1-δ) • q) := by
    simp only [map_add,map_smul,smul_eq_mul,hfq]
    nlinarith [mul_pos hδ (sub_pos.mpr hfv)]
  obtain ⟨T,hT,hδT⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hδq
  have hFT := hδK T hT hδT
  have hne : F ≠ T := by
    intro heq
    subst T
    have heq := affineForm_eq_on_convexHull f b hFb hδT
    exact (ne_of_gt hfδ) heq
  have hcT : F.card+1 = T.card := by
    have hltc := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hFT,hne⟩)
    have hh := hdim T hT
    omega
  obtain ⟨u,hu,rfl⟩ := Finset.exists_eq_insert_iff.mpr ⟨hFT,hcT⟩
  refine ⟨u,hu,hT,?_⟩
  by_contra hfu
  have hleft : convexHull ℝ ((insert u F : Finset E) : Set E) ⊆ {x | f x ≤ b} := by
    apply convexHull_min _ (convex_halfSpace_le f.isLinear b)
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact le_of_not_gt hfu
    · exact (hFb x hx).le
  exact (not_le_of_gt hfδ) (hleft hδT)
end
section
open Set Finset
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
lemma convexHull_inter_supporting (S : Set E) (f : E →ₗ[ℝ] ℝ) (b : ℝ)
    (hS : ∀ x ∈ S, f x ≤ b) :
    convexHull ℝ S ∩ {x | f x = b} = convexHull ℝ (S ∩ {x | f x = b}) := by
  let T := convexHull ℝ (S ∩ {x | f x = b})
  let C := {x : E | f x ≤ b ∧ (f x = b → x ∈ T)}
  have hSC : S ⊆ C := by
    intro x hx
    exact ⟨hS x hx, fun he => subset_convexHull ℝ _ ⟨hx, he⟩⟩
  have hC : Convex ℝ C := by
    intro x hx y hy u v hu hv huv
    change f (u • x + v • y) ≤ b ∧ (f (u • x + v • y) = b → _)
    simp only [map_add, map_smul, smul_eq_mul]
    have hew : u*b + v*b = b := by rw [← add_mul, huv, one_mul]
    have hux : 0 ≤ u*(b-f x) := mul_nonneg hu (sub_nonneg.mpr hx.1)
    have hvy : 0 ≤ v*(b-f y) := mul_nonneg hv (sub_nonneg.mpr hy.1)
    refine ⟨?_, ?_⟩
    · nlinarith only [hew, hux, hvy]
    · intro he
      by_cases hu0 : u = 0
      · have hv1 : v = 1 := by linarith
        have hyb : f y = b := by simpa [hu0, hv1] using he
        simpa [hu0, hv1] using hy.2 hyb
      by_cases hv0 : v = 0
      · have hu1 : u = 1 := by linarith
        have hxb : f x = b := by simpa [hv0, hu1] using he
        simpa [hv0, hu1] using hx.2 hxb
      have hux0 : u*(b-f x) = 0 := by nlinarith only [he, hew, hux, hvy]
      have hvy0 : v*(b-f y) = 0 := by nlinarith only [he, hew, hux, hvy]
      have hxb : f x = b := (sub_eq_zero.mp ((mul_eq_zero.mp hux0).resolve_left hu0)).symm
      have hyb : f y = b := (sub_eq_zero.mp ((mul_eq_zero.mp hvy0).resolve_left hv0)).symm
      exact (convex_convexHull ℝ _) (hx.2 hxb) (hy.2 hyb) hu hv huv
  apply subset_antisymm
  · intro x hx
    exact (convexHull_min hSC hC hx.1).2 hx.2
  · intro x hx
    refine ⟨convexHull_mono Set.inter_subset_left hx, ?_⟩
    have he : (S ∩ {x | f x = b}).EqOn f.toAffineMap (AffineMap.const ℝ E b) := fun _ hy => hy.2
    exact AffineMap.eqOn_affineSpan he (convexHull_subset_affineSpan _ hx)
end
open Set Finset
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma full_face_affineSpan (K : Geometry.SimplicialComplex ℝ E) {S T : Finset E}
    (hspace : K.space ⊆ convexHull ℝ (S : Set E)) (hT : T ∈ K.faces)
    (hc : T.card = S.card) : affineSpan ℝ (T : Set E) = affineSpan ℝ (S : Set E) :=
  affineSpan_eq_of_card_eq (K.indep hT) ((subset_convexHull ℝ _).trans
    ((K.convexHull_subset_space hT).trans hspace)) hc
public def facetApexes (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (F : Finset E) : Finset E :=
  (hK.toFinset.biUnion id).filter (fun u => u ∉ F ∧ insert u F ∈ K.faces)
@[simp] lemma mem_facetApexes (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (F : Finset E) (u : E) : u ∈ facetApexes K hK F ↔ u ∉ F ∧ insert u F ∈ K.faces := by
  simp only [facetApexes,Finset.mem_filter,Finset.mem_biUnion,Set.Finite.mem_toFinset,id_eq]
  exact ⟨fun h => h.2,fun h => ⟨⟨insert u F,h.2,Finset.mem_insert_self _ _⟩,h⟩⟩
lemma parent_card_bound (K : Geometry.SimplicialComplex ℝ E) {S : Finset E}
    (hspace : K.space ⊆ convexHull ℝ (S : Set E)) :
    ∀ T ∈ K.faces, T.card ≤ S.card := by
  intro T hT
  exact (K.indep hT).card_le_card_of_subset_affineSpan ((subset_convexHull ℝ _).trans
    ((K.convexHull_subset_space hT).trans (hspace.trans (convexHull_subset_affineSpan _))))
lemma facet_positive_apex_card (K : Geometry.SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {S F : Finset E}
    (hspace : K.space = convexHull ℝ (S : Set E)) (hF : F ∈ K.faces)
    (hc : F.card+1 = S.card) (f : E →ₗ[ℝ] ℝ) (b : ℝ)
    (hFb : ∀ x ∈ F, f x = b) :
    ((facetApexes K hK F).filter (fun u => b < f u)).card =
      if ∃ v ∈ S, b < f v then 1 else 0 := by
  let A := (facetApexes K hK F).filter (fun u => b < f u)
  have hAc : A.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    obtain ⟨huA,hu⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvA,hv⟩ := Finset.mem_filter.mp hv
    obtain ⟨huF,huK⟩ := (mem_facetApexes K hK F u).mp huA
    obtain ⟨hvF,hvK⟩ := (mem_facetApexes K hK F v).mp hvA
    apply eq_of_facet_same_side K (K.nonempty_of_mem_faces hF) huF hvF huK hvK _ f b hFb hu hv
    rw [full_face_affineSpan K hspace.subset huK (by simp [Finset.card_insert_of_notMem huF,hc])]
    exact convexHull_subset_affineSpan _ (hspace ▸ K.convexHull_subset_space hvK
      (subset_convexHull ℝ _ (Finset.mem_insert_self _ _)))
  have hAn : A.Nonempty ↔ ∃ v ∈ S, b < f v := by
    constructor
    · rintro ⟨u,hu⟩
      obtain ⟨huA,hu⟩ := Finset.mem_filter.mp hu
      have huK := ((mem_facetApexes K hK F u).mp huA).2
      by_contra hn
      push Not at hn
      have hh : convexHull ℝ (S : Set E) ⊆ {x | f x ≤ b} :=
        convexHull_min hn (convex_halfSpace_le f.isLinear b)
      exact (not_le_of_gt hu) (hh (hspace ▸ K.convexHull_subset_space huK
        (subset_convexHull ℝ _ (Finset.mem_insert_self _ _))))
    · rintro ⟨v,hv,hfv⟩
      obtain ⟨u,hu,huK,hfu⟩ := exists_facet_coface_on_side K hK
        (hspace.symm ▸ convex_convexHull ℝ (S : Set E)) hF
        (fun T hT => hc ▸ parent_card_bound K hspace.subset T hT) f b hFb
        (hspace.symm ▸ subset_convexHull ℝ (S : Set E) hv) hfv
      exact ⟨u,Finset.mem_filter.mpr ⟨(mem_facetApexes K hK F u).mpr ⟨hu,huK⟩,hfu⟩⟩
  change A.card = _
  split_ifs with h
  · have := (hAn.mpr h).card_pos
    omega
  · have := not_congr hAn |>.mpr h
    simp only [Finset.not_nonempty_iff_eq_empty.mp this,Finset.card_empty]
end BassTrace.Sparse
end
end OAI
end Mod_FacetGeometry

section Mod_FundamentalChains
namespace OAI
noncomputable section
namespace BassTrace
namespace Sparse
open Set Finset
open scoped Classical
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma sum_real_sign {A : Finset E} (f : E → ℝ) :
    ∑ u ∈ A, Real.sign (f u) =
      ((A.filter (fun u => 0 < f u)).card : ℝ) - ((A.filter (fun u => f u < 0)).card : ℝ) := by
  have he (u : E) : Real.sign (f u) =
      (if 0 < f u then (1 : ℝ) else 0) - (if f u < 0 then 1 else 0) := by
    rcases lt_trichotomy (f u) 0 with h | h | h
    · simp [Real.sign_of_neg h,h,not_lt_of_ge h.le]
    · simp [h]
    · simp [Real.sign_of_pos h,h,not_lt_of_ge h.le]
  simp_rw [he]
  rw [Finset.sum_sub_distrib,Finset.sum_boole,Finset.sum_boole]
lemma signed_facet_incidence (K : Geometry.SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {S F : Finset E}
    (hspace : K.space = convexHull ℝ (S : Set E)) (hF : F ∈ K.faces)
    (hc : F.card+1 = S.card) (f : E →ₗ[ℝ] ℝ) (b : ℝ)
    (hFb : ∀ x ∈ F, f x = b) :
    ∑ u ∈ facetApexes K hK F, Real.sign (f u-b) =
      (if ∃ v ∈ S, b < f v then (1:ℝ) else 0) -
      (if ∃ v ∈ S, f v < b then (1:ℝ) else 0) := by
  rw [sum_real_sign]
  simp only [sub_pos,sub_neg]
  rw [facet_positive_apex_card K hK hspace hF hc f b hFb]
  have hn := facet_positive_apex_card K hK hspace hF hc (-f) (-b)
    (fun x hx => by simp [hFb x hx])
  simp only [LinearMap.neg_apply,neg_lt_neg_iff] at hn
  rw [hn]
  split_ifs <;> norm_num
lemma one_sided_parent_unique {S F : Finset E}
    (hF : AffineIndependent ℝ ((↑) : F → E)) (hc : F.card+1 = S.card)
    (hFS : (F : Set E) ⊆ convexHull ℝ (S : Set E))
    (f : E →ₗ[ℝ] ℝ) (b : ℝ) (hFb : ∀ x ∈ F, f x = b)
    (hSb : ∀ x ∈ S, f x ≤ b) (hne : ∃ x ∈ S, f x ≠ b) :
    ∃! v, v ∈ S ∧ f v ≠ b := by
  let T := S.filter (fun x => f x = b)
  have hFT : (F : Set E) ⊆ convexHull ℝ (T : Set E) := by
    intro x hx
    have hh : x ∈ convexHull ℝ (S : Set E) ∩ {x | f x = b} := ⟨hFS hx,hFb x hx⟩
    rw [convexHull_inter_supporting (S : Set E) f b hSb] at hh
    have heq : (S : Set E) ∩ {x | f x = b} = (T : Set E) := by
      ext y
      simp only [T,Set.mem_inter_iff,Set.mem_ofPred,Finset.mem_coe,Finset.mem_filter]
    rw [heq] at hh
    exact hh
  have hcard := hF.card_le_card_of_subset_affineSpan (hFT.trans (convexHull_subset_affineSpan _))
  have hcount := Finset.card_filter_add_card_filter_not (s := S) (fun x => f x = b)
  have hnot : (S.filter (fun x => f x ≠ b)).Nonempty := by
    obtain ⟨x,hx,hnx⟩ := hne
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,hnx⟩⟩
  have hone : (S.filter (fun x => f x ≠ b)).card = 1 := by
    have := hnot.card_pos
    change T.card + (S.filter (fun x => f x ≠ b)).card = S.card at hcount
    omega
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hone
  refine ⟨v,?_,?_⟩
  · have : v ∈ S.filter (fun x => f x ≠ b) := hv ▸ Finset.mem_singleton_self v
    exact Finset.mem_filter.mp this
  · intro w hw
    have : w ∈ S.filter (fun x => f x ≠ b) := Finset.mem_filter.mpr hw
    rw [hv,Finset.mem_singleton] at this
    exact this
end
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma parent_boundary_sign_sum {S F : Finset E}
    (hF : AffineIndependent ℝ ((↑) : F → E)) (hc : F.card+1 = S.card)
    (hFS : (F : Set E) ⊆ convexHull ℝ (S : Set E))
    (f : E →ₗ[ℝ] ℝ) (b : ℝ) (hFb : ∀ x ∈ F, f x = b) :
    ∑ v ∈ S, (if ∀ w ∈ S, w ≠ v → f w = b then Real.sign (f v-b) else 0) =
      (if ∃ v ∈ S, b < f v then (1:ℝ) else 0) -
      (if ∃ v ∈ S, f v < b then (1:ℝ) else 0) := by
  by_cases hp : ∃ v ∈ S, b < f v
  · obtain ⟨p,hpS,hpv⟩ := hp
    by_cases hn : ∃ v ∈ S, f v < b
    · obtain ⟨q,hqS,hqv⟩ := hn
      have hpq : p ≠ q := by intro h; subst q; linarith
      have hz (v : E) (_ : v ∈ S) :
          (if ∀ w ∈ S, w ≠ v → f w = b then Real.sign (f v-b) else 0) = 0 := by
        have hh : ¬ ∀ w ∈ S, w ≠ v → f w = b := by
          intro hh
          by_cases hv : p = v
          · have := hh q hqS (by simpa [← hv] using hpq.symm)
            linarith
          · have := hh p hpS hv
            linarith
        simp only [hh,ite_false]
      rw [Finset.sum_eq_zero hz]
      simp only [show ∃ v ∈ S, b < f v from ⟨p,hpS,hpv⟩,
        show ∃ v ∈ S, f v < b from ⟨q,hqS,hqv⟩,ite_true,sub_self]
    · have hs : ∀ w ∈ S, b ≤ f w := by
        intro w hw
        exact le_of_not_gt (fun hh => hn ⟨w,hw,hh⟩)
      obtain ⟨v,⟨hv,hvn⟩,huniq⟩ := one_sided_parent_unique hF hc hFS (-f) (-b)
        (fun x hx => by simp [hFb x hx])
        (fun x hx => by simpa only [LinearMap.neg_apply,neg_le_neg_iff] using hs x hx)
        ⟨p,hpS,by intro he; have hh : -f p = -b := he; linarith⟩
      have hvp : b < f v := by
        have hvne : f v ≠ b := by intro he; apply hvn; simp only [LinearMap.neg_apply,he]
        exact lt_of_le_of_ne (hs v hv) hvne.symm
      have hzero (w : E) (hw : w ∈ S) (hwv : w ≠ v) : f w = b := by
        by_contra hh
        exact hwv (huniq w ⟨hw,by intro he; have he : -f w = -b := he; exact hh (by linarith)⟩)
      rw [Finset.sum_eq_single v]
      · rw [if_pos hzero]
        simp only [ite_true,Real.sign_of_pos (sub_pos.mpr hvp),
          show ∃ v ∈ S, b < f v from ⟨p,hpS,hpv⟩,hn,ite_false,sub_zero]
      · intro w hw hwv
        simp only [hzero w hw hwv,sub_self,Real.sign_zero,ite_self]
      · exact fun hh => (hh hv).elim
  · by_cases hn : ∃ v ∈ S, f v < b
    · obtain ⟨q,hqS,hqv⟩ := hn
      have hs : ∀ w ∈ S, f w ≤ b := by
        intro w hw
        exact le_of_not_gt (fun hh => hp ⟨w,hw,hh⟩)
      obtain ⟨v,⟨hv,hvn⟩,huniq⟩ := one_sided_parent_unique hF hc hFS f b hFb hs
        ⟨q,hqS,ne_of_lt hqv⟩
      have hvn : f v < b := lt_of_le_of_ne (hs v hv) hvn
      have hzero (w : E) (hw : w ∈ S) (hwv : w ≠ v) : f w = b := by
        by_contra hh
        exact hwv (huniq w ⟨hw,hh⟩)
      rw [Finset.sum_eq_single v]
      · rw [if_pos hzero]
        simp only [ite_true,Real.sign_of_neg (sub_neg.mpr hvn),hp,
          show ∃ v ∈ S, f v < b from ⟨q,hqS,hqv⟩,ite_false,zero_sub]
      · intro w hw hwv
        simp only [hzero w hw hwv,sub_self,Real.sign_zero,ite_self]
      · exact fun hh => (hh hv).elim
    · have hs (w : E) (hw : w ∈ S) : f w = b :=
        le_antisymm (le_of_not_gt (fun hh => hp ⟨w,hw,hh⟩))
          (le_of_not_gt (fun hh => hn ⟨w,hw,hh⟩))
      rw [Finset.sum_eq_zero (fun w hw => by
        simp only [hs w hw,sub_self,Real.sign_zero,ite_self])]
      simp only [hp,hn,ite_false,sub_self]
lemma signed_facet_boundary (K : Geometry.SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {S F : Finset E}
    (hspace : K.space = convexHull ℝ (S : Set E)) (hF : F ∈ K.faces)
    (hc : F.card+1 = S.card) (f : E →ₗ[ℝ] ℝ) (b : ℝ)
    (hFb : ∀ x ∈ F, f x = b) :
    ∑ u ∈ facetApexes K hK F, Real.sign (f u-b) =
      ∑ v ∈ S, (if ∀ w ∈ S, w ≠ v → f w = b then Real.sign (f v-b) else 0) := by
  rw [signed_facet_incidence K hK hspace hF hc f b hFb]
  symm
  exact parent_boundary_sign_sum (K.indep hF) hc
    (fun x hx => hspace ▸ K.convexHull_subset_space hF (subset_convexHull ℝ _ hx)) f b hFb
end Sparse
namespace Fundamental
section
open scoped BigOperators
open OrientedIncidence Oriented ChainHomotopy Sparse.Orientation
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
public def faces (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite) (k : ℕ) :
    Finset (Set.powersetCard E k) := by
  classical
  exact hK.toFinset.subtype fun s : Finset E => s ∈ Set.powersetCard E k
omit [LinearOrder E] in
@[simp] lemma mem_faces (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (k : ℕ) (s : Set.powersetCard E k) : s ∈ faces K hK k ↔ s.val ∈ K.faces := by
  classical
  simp only [faces,Finset.mem_subtype,Set.Finite.mem_toFinset]
lemma apexes_faces (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {n : ℕ} (t : Set.powersetCard E n) :
    apexes (faces K hK (n+1)) t = Sparse.facetApexes K hK t.val := by
  classical
  ext u
  rw [mem_apexes,Sparse.mem_facetApexes]
  constructor
  · rintro ⟨hu,s,hs,he⟩
    refine ⟨hu,?_⟩
    convert (mem_faces K hK _ s).mp hs using 1
    ext x
    simp [he]
  · rintro ⟨hu,hs⟩
    refine ⟨hu,⟨insert u t.val,?_⟩,?_,rfl⟩
    · simp [Finset.card_insert_of_notMem hu]
    · apply (mem_faces K hK _ _).mpr
      convert hs using 1
      ext x
      simp
theorem geometric_boundary_coefficient (K : Geometry.SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {n : ℕ} {S : Finset E}
    (hspace : K.space = convexHull ℝ (S : Set E)) (hc : S.card = n+1)
    (p : E →ₗ[ℝ] (Fin (n+1) → ℝ)) (t : Set.powersetCard E n) (ht : t.val ∈ K.faces) :
    (basis n).repr (d n (chain (faces K hK (n+1)) p)) t =
      ∑ v ∈ S, (if ∀ w ∈ S, w ≠ v → facetForm n (fun i => p (vertices t i)) (p w) = 0
        then (Real.sign (facetForm n (fun i => p (vertices t i)) (p v)) : ℂ) else 0) := by
  rw [boundary_coefficient,apexes_faces]
  let f : E →ₗ[ℝ] ℝ := (facetForm n (fun i => p (vertices t i))).comp p
  have hf (x : E) (hx : x ∈ t.val) : f x = 0 := by
    obtain ⟨i,rfl⟩ := (show x ∈ Set.range (vertices t) from (vertices_range t).symm ▸ hx)
    exact facetForm_vertex n (fun i => p (vertices t i)) i
  have hh := Sparse.signed_facet_boundary K hK hspace ht (by rw [t.property,hc]) f 0 hf
  have hh := congrArg (fun r : ℝ => (r : ℂ)) hh
  simpa only [Complex.ofReal_sum,Complex.ofReal_sub,Complex.ofReal_zero,sub_zero,
    f,LinearMap.comp_apply,apply_ite,Complex.ofReal_zero] using hh
end
section
variable {V : Type*} [LinearOrder V]
lemma sum_vertices {n : ℕ} (s : Set.powersetCard V n)
    {A : Type*} [AddCommMonoid A] (f : V → A) :
    (∑ x ∈ s.val, f x) = ∑ i : Fin n, f (vertices s i) := by
  have hs : Finset.univ.image (vertices s) = s.val := by
    apply Finset.coe_injective
    simpa only [Finset.coe_image,Finset.coe_univ,Set.image_univ] using vertices_range s
  rw [← hs,Finset.sum_image (vertices s).injective.injOn]
lemma chain_coefficient {n : ℕ} (F : Finset (Set.powersetCard V (n+1)))
    (p : V → (Fin (n+1) → ℝ)) (t : Set.powersetCard V (n+1)) :
    (basis (n+1)).repr (chain F p) t =
      if t ∈ F then (Real.sign (Matrix.det (fun j => p (vertices t j))) : ℂ) else 0 := by
  simp only [chain,map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,
    Module.Basis.repr_self,Finsupp.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq']
end
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
lemma boundary_coefficient_nonface (K : Geometry.SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {n : ℕ} (p : E → (Fin (n+2) → ℝ))
    (t : Set.powersetCard E (n+1)) (ht : t.val ∉ K.faces) :
    (basis (n+1)).repr (d (n+1) (chain (faces K hK (n+2)) p)) t = 0 := by
  classical
  rw [boundary_coefficient]
  have hem : apexes (faces K hK (n+2)) t = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨_,s,hs,he⟩ := (mem_apexes _ t u).mp hu
    apply ht
    apply K.down_closed ((mem_faces K hK _ s).mp hs)
    · intro x hx
      rw [he]
      exact Finset.mem_insert_of_mem hx
    · exact Finset.card_pos.mp (by rw [t.property]; omega)
  rw [hem,Finset.sum_empty]
public def faceChain (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {n : ℕ} (p : E → (Fin (n+2) → ℝ)) (i : Fin (n+2)) : Degree E (n+1) := by
  classical
  exact chain ((faces K hK (n+1)).filter fun t => ∀ x ∈ t.val, p x i = 0)
    (fun x j => p x (i.succAbove j))
open scoped Classical
lemma faceChain_coefficient (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {n : ℕ} (p : E → (Fin (n+2) → ℝ)) (i : Fin (n+2)) (t : Set.powersetCard E (n+1)) :
    (basis (n+1)).repr (faceChain K hK p i) t =
      if t.val ∈ K.faces ∧ ∀ j, p (vertices t j) i = 0 then
        (Real.sign (Matrix.det (fun j k => p (vertices t j) (i.succAbove k))) : ℂ) else 0 := by
  classical
  rw [faceChain,chain_coefficient]
  congr 1
  rw [Finset.mem_filter,mem_faces]
  congr 1
  apply propext
  constructor
  · exact fun h j => h _ (vertices_mem t j)
  · intro h x hx
    obtain ⟨j,rfl⟩ := (show x ∈ Set.range (vertices t) from (vertices_range t).symm ▸ hx)
    exact h j
end
open scoped BigOperators Classical
open OrientedIncidence Oriented ChainHomotopy Sparse.Orientation
section
variable {V : Type*} [LinearOrder V]
lemma forall_vertices_except {k : ℕ} (s : Set.powersetCard V k) (i : Fin k) (P : V → Prop) :
    (∀ x ∈ s.val, x ≠ vertices s i → P x) ↔ ∀ j, j ≠ i → P (vertices s j) := by
  constructor
  · intro h j hji
    exact h _ (vertices_mem s j) (fun he => hji ((vertices s).injective he))
  · intro h x hx hxi
    obtain ⟨j,rfl⟩ := (show x ∈ Set.range (vertices s) from (vertices_range s).symm ▸ hx)
    exact h j (fun he => hxi (congrArg (vertices s) he))
end
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
theorem boundary_chain (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {n : ℕ} (S : Set.powersetCard E (n+2))
    (hspace : K.space = convexHull ℝ (S.val : Set E))
    (p : E →ₗ[ℝ] (Fin (n+2) → ℝ))
    (hp : ∀ i, p (vertices S i) = Pi.single i 1) :
    d (n+1) (chain (faces K hK (n+2)) p) =
      ∑ i : Fin (n+2), (-1 : ℂ)^i.val • faceChain K hK p i := by
  apply (basis (n+1)).repr.injective
  apply Finsupp.ext
  intro t
  simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,
    faceChain_coefficient]
  by_cases ht : t.val ∈ K.faces
  · rw [geometric_boundary_coefficient K hK hspace S.property p t ht,sum_vertices S]
    simp only [ht,true_and]
    apply Finset.sum_congr rfl
    intro i _
    simp only [forall_vertices_except, hp]
    have hh := congrArg (fun r : ℝ => (r : ℂ))
      (facet_boundary_term (fun j => p (vertices t j)) i)
    simpa only [apply_ite,Complex.ofReal_zero,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_neg,Complex.ofReal_one,mul_ite,mul_zero] using hh
  · rw [boundary_coefficient_nonface K hK p t ht]
    simp only [ht,false_and,ite_false,mul_zero,Finset.sum_const_zero]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma sum_enumeration {k : ℕ} (S : Finset E) (v : Fin k ↪ E)
    (hv : Set.range v = S) {A : Type*} [AddCommMonoid A] (f : E → A) :
    (∑ x ∈ S, f x) = ∑ i : Fin k, f (v i) := by
  have he : Finset.univ.image v = S := by
    apply Finset.coe_injective
    simpa only [Finset.coe_image,Finset.coe_univ,Set.image_univ] using hv
  rw [← he,Finset.sum_image v.injective.injOn]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E] in
lemma forall_enumeration_except {k : ℕ} (S : Finset E) (v : Fin k ↪ E)
    (hv : Set.range v = S) (i : Fin k) (P : E → Prop) :
    (∀ x ∈ S, x ≠ v i → P x) ↔ ∀ j, j ≠ i → P (v j) := by
  constructor
  · intro h j hji
    exact h _ (show v j ∈ (S : Set E) from hv ▸ Set.mem_range_self j) (fun he => hji (v.injective he))
  · intro h x hx hxi
    obtain ⟨j,rfl⟩ := (show x ∈ Set.range v from hv.symm ▸ hx)
    exact h j (fun he => hxi (congrArg v he))
theorem boundary_chain_chart (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {n : ℕ} (S : Finset E) (v : Fin (n+2) ↪ E) (hv : Set.range v = S)
    (hspace : K.space = convexHull ℝ (S : Set E))
    (p : E →ₗ[ℝ] (Fin (n+2) → ℝ))
    (hp : ∀ i, p (v i) = Pi.single i 1) :
    d (n+1) (chain (faces K hK (n+2)) p) =
      ∑ i : Fin (n+2), (-1 : ℂ)^i.val • faceChain K hK p i := by
  have hcard : S.card = n+2 := by
    have he : Finset.univ.image v = S := by
      apply Finset.coe_injective
      simpa only [Finset.coe_image,Finset.coe_univ,Set.image_univ] using hv
    rw [← he]
    simpa using Finset.card_image_of_injective Finset.univ v.injective
  apply (basis (n+1)).repr.injective
  apply Finsupp.ext
  intro t
  simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,
    faceChain_coefficient]
  by_cases ht : t.val ∈ K.faces
  · rw [geometric_boundary_coefficient K hK hspace hcard p t ht,sum_enumeration S v hv]
    simp only [ht,true_and]
    apply Finset.sum_congr rfl
    intro i _
    simp only [forall_enumeration_except S v hv, hp]
    have hh := congrArg (fun r : ℝ => (r : ℂ))
      (facet_boundary_term (fun j => p (vertices t j)) i)
    simpa only [apply_ite,Complex.ofReal_zero,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_neg,Complex.ofReal_one,mul_ite,mul_zero] using hh
  · rw [boundary_coefficient_nonface K hK p t ht]
    simp only [ht,false_and,ite_false,mul_zero,Finset.sum_const_zero]
end
section
variable {V : Type*}
public def term (n : ℕ) (p : V → (Fin n → ℝ)) (v : Fin n → V) : Degree V n :=
  (Real.sign (Matrix.det (fun j => p (v j))) : ℂ) • wedge n v
lemma term_perm (n : ℕ) (p : V → (Fin n → ℝ)) (v : Fin n → V)
    (σ : Equiv.Perm (Fin n)) : term n p (v ∘ σ) = term n p v := by
  unfold term
  have hdet : Matrix.det (fun j => p (v (σ j))) =
      (Equiv.Perm.sign σ : ℝ) * Matrix.det (fun j => p (v j)) := by
    have hh := Matrix.detRowAlternating.map_perm (fun j => p (v j)) σ
    change Matrix.det (fun j => p (v (σ j))) =
      (Equiv.Perm.sign σ) • Matrix.det (fun j => p (v j)) at hh
    simpa only [Units.smul_def,zsmul_eq_mul] using hh
  rw [wedge_perm]
  change (Real.sign (Matrix.det (fun j => p (v (σ j)))) : ℂ) •
    ((Equiv.Perm.sign σ) • wedge n v) = _
  rw [hdet]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he
  · simp [he]
  · simp only [he,Int.cast_neg,Int.cast_one,Units.val_neg,Units.val_one,neg_one_mul,
      Real.sign_neg,Complex.ofReal_neg,neg_smul_neg,Units.neg_smul,one_smul]
end
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
lemma parent_face_chart {n : ℕ} (v : Fin (n+1) → E)
    (p : E →ₗ[ℝ] (Fin (n+1) → ℝ)) (hp : ∀ j, p (v j) = Pi.single j 1)
    (i : Fin (n+1)) :
    convexHull ℝ (Set.range v) ∩ {x | p x i = 0} =
      convexHull ℝ (Set.range (fun j => v (i.succAbove j))) := by
  have hs : Set.range v ∩ {x | p x i = 0} =
      Set.range (fun j => v (i.succAbove j)) := by
    ext x
    constructor
    · rintro ⟨⟨j,rfl⟩,hj⟩
      have hji : j ≠ i := by
        intro he
        subst j
        change p (v i) i = 0 at hj
        simp only [hp,Pi.single_eq_same,one_ne_zero] at hj
      obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hji
      exact ⟨k,congrArg v hk⟩
    · rintro ⟨j,rfl⟩
      exact ⟨⟨i.succAbove j,rfl⟩,by simp [hp]⟩
  have hh := Sparse.convexHull_inter_supporting (Set.range v)
    (-((LinearMap.proj i).comp p)) 0 (by
      rintro _ ⟨j,rfl⟩
      change -(p (v j) i) ≤ 0
      simp only [hp,Pi.single_apply]
      split_ifs <;> norm_num)
  simp only [LinearMap.neg_apply,LinearMap.comp_apply,LinearMap.proj_apply,neg_eq_zero] at hh
  exact hh.trans (congrArg (convexHull ℝ) hs)
end Fundamental
end BassTrace
end
end OAI
end Mod_FundamentalChains

section Mod_ChainMaps
namespace OAI
noncomputable section
namespace BassTrace
namespace ChainHomotopy
open scoped BigOperators
open Oriented
variable {Y Z W : Type*}
public def vertexMap (f : Y → Z) : (Y →₀ ℂ) →ₗ[ℂ] (Z →₀ ℂ) := Finsupp.lmapDomain ℂ ℂ f
public def relabel (n : ℕ) (f : Y → Z) : Degree Y n →ₗ[ℂ] Degree Z n :=
  exteriorPower.map n (vertexMap f)
@[simp] lemma vertexMap_single (f : Y → Z) (y : Y) (a : ℂ) :
    vertexMap f (Finsupp.single y a) = Finsupp.single (f y) a :=
  Finsupp.mapDomain_single
@[simp] lemma relabel_wedge (n : ℕ) (f : Y → Z) (v : Fin n → Y) :
    relabel n f (wedge n v) = wedge n (f ∘ v) := by
  simp only [relabel, wedge, exteriorPower.map_apply_ιMulti, Function.comp_def,
    vertexMap_single]
end ChainHomotopy
namespace Fundamental
open scoped BigOperators Classical
open OrientedIncidence Oriented ChainHomotopy Sparse.Orientation
variable {V W : Type*} [LinearOrder V] [LinearOrder W]
lemma term_eq_sorted {n : ℕ} (s : Set.powersetCard V n)
    (p : V → (Fin n → ℝ)) (v : Fin n → V) (hi : Function.Injective v)
    (hv : Set.range v = s.val) :
    term n p v = (Real.sign (Matrix.det (fun j => p (vertices s j))) : ℂ) • basis n s := by
  obtain ⟨t,σ,he⟩ := exists_sorted_perm v hi
  have hts : t = s := by
    apply Subtype.ext
    apply Finset.coe_injective
    rw [← vertices_range t,← hv,he]
    exact (σ.surjective.range_comp (vertices t)).symm
  subst t
  rw [he,term_perm]
  rw [basis_eq_wedge]
  rfl
public def simplexMap (f : V ↪ W) (n : ℕ) : Set.powersetCard V n ↪ Set.powersetCard W n where
  toFun s := ⟨s.val.map f,by simp⟩
  inj' := by
    intro s t h
    apply Subtype.ext
    exact Finset.map_injective f (congrArg Subtype.val h)
omit [LinearOrder W] in
lemma simplexMap_range (f : V ↪ W) {n : ℕ} (s : Set.powersetCard V n) :
    Set.range (f ∘ vertices s) = (simplexMap f n s).val := by
  ext y
  constructor
  · rintro ⟨j,rfl⟩
    exact Finset.mem_map.mpr ⟨vertices s j,vertices_mem s j,rfl⟩
  · intro hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨j,rfl⟩ := (show x ∈ Set.range (vertices s) from (vertices_range s).symm ▸ hx)
    exact ⟨j,rfl⟩
lemma chain_relabel {n : ℕ} (F : Finset (Set.powersetCard V (n+1)))
    (p : V → (Fin (n+1) → ℝ)) (q : W → (Fin (n+1) → ℝ))
    (f : V ↪ W) (hpq : ∀ x, q (f x) = p x) :
    relabel (n+1) f (chain F p) = chain (F.map (simplexMap f (n+1))) q := by
  simp only [chain,map_sum,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro s _
  rw [basis_eq_wedge,map_smul,relabel_wedge]
  have hh := term_eq_sorted (simplexMap f (n+1) s) q (f ∘ vertices s)
    (f.injective.comp (vertices s).injective) (simplexMap_range f s)
  simpa only [term,Function.comp_apply,hpq] using hh
end Fundamental
namespace Sparse
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
public def restrictComplex (B : Geometry.SimplicialComplex ℝ E) (P : Set E) :
    Geometry.SimplicialComplex ℝ E where
  faces := {s | s ∈ B.faces ∧ (s : Set E) ⊆ P}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨B.nonempty_of_mem_faces hs.1, ?_⟩
    intro t hts ht
    exact ⟨B.down_closed hs.1 hts ht, fun _ hx => hs.2 (hts hx)⟩
  indep hs := B.indep hs.1
  inter_subset_convexHull hs ht := B.inter_subset_convexHull hs.1 ht.1
lemma restrictComplex_le (B : Geometry.SimplicialComplex ℝ E) (P : Set E) :
    restrictComplex B P ≤ B := fun _ hs => hs.1
lemma restrictComplex_finite (B : Geometry.SimplicialComplex ℝ E) (P : Set E)
    (hB : B.faces.Finite) : (restrictComplex B P).faces.Finite :=
  hB.subset (fun _ hs => hs.1)
end Sparse
namespace Fundamental
open scoped BigOperators Classical
open OrientedIncidence Oriented ChainHomotopy Sparse.Orientation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
lemma faceChain_eq_restrict (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {n : ℕ} (p : E → (Fin (n+2) → ℝ)) (i : Fin (n+2)) :
    faceChain K hK p i = chain
      (faces (Sparse.restrictComplex K {x | p x i = 0})
        (Sparse.restrictComplex_finite K _ hK) (n+1)) (fun x j => p x (i.succAbove j)) := by
  unfold faceChain
  congr 1
  ext s
  simp only [Finset.mem_filter,mem_faces,Sparse.restrictComplex]
  rfl
theorem boundary_chain_restrictions (K : Geometry.SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {n : ℕ} (S : Finset E) (v : Fin (n+2) ↪ E)
    (hv : Set.range v = S) (hspace : K.space = convexHull ℝ (S : Set E))
    (p : E →ₗ[ℝ] (Fin (n+2) → ℝ)) (hp : ∀ i, p (v i) = Pi.single i 1) :
    d (n+1) (chain (faces K hK (n+2)) p) =
      ∑ i : Fin (n+2), (-1 : ℂ)^i.val • chain
        (faces (Sparse.restrictComplex K {x | p x i = 0})
          (Sparse.restrictComplex_finite K _ hK) (n+1))
        (fun x j => p x (i.succAbove j)) := by
  rw [boundary_chain_chart K hK S v hv hspace p hp]
  simp only [faceChain_eq_restrict]
omit [LinearOrder E] in
lemma faces_one_of_space_singleton (K : Geometry.SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (x : E) (hspace : K.space = {x}) :
    faces K hK 1 = {⟨{x},by simp⟩} := by
  ext s
  rw [mem_faces,Finset.mem_singleton]
  constructor
  · intro hs
    apply Subtype.ext
    apply Finset.eq_singleton_iff_unique_mem.mpr
    have hsub : (s.val : Set E) ⊆ {x} := hspace ▸ K.subset_space hs
    obtain ⟨y,hy⟩ := K.nonempty_of_mem_faces hs
    have hyx : y=x := hsub hy
    subst y
    exact ⟨hy,fun _ hz => hsub hz⟩
  · rintro rfl
    have hx : x ∈ K.space := hspace.symm ▸ Set.mem_singleton x
    obtain ⟨s,hs,hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    have hsub : (s : Set E) ⊆ {x} := hspace ▸ K.subset_space hs
    obtain ⟨y,hy⟩ := K.nonempty_of_mem_faces hs
    have hyx : y=x := hsub hy
    subst y
    exact K.down_closed hs (Finset.singleton_subset_iff.mpr hy) (Finset.singleton_nonempty x)
theorem augmentation_chain (K : Geometry.SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (x : E) (hspace : K.space = {x})
    (p : E → (Fin 1 → ℝ)) (hp : p x 0 = 1) :
    d 0 (chain (faces K hK 1) p) = wedge 0 (Fin.elim0 : Fin 0 → E) := by
  rw [faces_one_of_space_singleton K hK x hspace]
  simp only [chain,Finset.sum_singleton,basis_eq_wedge,map_smul,d_wedge]
  have hv : ∀ j, vertices (⟨{x},by simp⟩ : Set.powersetCard E 1) j = x := by
    intro j
    exact Finset.mem_singleton.mp (vertices_mem (⟨{x},by simp⟩ : Set.powersetCard E 1) j)
  have hd : Matrix.det (show Matrix (Fin 1) (Fin 1) ℝ from fun _ => p x) = 1 := by
    exact (Matrix.det_fin_one _).trans hp
  simp only [hv]
  change (Real.sign (Matrix.det (fun _ : Fin 1 => p x)) : ℂ) •
    (∑ i : Fin 1, (-1 : ℂ)^i.val • wedge 0 (fun _ : Fin 0 => x)) = _
  rw [hd]
  simp only [Real.sign_one,Complex.ofReal_one,one_smul,Fin.sum_univ_one,Fin.val_zero,pow_zero]
  congr 1
  exact Subsingleton.elim _ _
end Fundamental
namespace Oriented
open scoped BigOperators
variable {Y A : Type*} [AddCommGroup A] [Module ℂ A]
public instance {n : ℕ} : CoeFun (AltFunction Y n A) (fun _ => (Fin n → Y) → A) :=
  ⟨AltFunction.toFun⟩
variable [LinearOrder Y]
end Oriented
namespace ChainHomotopy
section
open scoped BigOperators
open Oriented
variable {Y : Type*}
variable [LinearOrder Y]
public structure Complex (Y : Type*) where
  faces : Set (Finset Y)
  empty_mem : ∅ ∈ faces
  down_closed : ∀ {s t}, s ∈ faces → t ⊆ s → t ∈ faces
public def Complex.chains (K : Complex Y) (n : ℕ) : Submodule ℂ (Degree Y n) :=
  Submodule.span ℂ {x | ∃ v : Fin n → Y,
    (Finset.univ.image v) ∈ K.faces ∧ wedge n v = x}
lemma Complex.wedge_mem (K : Complex Y) {n : ℕ} (v : Fin n → Y)
    (hv : Finset.univ.image v ∈ K.faces) : wedge n v ∈ K.chains n :=
  Submodule.subset_span ⟨v, hv, rfl⟩
lemma Complex.d_mem (K : Complex Y) (n : ℕ) {x : Degree Y (n+1)}
    (hx : x ∈ K.chains (n+1)) : d n x ∈ K.chains n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    rw [d_wedge]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    apply K.wedge_mem
    apply K.down_closed hv
    intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | smul a x _ hx => simpa only [map_smul] using Submodule.smul_mem _ a hx
lemma Complex.coneLift_fills (K : Complex Y) {n : ℕ} (hn : n ≠ 0)
    (r : Degree Y n →ₗ[ℂ] Degree Y n)
    (hr : ∀ x ∈ K.chains n, Chains.boundary Y (r x : Chains.Algebra Y) = 0)
    {x : Degree Y n} (hx : x ∈ K.chains n) : d n (coneLift r x) = r x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    rw [coneLift_wedge]
    exact d_cone_cycle n _ (average_augmentation hn v) _ (hr _ (K.wedge_mem v hv))
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx => simp only [map_smul, hx]
public def homotopy (F : ∀ n, Degree Y n →ₗ[ℂ] Degree Y n) :
    ∀ n, Degree Y n →ₗ[ℂ] Degree Y (n+1)
  | 0 => 0
  | n+1 => coneLift (F (n+1) - LinearMap.id - (homotopy F n).comp (d n))
lemma homotopy_equation (K : Complex Y)
    (F : ∀ n, Degree Y n →ₗ[ℂ] Degree Y n)
    (hF0 : F 0 = LinearMap.id)
    (hF : ∀ n x, x ∈ K.chains (n+1) → d n (F (n+1) x) = F n (d n x))
    (n : ℕ) {x : Degree Y (n+1)} (hx : x ∈ K.chains (n+1)) :
    d (n+1) (homotopy F (n+1) x) = F (n+1) x - x - homotopy F n (d n x) := by
  induction n with
  | zero =>
    apply K.coneLift_fills (by omega) _ ?_ hx
    intro y hy
    simp only [homotopy, LinearMap.zero_comp, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.zero_apply, sub_zero]
    change Chains.boundary Y (F 1 y - y : Degree Y 1) = 0
    have he := hF 0 y hy
    rw [hF0] at he
    have hz : d 0 (F 1 y - y) = 0 := by simp only [map_sub, he, LinearMap.id_apply, sub_self]
    exact congrArg Subtype.val hz
  | succ n ih =>
    apply K.coneLift_fills (by omega) _ ?_ hx
    intro y hy
    have he := hF (n+1) y hy
    have hp := ih (K.d_mem (n+1) hy)
    have hz : d (n+1) (F (n+2) y - y - homotopy F (n+1) (d (n+1) y)) = 0 := by
      rw [map_sub, map_sub, he, hp, d_square, map_zero, sub_zero, sub_self]
    exact congrArg Subtype.val hz
end
section
open scoped BigOperators
open Oriented
variable {Y Z W : Type*}
lemma vertexMap_average (n : ℕ) (f : Y → Z) (v : Fin n → Y) :
    vertexMap f (average n v) = average n (f ∘ v) := by
  simp only [average, map_smul, map_sum, vertexMap_single, Function.comp_apply]
lemma augmentation_vertexMap (f : Y → Z) (x : Y →₀ ℂ) :
    Chains.augmentation Z (vertexMap f x) = Chains.augmentation Y x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single y c => simp
variable [LinearOrder Y]
lemma relabel_coe (n : ℕ) (f : Y → Z) (x : Degree Y n) :
    (relabel n f x : Chains.Algebra Z) =
      ExteriorAlgebra.map (vertexMap f) (x : Chains.Algebra Y) := by
  have he : (Degree Z n).subtype.comp (relabel n f) =
      (ExteriorAlgebra.map (vertexMap f)).toLinearMap.comp (Degree Y n).subtype := by
    apply linearMap_ext_wedge
    intro v
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, AlgHom.toLinearMap_apply]
    rw [relabel_wedge]
    simp only [wedge, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.map_apply_ιMulti,
      Function.comp_def, vertexMap_single]
  exact LinearMap.congr_fun he x
lemma relabel_cone (n : ℕ) (f : Y → Z) (v : Y →₀ ℂ) (x : Degree Y n) :
    relabel (n+1) f (cone n v x) = cone n (vertexMap f v) (relabel n f x) := by
  apply Subtype.ext
  simp only [relabel_coe, cone_coe, map_mul, ExteriorAlgebra.map_apply_ι]
lemma d_relabel (n : ℕ) (f : Y → Z) (x : Degree Y (n+1)) :
    d n (relabel (n+1) f x) = relabel n f (d n x) := by
  apply Subtype.ext
  simp only [d_coe, relabel_coe]
  exact Chains.contraction_map (Chains.augmentation Y) (Chains.augmentation Z)
    (vertexMap f) (augmentation_vertexMap f) x
@[simp] lemma relabel_id (n : ℕ) : relabel n (id : Y → Y) = LinearMap.id := by
  apply linearMap_ext_wedge
  intro v
  simp only [relabel_wedge, Function.id_comp, LinearMap.id_apply]
lemma relabel_comp [LinearOrder Z] (n : ℕ) (f : Y → Z) (g : Z → W) :
    (relabel n g).comp (relabel n f) = relabel n (g ∘ f) := by
  apply linearMap_ext_wedge
  intro v
  simp only [LinearMap.comp_apply, relabel_wedge, Function.comp_assoc]
lemma coneLift_natural [LinearOrder Z] {n : ℕ}
    (r : Degree Y n →ₗ[ℂ] Degree Y n) (s : Degree Z n →ₗ[ℂ] Degree Z n)
    (f : Y → Z) (hf : ∀ x, relabel n f (r x) = s (relabel n f x)) (x : Degree Y n) :
    relabel (n+1) f (coneLift r x) = coneLift s (relabel n f x) := by
  have he : (relabel (n+1) f).comp (coneLift r) = (coneLift s).comp (relabel n f) := by
    apply linearMap_ext_wedge
    intro v
    simp only [LinearMap.comp_apply, coneLift_wedge, relabel_wedge,
      relabel_cone, vertexMap_average, hf]
  exact LinearMap.congr_fun he x
lemma homotopy_natural [LinearOrder Z]
    (F : ∀ n, Degree Y n →ₗ[ℂ] Degree Y n)
    (G : ∀ n, Degree Z n →ₗ[ℂ] Degree Z n) (f : Y → Z)
    (hf : ∀ n x, relabel n f (F n x) = G n (relabel n f x))
    (n : ℕ) (x : Degree Y n) :
    relabel (n+1) f (homotopy F n x) = homotopy G n (relabel n f x) := by
  induction n with
  | zero => simp only [homotopy, LinearMap.zero_apply, map_zero]
  | succ n ih =>
    apply coneLift_natural _ _ f ?_ x
    intro y
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      map_sub, hf, ih, d_relabel]
end
open scoped BigOperators
open Oriented
variable {Y H : Type*} [LinearOrder Y] [Monoid H] [MulAction H Y]
public def exteriorRepresentation (n : ℕ) : Representation ℂ H (Degree Y n) where
  toFun h := relabel n (fun y => h • y)
  map_one' := by
    change relabel n (fun y : Y => (1 : H) • y) = LinearMap.id
    ext x
    have hf : (fun y : Y => (1 : H) • y) = id := funext (fun y => one_smul H y)
    rw [hf, relabel_id]
  map_mul' h k := by
    change relabel n (fun y : Y => (h*k) • y) =
      (relabel n (fun y : Y => h • y)).comp (relabel n (fun y : Y => k • y))
    rw [relabel_comp]
    simp only [Function.comp_def, mul_smul]
public def Complex.IsInvariant (K : Complex Y) : Prop :=
  ∀ h : H, ∀ s ∈ K.faces, s.image (fun y => h • y) ∈ K.faces
lemma Complex.relabel_mem (K : Complex Y) (hK : K.IsInvariant (H := H))
    (n : ℕ) (h : H) {x : Degree Y n} (hx : x ∈ K.chains n) :
    relabel n (fun y => h • y) x ∈ K.chains n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    rw [relabel_wedge]
    apply K.wedge_mem
    simpa only [Finset.image_image] using hK h (Finset.univ.image v) hv
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | smul a x _ hx => simpa only [map_smul] using Submodule.smul_mem _ a hx
public def Complex.subrepresentation (K : Complex Y) (hK : K.IsInvariant (H := H)) (n : ℕ) :
    Subrepresentation (exteriorRepresentation (Y := Y) (H := H) n) where
  toSubmodule := K.chains n
  apply_mem_toSubmodule h _ hx := K.relabel_mem hK n h hx
public abbrev Complex.representation (K : Complex Y) (hK : K.IsInvariant (H := H)) (n : ℕ) :
    Representation ℂ H (K.chains n) :=
  (K.subrepresentation hK n).toRepresentation
public def Complex.relations (K : Complex Y) (hK : K.IsInvariant (H := H)) (n : ℕ) :
    Submodule ℂ (K.chains n) :=
  Submodule.span ℂ (Set.range fun p : H × K.chains n =>
    (⟨relabel n (fun y => p.1 • y) p.2, K.relabel_mem hK n p.1 p.2.property⟩ : K.chains n) - p.2)
lemma coinvariant_cocycle_comparison (K : Complex Y) (hK : K.IsInvariant (H := H))
    (F : ∀ n, Degree Y n →ₗ[ℂ] Degree Y n)
    (hF0 : F 0 = LinearMap.id)
    (hF : ∀ n x, x ∈ K.chains (n+1) → d n (F (n+1) x) = F n (d n x))
    (hFeq : ∀ n (h : H) x,
      relabel n (fun y => h • y) (F n x) = F n (relabel n (fun y => h • y) x))
    (n : ℕ) (ψ : Degree Y (n+1) →ₗ[ℂ] ℂ)
    (hψ : ∀ (h : H) x, ψ (relabel (n+1) (fun y => h • y) x) = ψ x)
    (hψd : ∀ x, ψ (d (n+1) x) = 0)
    (c : K.chains (n+1))
    (hc : (⟨d n c, K.d_mem n c.property⟩ : K.chains n) ∈ K.relations hK n) :
    ψ (F (n+1) c) = ψ c := by
  let u : K.chains n →ₗ[ℂ] ℂ := (ψ.comp (homotopy F n)).comp (K.chains n).subtype
  have hu : ∀ x ∈ K.relations hK n, u x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨h, y⟩, rfl⟩ := hx
      change ψ (homotopy F n (relabel n (fun y => h • y) (y : Degree Y n) - (y : Degree Y n))) = 0
      rw [map_sub, map_sub,
        ← homotopy_natural F F (fun y => h • y) (fun i => hFeq i h), hψ, sub_self]
    | zero => exact map_zero u
    | add x y _ _ hx hy => simp only [map_add, hx, hy, add_zero]
    | smul a x _ hx => simp only [map_smul, hx, smul_zero]
  have hzero : ψ (homotopy F n (d n c)) = 0 :=
    hu ⟨d n c, K.d_mem n c.property⟩ hc
  have he := congrArg ψ (homotopy_equation K F hF0 hF n c.property)
  rw [hψd, map_sub, map_sub, hzero, sub_zero] at he
  exact sub_eq_zero.mp he.symm
end ChainHomotopy
end BassTrace
end
end OAI
end Mod_ChainMaps

section Mod_BarycentricChains
namespace OAI
noncomputable section
namespace BassTrace
namespace ChainHomotopy
open scoped BigOperators
open Oriented
variable {Y H : Type*} [LinearOrder Y]
lemma tuple_image_perm {n : ℕ} (v : Fin n → Y) (σ : Equiv.Perm (Fin n)) :
    Finset.univ.image (v ∘ σ) = Finset.univ.image v := by
  classical
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩,
    fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi⟩⟩
public def Complex.projectionValues (K : Complex Y) (n : ℕ) : AltFunction Y n (K.chains n) := by
  classical
  refine {
  toFun := ?_, perm := ?_, zero := ?_ }
  · exact fun v => if hv : Finset.univ.image v ∈ K.faces then ⟨wedge n v, K.wedge_mem v hv⟩ else 0
  · intro v σ
    have he := tuple_image_perm v σ
    by_cases hv : Finset.univ.image v ∈ K.faces
    · simp only [he, dif_pos hv]
      apply Subtype.ext
      exact wedge_perm n v σ
    · simp only [he, dif_neg hv, smul_zero]
  · intro v hv
    split_ifs
    · apply Subtype.ext
      exact wedge_eq_zero_of_not_injective n hv
    · rfl
public def Complex.projection (K : Complex Y) (n : ℕ) : Degree Y n →ₗ[ℂ] K.chains n :=
  (K.projectionValues n).lift
open Classical in
lemma Complex.projection_wedge (K : Complex Y) (n : ℕ) (v : Fin n → Y) :
    (K.projection n (wedge n v) : Degree Y n) =
      if Finset.univ.image v ∈ K.faces then wedge n v else 0 := by
  classical
  rw [projection, AltFunction.lift_wedge]
  dsimp only [Complex.projectionValues]
  split_ifs <;> rfl
lemma Complex.projection_self (K : Complex Y) (n : ℕ) {x : Degree Y n}
    (hx : x ∈ K.chains n) : (K.projection n x : Degree Y n) = x := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    rw [K.projection_wedge, if_pos hv]
  | zero => simp only [map_zero, Submodule.coe_zero]
  | add x y _ _ hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
  | smul a x _ hx => simp only [map_smul, Submodule.coe_smul, hx]
lemma Complex.chains_zero (K : Complex Y) : K.chains 0 = ⊤ := by
  apply top_unique
  rw [← span_wedges 0]
  apply Submodule.span_le.mpr
  rintro x ⟨v, rfl⟩
  apply K.wedge_mem
  simpa using K.empty_mem
variable [Group H] [MulAction H Y]
lemma Complex.image_mem_iff (K : Complex Y) (hK : K.IsInvariant (H := H))
    (h : H) (s : Finset Y) : s.image (fun y => h • y) ∈ K.faces ↔ s ∈ K.faces := by
  constructor
  · intro hs
    have he := hK h⁻¹ _ hs
    simpa only [Finset.image_image, Function.comp_def, inv_smul_smul, Finset.image_id'] using he
  · exact hK h s
lemma Complex.projection_relabel (K : Complex Y) (hK : K.IsInvariant (H := H))
    (n : ℕ) (h : H) (x : Degree Y n) :
    (K.projection n (relabel n (fun y => h • y) x) : Degree Y n) =
      relabel n (fun y => h • y) (K.projection n x : Degree Y n) := by
  classical
  have he : ((K.chains n).subtype.comp (K.projection n)).comp
      (relabel n (fun y => h • y)) =
      (relabel n (fun y => h • y)).comp ((K.chains n).subtype.comp (K.projection n)) := by
    apply linearMap_ext_wedge
    intro v
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, relabel_wedge,
      K.projection_wedge]
    have he : Finset.univ.image ((fun y => h • y) ∘ v) ∈ K.faces ↔
        Finset.univ.image v ∈ K.faces := by
      rw [← Finset.image_image]
      exact K.image_mem_iff hK h _
    by_cases hv : Finset.univ.image v ∈ K.faces
    · rw [if_pos (he.mpr hv), if_pos hv, relabel_wedge]
    · rw [if_neg (mt he.mp hv), if_neg hv, map_zero]
  exact LinearMap.congr_fun he x
lemma source_coinvariant_comparison (K : Complex Y) (hK : K.IsInvariant (H := H))
    (F : ∀ n, K.chains n →ₗ[ℂ] Degree Y n)
    (hF0 : ∀ x, F 0 x = x)
    (hF : ∀ n (x : K.chains (n+1)), d n (F (n+1) x) =
      F n ⟨d n x, K.d_mem n x.property⟩)
    (hFeq : ∀ n (h : H) (x : K.chains n),
      relabel n (fun y => h • y) (F n x) =
        F n ⟨relabel n (fun y => h • y) x, K.relabel_mem hK n h x.property⟩)
    (n : ℕ) (ψ : Degree Y (n+1) →ₗ[ℂ] ℂ)
    (hψ : ∀ (h : H) x, ψ (relabel (n+1) (fun y => h • y) x) = ψ x)
    (hψd : ∀ x, ψ (d (n+1) x) = 0)
    (c : K.chains (n+1))
    (hc : (⟨d n c, K.d_mem n c.property⟩ : K.chains n) ∈ K.relations hK n) :
    ψ (F (n+1) c) = ψ c := by
  let G : ∀ n, Degree Y n →ₗ[ℂ] Degree Y n := fun n => (F n).comp (K.projection n)
  have hG0 : G 0 = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change F 0 (K.projection 0 x) = x
    rw [hF0, K.projection_self 0]
    rw [K.chains_zero]
    trivial
  have hGK (n : ℕ) (x : K.chains n) : G n x = F n x := by
    apply congrArg (F n)
    apply Subtype.ext
    exact K.projection_self n x.property
  have hG (n : ℕ) (x : Degree Y (n+1)) (hx : x ∈ K.chains (n+1)) :
      d n (G (n+1) x) = G n (d n x) := by
    rw [hGK (n+1) ⟨x,hx⟩, hGK n ⟨d n x,K.d_mem n hx⟩]
    exact hF n ⟨x,hx⟩
  have hGeq (n : ℕ) (h : H) (x : Degree Y n) :
      relabel n (fun y => h • y) (G n x) = G n (relabel n (fun y => h • y) x) := by
    change relabel n (fun y => h • y) (F n (K.projection n x)) =
      F n (K.projection n (relabel n (fun y => h • y) x))
    rw [hFeq]
    apply congrArg (F n)
    apply Subtype.ext
    exact (K.projection_relabel hK n h x).symm
  have he := coinvariant_cocycle_comparison K hK G hG0 hG hGeq n ψ hψ hψd c hc
  rw [hGK] at he
  exact he
end ChainHomotopy
namespace BarycentricChains
open scoped BigOperators
open Oriented ChainHomotopy
variable {V Y : Type*} [LinearOrder V]
public def stepValues {n : ℕ} (b : Finset V → Y →₀ ℂ)
    (F : Degree V n →ₗ[ℂ] Degree Y n) : AltFunction V (n+1) (Degree Y (n+1)) where
  toFun v := cone n (b (Finset.univ.image v)) (F (d n (wedge (n+1) v)))
  perm v σ := by
    rw [tuple_image_perm, wedge_perm]
    simp only [Units.smul_def,map_zsmul]
  zero v hv := by
    rw [wedge_eq_zero_of_not_injective _ hv,map_zero,map_zero,map_zero]
public def labelMap (b : Finset V → Y →₀ ℂ) : ∀ n, Degree V n →ₗ[ℂ] Degree Y n
  | 0 => exteriorPower.map 0 (0 : (V →₀ ℂ) →ₗ[ℂ] (Y →₀ ℂ))
  | n+1 => (stepValues b (labelMap b n)).lift
@[simp] lemma labelMap_wedge_succ (b : Finset V → Y →₀ ℂ) (n : ℕ) (v : Fin (n+1) → V) :
    labelMap b (n+1) (wedge (n+1) v) =
      cone n (b (Finset.univ.image v)) (labelMap b n (d n (wedge (n+1) v))) := by
  rw [labelMap,AltFunction.lift_wedge]
  rfl
@[simp] lemma labelMap_wedge_zero (b : Finset V → Y →₀ ℂ) (v : Fin 0 → V) :
    labelMap b 0 (wedge 0 v) = wedge 0 (fun i => Fin.elim0 i) := by
  rw [labelMap,wedge,exteriorPower.map_apply_ιMulti]
  congr 1
  exact funext fun i => Fin.elim0 i
lemma labelMap_wedge_recursion (b : Finset V → Y →₀ ℂ) (n : ℕ) (v : Fin (n+1) → V) :
    labelMap b (n+1) (wedge (n+1) v) =
      ∑ i : Fin (n+1), (-1 : ℂ)^i.val •
        cone n (b (Finset.univ.image v))
          (labelMap b n (wedge n (fun j => v (i.succAbove j)))) := by
  rw [labelMap_wedge_succ,d_wedge,map_sum,map_sum]
  simp only [map_smul]
lemma boundary_degree_zero [LinearOrder Y] (x : Degree Y 0) :
    Chains.boundary Y (x : Chains.Algebra Y) = 0 := by
  have he : (Chains.boundary Y).comp (Degree Y 0).subtype = 0 := by
    apply linearMap_ext_wedge
    intro v
    simp [wedge,exteriorPower.ιMulti_apply_coe,Chains.boundary]
  exact LinearMap.congr_fun he x
lemma labelMap_chain [LinearOrder Y] (b : Finset V → Y →₀ ℂ)
    (hb : ∀ s : Finset V, s.Nonempty → Chains.augmentation Y (b s) = 1)
    (n : ℕ) (x : Degree V (n+1)) :
    d n (labelMap b (n+1) x) = labelMap b n (d n x) := by
  induction n with
  | zero =>
    have he : (d 0).comp (labelMap b 1) = (labelMap b 0).comp (d 0) := by
      apply linearMap_ext_wedge
      intro v
      simp only [LinearMap.comp_apply,labelMap_wedge_succ]
      exact d_cone_cycle 0 _ (hb _ (Finset.image_nonempty.mpr Finset.univ_nonempty)) _
        (boundary_degree_zero _)
    exact LinearMap.congr_fun he x
  | succ n ih =>
    have he : (d (n+1)).comp (labelMap b (n+2)) = (labelMap b (n+1)).comp (d (n+1)) := by
      apply linearMap_ext_wedge
      intro v
      simp only [LinearMap.comp_apply,labelMap_wedge_succ]
      apply d_cone_cycle
      · exact hb _ (Finset.image_nonempty.mpr Finset.univ_nonempty)
      · have hz : d n (labelMap b (n+1) (d (n+1) (wedge (n+2) v))) = 0 := by
          rw [ih,d_square,map_zero]
        exact congrArg Subtype.val hz
    exact LinearMap.congr_fun he x
lemma labelMap_natural {W Z : Type*} [LinearOrder W] [LinearOrder Y]
    (b : Finset V → Y →₀ ℂ) (c : Finset W → Z →₀ ℂ)
    (f : V → W) (g : Y → Z)
    (hbc : ∀ s : Finset V, c (s.image f) = vertexMap g (b s))
    (n : ℕ) (x : Degree V n) :
    relabel n g (labelMap b n x) = labelMap c n (relabel n f x) := by
  classical
  induction n with
  | zero =>
    have he : (relabel 0 g).comp (labelMap b 0) = (labelMap c 0).comp (relabel 0 f) := by
      apply linearMap_ext_wedge
      intro v
      simp only [LinearMap.comp_apply,labelMap_wedge_zero,relabel_wedge]
      congr 1
      exact funext fun i => Fin.elim0 i
    exact LinearMap.congr_fun he x
  | succ n ih =>
    have he : (relabel (n+1) g).comp (labelMap b (n+1)) =
        (labelMap c (n+1)).comp (relabel (n+1) f) := by
      apply linearMap_ext_wedge
      intro v
      simp only [LinearMap.comp_apply,labelMap_wedge_succ,relabel_wedge,relabel_cone]
      rw [← Finset.image_image, hbc]
      apply congrArg (cone n (vertexMap g (b (Finset.univ.image v))))
      rw [ih,← d_relabel,relabel_wedge]
    exact LinearMap.congr_fun he x
lemma labelMap_local (b c : Finset V → Y →₀ ℂ) (s : Finset V)
    (hbc : ∀ t : Finset V, t ⊆ s → t.Nonempty → b t = c t)
    (n : ℕ) (v : Fin n → V) (hv : ∀ i, v i ∈ s) :
    labelMap b n (wedge n v) = labelMap c n (wedge n v) := by
  induction n with
  | zero => simp only [labelMap_wedge_zero]
  | succ n ih =>
    rw [labelMap_wedge_recursion,labelMap_wedge_recursion]
    have him : Finset.univ.image v ⊆ s := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact hv i
    rw [hbc _ him (Finset.image_nonempty.mpr Finset.univ_nonempty)]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih (fun j => v (i.succAbove j)) (fun j => hv (i.succAbove j))]
end BarycentricChains
end BassTrace
end
end OAI
end Mod_BarycentricChains

section Mod_Coning
namespace OAI
namespace BassTrace.Sparse.Cuts
open Set Finset
open scoped Classical
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
public noncomputable def vertexMean (s : Finset E) : E :=
  (s.card : ℝ)⁻¹ • ∑ x ∈ s, x
lemma vertexMean_mem_convexHull {s : Finset E} (hs : s.Nonempty) :
    vertexMean s ∈ convexHull ℝ (s : Set E) := by
  have h := s.centerMass_id_mem_convexHull (R := ℝ) (w := fun _ => 1)
    (fun _ _ => zero_le_one) (by simpa using (Nat.cast_pos.mpr hs.card_pos : (0 : ℝ) < s.card))
  simpa [Finset.centerMass, vertexMean] using h
lemma linear_vertexMean (f : E →ₗ[ℝ] ℝ) (s : Finset E) :
    f (vertexMean s) = (s.card : ℝ)⁻¹ * ∑ x ∈ s, f x := by
  simp [vertexMean]
lemma linear_vertexMean_le (f : E →ₗ[ℝ] ℝ) {s : Finset E} (hs : s.Nonempty)
    {b : ℝ} (hb : ∀ x ∈ s, f x ≤ b) : f (vertexMean s) ≤ b := by
  rw [linear_vertexMean]
  have hn : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  calc
    _ ≤ (s.card : ℝ)⁻¹ * ∑ _x ∈ s, b :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hb) (inv_nonneg.mpr hn.le)
    _ = b := by simp [ne_of_gt hn]
lemma linear_vertexMean_eq_iff (f : E →ₗ[ℝ] ℝ) {s : Finset E} (hs : s.Nonempty)
    {b : ℝ} (hb : ∀ x ∈ s, f x ≤ b) :
    f (vertexMean s) = b ↔ ∀ x ∈ s, f x = b := by
  have hn : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  rw [linear_vertexMean]
  constructor
  · intro h
    have he : ∑ x ∈ s, f x = ∑ _x ∈ s, b := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      calc
        _ = (s.card : ℝ) * ((s.card : ℝ)⁻¹ * ∑ x ∈ s, f x) := by
          rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hn), one_mul]
        _ = _ := by rw [h]
    exact (Finset.sum_eq_sum_iff_of_le hb).mp he
  · intro h
    rw [Finset.sum_congr rfl h]
    simp [ne_of_gt hn]
lemma vertexMean_eq_centroid {s : Finset E} (hs : s.Nonempty) :
    vertexMean s = s.centroid ℝ id := by
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (s.sum_centroidWeights_eq_one_of_nonempty ℝ hs)]
  simp only [Finset.centroidWeights_apply, id_eq]
  exact Finset.smul_sum
lemma vertexMean_map {F : Type*} [AddCommGroup F] [Module ℝ F]
    (f : E ≃ᵃ[ℝ] F) {s : Finset E} (hs : s.Nonempty) :
    vertexMean (s.map f.toEquiv.toEmbedding) = f (vertexMean s) := by
  rw [vertexMean_eq_centroid hs, vertexMean_eq_centroid hs.map, Finset.centroid_map]
  simp only [Finset.centroid_def]
  convert (s.map_affineCombination id (s.centroidWeights ℝ)
    (s.sum_centroidWeights_eq_one_of_nonempty ℝ hs) f.toAffineMap).symm using 1 <;> rfl
public def cell {I : Type*} (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) : Set E :=
  {x | ∀ i, a i x ≤ b i}
lemma exists_ray_boundary {I : Type*} [Fintype I]
    (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) {c x : E}
    (hc : c ∈ cell a b) (hx : x ∈ cell a b)
    (hp : ∃ i, 0 < a i (x - c)) :
    ∃ (i : I) (t : ℝ), 1 ≤ t ∧
      c + t • (x - c) ∈ cell a b ∧
      a i (c + t • (x - c)) = b i ∧ a i c < b i ∧
      x ∈ segment ℝ c (c + t • (x - c)) := by
  classical
  let S : Finset I := Finset.univ.filter (fun i => 0 < a i (x - c))
  have hs : S.Nonempty := by
    obtain ⟨i, hi⟩ := hp
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨i, hi, hmin⟩ := S.exists_min_image (fun i => (b i - a i c) / a i (x - c)) hs
  have hip : 0 < a i (x - c) := (Finset.mem_filter.mp hi).2
  let t := (b i - a i c) / a i (x - c)
  have ht : 1 ≤ t := by
    rw [le_div_iff₀ hip]
    simp only [one_mul, map_sub]
    linarith [hx i]
  have hteq : t * a i (x - c) = b i - a i c := by
    exact div_mul_cancel₀ _ (ne_of_gt hip)
  have hmem : c + t • (x - c) ∈ cell a b := by
    intro j
    simp only [map_add, map_smul, smul_eq_mul]
    by_cases hj : 0 < a j (x - c)
    · have hbound : t ≤ (b j - a j c) / a j (x - c) :=
        hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      have hmul := (le_div_iff₀ hj).mp hbound
      linarith
    · have hmul : t * a j (x - c) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_not_gt hj)
      linarith [hc j]
  refine ⟨i, t, ht, hmem, ?_, ?_, ?_⟩
  · simp only [map_add, map_smul, smul_eq_mul]
    linarith
  · have : 0 < a i x - a i c := by simpa using hip
    linarith [hx i]
  · have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    refine ⟨1 - t⁻¹, t⁻¹, ?_, inv_nonneg.mpr ht0.le, by ring, ?_⟩
    · have := inv_le_one_of_one_le₀ ht
      linarith
    · simp only [smul_add, smul_smul, inv_mul_cancel₀ (ne_of_gt ht0), one_smul,
        sub_smul, one_smul, smul_sub]
      module
section BoundedRay
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma bounded_cell_positive_direction {I : Type*}
    (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) (hbounded : Bornology.IsBounded (cell a b))
    {c v : V} (hc : c ∈ cell a b) (hv : v ≠ 0) : ∃ i, 0 < a i v := by
  by_contra! h
  obtain ⟨R, hR⟩ := hbounded.exists_norm_le
  have hR0 : 0 ≤ R := (norm_nonneg c).trans (hR c hc)
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t : ℝ := (R + ‖c‖ + 1) / ‖v‖
  have ht : 0 < t := div_pos (by positivity) hv0
  have hmem : c + t • v ∈ cell a b := by
    intro i
    simp only [map_add, map_smul, smul_eq_mul]
    have := mul_nonpos_of_nonneg_of_nonpos ht.le (h i)
    linarith [hc i]
  have hn : ‖t • v‖ ≤ R + ‖c‖ := by
    calc
      ‖t • v‖ = ‖(c + t • v) - c‖ := by congr 1; abel
      _ ≤ ‖c + t • v‖ + ‖c‖ := norm_sub_le _ _
      _ ≤ R + ‖c‖ := add_le_add (hR _ hmem) le_rfl
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hn
  have hteq : t * ‖v‖ = R + ‖c‖ + 1 := div_mul_cancel₀ _ (ne_of_gt hv0)
  linarith
lemma bounded_exists_ray_boundary {I : Type*} [Fintype I]
    (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) (hbounded : Bornology.IsBounded (cell a b))
    {c x : V} (hc : c ∈ cell a b) (hx : x ∈ cell a b) (hxc : x ≠ c) :
    ∃ (i : I) (t : ℝ), 1 ≤ t ∧
      c + t • (x - c) ∈ cell a b ∧
      a i (c + t • (x - c)) = b i ∧ a i c < b i ∧
      x ∈ segment ℝ c (c + t • (x - c)) :=
  exists_ray_boundary a b hc hx
    (bounded_cell_positive_direction a b hbounded hc (sub_ne_zero.mpr hxc))
end BoundedRay
lemma boundary_ray_unique {I : Type*}
    (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) {c y z : E}
    (hy : y ∈ cell a b) (hz : z ∈ cell a b)
    (hyi : ∃ i, a i y = b i ∧ a i c < b i)
    (hzi : ∃ i, a i z = b i ∧ a i c < b i)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (he : t • (y - c) = u • (z - c)) : t = u ∧ y = z := by
  obtain ⟨i, hiy, hic⟩ := hyi
  obtain ⟨j, hjz, hjc⟩ := hzi
  have he1 := congrArg (a i) he
  have he2 := congrArg (a j) he
  simp only [map_smul, map_sub, smul_eq_mul, hiy] at he1
  simp only [map_smul, map_sub, smul_eq_mul, hjz] at he2
  have htu : t ≤ u := by
    have hi := hz i
    have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hi (a i c)) hu.le
    nlinarith
  have hut : u ≤ t := by
    have hj := hy j
    have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hj (a j c)) ht.le
    nlinarith
  have h : t = u := le_antisymm htu hut
  refine ⟨h, ?_⟩
  rw [← h] at he
  have hdiff : y - c = z - c := by
    have hh := congrArg ((t⁻¹ : ℝ) • ·) he
    simpa [smul_smul, ne_of_gt ht] using hh
  exact sub_left_injective hdiff
lemma linear_eq_on_affineSpan (f : E →ₗ[ℝ] ℝ) {S : Set E} {b : ℝ}
    (hS : ∀ x ∈ S, f x = b) {x : E} (hx : x ∈ affineSpan ℝ S) : f x = b := by
  refine affineSpan_induction hx hS ?_
  intro t u v w hu hv hw
  simp only [vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub, hu, hv, hw,
    sub_self, smul_zero, zero_add]
lemma affineIndependent_of_prefix_hyperplanes {n : ℕ} (p : Fin n → E)
    (h : ∀ i : Fin n, i.val ≠ 0 → ∃ (f : E →ₗ[ℝ] ℝ) (b : ℝ),
      (∀ j : Fin n, j < i → f (p j) = b) ∧ f (p i) ≠ b) :
    AffineIndependent ℝ p := by
  induction n with
  | zero => exact affineIndependent_of_subsingleton ℝ p
  | succ n ih =>
    cases n with
    | zero =>
      let : Subsingleton (Fin (0+1)) := Fin.subsingleton_one
      exact affineIndependent_of_subsingleton ℝ p
    | succ n =>
      have hpre : AffineIndependent ℝ (fun j : Fin (n+1) => p j.castSucc) := by
        apply ih
        intro i hi
        obtain ⟨f, b, hf, hne⟩ := h i.castSucc hi
        exact ⟨f, b, fun j hj => hf j.castSucc hj, hne⟩
      have hsub : AffineIndependent ℝ (fun j : {j : Fin (n+2) // j ≠ Fin.last (n+1)} => p j) := by
        rw [← affineIndependent_equiv (finSuccAboveEquiv (Fin.last (n+1)))]
        simpa only [Function.comp_def, finSuccAboveEquiv_apply, Fin.succAbove_last] using hpre
      apply hsub.affineIndependent_of_notMem_span
      obtain ⟨f, b, hf, hne⟩ := h (Fin.last (n+1)) (by simp)
      intro hmem
      apply hne
      apply linear_eq_on_affineSpan f (S := p '' {j | j ≠ Fin.last (n+1)}) _ hmem
      rintro y ⟨j, hj, rfl⟩
      exact hf j (Fin.lt_last_iff_ne_last.mpr hj)
lemma convexHull_inter_supporting (S : Set E) (f : E →ₗ[ℝ] ℝ) (b : ℝ)
    (hS : ∀ x ∈ S, f x ≤ b) :
    convexHull ℝ S ∩ {x | f x = b} = convexHull ℝ (S ∩ {x | f x = b}) := by
  let T := convexHull ℝ (S ∩ {x | f x = b})
  let C := {x : E | f x ≤ b ∧ (f x = b → x ∈ T)}
  have hSC : S ⊆ C := by
    intro x hx
    exact ⟨hS x hx, fun he => subset_convexHull ℝ _ ⟨hx, he⟩⟩
  have hC : Convex ℝ C := by
    intro x hx y hy u v hu hv huv
    change f (u • x + v • y) ≤ b ∧ (f (u • x + v • y) = b → _)
    simp only [map_add, map_smul, smul_eq_mul]
    have hew : u*b + v*b = b := by rw [← add_mul, huv, one_mul]
    have hux : 0 ≤ u*(b-f x) := mul_nonneg hu (sub_nonneg.mpr hx.1)
    have hvy : 0 ≤ v*(b-f y) := mul_nonneg hv (sub_nonneg.mpr hy.1)
    refine ⟨?_, ?_⟩
    · nlinarith only [hew, hux, hvy]
    · intro he
      by_cases hu0 : u = 0
      · have hv1 : v = 1 := by linarith
        have hyb : f y = b := by simpa [hu0, hv1] using he
        simpa [hu0, hv1] using hy.2 hyb
      by_cases hv0 : v = 0
      · have hu1 : u = 1 := by linarith
        have hxb : f x = b := by simpa [hv0, hu1] using he
        simpa [hv0, hu1] using hx.2 hxb
      have hux0 : u*(b-f x) = 0 := by nlinarith only [he, hew, hux, hvy]
      have hvy0 : v*(b-f y) = 0 := by nlinarith only [he, hew, hux, hvy]
      have hxb : f x = b := (sub_eq_zero.mp ((mul_eq_zero.mp hux0).resolve_left hu0)).symm
      have hyb : f y = b := (sub_eq_zero.mp ((mul_eq_zero.mp hvy0).resolve_left hv0)).symm
      exact (convex_convexHull ℝ _) (hx.2 hxb) (hy.2 hyb) hu hv huv
  apply subset_antisymm
  · intro x hx
    exact (convexHull_min hSC hC hx.1).2 hx.2
  · intro x hx
    refine ⟨convexHull_mono Set.inter_subset_left hx, ?_⟩
    exact linear_eq_on_affineSpan f (fun _ hy => hy.2)
      (convexHull_subset_affineSpan _ hx)
lemma vertexMean_notMem_supporting_affineSpan (f : E →ₗ[ℝ] ℝ)
    {s : Finset E} (hs : s.Nonempty) {b : ℝ}
    (hb : ∀ x ∈ s, f x ≤ b) (hp : ∃ x ∈ s, f x < b) :
    vertexMean s ∉ affineSpan ℝ {x | x ∈ s ∧ f x = b} := by
  intro hmem
  have hme : f (vertexMean s) = b :=
    linear_eq_on_affineSpan f (fun _ h => h.2) hmem
  obtain ⟨x, hx, hlt⟩ := hp
  exact (ne_of_lt hlt) ((linear_vertexMean_eq_iff f hs hb).mp hme x hx)
lemma exists_positive_ray_of_mem_convexHull_insert {S : Set E} {c x : E}
    (hx : x ∈ convexHull ℝ (insert c S)) (hxc : x ≠ c) :
    ∃ y ∈ convexHull ℝ S, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      x = c + t • (y-c) ∧ x ∈ segment ℝ c y := by
  have hS : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h] at hx
    have : x = c := by simpa using hx
    exact hxc this
  rw [convexHull_insert hS, convexJoin_singleton_left] at hx
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp hx
  have hseg := hxy
  obtain ⟨u, t, hu, ht, hut, he⟩ := hxy
  have ht0 : t ≠ 0 := by
    intro ht0
    have hu1 : u = 1 := by linarith
    apply hxc
    simpa [ht0, hu1] using he.symm
  refine ⟨y, hy, t, lt_of_le_of_ne ht (Ne.symm ht0), by linarith, ?_, hseg⟩
  rw [← he, show u = 1-t by linarith, sub_smul, one_smul, smul_sub]
  abel
public def radialBoundary {I : Type*} (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (c : E) : Set E :=
  {y | y ∈ cell a b ∧ ∃ i, a i y = b i ∧ a i c < b i}
lemma center_notMem_radialBoundary {I : Type*} (a : I → E →ₗ[ℝ] ℝ)
    (b : I → ℝ) (c : E) : c ∉ radialBoundary a b c := by
  rintro ⟨_, i, he, hi⟩
  exact (ne_of_lt hi) he
lemma cone_hull_inter {I : Type*} (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    {c : E} {S T : Set E}
    (hS : convexHull ℝ S ⊆ radialBoundary a b c)
    (hT : convexHull ℝ T ⊆ radialBoundary a b c)
    (hST : convexHull ℝ S ∩ convexHull ℝ T ⊆ convexHull ℝ (S ∩ T)) :
    convexHull ℝ (insert c S) ∩ convexHull ℝ (insert c T) =
      convexHull ℝ (insert c (S ∩ T)) := by
  apply subset_antisymm
  · intro x hx
    by_cases hxc : x = c
    · subst x
      exact subset_convexHull ℝ _ (Set.mem_insert c _)
    obtain ⟨y, hy, t, ht, _, hxy, hseg⟩ :=
      exists_positive_ray_of_mem_convexHull_insert hx.1 hxc
    obtain ⟨z, hz, u, hu, _, hxz, _⟩ :=
      exists_positive_ray_of_mem_convexHull_insert hx.2 hxc
    have hray : t • (y-c) = u • (z-c) := by
      exact add_left_cancel (hxy.symm.trans hxz)
    have hyz := (boundary_ray_unique a b (hS hy).1 (hT hz).1
      (hS hy).2 (hT hz).2 ht hu hray).2
    have hyST : y ∈ convexHull ℝ (S ∩ T) := hST ⟨hy, hyz ▸ hz⟩
    exact (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (Set.mem_insert c _))
      (convexHull_mono (Set.subset_insert c _) hyST) hseg
  · exact Set.subset_inter
      (convexHull_mono (Set.insert_subset_insert Set.inter_subset_left))
      (convexHull_mono (Set.insert_subset_insert Set.inter_subset_right))
lemma cone_hull_inter_boundary {I : Type*} (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    {c : E} {S T : Set E}
    (hS : convexHull ℝ S ⊆ radialBoundary a b c)
    (hT : convexHull ℝ T ⊆ radialBoundary a b c)
    (hST : convexHull ℝ S ∩ convexHull ℝ T ⊆ convexHull ℝ (S ∩ T)) :
    convexHull ℝ (insert c S) ∩ convexHull ℝ T = convexHull ℝ (S ∩ T) := by
  apply subset_antisymm
  · intro x hx
    have hxc : x ≠ c := by
      intro hh
      exact center_notMem_radialBoundary a b c (hh ▸ hT hx.2)
    obtain ⟨y, hy, t, ht, _, hxy, _⟩ :=
      exists_positive_ray_of_mem_convexHull_insert hx.1 hxc
    have hray : t • (y-c) = (1 : ℝ) • (x-c) := by
      rw [one_smul, hxy]
      abel
    have hyx := (boundary_ray_unique a b (hS hy).1 (hT hx.2).1
      (hS hy).2 (hT hx.2).2 ht zero_lt_one hray).2
    exact hST ⟨hyx ▸ hy, hx.2⟩
  · exact Set.subset_inter
      (convexHull_mono (Set.inter_subset_left.trans (Set.subset_insert c S)))
      (convexHull_mono Set.inter_subset_right)
lemma affineIndependent_insert {S : Set E} {c : E}
    (hS : AffineIndependent ℝ ((↑) : S → E)) (hc : c ∉ affineSpan ℝ S) :
    AffineIndependent ℝ (fun x : (insert c S : Set E) => (x : E)) := by
  let i : (insert c S : Set E) := ⟨c, Set.mem_insert c S⟩
  let f : {j : (insert c S : Set E) // j ≠ i} → S := fun j =>
    ⟨j.val.val, by
      rcases j.val.property with he | hm
      · exact False.elim (j.property (Subtype.ext he))
      · exact hm⟩
  have hf : Function.Injective f := by
    intro j k hjk
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : S => (z : E)) hjk
  have hi : AffineIndependent ℝ (fun j : {j : (insert c S : Set E) // j ≠ i} =>
      (j.val : E)) := hS.comp_embedding ⟨f, hf⟩
  apply hi.affineIndependent_of_notMem_span
  intro hmem
  apply hc
  apply affineSpan_mono ℝ (s₁ := (fun x : (insert c S : Set E) => (x : E)) '' {j | j ≠ i})
    (s₂ := S) ?_ hmem
  rintro x ⟨j, hj, rfl⟩
  exact (f ⟨j, hj⟩).property
variable [DecidableEq E]
public def coneFaces (B : Geometry.SimplicialComplex ℝ E) (c : E) : Set (Finset E) :=
  {{c}} ∪ B.faces ∪ (fun s => insert c s) '' B.faces
lemma mem_coneFaces_iff (B : Geometry.SimplicialComplex ℝ E) (c : E) (s : Finset E) :
    s ∈ coneFaces B c ↔ s = {c} ∨ s ∈ B.faces ∨ ∃ t ∈ B.faces, s = insert c t := by
  simp only [coneFaces, Set.mem_union, Set.mem_singleton_iff, Set.mem_image]
  aesop
lemma coneFaces_down_closed (B : Geometry.SimplicialComplex ℝ E) (c : E) :
    IsRelLowerSet (coneFaces B c) Finset.Nonempty := by
  intro s hs
  rw [mem_coneFaces_iff] at hs
  have hpos : s.Nonempty := by
    rcases hs with rfl | hs | ⟨t, _, rfl⟩
    · exact Finset.singleton_nonempty _
    · exact B.nonempty_of_mem_faces hs
    · exact Finset.insert_nonempty _ _
  refine ⟨hpos, ?_⟩
  intro t hts ht
  rw [mem_coneFaces_iff]
  rcases hs with rfl | hs | ⟨u, hu, rfl⟩
  · left
    exact Finset.Subset.antisymm hts (Finset.singleton_subset_iff.mpr
      (by obtain ⟨x, hx⟩ := ht; simpa only [Finset.mem_singleton.mp (hts hx)] using hx))
  · exact Or.inr (Or.inl (B.down_closed hs hts ht))
  · by_cases hct : c ∈ t
    · by_cases he : t.erase c = ∅
      · exact Or.inl ((Finset.erase_eq_empty_iff t c).mp he |>.resolve_left ht.ne_empty)
      · right; right
        refine ⟨t.erase c, B.down_closed hu ?_ (Finset.nonempty_iff_ne_empty.mpr he),
          (Finset.insert_erase hct).symm⟩
        intro x hx
        exact (Finset.mem_insert.mp (hts (Finset.mem_of_mem_erase hx))).resolve_left
          (Finset.ne_of_mem_erase hx)
    · right; left
      apply B.down_closed hu _ ht
      intro x hx
      rcases Finset.mem_insert.mp (hts hx) with rfl | hu'
      · exact False.elim (hct hx)
      · exact hu'
lemma center_mem_hull_coneFace_iff {I : Type*}
    (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (B : Geometry.SimplicialComplex ℝ E) (c : E)
    (hB : B.space ⊆ radialBoundary a b c) {s : Finset E} (hs : s ∈ coneFaces B c) :
    c ∈ convexHull ℝ (s : Set E) ↔ c ∈ s := by
  constructor
  · intro hc
    rcases (mem_coneFaces_iff B c s).mp hs with rfl | hs | ⟨t, _, rfl⟩
    · exact Finset.mem_singleton_self _
    · exact False.elim (center_notMem_radialBoundary a b c
        (hB (B.convexHull_subset_space hs hc)))
    · exact Finset.mem_insert_self _ _
  · intro hc
    exact subset_convexHull ℝ (s : Set E) hc
lemma coneFaces_inter_subset {I : Type*}
    (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (B : Geometry.SimplicialComplex ℝ E) (c : E)
    (hB : B.space ⊆ radialBoundary a b c)
    {s t : Finset E} (hs : s ∈ coneFaces B c) (ht : t ∈ coneFaces B c) :
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
      convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
  intro x hx
  by_cases hxc : x = c
  · subst x
    exact subset_convexHull ℝ _
      ⟨(center_mem_hull_coneFace_iff a b B c hB hs).mp hx.1,
       (center_mem_hull_coneFace_iff a b B c hB ht).mp hx.2⟩
  have hnotS : s ≠ {c} := by
    intro hh
    apply hxc
    simpa [hh] using hx.1
  have hnotT : t ≠ {c} := by
    intro hh
    apply hxc
    simpa [hh] using hx.2
  have hs' := ((mem_coneFaces_iff B c s).mp hs).resolve_left hnotS
  have ht' := ((mem_coneFaces_iff B c t).mp ht).resolve_left hnotT
  have hcone (u v : Finset E) (hu : u ∈ B.faces) (hv : v ∈ B.faces) :=
    cone_hull_inter a b (B.convexHull_subset_space hu |>.trans hB)
      (B.convexHull_subset_space hv |>.trans hB) (B.inter_subset_convexHull hu hv)
  have hmixed (u v : Finset E) (hu : u ∈ B.faces) (hv : v ∈ B.faces) :=
    cone_hull_inter_boundary a b (B.convexHull_subset_space hu |>.trans hB)
      (B.convexHull_subset_space hv |>.trans hB) (B.inter_subset_convexHull hu hv)
  rcases hs' with hs | ⟨u, hu, rfl⟩ <;> rcases ht' with ht | ⟨v, hv, rfl⟩
  · exact B.inter_subset_convexHull hs ht hx
  · have hh : x ∈ convexHull ℝ ((v : Set E) ∩ s) := by
      rw [← hmixed v s hv hs]
      exact ⟨by simpa only [Finset.coe_insert] using hx.2, hx.1⟩
    exact convexHull_mono (by intro y hy; exact ⟨hy.2, Finset.mem_insert_of_mem hy.1⟩) hh
  · have hh : x ∈ convexHull ℝ ((u : Set E) ∩ t) := by
      rw [← hmixed u t hu ht]
      exact ⟨by simpa only [Finset.coe_insert] using hx.1, hx.2⟩
    exact convexHull_mono (by intro y hy; exact ⟨Finset.mem_insert_of_mem hy.1, hy.2⟩) hh
  · have hh : x ∈ convexHull ℝ (insert c ((u : Set E) ∩ v)) := by
      rw [← hcone u v hu hv]
      simpa only [Finset.coe_insert] using hx
    apply convexHull_mono _ hh
    intro y hy
    rcases hy with rfl | hy
    · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
    · exact ⟨Finset.mem_insert_of_mem hy.1, Finset.mem_insert_of_mem hy.2⟩
public def coneComplex {I : Type*} (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (B : Geometry.SimplicialComplex ℝ E) (c : E)
    (hB : B.space ⊆ radialBoundary a b c)
    (hspan : ∀ s ∈ B.faces, c ∉ affineSpan ℝ (s : Set E)) :
    Geometry.SimplicialComplex ℝ E where
  faces := coneFaces B c
  isRelLowerSet_faces := coneFaces_down_closed B c
  indep := by
    intro s hs
    rcases (mem_coneFaces_iff B c s).mp hs with rfl | hs | ⟨t, ht, rfl⟩
    · exact affineIndependent_of_subsingleton ℝ _
    · exact B.indep hs
    · have hh := affineIndependent_insert (B.indep ht) (hspan t ht)
      rw [← Finset.coe_insert] at hh
      exact hh
  inter_subset_convexHull := coneFaces_inter_subset a b B c hB
lemma coneComplex_finite {I : Type*} (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (B : Geometry.SimplicialComplex ℝ E) (c : E)
    (hB : B.space ⊆ radialBoundary a b c)
    (hspan : ∀ s ∈ B.faces, c ∉ affineSpan ℝ (s : Set E))
    (hfinite : B.faces.Finite) : (coneComplex a b B c hB hspan).faces.Finite := by
  exact ((Set.finite_singleton _).union hfinite).union (hfinite.image _)
omit [DecidableEq E] in
lemma center_notMem_affineSpan_boundaryFace {I : Type*}
    (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (B : Geometry.SimplicialComplex ℝ E) (c : E)
    (hB : B.space ⊆ radialBoundary a b c)
    {s : Finset E} (hs : s ∈ B.faces) : c ∉ affineSpan ℝ (s : Set E) := by
  have hn := B.nonempty_of_mem_faces hs
  obtain ⟨_, i, hi, hic⟩ := hB (B.convexHull_subset_space hs
    (vertexMean_mem_convexHull hn))
  have hle : ∀ x ∈ s, a i x ≤ b i := fun x hx =>
    (hB (B.subset_space hs hx)).1 i
  have he := (linear_vertexMean_eq_iff (a i) hn hle).mp hi
  intro hc
  exact (ne_of_lt hic) (linear_eq_on_affineSpan (a i) he hc)
lemma mem_coneComplex_space_iff {I : Type*}
    (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (B : Geometry.SimplicialComplex ℝ E) (c : E)
    (hB : B.space ⊆ radialBoundary a b c)
    (hspan : ∀ s ∈ B.faces, c ∉ affineSpan ℝ (s : Set E)) (x : E) :
    x ∈ (coneComplex a b B c hB hspan).space ↔
      x = c ∨ ∃ y ∈ B.space, x ∈ segment ℝ c y := by
  classical
  constructor
  · intro hx
    by_cases hxc : x = c
    · exact Or.inl hxc
    right
    obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    rcases (mem_coneFaces_iff B c s).mp hs with rfl | hs | ⟨t, ht, rfl⟩
    · exact (hxc (by simpa using hx)).elim
    · exact ⟨x, B.convexHull_subset_space hs hx, right_mem_segment _ _ _⟩
    · obtain ⟨y, hy, _, _, _, _, hxy⟩ :=
        exists_positive_ray_of_mem_convexHull_insert (by simpa using hx) hxc
      exact ⟨y, B.convexHull_subset_space ht hy, hxy⟩
  · intro hh
    rcases hh with hxc | ⟨y, hy, hx⟩
    · subst x
      apply Geometry.SimplicialComplex.mem_space_iff.mpr
      exact ⟨{c}, (mem_coneFaces_iff B c {c}).mpr (Or.inl rfl), by simp⟩
    · obtain ⟨s, hs, hy⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hy
      apply Geometry.SimplicialComplex.mem_space_iff.mpr
      refine ⟨insert c s, (mem_coneFaces_iff B c _).mpr (Or.inr (Or.inr ⟨s, hs, rfl⟩)), ?_⟩
      apply (convex_convexHull ℝ (insert c s : Finset E)).segment_subset _ _ hx
      · exact subset_convexHull ℝ _ (Finset.mem_insert_self _ _)
      · exact convexHull_mono (by intro z hz; exact Finset.mem_insert_of_mem hz) hy
omit [DecidableEq E] in
lemma convex_cell {I : Type*} (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) :
    Convex ℝ (cell a b) := by
  intro x hx y hy r s hr hs hrs i
  simp only [map_add, map_smul, smul_eq_mul]
  calc
    r * a i x + s * a i y ≤ r * b i + s * b i :=
      add_le_add (mul_le_mul_of_nonneg_left (hx i) hr)
        (mul_le_mul_of_nonneg_left (hy i) hs)
    _ = b i := by rw [← add_mul, hrs, one_mul]
lemma coneComplex_space_eq_cell {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [DecidableEq V]
    {I : Type*} [Fintype I] (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hbounded : Bornology.IsBounded (cell a b))
    (B : Geometry.SimplicialComplex ℝ V) (c : V) (hc : c ∈ cell a b)
    (hB : B.space = radialBoundary a b c) :
    (coneComplex a b B c hB.subset
      (fun _ hs => center_notMem_affineSpan_boundaryFace a b B c hB.subset hs)).space
      = cell a b := by
  ext x
  rw [mem_coneComplex_space_iff]
  constructor
  · rintro (rfl | ⟨y, hy, hx⟩)
    · exact hc
    · exact (convex_cell a b).segment_subset hc (hB.subset hy).1 hx
  · intro hx
    by_cases hxc : x = c
    · exact Or.inl hxc
    obtain ⟨i, t, _, hy, hi, hic, hxy⟩ :=
      bounded_exists_ray_boundary a b hbounded hc hx hxc
    exact Or.inr ⟨c + t • (x-c), hB.symm.subset ⟨hy, i, hi, hic⟩, hxy⟩
end BassTrace.Sparse.Cuts
end OAI
end Mod_Coning

section Mod_FiniteCells
namespace OAI
namespace BassTrace.Sparse.Cuts
open Set Finset
open scoped Classical
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
section Restriction
public def restrictComplex (B : Geometry.SimplicialComplex ℝ E) (P : Set E) :
    Geometry.SimplicialComplex ℝ E where
  faces := {s | s ∈ B.faces ∧ (s : Set E) ⊆ P}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨B.nonempty_of_mem_faces hs.1, ?_⟩
    intro t hts ht
    exact ⟨B.down_closed hs.1 hts ht, fun _ hx => hs.2 (hts hx)⟩
  indep hs := B.indep hs.1
  inter_subset_convexHull hs ht := B.inter_subset_convexHull hs.1 ht.1
lemma restrictComplex_le (B : Geometry.SimplicialComplex ℝ E) (P : Set E) :
    restrictComplex B P ≤ B := fun _ hs => hs.1
lemma restrictComplex_finite (B : Geometry.SimplicialComplex ℝ E) (P : Set E)
    (hB : B.faces.Finite) : (restrictComplex B P).faces.Finite :=
  hB.subset (fun _ hs => hs.1)
lemma mem_restrict_supporting {B : Geometry.SimplicialComplex ℝ E}
    (f : E →ₗ[ℝ] ℝ) (b : ℝ) (hB : ∀ x ∈ B.space, f x ≤ b)
    {s : Finset E} (hs : s ∈ B.faces) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) (hfx : f x = b) :
    ∃ t ∈ (restrictComplex B {y | f y = b}).faces,
      t ⊆ s ∧ x ∈ convexHull ℝ (t : Set E) := by
  classical
  let t := s.filter (fun y => f y = b)
  have ht : (t : Set E) = (s : Set E) ∩ {y | f y = b} := by
    ext y
    simp [t]
  have hxt : x ∈ convexHull ℝ (t : Set E) := by
    rw [ht, ← convexHull_inter_supporting _ f b]
    · exact ⟨hx, hfx⟩
    · exact fun y hy => hB y (B.subset_space hs hy)
  have hne : t.Nonempty := by
    exact Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hxt⟩)
  refine ⟨t, ⟨B.down_closed hs (Finset.filter_subset _ _) hne, ?_⟩,
    Finset.filter_subset _ _, hxt⟩
  intro y hy
  exact (Finset.mem_filter.mp hy).2
lemma restrictComplex_space_supporting (B : Geometry.SimplicialComplex ℝ E)
    (f : E →ₗ[ℝ] ℝ) (b : ℝ) (hB : ∀ x ∈ B.space, f x ≤ b) :
    (restrictComplex B {y | f y = b}).space = B.space ∩ {y | f y = b} := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    exact ⟨B.convexHull_subset_space hs.1 hx,
      linear_eq_on_affineSpan f (fun _ hy => hs.2 hy) (convexHull_subset_affineSpan _ hx)⟩
  · rintro ⟨hx, hfx⟩
    obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨t, ht, _, hxt⟩ := mem_restrict_supporting f b hB hs hx hfx
    exact Geometry.SimplicialComplex.mem_space_iff.mpr ⟨t, ht, hxt⟩
public def glueComplex (B C : Geometry.SimplicialComplex ℝ E)
    (hcross : ∀ s ∈ B.faces, ∀ t ∈ C.faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ (t : Set E))) :
    Geometry.SimplicialComplex ℝ E where
  faces := B.faces ∪ C.faces
  isRelLowerSet_faces := by
    intro s hs
    rcases hs with hs | hs
    · exact ⟨B.nonempty_of_mem_faces hs, fun _ ht hn => Or.inl (B.down_closed hs ht hn)⟩
    · exact ⟨C.nonempty_of_mem_faces hs, fun _ ht hn => Or.inr (C.down_closed hs ht hn)⟩
  indep := by
    intro s hs
    exact hs.elim B.indep C.indep
  inter_subset_convexHull := by
    intro s t hs ht
    rcases hs with hs | hs <;> rcases ht with ht | ht
    · exact B.inter_subset_convexHull hs ht
    · exact hcross s hs t ht
    · simpa only [Set.inter_comm] using hcross t ht s hs
    · exact C.inter_subset_convexHull hs ht
lemma glueComplex_finite (B C : Geometry.SimplicialComplex ℝ E)
    (hcross : ∀ s ∈ B.faces, ∀ t ∈ C.faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ (t : Set E)))
    (hB : B.faces.Finite) (hC : C.faces.Finite) :
    (glueComplex B C hcross).faces.Finite := hB.union hC
lemma glueComplex_space (B C : Geometry.SimplicialComplex ℝ E)
    (hcross : ∀ s ∈ B.faces, ∀ t ∈ C.faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ (t : Set E))) :
    (glueComplex B C hcross).space = B.space ∪ C.space := by
  ext x
  simp only [Geometry.SimplicialComplex.mem_space_iff, Set.mem_union,
    show (glueComplex B C hcross).faces = B.faces ∪ C.faces from rfl]
  aesop
lemma cross_inter_of_supporting_agreement
    (B C : Geometry.SimplicialComplex ℝ E) (f : E →ₗ[ℝ] ℝ) (b : ℝ)
    (hB : ∀ x ∈ B.space, f x ≤ b) (hC : ∀ x ∈ C.space, b ≤ f x)
    (hcommon : restrictComplex B {x | f x = b} = restrictComplex C {x | f x = b})
    {s t : Finset E} (hs : s ∈ B.faces) (ht : t ∈ C.faces) :
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
      convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
  intro x hx
  have hfx : f x = b := le_antisymm
    (hB x (B.convexHull_subset_space hs hx.1))
    (hC x (C.convexHull_subset_space ht hx.2))
  obtain ⟨u, hu, hus, hxu⟩ := mem_restrict_supporting f b hB hs hx.1 hfx
  rw [hcommon] at hu
  have hi := C.inter_subset_convexHull hu.1 ht ⟨hxu, hx.2⟩
  apply convexHull_mono _ hi
  intro y hy
  exact ⟨hus hy.1, hy.2⟩
end Restriction
section Trace
public def RespectsSet (B : Geometry.SimplicialComplex ℝ E) (P : Set E) : Prop :=
  ∀ s ∈ B.faces, convexHull ℝ (s : Set E) ∩ P = convexHull ℝ ((s : Set E) ∩ P)
lemma restrictComplex_space_of_respects (B : Geometry.SimplicialComplex ℝ E)
    (P : Set E) (h : RespectsSet B P) :
    (restrictComplex B P).space = B.space ∩ P := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    refine ⟨B.convexHull_subset_space hs.1 hx, ?_⟩
    have he : (s : Set E) ∩ P = s := Set.inter_eq_left.mpr hs.2
    have hx' : x ∈ convexHull ℝ (s : Set E) ∩ P := by
      rw [h s hs.1, he]
      exact hx
    exact hx'.2
  · rintro ⟨hx, hxP⟩
    obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    let t := s.filter (· ∈ P)
    have ht : (t : Set E) = (s : Set E) ∩ P := by ext; simp [t]
    have hxt : x ∈ convexHull ℝ (t : Set E) := by
      rw [ht, ← h s hs]
      exact ⟨hx, hxP⟩
    have hne : t.Nonempty := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hxt⟩)
    refine Geometry.SimplicialComplex.mem_space_iff.mpr
      ⟨t, ⟨B.down_closed hs (Finset.filter_subset _ _) hne, ?_⟩, hxt⟩
    intro y hy
    exact (Finset.mem_filter.mp hy).2
lemma hull_inter_of_supporting_eq (s : Finset E) (P Q : Set E)
    (hsP : convexHull ℝ (s : Set E) ⊆ P) (f : E →ₗ[ℝ] ℝ) (b : ℝ)
    (hf : ∀ x ∈ P, f x ≤ b) (hface : P ∩ Q = P ∩ {x | f x = b}) :
    convexHull ℝ (s : Set E) ∩ Q = convexHull ℝ ((s : Set E) ∩ Q) := by
  have hiff (x : E) (hx : x ∈ P) : x ∈ Q ↔ f x = b := by
    constructor
    · intro hq
      exact (hface.subset ⟨hx, hq⟩).2
    · intro he
      exact (hface.symm.subset ⟨hx, he⟩).2
  calc
    _ = convexHull ℝ (s : Set E) ∩ {x | f x = b} := by
      ext x
      exact and_congr_right (fun hx => hiff x (hsP hx))
    _ = convexHull ℝ ((s : Set E) ∩ {x | f x = b}) :=
      convexHull_inter_supporting _ f b (fun x hx => hf x (hsP (subset_convexHull _ _ hx)))
    _ = _ := by
      congr 1
      ext x
      exact and_congr_right (fun hx => (hiff x (hsP (subset_convexHull _ _ hx))).symm)
lemma respectsSet_of_supporting_eq (B : Geometry.SimplicialComplex ℝ E)
    (P Q : Set E) (hBP : B.space ⊆ P) (f : E →ₗ[ℝ] ℝ) (b : ℝ)
    (hf : ∀ x ∈ P, f x ≤ b) (hface : P ∩ Q = P ∩ {x | f x = b}) :
    RespectsSet B Q := by
  intro s hs
  exact hull_inter_of_supporting_eq s P Q ((B.convexHull_subset_space hs).trans hBP)
    f b hf hface
lemma cross_inter_of_respects (B C : Geometry.SimplicialComplex ℝ E)
    (P : Set E) (hB : RespectsSet B P) (hC : C.space ⊆ P)
    (hcommon : restrictComplex B P ≤ C)
    {s t : Finset E} (hs : s ∈ B.faces) (ht : t ∈ C.faces) :
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
      convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
  classical
  intro x hx
  let u := s.filter (· ∈ P)
  have hu : (u : Set E) = (s : Set E) ∩ P := by ext; simp [u]
  have hxu : x ∈ convexHull ℝ (u : Set E) := by
    rw [hu, ← hB s hs]
    exact ⟨hx.1, hC (C.convexHull_subset_space ht hx.2)⟩
  have hne : u.Nonempty := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hxu⟩)
  have huB : u ∈ (restrictComplex B P).faces :=
    ⟨B.down_closed hs (Finset.filter_subset _ _) hne,
      fun _ hy => (Finset.mem_filter.mp hy).2⟩
  have hi := C.inter_subset_convexHull (hcommon huB) ht ⟨hxu, hx.2⟩
  apply convexHull_mono _ hi
  intro y hy
  exact ⟨(Finset.mem_filter.mp hy.1).1, hy.2⟩
end Trace
section GeneralBoundary
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma mem_radialBoundary_of_supporting {I : Type*} [Fintype I]
    (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) (hbounded : Bornology.IsBounded (cell a b))
    {c x : V} (hc : c ∈ cell a b) (hx : x ∈ cell a b)
    (f : V →ₗ[ℝ] ℝ) (d : ℝ) (hf : ∀ y ∈ cell a b, f y ≤ d)
    (hfc : f c < d) (hfx : f x = d) : x ∈ radialBoundary a b c := by
  have hxc : x ≠ c := by intro he; subst x; exact (ne_of_lt hfc) hfx
  obtain ⟨i, t, ht, hy, hi, hic, _⟩ := bounded_exists_ray_boundary a b hbounded hc hx hxc
  have hfy := hf _ hy
  simp only [map_add, map_smul, map_sub, smul_eq_mul, hfx] at hfy
  have ht1 : t = 1 := by nlinarith
  subst t
  simp only [one_smul, add_sub_cancel] at hi
  exact ⟨hx, i, hi, hic⟩
end GeneralBoundary
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
public def SupportingFace (Q P : Set V) : Prop :=
  ∃ (f : V →ₗ[ℝ] ℝ) (b : ℝ), (∀ x ∈ P, f x ≤ b) ∧
    Q = P ∩ {x | f x = b}
lemma SupportingFace.subset {Q P : Set V} (h : SupportingFace Q P) : Q ⊆ P := by
  obtain ⟨f, b, _, rfl⟩ := h
  exact Set.inter_subset_left
lemma supportingFace_self (P : Set V) : SupportingFace P P := by
  refine ⟨0, 0, by simp, ?_⟩
  simp
lemma linear_le_on_convexHull (s : Set V) (f : V →ₗ[ℝ] ℝ) (b : ℝ)
    (hf : ∀ x ∈ s, f x ≤ b) : ∀ x ∈ convexHull ℝ s, f x ≤ b := by
  intro x hx
  apply convexHull_min (s := s) (t := {y | f y ≤ b}) hf _ hx
  intro y hy z hz u v hu hv huv
  simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at *
  calc
    u * f y + v * f z ≤ u * b + v * b :=
      add_le_add (mul_le_mul_of_nonneg_left hy hu) (mul_le_mul_of_nonneg_left hz hv)
    _ = b := by rw [← add_mul, huv, one_mul]
lemma SupportingFace.trans_finite_hull {s : Finset V} {Q R : Set V}
    (hQ : SupportingFace Q (convexHull ℝ (s : Set V)))
    (hR : SupportingFace R Q) : SupportingFace R (convexHull ℝ (s : Set V)) := by
  classical
  obtain ⟨f, b, hf, hQ⟩ := hQ
  obtain ⟨g, d, hg, hR⟩ := hR
  have hfv (x : V) (hx : x ∈ s) : f x ≤ b := hf x (subset_convexHull ℝ _ hx)
  have hgv (x : V) (hx : x ∈ s) (he : f x = b) : g x ≤ d := by
    apply hg
    rw [hQ]
    exact ⟨subset_convexHull ℝ _ hx, he⟩
  let M : ℝ := 1 + ∑ x ∈ s, |g x - d| / (b - f x)
  let k : V →ₗ[ℝ] ℝ := M • f + g
  have hk (x : V) : k x = M * f x + g x := by simp [k]
  have hstrict (x : V) (hx : x ∈ s) (he : f x ≠ b) : k x < M*b+d := by
    have hb : 0 < b - f x := sub_pos.mpr (lt_of_le_of_ne (hfv x hx) he)
    have hterm : |g x-d| / (b-f x) ≤ ∑ y ∈ s, |g y-d| / (b-f y) :=
      Finset.single_le_sum (fun y hy => div_nonneg (abs_nonneg (g y-d)) (sub_nonneg.mpr (hfv y hy))) hx
    have hratio : |g x-d| / (b-f x) < M := by dsimp [M]; linarith
    have hm := (div_lt_iff₀ hb).mp hratio
    rw [hk]
    have hab := le_abs_self (g x-d)
    nlinarith only [hm, hab]
  have hkv (x : V) (hx : x ∈ s) : k x ≤ M*b+d := by
    by_cases he : f x = b
    · rw [hk, he]
      linarith [hgv x hx he]
    · exact (hstrict x hx he).le
  have hkeq (x : V) (hx : x ∈ s) :
      k x = M*b+d ↔ f x = b ∧ g x = d := by
    by_cases he : f x = b
    · rw [hk, he]
      constructor
      · intro hh; exact ⟨rfl, by linarith⟩
      · rintro ⟨_, rfl⟩; rfl
    · exact iff_of_false (ne_of_lt (hstrict x hx he)) (fun hh => he hh.1)
  refine ⟨k, M*b+d, linear_le_on_convexHull _ k _ hkv, ?_⟩
  have hvQ : Q = convexHull ℝ ((s : Set V) ∩ {x | f x = b}) := by
    rw [hQ, convexHull_inter_supporting _ f b hfv]
  calc
    R = convexHull ℝ ((s : Set V) ∩ {x | f x = b}) ∩ {x | g x = d} := by rw [hR, hvQ]
    _ = convexHull ℝ (((s : Set V) ∩ {x | f x = b}) ∩ {x | g x = d}) :=
      convexHull_inter_supporting _ g d (fun x hx => hgv x hx.1 hx.2)
    _ = convexHull ℝ ((s : Set V) ∩ {x | k x = M*b+d}) := by
      congr 1
      ext x
      constructor
      · rintro ⟨⟨hx, hfx⟩, hgx⟩
        exact ⟨hx, (hkeq x hx).mpr ⟨hfx, hgx⟩⟩
      · rintro ⟨hx, hkx⟩
        exact ⟨⟨hx, ((hkeq x hx).mp hkx).1⟩, ((hkeq x hx).mp hkx).2⟩
    _ = convexHull ℝ (s : Set V) ∩ {x | k x = M*b+d} :=
      (convexHull_inter_supporting _ k _ hkv).symm
lemma SupportingFace.restrict {Q P S : Set V} (h : SupportingFace Q P)
    (hSP : S ⊆ P) : SupportingFace (S ∩ Q) S := by
  obtain ⟨f, b, hf, hQ⟩ := h
  refine ⟨f, b, fun x hx => hf x (hSP hx), ?_⟩
  ext x
  rw [hQ]
  exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, hSP hx.1, hx.2⟩⟩
lemma SupportingFace.supporting_inter {Q S P : Set V}
    (hQ : SupportingFace Q P) (hS : SupportingFace S P) :
    SupportingFace (Q ∩ S) P := by
  obtain ⟨f, b, hf, hQ⟩ := hQ
  obtain ⟨g, d, hg, hS⟩ := hS
  refine ⟨f+g, b+d, fun x hx => add_le_add (hf x hx) (hg x hx), ?_⟩
  ext x
  simp only [hQ, hS, Set.mem_inter_iff, Set.mem_ofPred_eq, LinearMap.add_apply]
  constructor
  · rintro ⟨⟨hxP, hfx⟩, _, hgx⟩
    exact ⟨hxP, by rw [hfx, hgx]⟩
  · rintro ⟨hxP, hfgx⟩
    exact ⟨⟨hxP, by linarith [hf x hxP, hg x hxP]⟩,
      hxP, by linarith [hf x hxP, hg x hxP]⟩
lemma SupportingFace.eq_convexHull_subset {s : Finset V} {Q : Set V}
    (hQ : SupportingFace Q (convexHull ℝ (s : Set V))) :
    ∃ t : Finset V, t ⊆ s ∧ Q = convexHull ℝ (t : Set V) := by
  classical
  obtain ⟨f, b, hf, he⟩ := hQ
  refine ⟨s.filter (fun x => f x = b), Finset.filter_subset _ _, ?_⟩
  rw [he, convexHull_inter_supporting _ f b (fun x hx => hf x (subset_convexHull ℝ _ hx))]
  congr 1
  ext x
  simp
lemma finite_supportingFaces (s : Finset V) :
    {Q : Set V | Q.Nonempty ∧ SupportingFace Q (convexHull ℝ (s : Set V))}.Finite := by
  classical
  apply ((s.powerset.image (fun t : Finset V => convexHull ℝ (t : Set V))).finite_toSet).subset
  intro Q hQ
  obtain ⟨t, ht, rfl⟩ := hQ.2.eq_convexHull_subset
  exact Finset.mem_image_of_mem (fun t : Finset V => convexHull ℝ (t : Set V))
    (Finset.mem_powerset.mpr ht)
lemma SupportingFace.inter_of_parent_inter {s : Finset V} {P Q R S : Set V}
    (hQ : SupportingFace Q P) (hR : SupportingFace R S)
    (hPS : SupportingFace (P ∩ S) P)
    (hs : Q = convexHull ℝ (s : Set V)) : SupportingFace (Q ∩ R) Q := by
  have hQS : SupportingFace (Q ∩ S) Q := by
    have h := hPS.restrict hQ.subset
    have he : Q ∩ (P ∩ S) = Q ∩ S := by
      ext x
      exact ⟨fun hx => ⟨hx.1, hx.2.2⟩,
        fun hx => ⟨hx.1, hQ.subset hx.1, hx.2⟩⟩
    rwa [he] at h
  have hQR : SupportingFace ((Q ∩ S) ∩ R) (Q ∩ S) := hR.restrict Set.inter_subset_right
  have he : (Q ∩ S) ∩ R = Q ∩ R := by
    ext x
    exact ⟨fun hx => ⟨hx.1.1, hx.2⟩,
      fun hx => ⟨⟨hx.1, hR.subset hx.2⟩, hx.2⟩⟩
  rw [he] at hQR
  rw [hs] at hQS ⊢
  exact hQS.trans_finite_hull (by simpa only [hs] using hQR)
public structure CellData (P : Set V) where
  n : ℕ
  a : Fin n → V →ₗ[ℝ] ℝ
  b : Fin n → ℝ
  eq_cell : P = cell a b
  bounded : Bornology.IsBounded P
  center : V
  center_mem : center ∈ P
  center_support : ∀ (f : V →ₗ[ℝ] ℝ) (d : ℝ), (∀ x ∈ P, f x ≤ d) →
    f center = d → ∀ x ∈ P, f x = d
lemma cell_reindex {I J : Type*} (e : I ≃ J) (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) :
    cell (fun j => a (e.symm j)) (fun j => b (e.symm j)) = cell a b := by
  ext x
  constructor
  · intro hx i
    simpa only [Equiv.symm_apply_apply] using hx (e i)
  · intro hx j
    exact hx (e.symm j)
public noncomputable def CellData.ofPresentation {I : Type*} [Fintype I]
    (P : Set V) (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) (he : P = cell a b)
    (hb : Bornology.IsBounded P) (c : V) (hc : c ∈ P)
    (hcs : ∀ (f : V →ₗ[ℝ] ℝ) (d : ℝ), (∀ x ∈ P, f x ≤ d) →
      f c = d → ∀ x ∈ P, f x = d) : CellData P where
  n := Fintype.card I
  a := fun i => a ((Fintype.equivFin I).symm i)
  b := fun i => b ((Fintype.equivFin I).symm i)
  eq_cell := he.trans (cell_reindex (Fintype.equivFin I) a b).symm
  bounded := hb
  center := c
  center_mem := hc
  center_support := hcs
lemma vertexMean_supports {s : Finset V} (hs : s.Nonempty)
    (f : V →ₗ[ℝ] ℝ) (d : ℝ)
    (hf : ∀ x ∈ convexHull ℝ (s : Set V), f x ≤ d)
    (hc : f (vertexMean s) = d) :
    ∀ x ∈ convexHull ℝ (s : Set V), f x = d := by
  have hv := (linear_vertexMean_eq_iff f hs (fun x hx =>
    hf x (subset_convexHull ℝ _ hx))).mp hc
  intro x hx
  exact linear_eq_on_affineSpan f hv (convexHull_subset_affineSpan (s : Set V) hx)
public noncomputable def CellData.supportingFace {P Q : Set V} (p : CellData P)
    (s : Finset V) (hs : P = convexHull ℝ (s : Set V))
    (hQ : SupportingFace Q P) (hne : Q.Nonempty) : CellData Q := by
  classical
  refine Classical.choice ?_
  obtain ⟨f, d, hf, he⟩ := hQ
  let a' : Fin p.n ⊕ Bool → V →ₗ[ℝ] ℝ := Sum.elim p.a (fun j => if j then -f else f)
  let b' : Fin p.n ⊕ Bool → ℝ := Sum.elim p.b (fun j => if j then -d else d)
  have hcell : Q = cell a' b' := by
    ext x
    rw [he]
    constructor
    · rintro ⟨hx, hfx⟩ i
      change f x = d at hfx
      rcases i with i | i
      · exact (p.eq_cell ▸ hx) i
      · cases i <;> simp [a', b', hfx]
    · intro hx
      refine ⟨?_, le_antisymm (hx (Sum.inr false)) ?_⟩
      · rw [p.eq_cell]
        exact fun i => hx (Sum.inl i)
      · have hh := hx (Sum.inr true)
        simpa [a', b'] using hh
  have hQ' : SupportingFace Q (convexHull ℝ (s : Set V)) := hs ▸ ⟨f, d, hf, he⟩
  obtain ⟨t, _, ht⟩ := hQ'.eq_convexHull_subset
  have htn : t.Nonempty := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp (ht ▸ hne))
  refine ⟨CellData.ofPresentation Q a' b' hcell (p.bounded.subset ?_) (vertexMean t) ?_ ?_⟩
  · exact fun x hx => (he.subset hx).1
  · rw [ht]
    exact vertexMean_mem_convexHull htn
  · intro g c hg heq x hx
    rw [ht] at hg hx
    exact vertexMean_supports htn g c hg heq x hx
lemma CellData.center_notMem_proper_face {P Q : Set V} (p : CellData P)
    (hQ : SupportingFace Q P) (hproper : Q ≠ P) : p.center ∉ Q := by
  obtain ⟨f, d, hf, rfl⟩ := hQ
  intro hc
  apply hproper
  exact Set.inter_eq_left.mpr (fun x hx => p.center_support f d hf hc.2 x hx)
lemma CellData.face_subset_boundary {P Q : Set V} (p : CellData P)
    (hQ : SupportingFace Q P) (hproper : Q ≠ P) :
    Q ⊆ radialBoundary p.a p.b p.center := by
  obtain ⟨f, d, hf, hQ⟩ := hQ
  have hc : f p.center < d := lt_of_le_of_ne (hf _ p.center_mem) (by
    intro he
    apply hproper
    rw [hQ]
    exact Set.inter_eq_left.mpr (fun x hx => p.center_support f d hf he x hx))
  intro x hx
  have hPx : x ∈ P := (hQ.subset hx).1
  apply mem_radialBoundary_of_supporting p.a p.b
    (p.eq_cell ▸ p.bounded) (p.eq_cell ▸ p.center_mem) (p.eq_cell ▸ hPx) f d
    (by simpa only [← p.eq_cell] using hf) hc
  exact (hQ.subset hx).2
lemma CellData.boundary_mem_face {P : Set V} (p : CellData P)
    {x : V} (hx : x ∈ radialBoundary p.a p.b p.center) :
    ∃ Q, SupportingFace Q P ∧ Q ≠ P ∧ x ∈ Q := by
  obtain ⟨hxp, i, hi, hic⟩ := hx
  refine ⟨P ∩ {y | p.a i y = p.b i}, ?_, ?_, ?_⟩
  · exact ⟨p.a i, p.b i, fun y hy => (p.eq_cell ▸ hy) i, rfl⟩
  · intro he
    have hc := he.symm.subset p.center_mem
    exact (ne_of_lt hic) hc.2
  · exact ⟨p.eq_cell.symm ▸ hxp, hi⟩
public structure FiniteCellFamily (F : Finset (Set V)) : Prop where
  data : ∀ P ∈ F, Nonempty (CellData P)
  faces : ∀ P ∈ F, ∀ Q, SupportingFace Q P → Q.Nonempty → Q ∈ F
  inter : ∀ P ∈ F, ∀ Q ∈ F, SupportingFace (P ∩ Q) P
lemma FiniteCellFamily.erase_maximal {F : Finset (Set V)}
    (hF : FiniteCellFamily F) {P : Set V} (hm : Maximal (· ∈ F) P) :
    FiniteCellFamily (F.erase P) := by
  classical
  refine ⟨fun Q hQ => hF.data Q (Finset.mem_of_mem_erase hQ), ?_, ?_⟩
  · intro Q hQ R hR hne
    apply Finset.mem_erase.mpr
    refine ⟨?_, hF.faces Q (Finset.mem_of_mem_erase hQ) R hR hne⟩
    intro he
    subst R
    have hQP : Q ⊆ P := hm.2 (Finset.mem_of_mem_erase hQ) hR.subset
    exact (Finset.mem_erase.mp hQ).1 (Set.Subset.antisymm hQP hR.subset)
  · intro Q hQ R hR
    exact hF.inter Q (Finset.mem_of_mem_erase hQ) R (Finset.mem_of_mem_erase hR)
public def familySpace (F : Finset (Set V)) : Set V := {x | ∃ P ∈ F, x ∈ P}
public structure CellTriangulation (F : Finset (Set V)) where
  complex : Geometry.SimplicialComplex ℝ V
  finite : complex.faces.Finite
  space : complex.space = familySpace F
  trace : ∀ P ∈ F, RespectsSet complex P
  carrier : ∀ s ∈ complex.faces, ∃ P ∈ F, convexHull ℝ (s : Set V) ⊆ P
lemma CellTriangulation.respects_of_carrier {F : Finset (Set V)}
    (B : CellTriangulation F) (P : Set V)
    (hP : ∀ Q ∈ F, SupportingFace (Q ∩ P) Q) : RespectsSet B.complex P := by
  intro s hs
  obtain ⟨Q, hQ, hsQ⟩ := B.carrier s hs
  obtain ⟨f, b, hf, he⟩ := hP Q hQ
  exact hull_inter_of_supporting_eq s Q P hsQ f b hf he
public noncomputable def CellTriangulation.extend {F : Finset (Set V)}
    (hF : FiniteCellFamily F) {P : Set V} (hm : Maximal (· ∈ F) P)
    (B : CellTriangulation (F.erase P)) (p : CellData P) : CellTriangulation F := by
  classical
  have hBP : RespectsSet B.complex P := B.respects_of_carrier P (fun Q hQ =>
    hF.inter Q (Finset.mem_of_mem_erase hQ) P hm.1)
  let T := restrictComplex B.complex P
  have hT : T.space = radialBoundary p.a p.b p.center := by
    rw [show T.space = B.complex.space ∩ P from
      restrictComplex_space_of_respects B.complex P hBP, B.space]
    ext x
    constructor
    · rintro ⟨⟨Q, hQ, hxQ⟩, hxP⟩
      have hproper : P ∩ Q ≠ P := by
        intro he
        have hPQ : P ⊆ Q := fun y hy => (he.symm.subset hy).2
        have hQP := hm.2 (Finset.mem_of_mem_erase hQ) hPQ
        exact (Finset.mem_erase.mp hQ).1 (Set.Subset.antisymm hQP hPQ)
      exact p.face_subset_boundary
        (hF.inter P hm.1 Q (Finset.mem_of_mem_erase hQ)) hproper ⟨hxP, hxQ⟩
    · intro hx
      obtain ⟨Q, hQ, hproper, hxQ⟩ := p.boundary_mem_face hx
      exact ⟨⟨Q, Finset.mem_erase.mpr ⟨hproper, hF.faces P hm.1 Q hQ ⟨x, hxQ⟩⟩,
        hxQ⟩, hQ.subset hxQ⟩
  have hspan : ∀ s ∈ T.faces, p.center ∉ affineSpan ℝ (s : Set V) :=
    fun s hs => center_notMem_affineSpan_boundaryFace p.a p.b T p.center hT.subset hs
  let C := coneComplex p.a p.b T p.center hT.subset hspan
  have hC : C.space = P := by
    rw [p.eq_cell]
    exact coneComplex_space_eq_cell p.a p.b (p.eq_cell ▸ p.bounded)
      T p.center (p.eq_cell ▸ p.center_mem) hT
  have hTC : T ≤ C := by
    intro s hs
    exact (mem_coneFaces_iff T p.center s).mpr (Or.inr (Or.inl hs))
  have hcross : ∀ s ∈ B.complex.faces, ∀ t ∈ C.faces,
      convexHull ℝ (s : Set V) ∩ convexHull ℝ (t : Set V) ⊆
        convexHull ℝ ((s : Set V) ∩ (t : Set V)) :=
    fun _ hs _ ht => cross_inter_of_respects B.complex C P hBP hC.subset hTC hs ht
  refine ⟨glueComplex B.complex C hcross, ?_, ?_, ?_, ?_⟩
  · exact glueComplex_finite B.complex C hcross B.finite
      (coneComplex_finite p.a p.b T p.center hT.subset hspan
        (restrictComplex_finite B.complex P B.finite))
  · rw [glueComplex_space, B.space, hC]
    ext x
    constructor
    · rintro (⟨Q, hQ, hxQ⟩ | hxP)
      · exact ⟨Q, Finset.mem_of_mem_erase hQ, hxQ⟩
      · exact ⟨P, hm.1, hxP⟩
    · rintro ⟨Q, hQ, hxQ⟩
      by_cases he : Q = P
      · exact Or.inr (he ▸ hxQ)
      · exact Or.inl ⟨Q, Finset.mem_erase.mpr ⟨he, hQ⟩, hxQ⟩
  · intro Q hQ s hs
    rcases hs with hs | hs
    · by_cases he : Q = P
      · exact he ▸ hBP s hs
      · exact B.trace Q (Finset.mem_erase.mpr ⟨he, hQ⟩) s hs
    · obtain ⟨f, b, hf, he⟩ := hF.inter P hm.1 Q hQ
      exact respectsSet_of_supporting_eq C P Q hC.subset f b hf he s hs
  · intro s hs
    rcases hs with hs | hs
    · obtain ⟨Q, hQ, hsQ⟩ := B.carrier s hs
      exact ⟨Q, Finset.mem_of_mem_erase hQ, hsQ⟩
    · exact ⟨P, hm.1, (C.convexHull_subset_space hs).trans hC.subset⟩
open scoped Classical
lemma CellTriangulation.mem_extend_faces {F : Finset (Set V)}
    (hF : FiniteCellFamily F) {P : Set V} (hm : Maximal (· ∈ F) P)
    (B : CellTriangulation (F.erase P)) (p : CellData P) (s : Finset V) :
    s ∈ (B.extend hF hm p).complex.faces ↔
      s ∈ B.complex.faces ∨ s = {p.center} ∨
        ∃ t ∈ B.complex.faces, (t : Set V) ⊆ P ∧ s = insert p.center t := by
  classical
  change s ∈ B.complex.faces ∨ s ∈ coneFaces (restrictComplex B.complex P) p.center ↔ _
  rw [mem_coneFaces_iff]
  constructor
  · rintro (hs | hs | hs | ⟨t, ht, rfl⟩)
    · exact Or.inl hs
    · exact Or.inr (Or.inl hs)
    · exact Or.inl hs.1
    · exact Or.inr (Or.inr ⟨t, ht.1, ht.2, rfl⟩)
  · rintro (hs | hs | ⟨t, ht, htP, rfl⟩)
    · exact Or.inl hs
    · exact Or.inr (Or.inl hs)
    · exact Or.inr (Or.inr (Or.inr ⟨t, ⟨ht, htP⟩, rfl⟩))
lemma CellData.center_mem_iff_subset {P Q : Set V} (p : CellData Q)
    (h : SupportingFace (Q ∩ P) Q) : p.center ∈ P ↔ Q ⊆ P := by
  constructor
  · intro hp
    obtain ⟨f, d, hf, he⟩ := h
    have hc := he.subset ⟨p.center_mem, hp⟩
    intro x hx
    exact (he.symm.subset ⟨hx, p.center_support f d hf hc.2 x hx⟩).2
  · intro h
    exact h p.center_mem
public noncomputable def chainFaces (F : Finset (Set V)) (c : Set V → V) : Set (Finset V) :=
  {s | ∃ t : Finset (Set V), t.Nonempty ∧ t ⊆ F ∧
      (t : Set (Set V)).Pairwise (fun P Q => P ⊆ Q ∨ Q ⊆ P) ∧ s = t.image c}
omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
lemma mem_chainFaces_erase_subset {F : Finset (Set V)} {P : Set V}
    {c : Set V → V} {s : Finset V} (hs : s ∈ chainFaces (F.erase P) c) :
    s ∈ chainFaces F c := by
  classical
  obtain ⟨t, hne, hsub, hchain, he⟩ := hs
  exact ⟨t, hne, hsub.trans (Finset.erase_subset _ _), hchain, he⟩
omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
lemma chainFaces_maximal {F : Finset (Set V)} {P : Set V}
    (hm : Maximal (· ∈ F) P) (c : Set V → V)
    (hc : ∀ Q ∈ F, c Q ∈ P ↔ Q ⊆ P) (s : Finset V) :
    s ∈ chainFaces F c ↔ s ∈ chainFaces (F.erase P) c ∨
      s = {c P} ∨ ∃ t ∈ chainFaces (F.erase P) c,
        (t : Set V) ⊆ P ∧ s = insert (c P) t := by
  classical
  constructor
  · rintro ⟨t, hne, hsub, hchain, rfl⟩
    by_cases hP : P ∈ t
    · have hQP (Q : Set V) (hQ : Q ∈ t) : Q ⊆ P := by
        by_cases he : Q = P
        · exact he ▸ Set.Subset.refl _
        · rcases hchain hQ hP he with h | h
          · exact h
          · exact hm.2 (hsub hQ) h
      by_cases hempty : t.erase P = ∅
      · right; left
        have ht : t = {P} := by
          ext Q
          simp only [Finset.mem_singleton]
          constructor
          · intro hQ
            by_contra hn
            have hh : Q ∈ t.erase P := Finset.mem_erase.mpr ⟨hn, hQ⟩
            rw [hempty] at hh
            exact Finset.notMem_empty Q hh
          · rintro rfl; exact hP
        simp [ht]
      · right; right
        refine ⟨(t.erase P).image c, ?_, ?_, ?_⟩
        · exact ⟨t.erase P, Finset.nonempty_iff_ne_empty.mpr hempty,
            fun Q hQ => Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hQ).1, hsub (Finset.mem_of_mem_erase hQ)⟩,
            hchain.mono (Finset.erase_subset _ _), rfl⟩
        · intro x hx
          obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hx
          exact (hc Q (hsub (Finset.mem_of_mem_erase hQ))).mpr
            (hQP Q (Finset.mem_of_mem_erase hQ))
        · rw [← Finset.image_insert, Finset.insert_erase hP]
    · left
      exact ⟨t, hne, fun Q hQ => Finset.mem_erase.mpr
        ⟨fun he => hP (he ▸ hQ), hsub hQ⟩, hchain, rfl⟩
  · rintro (hs | rfl | ⟨s, ⟨t, hne, hsub, hchain, rfl⟩, hcorn, rfl⟩)
    · exact mem_chainFaces_erase_subset hs
    · exact ⟨{P}, Finset.singleton_nonempty _, by simpa using hm.1,
        by simp, by simp⟩
    · refine ⟨insert P t, Finset.insert_nonempty _ _, ?_, ?_, by simp⟩
      · intro Q hQ
        rcases Finset.mem_insert.mp hQ with rfl | hQ
        · exact hm.1
        · exact Finset.mem_of_mem_erase (hsub hQ)
      · rw [Finset.coe_insert, Set.pairwise_insert]
        refine ⟨hchain, ?_⟩
        intro Q hQ _
        have hQF := Finset.mem_of_mem_erase (hsub hQ)
        have hQP := (hc Q hQF).mp (hcorn (Finset.mem_image_of_mem c hQ))
        exact ⟨Or.inr hQP, Or.inl hQP⟩
theorem exists_cellTriangulation (F : Finset (Set V)) (hF : FiniteCellFamily F) :
    Nonempty (CellTriangulation F) := by
  classical
  revert hF
  refine F.strongInductionOn ?_
  intro F ih hF
  by_cases hne : F.Nonempty
  · obtain ⟨P, hm⟩ := Finset.exists_maximal hne
    obtain ⟨B⟩ := ih (F.erase P) (Finset.erase_ssubset hm.1) (hF.erase_maximal hm)
    exact ⟨B.extend hF hm (hF.data P hm.1).some⟩
  · have he : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst F
    refine ⟨⟨⊥, ?_, ?_, ?_, ?_⟩⟩
    · simp [Geometry.SimplicialComplex.faces_bot]
    · ext x
      simp [familySpace, Geometry.SimplicialComplex.space_bot]
    · simp
    · simp [Geometry.SimplicialComplex.faces_bot]
theorem exists_cellTriangulation_chains (F : Finset (Set V))
    (hF : FiniteCellFamily F) (c : Set V → V)
    (hcenters : ∀ P ∈ F, ∃ p : CellData P, p.center = c P) :
    ∃ B : CellTriangulation F, B.complex.faces = chainFaces F c := by
  classical
  revert hF hcenters
  refine F.strongInductionOn ?_
  intro F ih hF hcenters
  by_cases hne : F.Nonempty
  · obtain ⟨P, hm⟩ := Finset.exists_maximal hne
    obtain ⟨B, hB⟩ := ih (F.erase P) (Finset.erase_ssubset hm.1)
      (hF.erase_maximal hm) (fun Q hQ => hcenters Q (Finset.mem_of_mem_erase hQ))
    obtain ⟨p, hp⟩ := hcenters P hm.1
    refine ⟨B.extend hF hm p, ?_⟩
    ext s
    rw [CellTriangulation.mem_extend_faces, hB, hp]
    exact (chainFaces_maximal hm c (fun Q hQ => by
      obtain ⟨q, hq⟩ := hcenters Q hQ
      rw [← hq]
      exact q.center_mem_iff_subset (hF.inter Q hQ P hm.1)) s).symm
  · have he : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst F
    let B : CellTriangulation (∅ : Finset (Set V)) := {
      complex := ⊥
      finite := by simp [Geometry.SimplicialComplex.faces_bot]
      space := by ext x; simp [familySpace, Geometry.SimplicialComplex.space_bot]
      trace := by simp
      carrier := by simp [Geometry.SimplicialComplex.faces_bot] }
    refine ⟨B, ?_⟩
    ext s
    simp only [B, Geometry.SimplicialComplex.faces_bot, Set.mem_empty_iff_false,
      false_iff]
    rintro ⟨t, ht, htF, _⟩
    have ht0 : t = ∅ := Finset.subset_empty.mp htF
    exact ht.ne_empty ht0
theorem exists_cellTriangulation_parents (A : Finset (Set V))
    (hdata : ∀ P ∈ A, Nonempty (CellData P))
    (hvertices : ∀ P ∈ A, ∃ s : Finset V, P = convexHull ℝ (s : Set V))
    (hinter : ∀ P ∈ A, ∀ Q ∈ A, SupportingFace (P ∩ Q) P) :
    Nonempty (CellTriangulation A) := by
  classical
  have hfin : (⋃ P ∈ (A : Set (Set V)),
      {Q : Set V | Q.Nonempty ∧ SupportingFace Q P}).Finite := by
    apply A.finite_toSet.biUnion
    intro P hP
    obtain ⟨s, hs⟩ := hvertices P hP
    rw [hs]
    exact finite_supportingFaces s
  let F := hfin.toFinset
  have hmem (Q : Set V) : Q ∈ F ↔ ∃ P ∈ A, Q.Nonempty ∧ SupportingFace Q P := by
    simp only [F, Set.Finite.mem_toFinset, Set.mem_iUnion, Finset.mem_coe, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨P, hP, hQ⟩; exact ⟨P, hP, hQ⟩
    · rintro ⟨P, hP, hQ⟩; exact ⟨P, hP, hQ⟩
  have hsubset : A ⊆ F := by
    intro P hP
    apply (hmem P).mpr
    obtain ⟨p⟩ := hdata P hP
    exact ⟨P, hP, ⟨p.center, p.center_mem⟩, supportingFace_self P⟩
  have hF : FiniteCellFamily F := by
    refine ⟨?_, ?_, ?_⟩
    · intro Q hQ
      obtain ⟨P, hP, hne, hQP⟩ := (hmem Q).mp hQ
      obtain ⟨p⟩ := hdata P hP
      obtain ⟨s, hs⟩ := hvertices P hP
      exact ⟨p.supportingFace s hs hQP hne⟩
    · intro Q hQ R hRQ hne
      obtain ⟨P, hP, _, hQP⟩ := (hmem Q).mp hQ
      obtain ⟨s, hs⟩ := hvertices P hP
      apply (hmem R).mpr
      refine ⟨P, hP, hne, ?_⟩
      rw [hs] at hQP ⊢
      exact hQP.trans_finite_hull hRQ
    · intro Q hQ R hR
      obtain ⟨P, hP, _, hQP⟩ := (hmem Q).mp hQ
      obtain ⟨S, hS, _, hRS⟩ := (hmem R).mp hR
      obtain ⟨s, hs⟩ := hvertices P hP
      obtain ⟨t, _, ht⟩ := (hs ▸ hQP).eq_convexHull_subset
      exact hQP.inter_of_parent_inter hRS (hinter P hP S hS) ht
  obtain ⟨B⟩ := exists_cellTriangulation F hF
  refine ⟨⟨B.complex, B.finite, ?_, fun P hP => B.trace P (hsubset hP), ?_⟩⟩
  · rw [B.space]
    ext x
    constructor
    · rintro ⟨Q, hQ, hxQ⟩
      obtain ⟨P, hP, _, hQP⟩ := (hmem Q).mp hQ
      exact ⟨P, hP, hQP.subset hxQ⟩
    · rintro ⟨P, hP, hxP⟩
      exact ⟨P, hsubset hP, hxP⟩
  · intro s hs
    obtain ⟨Q, hQ, hsQ⟩ := B.carrier s hs
    obtain ⟨P, hP, _, hQP⟩ := (hmem Q).mp hQ
    exact ⟨P, hP, hsQ.trans hQP.subset⟩
end BassTrace.Sparse.Cuts
end OAI
end Mod_FiniteCells

section Mod_CellTriangulation
namespace OAI
namespace BassTrace.Sparse.Cuts
open Set Finset
open scoped Classical
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
section CellVertices
open Filter
open scoped Topology
variable {I : Type*} [Fintype I]
public noncomputable def activeConstraints (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (x : E) : Finset I :=
  Finset.univ.filter fun i => a i x = b i
lemma mem_activeConstraints (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (x : E) (i : I) :
    i ∈ activeConstraints a b x ↔ a i x = b i := by
  classical
  simp [activeConstraints]
lemma exists_extrapolate_mem
    (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) {x y : E}
    (hx : x ∈ cell a b)
    (hactive : activeConstraints a b x = activeConstraints a b y) :
    ∃ t : ℝ, 0 < t ∧ x + t • (x - y) ∈ cell a b := by
  have hi (i : I) : ∀ᶠ t : ℝ in 𝓝 0, a i (x + t • (x - y)) ≤ b i := by
    by_cases h : a i x = b i
    · have hyi : a i y = b i := by
        rw [← mem_activeConstraints, ← hactive, mem_activeConstraints]
        exact h
      filter_upwards [] with t
      simp only [map_add, map_smul, map_sub, smul_eq_mul, h, hyi, sub_self,
        mul_zero, add_zero, le_refl]
    · have hlt : a i x < b i := lt_of_le_of_ne (hx i) h
      have hc : Continuous (fun t : ℝ => a i x + t * (a i x - a i y)) := by fun_prop
      have he : ∀ᶠ t : ℝ in 𝓝 0, a i x + t * (a i x - a i y) < b i :=
        hc.continuousAt.eventually (gt_mem_nhds (by simpa using hlt))
      filter_upwards [he] with t ht
      simpa only [map_add, map_smul, map_sub, smul_eq_mul] using ht.le
  have hall : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, a i (x + t • (x - y)) ≤ b i :=
    Filter.eventually_all.mpr hi
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨δ / 2, by positivity, hball ?_⟩
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero]
  rw [abs_of_pos (by positivity : 0 < δ / 2)]
  linarith
lemma activeConstraints_injOn_extremePoints
    (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) :
    Set.InjOn (activeConstraints a b) ((cell a b).extremePoints ℝ) := by
  intro x hx y hy hactive
  obtain ⟨t, ht, hz⟩ := exists_extrapolate_mem a b hx.1 hactive
  have hsum : t + 1 ≠ 0 := by positivity
  have hseg : x ∈ openSegment ℝ y (x + t • (x - y)) := by
    apply mem_openSegment_iff_div.mpr
    refine ⟨t, 1, ht, by norm_num, ?_⟩
    simp only [smul_add, smul_sub, smul_smul]
    rw [show 1 / (t + 1) * t = t / (t + 1) by ring]
    calc
      _ = (1 / (t + 1) + t / (t + 1)) • x := by module
      _ = x := by rw [← add_div, add_comm 1 t, div_self hsum, one_smul]
  exact (hx.2 hy.1 hz hseg).symm
lemma finite_extremePoints_cell
    (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) :
    ((cell a b).extremePoints ℝ).Finite := by
  classical
  exact Set.Finite.of_injOn (t := Set.univ) (Set.mapsTo_univ _ _)
    (activeConstraints_injOn_extremePoints a b) Set.finite_univ
public noncomputable def polyhedronVertices (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) : Finset E :=
  (finite_extremePoints_cell a b).toFinset
@[simp] lemma mem_polyhedronVertices
    (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (x : E) :
    x ∈ polyhedronVertices a b ↔ x ∈ (cell a b).extremePoints ℝ :=
  Set.Finite.mem_toFinset _
variable [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
lemma exists_extreme_maximizer {s : Set E} (hs : IsCompact s) (hne : s.Nonempty)
    (f : E →L[ℝ] ℝ) :
    ∃ x ∈ s.extremePoints ℝ, ∀ y ∈ s, f y ≤ f x := by
  obtain ⟨x, hx, hxmax⟩ := hs.exists_isMaxOn hne f.continuous.continuousOn
  have hex : IsExposed ℝ s {x ∈ s | ∀ y ∈ s, f y ≤ f x} := fun _ => ⟨f, rfl⟩
  obtain ⟨z, hz⟩ := (hex.isCompact hs).extremePoints_nonempty ⟨x, hx, hxmax⟩
  exact ⟨z, hex.isExtreme.extremePoints_subset_extremePoints hz, hz.1.2⟩
lemma exists_vertex_maximizer (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hc : IsCompact (cell a b))
    (hne : (cell a b).Nonempty) (f : E →L[ℝ] ℝ) :
    ∃ x ∈ polyhedronVertices a b, ∀ y ∈ cell a b, f y ≤ f x := by
  simpa only [mem_polyhedronVertices] using exists_extreme_maximizer hc hne f
lemma cell_eq_convexHull_vertices
    (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hc : IsCompact (cell a b)) :
    cell a b = convexHull ℝ (polyhedronVertices a b : Set E) := by
  have hv : Convex ℝ (cell a b) := by
    intro x hx y hy r s hr hs hrs i
    simp only [map_add, map_smul, smul_eq_mul]
    calc
      r * a i x + s * a i y ≤ r * b i + s * b i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i) hr)
          (mul_le_mul_of_nonneg_left (hy i) hs)
      _ = b i := by rw [← add_mul, hrs, one_mul]
  have he : (polyhedronVertices a b : Set E) =
      (cell a b).extremePoints ℝ := by
    ext x
    exact mem_polyhedronVertices a b x
  have h := closure_convexHull_extremePoints hc hv
  rw [← he, ((polyhedronVertices a b).finite_toSet.isClosed_convexHull (𝕜 := ℝ)).closure_eq] at h
  exact h.symm
end CellVertices
section Arrangements
variable {V I J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype I] [Fintype J]
omit [Fintype I] in
lemma isClosed_cell (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) : IsClosed (cell a b) := by
  have he : cell a b = ⋂ i, {x | a i x ≤ b i} := by ext x; simp [cell]
  rw [he]
  exact isClosed_iInter fun i => isClosed_le (a i).continuous_of_finiteDimensional continuous_const
lemma cell_eq_convexHull_of_bounded (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hb : Bornology.IsBounded (cell a b)) :
    cell a b = convexHull ℝ (polyhedronVertices a b : Set V) :=
  cell_eq_convexHull_vertices a b (Metric.isCompact_of_isClosed_isBounded (isClosed_cell a b) hb)
public noncomputable def CellData.ofBounded (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hb : Bornology.IsBounded (cell a b)) (hne : (cell a b).Nonempty) :
    CellData (cell a b) := by
  have he := cell_eq_convexHull_of_bounded a b hb
  have hvn : (polyhedronVertices a b).Nonempty :=
    Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp (he ▸ hne))
  exact CellData.ofPresentation _ a b rfl hb (vertexMean (polyhedronVertices a b))
    (he ▸ vertexMean_mem_convexHull hvn) (fun f d hf hc x hx =>
      vertexMean_supports hvn f d (he ▸ hf) hc x (he ▸ hx))
public def signedForm (a : J → V →ₗ[ℝ] ℝ) (s : J → Bool) (j : J) : V →ₗ[ℝ] ℝ :=
  if s j then a j else -a j
public def signedBound (b : J → ℝ) (s : J → Bool) (j : J) : ℝ :=
  if s j then b j else -b j
public def cutCell (P : Set V) (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ)
    (s : J → Bool) : Set V := P ∩ cell (signedForm a s) (signedBound b s)
lemma cutCell_nonempty_data {P : Set V} (p : CellData P)
    (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ) (s : J → Bool)
    (hne : (cutCell P a b s).Nonempty) :
    Nonempty (CellData (cutCell P a b s)) ∧
    ∃ v : Finset V, cutCell P a b s = convexHull ℝ (v : Set V) := by
  let a' : Fin p.n ⊕ J → V →ₗ[ℝ] ℝ := Sum.elim p.a (signedForm a s)
  let b' : Fin p.n ⊕ J → ℝ := Sum.elim p.b (signedBound b s)
  have he : cutCell P a b s = cell a' b' := by
    ext x
    constructor
    · rintro ⟨hx, hy⟩ i
      cases i with
      | inl i => exact (p.eq_cell ▸ hx) i
      | inr j => exact hy j
    · intro hx
      exact ⟨p.eq_cell.symm ▸ (show x ∈ cell p.a p.b from fun i => hx (Sum.inl i)),
        fun j => hx (Sum.inr j)⟩
  have hb : Bornology.IsBounded (cell a' b') :=
    he ▸ p.bounded.subset Set.inter_subset_left
  exact ⟨⟨he ▸ CellData.ofBounded a' b' hb (he ▸ hne)⟩,
    polyhedronVertices a' b', he.trans (cell_eq_convexHull_of_bounded a' b' hb)⟩
omit [FiniteDimensional ℝ V] in
lemma cutCell_inter_supporting (P : Set V) (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ)
    (s t : J → Bool) : SupportingFace (cutCell P a b s ∩ cutCell P a b t)
      (cutCell P a b s) := by
  classical
  let T : Finset J := Finset.univ.filter fun j => s j ≠ t j
  let f : V →ₗ[ℝ] ℝ := ∑ j ∈ T, signedForm a s j
  let d : ℝ := ∑ j ∈ T, signedBound b s j
  have hle {x : V} (hx : x ∈ cutCell P a b s) : f x ≤ d := by
    simp only [f, LinearMap.sum_apply]
    exact Finset.sum_le_sum fun j _ => hx.2 j
  have heq {x : V} (hx : x ∈ cutCell P a b s) :
      f x = d ↔ ∀ j ∈ T, signedForm a s j x = signedBound b s j := by
    simp only [f, d, LinearMap.sum_apply]
    exact Finset.sum_eq_sum_iff_of_le (fun j _ => hx.2 j)
  refine ⟨f, d, fun _ hx => hle hx, ?_⟩
  ext x
  constructor
  · rintro ⟨hxs, hxt⟩
    refine ⟨hxs, (heq hxs).mpr ?_⟩
    intro j hj
    have hst : s j ≠ t j := (Finset.mem_filter.mp hj).2
    have hs := hxs.2 j
    have ht := hxt.2 j
    cases hs' : s j <;> cases ht' : t j <;>
      simp only [hs', ht', signedForm, signedBound, Bool.false_eq_true, ↓reduceIte,
        LinearMap.neg_apply, ne_eq, not_true_eq_false] at hst hs ht ⊢ <;> linarith
  · rintro ⟨hxs, hfx⟩
    refine ⟨hxs, hxs.1, ?_⟩
    intro j
    by_cases hst : s j = t j
    · simpa only [signedForm, signedBound, ← hst] using hxs.2 j
    · have hjeq := (heq hxs).mp hfx j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hst⟩)
      cases hs' : s j <;> cases ht' : t j <;>
        simp only [hs', ht', signedForm, signedBound, Bool.false_eq_true, ↓reduceIte,
          LinearMap.neg_apply, not_true_eq_false] at hst hjeq ⊢ <;> linarith
omit [Fintype J] [FiniteDimensional ℝ V] in
lemma cutCell_cover (P : Set V) (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ) :
    P = ⋃ s : J → Bool, cutCell P a b s := by
  classical
  ext x
  constructor
  · intro hx
    apply Set.mem_iUnion.mpr
    refine ⟨fun j => decide (a j x ≤ b j), hx, ?_⟩
    intro j
    by_cases h : a j x ≤ b j
    · simp [signedForm, signedBound, h]
    · simp only [signedForm, signedBound, h, decide_false, Bool.false_eq_true,
        ↓reduceIte, LinearMap.neg_apply]
      linarith
  · intro hx
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hx
    exact hs.1
end Arrangements
section ArrangementTriangulation
variable {V J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype J]
omit [FiniteDimensional ℝ V] in
lemma SupportingFace.inter_restrict {P Q S : Set V}
    (h : SupportingFace (P ∩ Q) P) (hSP : S ⊆ P) : SupportingFace (S ∩ Q) S := by
  have hh := h.restrict hSP
  convert hh using 1
  ext x
  exact ⟨fun hx => ⟨hx.1, hSP hx.1, hx.2⟩, fun hx => ⟨hx.1, hx.2.2⟩⟩
omit [FiniteDimensional ℝ V] in
lemma cutCell_inter_parents_supporting {P Q : Set V}
    (hPQ : SupportingFace (P ∩ Q) P) (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ)
    (s t : J → Bool) : SupportingFace
      (cutCell P a b s ∩ cutCell Q a b t) (cutCell P a b s) := by
  have hQ := hPQ.inter_restrict (show cutCell P a b s ⊆ P from Set.inter_subset_left)
  have hT := cutCell_inter_supporting P a b s t
  have hh := hQ.supporting_inter hT
  convert hh using 1
  ext x
  simp only [cutCell, Set.mem_inter_iff]
  tauto
public noncomputable def cutParents (A : Finset (Set V))
    (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ) : Finset (Set V) := by
  classical
  exact ((A ×ˢ Finset.univ).image (fun ps : Set V × (J → Bool) => cutCell ps.1 a b ps.2)).filter
    Set.Nonempty
omit [FiniteDimensional ℝ V] in
lemma mem_cutParents (A : Finset (Set V)) (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ)
    (Q : Set V) : Q ∈ cutParents A a b ↔
      ∃ P ∈ A, ∃ s : J → Bool, Q = cutCell P a b s ∧ Q.Nonempty := by
  classical
  simp only [cutParents, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨⟨P, s, hP, he⟩, hne⟩
    exact ⟨P, hP, s, he.symm, hne⟩
  · rintro ⟨P, hP, s, he, hne⟩
    exact ⟨⟨P, s, hP, he.symm⟩, hne⟩
theorem exists_cutTriangulation (A : Finset (Set V))
    (hdata : ∀ P ∈ A, Nonempty (CellData P))
    (hinter : ∀ P ∈ A, ∀ Q ∈ A, SupportingFace (P ∩ Q) P)
    (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ) :
    ∃ B : CellTriangulation A,
      ∀ P ∈ A, ∀ s : J → Bool, RespectsSet B.complex (cutCell P a b s) := by
  classical
  let C := cutParents A a b
  have hCdata : ∀ Q ∈ C, Nonempty (CellData Q) := by
    intro Q hQ
    obtain ⟨P, hP, s, rfl, hne⟩ := (mem_cutParents A a b Q).mp hQ
    obtain ⟨p⟩ := hdata P hP
    exact (cutCell_nonempty_data p a b s hne).1
  have hCvertices : ∀ Q ∈ C, ∃ v : Finset V, Q = convexHull ℝ (v : Set V) := by
    intro Q hQ
    obtain ⟨P, hP, s, rfl, hne⟩ := (mem_cutParents A a b Q).mp hQ
    obtain ⟨p⟩ := hdata P hP
    exact (cutCell_nonempty_data p a b s hne).2
  have hCinter : ∀ Q ∈ C, ∀ R ∈ C, SupportingFace (Q ∩ R) Q := by
    intro Q hQ R hR
    obtain ⟨P, hP, s, rfl, _⟩ := (mem_cutParents A a b Q).mp hQ
    obtain ⟨P', hP', t, rfl, _⟩ := (mem_cutParents A a b R).mp hR
    exact cutCell_inter_parents_supporting (hinter P hP P' hP') a b s t
  obtain ⟨B⟩ := exists_cellTriangulation_parents C hCdata hCvertices hCinter
  have hspace : familySpace C = familySpace A := by
    ext x
    constructor
    · rintro ⟨Q, hQ, hxQ⟩
      obtain ⟨P, hP, s, rfl, _⟩ := (mem_cutParents A a b Q).mp hQ
      exact ⟨P, hP, hxQ.1⟩
    · rintro ⟨P, hP, hxP⟩
      obtain ⟨s, hs⟩ := Set.mem_iUnion.mp ((cutCell_cover P a b).subset hxP)
      exact ⟨cutCell P a b s, (mem_cutParents A a b _).mpr ⟨P, hP, s, rfl, x, hs⟩, hs⟩
  have htrace : ∀ P ∈ A, RespectsSet B.complex P := by
    intro P hP
    apply B.respects_of_carrier
    intro Q hQ
    obtain ⟨P', hP', s, rfl, _⟩ := (mem_cutParents A a b Q).mp hQ
    exact (hinter P' hP' P hP).inter_restrict Set.inter_subset_left
  have hcarrier : ∀ s ∈ B.complex.faces,
      ∃ P ∈ A, convexHull ℝ (s : Set V) ⊆ P := by
    intro s hs
    obtain ⟨Q, hQ, hsQ⟩ := B.carrier s hs
    obtain ⟨P, hP, t, rfl, _⟩ := (mem_cutParents A a b Q).mp hQ
    exact ⟨P, hP, hsQ.trans Set.inter_subset_left⟩
  refine ⟨⟨B.complex, B.finite, B.space.trans hspace, htrace, hcarrier⟩, ?_⟩
  intro P hP s
  by_cases hne : (cutCell P a b s).Nonempty
  · exact B.trace _ ((mem_cutParents A a b _).mpr ⟨P, hP, s, rfl, hne⟩)
  · have he : cutCell P a b s = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    intro t ht
    simp [he]
end ArrangementTriangulation
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]
omit [FiniteDimensional ℝ V] in
lemma affine_decomp_apply (f : V →ᵃ[ℝ] ℝ) (x : V) : f x = f.linear x + f 0 := by
  exact congrFun f.decomp x
theorem simplex_has_cellData (s : Finset V) (hs : s.Nonempty)
    (hi : AffineIndependent ℝ ((↑) : s → V)) :
    Nonempty (CellData (convexHull ℝ (s : Set V))) := by
  classical
  obtain ⟨t, hst, htind, httop⟩ :=
    exists_subset_affineIndependent_affineSpan_eq_top hi
  let B : AffineBasis t ℝ V := ⟨Subtype.val, htind, by simpa using httop⟩
  let : Finite t := B.finite
  let : Fintype t := Fintype.ofFinite t
  have htf : t.Finite := B.finite
  let v : Finset V := htf.toFinset
  have hv : (v : Set V) = t := htf.coe_toFinset
  have hBrange : Set.range B = t := Subtype.range_coe
  let a : t → V →ₗ[ℝ] ℝ := fun i => -(B.coord i).linear
  let b : t → ℝ := fun i => B.coord i 0
  have hfull : convexHull ℝ (v : Set V) = cell a b := by
    have he : convexHull ℝ (v : Set V) = convexHull ℝ (Set.range B) :=
      congrArg (convexHull ℝ) (hv.trans hBrange.symm)
    rw [he, B.convexHull_eq_nonneg_coord]
    ext x
    constructor
    · intro hx i
      have hd := affine_decomp_apply (B.coord i) x
      have hc := hx i
      change -(B.coord i).linear x ≤ B.coord i 0
      linarith
    · intro hx i
      have hd := affine_decomp_apply (B.coord i) x
      have hc : -(B.coord i).linear x ≤ B.coord i 0 := hx i
      linarith
  have hfull_ne : (cell a b).Nonempty := by
    apply hfull ▸ ((convexHull_nonempty_iff).mpr ?_)
    obtain ⟨x, hx⟩ := hs
    exact ⟨x, by rw [hv]; exact hst hx⟩
  have hbounded : Bornology.IsBounded (cell a b) := by
    rw [← hfull]
    exact (v.finite_toSet.isCompact_convexHull ℝ).isBounded
  let p : CellData (convexHull ℝ (v : Set V)) :=
    hfull ▸ CellData.ofBounded a b hbounded hfull_ne
  let S : Finset t := Finset.univ.filter fun i => (i : V) ∈ s
  let f : V →ᵃ[ℝ] ℝ := ∑ i ∈ S, B.coord i
  have hf_basis (i : t) : f (B i) = if (i : V) ∈ s then 1 else 0 := by
    have hsum (T : Finset t) : (∑ j ∈ T, B.coord j) (B i) =
        ∑ j ∈ T, B.coord j (B i) := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert j T hj ih => simp [Finset.sum_insert hj, ih]
    rw [hsum]
    simp only [B.coord_apply]
    simp [S]
  have hle : ∀ x ∈ (v : Set V), f.linear x ≤ 1-f 0 := by
    intro x hx
    have hxt : x ∈ t := hv ▸ hx
    have hh := hf_basis ⟨x, hxt⟩
    have hd := affine_decomp_apply f x
    change f x = if x ∈ s then 1 else 0 at hh
    split_ifs at hh <;> linarith
  have he : (v : Set V) ∩ {x | f.linear x = 1-f 0} = (s : Set V) := by
    ext x
    constructor
    · rintro ⟨hx, he⟩
      have hxt : x ∈ t := hv ▸ hx
      have hh := hf_basis ⟨x, hxt⟩
      have hd := affine_decomp_apply f x
      change f x = if x ∈ s then 1 else 0 at hh
      by_contra hxs
      change x ∉ s at hxs
      rw [if_neg hxs] at hh
      change f.linear x = 1-f 0 at he
      linarith
    · intro hx
      have hxt := hst hx
      refine ⟨by rw [hv]; exact hxt, ?_⟩
      have hh := hf_basis ⟨x, hxt⟩
      have hd := affine_decomp_apply f x
      change f x = if x ∈ s then 1 else 0 at hh
      change x ∈ s at hx
      rw [if_pos hx] at hh
      change f.linear x = 1-f 0
      linarith
  have hface : SupportingFace (convexHull ℝ (s : Set V))
      (convexHull ℝ (v : Set V)) := by
    refine ⟨f.linear, 1-f 0, linear_le_on_convexHull _ _ _ hle, ?_⟩
    rw [convexHull_inter_supporting _ f.linear (1-f 0) hle, he]
  exact ⟨p.supportingFace v rfl hface (convexHull_nonempty_iff.mpr (Finset.coe_nonempty.mpr hs))⟩
omit [FiniteDimensional ℝ V] in
lemma simplex_affine_indicator (s t : Finset V)
    (hi : AffineIndependent ℝ ((↑) : s → V)) :
    ∃ f : V →ᵃ[ℝ] ℝ, ∀ x ∈ s, f x = if x ∈ t then 1 else 0 := by
  classical
  obtain ⟨u, hsu, huind, hutop⟩ := exists_subset_affineIndependent_affineSpan_eq_top hi
  let B : AffineBasis u ℝ V := ⟨Subtype.val, huind, by simpa using hutop⟩
  let T : Finset u := t.preimage Subtype.val Subtype.val_injective.injOn
  refine ⟨∑ i ∈ T, B.coord i, ?_⟩
  intro x hx
  let i : u := ⟨x, hsu hx⟩
  have hsum (R : Finset u) : (∑ j ∈ R, B.coord j) (B i) =
      ∑ j ∈ R, B.coord j (B i) := by
    induction R using Finset.induction_on with
    | empty => simp
    | @insert j R hj ih => simp [Finset.sum_insert hj, ih]
  change (∑ j ∈ T, B.coord j) (B i) = _
  rw [hsum]
  simp [T, B.coord_apply, i]
omit [FiniteDimensional ℝ V] in
lemma simplex_face_supporting (s t : Finset V)
    (hi : AffineIndependent ℝ ((↑) : s → V)) (ht : t ⊆ s) :
    SupportingFace (convexHull ℝ (t : Set V)) (convexHull ℝ (s : Set V)) := by
  classical
  obtain ⟨f, hf⟩ := simplex_affine_indicator s t hi
  have hle : ∀ x ∈ (s : Set V), f.linear x ≤ 1-f 0 := by
    intro x hx
    have hh := hf x hx
    have hd := affine_decomp_apply f x
    split_ifs at hh <;> linarith
  refine ⟨f.linear, 1-f 0, linear_le_on_convexHull _ _ _ hle, ?_⟩
  rw [convexHull_inter_supporting _ f.linear (1-f 0) hle]
  congr 1
  ext x
  constructor
  · intro hx
    refine ⟨ht hx, ?_⟩
    have hh := hf x (ht hx)
    have hd := affine_decomp_apply f x
    change x ∈ t at hx
    rw [if_pos hx] at hh
    change f.linear x = 1-f 0
    linarith
  · rintro ⟨hx, he⟩
    have hh := hf x hx
    have hd := affine_decomp_apply f x
    change f.linear x = 1-f 0 at he
    by_contra hxt
    change x ∉ t at hxt
    rw [if_neg hxt] at hh
    linarith
theorem exists_simplicialCutTriangulation (K : Geometry.SimplicialComplex ℝ V)
    (hK : K.faces.Finite) {J : Type*} [Fintype J]
    (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ) :
    ∃ B : CellTriangulation (hK.toFinset.image fun (s : Finset V) => convexHull ℝ (s : Set V)),
      ∀ s ∈ K.faces, ∀ e : J → Bool,
        RespectsSet B.complex (cutCell (convexHull ℝ (s : Set V)) a b e) := by
  classical
  let A := hK.toFinset.image fun (s : Finset V) => convexHull ℝ (s : Set V)
  have hdata : ∀ P ∈ A, Nonempty (CellData P) := by
    intro P hP
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hP
    have htK : t ∈ K.faces := by simpa using ht
    exact simplex_has_cellData t (K.nonempty_of_mem_faces htK) (K.indep htK)
  have hinter : ∀ P ∈ A, ∀ Q ∈ A, SupportingFace (P ∩ Q) P := by
    intro P hP Q hQ
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hQ
    have hsK : s ∈ K.faces := by simpa using hs
    have htK : t ∈ K.faces := by simpa using ht
    rw [K.convexHull_inter_convexHull hsK htK, ← Finset.coe_inter]
    exact simplex_face_supporting s (s ∩ t) (K.indep hsK) Finset.inter_subset_left
  obtain ⟨B, hB⟩ := exists_cutTriangulation A hdata hinter a b
  exact ⟨B, fun s hs e => hB _ (Finset.mem_image.mpr
    ⟨s, by simpa using hs, rfl⟩) e⟩
end BassTrace.Sparse.Cuts
end OAI
end Mod_CellTriangulation

section Mod_CanonicalCells
namespace OAI
namespace BassTrace.Sparse.Cuts
open Set Finset
open scoped Classical
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
section CanonicalCenters
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
public noncomputable def canonicalVertices (P : Set V) : Finset V :=
  if h : (P.extremePoints ℝ).Finite then h.toFinset else ∅
public noncomputable def canonicalCenter (P : Set V) : V := vertexMean (canonicalVertices P)
lemma coe_canonicalVertices {P : Set V} (hP : (P.extremePoints ℝ).Finite) :
    (canonicalVertices P : Set V) = P.extremePoints ℝ := by
  simp [canonicalVertices, hP]
lemma finite_extremePoints_finiteHull (s : Finset V) :
    ((convexHull ℝ (s : Set V)).extremePoints ℝ).Finite :=
  s.finite_toSet.subset extremePoints_convexHull_subset
lemma finiteHull_eq_canonicalVertices (s : Finset V) :
    convexHull ℝ (s : Set V) =
      convexHull ℝ (canonicalVertices (convexHull ℝ (s : Set V)) : Set V) := by
  have hfin := finite_extremePoints_finiteHull s
  rw [coe_canonicalVertices hfin]
  have hk := closure_convexHull_extremePoints (s.finite_toSet.isCompact_convexHull ℝ)
    (convex_convexHull ℝ (s : Set V))
  rw [(hfin.isClosed_convexHull ℝ).closure_eq] at hk
  exact hk.symm
lemma canonicalCenter_mem_finiteHull {s : Finset V} (hs : s.Nonempty) :
    canonicalCenter (convexHull ℝ (s : Set V)) ∈ convexHull ℝ (s : Set V) := by
  have hne : (canonicalVertices (convexHull ℝ (s : Set V))).Nonempty := by
    apply Finset.coe_nonempty.mp
    have hh : (convexHull ℝ (s : Set V)).Nonempty :=
      convexHull_nonempty_iff.mpr (Finset.coe_nonempty.mpr hs)
    exact convexHull_nonempty_iff.mp ((finiteHull_eq_canonicalVertices s) ▸ hh)
  exact (finiteHull_eq_canonicalVertices s).symm.subset (vertexMean_mem_convexHull hne)
lemma canonicalCenter_supports_finiteHull {s : Finset V} (hs : s.Nonempty)
    (f : V →ₗ[ℝ] ℝ) (d : ℝ)
    (hf : ∀ x ∈ convexHull ℝ (s : Set V), f x ≤ d)
    (he : f (canonicalCenter (convexHull ℝ (s : Set V))) = d) :
    ∀ x ∈ convexHull ℝ (s : Set V), f x = d := by
  have hne : (canonicalVertices (convexHull ℝ (s : Set V))).Nonempty := by
    apply Finset.coe_nonempty.mp
    have hh : (convexHull ℝ (s : Set V)).Nonempty :=
      convexHull_nonempty_iff.mpr (Finset.coe_nonempty.mpr hs)
    exact convexHull_nonempty_iff.mp ((finiteHull_eq_canonicalVertices s) ▸ hh)
  intro x hx
  exact vertexMean_supports hne f d ((finiteHull_eq_canonicalVertices s) ▸ hf)
    he x ((finiteHull_eq_canonicalVertices s) ▸ hx)
lemma affine_image_extremePoints (e : V ≃ᵃ[ℝ] W) (P : Set V) :
    e '' P.extremePoints ℝ = (e '' P).extremePoints ℝ := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  have hseg (a b : V) : e '' openSegment ℝ a b = openSegment ℝ (e a) (e b) :=
    image_openSegment _ e.toAffineMap a b
  simp only [mem_extremePoints, e.surjective.forall, e.injective.mem_set_image,
    e.injective.eq_iff, ← hseg]
lemma canonicalVertices_map (e : V ≃ᵃ[ℝ] W) (P : Set V)
    (hP : (P.extremePoints ℝ).Finite) :
    canonicalVertices (e '' P) = (canonicalVertices P).map e.toEquiv.toEmbedding := by
  have himg : ((e '' P).extremePoints ℝ).Finite :=
    (affine_image_extremePoints e P) ▸ hP.image e
  apply Finset.coe_injective
  rw [coe_canonicalVertices himg, Finset.coe_map, coe_canonicalVertices hP]
  exact (affine_image_extremePoints e P).symm
lemma canonicalCenter_map (e : V ≃ᵃ[ℝ] W) (P : Set V)
    (hP : (P.extremePoints ℝ).Finite) (hne : (P.extremePoints ℝ).Nonempty) :
    canonicalCenter (e '' P) = e (canonicalCenter P) := by
  unfold canonicalCenter
  rw [canonicalVertices_map e P hP]
  apply vertexMean_map e
  apply Finset.coe_nonempty.mp
  rwa [coe_canonicalVertices hP]
variable [FiniteDimensional ℝ V]
public noncomputable def CellData.canonical {P : Set V} (p : CellData P) : CellData P := by
  let v := polyhedronVertices p.a p.b
  have he : P = convexHull ℝ (v : Set V) := p.eq_cell.trans
    (cell_eq_convexHull_of_bounded p.a p.b (p.eq_cell ▸ p.bounded))
  have hv : v.Nonempty := Finset.coe_nonempty.mp
    (convexHull_nonempty_iff.mp (he ▸ (show P.Nonempty from ⟨p.center, p.center_mem⟩)))
  exact { p with
    center := canonicalCenter P
    center_mem := by rw [he]; exact canonicalCenter_mem_finiteHull hv
    center_support := by
      rw [he]
      exact fun f d hf he => canonicalCenter_supports_finiteHull hv f d hf he }
lemma CellData.canonical_center {P : Set V} (p : CellData P) :
    p.canonical.center = canonicalCenter P := rfl
theorem exists_canonical_cellTriangulation (F : Finset (Set V))
    (hF : FiniteCellFamily F) :
    ∃ B : CellTriangulation F, B.complex.faces = chainFaces F canonicalCenter := by
  apply exists_cellTriangulation_chains F hF canonicalCenter
  intro P hP
  obtain ⟨p⟩ := hF.data P hP
  exact ⟨p.canonical, rfl⟩
omit [FiniteDimensional ℝ V] in
lemma chainFaces_affine_map (F : Finset (Set V)) (c : Set V → V)
    (d : Set W → W) (e : V ≃ᵃ[ℝ] W)
    (hcd : ∀ P ∈ F, d (e '' P) = e (c P))
    {s : Finset V} (hs : s ∈ chainFaces F c) :
    s.map e.toEquiv.toEmbedding ∈ chainFaces (F.image fun P => e '' P) d := by
  classical
  obtain ⟨t, hne, ht, hchain, rfl⟩ := hs
  refine ⟨t.image (fun P => e '' P), hne.image _, ?_, ?_, ?_⟩
  · exact Finset.image_subset_image ht
  · intro P hP Q hQ hne
    obtain ⟨P', hP', rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.mp hQ
    have he : P' ≠ Q' := fun h => hne (h ▸ rfl)
    rcases hchain hP' hQ' he with h | h
    · exact Or.inl (Set.image_mono h)
    · exact Or.inr (Set.image_mono h)
  · rw [Finset.map_eq_image, Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro P hP
    exact (hcd P (ht hP)).symm
omit [FiniteDimensional ℝ V] [NormedAddCommGroup V] [NormedSpace ℝ V] in
lemma chainFaces_restrict (F : Finset (Set V)) (c : Set V → V) (P : Set V)
    (hc : ∀ Q ∈ F, c Q ∈ P ↔ Q ⊆ P) (s : Finset V) :
    s ∈ chainFaces F c ∧ (s : Set V) ⊆ P ↔
      s ∈ chainFaces (F.filter fun Q => Q ⊆ P) c := by
  classical
  constructor
  · rintro ⟨⟨t, hne, hsub, hchain, rfl⟩, hP⟩
    refine ⟨t, hne, ?_, hchain, rfl⟩
    intro Q hQ
    exact Finset.mem_filter.mpr ⟨hsub hQ,
      (hc Q (hsub hQ)).mp (hP (Finset.mem_image_of_mem c hQ))⟩
  · rintro ⟨t, hne, hsub, hchain, rfl⟩
    refine ⟨⟨t, hne, hsub.trans (Finset.filter_subset _ _), hchain, rfl⟩, ?_⟩
    intro x hx
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hx
    have hh := Finset.mem_filter.mp (hsub hQ)
    exact (hc Q hh.1).mpr hh.2
omit [FiniteDimensional ℝ V] in
lemma canonical_chainFaces_affine_map (F : Finset (Set V)) (e : V ≃ᵃ[ℝ] W)
    (hvertices : ∀ P ∈ F, ∃ t : Finset V, t.Nonempty ∧ P = convexHull ℝ (t : Set V))
    {s : Finset V} (hs : s ∈ chainFaces F canonicalCenter) :
    s.map e.toEquiv.toEmbedding ∈
      chainFaces (F.image fun P => e '' P) canonicalCenter := by
  apply chainFaces_affine_map F canonicalCenter canonicalCenter e ?_ hs
  intro P hP
  obtain ⟨t, ht, rfl⟩ := hvertices P hP
  apply canonicalCenter_map e _ (finite_extremePoints_finiteHull t)
  exact (t.finite_toSet.isCompact_convexHull ℝ).extremePoints_nonempty
    (convexHull_nonempty_iff.mpr (Finset.coe_nonempty.mpr ht))
end CanonicalCenters
section CanonicalFaceFamilies
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
public noncomputable def cellFaces (P : Set V) : Finset (Set V) :=
  if h : {Q : Set V | Q.Nonempty ∧ SupportingFace Q P}.Finite then h.toFinset else ∅
public noncomputable def faceClosure (A : Finset (Set V)) : Finset (Set V) :=
  A.biUnion cellFaces
lemma mem_cellFaces {P Q : Set V} (hP : ∃ s : Finset V, P = convexHull ℝ (s : Set V)) :
    Q ∈ cellFaces P ↔ Q.Nonempty ∧ SupportingFace Q P := by
  obtain ⟨s, rfl⟩ := hP
  simp [cellFaces, finite_supportingFaces s]
lemma mem_faceClosure (A : Finset (Set V))
    (hvertices : ∀ P ∈ A, ∃ s : Finset V, P = convexHull ℝ (s : Set V)) (Q : Set V) :
    Q ∈ faceClosure A ↔ ∃ P ∈ A, Q.Nonempty ∧ SupportingFace Q P := by
  simp only [faceClosure, Finset.mem_biUnion]
  constructor
  · rintro ⟨P, hP, hQ⟩
    exact ⟨P, hP, (mem_cellFaces (hvertices P hP)).mp hQ⟩
  · rintro ⟨P, hP, hQ⟩
    exact ⟨P, hP, (mem_cellFaces (hvertices P hP)).mpr hQ⟩
lemma SupportingFace.affine_image {P Q : Set V} (h : SupportingFace Q P)
    (e : V ≃ᵃ[ℝ] W) : SupportingFace (e '' Q) (e '' P) := by
  obtain ⟨f, d, hf, he⟩ := h
  let f' : W →ᵃ[ℝ] ℝ := f.toAffineMap.comp e.symm.toAffineMap
  have hh (x : V) : f'.linear (e x) = f x - f' 0 := by
    have := affine_decomp_apply f' (e x)
    have heval : f' (e x) = f x := by simp [f']
    rw [heval] at this
    linarith
  refine ⟨f'.linear, d - f' 0, ?_, ?_⟩
  · rintro y ⟨x, hx, rfl⟩
    rw [hh]
    exact sub_le_sub_right (hf x hx) _
  · ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [e.injective.mem_set_image, Set.mem_inter_iff, Set.mem_ofPred_eq, hh]
    rw [he]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, sub_left_inj]
lemma cellFaces_affine_map (e : V ≃ᵃ[ℝ] W) {P : Set V}
    (hP : ∃ s : Finset V, P = convexHull ℝ (s : Set V)) :
    cellFaces (e '' P) = (cellFaces P).image (fun Q => e '' Q) := by
  have himg : ∃ s : Finset W, e '' P = convexHull ℝ (s : Set W) := by
    obtain ⟨s, rfl⟩ := hP
    refine ⟨s.map e.toEquiv.toEmbedding, ?_⟩
    rw [Finset.coe_map]
    exact e.toAffineMap.image_convexHull (s : Set V)
  ext Q
  rw [mem_cellFaces himg, Finset.mem_image]
  constructor
  · rintro ⟨hne, hface⟩
    refine ⟨e.symm '' Q, (mem_cellFaces hP).mpr ⟨hne.image _, ?_⟩, ?_⟩
    · have h := hface.affine_image e.symm
      simpa only [Set.image_image, e.symm_apply_apply, Set.image_id'] using h
    · simp only [Set.image_image, e.apply_symm_apply, Set.image_id']
  · rintro ⟨R, hR, rfl⟩
    obtain ⟨hne, hface⟩ := (mem_cellFaces hP).mp hR
    exact ⟨hne.image _, hface.affine_image e⟩
lemma faceClosure_affine_map (e : V ≃ᵃ[ℝ] W) (A : Finset (Set V))
    (hvertices : ∀ P ∈ A, ∃ s : Finset V, P = convexHull ℝ (s : Set V)) :
    faceClosure (A.image fun P => e '' P) =
      (faceClosure A).image (fun P => e '' P) := by
  unfold faceClosure
  rw [Finset.biUnion_image, Finset.image_biUnion]
  apply Finset.biUnion_congr rfl
  intro P hP
  exact cellFaces_affine_map e (hvertices P hP)
theorem faceClosure_isCellFamily (A : Finset (Set V))
    (hdata : ∀ P ∈ A, Nonempty (CellData P))
    (hvertices : ∀ P ∈ A, ∃ s : Finset V, P = convexHull ℝ (s : Set V))
    (hinter : ∀ P ∈ A, ∀ Q ∈ A, SupportingFace (P ∩ Q) P) :
    FiniteCellFamily (faceClosure A) := by
  have hmem := mem_faceClosure A hvertices
  refine ⟨?_, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨P, hP, hne, hQP⟩ := (hmem Q).mp hQ
    obtain ⟨p⟩ := hdata P hP
    obtain ⟨s, hs⟩ := hvertices P hP
    exact ⟨p.supportingFace s hs hQP hne⟩
  · intro Q hQ R hRQ hne
    obtain ⟨P, hP, _, hQP⟩ := (hmem Q).mp hQ
    obtain ⟨s, hs⟩ := hvertices P hP
    apply (hmem R).mpr
    refine ⟨P, hP, hne, ?_⟩
    rw [hs] at hQP ⊢
    exact hQP.trans_finite_hull hRQ
  · intro Q hQ R hR
    obtain ⟨P, hP, _, hQP⟩ := (hmem Q).mp hQ
    obtain ⟨S, hS, _, hRS⟩ := (hmem R).mp hR
    obtain ⟨s, hs⟩ := hvertices P hP
    obtain ⟨t, _, ht⟩ := (hs ▸ hQP).eq_convexHull_subset
    exact hQP.inter_of_parent_inter hRS (hinter P hP S hS) ht
variable [FiniteDimensional ℝ V]
theorem exists_canonical_parentTriangulation (A : Finset (Set V))
    (hdata : ∀ P ∈ A, Nonempty (CellData P))
    (hvertices : ∀ P ∈ A, ∃ s : Finset V, P = convexHull ℝ (s : Set V))
    (hinter : ∀ P ∈ A, ∀ Q ∈ A, SupportingFace (P ∩ Q) P) :
    ∃ B : CellTriangulation A,
      B.complex.faces = chainFaces (faceClosure A) canonicalCenter := by
  have hmem := mem_faceClosure A hvertices
  have hsubset : A ⊆ faceClosure A := by
    intro P hP
    apply (hmem P).mpr
    obtain ⟨p⟩ := hdata P hP
    exact ⟨P, hP, ⟨p.center, p.center_mem⟩, supportingFace_self P⟩
  obtain ⟨B, hB⟩ := exists_canonical_cellTriangulation (faceClosure A)
    (faceClosure_isCellFamily A hdata hvertices hinter)
  let C : CellTriangulation A := {
    complex := B.complex
    finite := B.finite
    space := by
      rw [B.space]
      ext x
      constructor
      · rintro ⟨Q, hQ, hxQ⟩
        obtain ⟨P, hP, _, hQP⟩ := (hmem Q).mp hQ
        exact ⟨P, hP, hQP.subset hxQ⟩
      · rintro ⟨P, hP, hxP⟩
        exact ⟨P, hsubset hP, hxP⟩
    trace := fun P hP => B.trace P (hsubset hP)
    carrier := by
      intro s hs
      obtain ⟨Q, hQ, hsQ⟩ := B.carrier s hs
      obtain ⟨P, hP, _, hQP⟩ := (hmem Q).mp hQ
      exact ⟨P, hP, hsQ.trans hQP.subset⟩ }
  exact ⟨C, hB⟩
end CanonicalFaceFamilies
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
lemma affineIndependent_map_finset (f : E →ᵃ[ℝ] F) (hf : Function.Injective f)
    {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) :
    AffineIndependent ℝ ((↑) : s.map ⟨f, hf⟩ → F) := by
  have h := hs.map' f hf
  have he : f ∘ ((↑) : s → E) =
      ((↑) : s.map ⟨f, hf⟩ → F) ∘ (s.equivMap ⟨f, hf⟩) := rfl
  rw [he, affineIndependent_equiv] at h
  exact h
public noncomputable def affineImageComplex (K : Geometry.SimplicialComplex ℝ E)
    (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) : Geometry.SimplicialComplex ℝ F where
  faces := (fun s : Finset E => s.map ⟨f, hf⟩) '' K.faces
  isRelLowerSet_faces := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := hs
    refine ⟨(K.nonempty_of_mem_faces ht).map, ?_⟩
    intro u hut hu
    let t' := t.filter (fun x => f x ∈ u)
    have he : t'.map ⟨f, hf⟩ = u := by
      ext y
      simp only [Finset.mem_map, Finset.mem_filter, t']
      constructor
      · rintro ⟨x, ⟨_, hu⟩, rfl⟩; exact hu
      · intro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (hut hy)
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
    refine ⟨t', K.down_closed ht (Finset.filter_subset _ _) ?_, he⟩
    exact Finset.map_nonempty.mp (he.symm ▸ hu)
  indep := by
    rintro s ⟨t, ht, rfl⟩
    exact affineIndependent_map_finset f hf (K.indep ht)
  inter_subset_convexHull := by
    rintro s t ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ x hx
    have hconv (a : Finset E) :
        convexHull ℝ (a.map ⟨f, hf⟩ : Set F) = f '' convexHull ℝ (a : Set E) := by
      rw [Finset.coe_map]
      exact (f.image_convexHull (a : Set E)).symm
    rw [hconv, hconv, ← Set.image_inter hf] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hh := K.inter_subset_convexHull hu hv hy
    have hab : ((u.map ⟨f, hf⟩ ∩ v.map ⟨f, hf⟩ : Finset F) : Set F) =
        ((u ∩ v).map ⟨f, hf⟩ : Set F) := by rw [Finset.map_inter]
    rw [← Finset.coe_inter, hab, hconv]
    exact ⟨y, by simpa only [Finset.coe_inter] using hh, rfl⟩
lemma affineImageComplex_finite (K : Geometry.SimplicialComplex ℝ E)
    (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) (hK : K.faces.Finite) :
    (affineImageComplex K f hf).faces.Finite := hK.image _
lemma affineImageComplex_space (K : Geometry.SimplicialComplex ℝ E)
    (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) :
    (affineImageComplex K f hf).space = f '' K.space := by
  ext y
  simp only [Geometry.SimplicialComplex.mem_space_iff, affineImageComplex, Set.mem_image]
  constructor
  · rintro ⟨s, ⟨t, ht, rfl⟩, hy⟩
    rw [Finset.coe_map] at hy
    change y ∈ convexHull ℝ (f '' (t : Set E)) at hy
    rw [← f.image_convexHull] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, ⟨t, ht, hx⟩, rfl⟩
  · rintro ⟨x, ⟨t, ht, hx⟩, rfl⟩
    refine ⟨t.map ⟨f, hf⟩, ⟨t, ht, rfl⟩, ?_⟩
    rw [Finset.coe_map]
    change f x ∈ convexHull ℝ (f '' (t : Set E))
    rw [← f.image_convexHull]
    exact ⟨x, hx, rfl⟩
lemma affine_image_extremePoints_injective (f : E →ᵃ[ℝ] F)
    (hf : Function.Injective f) (P : Set E) :
    f '' P.extremePoints ℝ = (f '' P).extremePoints ℝ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hxP, hxe⟩ := mem_extremePoints_iff_left.mp hx
    apply mem_extremePoints_iff_left.mpr
    refine ⟨⟨x, hxP, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rw [← image_openSegment ℝ f a b, hf.mem_set_image] at hab
    exact congrArg f (hxe a ha b hb hab)
  · intro hy
    obtain ⟨hyP, hye⟩ := mem_extremePoints_iff_left.mp hy
    obtain ⟨x, hx, rfl⟩ := hyP
    refine ⟨x, mem_extremePoints_iff_left.mpr ⟨hx, ?_⟩, rfl⟩
    intro a ha b hb hab
    apply hf
    apply hye _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [← image_openSegment ℝ f a b]
    exact ⟨x, hab, rfl⟩
public noncomputable def affinePreimageComplex (K : Geometry.SimplicialComplex ℝ F)
    (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) : Geometry.SimplicialComplex ℝ E where
  faces := (fun s : Finset E => s.map ⟨f, hf⟩) ⁻¹' K.faces
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨Finset.map_nonempty.mp (K.nonempty_of_mem_faces hs), ?_⟩
    intro t hts ht
    exact K.down_closed hs (Finset.map_subset_map.mpr hts) ht.map
  indep := by
    intro s hs
    apply AffineIndependent.of_comp f
    have h := (affineIndependent_equiv (s.equivMap ⟨f,hf⟩)).mpr (K.indep hs)
    exact h
  inter_subset_convexHull := by
    intro s t hs ht x hx
    have hconv (a : Finset E) :
        convexHull ℝ (a.map ⟨f, hf⟩ : Set F) = f '' convexHull ℝ (a : Set E) := by
      rw [Finset.coe_map]
      exact (f.image_convexHull (a : Set E)).symm
    have hx' : f x ∈ convexHull ℝ (s.map ⟨f,hf⟩ : Set F) ∩
        convexHull ℝ (t.map ⟨f,hf⟩ : Set F) := by
      rw [hconv, hconv]
      exact ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩
    have hh := K.inter_subset_convexHull hs ht hx'
    rw [← Finset.coe_inter, ← Finset.map_inter, hconv, hf.mem_set_image] at hh
    simpa only [Finset.coe_inter] using hh
lemma affinePreimageComplex_finite (K : Geometry.SimplicialComplex ℝ F)
    (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) (hK : K.faces.Finite) :
    (affinePreimageComplex K f hf).faces.Finite := by
  exact hK.preimage (Finset.map_injective ⟨f, hf⟩).injOn
lemma affineImage_preimage_complex (K : Geometry.SimplicialComplex ℝ F)
    (f : E →ᵃ[ℝ] F) (hf : Function.Injective f)
    (hK : ∀ s ∈ K.faces, (s : Set F) ⊆ Set.range f) :
    affineImageComplex (affinePreimageComplex K f hf) f hf = K := by
  apply Geometry.SimplicialComplex.ext
  ext s
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ht
  · intro hs
    let t := s.preimage f hf.injOn
    have ht : t.map ⟨f,hf⟩ = s := by
      ext y
      simp only [Finset.mem_map, t, Finset.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hy
        obtain ⟨x, rfl⟩ := hK s hs hy
        exact ⟨x, hy, rfl⟩
    exact ⟨t, show t.map ⟨f,hf⟩ ∈ K.faces by rwa [ht], ht⟩
end BassTrace.Sparse.Cuts
end OAI
end Mod_CanonicalCells

section Mod_CutNaturality
namespace OAI
namespace BassTrace.Sparse.Cuts
open Set Finset
open scoped Classical
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
section EmbeddingNaturality
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
lemma vertexMean_affine_map (f : V →ᵃ[ℝ] W) (hf : Function.Injective f)
    {s : Finset V} (hs : s.Nonempty) :
    vertexMean (s.map ⟨f, hf⟩) = f (vertexMean s) := by
  rw [vertexMean_eq_centroid hs, vertexMean_eq_centroid hs.map, Finset.centroid_map]
  simp only [Finset.centroid_def]
  convert (s.map_affineCombination id (s.centroidWeights ℝ)
    (s.sum_centroidWeights_eq_one_of_nonempty ℝ hs) f).symm using 1
  rfl
lemma canonicalVertices_affine_map (f : V →ᵃ[ℝ] W) (hf : Function.Injective f)
    (P : Set V) (hP : (P.extremePoints ℝ).Finite) :
    canonicalVertices (f '' P) = (canonicalVertices P).map ⟨f, hf⟩ := by
  have himg : ((f '' P).extremePoints ℝ).Finite :=
    (affine_image_extremePoints_injective f hf P) ▸ hP.image f
  apply Finset.coe_injective
  rw [coe_canonicalVertices himg, Finset.coe_map, coe_canonicalVertices hP]
  exact (affine_image_extremePoints_injective f hf P).symm
lemma canonicalCenter_affine_map (f : V →ᵃ[ℝ] W) (hf : Function.Injective f)
    (P : Set V) (hP : (P.extremePoints ℝ).Finite) (hne : (P.extremePoints ℝ).Nonempty) :
    canonicalCenter (f '' P) = f (canonicalCenter P) := by
  unfold canonicalCenter
  rw [canonicalVertices_affine_map f hf P hP]
  apply vertexMean_affine_map f hf
  apply Finset.coe_nonempty.mp
  rwa [coe_canonicalVertices hP]
lemma SupportingFace.affine_image_injective {P Q : Set V} (h : SupportingFace Q P)
    (f : V →ᵃ[ℝ] W) (hf : Function.Injective f) :
    SupportingFace (f '' Q) (f '' P) := by
  obtain ⟨a, d, ha, he⟩ := h
  obtain ⟨g, hg⟩ := f.linear.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (f.linear_injective_iff.mpr hf))
  let a' : W →ₗ[ℝ] ℝ := a.comp g
  have hh (x : V) : a' (f x) = a x + a' (f 0) := by
    have hd := affine_decomp_apply (a'.toAffineMap.comp f) x
    have hgx := LinearMap.congr_fun hg x
    change g (f.linear x) = x at hgx
    simpa [a', hgx] using hd
  refine ⟨a', d + a' (f 0), ?_, ?_⟩
  · rintro y ⟨x, hx, rfl⟩
    rw [hh]
    linarith [ha x hx]
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [he] at hx
      refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
      change a' (f x) = d + a' (f 0)
      rw [hh x]
      exact congrArg (fun z => z + a' (f 0)) hx.2
    · rintro ⟨⟨x, hx, rfl⟩, hax⟩
      refine ⟨x, ?_, rfl⟩
      rw [he]
      change a' (f x) = d + a' (f 0) at hax
      rw [hh x] at hax
      exact ⟨hx, add_right_cancel hax⟩
lemma SupportingFace.affine_preimage {P Q : Set W} (h : SupportingFace Q P)
    (f : V →ᵃ[ℝ] W) : SupportingFace (f ⁻¹' Q) (f ⁻¹' P) := by
  obtain ⟨a, d, ha, he⟩ := h
  let a' : V →ₗ[ℝ] ℝ := a.comp f.linear
  have hh (x : V) : a (f x) = a' x + a (f 0) :=
    affine_decomp_apply (a.toAffineMap.comp f) x
  refine ⟨a', d - a (f 0), ?_, ?_⟩
  · intro x hx
    have ht := ha (f x) hx
    rw [hh] at ht
    linarith
  · ext x
    simp only [Set.mem_preimage, he, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [hh x]
    exact and_congr_right (fun _ => eq_sub_iff_add_eq.symm)
lemma cellFaces_affine_map_injective (f : V →ᵃ[ℝ] W) (hf : Function.Injective f)
    {P : Set V} (hP : ∃ s : Finset V, P = convexHull ℝ (s : Set V)) :
    cellFaces (f '' P) = (cellFaces P).image (fun Q => f '' Q) := by
  have himg : ∃ s : Finset W, f '' P = convexHull ℝ (s : Set W) := by
    obtain ⟨s, rfl⟩ := hP
    refine ⟨s.map ⟨f, hf⟩, ?_⟩
    rw [Finset.coe_map]
    exact f.image_convexHull (s : Set V)
  ext Q
  rw [mem_cellFaces himg, Finset.mem_image]
  constructor
  · rintro ⟨hne, hface⟩
    have hsub := hface.subset
    have he : f '' (f ⁻¹' Q) = Q := Set.image_preimage_eq_of_subset (hsub.trans (Set.image_subset_range f P))
    refine ⟨f ⁻¹' Q, (mem_cellFaces hP).mpr ⟨?_, ?_⟩, he⟩
    · obtain ⟨y, hy⟩ := hne
      obtain ⟨x, _, rfl⟩ := hsub hy
      exact ⟨x, hy⟩
    · have hh := hface.affine_preimage f
      simpa only [hf.preimage_image] using hh
  · rintro ⟨R, hR, rfl⟩
    obtain ⟨hne, hface⟩ := (mem_cellFaces hP).mp hR
    exact ⟨hne.image _, hface.affine_image_injective f hf⟩
lemma RespectsSet.affine_image {K : Geometry.SimplicialComplex ℝ V} {P : Set V}
    (h : RespectsSet K P) (f : V →ᵃ[ℝ] W) (hf : Function.Injective f) :
    RespectsSet (affineImageComplex K f hf) (f '' P) := by
  rintro s ⟨t, ht, rfl⟩
  rw [Finset.coe_map]
  change convexHull ℝ (f '' (t : Set V)) ∩ f '' P =
    convexHull ℝ ((f '' (t : Set V)) ∩ f '' P)
  rw [← f.image_convexHull, ← Set.image_inter hf, h t ht,
    f.image_convexHull, Set.image_inter hf]
public noncomputable def CellTriangulation.affineImage {A : Finset (Set V)}
    (B : CellTriangulation A) (f : V →ᵃ[ℝ] W) (hf : Function.Injective f) :
    CellTriangulation (A.image fun P => f '' P) where
  complex := affineImageComplex B.complex f hf
  finite := affineImageComplex_finite B.complex f hf B.finite
  space := by
    rw [affineImageComplex_space, B.space]
    ext y
    constructor
    · rintro ⟨x, ⟨P, hP, hx⟩, rfl⟩
      exact ⟨f '' P, Finset.mem_image_of_mem _ hP, x, hx, rfl⟩
    · rintro ⟨Q, hQ, hy⟩
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, ⟨P, hP, hx⟩, rfl⟩
  trace := by
    rintro Q hQ
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
    exact (B.trace P hP).affine_image f hf
  carrier := by
    rintro s ⟨t, ht, rfl⟩
    obtain ⟨P, hP, htP⟩ := B.carrier t ht
    refine ⟨f '' P, Finset.mem_image_of_mem _ hP, ?_⟩
    rw [Finset.coe_map]
    change convexHull ℝ (f '' (t : Set V)) ⊆ f '' P
    rw [← f.image_convexHull]
    exact Set.image_mono htP
lemma faceClosure_affine_map_injective (f : V →ᵃ[ℝ] W) (hf : Function.Injective f)
    (A : Finset (Set V))
    (hvertices : ∀ P ∈ A, ∃ s : Finset V, P = convexHull ℝ (s : Set V)) :
    faceClosure (A.image fun P => f '' P) =
      (faceClosure A).image (fun P => f '' P) := by
  unfold faceClosure
  rw [Finset.biUnion_image, Finset.image_biUnion]
  apply Finset.biUnion_congr rfl
  intro P hP
  exact cellFaces_affine_map_injective f hf (hvertices P hP)
end EmbeddingNaturality
section CanonicalCuts
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {J : Type*} [Fintype J]
theorem exists_canonical_cutTriangulation (A : Finset (Set V))
    (hdata : ∀ P ∈ A, Nonempty (CellData P))
    (hinter : ∀ P ∈ A, ∀ Q ∈ A, SupportingFace (P ∩ Q) P)
    (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ) :
    ∃ B : CellTriangulation A,
      B.complex.faces = chainFaces (faceClosure (cutParents A a b)) canonicalCenter ∧
      ∀ P ∈ A, ∀ s : J → Bool, RespectsSet B.complex (cutCell P a b s) := by
  classical
  let C := cutParents A a b
  have hCdata : ∀ Q ∈ C, Nonempty (CellData Q) := by
    intro Q hQ
    obtain ⟨P, hP, s, rfl, hne⟩ := (mem_cutParents A a b Q).mp hQ
    obtain ⟨p⟩ := hdata P hP
    exact (cutCell_nonempty_data p a b s hne).1
  have hCvertices : ∀ Q ∈ C, ∃ v : Finset V, Q = convexHull ℝ (v : Set V) := by
    intro Q hQ
    obtain ⟨P, hP, s, rfl, hne⟩ := (mem_cutParents A a b Q).mp hQ
    obtain ⟨p⟩ := hdata P hP
    exact (cutCell_nonempty_data p a b s hne).2
  have hCinter : ∀ Q ∈ C, ∀ R ∈ C, SupportingFace (Q ∩ R) Q := by
    intro Q hQ R hR
    obtain ⟨P, hP, s, rfl, _⟩ := (mem_cutParents A a b Q).mp hQ
    obtain ⟨P', hP', t, rfl, _⟩ := (mem_cutParents A a b R).mp hR
    exact cutCell_inter_parents_supporting (hinter P hP P' hP') a b s t
  obtain ⟨B, hB⟩ := exists_canonical_parentTriangulation C hCdata hCvertices hCinter
  have hspace : familySpace C = familySpace A := by
    ext x
    constructor
    · rintro ⟨Q, hQ, hxQ⟩
      obtain ⟨P, hP, s, rfl, _⟩ := (mem_cutParents A a b Q).mp hQ
      exact ⟨P, hP, hxQ.1⟩
    · rintro ⟨P, hP, hxP⟩
      obtain ⟨s, hs⟩ := Set.mem_iUnion.mp ((cutCell_cover P a b).subset hxP)
      exact ⟨cutCell P a b s, (mem_cutParents A a b _).mpr ⟨P, hP, s, rfl, x, hs⟩, hs⟩
  have htrace : ∀ P ∈ A, RespectsSet B.complex P := by
    intro P hP
    apply B.respects_of_carrier
    intro Q hQ
    obtain ⟨P', hP', s, rfl, _⟩ := (mem_cutParents A a b Q).mp hQ
    exact (hinter P' hP' P hP).inter_restrict Set.inter_subset_left
  have hcarrier : ∀ s ∈ B.complex.faces,
      ∃ P ∈ A, convexHull ℝ (s : Set V) ⊆ P := by
    intro s hs
    obtain ⟨Q, hQ, hsQ⟩ := B.carrier s hs
    obtain ⟨P, hP, t, rfl, _⟩ := (mem_cutParents A a b Q).mp hQ
    exact ⟨P, hP, hsQ.trans Set.inter_subset_left⟩
  refine ⟨⟨B.complex, B.finite, B.space.trans hspace, htrace, hcarrier⟩, hB, ?_⟩
  intro P hP s
  by_cases hne : (cutCell P a b s).Nonempty
  · exact B.trace _ ((mem_cutParents A a b _).mpr ⟨P, hP, s, rfl, hne⟩)
  · have he : cutCell P a b s = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    intro t ht
    simp [he]
end CanonicalCuts
section GeneralChains
variable {V W : Type*}
lemma chainFaces_map_injective (A : Finset (Set V)) (c : Set V → V)
    (d : Set W → W) (f : V → W) (hf : Function.Injective f)
    (hcd : ∀ P ∈ A, d (f '' P) = f (c P)) :
    chainFaces (A.image fun P => f '' P) d =
      (fun s : Finset V => s.map ⟨f, hf⟩) '' chainFaces A c := by
  have hfi : Function.Injective (fun P : Set V => f '' P) := Set.image_injective.mpr hf
  ext s
  constructor
  · rintro ⟨t, hne, ht, hchain, rfl⟩
    let u := t.preimage (fun P : Set V => f '' P) hfi.injOn
    have hu : u ⊆ A := by
      intro P hP
      have htP := ht (Finset.mem_preimage.mp hP)
      obtain ⟨Q, hQ, he⟩ := Finset.mem_image.mp htP
      exact hfi he ▸ hQ
    have hut : u.image (fun P => f '' P) = t := by
      ext Q
      simp only [Finset.mem_image, u, Finset.mem_preimage]
      constructor
      · rintro ⟨P, hP, rfl⟩; exact hP
      · intro hQ
        obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp (ht hQ)
        exact ⟨P, hQ, rfl⟩
    have hune : u.Nonempty := by
      obtain ⟨Q, hQ⟩ := hne
      rw [← hut] at hQ
      obtain ⟨P, hP, _⟩ := Finset.mem_image.mp hQ
      exact ⟨P, hP⟩
    have huchain : (u : Set (Set V)).Pairwise (fun P Q => P ⊆ Q ∨ Q ⊆ P) := by
      intro P hP Q hQ hpq
      have himgne : f '' P ≠ f '' Q := fun h => hpq (hfi h)
      rcases hchain (Finset.mem_preimage.mp hP) (Finset.mem_preimage.mp hQ) himgne with h | h
      · exact Or.inl ((Set.image_subset_image_iff hf).mp h)
      · exact Or.inr ((Set.image_subset_image_iff hf).mp h)
    refine ⟨u.image c, ⟨u, hune, hu, huchain, rfl⟩, ?_⟩
    change (u.image c).map ⟨f, hf⟩ = t.image d
    rw [← hut, Finset.image_image, Finset.map_eq_image, Finset.image_image]
    apply Finset.image_congr
    intro P hP
    exact (hcd P (hu hP)).symm
  · rintro ⟨s, ⟨t, hne, ht, hchain, rfl⟩, rfl⟩
    refine ⟨t.image (fun P => f '' P), hne.image _, Finset.image_subset_image ht, ?_, ?_⟩
    · intro P hP Q hQ hpq
      obtain ⟨P', hP', rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.mp hQ
      have hne' : P' ≠ Q' := fun h => hpq (h ▸ rfl)
      rcases hchain hP' hQ' hne' with h | h
      · exact Or.inl (Set.image_mono h)
      · exact Or.inr (Set.image_mono h)
    · change (t.image c).map ⟨f, hf⟩ = (t.image fun P => f '' P).image d
      rw [Finset.map_eq_image, Finset.image_image, Finset.image_image]
      apply Finset.image_congr
      intro P hP
      exact (hcd P (ht hP)).symm
end GeneralChains
section LinearCutNaturality
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {J : Type*} [Fintype J]
omit [Fintype J] in
lemma cutCell_linear_image (f : V →ₗ[ℝ] W) (P : Set V)
    (a : J → W →ₗ[ℝ] ℝ) (b : J → ℝ) (s : J → Bool) :
    f '' cutCell P (fun j => (a j).comp f) b s = cutCell (f '' P) a b s := by
  have hh (x : V) (j : J) :
      signedForm (fun j => (a j).comp f) s j x = signedForm a s j (f x) := by
    cases h : s j <;> simp [signedForm, h]
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxa⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, fun j => (hh x j) ▸ hxa j⟩
  · rintro ⟨⟨x, hx, rfl⟩, hxa⟩
    exact ⟨x, ⟨hx, fun j => (hh x j).symm ▸ hxa j⟩, rfl⟩
lemma cutParents_linear_image (f : V →ₗ[ℝ] W) (A : Finset (Set V))
    (a : J → W →ₗ[ℝ] ℝ) (b : J → ℝ) :
    cutParents (A.image fun P => f '' P) a b =
      (cutParents A (fun j => (a j).comp f) b).image (fun P => f '' P) := by
  ext Q
  rw [mem_cutParents, Finset.mem_image]
  constructor
  · rintro ⟨P, hP, s, rfl, hne⟩
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hP
    rw [← cutCell_linear_image] at hne ⊢
    exact ⟨_, (mem_cutParents A _ b _).mpr
      ⟨R, hR, s, rfl, Set.image_nonempty.mp hne⟩, rfl⟩
  · rintro ⟨R, hR, rfl⟩
    obtain ⟨P, hP, s, rfl, hne⟩ := (mem_cutParents A _ b R).mp hR
    refine ⟨f '' P, Finset.mem_image_of_mem _ hP, s, ?_, ?_⟩
    · exact cutCell_linear_image f P a b s
    · exact hne.image _
lemma canonical_chainFaces_map_injective (F : Finset (Set V))
    (f : V →ᵃ[ℝ] W) (hf : Function.Injective f)
    (hF : ∀ P ∈ F, ∃ s : Finset V, s.Nonempty ∧ P = convexHull ℝ (s : Set V)) :
    chainFaces (F.image fun P => f '' P) canonicalCenter =
      (fun s : Finset V => s.map ⟨f, hf⟩) '' chainFaces F canonicalCenter := by
  apply chainFaces_map_injective F canonicalCenter canonicalCenter f hf
  intro P hP
  obtain ⟨s, hs, rfl⟩ := hF P hP
  apply canonicalCenter_affine_map f hf _ (finite_extremePoints_finiteHull s)
  have hne : (canonicalVertices (convexHull ℝ (s : Set V))).Nonempty := by
    apply Finset.coe_nonempty.mp
    apply (convexHull_nonempty_iff (𝕜 := ℝ)).mp
    rw [← finiteHull_eq_canonicalVertices]
    exact convexHull_nonempty_iff.mpr (Finset.coe_nonempty.mpr hs)
  have := Finset.coe_nonempty.mpr hne
  rwa [coe_canonicalVertices (finite_extremePoints_finiteHull s)] at this
end LinearCutNaturality
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
lemma faceClosure_finiteHull (A : Finset (Set V))
    (hvertices : ∀ P ∈ A, ∃ s : Finset V, P = convexHull ℝ (s : Set V)) :
    ∀ P ∈ faceClosure A, ∃ s : Finset V, s.Nonempty ∧ P = convexHull ℝ (s : Set V) := by
  intro Q hQ
  obtain ⟨P, hP, hne, hface⟩ := (mem_faceClosure A hvertices Q).mp hQ
  obtain ⟨t, rfl⟩ := hvertices P hP
  obtain ⟨s, _, rfl⟩ := hface.eq_convexHull_subset
  exact ⟨s, Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp hne), rfl⟩
variable [FiniteDimensional ℝ V] {J : Type*} [Fintype J]
theorem exists_embedded_canonical_cutTriangulation (A : Finset (Set V))
    (hdata : ∀ P ∈ A, Nonempty (CellData P))
    (hinter : ∀ P ∈ A, ∀ Q ∈ A, SupportingFace (P ∩ Q) P)
    (f : V →ₗ[ℝ] W) (hf : Function.Injective f)
    (a : J → W →ₗ[ℝ] ℝ) (b : J → ℝ) :
    ∃ B : CellTriangulation (A.image fun P => f '' P),
      B.complex.faces = chainFaces
        (faceClosure (cutParents (A.image fun P => f '' P) a b)) canonicalCenter ∧
      ∀ P ∈ A, ∀ s : J → Bool,
        RespectsSet B.complex (cutCell (f '' P) a b s) := by
  let a' : J → V →ₗ[ℝ] ℝ := fun j => (a j).comp f
  obtain ⟨B, hB, htr⟩ := exists_canonical_cutTriangulation A hdata hinter a' b
  have hv : ∀ P ∈ cutParents A a' b, ∃ s : Finset V, P = convexHull ℝ (s : Set V) := by
    intro P hP
    obtain ⟨Q, hQ, s, rfl, hne⟩ := (mem_cutParents A a' b P).mp hP
    obtain ⟨q⟩ := hdata Q hQ
    exact (cutCell_nonempty_data q a' b s hne).2
  refine ⟨B.affineImage f.toAffineMap hf, ?_, ?_⟩
  · change (fun s : Finset V => s.map ⟨f, hf⟩) '' B.complex.faces = _
    rw [hB, cutParents_linear_image]
    change (fun s : Finset V => s.map ⟨f.toAffineMap, hf⟩) ''
      chainFaces (faceClosure (cutParents A a' b)) canonicalCenter =
      chainFaces (faceClosure ((cutParents A a' b).image
        fun P => f.toAffineMap '' P)) canonicalCenter
    rw [faceClosure_affine_map_injective f.toAffineMap hf _ hv]
    exact (canonical_chainFaces_map_injective _ f.toAffineMap hf
      (faceClosure_finiteHull _ hv)).symm
  · intro P hP s
    have hh := (htr P hP s).affine_image f.toAffineMap hf
    change RespectsSet (B.affineImage f.toAffineMap hf).complex (f '' cutCell P a' b s) at hh
    rwa [cutCell_linear_image] at hh
end BassTrace.Sparse.Cuts
end OAI
end Mod_CutNaturality

section Mod_DirectedCuts
namespace OAI
namespace BassTrace.Sparse.Cuts
open Set Finset
open scoped Classical
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
section ArbitraryAmbientComplex
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem exists_finite_coordinate_patch (K : Geometry.SimplicialComplex ℝ V)
    (hK : K.faces.Finite) :
    ∃ U : Submodule ℝ V, FiniteDimensional ℝ U ∧
      ∀ s ∈ K.faces, (s : Set V) ⊆ Set.range U.subtype := by
  let S : Finset V := hK.toFinset.biUnion id
  let U : Submodule ℝ V := Submodule.span ℝ (S : Set V)
  refine ⟨U, FiniteDimensional.span_of_finite ℝ S.finite_toSet, ?_⟩
  intro s hs x hx
  have hxS : x ∈ S := Finset.mem_biUnion.mpr ⟨s, by simpa using hs, hx⟩
  exact ⟨⟨x, Submodule.subset_span hxS⟩, rfl⟩
end ArbitraryAmbientComplex
section FiniteComplexPatches
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
public noncomputable def complexParents (K : Geometry.SimplicialComplex ℝ V) (hK : K.faces.Finite) :
    Finset (Set V) := hK.toFinset.image fun (s : Finset V) => convexHull ℝ (s : Set V)
lemma mem_complexParents (K : Geometry.SimplicialComplex ℝ V) (hK : K.faces.Finite)
    (P : Set V) : P ∈ complexParents K hK ↔
      ∃ s ∈ K.faces, P = convexHull ℝ (s : Set V) := by
  simp only [complexParents, Finset.mem_image, Set.Finite.mem_toFinset, eq_comm]
lemma complexParents_affineImage (K : Geometry.SimplicialComplex ℝ V)
    (hK : K.faces.Finite) (f : V →ᵃ[ℝ] W) (hf : Function.Injective f) :
    complexParents (affineImageComplex K f hf) (affineImageComplex_finite K f hf hK) =
      (complexParents K hK).image (fun P => f '' P) := by
  apply Finset.ext
  intro P
  rw [mem_complexParents, Finset.mem_image]
  constructor
  · rintro ⟨s, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨convexHull ℝ (t : Set V), (mem_complexParents K hK _).mpr ⟨t, ht, rfl⟩, ?_⟩
    rw [Finset.coe_map]
    exact f.image_convexHull (t : Set V)
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨t, ht, rfl⟩ := (mem_complexParents K hK Q).mp hQ
    refine ⟨t.map ⟨f,hf⟩, ⟨t, ht, rfl⟩, ?_⟩
    rw [Finset.coe_map]
    exact f.image_convexHull (t : Set V)
lemma complexParents_space (K : Geometry.SimplicialComplex ℝ V) (hK : K.faces.Finite) :
    familySpace (complexParents K hK) = K.space := by
  ext x
  constructor
  · rintro ⟨P, hP, hx⟩
    obtain ⟨s, hs, rfl⟩ := (mem_complexParents K hK P).mp hP
    exact Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s, hs, hx⟩
  · intro hx
    obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    exact ⟨_, (mem_complexParents K hK _).mpr ⟨s, hs, rfl⟩, hx⟩
theorem exists_canonical_simplicialCuts (K : Geometry.SimplicialComplex ℝ V)
    (hK : K.faces.Finite) {J : Type*} [Fintype J]
    (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ) :
    ∃ B : CellTriangulation (complexParents K hK),
      B.complex.faces = chainFaces
        (faceClosure (cutParents (complexParents K hK) a b)) canonicalCenter ∧
      ∀ s ∈ K.faces, ∀ e : J → Bool,
        RespectsSet B.complex (cutCell (convexHull ℝ (s : Set V)) a b e) := by
  obtain ⟨U, hdim, hU⟩ := exists_finite_coordinate_patch K hK
  let : FiniteDimensional ℝ U := hdim
  let f := U.subtype
  have hf : Function.Injective f := U.subtype_injective
  let L := affinePreimageComplex K f.toAffineMap hf
  have hL : L.faces.Finite := affinePreimageComplex_finite K f.toAffineMap hf hK
  have hLK : affineImageComplex L f.toAffineMap hf = K :=
    affineImage_preimage_complex K f.toAffineMap hf hU
  have hA : (complexParents L hL).image (fun P => f '' P) = complexParents K hK := by
    have hh := complexParents_affineImage L hL f.toAffineMap hf
    change (complexParents L hL).image (fun P => f.toAffineMap '' P) = _
    simpa only [hLK] using hh.symm
  have hdata : ∀ P ∈ complexParents L hL, Nonempty (CellData P) := by
    intro P hP
    obtain ⟨t, ht, rfl⟩ := (mem_complexParents L hL P).mp hP
    exact simplex_has_cellData t (L.nonempty_of_mem_faces ht) (L.indep ht)
  have hinter : ∀ P ∈ complexParents L hL, ∀ Q ∈ complexParents L hL,
      SupportingFace (P ∩ Q) P := by
    intro P hP Q hQ
    obtain ⟨s, hs, rfl⟩ := (mem_complexParents L hL P).mp hP
    obtain ⟨t, ht, rfl⟩ := (mem_complexParents L hL Q).mp hQ
    rw [L.convexHull_inter_convexHull hs ht, ← Finset.coe_inter]
    exact simplex_face_supporting s (s ∩ t) (L.indep hs) Finset.inter_subset_left
  obtain ⟨B, hB, htr⟩ := exists_embedded_canonical_cutTriangulation
    (complexParents L hL) hdata hinter f hf a b
  have htr' : ∀ P ∈ (complexParents L hL).image (fun P => f '' P), ∀ e : J → Bool,
      RespectsSet B.complex (cutCell P a b e) := by
    intro P hP e
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
    exact htr Q hQ e
  have hres : ∃ C : CellTriangulation ((complexParents L hL).image (fun P => f '' P)),
      C.complex.faces = chainFaces
        (faceClosure (cutParents ((complexParents L hL).image (fun P => f '' P)) a b)) canonicalCenter ∧
      ∀ P ∈ (complexParents L hL).image (fun P => f '' P), ∀ e : J → Bool,
        RespectsSet C.complex (cutCell P a b e) := ⟨B, hB, htr'⟩
  rw [hA] at hres
  obtain ⟨C, hC, hCt⟩ := hres
  exact ⟨C, hC, fun s hs e => hCt _ ((mem_complexParents K hK _).mpr ⟨s, hs, rfl⟩) e⟩
end FiniteComplexPatches
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
public def directedUnionComplex {I : Type*} (K : I → Geometry.SimplicialComplex ℝ V)
    (hK : Directed (· ≤ ·) K) : Geometry.SimplicialComplex ℝ V where
  faces := {s | ∃ i, s ∈ (K i).faces}
  indep := by
    rintro s ⟨i, hi⟩
    exact (K i).indep hi
  isRelLowerSet_faces := by
    rintro s ⟨i, hi⟩
    exact ⟨(K i).nonempty_of_mem_faces hi, fun t hts ht =>
      ⟨i, (K i).down_closed hi hts ht⟩⟩
  inter_subset_convexHull := by
    rintro s t ⟨i, hi⟩ ⟨j, hj⟩
    obtain ⟨k, hik, hjk⟩ := hK i j
    exact (K k).inter_subset_convexHull (hik hi) (hjk hj)
lemma directedUnionComplex_space {I : Type*} (K : I → Geometry.SimplicialComplex ℝ V)
    (hK : Directed (· ≤ ·) K) : (directedUnionComplex K hK).space = ⋃ i, (K i).space := by
  ext x
  simp only [Geometry.SimplicialComplex.mem_space_iff, Set.mem_iUnion]
  exact ⟨fun ⟨s, ⟨i, hs⟩, hx⟩ => ⟨i, s, hs, hx⟩,
    fun ⟨i, s, hs, hx⟩ => ⟨s, ⟨i, hs⟩, hx⟩⟩
public def finitePatch (K : Geometry.SimplicialComplex ℝ V)
    (A : Finset (Finset V)) (hA : ∀ s ∈ A, s ∈ K.faces) : Geometry.SimplicialComplex ℝ V where
  faces := {s | s.Nonempty ∧ ∃ t ∈ A, s ⊆ t}
  indep := by
    rintro s ⟨hs, t, ht, hst⟩
    exact K.indep (K.down_closed (hA t ht) hst hs)
  isRelLowerSet_faces := by
    rintro s ⟨hs, t, ht, hst⟩
    exact ⟨hs, fun u hus hu => ⟨hu, t, ht, hus.trans hst⟩⟩
  inter_subset_convexHull := by
    rintro s t ⟨hs, u, hu, hsu⟩ ⟨ht, v, hv, htv⟩
    exact K.inter_subset_convexHull (K.down_closed (hA u hu) hsu hs)
      (K.down_closed (hA v hv) htv ht)
lemma finitePatch_finite (K : Geometry.SimplicialComplex ℝ V)
    (A : Finset (Finset V)) (hA : ∀ s ∈ A, s ∈ K.faces) :
    (finitePatch K A hA).faces.Finite := by
  classical
  apply (A.biUnion Finset.powerset).finite_toSet.subset
  rintro s ⟨_, t, ht, hst⟩
  exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_powerset.mpr hst⟩
lemma finitePatch_mono (K : Geometry.SimplicialComplex ℝ V)
    {A B : Finset (Finset V)} (hA : ∀ s ∈ A, s ∈ K.faces) (hB : ∀ s ∈ B, s ∈ K.faces)
    (hAB : A ⊆ B) : finitePatch K A hA ≤ finitePatch K B hB := by
  rintro s ⟨hs, t, ht, hst⟩
  exact ⟨hs, t, hAB ht, hst⟩
lemma mem_finitePatch (K : Geometry.SimplicialComplex ℝ V)
    (A : Finset (Finset V)) (hA : ∀ s ∈ A, s ∈ K.faces) {s : Finset V} (hs : s ∈ A) :
    s ∈ (finitePatch K A hA).faces :=
  ⟨K.nonempty_of_mem_faces (hA s hs), s, hs, Finset.Subset.refl s⟩
end BassTrace.Sparse.Cuts
end OAI
end Mod_DirectedCuts

section Mod_LocalCuts
namespace OAI
namespace BassTrace.Sparse.Cuts
open Set Finset
open scoped Classical
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
section LocallyFiniteCuts
variable {V J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma faceClosure_mono {A B : Finset (Set V)} (h : A ⊆ B) :
    faceClosure A ⊆ faceClosure B := by
  classical
  intro P hP
  obtain ⟨Q, hQ, hPQ⟩ := Finset.mem_biUnion.mp hP
  exact Finset.mem_biUnion.mpr ⟨Q, h hQ, hPQ⟩
omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
lemma chainFaces_mono {A B : Finset (Set V)} {c : Set V → V} (h : A ⊆ B) :
    chainFaces A c ⊆ chainFaces B c := by
  rintro s ⟨t, hn, ht, hc, he⟩
  exact ⟨t, hn, ht.trans h, hc, he⟩
lemma cutCell_extend_irrelevant (P : Set V) (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ)
    {I L : Finset J} (hIL : I ⊆ L) (s : I → Bool)
    (hz : ∀ j ∈ L, j ∉ I → ∀ x ∈ P, a j x = 0)
    (hb : ∀ j ∈ L, 0 ≤ b j) :
    ∃ t : L → Bool, cutCell P (fun j : I => a j) (fun j : I => b j) s =
      cutCell P (fun j : L => a j) (fun j : L => b j) t := by
  classical
  let t : L → Bool := fun j => if h : j.val ∈ I then s ⟨j.val, h⟩ else true
  refine ⟨t, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hs⟩
    refine ⟨hx, ?_⟩
    intro j
    by_cases hj : j.val ∈ I
    · simpa only [signedForm, signedBound, t, dif_pos hj] using hs ⟨j.val, hj⟩
    · simp only [signedForm, signedBound, t, dif_neg hj, ↓reduceIte]
      rw [hz j.val j.property hj x hx]
      exact hb j.val j.property
  · rintro ⟨hx, ht⟩
    refine ⟨hx, ?_⟩
    intro j
    simpa only [signedForm, signedBound, t, dif_pos j.property] using
      ht ⟨j.val, hIL j.property⟩
lemma cutParents_mono_irrelevant {A B : Finset (Set V)} (hAB : A ⊆ B)
    (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ) {I L : Finset J} (hIL : I ⊆ L)
    (hz : ∀ P ∈ A, ∀ j ∈ L, j ∉ I → ∀ x ∈ P, a j x = 0)
    (hb : ∀ j ∈ L, 0 ≤ b j) :
    cutParents A (fun j : I => a j) (fun j : I => b j) ⊆
      cutParents B (fun j : L => a j) (fun j : L => b j) := by
  intro Q hQ
  obtain ⟨P, hP, s, rfl, hn⟩ := (mem_cutParents _ _ _ _).mp hQ
  obtain ⟨t, ht⟩ := cutCell_extend_irrelevant P a b hIL s (hz P hP) hb
  exact (mem_cutParents _ _ _ _).mpr ⟨P, hAB hP, t, ht, hn⟩
lemma complexParents_mono {K L : Geometry.SimplicialComplex ℝ V}
    (hK : K.faces.Finite) (hL : L.faces.Finite) (hKL : K ≤ L) :
    complexParents K hK ⊆ complexParents L hL := by
  intro P hP
  obtain ⟨s, hs, rfl⟩ := (mem_complexParents K hK P).mp hP
  exact (mem_complexParents L hL _).mpr ⟨s, hKL hs, rfl⟩
lemma finiteComplex_space_finiteHull (K : Geometry.SimplicialComplex ℝ V)
    (hK : K.faces.Finite) (hc : Convex ℝ K.space) :
    ∃ s : Finset V, K.space = convexHull ℝ (s : Set V) := by
  classical
  let s : Finset V := hK.toFinset.biUnion id
  refine ⟨s, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨t, ht, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    apply convexHull_mono (t := (s : Set V)) ?_ hx
    intro y hy
    exact Finset.mem_biUnion.mpr ⟨t, by simpa using ht, hy⟩
  · apply convexHull_min ?_ hc
    intro x hx
    obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.mp hx
    exact K.subset_space (by simpa using ht) hx
lemma finiteHull_of_respects (K : Geometry.SimplicialComplex ℝ V) (hK : K.faces.Finite)
    (P : Set V) (hc : Convex ℝ P) (hP : P ⊆ K.space) (htr : RespectsSet K P) :
    ∃ s : Finset V, P = convexHull ℝ (s : Set V) := by
  have he : (restrictComplex K P).space = P := by
    rw [restrictComplex_space_of_respects K P htr]
    exact Set.inter_eq_right.mpr hP
  obtain ⟨s, hs⟩ := finiteComplex_space_finiteHull (restrictComplex K P)
    (restrictComplex_finite K P hK) (he.symm ▸ hc)
  exact ⟨s, he.symm.trans hs⟩
lemma cutParents_finiteHull_simplicial (K : Geometry.SimplicialComplex ℝ V)
    (hK : K.faces.Finite) {I : Type*} [Fintype I]
    (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) :
    ∀ P ∈ cutParents (complexParents K hK) a b,
      ∃ s : Finset V, P = convexHull ℝ (s : Set V) := by
  obtain ⟨B, _, htr⟩ := exists_canonical_simplicialCuts K hK a b
  intro P hP
  obtain ⟨Q, hQ, e, rfl, _⟩ := (mem_cutParents _ _ _ _).mp hP
  obtain ⟨t, ht, rfl⟩ := (mem_complexParents K hK Q).mp hQ
  apply finiteHull_of_respects B.complex B.finite _
    ((convex_convexHull ℝ _).inter (convex_cell _ _)) ?_ (htr t ht e)
  rw [B.space, complexParents_space]
  exact Set.inter_subset_left.trans (K.convexHull_subset_space ht)
lemma canonicalCenter_supporting_iff {P Q : Set V}
    (hn : Q.Nonempty) (hv : ∃ s : Finset V, Q = convexHull ℝ (s : Set V))
    (hface : SupportingFace (Q ∩ P) Q) : canonicalCenter Q ∈ P ↔ Q ⊆ P := by
  obtain ⟨s, rfl⟩ := hv
  have hs : s.Nonempty := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp hn)
  have hmem := canonicalCenter_mem_finiteHull hs
  constructor
  · intro hc
    obtain ⟨f, b, hf, he⟩ := hface
    have hcb : f (canonicalCenter (convexHull ℝ (s : Set V))) = b :=
      (he.subset ⟨hmem, hc⟩).2
    intro x hx
    exact (he.symm.subset ⟨hx, canonicalCenter_supports_finiteHull hs f b hf hcb x hx⟩).2
  · exact fun h => h hmem
lemma simplicialParents_inter_supporting (K : Geometry.SimplicialComplex ℝ V)
    (hK : K.faces.Finite) {P Q : Set V} (hP : P ∈ complexParents K hK)
    (hQ : Q ∈ complexParents K hK) : SupportingFace (P ∩ Q) P := by
  obtain ⟨s, hs, rfl⟩ := (mem_complexParents _ _ _).mp hP
  obtain ⟨t, ht, rfl⟩ := (mem_complexParents _ _ _).mp hQ
  rw [K.convexHull_inter_convexHull hs ht, ← Finset.coe_inter]
  exact simplex_face_supporting s (s ∩ t) (K.indep hs) Finset.inter_subset_left
lemma cutParents_mono {I : Type*} [Fintype I] {A B : Finset (Set V)}
    (hAB : A ⊆ B) (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) :
    cutParents A a b ⊆ cutParents B a b := by
  intro P hP
  obtain ⟨Q, hQ, e, he, hn⟩ := (mem_cutParents _ _ _ _).mp hP
  exact (mem_cutParents _ _ _ _).mpr ⟨Q, hAB hQ, e, he, hn⟩
lemma faceClosure_cutParents_filter {I : Type*} [Fintype I]
    (A : Finset (Set V)) (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hv : ∀ Q ∈ cutParents A a b, ∃ s : Finset V, Q = convexHull ℝ (s : Set V))
    (hi : ∀ P ∈ A, ∀ Q ∈ A, SupportingFace (P ∩ Q) P)
    {P : Set V} (hP : P ∈ A) :
    (faceClosure (cutParents A a b)).filter (fun Q => Q ⊆ P) =
      faceClosure (cutParents {P} a b) := by
  classical
  have hsub : cutParents {P} a b ⊆ cutParents A a b :=
    cutParents_mono (Finset.singleton_subset_iff.mpr hP) a b
  have hvP := fun Q hQ => hv Q (hsub hQ)
  apply Finset.ext
  intro Q
  rw [Finset.mem_filter, mem_faceClosure _ hv, mem_faceClosure _ hvP]
  constructor
  · rintro ⟨⟨R, hR, hn, hQR⟩, hQP⟩
    obtain ⟨S, hS, e, rfl, _⟩ := (mem_cutParents _ _ _ _).mp hR
    let X := cutCell P a b e
    have hQX : Q ⊆ X := fun x hx => ⟨hQP hx, (hQR.subset hx).2⟩
    have hX : X ∈ cutParents {P} a b :=
      (mem_cutParents _ _ _ _).mpr ⟨P, Finset.mem_singleton_self _, e, rfl, hn.mono hQX⟩
    obtain ⟨s, hs⟩ := hvP X hX
    have hface := (supportingFace_self X).inter_of_parent_inter hQR
      (cutCell_inter_parents_supporting (hi P hP S hS) a b e e) hs
    rw [Set.inter_eq_right.mpr hQX] at hface
    exact ⟨X, hX, hn, hface⟩
  · rintro ⟨R, hR, hn, hQR⟩
    refine ⟨⟨R, hsub hR, hn, hQR⟩, ?_⟩
    obtain ⟨S, hS, e, rfl, _⟩ := (mem_cutParents _ _ _ _).mp hR
    have hSP : S = P := Finset.mem_singleton.mp hS
    subst S
    exact hQR.subset.trans Set.inter_subset_left
lemma canonical_chainFaces_restrict_parent {I : Type*} [Fintype I]
    (A : Finset (Set V)) (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hv : ∀ Q ∈ cutParents A a b, ∃ s : Finset V, Q = convexHull ℝ (s : Set V))
    (hi : ∀ P ∈ A, ∀ Q ∈ A, SupportingFace (P ∩ Q) P)
    {P : Set V} (hP : P ∈ A) (s : Finset V) :
    s ∈ chainFaces (faceClosure (cutParents A a b)) canonicalCenter ∧ (s : Set V) ⊆ P ↔
      s ∈ chainFaces (faceClosure (cutParents {P} a b)) canonicalCenter := by
  have hc : ∀ Q ∈ faceClosure (cutParents A a b), canonicalCenter Q ∈ P ↔ Q ⊆ P := by
    intro Q hQ
    obtain ⟨R, hR, hn, hQR⟩ := (mem_faceClosure _ hv Q).mp hQ
    obtain ⟨v, hvR⟩ := hv R hR
    have hvQ : ∃ u : Finset V, Q = convexHull ℝ (u : Set V) := by
      rw [hvR] at hQR
      obtain ⟨u, _, hu⟩ := hQR.eq_convexHull_subset
      exact ⟨u, hu⟩
    obtain ⟨S, hS, e, rfl, _⟩ := (mem_cutParents _ _ _ _).mp hR
    exact canonicalCenter_supporting_iff hn hvQ
      ((hi S hS P hP).inter_restrict (hQR.subset.trans Set.inter_subset_left))
  rw [chainFaces_restrict _ _ P hc s, faceClosure_cutParents_filter A a b hv hi hP]
lemma cutCell_restrict_irrelevant (P : Set V) (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ)
    {I L : Finset J} (hIL : I ⊆ L) (t : L → Bool)
    (hz : ∀ j ∈ L, j ∉ I → ∀ x ∈ P, a j x = 0)
    (hb : ∀ j ∈ L, 0 < b j)
    (hn : (cutCell P (fun j : L => a j) (fun j : L => b j) t).Nonempty) :
    cutCell P (fun j : L => a j) (fun j : L => b j) t =
      cutCell P (fun j : I => a j) (fun j : I => b j)
        (fun j => t ⟨j.val, hIL j.property⟩) := by
  classical
  obtain ⟨z, hzP, hzt⟩ := hn
  have ht {j : L} (hj : j.val ∉ I) : t j = true := by
    have hh := hzt j
    have hzero := hz j.val j.property hj z hzP
    cases he : t j
    · simp only [signedForm, signedBound, he, Bool.false_eq_true, ↓reduceIte,
        LinearMap.neg_apply, hzero, neg_zero] at hh
      linarith [hb j.val j.property]
    · rfl
  ext x
  constructor
  · rintro ⟨hx, hxL⟩
    exact ⟨hx, fun j => hxL ⟨j.val, hIL j.property⟩⟩
  · rintro ⟨hx, hxI⟩
    refine ⟨hx, ?_⟩
    intro j
    by_cases hj : j.val ∈ I
    · exact hxI ⟨j.val, hj⟩
    · simp only [signedForm, signedBound, ht hj, ↓reduceIte, hz j.val j.property hj x hx]
      exact (hb j.val j.property).le
lemma cutParents_eq_irrelevant (A : Finset (Set V))
    (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ) {I L : Finset J} (hIL : I ⊆ L)
    (hz : ∀ P ∈ A, ∀ j ∈ L, j ∉ I → ∀ x ∈ P, a j x = 0)
    (hb : ∀ j ∈ L, 0 < b j) :
    cutParents A (fun j : I => a j) (fun j : I => b j) =
      cutParents A (fun j : L => a j) (fun j : L => b j) := by
  apply Finset.Subset.antisymm
  · exact cutParents_mono_irrelevant (Finset.Subset.refl _) a b hIL hz
      (fun j hj => (hb j hj).le)
  · intro Q hQ
    obtain ⟨P, hP, e, rfl, hn⟩ := (mem_cutParents _ _ _ _).mp hQ
    exact (mem_cutParents _ _ _ _).mpr ⟨P, hP, _,
      cutCell_restrict_irrelevant P a b hIL e (hz P hP) hb hn, hn⟩
omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
lemma chainFaces_finite (F : Finset (Set V)) (c : Set V → V) : (chainFaces F c).Finite := by
  classical
  apply (F.powerset.image (fun t : Finset (Set V) => t.image c)).finite_toSet.subset
  rintro s ⟨t, _, ht, _, rfl⟩
  exact Finset.mem_image_of_mem _ (Finset.mem_powerset.mpr ht)
public structure LocalCutData (K : Geometry.SimplicialComplex ℝ V) (J : Type*) where
  form : J → V →ₗ[ℝ] ℝ
  level : J → ℝ
  positive : ∀ j, 0 < level j
  relevant : Finset V → Finset J
  vanish : ∀ s ∈ K.faces, ∀ j, j ∉ relevant s →
    ∀ x ∈ convexHull ℝ (s : Set V), form j x = 0
public abbrev CutPatch (K : Geometry.SimplicialComplex ℝ V) :=
  {A : Finset (Finset V) // ∀ s ∈ A, s ∈ K.faces}
lemma finitePatch_le (K : Geometry.SimplicialComplex ℝ V) (p : CutPatch K) :
    finitePatch K p.val p.property ≤ K := by
  rintro s ⟨hs, t, ht, hst⟩
  exact K.down_closed (p.property t ht) hst hs
namespace LocalCutData
variable {K : Geometry.SimplicialComplex ℝ V} (d : LocalCutData K J)
public noncomputable def patchIndices (p : CutPatch K) : Finset J := p.val.biUnion d.relevant
lemma patchIndices_mono {p q : CutPatch K} (hpq : p.val ⊆ q.val) :
    d.patchIndices p ⊆ d.patchIndices q := by
  classical
  intro j hj
  obtain ⟨s, hs, hj⟩ := Finset.mem_biUnion.mp hj
  exact Finset.mem_biUnion.mpr ⟨s, hpq hs, hj⟩
lemma patch_vanish (p : CutPatch K) (P : Set V)
    (hP : P ∈ complexParents (finitePatch K p.val p.property)
      (finitePatch_finite K p.val p.property)) (j : J) (hj : j ∉ d.patchIndices p) :
    ∀ x ∈ P, d.form j x = 0 := by
  classical
  obtain ⟨s, ⟨_, t, ht, hst⟩, rfl⟩ := (mem_complexParents _ _ P).mp hP
  have hjt : j ∉ d.relevant t := fun h =>
    hj (Finset.mem_biUnion.mpr ⟨t, ht, h⟩)
  exact fun x hx => d.vanish t (p.property t ht) j hjt x (convexHull_mono hst hx)
public noncomputable def patchTriangulation (p : CutPatch K) :
    CellTriangulation (complexParents (finitePatch K p.val p.property)
      (finitePatch_finite K p.val p.property)) :=
  Classical.choose (exists_canonical_simplicialCuts (finitePatch K p.val p.property)
    (finitePatch_finite K p.val p.property)
    (fun j : d.patchIndices p => d.form j) (fun j : d.patchIndices p => d.level j))
lemma patchTriangulation_faces (p : CutPatch K) :
    (d.patchTriangulation p).complex.faces = chainFaces
      (faceClosure (cutParents (complexParents (finitePatch K p.val p.property)
        (finitePatch_finite K p.val p.property))
        (fun j : d.patchIndices p => d.form j) (fun j : d.patchIndices p => d.level j)))
      canonicalCenter :=
  (Classical.choose_spec (exists_canonical_simplicialCuts (finitePatch K p.val p.property)
    (finitePatch_finite K p.val p.property)
    (fun j : d.patchIndices p => d.form j) (fun j : d.patchIndices p => d.level j))).1
lemma patchTriangulation_trace (p : CutPatch K) (s : Finset V)
    (hs : s ∈ (finitePatch K p.val p.property).faces) (e : d.patchIndices p → Bool) :
    RespectsSet (d.patchTriangulation p).complex
      (cutCell (convexHull ℝ (s : Set V))
        (fun j : d.patchIndices p => d.form j) (fun j : d.patchIndices p => d.level j) e) :=
  (Classical.choose_spec (exists_canonical_simplicialCuts (finitePatch K p.val p.property)
    (finitePatch_finite K p.val p.property)
    (fun j : d.patchIndices p => d.form j) (fun j : d.patchIndices p => d.level j))).2 s hs e
lemma patchTriangulation_mono {p q : CutPatch K} (hpq : p.val ⊆ q.val) :
    (d.patchTriangulation p).complex ≤ (d.patchTriangulation q).complex := by
  intro s hs
  change s ∈ (d.patchTriangulation p).complex.faces at hs
  change s ∈ (d.patchTriangulation q).complex.faces
  rw [d.patchTriangulation_faces] at hs ⊢
  refine chainFaces_mono (faceClosure_mono (cutParents_mono_irrelevant ?_
    d.form d.level (d.patchIndices_mono hpq) ?_ ?_)) hs
  · exact complexParents_mono _ _ (finitePatch_mono K p.property q.property hpq)
  · intro P hP j _ hj
    exact d.patch_vanish p P hP j hj
  · exact fun j _ => (d.positive j).le
lemma patchTriangulation_directed : Directed (· ≤ ·) (fun p : CutPatch K =>
    (d.patchTriangulation p).complex) := by
  classical
  intro p q
  let u : CutPatch K := ⟨p.val ∪ q.val, fun s hs => (Finset.mem_union.mp hs).elim
    (p.property s) (q.property s)⟩
  exact ⟨u, d.patchTriangulation_mono Finset.subset_union_left,
    d.patchTriangulation_mono Finset.subset_union_right⟩
public noncomputable def globalComplex : Geometry.SimplicialComplex ℝ V :=
  directedUnionComplex (fun p : CutPatch K => (d.patchTriangulation p).complex)
    d.patchTriangulation_directed
lemma globalComplex_space : d.globalComplex.space = K.space := by
  change (directedUnionComplex _ d.patchTriangulation_directed).space = _
  rw [directedUnionComplex_space]
  ext x
  constructor
  · intro hx
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hx
    rw [(d.patchTriangulation p).space, complexParents_space] at hp
    obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hp
    exact Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s, finitePatch_le K p hs, hx⟩
  · intro hx
    obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    let p : CutPatch K := ⟨{s}, by simpa using hs⟩
    apply Set.mem_iUnion.mpr
    refine ⟨p, ?_⟩
    rw [(d.patchTriangulation p).space, complexParents_space]
    exact Geometry.SimplicialComplex.mem_space_iff.mpr
      ⟨s, mem_finitePatch K p.val p.property (Finset.mem_singleton_self s), hx⟩
lemma globalComplex_carrier {s : Finset V} (hs : s ∈ d.globalComplex.faces) :
    ∃ t ∈ K.faces, convexHull ℝ (s : Set V) ⊆ convexHull ℝ (t : Set V) := by
  obtain ⟨p, hp⟩ := hs
  obtain ⟨P, hP, hsP⟩ := (d.patchTriangulation p).carrier s hp
  obtain ⟨t, ht, rfl⟩ := (mem_complexParents _ _ P).mp hP
  exact ⟨t, finitePatch_le K p ht, hsP⟩
lemma globalComplex_trace (s : Finset V) (hs : s ∈ K.faces) :
    RespectsSet d.globalComplex (convexHull ℝ (s : Set V)) := by
  classical
  rintro t ⟨p, hp⟩
  let q : CutPatch K := ⟨insert s p.val, by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hs
    · exact p.property u hu⟩
  have hpq : p.val ⊆ q.val := Finset.subset_insert _ _
  have hsq : s ∈ (finitePatch K q.val q.property).faces :=
    mem_finitePatch K q.val q.property (Finset.mem_insert_self _ _)
  exact (d.patchTriangulation q).trace _ ((mem_complexParents _ _ _).mpr ⟨s, hsq, rfl⟩)
    t (d.patchTriangulation_mono hpq hp)
lemma globalComplex_cut_trace (s : Finset V) (hs : s ∈ K.faces)
    (e : d.relevant s → Bool) : RespectsSet d.globalComplex
      (cutCell (convexHull ℝ (s : Set V)) (fun j : d.relevant s => d.form j)
        (fun j : d.relevant s => d.level j) e) := by
  classical
  rintro t ⟨p, hp⟩
  let q : CutPatch K := ⟨insert s p.val, by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hs
    · exact p.property u hu⟩
  have hsq : s ∈ (finitePatch K q.val q.property).faces :=
    mem_finitePatch K q.val q.property (Finset.mem_insert_self _ _)
  have hi : d.relevant s ⊆ d.patchIndices q := fun j hj =>
    Finset.mem_biUnion.mpr ⟨s, Finset.mem_insert_self _ _, hj⟩
  obtain ⟨e', he⟩ := cutCell_extend_irrelevant (convexHull ℝ (s : Set V))
    d.form d.level hi e (fun j _ hj => d.vanish s hs j hj) (fun j _ => (d.positive j).le)
  rw [he]
  exact d.patchTriangulation_trace q s hsq e' t
    (d.patchTriangulation_mono (Finset.subset_insert _ _) hp)
lemma patchTriangulation_restrict_faces (p : CutPatch K) (s : Finset V)
    (hs : s ∈ p.val) :
    (restrictComplex (d.patchTriangulation p).complex
      (convexHull ℝ (s : Set V))).faces =
      chainFaces (faceClosure (cutParents {convexHull ℝ (s : Set V)}
        (fun j : d.relevant s => d.form j) (fun j : d.relevant s => d.level j)))
        canonicalCenter := by
  classical
  let L := finitePatch K p.val p.property
  have hsL : s ∈ L.faces := mem_finitePatch K p.val p.property hs
  have hsub : d.relevant s ⊆ d.patchIndices p := fun j hj =>
    Finset.mem_biUnion.mpr ⟨s, hs, hj⟩
  have he := cutParents_eq_irrelevant {convexHull ℝ (s : Set V)}
    d.form d.level hsub (by
      intro P hP j _ hj x hx
      have hP' : P = convexHull ℝ (s : Set V) := Finset.mem_singleton.mp hP
      subst P
      exact d.vanish s (p.property s hs) j hj x hx)
    (fun j _ => d.positive j)
  ext t
  change t ∈ (d.patchTriangulation p).complex.faces ∧
    (t : Set V) ⊆ convexHull ℝ (s : Set V) ↔ _
  rw [d.patchTriangulation_faces]
  rw [canonical_chainFaces_restrict_parent _ _ _
    (cutParents_finiteHull_simplicial L (finitePatch_finite K p.val p.property) _ _)
    (fun P hP Q hQ => simplicialParents_inter_supporting L _ hP hQ)
    ((mem_complexParents L _ _).mpr ⟨s, hsL, rfl⟩)]
  rw [← he]
lemma globalComplex_restrict_faces (s : Finset V) (hs : s ∈ K.faces) :
    (restrictComplex d.globalComplex (convexHull ℝ (s : Set V))).faces =
      chainFaces (faceClosure (cutParents {convexHull ℝ (s : Set V)}
        (fun j : d.relevant s => d.form j) (fun j : d.relevant s => d.level j)))
        canonicalCenter := by
  classical
  ext t
  constructor
  · rintro ⟨⟨p, hp⟩, ht⟩
    let q : CutPatch K := ⟨insert s p.val, by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hs
      · exact p.property u hu⟩
    have hq : t ∈ (restrictComplex (d.patchTriangulation q).complex
        (convexHull ℝ (s : Set V))).faces :=
      ⟨d.patchTriangulation_mono (Finset.subset_insert _ _) hp, ht⟩
    rwa [d.patchTriangulation_restrict_faces q s (Finset.mem_insert_self _ _)] at hq
  · intro ht
    let p : CutPatch K := ⟨{s}, by simpa using hs⟩
    rw [← d.patchTriangulation_restrict_faces p s (Finset.mem_singleton_self _)] at ht
    exact ⟨⟨p, ht.1⟩, ht.2⟩
lemma globalComplex_restrict_finite (s : Finset V) (hs : s ∈ K.faces) :
    (restrictComplex d.globalComplex (convexHull ℝ (s : Set V))).faces.Finite := by
  rw [d.globalComplex_restrict_faces s hs]
  exact chainFaces_finite _ _
lemma globalComplex_restrict_space (s : Finset V) (hs : s ∈ K.faces) :
    (restrictComplex d.globalComplex (convexHull ℝ (s : Set V))).space =
      convexHull ℝ (s : Set V) := by
  rw [restrictComplex_space_of_respects _ _ (d.globalComplex_trace s hs),
    d.globalComplex_space]
  exact Set.inter_eq_right.mpr (K.convexHull_subset_space hs)
end LocalCutData
end LocallyFiniteCuts
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {I J : Type*} [Fintype I] [Fintype J]
omit [Fintype I] [Fintype J] in
lemma cutCell_reindex (P : Set V) (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ)
    (e : I ≃ J) (s : J → Bool) :
    cutCell P (a ∘ e) (b ∘ e) (s ∘ e) = cutCell P a b s := by
  ext x
  have h (i : I) :
      signedForm (a ∘ e) (s ∘ e) i x ≤ signedBound (b ∘ e) (s ∘ e) i ↔
      signedForm a s (e i) x ≤ signedBound b s (e i) := Iff.rfl
  change (x ∈ P ∧ ∀ i, signedForm (a ∘ e) (s ∘ e) i x ≤
    signedBound (b ∘ e) (s ∘ e) i) ↔
    (x ∈ P ∧ ∀ j, signedForm a s j x ≤ signedBound b s j)
  simp only [h]
  constructor
  · rintro ⟨hx, hle⟩
    exact ⟨hx, fun j => by simpa using hle (e.symm j)⟩
  · rintro ⟨hx, hle⟩
    exact ⟨hx, fun i => hle (e i)⟩
lemma cutParents_reindex (A : Finset (Set V)) (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ)
    (e : I ≃ J) : cutParents A (a ∘ e) (b ∘ e) = cutParents A a b := by
  classical
  apply Finset.ext
  intro Q
  rw [mem_cutParents, mem_cutParents]
  constructor
  · rintro ⟨P, hP, s, rfl, hn⟩
    let t : J → Bool := s ∘ e.symm
    have he : t ∘ e = s := by funext i; simp [t]
    rw [← he, cutCell_reindex] at hn ⊢
    exact ⟨P, hP, t, rfl, hn⟩
  · rintro ⟨P, hP, s, rfl, hn⟩
    refine ⟨P, hP, s ∘ e, ?_, hn⟩
    exact (cutCell_reindex P a b e s).symm
end BassTrace.Sparse.Cuts
end OAI
end Mod_LocalCuts

section Mod_GeometricSubcomplexes
namespace OAI
noncomputable section
namespace BassTrace
namespace Sparse
open Set
open scoped Topology
lemma locallyFinite_refinement {I J X : Type*} [TopologicalSpace X]
    {f : I → Set X} {g : J → Set X} (hf : LocallyFinite f)
    (c : J → I) (hc : ∀ j, g j ⊆ f (c j))
    (hfin : ∀ i, (c ⁻¹' {i}).Finite) : LocallyFinite g := by
  intro x
  obtain ⟨U, hU, hUf⟩ := hf x
  refine ⟨U, hU, ?_⟩
  have hb := hUf.biUnion (fun i _ => hfin i)
  apply hb.subset
  rintro j ⟨y, hy, hyU⟩
  exact Set.mem_iUnion₂.mpr ⟨c j, ⟨y, hc j hy, hyU⟩, rfl⟩
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
lemma simplicial_refinement_locallyFinite
    (K L : Geometry.SimplicialComplex ℝ V)
    (hK : LocallyFinite (fun s : K.faces => convexHull ℝ (s.val : Set V)))
    (hcarrier : ∀ s ∈ L.faces, ∃ t ∈ K.faces,
      convexHull ℝ (s : Set V) ⊆ convexHull ℝ (t : Set V))
    (hfin : ∀ t ∈ K.faces,
      {s ∈ L.faces | (s : Set V) ⊆ convexHull ℝ (t : Set V)}.Finite) :
    LocallyFinite (fun s : L.faces => convexHull ℝ (s.val : Set V)) := by
  classical
  choose c hcK hcs using hcarrier
  let carrier : L.faces → K.faces := fun s => ⟨c s.val s.property, hcK s.val s.property⟩
  apply locallyFinite_refinement hK carrier (fun s => hcs s.val s.property)
  intro t
  have ht := (hfin t.val t.property).preimage_embedding (Function.Embedding.subtype (fun s => s ∈ L.faces))
  apply ht.subset
  intro s hs
  have he : carrier s = t := hs
  refine ⟨s.property, ?_⟩
  have h := (subset_convexHull ℝ (s.val : Set V)).trans (hcs s.val s.property)
  change (s.val : Set V) ⊆ convexHull ℝ (t.val : Set V)
  rw [← congrArg Subtype.val he]
  exact h
end Sparse
namespace Sparse.Cuts
section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : Type*}
lemma LocalCutData.globalComplex_locallyFinite {K : Geometry.SimplicialComplex ℝ V}
    (d : LocalCutData K J)
    (hK : LocallyFinite (fun s : K.faces => convexHull ℝ (s.val : Set V))) :
    LocallyFinite (fun s : d.globalComplex.faces => convexHull ℝ (s.val : Set V)) := by
  apply simplicial_refinement_locallyFinite K d.globalComplex hK (fun _ => d.globalComplex_carrier)
  intro t ht
  exact d.globalComplex_restrict_finite t ht
end
section
open Set Finset
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
public def geometricRestriction (K : Geometry.SimplicialComplex ℝ E) (P : Set E) :
    Geometry.SimplicialComplex ℝ E where
  faces := {s | s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ P}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨K.nonempty_of_mem_faces hs.1, ?_⟩
    intro t hts ht
    exact ⟨K.down_closed hs.1 hts ht, (convexHull_mono hts).trans hs.2⟩
  indep hs := K.indep hs.1
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1
public def IsMarked (K : Geometry.SimplicialComplex ℝ E) (P : Set E) : Prop :=
  ∀ x ∈ P, ∃ s ∈ K.faces, x ∈ convexHull ℝ (s : Set E) ∧
    convexHull ℝ (s : Set E) ⊆ P
lemma geometricRestriction_le (K : Geometry.SimplicialComplex ℝ E) (P : Set E) :
    geometricRestriction K P ≤ K := fun _ hs => hs.1
lemma IsMarked.subset_space {K : Geometry.SimplicialComplex ℝ E} {P : Set E}
    (hP : IsMarked K P) : P ⊆ K.space := by
  intro x hx
  obtain ⟨s, hs, hxs, _⟩ := hP x hx
  exact K.convexHull_subset_space hs hxs
lemma IsMarked.restriction_space {K : Geometry.SimplicialComplex ℝ E} {P : Set E}
    (hP : IsMarked K P) : (geometricRestriction K P).space = P := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    exact hs.2 hxs
  · intro hx
    obtain ⟨s, hs, hxs, hsub⟩ := hP x hx
    exact Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s, ⟨hs, hsub⟩, hxs⟩
lemma isMarked_empty (K : Geometry.SimplicialComplex ℝ E) : IsMarked K ∅ := by
  intro x hx
  exact hx.elim
lemma isMarked_space (K : Geometry.SimplicialComplex ℝ E) : IsMarked K K.space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  exact ⟨s, hs, hxs, K.convexHull_subset_space hs⟩
lemma isMarked_simplex (K : Geometry.SimplicialComplex ℝ E) {s : Finset E}
    (hs : s ∈ K.faces) : IsMarked K (convexHull ℝ (s : Set E)) :=
  fun _ hx => ⟨s, hs, hx, subset_rfl⟩
lemma IsMarked.sUnion {K : Geometry.SimplicialComplex ℝ E} {A : Set (Set E)}
    (hA : ∀ P ∈ A, IsMarked K P) : IsMarked K (⋃₀ A) := by
  intro x hx
  obtain ⟨P, hP, hxP⟩ := Set.mem_sUnion.mp hx
  obtain ⟨s, hs, hxs, hsub⟩ := hA P hP x hxP
  exact ⟨s, hs, hxs, hsub.trans (Set.subset_sUnion_of_mem hP)⟩
lemma IsMarked.iUnion {K : Geometry.SimplicialComplex ℝ E} {I : Sort*}
    {P : I → Set E} (hP : ∀ i, IsMarked K (P i)) : IsMarked K (⋃ i, P i) := by
  intro x hx
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨s, hs, hxs, hsub⟩ := hP i x hxi
  exact ⟨s, hs, hxs, hsub.trans (Set.subset_iUnion P i)⟩
lemma IsMarked.union {K : Geometry.SimplicialComplex ℝ E} {P Q : Set E}
    (hP : IsMarked K P) (hQ : IsMarked K Q) : IsMarked K (P ∪ Q) := by
  intro x hx
  rcases hx with hx | hx
  · obtain ⟨s, hs, hxs, hsub⟩ := hP x hx
    exact ⟨s, hs, hxs, hsub.trans Set.subset_union_left⟩
  · obtain ⟨s, hs, hxs, hsub⟩ := hQ x hx
    exact ⟨s, hs, hxs, hsub.trans Set.subset_union_right⟩
lemma IsMarked.inter {K : Geometry.SimplicialComplex ℝ E} {P Q : Set E}
    (hP : IsMarked K P) (hQ : IsMarked K Q) : IsMarked K (P ∩ Q) := by
  classical
  intro x hx
  obtain ⟨s, hs, hxs, hsP⟩ := hP x hx.1
  obtain ⟨t, ht, hxt, htQ⟩ := hQ x hx.2
  have hxst : x ∈ convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull hs ht]
    exact ⟨hxs, hxt⟩
  have hne : (s ∩ t).Nonempty :=
    Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hxst⟩)
  refine ⟨s ∩ t, K.down_closed hs Finset.inter_subset_left hne, hxst, ?_⟩
  exact subset_inter ((convexHull_mono Finset.inter_subset_left).trans hsP)
    ((convexHull_mono Finset.inter_subset_right).trans htQ)
lemma IsMarked.refinement {K L : Geometry.SimplicialComplex ℝ E} {P : Set E}
    (hP : IsMarked K P)
    (hcover : ∀ s ∈ K.faces, IsMarked L (convexHull ℝ (s : Set E))) :
    IsMarked L P := by
  intro x hx
  obtain ⟨s, hs, hxs, hsP⟩ := hP x hx
  obtain ⟨t, ht, hxt, hts⟩ := hcover s hs x hxs
  exact ⟨t, ht, hxt, hts.trans hsP⟩
lemma card_lt_of_generic_hyperplane {s t : Finset E}
    (ht : AffineIndependent ℝ ((↑) : t → E))
    (hst : (t : Set E) ⊆ convexHull ℝ (s : Set E))
    (f : E →ₗ[ℝ] ℝ) (b : ℝ)
    (heq : ∀ x ∈ t, f x = b) (hne : ∃ x ∈ s, f x ≠ b) :
    t.card < s.card := by
  apply ht.card_lt_card_of_affineSpan_lt_affineSpan
  have hle : affineSpan ℝ (t : Set E) ≤ affineSpan ℝ (s : Set E) := by
    apply affineSpan_le.mpr
    exact hst.trans (convexHull_subset_affineSpan (s : Set E))
  apply lt_of_le_of_ne hle
  intro h
  have he : (t : Set E).EqOn f.toAffineMap (AffineMap.const ℝ E b) := heq
  have he' := AffineMap.eqOn_affineSpan he
  obtain ⟨x, hx, hnx⟩ := hne
  apply hnx
  exact he' (by rw [h]; exact subset_affineSpan ℝ (s : Set E) hx)
lemma exists_branch_eq_on_simplex {I : Type*} (a : I → E →ₗ[ℝ] ℝ)
    (b : ℝ) {t : Finset E} (ht : t.Nonempty)
    (hle : ∀ x ∈ convexHull ℝ (t : Set E), ∀ i, a i x ≤ b)
    (heq : ∀ x ∈ convexHull ℝ (t : Set E), ∃ i, a i x = b) :
    ∃ i, ∀ x ∈ t, a i x = b := by
  obtain ⟨i, hi⟩ := heq (vertexMean t) (vertexMean_mem_convexHull ht)
  refine ⟨i, (linear_vertexMean_eq_iff (a i) ht ?_).mp hi⟩
  intro x hx
  exact hle x (subset_convexHull ℝ (t : Set E) hx) i
lemma card_lt_of_generic_max_level {I : Type*} (a : I → E →ₗ[ℝ] ℝ)
    (b : ℝ) {s t : Finset E} (ht : t.Nonempty)
    (hind : AffineIndependent ℝ ((↑) : t → E))
    (hst : (t : Set E) ⊆ convexHull ℝ (s : Set E))
    (hgeneric : ∀ i, ∃ x ∈ s, a i x ≠ b)
    (hle : ∀ x ∈ convexHull ℝ (t : Set E), ∀ i, a i x ≤ b)
    (heq : ∀ x ∈ convexHull ℝ (t : Set E), ∃ i, a i x = b) :
    t.card < s.card := by
  obtain ⟨i, hi⟩ := exists_branch_eq_on_simplex a b ht hle heq
  exact card_lt_of_generic_hyperplane hind hst (a i) b hi (hgeneric i)
end
section
open Set
lemma exists_generic_level {T I E : Type*} [Countable T] [Countable I]
    (s : T → Finset E) (a : I → E → ℝ) {r R : ℝ} (h : r < R) :
    ∃ b ∈ Set.Ioo r R, ∀ t i x, x ∈ s t → a i x ≠ b := by
  let bad : Set ℝ := ⋃ t, ⋃ i, a i '' (s t : Set E)
  have hbad : bad.Countable := by
    apply Set.countable_iUnion
    intro t
    apply Set.countable_iUnion
    intro i
    exact (s t).countable_toSet.image (a i)
  obtain ⟨b, hbnot, hb⟩ := hbad.dense_compl ℝ |>.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr h)
  refine ⟨b, hb, ?_⟩
  intro t i x hx he
  apply hbnot
  exact Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨i, x, hx, he⟩⟩
end
section
open Set Finset
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma RespectsSet.isMarked {K : Geometry.SimplicialComplex ℝ V} {P : Set V}
    (h : RespectsSet K P) : IsMarked K (K.space ∩ P) := by
  intro x hx
  have hx' : x ∈ (restrictComplex K P).space := by
    rw [restrictComplex_space_of_respects K P h]
    exact hx
  obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx'
  refine ⟨s, hs.1, hxs, fun y hy => ⟨K.convexHull_subset_space hs.1 hy, ?_⟩⟩
  have he : (s : Set V) ∩ P = s := Set.inter_eq_left.mpr hs.2
  have hy' : y ∈ convexHull ℝ (s : Set V) ∩ P := by
    rw [h s hs.1, he]
    exact hy
  exact hy'.2
lemma LocalCutData.globalComplex_isMarked_simplex {J : Type*}
    {K : Geometry.SimplicialComplex ℝ V} (d : LocalCutData K J)
    (s : Finset V) (hs : s ∈ K.faces) :
    IsMarked d.globalComplex (convexHull ℝ (s : Set V)) := by
  have h := (d.globalComplex_trace s hs).isMarked
  rwa [d.globalComplex_space, Set.inter_eq_right.mpr (K.convexHull_subset_space hs)] at h
lemma LocalCutData.globalComplex_preserves_marked {J : Type*}
    {K : Geometry.SimplicialComplex ℝ V} (d : LocalCutData K J)
    {P : Set V} (hP : IsMarked K P) : IsMarked d.globalComplex P :=
  hP.refinement d.globalComplex_isMarked_simplex
end
section
open Set Finset
section
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
lemma cutParents_singleton_finiteHull (K : Geometry.SimplicialComplex ℝ V)
    (s : Finset V) (hs : s ∈ K.faces) {I : Type*} [Fintype I]
    (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) :
    ∀ P ∈ cutParents {convexHull ℝ (s : Set V)} a b,
      ∃ t : Finset V, P = convexHull ℝ (t : Set V) := by
  classical
  let p : CutPatch K := ⟨{s},by simpa using hs⟩
  let L := finitePatch K p.val p.property
  have hsub : {convexHull ℝ (s : Set V)} ⊆
      complexParents L (finitePatch_finite K p.val p.property) := by
    intro P hP
    have hP' := Finset.mem_singleton.mp hP
    subst P
    exact (mem_complexParents _ _ _).mpr
      ⟨s,mem_finitePatch K p.val p.property (Finset.mem_singleton_self _),rfl⟩
  intro P hP
  exact cutParents_finiteHull_simplicial L (finitePatch_finite K p.val p.property) a b P
    (cutParents_mono hsub a b hP)
lemma canonicalCuts_linear_map (K : Geometry.SimplicialComplex ℝ V)
    (s : Finset V) (hs : s ∈ K.faces) (f : V →ₗ[ℝ] W) (hf : Function.Injective f)
    {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J)
    (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
    (a' : J → W →ₗ[ℝ] ℝ) (b' : J → ℝ)
    (ha : ∀ i, (a' (e i)).comp f = a i) (hb : ∀ i, b' (e i) = b i) :
    chainFaces (faceClosure (cutParents {convexHull ℝ ((s.map ⟨f,hf⟩) : Set W)} a' b'))
      canonicalCenter =
      (fun t : Finset V => t.map ⟨f,hf⟩) ''
        chainFaces (faceClosure (cutParents {convexHull ℝ (s : Set V)} a b)) canonicalCenter := by
  have hp : cutParents {convexHull ℝ ((s.map ⟨f,hf⟩) : Set W)} a' b' =
      (cutParents {convexHull ℝ (s : Set V)} a b).image (fun P => f '' P) := by
    rw [← cutParents_reindex _ a' b' e]
    have hcoe : convexHull ℝ ((s.map ⟨f,hf⟩) : Set W) = f '' convexHull ℝ (s : Set V) := by
      rw [Finset.coe_map]
      exact (f.toAffineMap.image_convexHull _).symm
    rw [hcoe,← Finset.image_singleton,cutParents_linear_image]
    congr 1
    · congr 1
      · exact funext ha
      · exact funext hb
  rw [hp]
  have hfinite := cutParents_singleton_finiteHull K s hs a b
  have hfaces := faceClosure_affine_map_injective f.toAffineMap hf _ hfinite
  change faceClosure ((cutParents {convexHull ℝ (s : Set V)} a b).image
    (fun P => f '' P)) = (faceClosure (cutParents {convexHull ℝ (s : Set V)} a b)).image
    (fun P => f '' P) at hfaces
  rw [hfaces]
  exact canonical_chainFaces_map_injective _ f.toAffineMap hf
    (faceClosure_finiteHull _ hfinite)
namespace LocalCutData
variable {K : Geometry.SimplicialComplex ℝ V} {K' : Geometry.SimplicialComplex ℝ W}
  {I J : Type*} (d : LocalCutData K I) (d' : LocalCutData K' J)
lemma globalComplex_map (f : V →ₗ[ℝ] W) (hf : Function.Injective f)
    (hk : ∀ s ∈ K.faces, s.map ⟨f,hf⟩ ∈ K'.faces)
    (e : ∀ s, s ∈ K.faces → d.relevant s ≃ d'.relevant (s.map ⟨f,hf⟩))
    (ha : ∀ s hs i, (d'.form (e s hs i)).comp f = d.form i)
    (hb : ∀ s hs i, d'.level (e s hs i) = d.level i)
    {u : Finset V} (hu : u ∈ d.globalComplex.faces) :
    u.map ⟨f,hf⟩ ∈ d'.globalComplex.faces := by
  obtain ⟨s,hs,hus⟩ := d.globalComplex_carrier hu
  have hlocal : u ∈ (restrictComplex d.globalComplex (convexHull ℝ (s : Set V))).faces :=
    ⟨hu,Subset.trans (subset_convexHull ℝ _) hus⟩
  rw [d.globalComplex_restrict_faces s hs] at hlocal
  have hlocal' := Set.mem_image_of_mem (fun t : Finset V => t.map ⟨f,hf⟩) hlocal
  rw [← canonicalCuts_linear_map K s hs f hf (e s hs)
    (fun i : d.relevant s => d.form i) (fun i : d.relevant s => d.level i)
    (fun j : d'.relevant (s.map ⟨f,hf⟩) => d'.form j)
    (fun j : d'.relevant (s.map ⟨f,hf⟩) => d'.level j) (ha s hs) (hb s hs),
    ← d'.globalComplex_restrict_faces _ (hk s hs)] at hlocal'
  exact hlocal'.1
end LocalCutData
end
open Set Finset
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma exists_smallest_carrier (K : Geometry.SimplicialComplex ℝ V) {x : V}
    (hx : x ∈ K.space) :
    ∃ s ∈ K.faces, x ∈ convexHull ℝ (s : Set V) ∧
      ∀ t ∈ K.faces, x ∈ convexHull ℝ (t : Set V) → s ⊆ t := by
  classical
  let P : ℕ → Prop := fun n => ∃ s ∈ K.faces,
    x ∈ convexHull ℝ (s : Set V) ∧ s.card = n
  have hex : ∃ n, P n := by
    obtain ⟨s,hs,hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    exact ⟨s.card,s,hs,hxs,rfl⟩
  obtain ⟨s,hs,hxs,hcard⟩ := Nat.find_spec hex
  refine ⟨s,hs,hxs,fun t ht hxt => ?_⟩
  have hxst : x ∈ convexHull ℝ ((s ∩ t : Finset V) : Set V) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull hs ht]
    exact ⟨hxs,hxt⟩
  have hne : (s ∩ t).Nonempty :=
    Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x,hxst⟩)
  have hst := K.down_closed hs Finset.inter_subset_left hne
  have hmin : s.card ≤ (s ∩ t).card := by
    rw [hcard]
    exact Nat.find_min' hex ⟨s ∩ t,hst,hxst,rfl⟩
  have he : s ∩ t = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hmin
  exact he ▸ Finset.inter_subset_right
lemma IsMarked.iInter_space {K : Geometry.SimplicialComplex ℝ V} {I : Sort*}
    {P : I → Set V} (hP : ∀ i, IsMarked K (P i)) :
    IsMarked K (K.space ∩ ⋂ i, P i) := by
  intro x hx
  obtain ⟨s,hs,hxs,hmin⟩ := exists_smallest_carrier K hx.1
  refine ⟨s,hs,hxs,fun y hy => ⟨K.convexHull_subset_space hs hy,?_⟩⟩
  apply Set.mem_iInter.mpr
  intro i
  obtain ⟨t,ht,hxt,htP⟩ := hP i x (Set.mem_iInter.mp hx.2 i)
  exact htP (convexHull_mono (hmin t ht hxt) hy)
namespace LocalCutData
variable {J : Type*} {K : Geometry.SimplicialComplex ℝ V} (d : LocalCutData K J)
lemma globalComplex_marked_le (j : J) :
    IsMarked d.globalComplex (K.space ∩ {x | d.form j x ≤ d.level j}) := by
  classical
  intro x hx
  have hxj : d.form j x ≤ d.level j := hx.2
  obtain ⟨s,hs,hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx.1
  let e : d.relevant s → Bool := fun i => decide (d.form i x ≤ d.level i)
  have hxc : x ∈ cutCell (convexHull ℝ (s : Set V))
      (fun i : d.relevant s => d.form i) (fun i : d.relevant s => d.level i) e := by
    refine ⟨hxs,fun i => ?_⟩
    simp only [signedForm,signedBound,e,decide_eq_true_eq]
    split_ifs with h
    · exact h
    · exact neg_le_neg (le_of_not_ge h)
  have hm := (d.globalComplex_cut_trace s hs e).isMarked
  obtain ⟨t,ht,hxt,htc⟩ := hm x ⟨d.globalComplex_space.symm ▸ hx.1,hxc⟩
  refine ⟨t,ht,hxt,fun y hy => ⟨d.globalComplex_space ▸
    d.globalComplex.convexHull_subset_space ht hy,?_⟩⟩
  change d.form j y ≤ d.level j
  by_cases hj : j ∈ d.relevant s
  · have he : e ⟨j,hj⟩ = true := by simpa only [e,decide_eq_true_eq] using hxj
    have hh := (htc hy).2.2 ⟨j,hj⟩
    simpa only [signedForm,signedBound,he,ite_true] using hh
  · rw [d.vanish s hs j hj y (htc hy).2.1]
    exact (d.positive j).le
lemma globalComplex_marked_ge (j : J) :
    IsMarked d.globalComplex (K.space ∩ {x | d.level j ≤ d.form j x}) := by
  classical
  intro x hx
  have hxj : d.level j ≤ d.form j x := hx.2
  obtain ⟨s,hs,hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx.1
  have hj : j ∈ d.relevant s := by
    by_contra hn
    have hh := d.vanish s hs j hn x hxs
    have := d.positive j
    linarith
  let e : d.relevant s → Bool := fun i => decide (d.form i x < d.level i)
  have hxc : x ∈ cutCell (convexHull ℝ (s : Set V))
      (fun i : d.relevant s => d.form i) (fun i : d.relevant s => d.level i) e := by
    refine ⟨hxs,fun i => ?_⟩
    simp only [signedForm,signedBound,e,decide_eq_true_eq]
    split_ifs with h
    · exact h.le
    · exact neg_le_neg (le_of_not_gt h)
  have hm := (d.globalComplex_cut_trace s hs e).isMarked
  obtain ⟨t,ht,hxt,htc⟩ := hm x ⟨d.globalComplex_space.symm ▸ hx.1,hxc⟩
  refine ⟨t,ht,hxt,fun y hy => ⟨d.globalComplex_space ▸
    d.globalComplex.convexHull_subset_space ht hy,?_⟩⟩
  change d.level j ≤ d.form j y
  have he : e ⟨j,hj⟩ = false := by simp only [e,decide_eq_false_iff_not,not_lt]; exact hxj
  have hh := (htc hy).2.2 ⟨j,hj⟩
  simpa only [signedForm,signedBound,he,Bool.false_eq_true,ite_false,
    LinearMap.neg_apply,neg_le_neg_iff] using hh
lemma globalComplex_marked_eq (j : J) :
    IsMarked d.globalComplex (K.space ∩ {x | d.form j x = d.level j}) := by
  have hh := (d.globalComplex_marked_le j).inter (d.globalComplex_marked_ge j)
  convert hh using 1
  ext x
  simp only [Set.mem_inter_iff,Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨⟨h.1,h.2.le⟩,h.1,h.2.ge⟩,
    fun h => ⟨h.1.1,le_antisymm h.1.2 h.2.2⟩⟩
end LocalCutData
end
open Set Finset
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
open scoped Classical
omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
lemma coe_filter_mem (s : Finset V) (P : Set V) :
    ((s.filter (· ∈ P) : Finset V) : Set V) = (s : Set V) ∩ P := by
  ext x
  simp
lemma respectsSet_face {K : Geometry.SimplicialComplex ℝ V} {P : Set V}
    (hP : RespectsSet K P) {s : Finset V} (hs : s ∈ K.faces)
    (hne : (convexHull ℝ (s : Set V) ∩ P).Nonempty) :
    s.filter (· ∈ P) ∈ K.faces := by
  classical
  apply K.down_closed hs (Finset.filter_subset _ _)
  have hh := hP s hs
  rw [hh] at hne
  rw [← coe_filter_mem s P] at hne
  exact Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp hne)
namespace LocalCutData
variable {J : Type*} {K : Geometry.SimplicialComplex ℝ V} (d : LocalCutData K J)
lemma globalComplex_carrier_in {P : Set V} (hP : RespectsSet K P)
    {s : Finset V} (hs : s ∈ d.globalComplex.faces) (hsP : (s : Set V) ⊆ P) :
    ∃ t ∈ K.faces, (t : Set V) ⊆ P ∧
      convexHull ℝ (s : Set V) ⊆ convexHull ℝ (t : Set V) := by
  classical
  obtain ⟨t,ht,hst⟩ := d.globalComplex_carrier hs
  have hv : (s : Set V) ⊆ convexHull ℝ (t : Set V) ∩ P :=
    subset_inter ((subset_convexHull ℝ _).trans hst) hsP
  have hne : (convexHull ℝ (t : Set V) ∩ P).Nonempty :=
    (d.globalComplex.nonempty_of_mem_faces hs).to_set.mono hv
  refine ⟨t.filter (· ∈ P),respectsSet_face hP ht hne,?_,?_⟩
  · intro x hx
    exact (Finset.mem_filter.mp hx).2
  · apply convexHull_min
    · simpa only [coe_filter_mem] using (hP t ht ▸ hv)
    · exact convex_convexHull ℝ _
lemma globalComplex_preserves_respects {P : Set V} (hP : RespectsSet K P) :
    RespectsSet d.globalComplex P := by
  classical
  intro s hs
  obtain ⟨t,ht,hst⟩ := d.globalComplex_carrier hs
  by_cases hh : (convexHull ℝ (t : Set V) ∩ P).Nonempty
  · let u := t.filter (· ∈ P)
    have hu : u ∈ K.faces := respectsSet_face hP ht hh
    have huet : convexHull ℝ (u : Set V) = convexHull ℝ (t : Set V) ∩ P := by
      simpa only [u,coe_filter_mem] using (hP t ht).symm
    have htrace := d.globalComplex_trace u hu s hs
    have hleft : convexHull ℝ (s : Set V) ∩ convexHull ℝ (u : Set V) =
        convexHull ℝ (s : Set V) ∩ P := by
      rw [huet]
      rw [← Set.inter_assoc,Set.inter_eq_left.mpr hst]
    have hv : (s : Set V) ∩ convexHull ℝ (u : Set V) = (s : Set V) ∩ P := by
      rw [huet]
      have hsub := (subset_convexHull ℝ (s : Set V)).trans hst
      rw [← Set.inter_assoc,Set.inter_eq_left.mpr hsub]
    simpa only [hleft,hv] using htrace
  · have he : convexHull ℝ (s : Set V) ∩ P = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun y hy => hh ⟨y,hst hy.1,hy.2⟩)
    have hv : (s : Set V) ∩ P = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun y hy => hh ⟨y,
        hst (subset_convexHull ℝ _ hy.1),hy.2⟩)
    rw [he,hv,convexHull_empty]
end LocalCutData
public structure UniversalCuts (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (J : Type*) where
  form : J → V →ₗ[ℝ] ℝ
  level : J → ℝ
  positive : ∀ j, 0 < level j
  relevant : Finset V → Finset J
  vanish : ∀ s j, j ∉ relevant s →
    ∀ x ∈ convexHull ℝ (s : Set V), form j x = 0
namespace UniversalCuts
variable {J : Type*} (d : UniversalCuts V J)
public def onComplex (K : Geometry.SimplicialComplex ℝ V) : LocalCutData K J :=
  ⟨d.form,d.level,d.positive,d.relevant,fun s _ => d.vanish s⟩
public def localFaces (s : Finset V) : Set (Finset V) :=
  chainFaces (faceClosure (cutParents {convexHull ℝ (s : Set V)}
    (fun i : d.relevant s => d.form i) (fun i : d.relevant s => d.level i))) canonicalCenter
lemma mem_global_iff {K : Geometry.SimplicialComplex ℝ V} {P : Set V}
    (hP : RespectsSet K P) (s : Finset V) :
    s ∈ (restrictComplex (d.onComplex K).globalComplex P).faces ↔
      ∃ t ∈ (restrictComplex K P).faces, s ∈ d.localFaces t := by
  constructor
  · intro hs
    obtain ⟨t,ht,htP,hst⟩ := (d.onComplex K).globalComplex_carrier_in hP hs.1 hs.2
    refine ⟨t,⟨ht,htP⟩,?_⟩
    have hh : s ∈ (restrictComplex (d.onComplex K).globalComplex
        (convexHull ℝ (t : Set V))).faces :=
      ⟨hs.1,(subset_convexHull ℝ _).trans hst⟩
    rwa [(d.onComplex K).globalComplex_restrict_faces t ht] at hh
  · rintro ⟨t,⟨ht,htP⟩,hst⟩
    have hh : s ∈ (restrictComplex (d.onComplex K).globalComplex
        (convexHull ℝ (t : Set V))).faces := by
      rw [(d.onComplex K).globalComplex_restrict_faces t ht]
      exact hst
    have htrace := hP t ht
    have htconv : convexHull ℝ (t : Set V) ⊆ P := by
      have he : (t : Set V) ∩ P = t := Set.inter_eq_left.mpr htP
      rw [he] at htrace
      exact Set.inter_eq_left.mp htrace
    exact ⟨hh.1,hh.2.trans htconv⟩
lemma restrict_eq_of_restrict_eq (K L : Geometry.SimplicialComplex ℝ V) (P : Set V)
    (hKP : RespectsSet K P) (hLP : RespectsSet L P)
    (h : (restrictComplex K P).faces = (restrictComplex L P).faces) :
    (restrictComplex (d.onComplex K).globalComplex P).faces =
      (restrictComplex (d.onComplex L).globalComplex P).faces := by
  ext s
  rw [d.mem_global_iff hKP,d.mem_global_iff hLP,h]
end UniversalCuts
end Sparse.Cuts
end BassTrace
end
end OAI
end Mod_GeometricSubcomplexes

section Mod_Subdivisions
namespace OAI
noncomputable section
namespace BassTrace.Sparse.Cuts
open Set Finset
section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
public structure Subdivision (K : Geometry.SimplicialComplex ℝ V) where
  complex : Geometry.SimplicialComplex ℝ V
  space_eq : complex.space = K.space
  carrier : ∀ s ∈ complex.faces, ∃ t ∈ K.faces,
    convexHull ℝ (s : Set V) ⊆ convexHull ℝ (t : Set V)
  respects : ∀ s ∈ K.faces, RespectsSet complex (convexHull ℝ (s : Set V))
  finite : ∀ s ∈ K.faces,
    (restrictComplex complex (convexHull ℝ (s : Set V))).faces.Finite
lemma complex_respects_simplex (K : Geometry.SimplicialComplex ℝ V)
    {t : Finset V} (ht : t ∈ K.faces) : RespectsSet K (convexHull ℝ (t : Set V)) := by
  intro s hs
  have hv : (s : Set V) ∩ convexHull ℝ (t : Set V) = (s : Set V) ∩ t := by
    ext x
    constructor
    · rintro ⟨hx,hxt⟩
      have hxv : x ∈ K.vertices := K.down_closed hs (Finset.singleton_subset_iff.mpr hx)
        (Finset.singleton_nonempty _)
      exact ⟨hx,(K.vertex_mem_convexHull_iff hxv ht).mp hxt⟩
    · rintro ⟨hx,hxt⟩
      exact ⟨hx,subset_convexHull ℝ _ hxt⟩
  rw [hv,K.convexHull_inter_convexHull hs ht]
lemma complex_restrict_finite (K : Geometry.SimplicialComplex ℝ V)
    {t : Finset V} (ht : t ∈ K.faces) :
    (restrictComplex K (convexHull ℝ (t : Set V))).faces.Finite := by
  classical
  apply (t.powerset.finite_toSet).subset
  intro s hs
  apply Finset.mem_powerset.mpr
  apply (K.face_subset_face_iff hs.1 ht).mp
  exact convexHull_min hs.2 (convex_convexHull ℝ _)
namespace Subdivision
variable {K : Geometry.SimplicialComplex ℝ V}
public def original (K : Geometry.SimplicialComplex ℝ V) : Subdivision K where
  complex := K
  space_eq := rfl
  carrier := fun s hs => ⟨s,hs,subset_rfl⟩
  respects := fun _ hs => complex_respects_simplex K hs
  finite := fun _ hs => complex_restrict_finite K hs
lemma marked (T : Subdivision K) {s : Finset V} (hs : s ∈ K.faces) :
    IsMarked T.complex (convexHull ℝ (s : Set V)) := by
  classical
  intro x hx
  have hxsp : x ∈ T.complex.space := T.space_eq.symm ▸ K.convexHull_subset_space hs hx
  obtain ⟨t,ht,hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hxsp
  have he := T.respects s hs t ht
  have hxs : x ∈ convexHull ℝ ((t : Set V) ∩ convexHull ℝ (s : Set V)) := by
    rw [← he]
    exact ⟨hxt,hx⟩
  let u := t.filter (· ∈ convexHull ℝ (s : Set V))
  have hu : u ∈ T.complex.faces := respectsSet_face (T.respects s hs) ht ⟨x,hxt,hx⟩
  refine ⟨u,hu,?_,?_⟩
  · simpa only [u,coe_filter_mem] using hxs
  · apply convexHull_min
    · intro y hy
      exact (Finset.mem_filter.mp hy).2
    · exact convex_convexHull ℝ _
end Subdivision
namespace UniversalCuts
variable {J : Type*} (d : UniversalCuts V J)
lemma localFaces_finite (s : Finset V) : (d.localFaces s).Finite :=
  chainFaces_finite _ _
lemma restrict_finite {K : Geometry.SimplicialComplex ℝ V} {P : Set V}
    (hP : RespectsSet K P) (hf : (restrictComplex K P).faces.Finite) :
    (restrictComplex (d.onComplex K).globalComplex P).faces.Finite := by
  have he : (restrictComplex (d.onComplex K).globalComplex P).faces =
      ⋃ t ∈ (restrictComplex K P).faces, d.localFaces t := by
    ext s
    simp only [d.mem_global_iff hP,Set.mem_iUnion,exists_prop]
  rw [he]
  exact hf.biUnion (fun t _ => d.localFaces_finite t)
public def refine {K : Geometry.SimplicialComplex ℝ V} (T : Subdivision K) : Subdivision K where
  complex := (d.onComplex T.complex).globalComplex
  space_eq := (d.onComplex T.complex).globalComplex_space.trans T.space_eq
  carrier := by
    intro s hs
    obtain ⟨t,ht,hst⟩ := (d.onComplex T.complex).globalComplex_carrier hs
    obtain ⟨u,hu,htu⟩ := T.carrier t ht
    exact ⟨u,hu,hst.trans htu⟩
  respects := fun s hs => (d.onComplex T.complex).globalComplex_preserves_respects (T.respects s hs)
  finite := fun s hs => d.restrict_finite (T.respects s hs) (T.finite s hs)
lemma refine_preserves_marked {K : Geometry.SimplicialComplex ℝ V} (T : Subdivision K)
    {P : Set V} (hP : IsMarked T.complex P) : IsMarked (d.refine T).complex P :=
  (d.onComplex T.complex).globalComplex_preserves_marked hP
end UniversalCuts
public structure SubdivisionFamily (X : Type*) [TopologicalSpace X]
    (K : Geometry.SimplicialComplex ℝ V) where
  val : X → Subdivision K
  localConstancy : ∀ s ∈ K.faces, IsLocallyConstant
    (fun x => (restrictComplex (val x).complex (convexHull ℝ (s : Set V))).faces)
namespace UniversalCuts
variable {J X : Type*} [TopologicalSpace X] (d : UniversalCuts V J)
public def refineFamily {K : Geometry.SimplicialComplex ℝ V} (T : SubdivisionFamily X K) :
    SubdivisionFamily X K where
  val := fun x => d.refine (T.val x)
  localConstancy := by
    intro s hs
    let F : Set (Finset V) → Set (Finset V) := fun A => ⋃ t ∈ A, d.localFaces t
    have he (x : X) : (restrictComplex (d.refine (T.val x)).complex
        (convexHull ℝ (s : Set V))).faces = F
        ((restrictComplex (T.val x).complex (convexHull ℝ (s : Set V))).faces) := by
      ext u
      simp only [refine,mem_global_iff d ((T.val x).respects s hs),F,Set.mem_iUnion,exists_prop]
    simp_rw [he]
    exact (T.localConstancy s hs).comp F
end UniversalCuts
end
section
variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [CompactSpace X]
variable {K : Geometry.SimplicialComplex ℝ V}
namespace SubdivisionFamily
lemma finite_faces_on (T : SubdivisionFamily X K) (s : Finset V) (hs : s ∈ K.faces) :
    (⋃ x, (restrictComplex (T.val x).complex (convexHull ℝ (s : Set V))).faces).Finite := by
  let f := fun x => (restrictComplex (T.val x).complex (convexHull ℝ (s : Set V))).faces
  have hf : (Set.range f).Finite := (T.localConstancy s hs).range_finite
  have hh : (⋃ F ∈ Set.range f, F).Finite := hf.biUnion (by
    rintro F ⟨x,rfl⟩
    exact (T.val x).finite s hs)
  apply hh.subset
  intro u hu
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hu
  exact Set.mem_iUnion₂.mpr ⟨f x,⟨x,rfl⟩,hx⟩
lemma countable_faces (T : SubdivisionFamily X K) (hK : K.faces.Countable) :
    (⋃ x, (T.val x).complex.faces).Countable := by
  have hh : (⋃ s ∈ K.faces, ⋃ x,
      (restrictComplex (T.val x).complex (convexHull ℝ (s : Set V))).faces).Countable :=
    hK.biUnion (fun s hs => (T.finite_faces_on s hs).countable)
  apply hh.mono
  intro u hu
  obtain ⟨x,hxu⟩ := Set.mem_iUnion.mp hu
  obtain ⟨s,hs,hus⟩ := (T.val x).carrier u hxu
  exact Set.mem_iUnion₂.mpr ⟨s,hs,Set.mem_iUnion.mpr
    ⟨x,hxu,(subset_convexHull ℝ _).trans hus⟩⟩
lemma countable_vertices (T : SubdivisionFamily X K) (hK : K.faces.Countable) :
    (⋃ x, (T.val x).complex.vertices).Countable := by
  have hh : (⋃ s ∈ (⋃ x, (T.val x).complex.faces), (s : Set V)).Countable :=
    (T.countable_faces hK).biUnion (fun s _ => s.countable_toSet)
  apply hh.mono
  intro y hy
  obtain ⟨x,hxy⟩ := Set.mem_iUnion.mp hy
  exact Set.mem_iUnion₂.mpr ⟨{y},Set.mem_iUnion.mpr ⟨x,hxy⟩,by simp⟩
lemma exists_generic_level (T : SubdivisionFamily X K) (hK : K.faces.Countable)
    {J : Type*} [Countable J] (a : J → V → ℝ) {r R : ℝ} (hr : r < R) :
    ∃ t ∈ Set.Ioo r R, ∀ x s, s ∈ (T.val x).complex.faces →
      ∀ j y, y ∈ s → a j y ≠ t := by
  let bad : Set ℝ := ⋃ j, a j '' (⋃ x, (T.val x).complex.vertices)
  have hb : bad.Countable := Set.countable_iUnion fun j => (T.countable_vertices hK).image (a j)
  obtain ⟨t,hnt,ht⟩ := hb.dense_compl ℝ |>.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr hr)
  refine ⟨t,ht,?_⟩
  intro x s hs j y hy he
  apply hnt
  apply Set.mem_iUnion.mpr
  refine ⟨j,y,Set.mem_iUnion.mpr ⟨x,?_⟩,he⟩
  exact (T.val x).complex.down_closed hs (Finset.singleton_subset_iff.mpr hy)
    (Finset.singleton_nonempty _)
end SubdivisionFamily
end
section
variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X]
variable {K : Geometry.SimplicialComplex ℝ V}
public def Refines (L K : Geometry.SimplicialComplex ℝ V) : Prop :=
  ∃ S : Subdivision K, S.complex = L
lemma refines_self (K : Geometry.SimplicialComplex ℝ V) : Refines K K :=
  ⟨Subdivision.original K,rfl⟩
lemma UniversalCuts.refine_refines {J : Type*} (d : UniversalCuts V J)
    (T : Subdivision K) : Refines (d.refine T).complex T.complex := by
  exact ⟨d.refine (Subdivision.original T.complex),rfl⟩
public structure MarkedFamily (T : SubdivisionFamily X K) where
  val : X → Set V
  marked : ∀ x, IsMarked (T.val x).complex (val x)
  localConstancy : ∀ s ∈ K.faces, IsLocallyConstant (fun x =>
    (restrictComplex (geometricRestriction (T.val x).complex (val x))
      (convexHull ℝ (s : Set V))).faces)
public def ComponentDiameter (ρ : V → V → ℝ) (P : Set V) (R : ℝ) : Prop :=
  ∀ C : Set V, IsPreconnected C → C ⊆ P →
    ∀ p ∈ C, ∀ q ∈ C, ρ p q ≤ R
public def DimensionDrop (T S : Geometry.SimplicialComplex ℝ V) (P Z : Set V) : Prop :=
  ∀ F ∈ T.faces, convexHull ℝ (F : Set V) ⊆ P →
    ∀ E ∈ S.faces, convexHull ℝ (E : Set V) ⊆ convexHull ℝ (F : Set V) ∩ Z →
      E.card < F.card
public structure AdmissibleStep (ρ : V → V → ℝ) (R : ℝ)
    (T : SubdivisionFamily X K) (P : MarkedFamily T) where
  next : SubdivisionFamily X K
  finer : ∀ x, Refines (next.val x).complex (T.val x).complex
  oldMarked : ∀ x, IsMarked (next.val x).complex (P.val x)
  zero : MarkedFamily next
  subset : ∀ x, zero.val x ⊆ P.val x
  dimensionDrop : ∀ x, DimensionDrop (T.val x).complex (next.val x).complex (P.val x) (zero.val x)
  diameter : ∀ x, ComponentDiameter ρ (P.val x \ zero.val x) (2*R)
lemma DimensionDrop.avoids_vertices {T S : Geometry.SimplicialComplex ℝ V}
    {P Z : Set V} (h : DimensionDrop T S P Z) (hR : Refines S T)
    {v : V} (hvT : v ∈ T.vertices) (hvP : v ∈ P) : v ∉ Z := by
  classical
  intro hvZ
  obtain ⟨W,rfl⟩ := hR
  have hm := W.marked hvT
  have hvh : v ∈ convexHull ℝ (({v} : Finset V) : Set V) := by simp
  obtain ⟨E,hE,_,hEv⟩ := hm v hvh
  have hsingle : convexHull ℝ (({v} : Finset V) : Set V) = {v} := by simp
  have hb := h {v} hvT (by simpa only [hsingle,Set.singleton_subset_iff] using hvP)
    E hE (Set.subset_inter hEv (hEv.trans (by
      simpa only [hsingle,Set.singleton_subset_iff] using hvZ)))
  have hp := W.complex.nonempty_of_mem_faces hE |>.card_pos
  simp only [Finset.card_singleton] at hb
  omega
end
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace Subdivision
variable {K : Geometry.SimplicialComplex ℝ V} (S : Subdivision K)
lemma preserves_marked {P : Set V} (hP : IsMarked K P) : IsMarked S.complex P :=
  hP.refinement (fun _ hs => S.marked hs)
lemma carrier_in {P : Set V} (hP : RespectsSet K P) {s : Finset V}
    (hs : s ∈ S.complex.faces) (hsp : (s : Set V) ⊆ P) :
    ∃ t ∈ K.faces, (t : Set V) ⊆ P ∧ convexHull ℝ (s : Set V) ⊆ convexHull ℝ (t : Set V) := by
  classical
  obtain ⟨t,ht,hst⟩ := S.carrier s hs
  have hv := Set.subset_inter ((subset_convexHull ℝ _).trans hst) hsp
  have hne := (S.complex.nonempty_of_mem_faces hs).to_set.mono hv
  refine ⟨t.filter (· ∈ P),respectsSet_face hP ht hne,?_,?_⟩
  · intro x hx
    exact (Finset.mem_filter.mp hx).2
  · apply convexHull_min _ (convex_convexHull ℝ _)
    simpa only [coe_filter_mem] using (hP t ht ▸ hv)
lemma preserves_respects {P : Set V} (hP : RespectsSet K P) : RespectsSet S.complex P := by
  classical
  intro s hs
  obtain ⟨t,ht,hst⟩ := S.carrier s hs
  by_cases hh : (convexHull ℝ (t : Set V) ∩ P).Nonempty
  · let u := t.filter (· ∈ P)
    have hu : u ∈ K.faces := respectsSet_face hP ht hh
    have he : convexHull ℝ (u : Set V) = convexHull ℝ (t : Set V) ∩ P := by
      simpa only [u,coe_filter_mem] using (hP t ht).symm
    have htrace := S.respects u hu s hs
    have hc : convexHull ℝ (s : Set V) ∩ convexHull ℝ (u : Set V) =
        convexHull ℝ (s : Set V) ∩ P := by
      rw [he,← Set.inter_assoc,Set.inter_eq_left.mpr hst]
    have hv : (s : Set V) ∩ convexHull ℝ (u : Set V) = (s : Set V) ∩ P := by
      rw [he,← Set.inter_assoc,Set.inter_eq_left.mpr ((subset_convexHull ℝ _).trans hst)]
    simpa only [hc,hv] using htrace
  · have hc : convexHull ℝ (s : Set V) ∩ P = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun x hx => hh ⟨x,hst hx.1,hx.2⟩)
    have hv : (s : Set V) ∩ P = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun x hx => hh ⟨x,hst (subset_convexHull ℝ _ hx.1),hx.2⟩)
    rw [hc,hv,convexHull_empty]
lemma finite_on_respected {P : Set V} (hP : RespectsSet K P)
    (hf : (restrictComplex K P).faces.Finite) : (restrictComplex S.complex P).faces.Finite := by
  have hh : (⋃ t ∈ (restrictComplex K P).faces,
      (restrictComplex S.complex (convexHull ℝ (t : Set V))).faces).Finite :=
    hf.biUnion (fun t ht => S.finite t ht.1)
  apply hh.subset
  intro s hs
  obtain ⟨t,ht,htP,hst⟩ := S.carrier_in hP hs.1 hs.2
  exact Set.mem_iUnion₂.mpr ⟨t,⟨ht,htP⟩,hs.1,(subset_convexHull ℝ _).trans hst⟩
public def trans {L : Geometry.SimplicialComplex ℝ V} (T : Subdivision L)
    (h : T.complex = K) : Subdivision L where
  complex := S.complex
  space_eq := S.space_eq.trans (h ▸ T.space_eq)
  carrier := by
    intro s hs
    obtain ⟨t,ht,hst⟩ := S.carrier s hs
    obtain ⟨u,hu,htu⟩ := T.carrier t (h.symm ▸ ht)
    exact ⟨u,hu,hst.trans htu⟩
  respects := fun s hs => S.preserves_respects (h ▸ T.respects s hs)
  finite := fun s hs => S.finite_on_respected (h ▸ T.respects s hs) (h ▸ T.finite s hs)
end Subdivision
lemma Refines.trans {K L M : Geometry.SimplicialComplex ℝ V}
    (hML : Refines M L) (hLK : Refines L K) : Refines M K := by
  obtain ⟨S,rfl⟩ := hML
  obtain ⟨T,hT⟩ := hLK
  exact ⟨S.trans T hT,rfl⟩
lemma Refines.preserves_marked {K L : Geometry.SimplicialComplex ℝ V}
    (h : Refines L K) {P : Set V} (hP : IsMarked K P) : IsMarked L P := by
  obtain ⟨S,rfl⟩ := h
  exact S.preserves_marked hP
end BassTrace.Sparse.Cuts
end
end OAI
end Mod_Subdivisions

section Mod_MarkedSubdivisions
namespace OAI
noncomputable section
namespace BassTrace.Sparse.Cuts
section
open Set Finset
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma Subdivision.carrier_marked {K : Geometry.SimplicialComplex ℝ V}
    (S : Subdivision K) {P : Set V} (hP : IsMarked K P) {E : Finset V}
    (hE : E ∈ S.complex.faces) (hEP : convexHull ℝ (E : Set V) ⊆ P) :
    ∃ F ∈ K.faces, convexHull ℝ (F : Set V) ⊆ P ∧
      convexHull ℝ (E : Set V) ⊆ convexHull ℝ (F : Set V) := by
  classical
  let c : ℝ := (E.card : ℝ)⁻¹
  have hc : 0 < c := inv_pos.mpr (Nat.cast_pos.mpr
    (S.complex.nonempty_of_mem_faces hE).card_pos)
  have hsum : ∑ x ∈ E, c = 1 := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (ne_of_gt (inv_pos.mp hc))
  have hb := Sparse.sum_weights_mem_convexHull E (fun _ _ => hc.le) hsum
  obtain ⟨F,hF,hbF,hFP⟩ := hP _ (hEP hb)
  let A := E.filter (· ∈ convexHull ℝ (F : Set V))
  have hbA : (∑ x ∈ E, c • x) ∈ convexHull ℝ (A : Set V) := by
    simpa only [A,coe_filter_mem] using (S.respects F hF E hE ▸
      (show (∑ x ∈ E, c • x) ∈ convexHull ℝ (E : Set V) ∩
        convexHull ℝ (F : Set V) from ⟨hb,hbF⟩))
  have hEA := Sparse.positiveCombination_carrier (S.complex.indep hE)
    (Finset.filter_subset _ _) (fun _ => c) (fun _ _ => hc) hsum hbA
  refine ⟨F,hF,hFP,convexHull_min ?_ (convex_convexHull ℝ _)⟩
  intro x hx
  exact (Finset.mem_filter.mp (hEA hx)).2
public structure PointFiltration (K : Geometry.SimplicialComplex ℝ V) (n : ℕ) where
  T : ℕ → Geometry.SimplicialComplex ℝ V
  Z : ℕ → Set V
  top : T n = K
  top_space : Z n = K.space
  marked : ∀ i, i ≤ n → IsMarked (T i) (Z i)
  finer : ∀ i, i < n → Refines (T i) (T (i+1))
  nested : ∀ i, i < n → Z i ⊆ Z (i+1)
  drop : ∀ i, i < n → DimensionDrop (T (i+1)) (T i) (Z (i+1)) (Z i)
namespace PointFiltration
variable {K : Geometry.SimplicialComplex ℝ V} {n : ℕ} (Q : PointFiltration K n)
lemma refines {j i : ℕ} (hji : j ≤ i) (hin : i ≤ n) : Refines (Q.T j) (Q.T i) := by
  induction i, hji using Nat.le_induction with
  | base => exact refines_self _
  | succ i hji ih => exact ih (by omega) |>.trans (Q.finer i (by omega))
lemma subset {j i : ℕ} (hji : j ≤ i) (hin : i ≤ n) : Q.Z j ⊆ Q.Z i := by
  induction i, hji using Nat.le_induction with
  | base => exact subset_rfl
  | succ i hji ih => exact (ih (by omega)).trans (Q.nested i (by omega))
lemma iterated_drop {j i : ℕ} (hji : j ≤ i) (hin : i ≤ n)
    {F : Finset V} (hF : F ∈ (Q.T i).faces) (_hFZ : convexHull ℝ (F : Set V) ⊆ Q.Z i)
    {E : Finset V} (hE : E ∈ (Q.T j).faces)
    (hEF : convexHull ℝ (E : Set V) ⊆ convexHull ℝ (F : Set V) ∩ Q.Z j) :
    E.card + (i-j) ≤ F.card := by
  classical
  generalize hd : i-j = d
  induction d using Nat.strong_induction_on generalizing j E with
  | h d ih =>
    by_cases hji' : j = i
    · subst j
      have hcard := (Q.T i).indep hE |>.card_le_card_of_subset_affineSpan
        ((subset_convexHull ℝ _).trans ((hEF.trans Set.inter_subset_left).trans
          (convexHull_subset_affineSpan _)))
      have : d = 0 := by simpa using hd.symm
      simpa [this] using hcard
    · have hj : j < i := by omega
      obtain ⟨S,hS⟩ := Q.finer j (by omega)
      obtain ⟨W,hW⟩ := Q.refines (show j+1 ≤ i by omega) hin
      have hm : IsMarked (Q.T (j+1)) (convexHull ℝ (F : Set V) ∩ Q.Z (j+1)) :=
        (hW ▸ W.marked hF).inter (Q.marked (j+1) (by omega))
      have hEP : convexHull ℝ (E : Set V) ⊆
          convexHull ℝ (F : Set V) ∩ Q.Z (j+1) :=
        Set.subset_inter (hEF.trans Set.inter_subset_left)
          ((hEF.trans Set.inter_subset_right).trans (Q.nested j (by omega)))
      obtain ⟨U,hU,hUP,hEU⟩ := S.carrier_marked hm (hS.symm ▸ hE) hEP
      have hcard := Q.drop j (by omega) U hU (hUP.trans Set.inter_subset_right)
        E hE (Set.subset_inter hEU (hEF.trans Set.inter_subset_right))
      have hrec := ih (i-(j+1)) (by omega) (show j+1 ≤ i by omega) hU hUP rfl
      omega
lemma dimension_bound (hK : ∀ F ∈ K.faces, F.card ≤ n+1) {i : ℕ} (hi : i ≤ n)
    {E : Finset V} (hE : E ∈ (Q.T i).faces) (hEZ : convexHull ℝ (E : Set V) ⊆ Q.Z i) :
    E.card ≤ i+1 := by
  obtain ⟨S,hS⟩ := Q.refines hi le_rfl
  obtain ⟨F,hF,hEF⟩ := S.carrier E (hS.symm ▸ hE)
  have hFZ : convexHull ℝ (F : Set V) ⊆ Q.Z n := by
    rw [Q.top_space]
    exact K.convexHull_subset_space (Q.top ▸ hF)
  have hb := Q.iterated_drop hi le_rfl hF hFZ hE (Set.subset_inter hEF hEZ)
  have hc := hK F (Q.top ▸ hF)
  omega
lemma card_lower_of_mem_zero {i : ℕ} (hi : i ≤ n) {z : V} (hz : z ∈ Q.Z 0)
    {F : Finset V} (hF : F ∈ (Q.T i).faces) (hFZ : convexHull ℝ (F : Set V) ⊆ Q.Z i)
    (hzF : z ∈ convexHull ℝ (F : Set V)) : i+1 ≤ F.card := by
  obtain ⟨S,hS⟩ := Q.refines (Nat.zero_le i) hi
  have hm : IsMarked (Q.T 0) (convexHull ℝ (F : Set V) ∩ Q.Z 0) :=
    (hS ▸ S.marked hF).inter (Q.marked 0 (Nat.zero_le n))
  obtain ⟨E,hE,_,hEF⟩ := hm z ⟨hzF,hz⟩
  have hb := Q.iterated_drop (Nat.zero_le i) hi hF hFZ hE hEF
  have hc := (Q.T 0).nonempty_of_mem_faces hE |>.card_pos
  omega
lemma zero_carrier (hK : ∀ F ∈ K.faces, F.card ≤ n+1) {i : ℕ} (hi : i ≤ n)
    {z : V} (hz : z ∈ Q.Z 0) :
    ∃ F ∈ (Q.T i).faces, convexHull ℝ (F : Set V) ⊆ Q.Z i ∧
      z ∈ convexHull ℝ (F : Set V) ∧ F.card = i+1 ∧
      (∀ E ∈ (Q.T i).faces, z ∈ convexHull ℝ (E : Set V) → F ⊆ E) ∧
      (∀ E ∈ (Q.T i).faces, z ∈ convexHull ℝ (E : Set V) →
        E.card = i+1 → E = F) := by
  have hzi := Q.subset (Nat.zero_le i) hi hz
  obtain ⟨F,hF,hzF,hmin⟩ := exists_smallest_carrier (Q.T i)
    ((Q.marked i hi).subset_space hzi)
  obtain ⟨E,hE,hzE,hEZ⟩ := Q.marked i hi z hzi
  have hFZ := (convexHull_mono (hmin E hE hzE)).trans hEZ
  have hb := Q.dimension_bound hK hi hF hFZ
  have hl := Q.card_lower_of_mem_zero hi hz hF hFZ hzF
  have hc : F.card = i+1 := by omega
  refine ⟨F,hF,hFZ,hzF,hc,hmin,?_⟩
  intro E hE hzE hcard
  exact (Finset.eq_of_subset_of_card_le (hmin E hE hzE) (by omega)).symm
end PointFiltration
end
section
open Set Finset
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K S T : Geometry.SimplicialComplex ℝ V}
lemma IsMarked.contains_of_positive_barycenter {P : Set V} (hP : IsMarked K P)
    {F : Finset V} (hF : F ∈ K.faces) (w : V → ℝ)
    (hw : ∀ x ∈ F, 0 < w x) (hws : ∑ x ∈ F, w x = 1)
    (hp : (∑ x ∈ F, w x • x) ∈ P) : convexHull ℝ (F : Set V) ⊆ P := by
  obtain ⟨E,hE,hpE,hEP⟩ := hP _ hp
  exact (convexHull_mono (Sparse.simplex_contains_positivePoint K hF hE w hw hws hpE)).trans hEP
lemma IsMarked.face_in_union {I : Type*} {P : I → Set V}
    (hP : ∀ i, IsMarked K (P i)) {F : Finset V} (hF : F ∈ K.faces)
    (hFU : convexHull ℝ (F : Set V) ⊆ ⋃ i, P i) :
    ∃ i, convexHull ℝ (F : Set V) ⊆ P i := by
  let c : ℝ := (F.card : ℝ)⁻¹
  have hc : 0 < c := inv_pos.mpr (Nat.cast_pos.mpr (K.nonempty_of_mem_faces hF).card_pos)
  have hs : ∑ x ∈ F, c = 1 := by simp [c,ne_of_gt (Nat.cast_pos.mpr
    (K.nonempty_of_mem_faces hF).card_pos : (0 : ℝ) < F.card)]
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hFU (Sparse.sum_weights_mem_convexHull F
    (fun _ _ => hc.le) hs))
  exact ⟨i,(hP i).contains_of_positive_barycenter hF _ (fun _ _ => hc) hs hi⟩
lemma dimensionDrop_union_levels {I : Type*} (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
    {P : Set V} {Z : I → Set V} (hZ : ∀ i, IsMarked S (Z i))
    (hlevel : ∀ i, Z i ⊆ {x | a i x = b i})
    (hgeneric : ∀ F ∈ T.faces, ∀ i, ∃ v ∈ F, a i v ≠ b i) :
    DimensionDrop T S P (⋃ i, Z i) := by
  intro F hF _ E hE hEF
  obtain ⟨i,hi⟩ := IsMarked.face_in_union hZ hE (fun x hx => (hEF hx).2)
  exact card_lt_of_generic_hyperplane (S.indep hE)
    ((subset_convexHull ℝ _).trans (fun x hx => (hEF hx).1)) (a i) (b i)
    (fun x hx => hlevel i (hi (subset_convexHull ℝ _ hx))) (hgeneric F hF i)
lemma DimensionDrop.refine {P Z : Set V} (h : DimensionDrop T S P Z)
    (hZ : IsMarked S Z) {L : Geometry.SimplicialComplex ℝ V}
    (hL : Refines L S) (hST : Refines S T) : DimensionDrop T L P Z := by
  obtain ⟨A,rfl⟩ := hL
  obtain ⟨B,rfl⟩ := hST
  intro F hF hFP E hE hEF
  have hm : IsMarked B.complex (convexHull ℝ (F : Set V) ∩ Z) :=
    (B.marked hF).inter hZ
  obtain ⟨C,hC,hCP,hEC⟩ := A.carrier_marked hm hE hEF
  have hcard : E.card ≤ C.card := (A.complex.indep hE).card_le_card_of_subset_affineSpan
    ((subset_convexHull ℝ _).trans (hEC.trans (convexHull_subset_affineSpan _)))
  exact lt_of_le_of_lt hcard (h F hF hFP C hC hCP)
end
section
open Set Finset
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K : Geometry.SimplicialComplex ℝ V}
lemma IsMarked.inter_iInter {I : Type*} {P : Set V} {Q : I → Set V}
    (hP : IsMarked K P) (hQ : ∀ i, IsMarked K (K.space ∩ Q i)) :
    IsMarked K (P ∩ ⋂ i, Q i) := by
  intro x hx
  obtain ⟨F,hF,hxF,hmin⟩ := exists_smallest_carrier K (hP.subset_space hx.1)
  obtain ⟨E,hE,hxE,hEP⟩ := hP _ hx.1
  refine ⟨F,hF,hxF,fun y hy => ⟨hEP (convexHull_mono (hmin E hE hxE) hy),?_⟩⟩
  apply Set.mem_iInter.mpr
  intro i
  obtain ⟨E,hE,hxE,hEQ⟩ := hQ i _ ⟨hP.subset_space hx.1,Set.mem_iInter.mp hx.2 i⟩
  exact (hEQ (convexHull_mono (hmin E hE hxE) hy)).2
namespace UniversalCuts
variable {J : Type*} (d : UniversalCuts V J)
public def closedPatch (P : Set V) (A : Finset J) : Set V :=
  P ∩ {x | ∀ j ∈ A, d.form j x ≤ d.level j}
public def outerPatch (P : Set V) (A : Finset J) : Set V :=
  P ∩ {x | ∃ j ∈ A, d.level j ≤ d.form j x}
public def spherePatch (P : Set V) (A : Finset J) : Set V :=
  d.closedPatch P A ∩ {x | ∃ j ∈ A, d.form j x = d.level j}
lemma closedPatch_marked {S : Geometry.SimplicialComplex ℝ V} {P : Set V}
    (hP : IsMarked (d.onComplex S).globalComplex P) (A : Finset J) :
    IsMarked (d.onComplex S).globalComplex (d.closedPatch P A) := by
  have hh := hP.inter_iInter (I := A) (Q := fun j => {x | d.form j x ≤ d.level j})
    (fun j => by simpa only [LocalCutData.globalComplex_space,UniversalCuts.onComplex]
      using (d.onComplex S).globalComplex_marked_le j)
  convert hh using 1
  ext x
  simp only [closedPatch,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_iInter,Subtype.forall]
lemma outerPatch_marked {S : Geometry.SimplicialComplex ℝ V} {P : Set V}
    (hP : IsMarked (d.onComplex S).globalComplex P) (A : Finset J) :
    IsMarked (d.onComplex S).globalComplex (d.outerPatch P A) := by
  have hh := hP.inter (IsMarked.iUnion (fun j : A => (d.onComplex S).globalComplex_marked_ge j))
  convert hh using 1
  ext x
  simp only [outerPatch,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_iUnion,Subtype.exists]
  constructor
  · rintro ⟨hx,j,hj,hh⟩
    exact ⟨hx,j,hj,(LocalCutData.globalComplex_space (d.onComplex S)) ▸ hP.subset_space hx,hh⟩
  · rintro ⟨hx,j,hj,_,hh⟩
    exact ⟨hx,j,hj,hh⟩
lemma spherePatch_marked {S : Geometry.SimplicialComplex ℝ V} {P : Set V}
    (hP : IsMarked (d.onComplex S).globalComplex P) (A : Finset J) :
    IsMarked (d.onComplex S).globalComplex (d.spherePatch P A) := by
  have hC := d.closedPatch_marked hP A
  have hh := hC.inter (IsMarked.iUnion (fun j : A => (d.onComplex S).globalComplex_marked_eq j))
  convert hh using 1
  ext x
  simp only [spherePatch,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_iUnion,Subtype.exists]
  constructor
  · rintro ⟨hx,j,hj,hh⟩
    exact ⟨hx,j,hj,(LocalCutData.globalComplex_space (d.onComplex S)) ▸ hC.subset_space hx,hh⟩
  · rintro ⟨hx,j,hj,_,hh⟩
    exact ⟨hx,j,hj,hh⟩
lemma spherePatches_dimensionDrop {I : Type*} {S : Geometry.SimplicialComplex ℝ V}
    {P : I → Set V} (hP : ∀ i, IsMarked (d.onComplex S).globalComplex (P i))
    (A : I → Finset J) (t : ℝ) (ht : ∀ j, d.level j = t)
    (hg : ∀ F ∈ S.faces, ∀ j, ∃ v ∈ F, d.form j v ≠ t) (Z : Set V) :
    DimensionDrop S (d.onComplex S).globalComplex Z (⋃ i, d.spherePatch (P i) (A i)) := by
  intro F hF _ E hE hEF
  obtain ⟨i,hi⟩ := IsMarked.face_in_union (fun i => d.spherePatch_marked (hP i) (A i))
    hE (fun x hx => (hEF hx).2)
  apply card_lt_of_generic_max_level (fun j : A i => d.form j) t
    ((d.onComplex S).globalComplex.nonempty_of_mem_faces hE)
    ((d.onComplex S).globalComplex.indep hE)
    ((subset_convexHull ℝ _).trans (fun x hx => (hEF hx).1))
    (fun j => hg F hF j)
  · intro x hx j
    simpa only [← ht j] using (hi hx).1.2 j j.property
  · intro x hx
    obtain ⟨j,hj,hjx⟩ := (hi hx).2
    exact ⟨⟨j,hj⟩,hjx.trans (ht j)⟩
end UniversalCuts
end
open Set Finset
open scoped Classical Topology
variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] {K : Geometry.SimplicialComplex ℝ V}
namespace MarkedFamily
lemma set_localConstancy {T : SubdivisionFamily X K} (P : MarkedFamily T)
    (s : Finset V) (hs : s ∈ K.faces) :
    IsLocallyConstant (fun x => P.val x ∩ convexHull ℝ (s : Set V)) := by
  let U : Set (Finset V) → Set V := fun A => ⋃ t ∈ A, convexHull ℝ (t : Set V)
  have he (x : X) : P.val x ∩ convexHull ℝ (s : Set V) = U
      ((restrictComplex (geometricRestriction (T.val x).complex (P.val x))
        (convexHull ℝ (s : Set V))).faces) := by
    have hh := restrictComplex_space_of_respects
      (geometricRestriction (T.val x).complex (P.val x)) (convexHull ℝ (s : Set V))
      (fun t ht => (T.val x).respects s hs t ht.1)
    rw [(P.marked x).restriction_space] at hh
    exact hh.symm
  simp_rw [he]
  exact (P.localConstancy s hs).comp U
public def ofSets (T : SubdivisionFamily X K) (P : X → Set V)
    (hP : ∀ x, IsMarked (T.val x).complex (P x))
    (hLC : ∀ s ∈ K.faces, IsLocallyConstant (fun x => P x ∩ convexHull ℝ (s : Set V))) :
    MarkedFamily T where
  val := P
  marked := hP
  localConstancy := by
    intro s hs
    let F : Set (Finset V) → Set V → Set (Finset V) :=
      fun A Q => {t | t ∈ A ∧ convexHull ℝ (t : Set V) ⊆ Q}
    have he (x : X) :
        (restrictComplex (geometricRestriction (T.val x).complex (P x))
          (convexHull ℝ (s : Set V))).faces = F
        ((restrictComplex (T.val x).complex (convexHull ℝ (s : Set V))).faces)
        (P x ∩ convexHull ℝ (s : Set V)) := by
      ext t
      change ((t ∈ (T.val x).complex.faces ∧ convexHull ℝ (t : Set V) ⊆ P x) ∧
        (t : Set V) ⊆ convexHull ℝ (s : Set V)) ↔
        ((t ∈ (T.val x).complex.faces ∧ (t : Set V) ⊆ convexHull ℝ (s : Set V)) ∧
          convexHull ℝ (t : Set V) ⊆ P x ∩ convexHull ℝ (s : Set V))
      constructor
      · rintro ⟨⟨ht,hP⟩,hst⟩
        exact ⟨⟨ht,hst⟩,Set.subset_inter hP (convexHull_min hst (convex_convexHull _ _))⟩
      · rintro ⟨⟨ht,hst⟩,hP⟩
        exact ⟨⟨ht,fun _ hy => (hP hy).1⟩,hst⟩
    simp_rw [he]
    exact (T.localConstancy s hs).comp₂ (hLC s hs) F
public def refine {T S : SubdivisionFamily X K} (P : MarkedFamily T)
    (hS : ∀ x, Refines (S.val x).complex (T.val x).complex) : MarkedFamily S :=
  ofSets S P.val (fun x => by
    obtain ⟨W,hW⟩ := hS x
    rw [← hW]
    exact W.preserves_marked (P.marked x)) P.set_localConstancy
public def inter {T : SubdivisionFamily X K} (P Q : MarkedFamily T) : MarkedFamily T :=
  ofSets T (fun x => P.val x ∩ Q.val x)
    (fun x => (P.marked x).inter (Q.marked x)) (by
      intro s hs
      have hh := (P.set_localConstancy s hs).comp₂ (Q.set_localConstancy s hs) Set.inter
      convert hh using 1
      ext x y
      change ((y ∈ P.val x ∧ y ∈ Q.val x) ∧ y ∈ convexHull ℝ (s : Set V)) ↔
        ((y ∈ P.val x ∧ y ∈ convexHull ℝ (s : Set V)) ∧
          (y ∈ Q.val x ∧ y ∈ convexHull ℝ (s : Set V)))
      tauto)
omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
lemma locallyConstant_active_union {I : Type*} (A : I → Set V) (B : I → Set X)
    (hB : ∀ i, IsClopen (B i)) (Q : Set V)
    (hfinite : {i | (A i ∩ Q).Nonempty}.Finite) :
    IsLocallyConstant (fun x => (⋃ i, if x ∈ B i then A i else ∅) ∩ Q) := by
  classical
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have hp (i : I) : ∀ᶠ y in 𝓝 x, (y ∈ B i ↔ x ∈ B i) := by
    by_cases hx : x ∈ B i
    · exact Filter.Eventually.mono ((hB i).2.mem_nhds hx) (by intro y hy; exact ⟨fun _ => hx, fun _ => hy⟩)
    · exact Filter.Eventually.mono ((hB i).1.isOpen_compl.mem_nhds hx)
        (by intro y hy; exact ⟨fun h => False.elim (hy h), fun h => False.elim (hx h)⟩)
  filter_upwards [hfinite.eventually_all.mpr (fun i _ => hp i)] with y hy
  ext p
  simp only [Set.mem_inter_iff,Set.mem_iUnion]
  constructor
  · rintro ⟨⟨i,hi⟩,hpQ⟩
    by_cases hyB : y ∈ B i
    · simp only [hyB,ite_true] at hi
      have hxB := (hy i ⟨p,hi,hpQ⟩).mp hyB
      exact ⟨⟨i,by simpa only [hxB,ite_true] using hi⟩,hpQ⟩
    · simp only [hyB,ite_false,Set.mem_empty_iff_false] at hi
  · rintro ⟨⟨i,hi⟩,hpQ⟩
    by_cases hxB : x ∈ B i
    · simp only [hxB,ite_true] at hi
      have hyB := (hy i ⟨p,hi,hpQ⟩).mpr hxB
      exact ⟨⟨i,by simpa only [hyB,ite_true] using hi⟩,hpQ⟩
    · simp only [hxB,ite_false,Set.mem_empty_iff_false] at hi
end MarkedFamily
end BassTrace.Sparse.Cuts
end
end OAI
end Mod_MarkedSubdivisions

section Mod_ActivatedUnions
namespace OAI
noncomputable section
namespace BassTrace.Sparse.Cuts
section
open Set Finset
open scoped Classical Topology
variable {V X I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] {K : Geometry.SimplicialComplex ℝ V}
public def activatedUnion (A : I → Set V) (B : I → Set X) (x : X) : Set V :=
  ⋃ i, if x ∈ B i then A i else ∅
public def replacementSet (P Z : Set V) (U S : I → Set V) (B : I → Set X) (x : X) : Set V :=
  (Z \ activatedUnion U B x) ∪ (P ∩ activatedUnion S B x)
omit [TopologicalSpace X] in
lemma activatedUnion_marked (T : Geometry.SimplicialComplex ℝ V)
    (A : I → Set V) (hA : ∀ i, IsMarked T (A i)) (B : I → Set X) (x : X) :
    IsMarked T (activatedUnion A B x) := by
  apply IsMarked.iUnion
  intro i
  split_ifs
  · exact hA i
  · intro p hp
    exact hp.elim
omit [TopologicalSpace X] in
lemma difference_activatedUnion_marked (T : Geometry.SimplicialComplex ℝ V)
    {Z : Set V} (hZ : IsMarked T Z) (U : I → Set V)
    (hU : ∀ i, IsMarked T (T.space \ U i)) (B : I → Set X) (x : X) :
    IsMarked T (Z \ activatedUnion U B x) := by
  have hh := hZ.inter_iInter (I := I)
    (Q := fun i => if x ∈ B i then (U i)ᶜ else Set.univ) (by
      intro i
      split_ifs
      · exact hU i
      · simpa only [Set.inter_univ] using isMarked_space T)
  convert hh using 1
  ext p
  simp only [Set.mem_sdiff,activatedUnion,Set.mem_iUnion,Set.mem_inter_iff,
    Set.mem_iInter]
  constructor
  · rintro ⟨hp,hout⟩
    refine ⟨hp,fun i => ?_⟩
    by_cases hi : x ∈ B i
    · simp only [hi,ite_true,Set.mem_compl_iff]
      intro hpi
      exact hout ⟨i,by simpa only [hi,ite_true] using hpi⟩
    · simp only [hi,ite_false,Set.mem_univ]
  · rintro ⟨hp,hout⟩
    refine ⟨hp,fun ⟨i,hi⟩ => ?_⟩
    have hoi := hout i
    by_cases hxi : x ∈ B i
    · simp only [hxi,ite_true] at hi hoi
      exact hoi hi
    · simp only [hxi,ite_false,Set.mem_empty_iff_false] at hi
omit [TopologicalSpace X] in
lemma replacementSet_marked (T : Geometry.SimplicialComplex ℝ V)
    {P Z : Set V} (hP : IsMarked T P) (hZ : IsMarked T Z)
    (U S : I → Set V) (hU : ∀ i, IsMarked T (T.space \ U i))
    (hS : ∀ i, IsMarked T (S i)) (B : I → Set X) (x : X) :
    IsMarked T (replacementSet P Z U S B x) := by
  exact (difference_activatedUnion_marked T hZ U hU B x).union
    (hP.inter (activatedUnion_marked T S hS B x))
omit [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X] in
lemma replacementSet_subset {P Z : Set V} (hZ : Z ⊆ P)
    (U S : I → Set V) (B : I → Set X) (x : X) :
    replacementSet P Z U S B x ⊆ P := by
  intro p hp
  exact hp.elim (fun h => hZ h.1) (fun h => h.1)
namespace MarkedFamily
public def replacement {T : SubdivisionFamily X K} (P Z : MarkedFamily T)
    (U S : I → Set V) (B : I → Set X) (hB : ∀ i, IsClopen (B i))
    (hU : ∀ x i, IsMarked (T.val x).complex ((T.val x).complex.space \ U i))
    (hS : ∀ x i, IsMarked (T.val x).complex (S i))
    (hfinU : ∀ s ∈ K.faces, {i | (U i ∩ convexHull ℝ (s : Set V)).Nonempty}.Finite)
    (hfinS : ∀ s ∈ K.faces, {i | (S i ∩ convexHull ℝ (s : Set V)).Nonempty}.Finite) :
    MarkedFamily T :=
  ofSets T (fun x => replacementSet (P.val x) (Z.val x) U S B x)
    (fun x => replacementSet_marked (T.val x).complex (P.marked x) (Z.marked x)
      U S (hU x) (hS x) B x) (by
    intro s hs
    let Q := convexHull ℝ (s : Set V)
    have hZ := Z.set_localConstancy s hs
    have hP := P.set_localConstancy s hs
    have hU' := locallyConstant_active_union U B hB Q (hfinU s hs)
    have hS' := locallyConstant_active_union S B hB Q (hfinS s hs)
    have hh := (hZ.comp₂ hU' Set.diff).comp₂ (hP.comp₂ hS' Set.inter) Set.union
    convert hh using 1
    ext x p
    change (((p ∈ Z.val x ∧ p ∉ activatedUnion U B x) ∨
      (p ∈ P.val x ∧ p ∈ activatedUnion S B x)) ∧ p ∈ Q) ↔
      (((p ∈ Z.val x ∧ p ∈ Q) ∧ ¬ (p ∈ activatedUnion U B x ∧ p ∈ Q)) ∨
       ((p ∈ P.val x ∧ p ∈ Q) ∧ (p ∈ activatedUnion S B x ∧ p ∈ Q)))
    tauto)
end MarkedFamily
end
open Set Finset
open scoped Topology
variable {V X I J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X]
variable {K : Geometry.SimplicialComplex ℝ V}
lemma sphereUnion_componentDiameter (ρ : V → V → ℝ) (P : Set V)
    (hP : P ⊆ K.space) (f : I → V → ℝ) (t R : ℝ)
    (hcont : ∀ i, ContinuousOn (f i) K.space)
    (hcover : ∀ p ∈ K.space, ∃ i, f i p < t)
    (htriangle : ∀ i p, p ∈ K.space → ∀ q, q ∈ K.space → ρ p q ≤ f i p + f i q)
    (ht : t ≤ R) :
    ComponentDiameter ρ (P \ (P ∩ ⋃ i, {p | f i p = t})) (2*R) := by
  intro C hC hCP p hp q hq
  have hCK : C ⊆ K.space := fun y hy => hP (hCP hy).1
  obtain ⟨i,hip⟩ := hcover p (hCK hp)
  have hq' : f i q < t := by
    by_contra hh
    obtain ⟨z,hz,hzt⟩ := hC.intermediate_value hp hq ((hcont i).mono hCK)
      ⟨hip.le,le_of_not_gt hh⟩
    exact (hCP hz).2 ⟨(hCP hz).1,Set.mem_iUnion.mpr ⟨i,hzt⟩⟩
  exact (htriangle i p (hCK hp) q (hCK hq)).trans (by linarith)
namespace UniversalCuts
variable (d : UniversalCuts V J)
public def sphereStep (T : SubdivisionFamily X K) (P : MarkedFamily T)
    (ρ : V → V → ℝ) (R t : ℝ) (f : I → V → ℝ)
    (patch : I → Set V) (A : I → Finset J)
    (hpatch : ∀ i, IsMarked K (patch i))
    (hsphere : ∀ i, K.space ∩ {p | f i p = t} = d.spherePatch (patch i) (A i))
    (hlevel : ∀ j, d.level j = t)
    (hgeneric : ∀ x F, F ∈ (T.val x).complex.faces → ∀ j, ∃ v ∈ F, d.form j v ≠ t)
    (hcont : ∀ i, ContinuousOn (f i) K.space)
    (hcover : ∀ p ∈ K.space, ∃ i, f i p < t)
    (htriangle : ∀ i p, p ∈ K.space → ∀ q, q ∈ K.space → ρ p q ≤ f i p + f i q)
    (ht : t ≤ R) : AdmissibleStep ρ R T P := by
  let S := d.refineFamily T
  have hfiner (x : X) : Refines (S.val x).complex (T.val x).complex :=
    d.refine_refines (T.val x)
  have hpatch' (x : X) (i : I) : IsMarked (S.val x).complex (patch i) := by
    exact (S.val x).preserves_marked (hpatch i)
  let W : Set V := ⋃ i, d.spherePatch (patch i) (A i)
  have hW (x : X) : IsMarked (S.val x).complex W :=
    IsMarked.iUnion fun i => d.spherePatch_marked (hpatch' x i) (A i)
  have hspace (x : X) : (T.val x).complex.space = K.space := (T.val x).space_eq
  have hP (x : X) : P.val x ⊆ K.space := by
    rw [← hspace x]
    exact (P.marked x).subset_space
  have hP' (x : X) : IsMarked (S.val x).complex (P.val x) :=
    (hfiner x).preserves_marked (P.marked x)
  let Z : MarkedFamily S := MarkedFamily.ofSets S (fun x => P.val x ∩ W)
    (fun x => (hP' x).inter (hW x)) (by
      intro s hs
      have hh := (P.set_localConstancy s hs).comp (fun Q => Q ∩ W)
      convert hh using 1
      ext x p
      simp only [Function.comp_apply,Set.mem_inter_iff]
      tauto)
  refine { next := S
           finer := hfiner
           oldMarked := hP'
           zero := Z
           subset := fun _ => Set.inter_subset_left
           dimensionDrop := ?_
           diameter := ?_ }
  · intro x F hF hFP E hE hEF
    apply d.spherePatches_dimensionDrop (hpatch' x) A t hlevel (hgeneric x) (P.val x)
      F hF hFP E hE
    exact fun p hp => ⟨(hEF hp).1,(hEF hp).2.2⟩
  · intro x
    have he : P.val x ∩ W = P.val x ∩ ⋃ i, {p | f i p = t} := by
      ext p
      simp only [W,Set.mem_inter_iff,Set.mem_iUnion]
      constructor
      · rintro ⟨hp,i,hi⟩
        exact ⟨hp,i,((hsphere i).symm ▸ hi).2⟩
      · rintro ⟨hp,i,hi⟩
        exact ⟨hp,i,(hsphere i) ▸ ⟨hP x hp,hi⟩⟩
    change ComponentDiameter ρ (P.val x \ (P.val x ∩ W)) (2*R)
    rw [he]
    exact sphereUnion_componentDiameter ρ (P.val x) (hP x) f t R hcont hcover htriangle ht
end UniversalCuts
end BassTrace.Sparse.Cuts
end
end OAI
end Mod_ActivatedUnions

section Mod_TransportMetric
namespace OAI
namespace BassTrace.Sparse
open Finset
public structure FinProbability (Y : Type*) where
  coeff : Y →₀ ℝ
  nonneg : ∀ y, 0 ≤ coeff y
  total : coeff.sum (fun _ r => r) = 1
namespace FinProbability
variable {Y : Type*}
theorem ext_coeff {p q : FinProbability Y} (h : p.coeff = q.coeff) : p = q := by
  cases p
  cases q
  cases h
  rfl
public noncomputable def expectation (p : FinProbability Y) (f : Y → ℝ) : ℝ :=
  p.coeff.sum fun y r => r * f y
lemma expectation_const (p : FinProbability Y) (c : ℝ) :
    p.expectation (fun _ => c) = c := by
  classical
  unfold expectation Finsupp.sum at *
  rw [← Finset.sum_mul, show (∑ y ∈ p.coeff.support, p.coeff y) = 1 from p.total, one_mul]
lemma expectation_add (p : FinProbability Y) (f g : Y → ℝ) :
    p.expectation (fun y => f y + g y) = p.expectation f + p.expectation g := by
  classical
  simp [expectation, Finsupp.sum, mul_add, Finset.sum_add_distrib]
lemma expectation_sub (p : FinProbability Y) (f g : Y → ℝ) :
    p.expectation (fun y => f y - g y) = p.expectation f - p.expectation g := by
  classical
  simp [expectation, Finsupp.sum, mul_sub, Finset.sum_sub_distrib]
lemma expectation_neg (p : FinProbability Y) (f : Y → ℝ) :
    p.expectation (-f) = - p.expectation f := by
  classical
  simp [expectation, Finsupp.sum]
lemma expectation_mono (p : FinProbability Y) {f g : Y → ℝ} (h : ∀ y, f y ≤ g y) :
    p.expectation f ≤ p.expectation g := by
  classical
  exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (p.nonneg y)
lemma expectation_nonneg (p : FinProbability Y) {f : Y → ℝ} (h : ∀ y, 0 ≤ f y) :
    0 ≤ p.expectation f := by
  classical
  exact Finset.sum_nonneg fun y _ => mul_nonneg (p.nonneg y) (h y)
lemma abs_expectation_le (p : FinProbability Y) (f : Y → ℝ) :
    |p.expectation f| ≤ p.expectation (fun y => |f y|) := by
  classical
  unfold expectation Finsupp.sum
  calc
    |∑ y ∈ p.coeff.support, p.coeff y * f y|
      ≤ ∑ y ∈ p.coeff.support, |p.coeff y * f y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y ∈ p.coeff.support, p.coeff y * |f y| := by
      congr 1
      funext y
      rw [abs_mul, abs_of_nonneg (p.nonneg y)]
public noncomputable def gap (p q : FinProbability Y) (f : Y → ℝ) : ℝ :=
  p.expectation f - q.expectation f
lemma gap_const (p q : FinProbability Y) (c : ℝ) : p.gap q (fun _ => c) = 0 := by
  simp [gap, expectation_const]
lemma gap_sub_const (p q : FinProbability Y) (f : Y → ℝ) (c : ℝ) :
    p.gap q (fun y => f y - c) = p.gap q f := by
  simp only [gap, expectation_sub, expectation_const]
  ring
lemma gap_neg (p q : FinProbability Y) (f : Y → ℝ) :
    p.gap q (-f) = -p.gap q f := by
  simp only [gap, expectation_neg]
  ring
lemma gap_add (p q : FinProbability Y) (f g : Y → ℝ) :
    p.gap q (f + g) = p.gap q f + p.gap q g := by
  rw [gap, show f + g = fun y => f y + g y from rfl,
    expectation_add, expectation_add]
  simp only [gap]
  ring
lemma gap_telescope (p q r : FinProbability Y) (f : Y → ℝ) :
    p.gap r f = p.gap q f + q.gap r f := by
  simp only [gap]
  ring
lemma coeff_support_nonempty (p : FinProbability Y) : p.coeff.support.Nonempty := by
  by_contra h
  have he := Finset.not_nonempty_iff_eq_empty.mp h
  have hz : p.coeff = 0 := Finsupp.support_eq_empty.mp he
  have ht := p.total
  simp [hz] at ht
lemma gap_bound [PseudoMetricSpace Y] (p q : FinProbability Y)
    (f : Y → ℝ) (hf : LipschitzWith 1 f) (o : Y) :
    |p.gap q f| ≤ p.expectation (fun y => dist y o) +
      q.expectation (fun y => dist y o) := by
  rw [← gap_sub_const p q f (f o)]
  unfold gap
  calc
    |p.expectation (fun y => f y - f o) - q.expectation (fun y => f y - f o)|
      ≤ |p.expectation (fun y => f y - f o)| +
        |q.expectation (fun y => f y - f o)| := abs_sub _ _
    _ ≤ p.expectation (fun y => dist y o) + q.expectation (fun y => dist y o) := by
      apply add_le_add
      · apply (p.abs_expectation_le _).trans
        apply p.expectation_mono
        intro y
        simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hf.dist_le_mul y o
      · apply (q.abs_expectation_le _).trans
        apply q.expectation_mono
        intro y
        simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hf.dist_le_mul y o
public noncomputable def transport [PseudoMetricSpace Y] (p q : FinProbability Y) : ℝ :=
  sSup {r : ℝ | ∃ f : Y → ℝ, LipschitzWith 1 f ∧ p.gap q f = r}
lemma potential_values_nonempty [PseudoMetricSpace Y] (p q : FinProbability Y) :
    {r : ℝ | ∃ f : Y → ℝ, LipschitzWith 1 f ∧ p.gap q f = r}.Nonempty := by
  refine ⟨0, fun _ => 0, (LipschitzWith.const 0).weaken (by norm_num), ?_⟩
  exact gap_const p q 0
lemma potential_values_bddAbove [PseudoMetricSpace Y] (p q : FinProbability Y) :
    BddAbove {r : ℝ | ∃ f : Y → ℝ, LipschitzWith 1 f ∧ p.gap q f = r} := by
  classical
  obtain ⟨o, _⟩ := p.coeff_support_nonempty
  refine ⟨p.expectation (fun y => dist y o) + q.expectation (fun y => dist y o), ?_⟩
  rintro r ⟨f, hf, rfl⟩
  exact (le_abs_self _).trans (gap_bound p q f hf o)
lemma gap_le_transport [PseudoMetricSpace Y] (p q : FinProbability Y)
    (f : Y → ℝ) (hf : LipschitzWith 1 f) : p.gap q f ≤ p.transport q :=
  le_csSup (potential_values_bddAbove p q) ⟨f, hf, rfl⟩
lemma abs_gap_le_transport [PseudoMetricSpace Y] (p q : FinProbability Y)
    (f : Y → ℝ) (hf : LipschitzWith 1 f) : |p.gap q f| ≤ p.transport q := by
  apply abs_le.mpr
  constructor
  · have h := gap_le_transport p q (-f) hf.neg
    rw [gap_neg] at h
    linarith
  · exact gap_le_transport p q f hf
lemma transport_nonneg [PseudoMetricSpace Y] (p q : FinProbability Y) :
    0 ≤ p.transport q := by
  simpa [gap_const] using gap_le_transport p q (fun _ => 0) ((LipschitzWith.const 0).weaken (by norm_num))
lemma transport_le [PseudoMetricSpace Y] (p q : FinProbability Y) (b : ℝ)
    (h : ∀ f : Y → ℝ, LipschitzWith 1 f → p.gap q f ≤ b) : p.transport q ≤ b := by
  apply csSup_le (potential_values_nonempty p q)
  rintro r ⟨f, hf, rfl⟩
  exact h f hf
lemma transport_self [PseudoMetricSpace Y] (p : FinProbability Y) : p.transport p = 0 := by
  apply le_antisymm _ (transport_nonneg p p)
  apply transport_le
  intro f _
  simp [gap]
lemma transport_triangle [PseudoMetricSpace Y] (p q r : FinProbability Y) :
    p.transport r ≤ p.transport q + q.transport r := by
  apply transport_le
  intro f hf
  rw [gap_telescope p q r f]
  exact add_le_add (gap_le_transport p q f hf) (gap_le_transport q r f hf)
lemma transport_comm [PseudoMetricSpace Y] (p q : FinProbability Y) :
    p.transport q = q.transport p := by
  suffices ∀ p q : FinProbability Y, p.transport q ≤ q.transport p from
    le_antisymm (this p q) (this q p)
  intro p q
  apply transport_le
  intro f hf
  have h := gap_le_transport q p (-f) hf.neg
  simp only [gap, expectation_neg] at *
  linarith
lemma expectation_vertex_indicator [DecidableEq Y] (p : FinProbability Y) (v : Y) :
    p.expectation (fun y => if y = v then (1 : ℝ) else 0) = p.coeff v := by
  classical
  simp only [expectation, Finsupp.sum, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm
lemma coordinate_control [MetricSpace Y] (p q : FinProbability Y)
    (hdiscrete : ∀ y z : Y, y ≠ z → 1 ≤ dist y z) (v : Y) :
    |p.coeff v - q.coeff v| ≤ p.transport q := by
  classical
  let f : Y → ℝ := fun y => if y = v then 1 else 0
  have hf : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    simp only [NNReal.coe_one, one_mul]
    by_cases hy : y = v <;> by_cases hz : z = v
    · simp [f, hy, hz]
    · simpa [f, hy, hz] using hdiscrete y z (fun h => hz (h ▸ hy))
    · simpa [f, hy, hz] using hdiscrete y z (fun h => hy (h.symm ▸ hz))
    · simp [f, hy, hz]
  simpa only [gap, f, expectation_vertex_indicator] using abs_gap_le_transport p q f hf
lemma transport_eq_zero_iff [MetricSpace Y] (p q : FinProbability Y)
    (hdiscrete : ∀ y z : Y, y ≠ z → 1 ≤ dist y z) : p.transport q = 0 ↔ p = q := by
  constructor
  · intro h
    apply ext_coeff
    ext v
    have hv := coordinate_control p q hdiscrete v
    rw [h] at hv
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hv (abs_nonneg _)))
  · rintro rfl
    exact transport_self _
lemma expectation_eq_zero_of_support (p : FinProbability Y) (f : Y → ℝ)
    (hf : ∀ y ∈ p.coeff.support, f y = 0) : p.expectation f = 0 := by
  classical
  unfold expectation Finsupp.sum
  exact Finset.sum_eq_zero fun y hy => by
    change p.coeff y * f y = 0
    rw [hf y hy, mul_zero]
lemma exists_support_le_expectation (p : FinProbability Y) (f : Y → ℝ) :
    ∃ y ∈ p.coeff.support, f y ≤ p.expectation f := by
  classical
  by_contra! h
  have hlt : p.expectation (fun _ => p.expectation f) < p.expectation f := by
    unfold expectation Finsupp.sum
    apply Finset.sum_lt_sum
    · intro y hy
      exact (mul_lt_mul_of_pos_left (h y hy)
        (lt_of_le_of_ne (p.nonneg y) (Ne.symm (Finsupp.mem_support_iff.mp hy)))).le
    · obtain ⟨y, hy⟩ := p.coeff_support_nonempty
      exact ⟨y, hy, mul_lt_mul_of_pos_left (h y hy)
        (lt_of_le_of_ne (p.nonneg y) (Ne.symm (Finsupp.mem_support_iff.mp hy)))⟩
  rw [expectation_const] at hlt
  exact (lt_irrefl _ hlt)
lemma expectation_distance_support_le [MetricSpace Y] (c p : FinProbability Y) :
    p.expectation (fun y => Metric.infDist y (c.coeff.support : Set Y)) ≤
      c.transport p := by
  have hc : c.expectation (fun y => Metric.infDist y (c.coeff.support : Set Y)) = 0 := by
    apply expectation_eq_zero_of_support
    intro y hy
    exact Metric.infDist_zero_of_mem hy
  have hp : 0 ≤ p.expectation (fun y => Metric.infDist y (c.coeff.support : Set Y)) :=
    p.expectation_nonneg fun _ => Metric.infDist_nonneg
  have h := abs_gap_le_transport c p
    (fun y => Metric.infDist y (c.coeff.support : Set Y))
    (Metric.lipschitz_infDist_pt _)
  simpa only [gap, hc, zero_sub, abs_neg, abs_of_nonneg hp] using h
lemma exists_support_pair_dist_le [MetricSpace Y] (c p : FinProbability Y) :
    ∃ a ∈ c.coeff.support, ∃ v ∈ p.coeff.support, dist a v ≤ c.transport p := by
  obtain ⟨v, hv, hvl⟩ := exists_support_le_expectation p
    (fun y => Metric.infDist y (c.coeff.support : Set Y))
  obtain ⟨a, ha, hva⟩ := c.coeff.support.finite_toSet.isCompact.exists_infDist_eq_dist
    (by simpa using c.coeff_support_nonempty) v
  refine ⟨a, ha, v, hv, ?_⟩
  rw [dist_comm, ← hva]
  exact hvl.trans (expectation_distance_support_le c p)
public noncomputable def rho [PseudoMetricSpace Y] (n : ℕ) (p q : FinProbability Y) : ℝ :=
  p.transport q / Real.sqrt (n : ℝ)
lemma rho_nonneg [PseudoMetricSpace Y] (n : ℕ) (p q : FinProbability Y) :
    0 ≤ rho n p q := div_nonneg (transport_nonneg _ _) (Real.sqrt_nonneg _)
lemma rho_triangle [PseudoMetricSpace Y] (n : ℕ) (p q r : FinProbability Y) :
    rho n p r ≤ rho n p q + rho n q r := by
  unfold rho
  rw [← add_div]
  exact div_le_div_of_nonneg_right (transport_triangle p q r) (Real.sqrt_nonneg _)
lemma rho_comm [PseudoMetricSpace Y] (n : ℕ) (p q : FinProbability Y) :
    rho n p q = rho n q p := by rw [rho, rho, transport_comm p q]
lemma sqrt_mul_rho [PseudoMetricSpace Y] {n : ℕ} (hn : 0 < n) (p q : FinProbability Y) :
    Real.sqrt (n : ℝ) * rho n p q = p.transport q := by
  have hs : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast hn))
  unfold rho
  field_simp
lemma coordinate_control_rho [MetricSpace Y] {n : ℕ} (hn : 0 < n)
    (p q : FinProbability Y) (hdiscrete : ∀ y z : Y, y ≠ z → 1 ≤ dist y z) (v : Y) :
    |p.coeff v - q.coeff v| ≤ Real.sqrt (n : ℝ) * rho n p q := by
  rw [sqrt_mul_rho hn]
  exact coordinate_control p q hdiscrete v
lemma support_distance_rho [MetricSpace Y] {n : ℕ} (hn : 0 < n)
    (c p : FinProbability Y) :
    ∃ a ∈ c.coeff.support, ∃ v ∈ p.coeff.support,
      dist a v ≤ Real.sqrt (n : ℝ) * rho n c p := by
  rw [sqrt_mul_rho hn]
  exact exists_support_pair_dist_le c p
end FinProbability
end BassTrace.Sparse
end OAI
end Mod_TransportMetric

section Mod_AffinePotentials
namespace OAI
namespace BassTrace.Sparse
open Set Filter
open scoped Topology
variable {E I : Type*} [AddCommGroup E] [Module ℝ E] [Fintype I]
public def halfspacePolyhedron (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) : Set E :=
  {x | ∀ i, a i x ≤ b i}
public noncomputable def activeConstraints (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (x : E) : Finset I :=
  Finset.univ.filter fun i => a i x = b i
lemma mem_activeConstraints (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (x : E) (i : I) :
    i ∈ activeConstraints a b x ↔ a i x = b i := by
  classical
  simp [activeConstraints]
lemma exists_extrapolate_mem
    (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) {x y : E}
    (hx : x ∈ halfspacePolyhedron a b)
    (hactive : activeConstraints a b x = activeConstraints a b y) :
    ∃ t : ℝ, 0 < t ∧ x + t • (x - y) ∈ halfspacePolyhedron a b := by
  have hi (i : I) : ∀ᶠ t : ℝ in 𝓝 0, a i (x + t • (x - y)) ≤ b i := by
    by_cases h : a i x = b i
    · have hyi : a i y = b i := by
        rw [← mem_activeConstraints, ← hactive, mem_activeConstraints]
        exact h
      filter_upwards [] with t
      simp only [map_add, map_smul, map_sub, smul_eq_mul, h, hyi, sub_self,
        mul_zero, add_zero, le_refl]
    · have hlt : a i x < b i := lt_of_le_of_ne (hx i) h
      have hc : Continuous (fun t : ℝ => a i x + t * (a i x - a i y)) := by fun_prop
      have he : ∀ᶠ t : ℝ in 𝓝 0, a i x + t * (a i x - a i y) < b i :=
        hc.continuousAt.eventually (gt_mem_nhds (by simpa using hlt))
      filter_upwards [he] with t ht
      simpa only [map_add, map_smul, map_sub, smul_eq_mul] using ht.le
  have hall : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, a i (x + t • (x - y)) ≤ b i :=
    Filter.eventually_all.mpr hi
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨δ / 2, by positivity, hball ?_⟩
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero]
  rw [abs_of_pos (by positivity : 0 < δ / 2)]
  linarith
lemma activeConstraints_injOn_extremePoints
    (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) :
    Set.InjOn (activeConstraints a b) ((halfspacePolyhedron a b).extremePoints ℝ) := by
  intro x hx y hy hactive
  obtain ⟨t, ht, hz⟩ := exists_extrapolate_mem a b hx.1 hactive
  have hsum : t + 1 ≠ 0 := by positivity
  have hseg : x ∈ openSegment ℝ y (x + t • (x - y)) := by
    apply mem_openSegment_iff_div.mpr
    refine ⟨t, 1, ht, by norm_num, ?_⟩
    simp only [smul_add, smul_sub, smul_smul]
    rw [show 1 / (t + 1) * t = t / (t + 1) by ring]
    calc
      _ = (1 / (t + 1) + t / (t + 1)) • x := by module
      _ = x := by rw [← add_div, add_comm 1 t, div_self hsum, one_smul]
  exact (hx.2 hy.1 hz hseg).symm
lemma finite_extremePoints_halfspacePolyhedron
    (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) :
    ((halfspacePolyhedron a b).extremePoints ℝ).Finite := by
  classical
  exact Set.Finite.of_injOn (t := Set.univ) (Set.mapsTo_univ _ _)
    (activeConstraints_injOn_extremePoints a b) Set.finite_univ
public noncomputable def polyhedronVertices (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) : Finset E :=
  (finite_extremePoints_halfspacePolyhedron a b).toFinset
@[simp] lemma mem_polyhedronVertices
    (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (x : E) :
    x ∈ polyhedronVertices a b ↔ x ∈ (halfspacePolyhedron a b).extremePoints ℝ :=
  Set.Finite.mem_toFinset _
section Compact
variable [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
lemma exists_extreme_maximizer {s : Set E} (hs : IsCompact s) (hne : s.Nonempty)
    (f : E →L[ℝ] ℝ) :
    ∃ x ∈ s.extremePoints ℝ, ∀ y ∈ s, f y ≤ f x := by
  obtain ⟨x, hx, hxmax⟩ := hs.exists_isMaxOn hne f.continuous.continuousOn
  have hex : IsExposed ℝ s {x ∈ s | ∀ y ∈ s, f y ≤ f x} := fun _ => ⟨f, rfl⟩
  obtain ⟨z, hz⟩ := (hex.isCompact hs).extremePoints_nonempty ⟨x, hx, hxmax⟩
  exact ⟨z, hex.isExtreme.extremePoints_subset_extremePoints hz, hz.1.2⟩
lemma exists_vertex_maximizer (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hc : IsCompact (halfspacePolyhedron a b))
    (hne : (halfspacePolyhedron a b).Nonempty) (f : E →L[ℝ] ℝ) :
    ∃ x ∈ polyhedronVertices a b, ∀ y ∈ halfspacePolyhedron a b, f y ≤ f x := by
  simpa only [mem_polyhedronVertices] using exists_extreme_maximizer hc hne f
lemma halfspacePolyhedron_eq_convexHull_vertices
    (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hc : IsCompact (halfspacePolyhedron a b)) :
    halfspacePolyhedron a b = convexHull ℝ (polyhedronVertices a b : Set E) := by
  have hv : Convex ℝ (halfspacePolyhedron a b) := by
    intro x hx y hy r s hr hs hrs i
    simp only [map_add, map_smul, smul_eq_mul]
    calc
      r * a i x + s * a i y ≤ r * b i + s * b i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i) hr)
          (mul_le_mul_of_nonneg_left (hy i) hs)
      _ = b i := by rw [← add_mul, hrs, one_mul]
  have he : (polyhedronVertices a b : Set E) =
      (halfspacePolyhedron a b).extremePoints ℝ := by
    ext x
    exact mem_polyhedronVertices a b x
  have h := closure_convexHull_extremePoints hc hv
  rw [← he, ((polyhedronVertices a b).finite_toSet.isClosed_convexHull (𝕜 := ℝ)).closure_eq] at h
  exact h.symm
end Compact
section Potential
variable {V : Type*} [Fintype V] [MetricSpace V]
public def potentialSet : Set (V → ℝ) :=
  {l | (∑ v, l v) = 0 ∧ ∀ v w, |l v - l w| ≤ dist v w}
public noncomputable def potentialLinear : (V × V) ⊕ Bool → (V → ℝ) →ₗ[ℝ] ℝ
  | .inl (v,w) => LinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) v - LinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) w
  | .inr false => ∑ v : V, LinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) v
  | .inr true => -∑ v : V, LinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) v
public def potentialBound : (V × V) ⊕ Bool → ℝ
  | .inl (v,w) => dist v w
  | .inr _ => 0
lemma potentialSet_eq_halfspacePolyhedron :
    (potentialSet : Set (V → ℝ)) = halfspacePolyhedron potentialLinear potentialBound := by
  classical
  ext l
  constructor
  · rintro ⟨hzero, hdist⟩ (⟨v,w⟩ | b)
    · exact le_trans (le_abs_self _) (hdist v w)
    · cases b <;> simp [potentialLinear, potentialBound, hzero]
  · intro h
    have hle : (∑ v, l v) ≤ 0 := by simpa [potentialLinear, potentialBound] using h (.inr false)
    have hge : 0 ≤ ∑ v, l v := by simpa [potentialLinear, potentialBound] using h (.inr true)
    refine ⟨le_antisymm hle hge, fun v w => abs_le.mpr ⟨?_, ?_⟩⟩
    · have h' : l w - l v ≤ dist v w := by
        simpa [potentialLinear, potentialBound, dist_comm] using h (.inl (w,v))
      linarith
    · exact h (.inl (v,w))
lemma zero_mem_potentialSet : (0 : V → ℝ) ∈ potentialSet := by
  simp [potentialSet, dist_nonneg]
lemma isClosed_potentialSet : IsClosed (potentialSet : Set (V → ℝ)) := by
  have heq : (potentialSet : Set (V → ℝ)) =
      {l | (∑ v, l v) = 0} ∩ ⋂ v, ⋂ w, {l | |l v - l w| ≤ dist v w} := by
    ext l
    simp [potentialSet]
  rw [heq]
  apply IsClosed.inter
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_iInter fun v => isClosed_iInter fun w =>
      isClosed_le (by fun_prop) continuous_const
public noncomputable def totalDistances : ℝ := ∑ v : V, ∑ w : V, dist v w
lemma totalDistances_nonneg : 0 ≤ totalDistances (V := V) :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => dist_nonneg
lemma dist_le_totalDistances (v w : V) : dist v w ≤ totalDistances (V := V) := by
  classical
  apply (Finset.single_le_sum (f := fun w' : V => dist v w') (fun _ _ => dist_nonneg) (Finset.mem_univ w)).trans
  exact Finset.single_le_sum (f := fun v' : V => ∑ w' : V, dist v' w')
    (fun _ _ => Finset.sum_nonneg fun _ _ => dist_nonneg) (Finset.mem_univ v)
lemma potential_coordinate_bound [Nonempty V] {l : V → ℝ} (hl : l ∈ potentialSet) (v : V) :
    |l v| ≤ totalDistances (V := V) := by
  classical
  have hmin : ∃ w, l w ≤ 0 := by
    by_contra! h
    have hp : 0 < ∑ w, l w := Finset.sum_pos (fun w _ => h w) Finset.univ_nonempty
    rw [hl.1] at hp
    exact lt_irrefl 0 hp
  have hmax : ∃ w, 0 ≤ l w := by
    by_contra! h
    have hp : ∑ w, l w < 0 := Finset.sum_neg (fun w _ => h w) Finset.univ_nonempty
    rw [hl.1] at hp
    exact lt_irrefl 0 hp
  obtain ⟨w, hw⟩ := hmin
  obtain ⟨z, hz⟩ := hmax
  have hvw := (hl.2 v w).trans (dist_le_totalDistances v w)
  have hvz := (hl.2 v z).trans (dist_le_totalDistances v z)
  rw [abs_le] at hvw hvz ⊢
  constructor <;> linarith
lemma isCompact_potentialSet [Nonempty V] : IsCompact (potentialSet : Set (V → ℝ)) := by
  apply IsCompact.of_isClosed_subset (s := Set.Icc (fun _ : V => -totalDistances (V := V))
    (fun _ : V => totalDistances (V := V))) isCompact_Icc isClosed_potentialSet
  intro l hl
  constructor <;> intro v
  · exact (abs_le.mp (potential_coordinate_bound hl v)).1
  · exact (abs_le.mp (potential_coordinate_bound hl v)).2
public noncomputable def potentialVertices : Finset (V → ℝ) :=
  polyhedronVertices potentialLinear potentialBound
lemma mem_potentialVertices (l : V → ℝ) :
    l ∈ potentialVertices ↔ l ∈ (potentialSet : Set (V → ℝ)).extremePoints ℝ := by
  rw [potentialVertices, mem_polyhedronVertices, ← potentialSet_eq_halfspacePolyhedron]
lemma potentialVertices_subset (l : V → ℝ) (hl : l ∈ potentialVertices) : l ∈ potentialSet :=
  (mem_potentialVertices l).mp hl |>.1
lemma exists_potential_vertex_maximizer [Nonempty V] (f : (V → ℝ) →L[ℝ] ℝ) :
    ∃ l ∈ potentialVertices, ∀ k ∈ potentialSet, f k ≤ f l := by
  simpa only [mem_potentialVertices] using
    exists_extreme_maximizer isCompact_potentialSet ⟨0, zero_mem_potentialSet⟩ f
public noncomputable def centerPotential (l : V → ℝ) (v : V) : ℝ :=
  l v - (∑ w, l w) / Fintype.card V
lemma centerPotential_mem [Nonempty V] {l : V → ℝ} (hl : LipschitzWith 1 l) :
    centerPotential l ∈ potentialSet := by
  classical
  have hc : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · simp only [centerPotential, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  · intro v w
    have h := hl.dist_le_mul v w
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
    convert h using 1
    unfold centerPotential
    congr 1
    ring
public noncomputable def potentialPairing (k : V → ℝ) : (V → ℝ) →L[ℝ] ℝ :=
  ∑ v : V, (k v) • ContinuousLinearMap.proj v
omit [MetricSpace V] in
lemma potentialPairing_apply (k l : V → ℝ) :
    potentialPairing k l = ∑ v, k v * l v := by
  classical
  simp [potentialPairing]
omit [MetricSpace V] in
lemma pairing_centerPotential (k l : V → ℝ) (hk : ∑ v, k v = 0) :
    potentialPairing k (centerPotential l) = potentialPairing k l := by
  classical
  simp only [potentialPairing_apply, centerPotential, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hk, zero_mul, sub_zero]
lemma lipschitz_potential {l : V → ℝ} (hl : l ∈ potentialSet) : LipschitzWith 1 l := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hl.2 v w
end Potential
variable {Y : Type*} [MetricSpace Y] (S : Finset Y)
lemma exists_global_potential_extension {l : S → ℝ} (hl : l ∈ potentialSet) :
    ∃ f : Y → ℝ, LipschitzWith 1 f ∧ ∀ v : S, f v = l v := by
  classical
  let p : Y → ℝ := fun y => if h : y ∈ S then l ⟨y,h⟩ else 0
  have hp : LipschitzOnWith 1 p (S : Set Y) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro v hv w hw
    change v ∈ S at hv
    change w ∈ S at hw
    simpa only [p, dif_pos hv, dif_pos hw, Real.dist_eq, NNReal.coe_one, one_mul, Subtype.dist_eq]
      using hl.2 ⟨v,hv⟩ ⟨w,hw⟩
  obtain ⟨f, hf, hpf⟩ := hp.extend_real
  refine ⟨f, hf, fun v => ?_⟩
  have h := hpf v.2
  simpa [p, v.2, eq_comm] using h
lemma exists_global_vertex_maximizer (hne : S.Nonempty) (k : S → ℝ)
    (hk : ∑ v, k v = 0) :
    ∃ l ∈ (potentialVertices : Finset (S → ℝ)),
      (∃ f : Y → ℝ, LipschitzWith 1 f ∧ ∀ v : S, f v = l v) ∧
      ∀ f : Y → ℝ, LipschitzWith 1 f →
        (∑ v : S, k v * f v) ≤ ∑ v : S, k v * l v := by
  have : Nonempty S := by
    obtain ⟨v, hv⟩ := hne
    exact ⟨⟨v,hv⟩⟩
  obtain ⟨l, hl, hmax⟩ := exists_potential_vertex_maximizer (potentialPairing k)
  refine ⟨l, hl, exists_global_potential_extension S (potentialVertices_subset l hl), ?_⟩
  intro f hf
  have hsub : LipschitzWith 1 (fun v : S => f v) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq] using hf.dist_le_mul v.val w.val
  have hm := hmax (centerPotential (fun v : S => f v)) (centerPotential_mem hsub)
  rw [pairing_centerPotential k _ hk] at hm
  simpa only [potentialPairing_apply] using hm
public def globalPairingValues (k : S → ℝ) : Set ℝ :=
  {a | ∃ f : Y → ℝ, LipschitzWith 1 f ∧ a = ∑ v : S, k v * f v}
lemma global_dual_eq_finite_vertex_max (hne : S.Nonempty) (k : S → ℝ)
    (hk : ∑ v, k v = 0) :
    sSup (globalPairingValues S k) =
      sSup ((fun l : S → ℝ => ∑ v : S, k v * l v) ''
        ((potentialVertices : Finset (S → ℝ)) : Set (S → ℝ))) := by
  classical
  obtain ⟨l, hl, ⟨f, hf, hfl⟩, hmax⟩ := exists_global_vertex_maximizer S hne k hk
  let m := ∑ v : S, k v * l v
  have hgreat : IsGreatest (globalPairingValues S k) m := by
    constructor
    · refine ⟨f, hf, ?_⟩
      simp only [m, hfl]
    · rintro a ⟨g, hg, rfl⟩
      exact hmax g hg
  have hfinite : IsGreatest
      ((fun l : S → ℝ => ∑ v : S, k v * l v) ''
        ((potentialVertices : Finset (S → ℝ)) : Set (S → ℝ))) m := by
    constructor
    · exact ⟨l, hl, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨g, hg, hgp⟩ := exists_global_potential_extension S
        (potentialVertices_subset p hp)
      simpa only [hgp] using hmax g hg
  exact hgreat.csSup_eq.trans hfinite.csSup_eq.symm
end BassTrace.Sparse
end OAI
end Mod_AffinePotentials

section Mod_NormedVectors
namespace OAI
noncomputable section
namespace BassTrace.Sparse
section
variable {Y : Type*}
private def vectorEmbedding : (Y →₀ ℝ) →ₗ[ℝ] lp (fun _ : Y => ℝ) 2 := by
  classical
  exact Finsupp.linearCombination ℝ (fun y => lp.single 2 y 1)
private lemma vectorEmbedding_apply (v : Y →₀ ℝ) (y : Y) :
    vectorEmbedding v y = v y := by
  classical
  simp only [vectorEmbedding,Finsupp.linearCombination_apply, Finsupp.sum,
    lp.coeFn_sum,lp.coeFn_smul,Finset.sum_apply,Pi.smul_apply,lp.single_apply]
  simp [Pi.single_apply,eq_comm]
private lemma vectorEmbedding_injective :
    Function.Injective (vectorEmbedding (Y := Y)) := by
  intro v w h
  ext y
  simpa only [vectorEmbedding_apply] using congrArg (fun f : lp (fun _ : Y => ℝ) 2 => f y) h
scoped instance realFinsuppNormedAddCommGroup : NormedAddCommGroup (Y →₀ ℝ) :=
  NormedAddCommGroup.induced _ _ vectorEmbedding vectorEmbedding_injective
scoped instance realFinsuppNormedSpace : NormedSpace ℝ (Y →₀ ℝ) :=
  NormedSpace.induced ℝ _ _ vectorEmbedding
open scoped BassTrace.Sparse
lemma coordinate_norm_le (v : Y →₀ ℝ) (y : Y) : ‖v y‖ ≤ ‖v‖ := by
  change ‖v y‖ ≤ ‖vectorEmbedding v‖
  rw [← vectorEmbedding_apply v y]
  exact lp.norm_apply_le_norm (by norm_num) _ _
public def coordinateCLM (y : Y) : (Y →₀ ℝ) →L[ℝ] ℝ :=
  (Finsupp.lapply y).mkContinuous 1 (fun v => by simpa using coordinate_norm_le v y)
@[simp] lemma coordinateCLM_apply (y : Y) (v : Y →₀ ℝ) : coordinateCLM y v = v y := rfl
public def finitePairingCLM (S : Finset Y) (a : Y → ℝ) : (Y →₀ ℝ) →L[ℝ] ℝ :=
  ∑ y ∈ S, a y • coordinateCLM (y : Y)
@[simp] lemma finitePairingCLM_apply (S : Finset Y) (a : Y → ℝ) (v : Y →₀ ℝ) :
    finitePairingCLM S a v = ∑ y ∈ S, a y * v y := by
  simp [finitePairingCLM]
lemma finitePairingCLM_vanish (S : Finset Y) (a : Y → ℝ) (v : Y →₀ ℝ)
    (hv : Disjoint S v.support) : finitePairingCLM S a v = 0 := by
  classical
  rw [finitePairingCLM_apply]
  apply Finset.sum_eq_zero
  intro y hy
  have hnot : y ∉ v.support := fun h => Finset.disjoint_left.mp hv hy h
  rw [Finsupp.notMem_support_iff.mp hnot,mul_zero]
end
open Set Finset MeasureTheory
open scoped BassTrace.Sparse ENNReal Classical
variable {Y Z : Type*} [DecidableEq Y] [DecidableEq Z]
public def finsuppRelabelIsometry (e : Y ≃ Z) : (Y →₀ ℝ) ≃ₗᵢ[ℝ] (Z →₀ ℝ) where
  __ := Finsupp.domLCongr (R := ℝ) e
  norm_map' v := by
    change ‖vectorEmbedding (Finsupp.domLCongr (R := ℝ) e v)‖ = ‖vectorEmbedding v‖
    rw [lp.norm_eq_tsum_rpow (by norm_num),lp.norm_eq_tsum_rpow (by norm_num)]
    simp only [vectorEmbedding_apply]
    congr 1
    change (∑' z,‖v (e.symm z)‖ ^ (2 : ℝ)) = ∑' y,‖v y‖ ^ (2 : ℝ)
    exact e.symm.tsum_eq (fun y : Y => ‖v y‖ ^ (2 : ℝ))
end BassTrace.Sparse
end
end OAI
end Mod_NormedVectors

section Mod_ProbabilityGeometry
namespace OAI
noncomputable section
namespace BassTrace.Sparse
section
open Finset
open scoped BassTrace.Sparse
variable {Y : Type*} [MetricSpace Y]
namespace FinProbability
omit [MetricSpace Y] in
lemma expectation_on_finset (p : FinProbability Y) (S : Finset Y)
    (hp : p.coeff.support ⊆ S) (f : Y → ℝ) :
    p.expectation f = ∑ y : S, p.coeff y * f y := by
  rw [expectation,p.coeff.sum_of_support_subset hp _ (by intros; simp)]
  exact Finset.sum_subtype S (fun _ => Iff.rfl) _
omit [MetricSpace Y] in
lemma total_on_finset (p : FinProbability Y) (S : Finset Y)
    (hp : p.coeff.support ⊆ S) : ∑ y : S, p.coeff y = 1 := by
  simpa only [mul_one] using (p.expectation_on_finset S hp (fun _ => 1)).symm.trans
    (p.expectation_const 1)
omit [MetricSpace Y] in
lemma gap_on_finset (c p : FinProbability Y) (S : Finset Y)
    (hc : c.coeff.support ⊆ S) (hp : p.coeff.support ⊆ S) (f : Y → ℝ) :
    c.gap p f = ∑ y : S, (c.coeff y-p.coeff y)*f y := by
  rw [gap,c.expectation_on_finset S hc,p.expectation_on_finset S hp]
  simp only [sub_mul,Finset.sum_sub_distrib]
end FinProbability
public def centerBranchValue (S : Finset Y) (c : FinProbability Y) (l : S → ℝ) : ℝ :=
  ∑ y : S, c.coeff y * l y
public def ballBranch (S : Finset Y) (c : FinProbability Y) (n : ℕ) (l : S → ℝ) :
    (Y →₀ ℝ) →L[ℝ] ℝ :=
  ∑ y : S, ((centerBranchValue S c l - l y) / Real.sqrt n) • coordinateCLM (y : Y)
omit [MetricSpace Y] in
lemma ballBranch_apply (S : Finset Y) (c : FinProbability Y) (n : ℕ)
    (l : S → ℝ) (p : Y →₀ ℝ) :
    ballBranch S c n l p = ∑ y : S,
      ((centerBranchValue S c l-l y)/Real.sqrt n) * p y := by
  simp only [ballBranch,_root_.sum_apply,smul_apply,
    coordinateCLM_apply,smul_eq_mul]
omit [MetricSpace Y] in
lemma ballBranch_eq_pairing (S : Finset Y) (c p : FinProbability Y)
    (hp : p.coeff.support ⊆ S) (n : ℕ) (l : S → ℝ) :
    ballBranch S c n l p.coeff =
      (∑ y : S, (c.coeff y-p.coeff y)*l y) / Real.sqrt n := by
  rw [ballBranch_apply]
  simp_rw [div_mul_eq_mul_div,← Finset.sum_div,sub_mul]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,p.total_on_finset S hp,mul_one]
  simp only [centerBranchValue,Finset.sum_sub_distrib]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  exact mul_comm _ _
omit [MetricSpace Y] in
lemma ballBranch_vanish (S : Finset Y) (c : FinProbability Y) (n : ℕ)
    (l : S → ℝ) (p : Y →₀ ℝ) (hp : Disjoint S p.support) :
    ballBranch S c n l p = 0 := by
  classical
  rw [ballBranch_apply]
  apply Finset.sum_eq_zero
  intro y _
  have hy : y.val ∉ p.support := fun hy => Finset.disjoint_left.mp hp y.property hy
  rw [Finsupp.notMem_support_iff.mp hy,mul_zero]
theorem exists_ballBranch_maximizer (S : Finset Y) (c p : FinProbability Y)
    (hc : c.coeff.support ⊆ S) (hp : p.coeff.support ⊆ S) (n : ℕ) :
    ∃ l ∈ (potentialVertices : Finset (S → ℝ)),
      FinProbability.rho n c p = ballBranch S c n l p.coeff ∧
      ∀ l' ∈ (potentialVertices : Finset (S → ℝ)),
        ballBranch S c n l' p.coeff ≤ FinProbability.rho n c p := by
  classical
  have hS : S.Nonempty := c.coeff_support_nonempty.mono hc
  let k : S → ℝ := fun y => c.coeff y-p.coeff y
  have hk : ∑ y, k y = 0 := by
    simp only [k,Finset.sum_sub_distrib,c.total_on_finset S hc,p.total_on_finset S hp,
      sub_self]
  obtain ⟨l,hl,⟨f,hf,hfl⟩,hmax⟩ := exists_global_vertex_maximizer S hS k hk
  have heq : c.transport p = ∑ y : S, k y*l y := by
    apply le_antisymm
    · apply FinProbability.transport_le
      intro g hg
      rw [c.gap_on_finset p S hc hp]
      exact hmax g hg
    · have hh := c.gap_le_transport p f hf
      rw [c.gap_on_finset p S hc hp] at hh
      simpa only [k,hfl] using hh
  refine ⟨l,hl,?_,?_⟩
  · rw [FinProbability.rho,heq,ballBranch_eq_pairing S c p hp]
  · intro l' hl'
    obtain ⟨g,hg,hgl⟩ := exists_global_potential_extension S (potentialVertices_subset l' hl')
    rw [ballBranch_eq_pairing S c p hp,FinProbability.rho]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have hh := c.gap_le_transport p g hg
    rw [c.gap_on_finset p S hc hp] at hh
    simpa only [hgl] using hh
lemma rho_le_iff_ballBranches (S : Finset Y) (c p : FinProbability Y)
    (hc : c.coeff.support ⊆ S) (hp : p.coeff.support ⊆ S) (n : ℕ) (t : ℝ) :
    FinProbability.rho n c p ≤ t ↔
      ∀ l ∈ (potentialVertices : Finset (S → ℝ)), ballBranch S c n l p.coeff ≤ t := by
  obtain ⟨l,hl,heq,hmax⟩ := exists_ballBranch_maximizer S c p hc hp n
  exact ⟨fun h l' hl' => (hmax l' hl').trans h,fun h => heq ▸ h l hl⟩
lemma rho_eq_iff_ballBranches (S : Finset Y) (c p : FinProbability Y)
    (hc : c.coeff.support ⊆ S) (hp : p.coeff.support ⊆ S) (n : ℕ) (t : ℝ) :
    FinProbability.rho n c p = t ↔
      (∀ l ∈ (potentialVertices : Finset (S → ℝ)), ballBranch S c n l p.coeff ≤ t) ∧
      ∃ l ∈ (potentialVertices : Finset (S → ℝ)), ballBranch S c n l p.coeff = t := by
  obtain ⟨l,hl,heq,hmax⟩ := exists_ballBranch_maximizer S c p hc hp n
  constructor
  · intro h
    exact ⟨fun l' hl' => h ▸ hmax l' hl',l,hl,heq.symm.trans h⟩
  · rintro ⟨hle,l',hl',hlt⟩
    exact le_antisymm (heq ▸ hle l hl) (hlt ▸ hmax l' hl')
end
open Set Finset
open scoped BassTrace.Sparse
section
variable {Y : Type*}
public def coefficientSum : (Y →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun _ : Y => (1 : ℝ))
@[simp] lemma coefficientSum_apply (v : Y →₀ ℝ) :
    coefficientSum v = v.sum (fun _ r => r) := by
  simp [coefficientSum,Finsupp.linearCombination_apply]
@[simp] lemma coefficientSum_single (y : Y) (r : ℝ) :
    coefficientSum (Finsupp.single y r) = r := by simp
public def probabilitySet (s : Finset Y) : Set (Y →₀ ℝ) :=
  {v | (∀ y, 0 ≤ v y) ∧ coefficientSum v = 1 ∧ v.support ⊆ s}
lemma convex_probabilitySet (s : Finset Y) : Convex ℝ (probabilitySet s) := by
  intro v hv w hw a b ha hb hab
  refine ⟨?_,?_,?_⟩
  · intro y
    change 0 ≤ a * v y + b * w y
    exact add_nonneg (mul_nonneg ha (hv.1 y)) (mul_nonneg hb (hw.1 y))
  · change coefficientSum (a • v + b • w) = 1
    rw [map_add,map_smul,map_smul,hv.2.1,hw.2.1]
    simpa using hab
  · intro y hy
    by_contra h
    have hv0 : v y = 0 := Finsupp.notMem_support_iff.mp (fun hy => h (hv.2.2 hy))
    have hw0 : w y = 0 := Finsupp.notMem_support_iff.mp (fun hy => h (hw.2.2 hy))
    exact (Finsupp.mem_support_iff.mp hy) (by simp [Finsupp.add_apply,Finsupp.smul_apply,hv0,hw0])
lemma single_mem_probabilitySet (s : Finset Y) {y : Y} (hy : y ∈ s) :
    Finsupp.single y (1 : ℝ) ∈ probabilitySet s := by
  classical
  refine ⟨?_, by simp, ?_⟩
  · intro z
    simp only [Finsupp.single_apply]
    split_ifs <;> norm_num
  · simpa using Finset.singleton_subset_iff.mpr hy
lemma sum_single_of_support_subset (s : Finset Y) (v : Y →₀ ℝ)
    (hv : v.support ⊆ s) :
    ∑ y ∈ s, v y • Finsupp.single y (1 : ℝ) = v := by
  classical
  ext z
  simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,Finsupp.single_apply]
  by_cases hz : z ∈ s
  · simp [hz,eq_comm]
  · have hvz := Finsupp.notMem_support_iff.mp (fun h => hz (hv h))
    simp [hz,hvz,eq_comm]
lemma sum_coeff_of_support_subset (s : Finset Y) (v : Y →₀ ℝ)
    (hv : v.support ⊆ s) : ∑ y ∈ s, v y = coefficientSum v := by
  rw [coefficientSum_apply,Finsupp.sum]
  exact (Finset.sum_subset hv (fun y _ hy => Finsupp.notMem_support_iff.mp hy)).symm
lemma convexHull_single_eq_probabilitySet (s : Finset Y) :
    convexHull ℝ ((fun y : Y => Finsupp.single y (1 : ℝ)) '' (s : Set Y)) =
      probabilitySet s := by
  apply Set.Subset.antisymm
  · apply convexHull_min
    · rintro _ ⟨y,hy,rfl⟩
      exact single_mem_probabilitySet s hy
    · exact convex_probabilitySet s
  · intro v hv
    rw [← sum_single_of_support_subset s v hv.2.2]
    apply (convex_convexHull ℝ _).sum_mem
    · exact fun y _ => hv.1 y
    · exact (sum_coeff_of_support_subset s v hv.2.2).trans hv.2.1
    · intro y hy
      exact subset_convexHull ℝ _ ⟨y,hy,rfl⟩
lemma FinProbability.mem_geometric_simplex (p : FinProbability Y) (s : Finset Y) :
    p.coeff ∈ convexHull ℝ
        ((fun y : Y => Finsupp.single y (1 : ℝ)) '' (s : Set Y)) ↔
      p.coeff.support ⊆ s := by
  rw [convexHull_single_eq_probabilitySet]
  exact ⟨fun h => h.2.2,fun h => ⟨p.nonneg,by simpa using p.total,h⟩⟩
lemma probabilitySet_eq (s : Finset Y) :
    probabilitySet s = {v | ∃ p : FinProbability Y, p.coeff = v ∧ p.coeff.support ⊆ s} := by
  ext v
  constructor
  · intro h
    exact ⟨⟨v,h.1,by simpa using h.2.1⟩,rfl,h.2.2⟩
  · rintro ⟨p,rfl,hp⟩
    exact ⟨p.nonneg,by simpa using p.total,hp⟩
lemma geometric_simplex_compact (s : Finset Y) :
    IsCompact (probabilitySet s) := by
  rw [← convexHull_single_eq_probabilitySet]
  exact (s.finite_toSet.image _).isCompact_convexHull ℝ
end
section
variable {Y : Type*} [DecidableEq Y]
lemma onFinsupp_faces (K : PreAbstractSimplicialComplex Y) :
    (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces =
      (fun s : Finset Y => s.image (fun y => Finsupp.single y (1 : ℝ))) '' K.faces := rfl
lemma onFinsupp_space (K : PreAbstractSimplicialComplex Y) :
    (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space =
      {v | ∃ p : FinProbability Y, p.coeff = v ∧ p.coeff.support ∈ K.faces} := by
  ext v
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s,hs,hv⟩
    rw [onFinsupp_faces] at hs
    obtain ⟨t,ht,rfl⟩ := hs
    rw [Finset.coe_image,convexHull_single_eq_probabilitySet,probabilitySet_eq] at hv
    obtain ⟨p,hp,hpt⟩ := hv
    exact ⟨p,hp,(K.isRelLowerSet_faces ht).2 hpt p.coeff_support_nonempty⟩
  · rintro ⟨p,rfl,hp⟩
    refine ⟨p.coeff.support.image (fun y => Finsupp.single y (1 : ℝ)),?_,?_⟩
    · exact ⟨p.coeff.support,hp,rfl⟩
    · rw [Finset.coe_image,p.mem_geometric_simplex]
end
variable {Y : Type*} [MetricSpace Y]
public def FinProbability.rhoMetric (n : ℕ) (hn : 0 < n)
    (hd : ∀ y z : Y, y ≠ z → 1 ≤ dist y z) : MetricSpace (FinProbability Y) where
  dist := FinProbability.rho n
  dist_self p := by simp [FinProbability.rho,FinProbability.transport_self]
  dist_comm := FinProbability.rho_comm n
  dist_triangle := FinProbability.rho_triangle n
  eq_of_dist_eq_zero := by
    intro p q hpq
    apply (FinProbability.transport_eq_zero_iff p q hd).mp
    rw [← FinProbability.sqrt_mul_rho hn,hpq,mul_zero]
public def simplexProbability (S : Finset Y) (v : probabilitySet S) : FinProbability Y :=
  ⟨v.val,v.property.1,by simpa using v.property.2.1⟩
omit [MetricSpace Y] in
lemma simplexProbability_support (S : Finset Y) (v : probabilitySet S) :
    (simplexProbability S v).coeff.support ⊆ S := v.property.2.2
lemma potentialVertices_nonempty (S : Finset Y) (hS : S.Nonempty) :
    (potentialVertices : Finset (S → ℝ)).Nonempty := by
  let : Nonempty S := hS.to_subtype
  obtain ⟨l,hl,_⟩ := exists_potential_vertex_maximizer (V := S) (0 : (S → ℝ) →L[ℝ] ℝ)
  exact ⟨l,hl⟩
lemma rho_eq_vertex_sup (S : Finset Y) (hS : S.Nonempty) (n : ℕ)
    (p q : FinProbability Y) (hp : p.coeff.support ⊆ S) (hq : q.coeff.support ⊆ S) :
    FinProbability.rho n p q =
      (potentialVertices : Finset (S → ℝ)).sup' (potentialVertices_nonempty S hS)
        (fun l => (∑ y : S, (p.coeff y-q.coeff y)*l y)/Real.sqrt n) := by
  obtain ⟨l,hl,heq,hmax⟩ := exists_ballBranch_maximizer S p q hp hq n
  apply le_antisymm
  · rw [heq,ballBranch_eq_pairing S p q hq]
    exact Finset.le_sup' (fun l => (∑ y : S, (p.coeff y-q.coeff y)*l y)/Real.sqrt n) hl
  · apply (Finset.sup'_le_iff _ _).mpr
    intro l' hl'
    rw [← ballBranch_eq_pairing S p q hq]
    exact hmax l' hl'
lemma continuous_simplexProbability (S : Finset Y) (n : ℕ) (hn : 0 < n)
    (hd : ∀ y z : Y, y ≠ z → 1 ≤ dist y z) :
    let := FinProbability.rhoMetric n hn hd
    Continuous (simplexProbability S) := by
  let := FinProbability.rhoMetric n hn hd
  by_cases hS : S.Nonempty
  · rw [continuous_iff_continuous_dist]
    have heq : (fun p : probabilitySet S × probabilitySet S =>
        dist (simplexProbability S p.1) (simplexProbability S p.2)) =
        fun p => (potentialVertices : Finset (S → ℝ)).sup' (potentialVertices_nonempty S hS)
          (fun l => (∑ y : S, (p.1.val y-p.2.val y)*l y)/Real.sqrt n) := by
      funext p
      exact rho_eq_vertex_sup S hS n _ _ p.1.property.2.2 p.2.property.2.2
    rw [heq]
    apply Continuous.finset_sup'_apply
    intro l _
    apply Continuous.div_const
    apply continuous_finsetSum
    intro y _
    apply Continuous.mul_const
    apply Continuous.sub
    · exact (coordinateCLM (y : Y)).continuous.comp (continuous_subtype_val.comp continuous_fst)
    · exact (coordinateCLM (y : Y)).continuous.comp (continuous_subtype_val.comp continuous_snd)
  · have : IsEmpty (probabilitySet S) := ⟨fun v => hS
        ((simplexProbability S v).coeff_support_nonempty.mono v.property.2.2)⟩
    exact continuous_iff_continuousAt.mpr (fun v => isEmptyElim v)
lemma isCompact_probability_simplex (S : Finset Y) (n : ℕ) (hn : 0 < n)
    (hd : ∀ y z : Y, y ≠ z → 1 ≤ dist y z) :
    let := FinProbability.rhoMetric n hn hd
    IsCompact {p : FinProbability Y | p.coeff.support ⊆ S} := by
  let := FinProbability.rhoMetric n hn hd
  let : CompactSpace (probabilitySet S) := isCompact_iff_compactSpace.mp (geometric_simplex_compact S)
  have heq : {p : FinProbability Y | p.coeff.support ⊆ S} =
      Set.range (simplexProbability S) := by
    ext p
    constructor
    · intro hp
      exact ⟨⟨p.coeff,p.nonneg,by simpa using p.total,hp⟩,rfl⟩
    · rintro ⟨v,rfl⟩
      exact v.property.2.2
  rw [heq]
  exact isCompact_range (continuous_simplexProbability S n hn hd)
end BassTrace.Sparse
end
end OAI
end Mod_ProbabilityGeometry

section Mod_GraphRealization
namespace OAI
noncomputable section
namespace BassTrace
namespace Sparse.GraphGeometry
section
open scoped BigOperators
open FinProbability
variable {Y : Type*} (Γ : SimpleGraph Y)
public def graphMetric (hΓ : Γ.Connected) : MetricSpace Y where
  dist a b := (Γ.dist a b : ℝ)
  dist_self a := by simp
  dist_comm a b := by rw [Γ.dist_comm]
  dist_triangle a b c := by
    exact_mod_cast (hΓ.preconnected a b).dist_triangle_left c
  eq_of_dist_eq_zero {a b} hab := by
    exact (hΓ.preconnected a b).dist_eq_zero_iff.mp (by exact_mod_cast hab)
lemma graphMetric_discrete (hΓ : Γ.Connected) (a b : Y) (hab : a ≠ b) :
    (1 : ℝ) ≤ (Γ.dist a b : ℝ) := by
  have hd : Γ.dist a b ≠ 0 := by
    intro he
    exact hab ((hΓ.preconnected a b).dist_eq_zero_iff.mp he)
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
variable [DecidableEq Y] [Γ.LocallyFinite]
public def neighborhood : ℕ → Y → Finset Y
  | 0, a => {a}
  | k+1, a => insert a ((Γ.neighborFinset a).biUnion (neighborhood k))
lemma walk_end_mem_neighborhood {a b : Y} (p : Γ.Walk a b) (k : ℕ)
    (hp : p.length ≤ k) : b ∈ neighborhood Γ k a := by
  induction k generalizing a b with
  | zero =>
    have he : a=b := p.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hp)
    simp [neighborhood,he]
  | succ k ih =>
    cases p with
    | nil => simp [neighborhood]
    | @cons a w b haw p =>
      apply Finset.mem_insert_of_mem
      apply Finset.mem_biUnion.mpr
      exact ⟨w,(Γ.mem_neighborFinset a w).mpr haw,ih p (by simpa using hp)⟩
lemma dist_le_mem_neighborhood (hΓ : Γ.Connected) {a b : Y} {k : ℕ}
    (hab : Γ.dist a b ≤ k) : b ∈ neighborhood Γ k a := by
  obtain ⟨p,_,hp⟩ := hΓ.exists_path_of_dist a b
  exact walk_end_mem_neighborhood Γ p k (hp ▸ hab)
omit [DecidableEq Y] [Γ.LocallyFinite] in
lemma connected_set_diameter (σ : Finset Y) {n : ℕ} (hcard : σ.card=n+1)
    (hc : (Γ.induce (σ : Set Y)).Connected) {a b : Y} (ha : a∈σ) (hb : b∈σ) :
    Γ.dist a b ≤ n := by
  obtain ⟨p,hp,_⟩ := hc.exists_path_of_dist ⟨a,ha⟩ ⟨b,hb⟩
  have hl := hp.length_lt
  have hl' : p.length < n+1 := by
    calc p.length < _ := hl
         _ = σ.card := Fintype.card_of_subtype σ (fun _ => Iff.rfl)
         _ = n+1 := hcard
  have hdist := SimpleGraph.dist_le (p.map (SimpleGraph.Embedding.induce (G := Γ) (σ : Set Y)).toHom)
  rw [SimpleGraph.Walk.length_map] at hdist
  exact hdist.trans (Nat.le_of_lt_succ hl')
lemma meeting_simplex_vertices (hΓ : Γ.Connected) {n : ℕ} (hn : 0<n)
    (c p : FinProbability Y) (σ : Finset Y) (hcard : σ.card=n+1)
    (hc : (Γ.induce (σ : Set Y)).Connected) (hp : p.coeff.support ⊆ σ)
    (s : ℝ) (hs : 0 ≤ s)
    (hball : @rho Y (graphMetric Γ hΓ).toPseudoMetricSpace n c p ≤ s) :
    σ ⊆ c.coeff.support.biUnion
      (neighborhood Γ (⌊s * Real.sqrt (n : ℝ)⌋₊+n)) := by
  let : MetricSpace Y := graphMetric Γ hΓ
  obtain ⟨a,ha,v,hv,hav⟩ := support_distance_rho hn c p
  have hle : (Γ.dist a v : ℝ) ≤ s * Real.sqrt (n : ℝ) := by
    change (Γ.dist a v : ℝ) ≤ Real.sqrt (n : ℝ) * rho n c p at hav
    calc _ ≤ Real.sqrt (n : ℝ) * rho n c p := hav
         _ ≤ Real.sqrt (n : ℝ) * s := mul_le_mul_of_nonneg_left hball (Real.sqrt_nonneg _)
         _ = _ := mul_comm _ _
  have hnat : Γ.dist a v ≤ ⌊s * Real.sqrt (n : ℝ)⌋₊ :=
    (Nat.le_floor_iff (mul_nonneg hs (Real.sqrt_nonneg _))).mpr hle
  intro w hw
  apply Finset.mem_biUnion.mpr
  refine ⟨a,ha,dist_le_mem_neighborhood Γ hΓ ?_⟩
  exact (hΓ.preconnected a v).dist_triangle_left w |>.trans
    (Nat.add_le_add hnat (connected_set_diameter Γ σ hcard hc (hp hv) hw))
theorem finitely_many_meeting_top_simplices (hΓ : Γ.Connected) {n : ℕ} (hn : 0<n)
    (tops : Set (Finset Y))
    (htop : ∀ σ∈tops, σ.card=n+1 ∧ (Γ.induce (σ : Set Y)).Connected)
    (c : FinProbability Y) (s : ℝ) (hs : 0 ≤ s) :
    {σ | σ∈tops ∧ ∃ p : FinProbability Y, p.coeff.support ⊆ σ ∧
      @rho Y (graphMetric Γ hΓ).toPseudoMetricSpace n c p ≤ s}.Finite := by
  let W := c.coeff.support.biUnion (neighborhood Γ (⌊s * Real.sqrt (n : ℝ)⌋₊+n))
  apply W.powerset.finite_toSet.subset
  rintro σ ⟨hσ,p,hp,hball⟩
  exact Finset.mem_powerset.mpr
    (meeting_simplex_vertices Γ hΓ hn c p σ (htop σ hσ).1 (htop σ hσ).2 hp s hs hball)
end
open Set Finset
variable {Y : Type*} [DecidableEq Y] (Γ : SimpleGraph Y) [Γ.LocallyFinite]
public def realization (tops : Set (Finset Y)) : Set (FinProbability Y) :=
  {p | ∃ σ ∈ tops, p.coeff.support ⊆ σ}
lemma locallyFinite_top_simplices (hΓ : Γ.Connected) {n : ℕ} (hn : 0 < n)
    (tops : Set (Finset Y))
    (htop : ∀ σ ∈ tops, σ.card = n+1 ∧ (Γ.induce (σ : Set Y)).Connected) :
    letI := graphMetric Γ hΓ
    letI := FinProbability.rhoMetric n hn (graphMetric_discrete Γ hΓ)
    LocallyFinite (fun σ : tops => {p : FinProbability Y | p.coeff.support ⊆ σ.val}) := by
  let := graphMetric Γ hΓ
  let := FinProbability.rhoMetric n hn (graphMetric_discrete Γ hΓ)
  intro c
  refine ⟨Metric.ball c 1,Metric.ball_mem_nhds c zero_lt_one,?_⟩
  have hfin := finitely_many_meeting_top_simplices Γ hΓ hn tops htop c 1 zero_le_one
  apply (Set.Finite.preimage (f := fun σ : tops => σ.val) Subtype.val_injective.injOn hfin).subset
  intro σ hσ
  obtain ⟨p,hp,hpc⟩ := hσ
  refine ⟨σ.property,p,hp,?_⟩
  have hd : dist p c < 1 := hpc
  have heq : FinProbability.rho n c p = dist p c := FinProbability.rho_comm n c p
  exact heq ▸ hd.le
lemma isClosed_realization (hΓ : Γ.Connected) {n : ℕ} (hn : 0 < n)
    (tops : Set (Finset Y))
    (htop : ∀ σ ∈ tops, σ.card = n+1 ∧ (Γ.induce (σ : Set Y)).Connected) :
    letI := graphMetric Γ hΓ
    letI := FinProbability.rhoMetric n hn (graphMetric_discrete Γ hΓ)
    IsClosed (realization tops) := by
  let := graphMetric Γ hΓ
  let := FinProbability.rhoMetric n hn (graphMetric_discrete Γ hΓ)
  have heq : realization tops = ⋃ σ : tops, {p : FinProbability Y | p.coeff.support ⊆ σ.val} := by
    ext p
    simp [realization]
  rw [heq]
  apply (locallyFinite_top_simplices Γ hΓ hn tops htop).isClosed_iUnion
  intro σ
  exact (isCompact_probability_simplex σ.val n hn (graphMetric_discrete Γ hΓ)).isClosed
lemma isCompact_realized_closedBall (hΓ : Γ.Connected) {n : ℕ} (hn : 0 < n)
    (tops : Set (Finset Y))
    (htop : ∀ σ ∈ tops, σ.card = n+1 ∧ (Γ.induce (σ : Set Y)).Connected)
    (c : FinProbability Y) (s : ℝ) (hs : 0 ≤ s) :
    letI := graphMetric Γ hΓ
    letI := FinProbability.rhoMetric n hn (graphMetric_discrete Γ hΓ)
    IsCompact (realization tops ∩ Metric.closedBall c s) := by
  let := graphMetric Γ hΓ
  let := FinProbability.rhoMetric n hn (graphMetric_discrete Γ hΓ)
  let meeting := {σ | σ ∈ tops ∧ ∃ p : FinProbability Y, p.coeff.support ⊆ σ ∧
      FinProbability.rho n c p ≤ s}
  have hmfin : meeting.Finite := finitely_many_meeting_top_simplices Γ hΓ hn tops htop c s hs
  have hcompact : IsCompact (⋃ σ ∈ meeting, {p : FinProbability Y | p.coeff.support ⊆ σ}) := by
    exact hmfin.isCompact_biUnion fun σ _ =>
      isCompact_probability_simplex σ n hn (graphMetric_discrete Γ hΓ)
  apply hcompact.of_isClosed_subset
  · exact (isClosed_realization Γ hΓ hn tops htop).inter Metric.isClosed_closedBall
  · rintro p ⟨⟨σ,hσ,hp⟩,hpc⟩
    apply Set.mem_iUnion₂.mpr
    refine ⟨σ,⟨hσ,p,hp,?_⟩,hp⟩
    have hd : dist p c ≤ s := hpc
    simpa only [show dist p c = FinProbability.rho n p c from rfl,
      FinProbability.rho_comm n p c] using hd
end Sparse.GraphGeometry
namespace Sparse
open Set Finset
open scoped BassTrace.Sparse
variable {Y : Type*} [MetricSpace Y]
public def simplexEquiv (S : Finset Y) : probabilitySet S ≃
    {p : FinProbability Y | p.coeff.support ⊆ S} where
  toFun v := ⟨simplexProbability S v,v.property.2.2⟩
  invFun p := ⟨p.val.coeff,p.val.nonneg,by simpa using p.val.total,p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
public def simplexHomeomorph (S : Finset Y) (n : ℕ) (hn : 0 < n)
    (hd : ∀ y z : Y, y ≠ z → 1 ≤ dist y z) :
    let := FinProbability.rhoMetric n hn hd
    probabilitySet S ≃ₜ {p : FinProbability Y | p.coeff.support ⊆ S} := by
  let := FinProbability.rhoMetric n hn hd
  let : CompactSpace (probabilitySet S) :=
    isCompact_iff_compactSpace.mp (geometric_simplex_compact S)
  have hc : Continuous (simplexEquiv S) :=
    (continuous_simplexProbability S n hn hd).subtype_mk _
  exact (simplexEquiv S).toHomeomorphOfContinuousClosed hc hc.isClosedMap
lemma continuousOn_coeff_simplex (S : Finset Y) (n : ℕ) (hn : 0 < n)
    (hd : ∀ y z : Y, y ≠ z → 1 ≤ dist y z) :
    let := FinProbability.rhoMetric n hn hd
    ContinuousOn FinProbability.coeff {p : FinProbability Y | p.coeff.support ⊆ S} := by
  let := FinProbability.rhoMetric n hn hd
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact continuous_subtype_val.comp (simplexHomeomorph S n hn hd).symm.continuous
end Sparse
namespace Sparse.GraphGeometry
open Set Finset
open scoped BassTrace.Sparse Topology
variable {Y : Type*} [DecidableEq Y] (Γ : SimpleGraph Y) [Γ.LocallyFinite]
lemma finitely_many_top_simplices_at (hΓ : Γ.Connected) {n : ℕ}
    (tops : Set (Finset Y))
    (htop : ∀ σ ∈ tops, σ.card = n+1 ∧ (Γ.induce (σ : Set Y)).Connected) (v : Y) :
    {σ | σ ∈ tops ∧ v ∈ σ}.Finite := by
  apply (neighborhood Γ n v).powerset.finite_toSet.subset
  intro σ hσ
  apply Finset.mem_powerset.mpr
  intro w hw
  exact dist_le_mem_neighborhood Γ hΓ
    (connected_set_diameter Γ σ (htop σ hσ.1).1 (htop σ hσ.1).2 hσ.2 hw)
lemma continuousOn_coeff_realization (hΓ : Γ.Connected) {n : ℕ} (hn : 0 < n)
    (tops : Set (Finset Y))
    (htop : ∀ σ ∈ tops, σ.card = n+1 ∧ (Γ.induce (σ : Set Y)).Connected) :
    letI := graphMetric Γ hΓ
    letI := FinProbability.rhoMetric n hn (graphMetric_discrete Γ hΓ)
    ContinuousOn FinProbability.coeff (realization tops) := by
  let := graphMetric Γ hΓ
  let := FinProbability.rhoMetric n hn (graphMetric_discrete Γ hΓ)
  have hc := (locallyFinite_top_simplices Γ hΓ hn tops htop).continuousOn_iUnion
    (fun σ => (isCompact_probability_simplex σ.val n hn (graphMetric_discrete Γ hΓ)).isClosed)
    (fun σ => continuousOn_coeff_simplex σ.val n hn (graphMetric_discrete Γ hΓ))
  convert hc using 1
  ext p
  simp [realization]
public def affineRealization (tops : Set (Finset Y)) : Set (Y →₀ ℝ) :=
  ⋃ σ ∈ tops, probabilitySet σ
public def affineProbability (tops : Set (Finset Y)) (v : affineRealization tops) : FinProbability Y where
  coeff := v.val
  nonneg := by
    obtain ⟨σ,_,hσ⟩ := Set.mem_iUnion₂.mp v.property
    exact hσ.1
  total := by
    obtain ⟨σ,_,hσ⟩ := Set.mem_iUnion₂.mp v.property
    simpa using hσ.2.1
omit [DecidableEq Y] in
@[simp] lemma affineProbability_coeff (tops : Set (Finset Y)) (v : affineRealization tops) :
    (affineProbability tops v).coeff = v.val := rfl
omit [DecidableEq Y] in
lemma affineProbability_mem (tops : Set (Finset Y)) (v : affineRealization tops) :
    affineProbability tops v ∈ realization tops := by
  obtain ⟨σ,hσ,hv⟩ := Set.mem_iUnion₂.mp v.property
  exact ⟨σ,hσ,hv.2.2⟩
lemma locallyFinite_affine_top_simplices (hΓ : Γ.Connected) {n : ℕ}
    (tops : Set (Finset Y))
    (htop : ∀ σ ∈ tops, σ.card = n+1 ∧ (Γ.induce (σ : Set Y)).Connected) :
    LocallyFinite (fun σ : tops => {v : affineRealization tops | v.val ∈ probabilitySet σ.val}) := by
  intro p
  let q := affineProbability tops p
  obtain ⟨y,hy⟩ := q.coeff_support_nonempty
  have hpos : 0 < q.coeff y := lt_of_le_of_ne (q.nonneg y) (Finsupp.mem_support_iff.mp hy).symm
  let U : Set (affineRealization tops) := {v | 0 < v.val y}
  have hU : IsOpen U := isOpen_lt continuous_const
    ((coordinateCLM y).continuous.comp continuous_subtype_val)
  refine ⟨U,hU.mem_nhds hpos,?_⟩
  have hfin := finitely_many_top_simplices_at Γ hΓ tops htop y
  apply (hfin.preimage Subtype.val_injective.injOn).subset
  intro σ hσ
  obtain ⟨v,hv,hvU⟩ := hσ
  refine ⟨σ.property,hv.2.2 ?_⟩
  exact Finsupp.mem_support_iff.mpr (ne_of_gt hvU)
lemma continuous_affineProbability (hΓ : Γ.Connected) {n : ℕ} (hn : 0 < n)
    (tops : Set (Finset Y))
    (htop : ∀ σ ∈ tops, σ.card = n+1 ∧ (Γ.induce (σ : Set Y)).Connected) :
    letI := graphMetric Γ hΓ
    letI := FinProbability.rhoMetric n hn (graphMetric_discrete Γ hΓ)
    Continuous (affineProbability tops) := by
  let := graphMetric Γ hΓ
  let := FinProbability.rhoMetric n hn (graphMetric_discrete Γ hΓ)
  apply (locallyFinite_affine_top_simplices Γ hΓ tops htop).continuous
  · ext v
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq,Set.mem_univ,iff_true]
    obtain ⟨σ,hσ,hv⟩ := Set.mem_iUnion₂.mp v.property
    exact ⟨⟨σ,hσ⟩,hv⟩
  · intro σ
    exact (geometric_simplex_compact σ.val).isClosed.preimage continuous_subtype_val
  · intro σ
    apply continuousOn_iff_continuous_domRestrict.mpr
    let f : {v : affineRealization tops | v.val ∈ probabilitySet σ.val} → probabilitySet σ.val :=
      fun v => ⟨v.val.val,v.property⟩
    have hf : Continuous f := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact (continuous_simplexProbability σ.val n hn (graphMetric_discrete Γ hΓ)).comp hf
public def realizationHomeomorph (hΓ : Γ.Connected) {n : ℕ} (hn : 0 < n)
    (tops : Set (Finset Y))
    (htop : ∀ σ ∈ tops, σ.card = n+1 ∧ (Γ.induce (σ : Set Y)).Connected) :
    letI := graphMetric Γ hΓ
    letI := FinProbability.rhoMetric n hn (graphMetric_discrete Γ hΓ)
    realization tops ≃ₜ affineRealization tops := by
  let := graphMetric Γ hΓ
  let := FinProbability.rhoMetric n hn (graphMetric_discrete Γ hΓ)
  refine
    { toFun := fun p => ⟨p.val.coeff,?_⟩
      invFun := fun v => ⟨affineProbability tops v,affineProbability_mem tops v⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ?_
      continuous_invFun := (continuous_affineProbability Γ hΓ hn tops htop).subtype_mk _ }
  · obtain ⟨σ,hσ,hp⟩ := p.property
    exact Set.mem_iUnion₂.mpr ⟨σ,hσ,p.val.nonneg,by simpa using p.val.total,hp⟩
  · exact ((continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_coeff_realization Γ hΓ hn tops htop))).subtype_mk _
end Sparse.GraphGeometry
end BassTrace
end
end OAI
end Mod_GraphRealization

section Mod_OrbitForms
namespace OAI
noncomputable section
namespace BassTrace.Sparse.FinProbability
open Set Finset
variable {Y Z W : Type*}
public def push (e : Y ≃ Z) (p : FinProbability Y) : FinProbability Z where
  coeff := Finsupp.equivMapDomain e p.coeff
  nonneg z := p.nonneg (e.symm z)
  total := by
    classical
    change ∑ z ∈ p.coeff.support.map e.toEmbedding, p.coeff (e.symm z) = 1
    rw [Finset.sum_map]
    simpa [Finsupp.sum] using p.total
@[simp] lemma push_coeff_apply (e : Y ≃ Z) (p : FinProbability Y) (z : Z) :
    (push e p).coeff z = p.coeff (e.symm z) := rfl
lemma push_support (e : Y ≃ Z) (p : FinProbability Y) :
    (push e p).coeff.support = p.coeff.support.map e.toEmbedding := rfl
@[simp] lemma push_refl (p : FinProbability Y) : push (Equiv.refl Y) p = p := by
  apply ext_coeff; ext y
  rfl
lemma push_trans (e : Y ≃ Z) (f : Z ≃ W) (p : FinProbability Y) :
    push (e.trans f) p = push f (push e p) := by
  apply ext_coeff; ext y
  rfl
@[simp] lemma push_symm_push (e : Y ≃ Z) (p : FinProbability Y) :
    push e.symm (push e p) = p := by
  apply ext_coeff; ext y
  simp
lemma push_expectation (e : Y ≃ Z) (p : FinProbability Y) (f : Z → ℝ) :
    (push e p).expectation f = p.expectation (f ∘ e) := by
  classical
  unfold expectation Finsupp.sum
  rw [push_support,Finset.sum_map]
  simp
lemma push_gap (e : Y ≃ Z) (p q : FinProbability Y) (f : Z → ℝ) :
    (push e p).gap (push e q) f = p.gap q (f ∘ e) := by
  simp [gap,push_expectation]
lemma transport_push_le [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    (e : Y ≃ Z) (he : LipschitzWith 1 e) (p q : FinProbability Y) :
    (push e p).transport (push e q) ≤ p.transport q := by
  apply transport_le
  intro f hf
  rw [push_gap]
  apply gap_le_transport
  simpa using hf.comp he
lemma transport_push [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    (e : Y ≃ Z) (he : Isometry e) (p q : FinProbability Y) :
    (push e p).transport (push e q) = p.transport q := by
  apply le_antisymm (transport_push_le e he.lipschitz p q)
  have hei : Isometry e.symm := by
    intro z w
    simpa using (he (e.symm z) (e.symm w)).symm
  simpa using transport_push_le e.symm hei.lipschitz (push e p) (push e q)
lemma rho_push [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    (e : Y ≃ Z) (he : Isometry e) (n : ℕ) (p q : FinProbability Y) :
    rho n (push e p) (push e q) = rho n p q := by
  simp [rho,transport_push e he]
end BassTrace.Sparse.FinProbability
namespace BassTrace.Sparse
open scoped Pointwise
variable {H Y : Type*} [Group H] [MulAction H Y]
scoped instance probabilityMulAction : MulAction H (FinProbability Y) where
  smul h p := p.push (MulAction.toPerm h)
  one_smul p := by
    apply FinProbability.ext_coeff; ext y
    change p.coeff ((1 : H)⁻¹ • y) = p.coeff y
    simp
  mul_smul h k p := by
    apply FinProbability.ext_coeff; ext y
    change p.coeff ((h * k)⁻¹ • y) = p.coeff (k⁻¹ • (h⁻¹ • y))
    simp [mul_smul]
open scoped BassTrace.Sparse
@[simp] lemma smul_probability_coeff (h : H) (p : FinProbability Y) (y : Y) :
    (h • p).coeff y = p.coeff (h⁻¹ • y) := rfl
lemma smul_probability_support (h : H) (p : FinProbability Y) :
    (h • p).coeff.support = p.coeff.support.map (MulAction.toPerm h).toEmbedding := rfl
lemma smul_probability_rho [PseudoMetricSpace Y]
    (hi : ∀ h : H, Isometry (fun y : Y => h • y))
    (h : H) (n : ℕ) (p q : FinProbability Y) :
    FinProbability.rho n (h • p) (h • q) = FinProbability.rho n p q :=
  FinProbability.rho_push (MulAction.toPerm h) (hi h) n p q
end BassTrace.Sparse
namespace BassTrace.Sparse.OrbitForms
open Set Finset
variable {H Y I : Type*} [Group H] [MulAction H Y]
public def push (h : H) : (Y →₀ ℝ) ≃ₗ[ℝ] (Y →₀ ℝ) :=
  Finsupp.domLCongr (MulAction.toPerm h)
@[simp] lemma push_apply (h : H) (p : Y →₀ ℝ) (y : Y) :
    push h p y = p (h⁻¹ • y) := by rfl
@[simp] lemma push_one (p : Y →₀ ℝ) : push (1:H) p = p := by ext y; simp
lemma push_mul (h k : H) (p : Y →₀ ℝ) : push (h*k) p = push h (push k p) := by
  ext y
  simp [mul_smul]
@[simp] lemma push_inv_push (h : H) (p : Y →₀ ℝ) : push h⁻¹ (push h p) = p := by
  rw [← push_mul,inv_mul_cancel,push_one]
public structure Data (I : Type*) (Y : Type*) where
  form : I → (Y →₀ ℝ) →ₗ[ℝ] ℝ
  support : I → Finset Y
  vanish : ∀ i p, (∀ y ∈ support i, p y = 0) → form i p = 0
variable (d : Data I Y)
public def form (j : H × I) : (Y →₀ ℝ) →ₗ[ℝ] ℝ :=
  (d.form j.2).comp (push j.1⁻¹).toLinearMap
lemma form_apply (h : H) (i : I) (p : Y →₀ ℝ) :
    form d (h,i) p = d.form i (push h⁻¹ p) := rfl
lemma form_translate (k h : H) (i : I) (p : Y →₀ ℝ) :
    form d (k*h,i) (push k p) = form d (h,i) p := by
  change d.form i (push (k*h)⁻¹ (push k p)) = d.form i (push h⁻¹ p)
  rw [mul_inv_rev,push_mul,push_inv_push]
lemma form_ne_zero_support {j : H × I} {p : Y →₀ ℝ} (hp : form d j p ≠ 0) :
    ∃ y ∈ d.support j.2, j.1 • y ∈ p.support := by
  by_contra! hh
  apply hp
  apply d.vanish
  intro y hy
  simpa using Finsupp.notMem_support_iff.mp (hh y hy)
variable [IsCancelSMul H Y]
lemma finite_form_ne_zero (i : I) (p : Y →₀ ℝ) :
    {h : H | form d (h,i) p ≠ 0}.Finite := by
  apply (Set.Finite.biUnion (d.support i).finite_toSet (fun y _ =>
    Set.Finite.preimage (fun h _ k _ he => IsCancelSMul.right_cancel h k y he)
      p.support.finite_toSet)).subset
  intro h hh
  obtain ⟨y,hy,hyp⟩ := form_ne_zero_support d hh
  exact Set.mem_iUnion₂.mpr ⟨y,hy,hyp⟩
variable [Fintype I]
lemma finite_relevant (s : Finset (Y →₀ ℝ)) :
    {j : H × I | ∃ p ∈ s, form d j p ≠ 0}.Finite := by
  classical
  have hi : (⋃ i : I, (fun h : H => (h,i)) ''
      (⋃ p ∈ (s : Set (Y →₀ ℝ)), {h : H | form d (h,i) p ≠ 0})).Finite := by
    apply Set.finite_iUnion
    intro i
    exact (Set.Finite.biUnion s.finite_toSet
      (fun p _ => finite_form_ne_zero d i p)).image _
  apply hi.subset
  rintro ⟨h,i⟩ ⟨p,hp,hh⟩
  exact Set.mem_iUnion.mpr ⟨i,h,Set.mem_iUnion₂.mpr ⟨p,hp,hh⟩,rfl⟩
public def relevant (s : Finset (Y →₀ ℝ)) : Finset (H × I) := (finite_relevant d s).toFinset
@[simp] lemma mem_relevant (s : Finset (Y →₀ ℝ)) (j : H × I) :
    j ∈ relevant d s ↔ ∃ p ∈ s, form d j p ≠ 0 := by simp [relevant]
lemma irrelevant_vanish (s : Finset (Y →₀ ℝ)) (j : H × I)
    (hj : j ∉ relevant d s) : ∀ p ∈ convexHull ℝ (s : Set (Y →₀ ℝ)), form d j p = 0 := by
  have hs : (s : Set (Y →₀ ℝ)) ⊆ (form d j).ker := by
    intro p hp
    by_contra hh
    exact hj ((mem_relevant d s j).mpr ⟨p,hp,hh⟩)
  exact convexHull_min hs (form d j).ker.convex
lemma relevant_translate (k h : H) (i : I) (s : Finset (Y →₀ ℝ)) :
    (k*h,i) ∈ relevant d (s.map (push k).toEmbedding) ↔ (h,i) ∈ relevant d s := by
  simp only [mem_relevant]
  constructor
  · rintro ⟨p,hp,hh⟩
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
    exact ⟨q,hq,by simpa [form_translate] using hh⟩
  · rintro ⟨p,hp,hh⟩
    exact ⟨push k p,Finset.mem_map.mpr ⟨p,hp,rfl⟩,by simpa [form_translate] using hh⟩
public def relevantEquiv (k : H) (s : Finset (Y →₀ ℝ)) :
    relevant (H := H) d s ≃ relevant (H := H) d (s.map (push k).toEmbedding) where
  toFun j := ⟨(k*j.val.1,j.val.2),(relevant_translate d k j.val.1 j.val.2 s).mpr j.property⟩
  invFun j := ⟨(k⁻¹*j.val.1,j.val.2),by
    have hh := (relevant_translate d k (k⁻¹*j.val.1) j.val.2 s)
    simpa using hh.mp (by simpa only [mul_inv_cancel_left] using j.property)⟩
  left_inv j := by ext <;> simp
  right_inv j := by ext <;> simp
lemma relevantEquiv_form (k : H) (s : Finset (Y →₀ ℝ)) (i : relevant (H := H) d s) :
    (form d (relevantEquiv d k s i).val).comp (push k).toLinearMap = form d i.val := by
  apply LinearMap.ext
  intro p
  exact form_translate d k i.val.1 i.val.2 p
end BassTrace.Sparse.OrbitForms
namespace BassTrace.Sparse.BallOrbitForms
open Set Finset
open scoped BassTrace.Sparse
variable {H Y C : Type*} [Group H] [MulAction H Y] [MetricSpace Y]
variable (S : C → Finset Y) (c : C → FinProbability Y) (n : ℕ)
public abbrev Index := Σ i : C, ↥(potentialVertices : Finset (S i → ℝ))
public def data : OrbitForms.Data (Index S) Y where
  form j := (ballBranch (S j.1) (c j.1) n j.2.val).toLinearMap
  support j := S j.1
  vanish j p hp := by
    rw [ContinuousLinearMap.coe_coe,ballBranch_apply]
    apply Finset.sum_eq_zero
    intro y _
    rw [hp y y.property,mul_zero]
omit [MetricSpace Y] in
lemma push_coeff (h : H) (p : FinProbability Y) :
    OrbitForms.push h p.coeff = (h • p).coeff := by
  ext y
  rfl
lemma branch_apply (h : H) (j : Index S) (p : FinProbability Y) :
    OrbitForms.form (data S c n) (h,j) p.coeff =
      ballBranch (S j.1) (c j.1) n j.2.val (h⁻¹ • p).coeff := by
  change ballBranch (S j.1) (c j.1) n j.2.val (OrbitForms.push h⁻¹ p.coeff) = _
  rw [push_coeff]
lemma exists_maximizer (hi : ∀ h : H, Isometry (fun y : Y => h • y))
    (hc : ∀ i, (c i).coeff.support ⊆ S i) (h : H) (i : C)
    (p : FinProbability Y) (hp : (h⁻¹ • p).coeff.support ⊆ S i) :
    ∃ l : ↥(potentialVertices : Finset (S i → ℝ)),
      FinProbability.rho n (h • c i) p =
        OrbitForms.form (data S c n) (h,⟨i,l⟩) p.coeff ∧
      ∀ l' : ↥(potentialVertices : Finset (S i → ℝ)),
        OrbitForms.form (data S c n) (h,⟨i,l'⟩) p.coeff ≤
          FinProbability.rho n (h • c i) p := by
  have he : FinProbability.rho n (h • c i) p = FinProbability.rho n (c i) (h⁻¹ • p) := by
    simpa only [smul_inv_smul] using smul_probability_rho hi h n (c i) (h⁻¹ • p)
  obtain ⟨l,hl,heq,hmax⟩ := exists_ballBranch_maximizer (S i) (c i) (h⁻¹ • p) (hc i) hp n
  refine ⟨⟨l,hl⟩,?_,?_⟩
  · rw [branch_apply,he]
    exact heq
  · intro l'
    rw [branch_apply,he]
    exact hmax _ l'.property
lemma distance_le_iff (hi : ∀ h : H, Isometry (fun y : Y => h • y))
    (hc : ∀ i, (c i).coeff.support ⊆ S i) (h : H) (i : C)
    (p : FinProbability Y) (hp : (h⁻¹ • p).coeff.support ⊆ S i) (t : ℝ) :
    FinProbability.rho n (h • c i) p ≤ t ↔
      ∀ l : ↥(potentialVertices : Finset (S i → ℝ)),
        OrbitForms.form (data S c n) (h,⟨i,l⟩) p.coeff ≤ t := by
  obtain ⟨l,he,hm⟩ := exists_maximizer S c n hi hc h i p hp
  exact ⟨fun hh l' => (hm l').trans hh,fun hh => he ▸ hh l⟩
lemma distance_ge_iff (hi : ∀ h : H, Isometry (fun y : Y => h • y))
    (hc : ∀ i, (c i).coeff.support ⊆ S i) (h : H) (i : C)
    (p : FinProbability Y) (hp : (h⁻¹ • p).coeff.support ⊆ S i) (t : ℝ) :
    t ≤ FinProbability.rho n (h • c i) p ↔
      ∃ l : ↥(potentialVertices : Finset (S i → ℝ)),
        t ≤ OrbitForms.form (data S c n) (h,⟨i,l⟩) p.coeff := by
  obtain ⟨l,he,hm⟩ := exists_maximizer S c n hi hc h i p hp
  exact ⟨fun hh => ⟨l,he ▸ hh⟩,fun ⟨l',hh⟩ => hh.trans (hm l')⟩
lemma distance_eq_iff (hi : ∀ h : H, Isometry (fun y : Y => h • y))
    (hc : ∀ i, (c i).coeff.support ⊆ S i) (h : H) (i : C)
    (p : FinProbability Y) (hp : (h⁻¹ • p).coeff.support ⊆ S i) (t : ℝ) :
    FinProbability.rho n (h • c i) p = t ↔
      (∀ l : ↥(potentialVertices : Finset (S i → ℝ)),
        OrbitForms.form (data S c n) (h,⟨i,l⟩) p.coeff ≤ t) ∧
      ∃ l : ↥(potentialVertices : Finset (S i → ℝ)),
        OrbitForms.form (data S c n) (h,⟨i,l⟩) p.coeff = t := by
  obtain ⟨l,he,hm⟩ := exists_maximizer S c n hi hc h i p hp
  constructor
  · intro hh
    exact ⟨fun l' => hh ▸ hm l',l,he.symm.trans hh⟩
  · rintro ⟨hle,l',hlt⟩
    exact le_antisymm (he ▸ hle l) (hlt ▸ hm l')
end BassTrace.Sparse.BallOrbitForms
namespace BassTrace.Sparse.OrbitForms
open Set Finset
open scoped BassTrace.Sparse
variable {H Y I X : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y] [Fintype I]
variable (d : Data I Y) {t : ℝ} (ht : 0 < t)
public def cuts : Cuts.UniversalCuts (Y →₀ ℝ) (H × I) where
  form := form d
  level := fun _ => t
  positive := fun _ => ht
  relevant := relevant d
  vanish := irrelevant_vanish d
lemma cuts_map {K L : Geometry.SimplicialComplex ℝ (Y →₀ ℝ)} (k : H)
    (hKL : ∀ s ∈ K.faces, s.map (push k).toEmbedding ∈ L.faces)
    {s : Finset (Y →₀ ℝ)} (hs : s ∈ ((cuts (H := H) d ht).onComplex K).globalComplex.faces) :
    s.map (push k).toEmbedding ∈ ((cuts (H := H) d ht).onComplex L).globalComplex.faces := by
  apply Cuts.LocalCutData.globalComplex_map ((cuts (H := H) d ht).onComplex K)
    ((cuts (H := H) d ht).onComplex L) (push k).toLinearMap (push k).injective hKL
    (fun u _ => relevantEquiv d k u) _ _ hs
  · intro u _ j
    exact relevantEquiv_form d k u j
  · intros
    rfl
variable [TopologicalSpace X] [MulAction H X]
public def Equivariant {K : Geometry.SimplicialComplex ℝ (Y →₀ ℝ)}
    (T : Cuts.SubdivisionFamily X K) : Prop :=
  ∀ (k : H) (x : X) s, s ∈ (T.val x).complex.faces →
    s.map (push k).toEmbedding ∈ (T.val (k • x)).complex.faces
lemma refineFamily_equivariant {K : Geometry.SimplicialComplex ℝ (Y →₀ ℝ)}
    (T : Cuts.SubdivisionFamily X K) (hT : Equivariant (H := H) T) :
    Equivariant (H := H) ((cuts (H := H) d ht).refineFamily T) := by
  intro k x s hs
  exact cuts_map d ht k (hT k x) hs
end BassTrace.Sparse.OrbitForms
end
end OAI
end Mod_OrbitForms

section Mod_BallGeometry
namespace OAI
noncomputable section
namespace BassTrace
namespace Sparse
open Set
variable {H V I : Type*} [Group H] [PseudoMetricSpace V] [MulAction H V]
lemma finite_centers_of_compact {Q : Set V} (hQ : IsCompact Q) {r : ℝ} (hr : 0 < r) :
    ∃ C : Finset V, (C : Set V) ⊆ Q ∧ ∀ x ∈ Q, ∃ c ∈ C, dist x c < r := by
  classical
  obtain ⟨C,hC,hfin,hcov⟩ := hQ.elim_finite_subcover_image
    (b := Q) (c := fun c => Metric.ball c r) (fun _ _ => Metric.isOpen_ball) (by
      intro x hx
      exact Set.mem_iUnion₂.mpr ⟨x,hx,by simpa using hr⟩)
  refine ⟨hfin.toFinset,by simpa using hC,?_⟩
  intro x hx
  obtain ⟨c,hc,hxc⟩ := Set.mem_iUnion₂.mp (hcov hx)
  exact ⟨c,by simpa using hc,hxc⟩
theorem exists_finite_orbit_centers (S : Set V) (P : I → Set V) (F : Finset I)
    (hcompact : ∀ i ∈ F, IsCompact (P i)) (hPS : ∀ i ∈ F, P i ⊆ S)
    (hcover : ∀ x ∈ S, ∃ h : H, ∃ i ∈ F, ∃ y ∈ P i, h • y = x)
    (hisom : ∀ h : H, Isometry (fun x : V => h • x)) {r : ℝ} (hr : 0 < r) :
    ∃ C : Finset V, (C : Set V) ⊆ S ∧
      ∀ x ∈ S, ∃ h : H, ∃ c ∈ C, dist x (h • c) < r := by
  have hQ : IsCompact (⋃ i ∈ F, P i) := F.finite_toSet.isCompact_biUnion hcompact
  obtain ⟨C,hC,hcov⟩ := finite_centers_of_compact hQ hr
  refine ⟨C,?_,?_⟩
  · intro c hc
    obtain ⟨i,hi,hci⟩ := Set.mem_iUnion₂.mp (hC hc)
    exact hPS i hi hci
  · intro x hx
    obtain ⟨h,i,hi,y,hy,rfl⟩ := hcover x hx
    obtain ⟨c,hc,hyc⟩ := hcov y (Set.mem_iUnion₂.mpr ⟨i,hi,hy⟩)
    exact ⟨h,c,hc,by simpa only [(hisom h).dist_eq] using hyc⟩
end Sparse
namespace Sparse.GraphGeometry
open Set Finset
open scoped BassTrace.Sparse Classical
variable {Y : Type*} [DecidableEq Y]
lemma point_exists (K : PreAbstractSimplicialComplex Y)
    (v : (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space) :
    ∃ p : FinProbability Y, p.coeff = v.val ∧ p.coeff.support ∈ K.faces := by
  exact (show v.val ∈ {w | ∃ p : FinProbability Y, p.coeff=w ∧ p.coeff.support ∈ K.faces} from
    (onFinsupp_space K) ▸ v.property)
public def pointProbability (K : PreAbstractSimplicialComplex Y)
    (v : (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space) : FinProbability Y :=
  Classical.choose (point_exists K v)
lemma pointProbability_coeff (K : PreAbstractSimplicialComplex Y)
    (v : (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space) :
    (pointProbability K v).coeff = v.val :=
  (Classical.choose_spec (point_exists K v)).1
lemma pointProbability_face (K : PreAbstractSimplicialComplex Y)
    (v : (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space) :
    (pointProbability K v).coeff.support ∈ K.faces :=
  (Classical.choose_spec (point_exists K v)).2
public def supportPatch (K : PreAbstractSimplicialComplex Y) (W : Finset Y) : Set (Y →₀ ℝ) :=
  {v | v ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space ∧ v.support ⊆ W}
lemma supportPatch_marked (K : PreAbstractSimplicialComplex Y) (W : Finset Y) :
    Cuts.IsMarked (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K) (supportPatch K W) := by
  intro v hv
  obtain ⟨p,hp,hpK⟩ := (onFinsupp_space K) ▸ hv.1
  subst v
  refine ⟨p.coeff.support.image (fun y => Finsupp.single y (1:ℝ)),
    ⟨p.coeff.support,hpK,rfl⟩,?_,?_⟩
  · rw [Finset.coe_image,p.mem_geometric_simplex]
  · intro w hw
    have hw' := hw
    rw [Finset.coe_image,convexHull_single_eq_probabilitySet] at hw'
    exact ⟨(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).convexHull_subset_space
      ⟨p.coeff.support,hpK,rfl⟩ hw,hw'.2.2.trans hv.2⟩
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite]
public def ballSupport (c : FinProbability Y) (n : ℕ) (R : ℝ) : Finset Y :=
  c.coeff.support ∪ c.coeff.support.biUnion
    (neighborhood Γ (⌊R * Real.sqrt (n : ℝ)⌋₊+n))
lemma ballSupport_center (c : FinProbability Y) (n : ℕ) (R : ℝ) :
    c.coeff.support ⊆ ballSupport Γ c n R := Finset.subset_union_left
lemma ballSupport_contains (hΓ : Γ.Connected) {n : ℕ} (hn : 0 < n)
    (K : PreAbstractSimplicialComplex Y)
    (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1 ∧
      (Γ.induce (σ : Set Y)).Connected)
    (c p : FinProbability Y) (hp : p.coeff.support ∈ K.faces)
    {R : ℝ} (hR : 0 ≤ R)
    (hball : @FinProbability.rho Y (graphMetric Γ hΓ).toPseudoMetricSpace n c p ≤ R) :
    p.coeff.support ⊆ ballSupport Γ c n R := by
  obtain ⟨σ,_,hs,hcard,hconn⟩ := hK _ hp
  exact hs.trans ((meeting_simplex_vertices Γ hΓ hn c p σ hcard hconn hs R hR hball).trans
    Finset.subset_union_right)
public def originalTops (K : PreAbstractSimplicialComplex Y) (n : ℕ) : Set (Finset Y) :=
  {s | s ∈ K.faces ∧ s.card=n+1}
lemma onFinsupp_space_eq_affineRealization (K : PreAbstractSimplicialComplex Y) (n : ℕ)
    (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1) :
    (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space =
      affineRealization (originalTops K n) := by
  ext v
  rw [onFinsupp_space]
  constructor
  · rintro ⟨p,rfl,hp⟩
    obtain ⟨σ,hσ,hs,hcard⟩ := hK _ hp
    exact Set.mem_iUnion₂.mpr ⟨σ,⟨hσ,hcard⟩,p.nonneg,by simpa using p.total,hs⟩
  · intro hv
    obtain ⟨σ,hσ,hv⟩ := Set.mem_iUnion₂.mp hv
    rw [probabilitySet_eq] at hv
    obtain ⟨p,rfl,hp⟩ := hv
    exact ⟨p,rfl,(K.isRelLowerSet_faces hσ.1).2 hp p.coeff_support_nonempty⟩
lemma continuous_pointProbability (hΓ : Γ.Connected) {n : ℕ} (hn : 0 < n)
    (K : PreAbstractSimplicialComplex Y)
    (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1)
    (hconn : ∀ σ ∈ originalTops K n, (Γ.induce (σ : Set Y)).Connected) :
    letI := graphMetric Γ hΓ
    letI := FinProbability.rhoMetric n hn (graphMetric_discrete Γ hΓ)
    Continuous (pointProbability K) := by
  let := graphMetric Γ hΓ
  let := FinProbability.rhoMetric n hn (graphMetric_discrete Γ hΓ)
  let e : (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space →
      affineRealization (originalTops K n) := fun v =>
    ⟨v.val,(onFinsupp_space_eq_affineRealization K n hK) ▸ v.property⟩
  have he : Continuous e := continuous_subtype_val.subtype_mk _
  have hc := (continuous_affineProbability Γ hΓ hn (originalTops K n)
    (fun σ hσ => ⟨hσ.2,hconn σ hσ⟩)).comp he
  convert hc using 1
  funext v
  apply FinProbability.ext_coeff
  exact pointProbability_coeff K v
public def centerDistance (hΓ : Γ.Connected) (K : PreAbstractSimplicialComplex Y)
    (n : ℕ) (c : FinProbability Y) (v : Y →₀ ℝ) : ℝ :=
  if hv : v ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space then
    @FinProbability.rho Y (graphMetric Γ hΓ).toPseudoMetricSpace n c (pointProbability K ⟨v,hv⟩)
  else 0
omit [Γ.LocallyFinite] in
lemma centerDistance_apply (hΓ : Γ.Connected) (K : PreAbstractSimplicialComplex Y)
    (n : ℕ) (c p : FinProbability Y) (hp : p.coeff.support ∈ K.faces) :
    centerDistance Γ hΓ K n c p.coeff =
      @FinProbability.rho Y (graphMetric Γ hΓ).toPseudoMetricSpace n c p := by
  have hv : p.coeff ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := by
    rw [onFinsupp_space]
    exact ⟨p,rfl,hp⟩
  simp only [centerDistance,dif_pos hv]
  congr 1
  apply FinProbability.ext_coeff
  exact pointProbability_coeff K ⟨p.coeff,hv⟩
lemma continuousOn_centerDistance (hΓ : Γ.Connected) {n : ℕ} (hn : 0 < n)
    (K : PreAbstractSimplicialComplex Y)
    (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1)
    (hconn : ∀ σ ∈ originalTops K n, (Γ.induce (σ : Set Y)).Connected)
    (c : FinProbability Y) :
    ContinuousOn (centerDistance Γ hΓ K n c)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := by
  let := graphMetric Γ hΓ
  let := FinProbability.rhoMetric n hn (graphMetric_discrete Γ hΓ)
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hc := (continuous_const (y := c)).dist (continuous_pointProbability Γ hΓ hn K hK hconn)
  convert hc using 1
  funext v
  change centerDistance Γ hΓ K n c v.val = _
  simp only [centerDistance,dif_pos v.property]
  rfl
end Sparse.GraphGeometry
namespace Sparse.BallOrbitForms
open Set Finset
open scoped BassTrace.Sparse Classical
variable {H Y C : Type*} [Group H] [MulAction H Y] [DecidableEq Y] [MetricSpace Y]
variable (S : C → Finset Y) (c : C → FinProbability Y) (n : ℕ)
public def branches (h : H) (i : C) : Finset (H × Index S) :=
  Finset.univ.image (fun l : ↥(potentialVertices : Finset (S i → ℝ)) => (h,⟨i,l⟩))
omit [Group H] [MulAction H Y] [DecidableEq Y] in
lemma mem_branches (h : H) (i : C) (j : H × Index S) :
    j ∈ branches S h i ↔ ∃ l : ↥(potentialVertices : Finset (S i → ℝ)), j=(h,⟨i,l⟩) := by
  simp [branches,eq_comm]
omit [DecidableEq Y] [MetricSpace Y] in
lemma inverse_support_iff (h : H) (p : FinProbability Y) (W : Finset Y) :
    (h⁻¹ • p).coeff.support ⊆ W ↔
      p.coeff.support ⊆ W.map (MulAction.toPerm h).toEmbedding := by
  have hh : p.coeff.support = (h⁻¹ • p).coeff.support.map (MulAction.toPerm h).toEmbedding := by
    rw [← smul_probability_support,smul_inv_smul]
  rw [hh,Finset.map_subset_map]
public def translatedPatch (K : PreAbstractSimplicialComplex Y) (h : H) (i : C) : Set (Y →₀ ℝ) :=
  GraphGeometry.supportPatch K ((S i).map (MulAction.toPerm h).toEmbedding)
omit [MetricSpace Y] in
lemma translatedPatch_marked (K : PreAbstractSimplicialComplex Y) (h : H) (i : C) :
    Cuts.IsMarked (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
      (translatedPatch S K h i) := GraphGeometry.supportPatch_marked _ _
omit [MetricSpace Y] in
lemma translatedPatch_mem (K : PreAbstractSimplicialComplex Y) (h : H) (i : C)
    (p : FinProbability Y) :
    p.coeff ∈ translatedPatch S K h i ↔
      p.coeff ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space ∧
        (h⁻¹ • p).coeff.support ⊆ S i := by
  exact and_congr_right fun _ => (inverse_support_iff h p (S i)).symm
variable [IsCancelSMul H Y] [Fintype C]
lemma spherePatch_mem (hi : ∀ h : H, Isometry (fun y : Y => h • y))
    (hc : ∀ i, (c i).coeff.support ⊆ S i)
    (K : PreAbstractSimplicialComplex Y) (h : H) (i : C) (p : FinProbability Y)
    {t : ℝ} (ht : 0<t) :
    p.coeff ∈ ((OrbitForms.cuts (H := H) (data S c n) ht).spherePatch
        (translatedPatch S K h i) (branches S h i)) ↔
      p.coeff ∈ translatedPatch S K h i ∧ FinProbability.rho n (h • c i) p=t := by
  change (p.coeff ∈ translatedPatch S K h i ∧
      ∀ j ∈ branches S h i, OrbitForms.form (data S c n) j p.coeff ≤ t) ∧
      (∃ j ∈ branches S h i, OrbitForms.form (data S c n) j p.coeff=t) ↔ _
  constructor
  · rintro ⟨⟨hp,hle⟩,j,hj,he⟩
    obtain ⟨l,rfl⟩ := (mem_branches S h i j).mp hj
    refine ⟨hp,(distance_eq_iff S c n hi hc h i p ((translatedPatch_mem S K h i p).mp hp).2 t).mpr ?_⟩
    exact ⟨fun l' => hle _ ((mem_branches S h i _).mpr ⟨l',rfl⟩),l,he⟩
  · rintro ⟨hp,he⟩
    obtain ⟨hle,l,hl⟩ := (distance_eq_iff S c n hi hc h i p
      ((translatedPatch_mem S K h i p).mp hp).2 t).mp he
    refine ⟨⟨hp,?_⟩,(h,⟨i,l⟩),(mem_branches S h i _).mpr ⟨l,rfl⟩,hl⟩
    intro j hj
    obtain ⟨l',rfl⟩ := (mem_branches S h i j).mp hj
    exact hle l'
end Sparse.BallOrbitForms
namespace Sparse.GraphGeometry
open Set Finset
open scoped BassTrace.Sparse Classical
section
variable {H Y C : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y]
  [DecidableEq Y] [Fintype C]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable [mY : MetricSpace Y] (hm : mY = graphMetric Γ hΓ)
variable {n : ℕ} (hn : 0<n) (K : PreAbstractSimplicialComplex Y)
variable (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
variable (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)
variable (hi : ∀ h : H, Isometry (fun y : Y => h • y))
include hn hK hact hi hm
omit [IsCancelSMul H Y] [Fintype C] in
lemma ballSupport_inverse (c : C → FinProbability Y) (h : H) (i : C)
    (p : FinProbability Y) (hp : p.coeff.support ∈ K.faces)
    {R : ℝ} (hR : 0≤R) (hball : FinProbability.rho n (h • c i) p ≤ R) :
    (h⁻¹ • p).coeff.support ⊆ ballSupport Γ (c i) n R := by
  subst mY
  let := graphMetric Γ hΓ
  have hp' : (h⁻¹ • p).coeff.support ∈ K.faces := by
    rw [smul_probability_support]
    exact hact h⁻¹ _ hp
  apply ballSupport_contains Γ hΓ hn K hK _ _ hp' hR
  have he := smul_probability_rho hi h⁻¹ n (h • c i) p
  rw [inv_smul_smul] at he
  rw [he]
  exact hball
lemma sphere_eq_patch (c : C → FinProbability Y) (h : H) (i : C)
    {R t : ℝ} (hR : 0≤R) (ht : 0<t) (htR : t≤R) :
    let S := fun i => ballSupport Γ (c i) n R
    (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space ∩
        {v | centerDistance Γ hΓ K n (h • c i) v=t} =
      (OrbitForms.cuts (H := H) (BallOrbitForms.data S c n) ht).spherePatch
        (BallOrbitForms.translatedPatch S K h i) (BallOrbitForms.branches S h i) := by
  subst mY
  let := graphMetric Γ hΓ
  let S := fun i => ballSupport Γ (c i) n R
  ext v
  constructor
  · rintro ⟨hv,he⟩
    change centerDistance Γ hΓ K n (h • c i) v = t at he
    let p := pointProbability K ⟨v,hv⟩
    have hp : p.coeff = v := pointProbability_coeff K _
    have hpK := pointProbability_face K ⟨v,hv⟩
    have he' : FinProbability.rho n (h • c i) p=t := by
      rw [← hp,centerDistance_apply Γ hΓ K n _ p hpK] at he
      exact he
    rw [← hp]
    apply (BallOrbitForms.spherePatch_mem S c n hi (fun i => ballSupport_center Γ (c i) n R) K h i p ht).mpr
    refine ⟨(BallOrbitForms.translatedPatch_mem S K h i p).mpr ⟨hp.symm ▸ hv,?_⟩,he'⟩
    exact ballSupport_inverse Γ hΓ rfl hn K hK hact hi c h i p hpK hR (he' ▸ htR)
  · intro hv
    have hvK : v ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := hv.1.1.1
    let p := pointProbability K ⟨v,hvK⟩
    have hp : p.coeff=v := pointProbability_coeff K _
    rw [← hp] at hv ⊢
    obtain ⟨_,he⟩ := (BallOrbitForms.spherePatch_mem S c n hi
      (fun i => ballSupport_center Γ (c i) n R) K h i p ht).mp hv
    refine ⟨hp.symm ▸ hvK,?_⟩
    change centerDistance Γ hΓ K n (h • c i) p.coeff = t
    rw [centerDistance_apply Γ hΓ K n _ p (pointProbability_face K ⟨v,hvK⟩)]
    exact he
end
section
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable [mY : MetricSpace Y] (hm : mY = graphMetric Γ hΓ)
variable {n : ℕ} (hn : 0<n) (K : PreAbstractSimplicialComplex Y)
public def realizationDistance (n : ℕ) (p q : Y →₀ ℝ) : ℝ :=
  if hp : p ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space then
    if hq : q ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space then
      @FinProbability.rho Y (graphMetric Γ hΓ).toPseudoMetricSpace n
        (pointProbability K ⟨p,hp⟩) (pointProbability K ⟨q,hq⟩)
    else 0
  else 0
omit [Γ.LocallyFinite] [MetricSpace Y] in
lemma realizationDistance_apply (n : ℕ) (p q : FinProbability Y)
    (hp : p.coeff.support ∈ K.faces) (hq : q.coeff.support ∈ K.faces) :
    realizationDistance Γ hΓ K n p.coeff q.coeff =
      @FinProbability.rho Y (graphMetric Γ hΓ).toPseudoMetricSpace n p q := by
  have hp' : p.coeff ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space :=
    (onFinsupp_space K).symm ▸ ⟨p,rfl,hp⟩
  have hq' : q.coeff ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space :=
    (onFinsupp_space K).symm ▸ ⟨q,rfl,hq⟩
  simp only [realizationDistance,dif_pos hp',dif_pos hq']
  congr 1 <;> apply FinProbability.ext_coeff <;> exact pointProbability_coeff K _
omit [Γ.LocallyFinite] [MetricSpace Y] in
lemma realizationDistance_center_triangle (n : ℕ) (c : FinProbability Y)
    (p : Y →₀ ℝ) (hp : p ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space)
    (q : Y →₀ ℝ) (hq : q ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space) :
    realizationDistance Γ hΓ K n p q ≤ centerDistance Γ hΓ K n c p +
      centerDistance Γ hΓ K n c q := by
  let := graphMetric Γ hΓ
  simp only [realizationDistance,centerDistance,dif_pos hp,dif_pos hq]
  exact (FinProbability.rho_triangle n _ c _).trans_eq (by rw [FinProbability.rho_comm n _ c])
omit [DecidableEq Y] [Γ.LocallyFinite] in
include hm hn in
lemma exists_orbit_center_cover
    (hi : ∀ h : H, Isometry (fun y : Y => h • y))
    (F : Finset (Finset Y)) (hF : ∀ s ∈ F, s ∈ K.faces)
    (hrep : ∀ s ∈ K.faces, ∃ h : H, ∃ τ ∈ F, s = τ.map (MulAction.toPerm h).toEmbedding)
    {r : ℝ} (hr : 0<r) :
    ∃ C : Finset (FinProbability Y), (∀ c ∈ C, c.coeff.support ∈ K.faces) ∧
      ∀ p : FinProbability Y, p.coeff.support ∈ K.faces →
        ∃ h : H, ∃ c ∈ C, FinProbability.rho n p (h • c) < r := by
  subst mY
  let := graphMetric Γ hΓ
  let := FinProbability.rhoMetric n hn (graphMetric_discrete Γ hΓ)
  let S : Set (FinProbability Y) := {p | p.coeff.support ∈ K.faces}
  let P : Finset Y → Set (FinProbability Y) := fun s => {p | p.coeff.support ⊆ s}
  obtain ⟨C,hC,hcov⟩ := exists_finite_orbit_centers (H := H) S P F
    (fun s _ => isCompact_probability_simplex s n hn (graphMetric_discrete Γ hΓ))
    (fun s hs p hp => (K.isRelLowerSet_faces (hF s hs)).2 hp p.coeff_support_nonempty)
    (by
      intro p hp
      obtain ⟨h,τ,hτ,he⟩ := hrep p.coeff.support hp
      refine ⟨h,τ,hτ,h⁻¹ • p,?_,smul_inv_smul h p⟩
      change (h⁻¹ • p).coeff.support ⊆ τ
      rw [BallOrbitForms.inverse_support_iff]
      exact he.subset)
    (fun h => Isometry.of_dist_eq (fun p q => smul_probability_rho hi h n p q)) hr
  exact ⟨C,hC,hcov⟩
end
variable {H Y : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
variable (K : PreAbstractSimplicialComplex Y)
variable (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)
include hact in
lemma space_push (h : H) (v : Y →₀ ℝ)
    (hv : v ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space) :
    OrbitForms.push h v ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := by
  obtain ⟨p,rfl,hp⟩ := (onFinsupp_space K) ▸ hv
  rw [BallOrbitForms.push_coeff,onFinsupp_space]
  refine ⟨h • p,rfl,?_⟩
  rw [smul_probability_support]
  exact hact h _ hp
include hact in
lemma centerDistance_push (Γ : SimpleGraph Y) (hΓ : Γ.Connected)
    (hi : ∀ h : H, @Isometry Y Y (graphMetric Γ hΓ).toPseudoEMetricSpace
      (graphMetric Γ hΓ).toPseudoEMetricSpace (fun y => h • y))
    (n : ℕ) (h : H) (c : FinProbability Y) (v : Y →₀ ℝ)
    (hv : v ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space) :
    centerDistance Γ hΓ K n (h • c) (OrbitForms.push h v) =
      centerDistance Γ hΓ K n c v := by
  let := graphMetric Γ hΓ
  obtain ⟨p,rfl,hp⟩ := (onFinsupp_space K) ▸ hv
  have hhp : (h • p).coeff.support ∈ K.faces := by
    rw [smul_probability_support]
    exact hact h _ hp
  rw [BallOrbitForms.push_coeff,centerDistance_apply Γ hΓ K n _ _ hhp,
    centerDistance_apply Γ hΓ K n _ _ hp]
  exact smul_probability_rho hi h n c p
end Sparse.GraphGeometry
namespace Sparse.OrbitForms
open scoped BassTrace.Sparse
variable {H Y X : Type*} [Group H] [MulAction H Y] [TopologicalSpace X] [MulAction H X]
public def MarkedEquivariant {K : Geometry.SimplicialComplex ℝ (Y →₀ ℝ)}
    {T : Cuts.SubdivisionFamily X K} (P : Cuts.MarkedFamily T) : Prop :=
  ∀ (k : H) (x : X) v, v ∈ P.val x → push k v ∈ P.val (k • x)
end Sparse.OrbitForms
end BassTrace
end
end OAI
end Mod_BallGeometry

section Mod_AdmissibleCuts
namespace OAI
noncomputable section
namespace BassTrace
namespace Sparse.GraphGeometry
open Set Finset
open scoped BassTrace.Sparse Classical
section
variable {H Y C X : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y]
  [Countable H] [Countable Y] [DecidableEq Y] [Fintype C]
  [TopologicalSpace X] [CompactSpace X] [MulAction H X]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable [mY : MetricSpace Y] (hm : mY = graphMetric Γ hΓ)
variable {n : ℕ} (hn : 0<n) (K : PreAbstractSimplicialComplex Y)
variable (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
variable (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)
variable (hi : ∀ h : H, Isometry (fun y : Y => h • y))
omit [Group H] [MulAction H Y] [IsCancelSMul H Y] [Countable H] [Fintype C]
    [TopologicalSpace X] [CompactSpace X] [MulAction H X]
    [Γ.LocallyFinite] [MetricSpace Y] in
lemma onFinsupp_faces_countable :
    (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces.Countable := by
  change (Finset.image (fun y => Finsupp.single y (1:ℝ)) '' K.faces).Countable
  exact (Set.to_countable K.faces).image _
include hm hn hK hact hi in
theorem admissibleStep_of_center_cover
    (T : Cuts.SubdivisionFamily X (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (P : Cuts.MarkedFamily T) (hT : OrbitForms.Equivariant (H := H) T)
    (hP : OrbitForms.MarkedEquivariant (H := H) P)
    (c : C → FinProbability Y) {R : ℝ} (hR : 0<R)
    (hcover : ∀ p : FinProbability Y, p.coeff.support ∈ K.faces →
      ∃ h : H, ∃ i : C, FinProbability.rho n p (h • c i) < R/2) :
    ∃ A : Cuts.AdmissibleStep (realizationDistance Γ hΓ K n) R T P,
      OrbitForms.Equivariant (H := H) A.next ∧
      OrbitForms.MarkedEquivariant (H := H) A.zero := by
  subst mY
  let := graphMetric Γ hΓ
  let S := fun i => ballSupport Γ (c i) n R
  let d := BallOrbitForms.data S c n
  obtain ⟨t,ht,hgen⟩ := T.exists_generic_level (onFinsupp_faces_countable K)
    (fun j : H × BallOrbitForms.Index S => OrbitForms.form d j) (by linarith : R/2<R)
  have ht0 : 0<t := lt_trans (by linarith) ht.1
  let D := OrbitForms.cuts (H := H) d ht0
  let A : Cuts.AdmissibleStep (realizationDistance Γ hΓ K n) R T P := by
    refine D.sphereStep T P (realizationDistance Γ hΓ K n) R t
      (fun i : H × C => centerDistance Γ hΓ K n (i.1 • c i.2))
      (fun i : H × C => BallOrbitForms.translatedPatch S K i.1 i.2)
      (fun i : H × C => BallOrbitForms.branches S i.1 i.2)
      (fun i => BallOrbitForms.translatedPatch_marked S K i.1 i.2)
      (fun i => sphere_eq_patch Γ hΓ rfl hn K hK hact hi c i.1 i.2 hR.le ht0 ht.2.le)
      (fun _ => rfl) ?_ ?_ ?_ ?_ ht.2.le
    · intro x F hF j
      obtain ⟨v,hv⟩ := (T.val x).complex.nonempty_of_mem_faces hF
      exact ⟨v,hv,hgen x F hF j v hv⟩
    · intro i
      apply continuousOn_centerDistance Γ hΓ hn K
        (fun s hs => by obtain ⟨σ,hσ,hsσ,hcard,_⟩ := hK s hs; exact ⟨σ,hσ,hsσ,hcard⟩)
      intro σ hσ
      obtain ⟨τ,_,hστ,hτ,hconn⟩ := hK σ hσ.1
      have hσcard : σ.card=n+1 := hσ.2
      have he : σ=τ := Finset.eq_of_subset_of_card_le hστ (by omega)
      rw [he]
      exact hconn
    · intro v hv
      let p := pointProbability K ⟨v,hv⟩
      obtain ⟨h,i,hpi⟩ := hcover p (pointProbability_face K ⟨v,hv⟩)
      refine ⟨(h,i),?_⟩
      change centerDistance Γ hΓ K n (h • c i) v < t
      have he : p.coeff = v := pointProbability_coeff K ⟨v,hv⟩
      rw [← he, centerDistance_apply Γ hΓ K n _ _ (pointProbability_face K ⟨v,hv⟩)]
      rw [FinProbability.rho_comm n (h • c i) p]
      exact hpi.trans ht.1
    · intro i p hp q hq
      exact realizationDistance_center_triangle Γ hΓ K n (i.1 • c i.2) p hp q hq
  refine ⟨A,OrbitForms.refineFamily_equivariant d ht0 T hT,?_⟩
  intro k x v hv
  change OrbitForms.push k v ∈ P.val (k • x) ∩
    ⋃ i : H × C, D.spherePatch (BallOrbitForms.translatedPatch S K i.1 i.2)
      (BallOrbitForms.branches S i.1 i.2)
  have hv' : v ∈ P.val x ∩
    ⋃ i : H × C, D.spherePatch (BallOrbitForms.translatedPatch S K i.1 i.2)
      (BallOrbitForms.branches S i.1 i.2) := hv
  obtain ⟨hPv,hv''⟩ := hv'
  obtain ⟨i,hi'⟩ := Set.mem_iUnion.mp hv''
  have hsp (j : H × C) := sphere_eq_patch Γ hΓ rfl hn K hK hact hi c
    j.1 j.2 hR.le ht0 ht.2.le
  have hvK := (hsp i).symm ▸ hi'
  refine ⟨hP k x v hPv,Set.mem_iUnion.mpr ⟨(k*i.1,i.2),?_⟩⟩
  rw [← hsp (k*i.1,i.2)]
  refine ⟨space_push K hact k v hvK.1,?_⟩
  change centerDistance Γ hΓ K n ((k*i.1) • c i.2) (OrbitForms.push k v) = t
  rw [mul_smul,centerDistance_push K hact Γ hΓ hi n k (i.1 • c i.2) v hvK.1]
  exact hvK.2
end
variable {H Y X : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y]
  [Countable H] [Countable Y] [DecidableEq Y]
  [TopologicalSpace X] [CompactSpace X] [MulAction H X]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable [mY : MetricSpace Y] (hm : mY = graphMetric Γ hΓ)
variable {n : ℕ} (hn : 0<n) (K : PreAbstractSimplicialComplex Y)
variable (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
variable (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)
variable (hi : ∀ h : H, Isometry (fun y : Y => h • y))
include hm hn hK hact hi in
theorem exists_admissibleStep
    (F : Finset (Finset Y)) (hF : ∀ s ∈ F, s ∈ K.faces)
    (hrep : ∀ s ∈ K.faces, ∃ h : H, ∃ τ ∈ F, s = τ.map (MulAction.toPerm h).toEmbedding)
    (T : Cuts.SubdivisionFamily X (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (P : Cuts.MarkedFamily T) (hT : OrbitForms.Equivariant (H := H) T)
    (hP : OrbitForms.MarkedEquivariant (H := H) P)
    {R : ℝ} (hR : 0<R) :
    ∃ A : Cuts.AdmissibleStep (realizationDistance Γ hΓ K n) R T P,
      OrbitForms.Equivariant (H := H) A.next ∧
      OrbitForms.MarkedEquivariant (H := H) A.zero := by
  obtain ⟨C,_,hcov⟩ := exists_orbit_center_cover Γ hΓ hm hn K hi F hF hrep
    (by linarith : 0 < R/2)
  exact admissibleStep_of_center_cover Γ hΓ hm hn K hK hact hi T P hT hP
    (fun c : C => c.val) hR (by
      intro p hp
      obtain ⟨h,c,hc,hd⟩ := hcov p hp
      exact ⟨h,⟨c,hc⟩,hd⟩)
end Sparse.GraphGeometry
namespace Sparse.OrbitForms
open Set Finset
variable {H Y X : Type*} [Group H] [MulAction H Y] [TopologicalSpace X] [MulAction H X]
public structure MarkedPair (K : Geometry.SimplicialComplex ℝ (Y →₀ ℝ)) where
  T : Cuts.SubdivisionFamily X K
  P : Cuts.MarkedFamily T
  equivariant : Equivariant (H := H) T
  markedEquivariant : MarkedEquivariant (H := H) P
public structure SeparatingFiltration (K : Geometry.SimplicialComplex ℝ (Y →₀ ℝ))
    (ρ : (Y →₀ ℝ) → (Y →₀ ℝ) → ℝ) (R : ℝ) (n : ℕ) where
  pair : ℕ → MarkedPair (H := H) (X := X) K
  top : ∀ x, ((pair n).T.val x).complex = K
  top_space : ∀ x, (pair n).P.val x = K.space
  finer : ∀ i, i < n → ∀ x,
    Cuts.Refines (((pair i).T.val x).complex) (((pair (i+1)).T.val x).complex)
  nested : ∀ i, i < n → ∀ x, (pair i).P.val x ⊆ (pair (i+1)).P.val x
  drop : ∀ i, i < n → ∀ x,
    Cuts.DimensionDrop (((pair (i+1)).T.val x).complex) (((pair i).T.val x).complex)
      ((pair (i+1)).P.val x) ((pair i).P.val x)
  diameter : ∀ i, i < n → ∀ x,
    Cuts.ComponentDiameter ρ ((pair (i+1)).P.val x \ (pair i).P.val x) (2*R)
public def SeparatingFiltration.point {K : Geometry.SimplicialComplex ℝ (Y →₀ ℝ)}
    {ρ : (Y →₀ ℝ) → (Y →₀ ℝ) → ℝ} {R : ℝ} {n : ℕ}
    (Q : SeparatingFiltration (H := H) (X := X) K ρ R n) (x : X) :
    Cuts.PointFiltration K n where
  T := fun i => ((Q.pair i).T.val x).complex
  Z := fun i => (Q.pair i).P.val x
  top := Q.top x
  top_space := Q.top_space x
  marked := fun i _ => (Q.pair i).P.marked x
  finer := fun i hi => Q.finer i hi x
  nested := fun i hi => Q.nested i hi x
  drop := fun i hi => Q.drop i hi x
end Sparse.OrbitForms
namespace Sparse.GraphGeometry
open Set Finset
open scoped BassTrace.Sparse Classical
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
  [TopologicalSpace X] [MulAction H X]
variable (K : PreAbstractSimplicialComplex Y)
variable (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)
include hact in
lemma onFinsupp_faces_push (h : H) (s : Finset (Y →₀ ℝ))
    (hs : s ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces) :
    s.map (OrbitForms.push h).toEmbedding ∈
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces := by
  obtain ⟨t,ht,rfl⟩ := hs
  refine ⟨t.map (MulAction.toPerm h).toEmbedding,hact h t ht,?_⟩
  simp only [Finset.map_eq_image,Finset.image_image]
  congr 1
  funext y
  exact (Finsupp.domLCongr_single (R := ℝ) (MulAction.toPerm h) y (1 : ℝ)).symm
public def originalMarkedPair
    (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces) :
    OrbitForms.MarkedPair (H := H) (X := X)
    (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K) where
  T := {
    val := fun _ => Cuts.Subdivision.original _
    localConstancy := fun _ _ => IsLocallyConstant.of_constant _ (fun _ _ => rfl) }
  P := {
    val := fun _ => (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space
    marked := fun _ => Cuts.isMarked_space _
    localConstancy := fun _ _ => IsLocallyConstant.of_constant _ (fun _ _ => rfl) }
  equivariant := fun h _ s hs => onFinsupp_faces_push K hact h s hs
  markedEquivariant := fun h _ v hv => space_push K hact h v hv
variable [IsCancelSMul H Y] [Countable H] [Countable Y] [CompactSpace X]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable [mY : MetricSpace Y] (hm : mY = graphMetric Γ hΓ)
variable {n : ℕ} (hn : 0<n)
variable (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
variable (hi : ∀ h : H, Isometry (fun y : Y => h • y))
include hm hn hK hact hi in
theorem exists_separatingFiltration
    (F : Finset (Finset Y)) (hF : ∀ s ∈ F, s ∈ K.faces)
    (hrep : ∀ s ∈ K.faces, ∃ h : H, ∃ τ ∈ F, s = τ.map (MulAction.toPerm h).toEmbedding)
    {R : ℝ} (hR : 0<R) :
    Nonempty (OrbitForms.SeparatingFiltration (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
      (realizationDistance Γ hΓ K n) R n) := by
  let Z := Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K
  let Pair := OrbitForms.MarkedPair (H := H) (X := X) Z
  have hex (Q : Pair) := exists_admissibleStep Γ hΓ hm hn K hK hact hi F hF hrep
    Q.T Q.P Q.equivariant Q.markedEquivariant hR
  let step (Q : Pair) := (hex Q).choose
  have hstep (Q : Pair) := (hex Q).choose_spec
  let next : Pair → Pair := fun Q => {
    T := (step Q).next
    P := (step Q).zero
    equivariant := (hstep Q).1
    markedEquivariant := (hstep Q).2 }
  let seq : ℕ → Pair := Nat.rec (originalMarkedPair (X := X) K hact) (fun _ Q => next Q)
  have hseq (k : ℕ) : seq (k+1) = next (seq k) := rfl
  refine ⟨{
    pair := fun i => seq (n-i)
    top := ?_
    top_space := ?_
    finer := ?_
    nested := ?_
    drop := ?_
    diameter := ?_ }⟩
  · intro x
    change ((seq (n-n)).T.val x).complex = _
    rw [Nat.sub_self]
    rfl
  · intro x
    change (seq (n-n)).P.val x = _
    rw [Nat.sub_self]
    rfl
  · intro i hi' x
    rw [show n-i=(n-(i+1))+1 by omega,hseq]
    exact (step (seq (n-(i+1)))).finer x
  · intro i hi' x
    rw [show n-i=(n-(i+1))+1 by omega,hseq]
    exact (step (seq (n-(i+1)))).subset x
  · intro i hi' x
    rw [show n-i=(n-(i+1))+1 by omega,hseq]
    exact (step (seq (n-(i+1)))).dimensionDrop x
  · intro i hi' x
    rw [show n-i=(n-(i+1))+1 by omega,hseq]
    exact (step (seq (n-(i+1)))).diameter x
end Sparse.GraphGeometry
end BassTrace
end
end OAI
end Mod_AdmissibleCuts

section Mod_SimplexVolume
namespace OAI
namespace BassTrace.Sparse
open MeasureTheory Set
open scoped ENNReal
public def standardSolidSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}
public def l1UnitPolytope (n : ℕ) : Set (Fin n → ℝ) := {x | ∑ i, |x i| ≤ 1}
public def signReflection {n : ℕ} (ε : Fin n → Bool) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if ε i then x i else -x i
public def signChamber {n : ℕ} (ε : Fin n → Bool) : Set (Fin n → ℝ) :=
  signReflection ε ⁻¹' standardSolidSimplex n
lemma measurableSet_standardSolidSimplex (n : ℕ) :
    MeasurableSet (standardSolidSimplex n) := by
  change MeasurableSet ({x : Fin n → ℝ | ∀ i, 0 ≤ x i} ∩ {x | ∑ i, x i ≤ 1})
  apply MeasurableSet.inter
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      (show MeasurableSet {x : Fin n → ℝ | 0 ≤ x i} from
        measurableSet_le measurable_const (measurable_pi_apply i))
  · exact measurableSet_le (by fun_prop) measurable_const
lemma signReflection_measurePreserving {n : ℕ} (ε : Fin n → Bool) :
    MeasurePreserving (signReflection ε) := by
  unfold signReflection
  apply volume_preserving_pi (f := fun i t => if ε i then t else -t)
  intro i
  cases h : ε i
  · simpa only [h, Bool.false_eq_true, ↓reduceIte] using
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  · simp only [↓reduceIte]
    exact MeasurePreserving.id (volume : Measure ℝ)
lemma measurableSet_signChamber {n : ℕ} (ε : Fin n → Bool) :
    MeasurableSet (signChamber ε) :=
  (signReflection_measurePreserving ε).measurable (measurableSet_standardSolidSimplex n)
lemma volume_signChamber {n : ℕ} (ε : Fin n → Bool) :
    volume (signChamber ε) = volume (standardSolidSimplex n) :=
  (signReflection_measurePreserving ε).measure_preimage
    (measurableSet_standardSolidSimplex n).nullMeasurableSet
lemma signChamber_mem_iff {n : ℕ} (ε : Fin n → Bool) (x : Fin n → ℝ) :
    x ∈ signChamber ε ↔
      (∀ i, if ε i then 0 ≤ x i else x i ≤ 0) ∧ x ∈ l1UnitPolytope n := by
  change ((∀ i, 0 ≤ if ε i then x i else -x i) ∧
    ∑ i, (if ε i then x i else -x i) ≤ 1) ↔ _
  have hcond : (∀ i, 0 ≤ if ε i then x i else -x i) ↔
      (∀ i, if ε i then 0 ≤ x i else x i ≤ 0) := by
    apply forall_congr'
    intro i
    cases ε i <;> simp
  rw [hcond]
  constructor
  · rintro ⟨h,hx⟩
    refine ⟨h,?_⟩
    change ∑ i, |x i| ≤ 1
    convert hx using 1
    apply Finset.sum_congr rfl
    intro i _
    have hi := h i
    cases he : ε i <;> simp only [he, ↓reduceIte] at hi ⊢
    · exact abs_of_nonpos hi
    · exact abs_of_nonneg hi
  · rintro ⟨h,hx⟩
    refine ⟨h,?_⟩
    change ∑ i, |x i| ≤ 1 at hx
    convert hx using 1
    apply Finset.sum_congr rfl
    intro i _
    have hi := h i
    cases he : ε i <;> simp only [he, ↓reduceIte] at hi ⊢
    · exact (abs_of_nonpos hi).symm
    · exact (abs_of_nonneg hi).symm
lemma union_signChamber (n : ℕ) :
    (⋃ ε : Fin n → Bool, signChamber ε) = l1UnitPolytope n := by
  classical
  ext x
  simp only [mem_iUnion,signChamber_mem_iff]
  constructor
  · rintro ⟨ε,_,hx⟩
    exact hx
  · intro hx
    refine ⟨fun i => decide (0 ≤ x i),?_,hx⟩
    intro i
    by_cases hi : 0 ≤ x i
    · simp [hi]
    · simp [hi, (not_le.mp hi).le]
lemma signChamber_aedisjoint {n : ℕ} :
    Pairwise (fun ε η : Fin n → Bool =>
      AEDisjoint (volume : Measure (Fin n → ℝ)) (signChamber ε) (signChamber η)) := by
  intro ε η hne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  change volume (signChamber ε ∩ signChamber η) = 0
  apply measure_mono_null (t := {x | x i = 0})
  · intro x hx
    have hε := ((signChamber_mem_iff ε x).mp hx.1).1 i
    have hη := ((signChamber_mem_iff η x).mp hx.2).1 i
    cases he : ε i <;> cases hh : η i <;> simp_all <;> linarith
  · exact Measure.pi_hyperplane (fun _ : Fin n => (volume : Measure ℝ)) i 0
lemma volume_l1UnitPolytope (n : ℕ) :
    volume (l1UnitPolytope n) = ENNReal.ofReal ((2 : ℝ)^n / n.factorial) := by
  cases n with
  | zero =>
    have he : l1UnitPolytope 0 = Set.univ := by ext x; simp [l1UnitPolytope]
    rw [he, Measure.volume_pi_eq_dirac (fun i : Fin 0 => Fin.elim0 i)]
    simp
  | succ n =>
    have h := volume_sum_rpow_le (Fin (n+1)) (p := 1) (by norm_num) 1
    norm_num only [div_one, Real.rpow_one, Fintype.card_fin, ENNReal.ofReal_one,
      one_pow,one_mul] at h
    rw [Real.Gamma_two, mul_one, Real.Gamma_nat_eq_factorial] at h
    exact h
theorem volume_standardSolidSimplex (n : ℕ) :
    volume (standardSolidSimplex n) = ENNReal.ofReal (1 / (n.factorial : ℝ)) := by
  have hsum := measure_iUnion₀ (signChamber_aedisjoint (n := n))
    (fun ε => (measurableSet_signChamber ε).nullMeasurableSet)
  rw [union_signChamber, volume_l1UnitPolytope] at hsum
  simp only [volume_signChamber,tsum_fintype,Finset.sum_const,Finset.card_univ,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat] at hsum
  have hc : (2 : ℝ≥0∞)^n ≠ 0 := by positivity
  have hf : (2 : ℝ≥0∞)^n ≠ ⊤ := by finiteness
  apply (ENNReal.mul_right_inj hc hf).mp
  rw [← hsum]
  conv_rhs => rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num]
  rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring
end BassTrace.Sparse
end OAI
end Mod_SimplexVolume

section Mod_TreeDeterminants
namespace OAI
namespace BassTrace.Sparse
section
open SimpleGraph
public noncomputable def treeEdgeEquiv {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
    (hΓ : Γ.IsTree) : Fin n ≃ Γ.edgeSet := by
  classical
  apply Fintype.equivOfCardEq
  have h := hΓ.card_edgeFinset
  rw [Γ.edgeFinset_card, Fintype.card_fin] at h
  simp only [Fintype.card_fin]
  omega
public def rootCoordinate {n : ℕ} (v : Fin (n+1)) : Fin n → ℤ :=
  fun i => if i.succ=v then 1 else 0
lemma rootCoordinate_zero (n : ℕ) : rootCoordinate (0 : Fin (n+1)) = 0 := by
  ext i
  simp [rootCoordinate]
lemma rootCoordinate_succ {n : ℕ} (v : Fin n) :
    rootCoordinate v.succ = Pi.single v 1 := by
  ext i
  simp [rootCoordinate,Pi.single_apply,eq_comm]
public noncomputable def treeIncidence {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
    (hΓ : Γ.IsTree) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
  rootCoordinate ((treeEdgeEquiv Γ hΓ j).val.out.1) i -
  rootCoordinate ((treeEdgeEquiv Γ hΓ j).val.out.2) i
lemma adjacent_difference_mem_span {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
    (hΓ : Γ.IsTree) {u v : Fin (n+1)} (huv : Γ.Adj u v) :
    rootCoordinate u - rootCoordinate v ∈
      Submodule.span ℤ (Set.range (treeIncidence Γ hΓ).col) := by
  classical
  let e : Γ.edgeSet := ⟨s(u,v),huv⟩
  let j := (treeEdgeEquiv Γ hΓ).symm e
  have hj : treeEdgeEquiv Γ hΓ j = e := (treeEdgeEquiv Γ hΓ).apply_symm_apply e
  have hc := Submodule.subset_span (R := ℤ) (Set.mem_range_self
    (f := (treeIncidence Γ hΓ).col) j)
  have he : s(e.val.out.1,e.val.out.2) = s(u,v) := e.val.out_eq
  rcases Sym2.eq_iff.mp he with h | h
  · have heq : rootCoordinate u - rootCoordinate v = (treeIncidence Γ hΓ).col j := by
      ext i
      simp [Matrix.col,treeIncidence,hj,h.1,h.2]
    rw [heq]
    exact hc
  · have heq : rootCoordinate u - rootCoordinate v = -(treeIncidence Γ hΓ).col j := by
      ext i
      simp [Matrix.col,treeIncidence,hj,h.1,h.2]
    rw [heq]
    exact Submodule.neg_mem _ hc
lemma walk_difference_mem_span {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
    (hΓ : Γ.IsTree) {u v : Fin (n+1)} (p : Γ.Walk u v) :
    rootCoordinate u - rootCoordinate v ∈
      Submodule.span ℤ (Set.range (treeIncidence Γ hΓ).col) := by
  induction p with
  | nil => simp
  | @cons u v w huv p ih =>
    have h := Submodule.add_mem _ (adjacent_difference_mem_span Γ hΓ huv) ih
    convert h using 1
    abel
lemma treeIncidence_span {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
    (hΓ : Γ.IsTree) : Submodule.span ℤ (Set.range (treeIncidence Γ hΓ).col) = ⊤ := by
  classical
  apply Submodule.eq_top_iff'.mpr
  intro x
  have hsingle (i : Fin n) : Pi.single i (1 : ℤ) ∈
      Submodule.span ℤ (Set.range (treeIncidence Γ hΓ).col) := by
    obtain ⟨p⟩ := hΓ.connected.preconnected i.succ 0
    simpa only [rootCoordinate_zero,sub_zero,rootCoordinate_succ] using
      walk_difference_mem_span Γ hΓ p
  have hx : x = ∑ i, x i • Pi.single i (1 : ℤ) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [hx]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ (x i) (hsingle i))
theorem treeIncidence_isUnit_det {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
    (hΓ : Γ.IsTree) : IsUnit (treeIncidence Γ hΓ).det := by
  classical
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  apply (LinearMap.range_eq_top (f := (treeIncidence Γ hΓ).mulVecLin)).mp
  rw [Matrix.range_mulVecLin,treeIncidence_span]
theorem treeIncidence_abs_real_det {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
    (hΓ : Γ.IsTree) : |((treeIncidence Γ hΓ).map (Int.castRingHom ℝ)).det| = 1 := by
  classical
  change |((treeIncidence Γ hΓ).map (fun x => (x : ℝ))).det| = 1
  rw [← Int.cast_det]
  rcases Int.isUnit_iff.mp (treeIncidence_isUnit_det Γ hΓ) with h | h <;> simp [h]
open MeasureTheory Set
public noncomputable def realTreeIncidence {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
    (hΓ : Γ.IsTree) : Matrix (Fin n) (Fin n) ℝ :=
  (treeIncidence Γ hΓ).map (Int.castRingHom ℝ)
lemma realTreeIncidence_det_ne_zero {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
    (hΓ : Γ.IsTree) : (realTreeIncidence Γ hΓ).det ≠ 0 := by
  intro h
  have hh := treeIncidence_abs_real_det Γ hΓ
  change |(realTreeIncidence Γ hΓ).det| = 1 at hh
  rw [h,abs_zero] at hh
  exact zero_ne_one hh
theorem treeChart_measurePreserving {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
    (hΓ : Γ.IsTree) : MeasurePreserving (Matrix.toLin' (realTreeIncidence Γ hΓ)) := by
  refine ⟨(Matrix.toLin' (realTreeIncidence Γ hΓ)).continuous_of_finiteDimensional.measurable,?_⟩
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (realTreeIncidence_det_ne_zero Γ hΓ)]
  have hh := treeIncidence_abs_real_det Γ hΓ
  change |(realTreeIncidence Γ hΓ).det| = 1 at hh
  rw [abs_inv,hh,inv_one,ENNReal.ofReal_one,one_smul]
public noncomputable def treeGradient {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
    (hΓ : Γ.IsTree) (ℓ : Fin (n+1) → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j =>
    (ℓ ((treeEdgeEquiv Γ hΓ j).val.out.1) - ℓ ((treeEdgeEquiv Γ hΓ j).val.out.2)) /
      Real.sqrt n)
lemma treeGradient_norm_le_one {n : ℕ} (hn : 0 < n)
    (Γ : SimpleGraph (Fin (n+1))) (hΓ : Γ.IsTree) (ℓ : Fin (n+1) → ℝ)
    (hℓ : ∀ u v, Γ.Adj u v → |ℓ u - ℓ v| ≤ 1) :
    ‖treeGradient Γ hΓ ℓ‖ ≤ 1 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    ∑ i, ((treeGradient Γ hΓ ℓ).ofLp i)^2 ≤ ∑ _i : Fin n, (1 : ℝ) / n := by
      apply Finset.sum_le_sum
      intro j _
      dsimp [treeGradient]
      rw [div_pow,Real.sq_sqrt hnR.le]
      apply div_le_div_of_nonneg_right _ hnR.le
      have hj := hℓ ((treeEdgeEquiv Γ hΓ j).val.out.1)
        ((treeEdgeEquiv Γ hΓ j).val.out.2)
        (by
          change s((treeEdgeEquiv Γ hΓ j).val.out.1,
            (treeEdgeEquiv Γ hΓ j).val.out.2) ∈ Γ.edgeSet
          have he : s((treeEdgeEquiv Γ hΓ j).val.out.1,
            (treeEdgeEquiv Γ hΓ j).val.out.2) = (treeEdgeEquiv Γ hΓ j).val :=
              (treeEdgeEquiv Γ hΓ j).val.out_eq
          rw [he]
          exact (treeEdgeEquiv Γ hΓ j).property)
      simpa only [sq_abs,one_pow] using
        (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hj
    _ = 1^2 := by simp [ne_of_gt hnR]
lemma rootCoordinate_potential {n : ℕ} (ℓ : Fin (n+1) → ℝ) (v : Fin (n+1)) :
    (∑ i, (ℓ i.succ - ℓ 0) * (rootCoordinate v i : ℝ)) = ℓ v - ℓ 0 := by
  induction v using Fin.cases with
  | zero => simp [rootCoordinate_zero]
  | succ v => simp [rootCoordinate_succ,Pi.single_apply]
lemma treeChart_potential {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
    (hΓ : Γ.IsTree) (ℓ : Fin (n+1) → ℝ) (x : Fin n → ℝ) :
    (∑ i, (ℓ i.succ - ℓ 0) * ((Matrix.toLin' (realTreeIncidence Γ hΓ)) x) i) /
      Real.sqrt n =
    ∑ j, (treeGradient Γ hΓ ℓ).ofLp j * x j := by
  simp only [Matrix.toLin'_apply,Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [realTreeIncidence,Matrix.map_apply,treeIncidence,map_sub]
  have hcol (j : Fin n) :
      (∑ i, (ℓ i.succ - ℓ 0) *
        (((rootCoordinate ((treeEdgeEquiv Γ hΓ j).val.out.1) i : ℝ) -
          (rootCoordinate ((treeEdgeEquiv Γ hΓ j).val.out.2) i : ℝ)) * x j)) =
      (ℓ ((treeEdgeEquiv Γ hΓ j).val.out.1) -
        ℓ ((treeEdgeEquiv Γ hΓ j).val.out.2)) * x j := by
    simp only [← mul_assoc,← Finset.sum_mul,mul_sub,Finset.sum_sub_distrib,
      rootCoordinate_potential]
    ring
  change (∑ j, ∑ i, (ℓ i.succ - ℓ 0) *
    (((rootCoordinate ((treeEdgeEquiv Γ hΓ j).val.out.1) i : ℝ) -
      (rootCoordinate ((treeEdgeEquiv Γ hΓ j).val.out.2) i : ℝ)) * x j)) /
        Real.sqrt n = _
  simp_rw [hcol]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  dsimp [treeGradient]
  ring
public noncomputable def treeSolidSimplex {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
    (hΓ : Γ.IsTree) : Set (Fin n → ℝ) :=
  (Matrix.toLin' (realTreeIncidence Γ hΓ)) ⁻¹' standardSolidSimplex n
lemma treeSolidSimplex_volume {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
    (hΓ : Γ.IsTree) : volume (treeSolidSimplex Γ hΓ) =
      ENNReal.ofReal (1 / (n.factorial : ℝ)) := by
  rw [treeSolidSimplex, (treeChart_measurePreserving Γ hΓ).measure_preimage
    (measurableSet_standardSolidSimplex n).nullMeasurableSet,
    volume_standardSolidSimplex]
end
open MeasureTheory Set Finset
open scoped ENNReal
noncomputable section
public def barycentricParam {n : ℕ} (x : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.cases (1-∑ i, x i) x
@[simp] lemma barycentricParam_zero {n : ℕ} (x : Fin n → ℝ) :
    barycentricParam x 0 = 1-∑ i, x i := rfl
@[simp] lemma barycentricParam_succ {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    barycentricParam x i.succ = x i := rfl
lemma sum_barycentricParam {n : ℕ} (x : Fin n → ℝ) :
    ∑ i, barycentricParam x i = 1 := by
  rw [Fin.sum_univ_succ]
  simp
lemma barycentricParam_injective (n : ℕ) :
    Function.Injective (@barycentricParam n) := by
  intro x y h
  funext i
  exact congrFun h i.succ
lemma range_barycentricParam (n : ℕ) :
    Set.range (@barycentricParam n) = {p | ∑ i, p i = 1} := by
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    exact sum_barycentricParam x
  · intro hp
    refine ⟨fun i => p i.succ,?_⟩
    funext v
    induction v using Fin.cases with
    | zero =>
      change 1 - ∑ i : Fin n, p i.succ = p 0
      change ∑ i, p i = 1 at hp
      rw [Fin.sum_univ_succ] at hp
      linarith
    | succ v => rfl
lemma continuous_barycentricParam (n : ℕ) : Continuous (@barycentricParam n) := by
  apply continuous_pi
  intro i
  induction i using Fin.cases with
  | zero => exact continuous_const.sub (continuous_finsetSum _ fun _ _ => continuous_apply _)
  | succ i => exact continuous_apply i
public def treeParam {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
    (x : EuclideanSpace ℝ (Fin n)) : Fin (n+1) → ℝ :=
  barycentricParam (Matrix.toLin' (realTreeIncidence T hT) x.ofLp)
lemma treeParam_injective {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree) :
    Function.Injective (treeParam T hT) := by
  intro x y h
  apply WithLp.ofLp_injective
  have he := barycentricParam_injective n h
  apply Matrix.mulVec_injective_iff_isUnit.mpr _ he
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (realTreeIncidence_det_ne_zero T hT))
lemma range_treeParam {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree) :
    Set.range (treeParam T hT) = {p | ∑ i, p i = 1} := by
  have hsurj : Function.Surjective (fun x : EuclideanSpace ℝ (Fin n) =>
      Matrix.toLin' (realTreeIncidence T hT) x.ofLp) := by
    apply Function.Surjective.comp _ (WithLp.ofLp_surjective 2)
    exact Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (realTreeIncidence_det_ne_zero T hT)))
  rw [← range_barycentricParam n]
  exact hsurj.range_comp _
lemma continuous_treeParam {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree) :
    Continuous (treeParam T hT) :=
  (continuous_barycentricParam n).comp
    ((Matrix.toLin' (realTreeIncidence T hT)).continuous_of_finiteDimensional.comp (PiLp.continuous_ofLp _ _))
public def treeArea {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
    (j : ℕ) (Q : Set (Fin (n+1) → ℝ)) : ℝ≥0∞ :=
  μHE[j] ((treeParam T hT) ⁻¹' Q)
lemma treeArea_mono {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
    (j : ℕ) {Q W : Set (Fin (n+1) → ℝ)} (h : Q ⊆ W) :
    treeArea T hT j Q ≤ treeArea T hT j W := measure_mono (Set.preimage_mono h)
lemma treeArea_union {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
    (j : ℕ) {Q W : Set (Fin (n+1) → ℝ)} (hW : MeasurableSet W) (hdisj : Disjoint Q W) :
    treeArea T hT j (Q ∪ W) = treeArea T hT j Q + treeArea T hT j W := by
  exact measure_union (hdisj.preimage _) ((continuous_treeParam T hT).measurable hW)
public def fullBarycentricSimplex (n : ℕ) : Set (Fin (n+1) → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}
lemma barycentricParam_mem_simplex {n : ℕ} (x : Fin n → ℝ) :
    barycentricParam x ∈ fullBarycentricSimplex n ↔ x ∈ standardSolidSimplex n := by
  simp only [fullBarycentricSimplex,Set.mem_ofPred_eq,sum_barycentricParam,and_true]
  constructor
  · intro h
    exact ⟨fun i => h i.succ,by have hh := h 0; dsimp at hh; linarith⟩
  · rintro ⟨hx,hs⟩ i
    induction i using Fin.cases with
    | zero => change 0 ≤ 1-∑ i,x i; linarith
    | succ i => exact hx i
lemma treeArea_top_simplex {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree) :
    treeArea T hT n (fullBarycentricSimplex n) = ENNReal.ofReal (1/(n.factorial : ℝ)) := by
  have he : (treeParam T hT) ⁻¹' fullBarycentricSimplex n =
      WithLp.ofLp ⁻¹' treeSolidSimplex T hT := by
    ext x
    exact barycentricParam_mem_simplex _
  rw [treeArea,he,EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  rw [(PiLp.volume_preserving_ofLp (Fin n)).measure_preimage]
  · exact treeSolidSimplex_volume T hT
  · exact ((measurableSet_standardSolidSimplex n).preimage
      (Matrix.toLin' (realTreeIncidence T hT)).continuous_of_finiteDimensional.measurable).nullMeasurableSet
lemma hausdorff_zero_eq_count {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] (Q : Set E) : μH[0] Q = Measure.count Q := by
  classical
  have hf (s : Finset E) : μH[0] (s : Set E) = (s.card : ℝ≥0∞) := by
    rw [← sum_measure_singleton]
    simp
  by_cases hQ : Q.Finite
  · rw [← hQ.coe_toFinset,hf,Measure.count_apply_finset]
  · rw [Measure.count_apply_infinite hQ]
    apply top_unique
    apply le_of_tendsto' ENNReal.tendsto_nat_nhds_top
    intro n
    obtain ⟨s,hs,hcard⟩ := Set.Infinite.exists_subset_card_eq hQ n
    calc
      (n : ℝ≥0∞) = μH[0] (s : Set E) := by rw [hf,hcard]
      _ ≤ μH[0] Q := measure_mono hs
lemma treeArea_zero {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
    (Q : Set (Fin (n+1) → ℝ)) (hQ : Q ⊆ {p | ∑ i, p i=1}) :
    treeArea T hT 0 Q = Measure.count Q := by
  rw [treeArea,Measure.euclideanHausdorffMeasure_zero,hausdorff_zero_eq_count]
  rw [← Measure.count_injective_image (treeParam_injective T hT)]
  rw [Set.image_preimage_eq_inter_range,range_treeParam,Set.inter_eq_self_of_subset_left hQ]
public def SpanningTree {n : ℕ} (Γ : SimpleGraph (Fin (n+1))) :=
  {T : SimpleGraph (Fin (n+1)) // T ≤ Γ ∧ T.IsTree}
public instance {n : ℕ} (Γ : SimpleGraph (Fin (n+1))) : Fintype (SpanningTree Γ) := by
  classical
  unfold SpanningTree
  infer_instance
lemma nonempty_spanningTree {n : ℕ} {Γ : SimpleGraph (Fin (n+1))} (hΓ : Γ.Connected) :
    Nonempty (SpanningTree Γ) := by
  obtain ⟨T,hT,hTree⟩ := hΓ.exists_isTree_le
  exact ⟨⟨T,hT,hTree⟩⟩
public def simplexArea {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
    (j : ℕ) (Q : Set (Fin (n+1) → ℝ)) : ℝ≥0∞ :=
  (∑ T : SpanningTree Γ, treeArea T.val T.property.2 j Q) / Fintype.card (SpanningTree Γ)
lemma simplexArea_mono {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
    (j : ℕ) {Q W : Set (Fin (n+1) → ℝ)} (h : Q ⊆ W) :
    simplexArea Γ j Q ≤ simplexArea Γ j W := by
  apply ENNReal.div_le_div_right
  exact Finset.sum_le_sum fun T _ => treeArea_mono T.val T.property.2 j h
lemma simplexArea_top_simplex {n : ℕ} (Γ : SimpleGraph (Fin (n+1))) (hΓ : Γ.Connected) :
    simplexArea Γ n (fullBarycentricSimplex n) = ENNReal.ofReal (1/(n.factorial : ℝ)) := by
  let := nonempty_spanningTree hΓ
  simp only [simplexArea,treeArea_top_simplex,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [mul_comm]; exact ENNReal.mul_div_cancel_right (by exact_mod_cast Fintype.card_ne_zero) (by finiteness)
lemma simplexArea_zero {n : ℕ} (Γ : SimpleGraph (Fin (n+1))) (hΓ : Γ.Connected)
    (Q : Set (Fin (n+1) → ℝ)) (hQ : Q ⊆ {p | ∑ i, p i=1}) :
    simplexArea Γ 0 Q = Measure.count Q := by
  let := nonempty_spanningTree hΓ
  simp only [simplexArea,treeArea_zero _ _ Q hQ,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [mul_comm]; exact ENNReal.mul_div_cancel_right (by exact_mod_cast Fintype.card_ne_zero) (by finiteness)
end
end BassTrace.Sparse
end OAI
end Mod_TreeDeterminants

section Mod_TreeArea
namespace OAI
noncomputable section
namespace BassTrace.Sparse
open MeasureTheory Set Finset
open scoped ENNReal
section
public def treeMatrixEquiv {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree) :
    (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  LinearEquiv.ofBijective (Matrix.toLin' (realTreeIncidence T hT))
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (realTreeIncidence_det_ne_zero T hT))),
     Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (realTreeIncidence_det_ne_zero T hT)))⟩
public def independentCoordinates (n : ℕ) : (Fin (n+1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun p := fun i => p i.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
public def treeCoordinates {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree) :
    (Fin (n+1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp
    ((treeMatrixEquiv T hT).symm.toLinearMap.comp (independentCoordinates n))
@[simp] lemma treeCoordinates_treeParam {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
    (x : EuclideanSpace ℝ (Fin n)) : treeCoordinates T hT (treeParam T hT x) = x := by
  change (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
    ((treeMatrixEquiv T hT).symm ((treeMatrixEquiv T hT) x.ofLp)) = x
  simp
lemma treeParam_treeCoordinates {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
    (p : Fin (n+1) → ℝ) (hp : ∑ i,p i=1) : treeParam T hT (treeCoordinates T hT p) = p := by
  obtain ⟨x,rfl⟩ := (show p ∈ Set.range (treeParam T hT) by rw [range_treeParam]; exact hp)
  rw [treeCoordinates_treeParam]
lemma treeParam_preimage_eq_image {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
    (Q : Set (Fin (n+1) → ℝ)) (hQ : Q ⊆ {p | ∑ i,p i=1}) :
    treeParam T hT ⁻¹' Q = treeCoordinates T hT '' Q := by
  ext x
  constructor
  · intro hx
    exact ⟨treeParam T hT x,hx,treeCoordinates_treeParam T hT x⟩
  · rintro ⟨p,hp,rfl⟩
    simpa only [Set.mem_preimage,treeParam_treeCoordinates T hT p (hQ hp)] using hp
lemma convex_sum_one (n : ℕ) : Convex ℝ {p : Fin (n+1) → ℝ | ∑ i,p i=1} := by
  intro x hx y hy a b _ _ hab
  change ∑ i,(a • x + b • y) i = 1
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  change ∑ i,x i=1 at hx
  change ∑ i,y i=1 at hy
  rw [hx,hy]
  simpa using hab
lemma treeParam_preimage_simplex {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
    (s : Finset (Fin (n+1) → ℝ)) (hs : ∀ p ∈ s, ∑ i,p i=1) :
    treeParam T hT ⁻¹' convexHull ℝ (s : Set (Fin (n+1) → ℝ)) =
      convexHull ℝ (treeCoordinates T hT '' (s : Set (Fin (n+1) → ℝ))) := by
  rw [treeParam_preimage_eq_image T hT _ (convexHull_min (by exact hs) (convex_sum_one n))]
  exact (treeCoordinates T hT).toAffineMap.image_convexHull _
end
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma euclideanArea_eq_zero_of_dimH_lt {Q : Set E} {d : ℕ}
    (h : dimH Q < (d : ℝ≥0∞)) : μHE[d] Q = 0 := by
  have hh : μH[(d : ℝ)] Q = 0 := by
    apply hausdorffMeasure_of_dimH_lt (d := (d : NNReal))
    simpa using h
  rw [Measure.euclideanHausdorffMeasure_def,Measure.smul_apply,hh,smul_zero]
lemma euclideanArea_simplex_eq_zero (s : Finset E) {d : ℕ} (hsd : s.card ≤ d) :
    μHE[d] (convexHull ℝ (s : Set E)) = 0 := by
  classical
  by_cases hs : s.Nonempty
  · have hpos : 0 < s.card := Finset.card_pos.mpr hs
    have hc : Fintype.card s = (s.card-1)+1 := by
      rw [Fintype.card_coe]
      have h := Finset.card_pos.mpr hs
      omega
    have hr := finrank_vectorSpan_range_le ℝ ((↑) : s → E) hc
    rw [Subtype.range_coe_subtype] at hr
    change Module.finrank ℝ (vectorSpan ℝ (s : Set E)) ≤ s.card-1 at hr
    apply euclideanArea_eq_zero_of_dimH_lt
    rw [Real.Convex.dimH_eq_finrank_vectorSpan (convex_convexHull ℝ (s : Set E))
      (convexHull_nonempty_iff.mpr (Finset.coe_nonempty.mpr hs))]
    have hspan : vectorSpan ℝ (convexHull ℝ (s : Set E)) = vectorSpan ℝ (s : Set E) := by
      rw [← direction_affineSpan, affineSpan_convexHull,direction_affineSpan]
    rw [hspan]
    exact_mod_cast (show Module.finrank ℝ (vectorSpan ℝ (s : Set E)) < d by omega)
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [he]
lemma euclideanArea_simplex_lt_top (s : Finset E) {d : ℕ} (hsd : s.card ≤ d+1) :
    μHE[d] (convexHull ℝ (s : Set E)) < ∞ := by
  classical
  by_cases hs : s.Nonempty
  · let Q := convexHull ℝ (s : Set E)
    let W := vectorSpan ℝ Q
    have hspan : W = vectorSpan ℝ (s : Set E) := by
      dsimp [W,Q]
      rw [← direction_affineSpan,affineSpan_convexHull,direction_affineSpan]
    have hdim : Module.finrank ℝ W ≤ d := by
      rw [hspan]
      have hc : Fintype.card s = (s.card-1)+1 := by
        rw [Fintype.card_coe]
        have := Finset.card_pos.mpr hs
        omega
      have hr := finrank_vectorSpan_range_le ℝ ((↑) : s → E) hc
      rw [Subtype.range_coe_subtype] at hr
      exact hr.trans (by omega)
    have hQcv : Convex ℝ Q := convex_convexHull ℝ _
    have hQne : Q.Nonempty := convexHull_nonempty_iff.mpr (Finset.coe_nonempty.mpr hs)
    rcases lt_or_eq_of_le hdim with hlt|heq
    · rw [euclideanArea_eq_zero_of_dimH_lt (by
        rw [Real.Convex.dimH_eq_finrank_vectorSpan hQcv hQne]
        exact_mod_cast hlt)]
      exact ENNReal.zero_lt_top
    · obtain ⟨c,hc⟩ := hQne
      let f : W → E := fun w => (w : E)+c
      have hf : Isometry f := by
        apply Isometry.of_dist_eq
        intro u v
        simp only [f,dist_add_right,Subtype.dist_eq]
      have hQr : Q ⊆ Set.range f := by
        intro p hp
        refine ⟨⟨p-c,vsub_mem_vectorSpan ℝ hp hc⟩,?_⟩
        dsimp [f]
        abel
      have hcompact : IsCompact (f ⁻¹' Q) :=
        hf.isClosedEmbedding.isCompact_preimage (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
      have hh := hf.euclideanHausdorffMeasure_preimage (d := d) Q
      rw [Set.inter_eq_self_of_subset_left hQr] at hh
      rw [← hh,← heq,InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
      exact hcompact.measure_lt_top
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [he]
lemma treeArea_simplex_lt_top {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
    (s : Finset (Fin (n+1) → ℝ)) (hs : ∀ p ∈ s, ∑ i,p i=1)
    {j : ℕ} (hc : s.card ≤ j+1) :
    treeArea T hT j (convexHull ℝ (s : Set (Fin (n+1) → ℝ))) < ∞ := by
  classical
  unfold treeArea
  rw [treeParam_preimage_simplex T hT s hs]
  rw [← Finset.coe_image]
  exact euclideanArea_simplex_lt_top _ ((Finset.card_image_le).trans hc)
lemma treeArea_simplex_eq_zero {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
    (s : Finset (Fin (n+1) → ℝ)) (hs : ∀ p ∈ s, ∑ i,p i=1)
    {j : ℕ} (hc : s.card ≤ j) :
    treeArea T hT j (convexHull ℝ (s : Set (Fin (n+1) → ℝ))) = 0 := by
  classical
  unfold treeArea
  rw [treeParam_preimage_simplex T hT s hs]
  rw [← Finset.coe_image]
  exact euclideanArea_simplex_eq_zero _ ((Finset.card_image_le).trans hc)
lemma simplexArea_simplex_lt_top {n : ℕ} (Γ : SimpleGraph (Fin (n+1))) (hΓ : Γ.Connected)
    (s : Finset (Fin (n+1) → ℝ)) (hs : ∀ p ∈ s, ∑ i,p i=1)
    {j : ℕ} (hc : s.card ≤ j+1) :
    simplexArea Γ j (convexHull ℝ (s : Set (Fin (n+1) → ℝ))) < ∞ := by
  classical
  let := nonempty_spanningTree hΓ
  unfold simplexArea
  apply ENNReal.div_lt_top
  · exact ne_of_lt (ENNReal.sum_lt_top.mpr fun T _ => treeArea_simplex_lt_top T.val T.property.2 s hs hc)
  · exact_mod_cast Fintype.card_ne_zero
lemma simplexArea_simplex_eq_zero {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
    (s : Finset (Fin (n+1) → ℝ)) (hs : ∀ p ∈ s, ∑ i,p i=1)
    {j : ℕ} (hc : s.card ≤ j) :
    simplexArea Γ j (convexHull ℝ (s : Set (Fin (n+1) → ℝ))) = 0 := by
  classical
  simp only [simplexArea, treeArea_simplex_eq_zero _ _ s hs hc, Finset.sum_const_zero,
    ENNReal.zero_div]
lemma treeArea_iUnion_le {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
    {I : Type*} (s : Finset I) (Q : I → Set (Fin (n+1) → ℝ)) (j : ℕ) :
    treeArea T hT j (⋃ i ∈ s, Q i) ≤ ∑ i ∈ s, treeArea T hT j (Q i) := by
  simp only [treeArea,Set.preimage_iUnion]
  exact measure_biUnion_finset_le s _
lemma treeArea_polyhedral_lt_top {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
    (F : Finset (Finset (Fin (n+1) → ℝ))) {j : ℕ}
    (hs : ∀ s ∈ F, ∀ p ∈ s, ∑ i,p i=1) (hc : ∀ s ∈ F, s.card ≤ j+1)
    {Q : Set (Fin (n+1) → ℝ)}
    (hQ : Q ⊆ ⋃ s ∈ F, convexHull ℝ (s : Set (Fin (n+1) → ℝ))) :
    treeArea T hT j Q < ∞ := by
  exact lt_of_le_of_lt ((treeArea_mono T hT j hQ).trans (treeArea_iUnion_le T hT F _ j))
    (ENNReal.sum_lt_top.mpr fun s h => treeArea_simplex_lt_top T hT s (hs s h) (hc s h))
lemma simplexArea_polyhedral_lt_top {n : ℕ} (Γ : SimpleGraph (Fin (n+1))) (hΓ : Γ.Connected)
    (F : Finset (Finset (Fin (n+1) → ℝ))) {j : ℕ}
    (hs : ∀ s ∈ F, ∀ p ∈ s, ∑ i,p i=1) (hc : ∀ s ∈ F, s.card ≤ j+1)
    {Q : Set (Fin (n+1) → ℝ)}
    (hQ : Q ⊆ ⋃ s ∈ F, convexHull ℝ (s : Set (Fin (n+1) → ℝ))) :
    simplexArea Γ j Q < ∞ := by
  classical
  let := nonempty_spanningTree hΓ
  unfold simplexArea
  apply ENNReal.div_lt_top
  · exact ne_of_lt (ENNReal.sum_lt_top.mpr fun T _ => treeArea_polyhedral_lt_top T.val T.property.2 F hs hc hQ)
  · exact_mod_cast Fintype.card_ne_zero
end BassTrace.Sparse
end
end OAI
end Mod_TreeArea

section Mod_MarkedArea
namespace OAI
noncomputable section
namespace BassTrace
namespace Sparse.Cuts
open Set Finset MeasureTheory
open scoped ENNReal
variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] {K : Geometry.SimplicialComplex ℝ V}
variable {T : SubdivisionFamily X K} (P : MarkedFamily T)
lemma MarkedFamily.trace_space (s : Finset V) (hs : s ∈ K.faces) (x : X) :
    (restrictComplex (geometricRestriction (T.val x).complex (P.val x))
      (convexHull ℝ (s : Set V))).space = P.val x ∩ convexHull ℝ (s : Set V) := by
  rw [restrictComplex_space_of_respects, (P.marked x).restriction_space]
  intro t ht
  exact (T.val x).respects s hs t ht.1
lemma MarkedFamily.localConstancy_inter (s : Finset V) (hs : s ∈ K.faces)
    (W : Set V) (hW : W ⊆ convexHull ℝ (s : Set V)) :
    IsLocallyConstant (fun x => P.val x ∩ W) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  filter_upwards [(P.localConstancy s hs).eventually_eq x] with y hy
  have he : P.val y ∩ convexHull ℝ (s : Set V) = P.val x ∩ convexHull ℝ (s : Set V) := by
    rw [← P.trace_space s hs y, ← P.trace_space s hs x]
    congr 1
    exact Geometry.SimplicialComplex.ext hy
  have he' := congrArg (fun Q : Set V => Q ∩ W) he
  simpa only [Set.inter_assoc,Set.inter_eq_self_of_subset_right hW] using he'
public def MarkedFamily.localArea {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
    (η : V →ₗ[ℝ] (Fin (n+1) → ℝ)) (W : Set V) (j : ℕ) (x : X) : ℝ≥0∞ :=
  simplexArea Γ j (η '' (P.val x ∩ W))
lemma MarkedFamily.localArea_locallyConstant {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
    (η : V →ₗ[ℝ] (Fin (n+1) → ℝ)) (s : Finset V) (hs : s ∈ K.faces)
    (W : Set V) (hW : W ⊆ convexHull ℝ (s : Set V)) (j : ℕ) :
    IsLocallyConstant (P.localArea Γ η W j) :=
  (P.localConstancy_inter s hs W hW).comp (fun Q => simplexArea Γ j (η '' Q))
lemma MarkedFamily.localArea_lt_top {n : ℕ} (Γ : SimpleGraph (Fin (n+1))) (hΓ : Γ.Connected)
    (η : V →ₗ[ℝ] (Fin (n+1) → ℝ)) (s : Finset V) (hs : s ∈ K.faces)
    (hη : ∀ p ∈ convexHull ℝ (s : Set V), ∑ i, η p i=1)
    (W : Set V) (hW : W ⊆ convexHull ℝ (s : Set V)) (j : ℕ) (x : X)
    (hd : ∀ t ∈ (T.val x).complex.faces,
      convexHull ℝ (t : Set V) ⊆ P.val x → t.card ≤ j+1) :
    P.localArea Γ η W j x < ∞ := by
  classical
  let L := restrictComplex (geometricRestriction (T.val x).complex (P.val x))
    (convexHull ℝ (s : Set V))
  have hf : L.faces.Finite := ((T.val x).finite s hs).subset (fun _ h => ⟨h.1.1,h.2⟩)
  let F := hf.toFinset
  let A := F.image (fun t => t.image η)
  have hA : ∀ t ∈ A, ∀ p ∈ t, ∑ i,p i=1 := by
    rintro t ht p hp
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
    have hl : u ∈ L.faces := hf.mem_toFinset.mp hu
    exact hη v (hl.2 hv)
  have hcard : ∀ t ∈ A, t.card ≤ j+1 := by
    rintro t ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    have hl : u ∈ L.faces := hf.mem_toFinset.mp hu
    exact (Finset.card_image_le).trans (hd u hl.1.1 hl.1.2)
  apply simplexArea_polyhedral_lt_top Γ hΓ A hA hcard
  rintro _ ⟨p,hp,rfl⟩
  have hpL : p ∈ L.space := by
    change p ∈ (restrictComplex (geometricRestriction (T.val x).complex (P.val x))
      (convexHull ℝ (s : Set V))).space
    rw [P.trace_space s hs x]
    exact ⟨hp.1,hW hp.2⟩
  obtain ⟨u,hu,hpu⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hpL
  apply Set.mem_iUnion₂.mpr
  refine ⟨u.image η,Finset.mem_image.mpr ⟨u,hf.mem_toFinset.mpr hu,rfl⟩,?_⟩
  rw [Finset.coe_image]
  change η.toAffineMap p ∈ convexHull ℝ (η.toAffineMap '' (u : Set V))
  rw [← η.toAffineMap.image_convexHull]
  exact ⟨p,hpu,rfl⟩
end Sparse.Cuts
namespace Sparse
section
open Set MeasureTheory
open scoped ENNReal
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
omit [BorelSpace X] in
lemma IsLocallyConstant.lintegral_lt_top {f : X → ℝ≥0∞} (hf : IsLocallyConstant f)
    (hfin : ∀ x, f x < ∞) (μ : Measure X) [IsFiniteMeasure μ] :
    ∫⁻ x, f x ∂μ < ∞ := by
  classical
  let F := hf.range_finite.toFinset
  have hb (x : X) : f x ≤ ∑ t ∈ F,t :=
    show f x ≤ ∑ t ∈ hf.range_finite.toFinset, (fun t : ℝ≥0∞ => t) t from
      Finset.single_le_sum (f := fun t : ℝ≥0∞ => t) (fun _ _ => bot_le)
        (hf.range_finite.mem_toFinset.mpr (Set.mem_range_self x))
  apply lt_of_le_of_lt (lintegral_mono hb)
  rw [lintegral_const]
  apply ENNReal.mul_lt_top
  · apply ENNReal.sum_lt_top.mpr
    intro t ht
    obtain ⟨x,rfl⟩ := hf.range_finite.mem_toFinset.mp ht
    exact hfin x
  · exact measure_lt_top μ _
end
section
open Set Finset MeasureTheory
open scoped BassTrace.Sparse ENNReal Classical Pointwise
variable {H Y X : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y]
  [DecidableEq Y] [TopologicalSpace X] [CompactSpace X] [MulAction H X]
  [MeasurableSpace X] [BorelSpace X]
public def simplexEnumeration {n : ℕ} (s : Finset Y) (hs : s.card=n+1) : Fin (n+1) ≃ s :=
  (Finset.equivFinOfCardEq hs).symm
public def simplexVertices (s : Finset Y) : Finset (Y →₀ ℝ) :=
  s.image (fun y => Finsupp.single y (1 : ℝ))
public def simplexCoordinates {n : ℕ} (s : Finset Y) (hs : s.card=n+1) :
    (Y →₀ ℝ) →ₗ[ℝ] (Fin (n+1) → ℝ) :=
  LinearMap.pi (fun i => Finsupp.lapply (simplexEnumeration s hs i).val)
lemma simplexCoordinates_sum {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
    {p : Y →₀ ℝ} (hp : p ∈ convexHull ℝ (simplexVertices s : Set (Y →₀ ℝ))) :
    ∑ i, simplexCoordinates s hs p i = 1 := by
  have hprob : p ∈ probabilitySet s := by
    simpa only [simplexVertices,Finset.coe_image,convexHull_single_eq_probabilitySet] using hp
  calc
    (∑ i, simplexCoordinates s hs p i) = ∑ y : s,p y :=
      (simplexEnumeration s hs).sum_comp (fun y : s => p y)
    _ = ∑ y ∈ s,p y := Finset.sum_attach s (fun y => p y)
    _ = 1 := (sum_coeff_of_support_subset s p hprob.2.2).trans hprob.2.1
public def simplexGraph {n : ℕ} (Γ : SimpleGraph Y) (s : Finset Y) (hs : s.card=n+1) :
    SimpleGraph (Fin (n+1)) := Γ.comap (fun i => (simplexEnumeration s hs i).val)
omit [DecidableEq Y] in
lemma simplexGraph_connected {n : ℕ} (Γ : SimpleGraph Y) (s : Finset Y) (hs : s.card=n+1)
    (hΓ : (Γ.induce (s : Set Y)).Connected) : (simplexGraph Γ s hs).Connected := by
  let e : simplexGraph Γ s hs ≃g Γ.induce (s : Set Y) := {
    toEquiv := simplexEnumeration s hs
    map_rel_iff' := by intro a b; rfl }
  exact e.connected_iff.mpr hΓ
public def SourceTop (K : PreAbstractSimplicialComplex Y) (n : ℕ) :=
  {s : Finset Y // s ∈ K.faces ∧ s.card=n+1}
public instance (K : PreAbstractSimplicialComplex Y) (n : ℕ) : DecidableEq (SourceTop K n) :=
  inferInstanceAs (DecidableEq {s : Finset Y // s ∈ K.faces ∧ s.card=n+1})
public def sourceInterior (s : Finset Y) : Set (Y →₀ ℝ) :=
  intrinsicInterior ℝ (convexHull ℝ (simplexVertices s : Set (Y →₀ ℝ)))
public def originalArea {K : PreAbstractSimplicialComplex Y} {n : ℕ}
    (Γ : SimpleGraph Y)
    (Q : OrbitForms.MarkedPair (H := H) (X := X) (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (σ : SourceTop K n) (j : ℕ) : X → ℝ≥0∞ :=
  Q.P.localArea (simplexGraph Γ σ.val σ.property.2) (simplexCoordinates σ.val σ.property.2)
    (sourceInterior σ.val) j
omit [IsCancelSMul H Y] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
lemma originalArea_locallyConstant {K : PreAbstractSimplicialComplex Y} {n : ℕ}
    (Γ : SimpleGraph Y)
    (Q : OrbitForms.MarkedPair (H := H) (X := X) (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (σ : SourceTop K n) (j : ℕ) : IsLocallyConstant (originalArea Γ Q σ j) :=
  Q.P.localArea_locallyConstant _ _ (simplexVertices σ.val) ⟨σ.val,σ.property.1,rfl⟩
    _ intrinsicInterior_subset j
omit [IsCancelSMul H Y] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
lemma originalArea_lt_top {K : PreAbstractSimplicialComplex Y} {n : ℕ}
    (Γ : SimpleGraph Y)
    (Q : OrbitForms.MarkedPair (H := H) (X := X) (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (σ : SourceTop K n) (hΓ : (Γ.induce (σ.val : Set Y)).Connected) (j : ℕ) (x : X)
    (hd : ∀ t ∈ (Q.T.val x).complex.faces,
      convexHull ℝ (t : Set (Y →₀ ℝ)) ⊆ Q.P.val x → t.card ≤ j+1) :
    originalArea Γ Q σ j x < ∞ :=
  Q.P.localArea_lt_top _ (simplexGraph_connected Γ σ.val σ.property.2 hΓ) _
    (simplexVertices σ.val) ⟨σ.val,σ.property.1,rfl⟩
    (fun _ hp => simplexCoordinates_sum σ.val σ.property.2 hp)
    _ intrinsicInterior_subset j x hd
lemma sourceTop_stabilizer_finite {K : PreAbstractSimplicialComplex Y} {n : ℕ}
    (σ : SourceTop K n) : Finite (MulAction.stabilizer H σ.val) := by
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [σ.property.2]; omega : 0<σ.val.card)
  let f : MulAction.stabilizer H σ.val → σ.val := fun h => ⟨h.val • v,by
    have hh := Finset.smul_mem_smul_finset (a := h.val) hv
    rw [h.property] at hh
    exact hh⟩
  apply Finite.of_injective f
  intro h k he
  apply Subtype.ext
  exact IsCancelSMul.right_cancel h.val k.val v (congrArg Subtype.val he)
public def normalizedArea {K : PreAbstractSimplicialComplex Y} {n : ℕ}
    (Γ : SimpleGraph Y) (μ : Measure X) (reps : Finset (SourceTop K n))
    (Q : OrbitForms.MarkedPair (H := H) (X := X) (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (j : ℕ) : ℝ≥0∞ :=
  ∑ σ ∈ reps, (Nat.card (MulAction.stabilizer H σ.val) : ℝ≥0∞)⁻¹ *
    ∫⁻ x, originalArea Γ Q σ j x ∂μ
omit [BorelSpace X] in
lemma normalizedArea_lt_top {K : PreAbstractSimplicialComplex Y} {n : ℕ}
    (Γ : SimpleGraph Y) (μ : Measure X) [IsFiniteMeasure μ] (reps : Finset (SourceTop K n))
    (hΓ : ∀ σ ∈ reps, (Γ.induce (σ.val : Set Y)).Connected)
    (Q : OrbitForms.MarkedPair (H := H) (X := X) (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (j : ℕ) (hd : ∀ x t, t ∈ (Q.T.val x).complex.faces →
      convexHull ℝ (t : Set (Y →₀ ℝ)) ⊆ Q.P.val x → t.card ≤ j+1) :
    normalizedArea Γ μ reps Q j < ∞ := by
  apply ENNReal.sum_lt_top.mpr
  intro σ hσ
  apply ENNReal.mul_lt_top
  · let := sourceTop_stabilizer_finite (H := H) σ
    apply ENNReal.inv_lt_top.mpr
    exact_mod_cast (Nat.card_pos : 0 < Nat.card (MulAction.stabilizer H σ.val))
  · exact IsLocallyConstant.lintegral_lt_top (originalArea_locallyConstant Γ Q σ j)
      (fun x => originalArea_lt_top Γ Q σ (hΓ σ hσ) j x (hd x)) μ
omit [BorelSpace X] in
lemma normalizedArea_filtration_lt_top {K : PreAbstractSimplicialComplex Y} {n : ℕ}
    (Γ : SimpleGraph Y) (μ : Measure X) [IsFiniteMeasure μ] (reps : Finset (SourceTop K n))
    (hΓ : ∀ σ ∈ reps, (Γ.induce (σ.val : Set Y)).Connected)
    {ρ : (Y →₀ ℝ) → (Y →₀ ℝ) → ℝ} {R : ℝ}
    (Q : OrbitForms.SeparatingFiltration (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K) ρ R n)
    (hK : ∀ s ∈ K.faces,s.card ≤ n+1) {j : ℕ} (hj : j ≤ n) :
    normalizedArea Γ μ reps (Q.pair j) j < ∞ := by
  apply normalizedArea_lt_top Γ μ reps hΓ
  intro x t ht htp
  apply (Q.point x).dimension_bound _ hj ht htp
  rintro _ ⟨s,hs,rfl⟩
  exact Finset.card_image_le.trans (hK s hs)
end
lemma exists_nearMinimizer {A : Type*} [Nonempty A] (f : A → ℝ)
    (hf : ∀ a, 0 ≤ f a) {ε : ℝ} (hε : 0<ε) :
    ∃ a, ∀ b, f a ≤ f b+ε := by
  have hb : BddBelow (Set.range f) := ⟨0,by rintro _ ⟨a,rfl⟩; exact hf a⟩
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := exists_lt_of_csInf_lt (Set.range_nonempty f)
    (lt_add_of_pos_right (sInf (Set.range f)) hε)
  refine ⟨a,fun b => ?_⟩
  exact ha.le.trans (by simpa only [add_comm] using add_le_add_right (csInf_le hb (Set.mem_range_self b)) ε)
end Sparse
end BassTrace
end
end OAI
end Mod_MarkedArea


namespace OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H1_R1_H1_R2

open MeasureTheory Finsupp exteriorPower
open scoped Classical

def H1 : Prop :=
  ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (Γ : SimpleGraph Y), Γ.Connected →
    ∀ v : Y, ∃ p : Γ.Walk v v, (∀ y : Y, y ∈ p.support) ∧ p.length ≤ 2 * (Fintype.card Y - 1)

def H2 : Prop :=
  (∀ {Y : Type} [Fintype Y] [DecidableEq Y] (Γ : SimpleGraph Y), Γ.Connected →
    ∀ v : Y, ∃ p : Γ.Walk v v, (∀ y : Y, y ∈ p.support) ∧ p.length ≤ 2 * (Fintype.card Y - 1)) →
    (∀ (D n : ℕ), 2 ≤ D → (4 * D ^ 3 + D + 3) ^ 2 ≤ n →
    ∀ (H Y X : Type) [Group H] [MulAction H Y] [Countable H] [Countable Y] [IsCancelSMul H Y]
      [TopologicalSpace X] [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X] [MulAction H X]
      [ContinuousConstSMul H X] [IsCancelSMul H X] [MeasurableSpace X] [BorelSpace X]
      (μ : Measure X), IsProbabilityMeasure μ → (∀ h : H, MeasurePreserving (h • · : X → X) μ μ) →
    ∀ Γ : SimpleGraph Y, Γ.Connected → (∀ y, (Γ.neighborSet y).Finite ∧ (Γ.neighborSet y).ncard ≤ D) →
      (∀ (h : H) (u v : Y), Γ.Adj (h • u) (h • v) ↔ Γ.Adj u v) →
    ∀ K : PreAbstractSimplicialComplex Y, (∀ (h : H), ∀ s ∈ K.faces, s.image (h • ·) ∈ K.faces) →
      (∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card = n + 1 ∧ (Γ.induce (σ : Set Y)).Connected) →
      (∃ F : Finset (Finset Y), ∀ s ∈ K.faces, ∃ h : H, ∃ τ ∈ F, τ ∈ K.faces ∧ s = τ.image (h • ·)) →
    ∀ ψ : ⋀[ℂ]^(n + 1) (Y →₀ ℂ) →ₗ[ℂ] ℂ,
      (∀ (h : H) c, ψ (exteriorPower.map (n + 1) (Finsupp.lmapDomain ℂ ℂ (h • · : Y → Y)) c) = ψ c) →
      (∀ w : Fin (n + 2) → Y, ∑ i : Fin (n + 2), (-1 : ℂ) ^ (i : ℕ) *
        ψ (ιMulti ℂ (n + 1) fun j => single (w (i.succAbove j)) (1 : ℂ)) = 0) →
    ∀ (c : (Fin (n + 1) → Y) →₀ ℂ) (r : H × (Fin n → Y) →₀ ℂ),
      (∀ v ∈ c.support, Finset.univ.image v ∈ K.faces) →
      (∀ p ∈ r.support, Finset.univ.image p.2 ∈ insert ∅ K.faces) →
      (c.sum fun v a => a • ∑ i : Fin (n + 1), (-1 : ℂ) ^ (i : ℕ) •
        ιMulti ℂ n fun j => single (v (i.succAbove j)) (1 : ℂ)) =
      (r.sum fun p a => a • (ιMulti ℂ n (fun j => single (p.1 • p.2 j) (1 : ℂ)) -
        ιMulti ℂ n fun j => single (p.2 j) (1 : ℂ))) →
      ψ (c.sum fun v a => a • ιMulti ℂ (n + 1) fun j => single (v j) (1 : ℂ)) = 0)

theorem main : H1 → H2 → OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H1_R1.H1 :=
  fun h1 h2 => h2 h1

end OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H1_R1_H1_R2
