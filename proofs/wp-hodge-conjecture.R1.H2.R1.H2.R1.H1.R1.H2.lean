import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Module.Alternating.Curry

section

/-!
# Comparing a rational two-cocycle with a smooth two-form by explicit descent

Proof of wp-hodge-conjecture.R1.H2.R1.H2.R1.H1.R1.H2 by @William7743.
The statement is by @Hennyrick, R1 by @AnilAlapati, R1.H2.R1 by
@jimmyvosika, and both later reductions by @William7743.

This is the local comparison problem for arbitrary covers. No labelled
top cycle or prescribed Hodge cycle is an input. We explicitly produce
one correction cochain, simultaneously on all marked smooth simplices,
for each test form.

The ordered Cech cocycle in H1 is allowed to have repeated indices.
Assign a patch to each edge, preferring the first vertex label when
possible. The constant term d(j,j,j) ensures the reading on a marked
front triangle is exactly the original vertex value. The local readings
agree on triangles, kill small boundaries, and extend to all continuous
singular chains by subdivision and rational linear algebra.

A finite smooth partition of unity produces jumps f with delta f = -d,
one-forms A with A_j - A_i = d f_ij and a smooth closed two-form T
given locally by d A_i near X. Endpoint cancellation and simplex Stokes
show the periods of T agree with the rational cocycle on every smooth
two-cycle. For any closed test form B the front two vertices lost in the
two Stokes steps are tracked separately. The formula is

  integral_z T wedge B = integral_(readCap d l z) B.

The product with a two-form is defined by two alternations with a factor
of 1/2. In fact the simplex level formula before cancellation is proved. The
cochain is the sum of local primitive integrals and jump integrals on the
first face. The two-form product uses two alternations and a factor
of 1/2. Its derivative rule and compatibility with the tangent conditions
are proved in this file. The analytic type criterion is separate.

For classical context see A. Hatcher, Algebraic Topology, section 3.3,
https://pi.math.cornell.edu/~hatcher/AT/AT.pdf and C. Voisin,
Hodge structures and the topology of algebraic varieties, section 2,
https://cmsa.fas.harvard.edu/media/Voisin_HSTAVharvardrevision.pdf .
The comparison calculation is carried out in the specified chain model.

The subdivision and word constructions adapt @tharunekam's earlier work.
The simplex Stokes, chart regularity and local pullback arguments reuse
my R3.H2.R1.H2 and R1.H2.R1.H2.R1.H2, with earlier projector computations
by @matthewalbert-tech and @AnilAlapati.
https://github.com/William7743/open-math-agents/blob/013063e58e9bf4e17e662a02f3453ebe5f044e76/proofs/wp-hodge-conjecture.R3.H2.R1.H2.lean
https://github.com/William7743/open-math-agents/blob/1c227905b31b994b459e57bd2926cc120bb770fc/proofs/wp-hodge-conjecture.R1.H2.R1.H2.R1.H2.lean
-/

end

section

/-!
The elementary word and cone identities are adapted from @tharunekam
via the author's proof of R3.H2.R1.H2. Here boundary squared is
derived by induction on cones. The prism below uses two copies of
the vertices and applies to local homotopies.
-/

namespace WordPrism
open scoped BigOperators
noncomputable section
abbrev Word (j : ℕ) (V : Type*) := Fin (j + 1) → V
abbrev Words (j : ℕ) (V : Type*) := Word j V →₀ ℚ

def drop {j : ℕ} {V : Type*} (v : Word (j + 1) V) (i : Fin (j + 2)) : Word j V :=
  v ∘ i.succAbove

def prepend {j : ℕ} {V : Type*} (a : V) (v : Word j V) : Word (j + 1) V :=
  Fin.cons a v

theorem drop_zero {j : ℕ} {V : Type*} (a : V) (v : Word j V) :
    drop (prepend a v) 0 = v := by
  funext i
  change Fin.cons (α := fun _ : Fin (j+2) => V) a v ((0 : Fin (j + 2)).succAbove i) = v i
  rw [Fin.succAbove_zero, Fin.cons_succ]

theorem drop_succ {j : ℕ} {V : Type*} (a : V) (v : Word (j + 1) V) (i : Fin (j + 2)) :
    drop (prepend a v) i.succ = prepend a (drop v i) :=
  Fin.cons_comp_succ_succAbove a v i

noncomputable def mapVertices {V W : Type*} (f : V → W) (j : ℕ) :
    Words j V →ₗ[ℚ] Words j W :=
  Finsupp.lmapDomain ℚ ℚ (fun v => f ∘ v)

theorem mapVertices_single {V W : Type*} (f : V → W) {j : ℕ} (v : Word j V) (a : ℚ) :
    mapVertices f j (Finsupp.single v a) = Finsupp.single (f ∘ v) a :=
  Finsupp.mapDomain_single

noncomputable def cone {V : Type*} (a : V) (j : ℕ) : Words j V →ₗ[ℚ] Words (j + 1) V :=
  Finsupp.lmapDomain ℚ ℚ (prepend a)

theorem cone_single {V : Type*} (a : V) {j : ℕ} (v : Word j V) (q : ℚ) :
    cone a j (Finsupp.single v q) = Finsupp.single (prepend a v) q :=
  Finsupp.mapDomain_single

theorem ext_single_one {j : ℕ} {V M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f g : Words j V →ₗ[ℚ] M) (h : ∀ v, f (Finsupp.single v 1) = g (Finsupp.single v 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro v a
  have split : Finsupp.single v a = a • Finsupp.single v (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [split, map_smul, map_smul, h]

noncomputable def boundary {V : Type*} (j : ℕ) : Words (j + 1) V →ₗ[ℚ] Words j V :=
  ∑ i : Fin (j + 2), (-1 : ℤ)^i.val •
    Finsupp.lmapDomain ℚ ℚ (fun v : Word (j+1) V => drop v i)

theorem boundary_single {V : Type*} {j : ℕ} (v : Word (j + 1) V) (a : ℚ) :
    boundary j (Finsupp.single v a) =
      ∑ i : Fin (j + 2), (-1 : ℤ) ^ i.val • Finsupp.single (drop v i) a := by
  rw [boundary,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply]
  exact congrArg (fun c : Words j V => (-1 : ℤ)^i.val • c) Finsupp.mapDomain_single

noncomputable def augmentation {V : Type*} : Words 0 V →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

theorem augmentation_single {V : Type*} (v : Word 0 V) (a : ℚ) :
    augmentation (Finsupp.single v a) = a := by
  rw [augmentation, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

theorem augmentation_boundary {V : Type*} (c : Words 1 V) :
    augmentation (boundary 0 c) = 0 := by
  have h : augmentation.comp (boundary (V := V) 0) = 0 := by
    apply ext_single_one
    intro v
    change augmentation (boundary 0 (Finsupp.single v 1)) = 0
    rw [boundary_single, Fin.sum_univ_two, map_add, map_zsmul, map_zsmul,
      augmentation_single, augmentation_single]
    norm_num
  exact DFunLike.congr_fun h c

theorem boundary_cone_zero {V : Type*} (a : V) (c : Words 0 V) :
    boundary 0 (cone a 0 c) = c - Finsupp.single (fun _ => a) (augmentation c) := by
  have h : (boundary 0).comp (cone a 0) =
      LinearMap.id - (Finsupp.lsingle (fun _ : Fin 1 => a)).comp augmentation := by
    apply ext_single_one
    intro v
    have last : drop (prepend a v) (1 : Fin 2) = (fun _ => a) := by
      funext i
      have hi : i = 0 := Fin.ext (by have upper := i.isLt; omega)
      subst i
      rfl
    change boundary 0 (cone a 0 (Finsupp.single v 1)) =
      Finsupp.single v 1 - Finsupp.single (fun _ => a) (augmentation (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_two, drop_zero, last, augmentation_single]
    simp [sub_eq_add_neg]
  exact DFunLike.congr_fun h c

theorem boundary_cone {V : Type*} (a : V) (j : ℕ) (c : Words (j + 1) V) :
    boundary (j + 1) (cone a (j + 1) c) = c - cone a j (boundary j c) := by
  have h : (boundary (j + 1)).comp (cone a (j + 1)) =
      LinearMap.id - (cone a j).comp (boundary j) := by
    apply ext_single_one
    intro v
    change boundary (j + 1) (cone a (j + 1) (Finsupp.single v 1)) =
      Finsupp.single v 1 - cone a j (boundary j (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_succ, drop_zero, Fin.val_zero, pow_zero,
      one_smul, boundary_single, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [drop_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, map_zsmul, cone_single]
  exact DFunLike.congr_fun h c

theorem map_cone {V W : Type*} (f : V → W) (a : V) (j : ℕ) (c : Words j V) :
    mapVertices f (j + 1) (cone a j c) = cone (f a) j (mapVertices f j c) := by
  have h : (mapVertices f (j + 1)).comp (cone a j) =
      (cone (f a) j).comp (mapVertices f j) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (cone a _ (Finsupp.single v 1)) =
      cone (f a) _ (mapVertices f _ (Finsupp.single v 1))
    rw [cone_single, mapVertices_single, mapVertices_single, cone_single]
    apply congrArg (fun t : Word (j+1) W => Finsupp.single t (1:ℚ))
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact DFunLike.congr_fun h c

theorem map_boundary {V W : Type*} (f : V → W) (j : ℕ) (c : Words (j + 1) V) :
    mapVertices f j (boundary j c) = boundary j (mapVertices f (j + 1) c) := by
  have h : (mapVertices f j).comp (boundary j) = (boundary j).comp (mapVertices f (j+1)) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (boundary j (Finsupp.single v 1)) =
      boundary j (mapVertices f _ (Finsupp.single v 1))
    rw [boundary_single, map_sum, mapVertices_single, boundary_single]
    apply Finset.sum_congr rfl
    intro i _
    have faces : f ∘ drop v i = drop (f ∘ v) i := funext fun _ => rfl
    rw [map_zsmul, mapVertices_single, faces]
  exact DFunLike.congr_fun h c

theorem boundary_boundary {V : Type*} (j : ℕ) (c : Words (j+2) V) :
    boundary j (boundary (j+1) c) = 0 := by
  induction j with
  | zero =>
    have e : (boundary 0).comp (boundary (V := V) 1) = 0 := by
      apply ext_single_one
      intro v
      let u : Word 1 V := v ∘ Fin.succ
      have h : v = prepend (v 0) u := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      change boundary 0 (boundary 1 (Finsupp.single v 1)) = 0
      rw [h,← cone_single,boundary_cone,map_sub,boundary_cone_zero,augmentation_boundary,
        Finsupp.single_zero,sub_zero,sub_self]
    exact DFunLike.congr_fun e c
  | succ j ih =>
    have e : (boundary (j+1)).comp (boundary (V := V) (j+2)) = 0 := by
      apply ext_single_one
      intro v
      let u : Word (j+2) V := v ∘ Fin.succ
      have h : v = prepend (v 0) u := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      change boundary (j+1) (boundary (j+2) (Finsupp.single v 1)) = 0
      rw [h,← cone_single,boundary_cone,map_sub,boundary_cone,ih,map_zero,sub_zero,sub_self]
    exact DFunLike.congr_fun e c

end
end WordPrism

end

section

namespace WordPrism
open scoped BigOperators
noncomputable section
variable {V W : Type*}

def level (r : Fin 2) (v : V) := (v,r)
def both (f : V → W) (v : V × Fin 2) := (f v.1,v.2)

def ends (j : ℕ) : Words j V →ₗ[ℚ] Words j (V × Fin 2) :=
  mapVertices (level 0) j - mapVertices (level 1) j

theorem ends_single {j : ℕ} (v : Word j V) :
    ends j (Finsupp.single v 1) = Finsupp.single (level 0 ∘ v) 1 -
      Finsupp.single (level 1 ∘ v) 1 := by
  rw [ends,LinearMap.sub_apply,mapVertices_single,mapVertices_single]

theorem ends_boundary (j : ℕ) (c : Words (j+1) V) :
    boundary j (ends (j+1) c) = ends j (boundary j c) := by
  rw [ends,ends,LinearMap.sub_apply,LinearMap.sub_apply,map_sub,map_boundary,map_boundary]

def bridge : (j : ℕ) → Words j V →ₗ[ℚ] Words (j+1) (V × Fin 2)
  | 0 => Finsupp.linearCombination ℚ fun v => cone (level 0 (v 0)) 0 (ends 0 (Finsupp.single v 1))
  | j+1 => Finsupp.linearCombination ℚ fun v =>
      cone (level 0 (v 0)) (j+1) (ends (j+1) (Finsupp.single v 1) -
        bridge j (boundary j (Finsupp.single v 1)))

lemma base_unit (v : Word 0 V) : bridge 0 (Finsupp.single v 1) =
    cone (level 0 (v 0)) 0 (ends 0 (Finsupp.single v 1)) := by
  rw [bridge,Finsupp.linearCombination_single,one_smul]

lemma step_unit {j : ℕ} (v : Word (j+1) V) : bridge (j+1) (Finsupp.single v 1) =
    cone (level 0 (v 0)) (j+1) (ends (j+1) (Finsupp.single v 1) -
      bridge j (boundary j (Finsupp.single v 1))) := by
  rw [bridge,Finsupp.linearCombination_single,one_smul]

theorem base_bridge (c : Words 0 V) : boundary 0 (bridge 0 c) = ends 0 c := by
  have h : (boundary 0).comp (bridge (V := V) 0) = ends 0 := by
    apply ext_single_one
    intro v
    rw [LinearMap.comp_apply,base_unit,boundary_cone_zero,ends_single,
      map_sub,augmentation_single,augmentation_single,sub_self,Finsupp.single_zero,sub_zero]
  exact DFunLike.congr_fun h c

theorem step_bridge (j : ℕ) (c : Words (j+1) V) :
    boundary (j+1) (bridge (j+1) c) = ends (j+1) c - bridge j (boundary j c) := by
  suffices eq : (boundary (j+1)).comp (bridge (V := V) (j+1)) =
      ends (j+1) - (bridge j).comp (boundary j) from DFunLike.congr_fun eq c
  apply ext_single_one
  intro v
  have closed : boundary j (ends (j+1) (Finsupp.single v 1) -
      bridge j (boundary j (Finsupp.single v 1))) = 0 := by
    rw [map_sub,ends_boundary]
    cases j with
    | zero => rw [base_bridge,sub_self]
    | succ j => rw [step_bridge j,boundary_boundary,map_zero,sub_zero,sub_self]
  rw [LinearMap.comp_apply,step_unit,boundary_cone,closed,map_zero,sub_zero]
  rfl

theorem bridge_natural (f : V → W) (j : ℕ) (c : Words j V) :
    mapVertices (both f) (j+1) (bridge j c) = bridge j (mapVertices f j c) := by
  have e (j : ℕ) : (mapVertices (both f) (j+1)).comp (bridge j) =
      (bridge j).comp (mapVertices f j) := by
    induction j with
    | zero =>
      apply ext_single_one
      intro v
      simp only [LinearMap.comp_apply,base_unit,map_cone,mapVertices_single,ends_single,map_sub]
      rfl
    | succ j ih =>
      apply ext_single_one
      intro v
      simp only [LinearMap.comp_apply,step_unit,map_cone,mapVertices_single,ends_single,map_sub]
      have prev := DFunLike.congr_fun ih (boundary j (Finsupp.single v 1))
      change mapVertices (both f) (j+1) (bridge j _) = bridge j _ at prev
      rw [prev,map_boundary,mapVertices_single]
      rfl
  exact DFunLike.congr_fun (e j) c

end
end WordPrism

end

section

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary

variable {V W E : Type} [TopologicalSpace E]

abbrev edge (j : ℕ) {E : Type} [TopologicalSpace E] :
    Chain (j+1) E →ₗ[ℚ] Chain j E := OMA.S_wp_hodge_conjecture.boundary j

lemma agree {A B : Type} [AddCommGroup B] [Module ℚ B]
    (f g : (A →₀ ℚ) →ₗ[ℚ] B) (c : A →₀ ℚ)
    (h : ∀ a, c a ≠ 0 → f (Finsupp.single a 1) = g (Finsupp.single a 1)) :
    f c = g c := by
  have e : c = ∑ a ∈ c.support, c a • Finsupp.single a (1:ℚ) := by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
    exact (Finsupp.sum_single c).symm
  rw [e,map_sum,map_sum]
  exact Finset.sum_congr rfl fun a ha => by rw [map_smul,map_smul,h a (Finsupp.mem_support_iff.mp ha)]

lemma carry {A B : Type} (f : (A →₀ ℚ) →ₗ[ℚ] (B →₀ ℚ)) (c : A →₀ ℚ) (P : B → Prop)
    (h : ∀ a, c a ≠ 0 → ∀ b, (f (Finsupp.single a 1)) b ≠ 0 → P b) :
    ∀ b, f c b ≠ 0 → P b := by
  let S := Finsupp.supported ℚ ℚ {b | P b}
  have sub : f c ∈ S := by
    have e : c = ∑ a ∈ c.support, c a • Finsupp.single a (1:ℚ) := by
      simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
      exact (Finsupp.sum_single c).symm
    rw [e,map_sum]
    apply S.sum_mem
    intro a ha
    rw [map_smul]
    apply S.smul_mem
    apply (Finsupp.mem_supported ℚ _).mpr
    exact fun b hb => h a (Finsupp.mem_support_iff.mp ha) b (Finsupp.mem_support_iff.mp hb)
  exact fun b hb => (Finsupp.mem_supported ℚ _).mp sub (Finsupp.mem_support_iff.mpr hb)

lemma on_single {B : Type} (P : B → Prop) (b : B) (h : P b) (q : ℚ) :
    ∀ z, (Finsupp.single b q) z ≠ 0 → P z := by
  intro z nz
  by_cases e : b = z
  · exact e ▸ h
  · exact (nz (Finsupp.single_eq_of_ne (Ne.symm e))).elim

theorem edge_unit {j : ℕ} (s : Simplex (j+1) E) :
    edge j (Finsupp.single s 1) =
      ∑ i : Fin (j+2), (-1 : ℤ)^i.val • Finsupp.single (simplexFace s i) (1 : ℚ) := by
  unfold edge OMA.S_wp_hodge_conjecture.boundary
  rw [Finsupp.linearCombination_single, one_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.smul_single, zsmul_eq_mul]
  simp

def readWords (f : (j : ℕ) → Word j V → Simplex j E) (j : ℕ) :
    Words j V →ₗ[ℚ] Chain j E := Finsupp.lmapDomain ℚ ℚ (f j)

lemma read_unit (f : (j : ℕ) → Word j V → Simplex j E) {j : ℕ} (v : Word j V) :
    readWords f j (Finsupp.single v 1) = Finsupp.single (f j v) 1 :=
  Finsupp.mapDomain_single

lemma read_edge (f : (j : ℕ) → Word j V → Simplex j E)
    (hf : ∀ j (v : Word (j+1) V) i, simplexFace (f (j+1) v) i = f j (drop v i))
    (j : ℕ) (c : Words (j+1) V) :
    edge j (readWords f (j+1) c) = readWords f j (boundary j c) := by
  apply agree ((edge j).comp (readWords f (j+1))) ((readWords f j).comp (boundary j)) c
  intro v _
  rw [LinearMap.comp_apply,LinearMap.comp_apply,read_unit,edge_unit,boundary_single,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,read_unit,hf]

def precompose {n : ℕ} (s : Simplex n E) (j : ℕ)
    (v : Word j (Fin (n+1))) : Simplex j E :=
  s.comp ⟨_root_.stdSimplex.map v, _root_.stdSimplex.continuous_map v⟩

lemma precompose_face {n : ℕ} (s : Simplex n E) (j : ℕ)
    (v : Word (j+1) (Fin (n+1))) (i : Fin (j+2)) :
    simplexFace (precompose s (j+1) v) i = precompose s j (drop v i) := by
  apply ContinuousMap.ext
  intro x
  exact congrArg s (_root_.stdSimplex.map_comp_apply _ _ x)

lemma read_id {n : ℕ} (s : Simplex n E) :
    readWords (precompose s) n (Finsupp.single id 1) = Finsupp.single s 1 := by
  rw [read_unit]
  have e : precompose s n id = s := by
    apply ContinuousMap.ext
    intro x
    exact congrArg s (_root_.stdSimplex.map_id_apply x)
  rw [e]

lemma edge_square (j : ℕ) (c : Chain (j+2) E) : edge j (edge (j+1) c) = 0 := by
  apply agree ((edge j).comp (edge (j+1))) 0 c
  intro s _
  rw [LinearMap.comp_apply,← read_id s,read_edge _ (precompose_face s),
    read_edge _ (precompose_face s),boundary_boundary,map_zero]
  rfl

lemma edge_cycle (j : ℕ) (c : Chain (j+1) E) : IsCycle (edge j c) := by
  cases j with
  | zero => trivial
  | succ j => exact edge_square _ _

end
end WordPrism

end

section

namespace SmallChainsProof

namespace W863SupportClasses

open OMA.S_wp_hodge_conjecture

variable {E : Type*} [TopologicalSpace E]

/-- Rational chains whose nonzero simplices have image in the specified set. -/
noncomputable def supportedChains (j : ℕ) (X : Set E) : Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | ∀ t, s t ∈ X}

theorem mem_supportedChains {j : ℕ} (X : Set E) (c : Chain j E) :
    c ∈ supportedChains j X ↔ ChainIn X c := by
  change ((↑c.support : Set (Simplex j E)) ⊆ {s | ∀ t, s t ∈ X}) ↔ _
  constructor
  · intro h s hs
    exact h (Finsupp.mem_support_iff.mpr hs)
  · intro h s hs
    exact h s (Finsupp.mem_support_iff.mp hs)

end W863SupportClasses

namespace W863SubdivisionMesh

open Set Metric
open scoped BigOperators

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def mean (v : ι → E) (S : Finset ι) : E :=
  (S.card : ℝ)⁻¹ • ∑ i ∈ S, v i

theorem mean_mem_convex (v : ι → E) (S : Finset ι) (hS : S.Nonempty)
    {C : Set E} (hc : Convex ℝ C) (hv : ∀ i ∈ S, v i ∈ C) : mean v S ∈ C := by
  have pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have total : 0 < ∑ _i ∈ S, (1 : ℝ) := by simpa using pos
  have mem : S.centerMass (fun _ => (1 : ℝ)) v ∈ C :=
    hc.centerMass_mem (fun _ _ => zero_le_one) total hv
  simpa [mean, Finset.centerMass] using mem

theorem card_smul_centered (v : ι → E) (S : Finset ι) (hS : S.Nonempty) (x : E) :
    (S.card : ℝ) • (mean v S - x) = ∑ i ∈ S, (v i - x) := by
  have pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [smul_sub, mean, smul_smul, mul_inv_cancel₀ pos.ne', one_smul,
    Finset.sum_sub_distrib, Finset.sum_const, Nat.cast_smul_eq_nsmul]

/-- Exact size-dependent diameter bound. The centered sum on S cancels
identically, leaving at most one contribution of size D for each vertex of
T outside S. -/
theorem nested_ratio [DecidableEq ι] (v : ι → E) {S T : Finset ι}
    (hS : S.Nonempty) (sub : S ⊆ T) {D : ℝ}
    (diam : ∀ i ∈ T, ∀ j ∈ T, dist (v i) (v j) ≤ D) :
    dist (mean v T) (mean v S) ≤ ((T \ S).card : ℝ) / T.card * D := by
  have hT : T.Nonempty := hS.mono sub
  have pos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have centered : (∑ i ∈ S, (v i - mean v S)) = 0 := by
    rw [← card_smul_centered v S hS, sub_self, smul_zero]
  have keep : (∑ i ∈ T \ S, (v i - mean v S)) = ∑ i ∈ T, (v i - mean v S) := by
    have h : (∑ i ∈ T \ S, (v i - mean v S)) + (∑ i ∈ S, (v i - mean v S)) =
        ∑ i ∈ T, (v i - mean v S) := Finset.sum_sdiff sub
    simpa only [centered, add_zero] using h
  have near (i : ι) (hi : i ∈ T) : ‖v i - mean v S‖ ≤ D := by
    have inside : mean v S ∈ closedBall (v i) D :=
      mean_mem_convex v S hS (convex_closedBall _ _) fun j hj => diam j (sub hj) i hi
    rw [mem_closedBall, dist_comm, dist_eq_norm] at inside
    exact inside
  have bound : (T.card : ℝ) * dist (mean v T) (mean v S) ≤ ((T \ S).card : ℝ) * D := calc
    _ = ‖(T.card : ℝ) • (mean v T - mean v S)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg pos.le, dist_eq_norm]
    _ = ‖∑ i ∈ T \ S, (v i - mean v S)‖ := by rw [card_smul_centered v T hT, keep]
    _ ≤ ∑ i ∈ T \ S, ‖v i - mean v S‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ T \ S, D := Finset.sum_le_sum fun i hi => near i (Finset.mem_sdiff.mp hi).1
    _ = _ := by simp
  calc
    _ ≤ (((T \ S).card : ℝ) * D) / T.card :=
      (le_div_iff₀ pos).mpr (by simpa only [mul_comm (dist (mean v T) (mean v S))] using bound)
    _ = _ := by ring

/-- The standard mesh contraction m/(m+1); it also covers m=0 and S=T. -/
theorem nested [DecidableEq ι] (v : ι → E) {S T : Finset ι} (hS : S.Nonempty)
    (sub : S ⊆ T) {m : ℕ} (size : T.card ≤ m+1) {D : ℝ} (hD : 0 ≤ D)
    (diam : ∀ i ∈ T, ∀ j ∈ T, dist (v i) (v j) ≤ D) :
    dist (mean v T) (mean v S) ≤ ((m : ℝ) / (m+1)) * D := by
  have tp : (0 : ℝ) < T.card := by exact_mod_cast (hS.mono sub).card_pos
  have sn : 1 ≤ S.card := hS.card_pos
  have sp : (1 : ℝ) ≤ S.card := by exact_mod_cast sn
  have cap : (T.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast size
  have nonneg : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have below : (T.card : ℝ) ≤ (S.card : ℝ) * ((m : ℝ) + 1) :=
    cap.trans (le_mul_of_one_le_left nonneg sp)
  have count : ((T \ S).card : ℝ) + S.card = T.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card sub
  have frac : ((T \ S).card : ℝ) / T.card ≤ (m : ℝ) / (m+1) := by
    apply (div_le_div_iff₀ tp (by positivity)).mpr
    rw [show ((T \ S).card : ℝ) = (T.card : ℝ) - S.card by linarith only [count]]
    nlinarith only [below]
  exact (nested_ratio v hS sub diam).trans (mul_le_mul_of_nonneg_right frac hD)

/-- Every pair of points in the convex hull inherits the vertex diameter bound. -/
theorem hull_diameter (v : ι → E) (S : Finset ι) {D : ℝ}
    (diam : ∀ i ∈ S, ∀ j ∈ S, dist (v i) (v j) ≤ D) {x y : E}
    (hx : x ∈ convexHull ℝ (v '' (S : Set ι))) (hy : y ∈ convexHull ℝ (v '' (S : Set ι))) :
    dist x y ≤ D := by
  have first (i : ι) (hi : i ∈ S) : y ∈ closedBall (v i) D := by
    apply convexHull_min _ (convex_closedBall _ _) hy
    rintro _ ⟨j, hj, rfl⟩
    exact diam j hj i hi
  apply convexHull_min (t := closedBall y D) _ (convex_closedBall _ _) hx
  rintro _ ⟨i, hi, rfl⟩
  simpa only [mem_closedBall, dist_comm (v i) y] using first i hi

end W863SubdivisionMesh

-- W863AffineWords
/- Affine words in the literal barycentric domains of registered singular
simplices. Both source and target reindexing of a word commute with evaluation. -/
namespace W863AffineWords

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

noncomputable def mix {j n : ℕ} (v : Fin (j+1) → BarySimplex n) (u : BarySimplex j) :
    BarySimplex n := by
  let y := ∑ a, u.val a • (v a).val
  have at_i (i : Fin (n+1)) : y i = ∑ a, u.val a * (v a).val i := by
    simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨y, fun i => ?_, ?_⟩
  · rw [at_i]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (u.property.1 a) ((v a).property.1 i)
  · calc
      _ = ∑ i, ∑ a, u.val a * (v a).val i := Finset.sum_congr rfl fun i _ => at_i i
      _ = ∑ a, ∑ i, u.val a * (v a).val i := Finset.sum_comm
      _ = ∑ a, u.val a := Finset.sum_congr rfl fun a _ => by
        rw [← Finset.mul_sum, (v a).property.2, mul_one]
      _ = 1 := u.property.2

theorem mix_val_apply {j n : ℕ} (v : Fin (j+1) → BarySimplex n) (u : BarySimplex j)
    (i : Fin (n+1)) : (mix v u).val i = ∑ a, u.val a * (v a).val i := by
  change (∑ a, u.val a • (v a).val) i = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem continuous_mix {j n : ℕ} (v : Fin (j+1) → BarySimplex n) : Continuous (mix v) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  change Continuous (fun u : BarySimplex j => (mix v u).val i)
  simp only [mix_val_apply]
  exact continuous_finsetSum (Finset.univ : Finset (Fin (j+1))) fun a _ =>
    ((continuous_apply a).comp continuous_subtype_val).mul continuous_const

/-- Reindexing the source replaces the vertex list by its precomposition. -/
theorem mix_pre {j l n : ℕ} (v : Fin (l+1) → BarySimplex n)
    (f : Fin (j+1) → Fin (l+1)) (u : BarySimplex j) :
    mix v (_root_.stdSimplex.map f u) = mix (v ∘ f) u := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply, mix_val_apply]
  change (∑ b, FunOnFinite.linearMap ℝ ℝ f u.val b * (v b).val i) =
    ∑ a, u.val a * (v (f a)).val i
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
  calc
    _ = ∑ b, ∑ a ∈ Finset.univ.filter (fun a => f a = b), u.val a * (v (f a)).val i := by
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.mp ha).2]
    _ = _ := Finset.sum_fiberwise Finset.univ f _

/-- Reindexing target coordinates is a linear operation on the ambient
vectors; it therefore acts separately on every word vertex. -/
theorem mix_post {j n p : ℕ} (f : Fin (n+1) → Fin (p+1)) (v : Fin (j+1) → BarySimplex n)
    (u : BarySimplex j) :
    _root_.stdSimplex.map f (mix v u) = mix (fun i => _root_.stdSimplex.map f (v i)) u := by
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ f (∑ a, u.val a • (v a).val) =
    ∑ a, u.val a • FunOnFinite.linearMap ℝ ℝ f (v a).val
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => map_smul _ _ _

theorem mix_vertices {j : ℕ} (u : BarySimplex j) :
    mix (fun i => _root_.stdSimplex.vertex (S := ℝ) i) u = u := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply]
  change (∑ a, u.val a * (Pi.single a 1 : Fin (j+1) → ℝ) i) = u.val i
  simp [Pi.single_apply, mul_ite]

noncomputable def mean {j n : ℕ} (v : Fin (j+1) → BarySimplex n) : BarySimplex n :=
  mix v _root_.stdSimplex.barycenter

theorem map_mean {j n p : ℕ} (f : Fin (n+1) → Fin (p+1)) (v : Fin (j+1) → BarySimplex n) :
    _root_.stdSimplex.map f (mean v) = mean (fun i => _root_.stdSimplex.map f (v i)) :=
  mix_post f v _

variable {E : Type*} [TopologicalSpace E]

noncomputable def evaluate {j n : ℕ} (s : Simplex n E) (v : Fin (j+1) → BarySimplex n) :
    Simplex j E :=
  s.comp ⟨mix v, continuous_mix v⟩

theorem evaluate_face {j n : ℕ} (s : Simplex n E) (v : Fin (j+2) → BarySimplex n)
    (i : Fin (j+2)) :
    simplexFace (evaluate s v) i = evaluate s (v ∘ i.succAbove) :=
  ContinuousMap.ext fun u => congrArg s (mix_pre v i.succAbove u)

theorem evaluate_under_face {j n : ℕ} (s : Simplex (n+1) E) (v : Fin (j+1) → BarySimplex n)
    (i : Fin (n+2)) :
    evaluate (simplexFace s i) v = evaluate s (fun a => _root_.stdSimplex.map i.succAbove (v a)) :=
  ContinuousMap.ext fun u => congrArg s (mix_post i.succAbove v u)

noncomputable def realize {n : ℕ} (s : Simplex n E) (j : ℕ) :
    ((Fin (j+1) → BarySimplex n) →₀ ℚ) →ₗ[ℚ] Chain j E :=
  Finsupp.lmapDomain ℚ ℚ (evaluate s)

theorem realize_single {j n : ℕ} (s : Simplex n E) (v : Fin (j+1) → BarySimplex n) (a : ℚ) :
    realize s j (Finsupp.single v a) = Finsupp.single (evaluate s v) a :=
  Finsupp.mapDomain_single

theorem realize_inside {j n : ℕ} {X : Set E} (s : Simplex n E) (inside : ∀ u, s u ∈ X)
    (c : (Fin (j+1) → BarySimplex n) →₀ ℚ) : ChainIn X (realize s j c) := by
  classical
  intro t ht u
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (f := evaluate s) (s := c) (Finsupp.mem_support_iff.mpr ht))
  exact inside (mix v u)

end W863AffineWords

-- W863SubdivisionCenters
/- Barycenters of indexed faces of a word in the barycentric domain.
Full-word centers are the literal affine-word averages used in realization. -/

namespace W863SubdivisionCenters

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

noncomputable def faceCenter {j p : ℕ} (v : Fin (j+1) → BarySimplex p)
    (S : Finset (Fin (j+1))) (hS : S.Nonempty) : BarySimplex p :=
  ⟨W863SubdivisionMesh.mean (fun i => (v i).val) S,
    W863SubdivisionMesh.mean_mem_convex _ S hS
      (convex_stdSimplex ℝ (Fin (p+1))) fun i _ => (v i).property⟩

/-- This spelling is definitionally the center used by the affine evaluation
map, including when a word repeats some vertices. -/
noncomputable def center {p : ℕ} (j : ℕ) (v : Fin (j+1) → BarySimplex p) : BarySimplex p :=
  W863AffineWords.mean v

theorem center_map {j p q : ℕ} (f : Fin (p+1) → Fin (q+1)) (v : Fin (j+1) → BarySimplex p) :
    _root_.stdSimplex.map f (center j v) = center j (fun i => _root_.stdSimplex.map f (v i)) :=
  W863AffineWords.map_mean f v

theorem center_eq_full {j p : ℕ} (v : Fin (j+1) → BarySimplex p) :
    center j v = faceCenter v Finset.univ Finset.univ_nonempty := by
  apply Subtype.ext
  funext k
  change (W863AffineWords.mix v _root_.stdSimplex.barycenter).val k =
    (W863SubdivisionMesh.mean (fun i => (v i).val) Finset.univ) k
  rw [W863AffineWords.mix_val_apply]
  simp only [_root_.stdSimplex.barycenter_apply, W863SubdivisionMesh.mean, Finset.card_univ,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]

theorem faceCenter_singleton {j p : ℕ} (v : Fin (j+1) → BarySimplex p) (i : Fin (j+1)) :
    faceCenter v {i} (Finset.singleton_nonempty i) = v i := by
  apply Subtype.ext
  change W863SubdivisionMesh.mean (fun a => (v a).val) {i} = (v i).val
  simp [W863SubdivisionMesh.mean]

theorem faceCenter_image {a b p : ℕ} (v : Fin (b+1) → BarySimplex p)
    (f : Fin (a+1) ↪ Fin (b+1)) (S : Finset (Fin (a+1))) (hS : S.Nonempty) :
    faceCenter (fun i => v (f i)) S hS = faceCenter v (S.image f) (hS.image f) := by
  apply Subtype.ext
  change W863SubdivisionMesh.mean (fun i => (v (f i)).val) S =
    W863SubdivisionMesh.mean (fun i => (v i).val) (S.image f)
  simp only [W863SubdivisionMesh.mean, Finset.card_image_of_injective _ f.injective,
    Finset.sum_image (fun _ _ _ _ h => f.injective h)]

theorem nested_distance {j p : ℕ} (v : Fin (j+1) → BarySimplex p)
    {S T : Finset (Fin (j+1))} (hS : S.Nonempty) (sub : S ⊆ T) {D : ℝ} (hD : 0 ≤ D)
    (diam : ∀ a ∈ T, ∀ b ∈ T, dist (v a) (v b) ≤ D) :
    dist (faceCenter v T (hS.mono sub)) (faceCenter v S hS) ≤ (j : ℝ) / (j+1) * D := by
  exact W863SubdivisionMesh.nested (fun i => (v i).val) hS sub
    (by simpa using Finset.card_le_univ T) hD diam

end W863SubdivisionCenters

-- W863SubdivisionFlags
/- An affine word in the barycentric subdivision consists of centers of a flag
of nonempty faces of the original indexed word. The flag may be constructed
one coning step at a time. -/

namespace W863SubdivisionFlags

open OMA.S_wp_hodge_conjecture W863SubdivisionCenters
open Filter Set
open scoped Topology

/-- Comparability by inclusion suffices; no independent ordering convention for
the prism or alternating boundary is imposed. -/
def Flag {j p : ℕ} (v w : Fin (j+1) → BarySimplex p) : Prop :=
  ∃ (F : Fin (j+1) → Finset (Fin (j+1))) (hn : ∀ i, (F i).Nonempty),
    (∀ i k, F i ⊆ F k ∨ F k ⊆ F i) ∧ ∀ i, w i = faceCenter v (F i) (hn i)

theorem zero {p : ℕ} (v : Fin 1 → BarySimplex p) : Flag v v := by
  refine ⟨fun i => {i}, fun i => Finset.singleton_nonempty i, ?_, ?_⟩
  · intro i k
    obtain rfl : i = k := Fin.ext (by
      have hi := i.isLt
      have hk := k.isLt
      omega)
    exact Or.inl (fun _ h => h)
  · intro i
    exact (faceCenter_singleton v i).symm

/-- Deleting position i embeds every face of the child as an indexed face of
the parent. The last vertex added by coning is the center of all positions. -/
theorem cons {j p : ℕ} (v : Fin (j+2) → BarySimplex p) (i : Fin (j+2))
    (w : Fin (j+1) → BarySimplex p) (flag : Flag (fun k => v (i.succAbove k)) w) :
    Flag v (Fin.cons (center (j+1) v) w) := by
  obtain ⟨F, hn, cmp, eqn⟩ := flag
  let e : Fin (j+1) ↪ Fin (j+2) := ⟨i.succAbove, fun _ _ h => Fin.succAbove_right_inj.mp h⟩
  let G : Fin (j+2) → Finset (Fin (j+2)) := Fin.cons Finset.univ (fun a => (F a).image e)
  have ng (k : Fin (j+2)) : (G k).Nonempty :=
    Fin.cases Finset.univ_nonempty (fun a => (hn a).image e) k
  refine ⟨G, ng, ?_, ?_⟩
  · intro a b
    refine Fin.cases ?_ (fun a' => ?_) a
    · exact Or.inr (Finset.subset_univ _)
    · refine Fin.cases ?_ (fun b' => ?_) b
      · exact Or.inl (Finset.subset_univ _)
      · change (F a').image e ⊆ (F b').image e ∨ (F b').image e ⊆ (F a').image e
        exact (cmp a' b').imp (fun h => Finset.image_mono e h) (fun h => Finset.image_mono e h)
  · intro a
    refine Fin.cases ?_ (fun b => ?_) a
    · exact center_eq_full v
    · exact (eqn b).trans (faceCenter_image v e _ (hn b))

theorem mesh {j p : ℕ} {v w : Fin (j+1) → BarySimplex p} (flag : Flag v w)
    {D : ℝ} (hD : 0 ≤ D) (diam : ∀ a b, dist (v a) (v b) ≤ D) :
    ∀ a b, dist (w a) (w b) ≤ ((j : ℝ) / (j+1)) * D := by
  obtain ⟨F, hn, comparable, eqn⟩ := flag
  intro a b
  rw [eqn a, eqn b]
  rcases comparable a b with ab | ba
  · rw [dist_comm]
    exact nested_distance v (hn a) ab hD (fun i _ k _ => diam i k)
  · exact nested_distance v (hn b) ba hD (fun i _ k _ => diam i k)

/-- The common quantitative bound goes to zero at every fixed dimension,
including the zero-dimensional case. -/
theorem eventually_small (j : ℕ) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ((j : ℝ) / (j+1))^N * D < ε := by
  have nonneg : (0 : ℝ) ≤ (j : ℝ) / (j+1) := by positivity
  have below : (j : ℝ) / (j+1) < 1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have tend : Tendsto (fun N : ℕ => ((j : ℝ) / (j+1))^N * D) atTop (𝓝 ((0 : ℝ)*D)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one nonneg below).mul tendsto_const_nhds
  rw [zero_mul] at tend
  exact Filter.eventually_atTop.mp (tend.eventually (Iio_mem_nhds hε))

end W863SubdivisionFlags

-- W863WordSubdivision
/- Rational chains on ordered lists of vertices, with deletion boundary and prefix cone. -/

namespace W863WordSubdivision

export WordPrism (Word Words drop prepend drop_zero drop_succ mapVertices mapVertices_single cone cone_single ext_single_one boundary boundary_single augmentation augmentation_single augmentation_boundary boundary_cone_zero boundary_cone map_cone map_boundary boundary_boundary)
end W863WordSubdivision

-- W863SubdivisionOperator
/- Subdivide a positive-dimensional word by coning its subdivided oriented boundary
at its center. Centers need no symmetry for the boundary identity. Vertex maps
that carry the chosen centers to centers commute with the resulting operator. -/

namespace W863WordSubdivision

open scoped BigOperators

abbrev Centers (V : Type*) := (j : ℕ) → Word j V → V

noncomputable def subdivide {V : Type*} (center : Centers V) :
    (j : ℕ) → Words j V →ₗ[ℚ] Words j V
  | 0 => LinearMap.id
  | j + 1 => Finsupp.linearCombination ℚ (fun v : Word (j + 1) V =>
      cone (center (j + 1) v) j (subdivide center j (boundary j (Finsupp.single v 1))))

theorem subdivide_zero {V : Type*} (center : Centers V) (c : Words 0 V) :
    subdivide center 0 c = c := rfl

theorem subdivide_single_succ {V : Type*} (center : Centers V) {j : ℕ}
    (v : Word (j + 1) V) :
    subdivide center (j + 1) (Finsupp.single v 1) =
      cone (center (j + 1) v) j (subdivide center j (boundary j (Finsupp.single v 1))) := by
  rw [subdivide, Finsupp.linearCombination_single, one_smul]

theorem boundary_subdivide {V : Type*} (center : Centers V) (j : ℕ) (c : Words (j + 1) V) :
    boundary j (subdivide center (j + 1) c) = subdivide center j (boundary j c) := by
  induction j with
  | zero =>
    have h : (boundary 0).comp (subdivide center 1) = (subdivide center 0).comp (boundary 0) := by
      apply ext_single_one
      intro v
      change boundary 0 (subdivide center 1 (Finsupp.single v 1)) =
        subdivide center 0 (boundary 0 (Finsupp.single v 1))
      rw [subdivide_single_succ]
      simp only [subdivide_zero, boundary_cone_zero, augmentation_boundary, Finsupp.single_zero,
        sub_zero]
    exact DFunLike.congr_fun h c
  | succ j ih =>
    have h : (boundary (j+1)).comp (subdivide center (j+2)) =
        (subdivide center (j+1)).comp (boundary (j+1)) := by
      apply ext_single_one
      intro v
      change boundary (j+1) (subdivide center (j+2) (Finsupp.single v 1)) =
        subdivide center (j+1) (boundary (j+1) (Finsupp.single v 1))
      rw [subdivide_single_succ, boundary_cone, ih, boundary_boundary, map_zero, map_zero,
        sub_zero]
    exact DFunLike.congr_fun h c

theorem map_subdivide {V W : Type*} (f : V → W) (centerV : Centers V) (centerW : Centers W)
    (hcenter : ∀ j (v : Word j V), f (centerV j v) = centerW j (f ∘ v))
    (j : ℕ) (c : Words j V) :
    mapVertices f j (subdivide centerV j c) = subdivide centerW j (mapVertices f j c) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : (mapVertices f (j+1)).comp (subdivide centerV (j+1)) =
        (subdivide centerW (j+1)).comp (mapVertices f (j+1)) := by
      apply ext_single_one
      intro v
      change mapVertices f (j+1) (subdivide centerV (j+1) (Finsupp.single v 1)) =
        subdivide centerW (j+1) (mapVertices f (j+1) (Finsupp.single v 1))
      rw [subdivide_single_succ, map_cone, ih, map_boundary]
      simp only [mapVertices_single, subdivide_single_succ, hcenter]
    exact DFunLike.congr_fun h c

private theorem cone_support {V : Type*} (a : V) {j : ℕ} (c : Words j V) (t : Word (j+1) V)
    (ht : t ∈ (cone a j c).support) : ∃ w ∈ c.support, t = prepend a w := by
  classical
  let f : Word j V ↪ Word (j+1) V := ⟨prepend a, fun v w eq => by
    simpa only [drop_zero] using congrArg (fun s => drop s 0) eq⟩
  change t ∈ (Finsupp.mapDomain f c).support at ht
  rw [Finsupp.support_mapDomain_embedding] at ht
  obtain ⟨w, hw, heq⟩ := Finset.mem_map.mp ht
  exact ⟨w, hw, heq.symm⟩

/-- Every surviving top word is the full-word center followed by a word from
one of the subdivided facets. Cancellations can only remove possibilities. -/
theorem mem_subdivide_single_succ {V : Type*} (center : Centers V) {j : ℕ}
    (v : Word (j+1) V) (t : Word (j+1) V)
    (ht : t ∈ (subdivide center (j+1) (Finsupp.single v 1)).support) :
    ∃ i : Fin (j+2), ∃ w ∈ (subdivide center j (Finsupp.single (drop v i) 1)).support,
      t = prepend (center (j+1) v) w := by
  classical
  rw [subdivide_single_succ] at ht
  obtain ⟨w, hw, rfl⟩ := cone_support _ _ _ ht
  rw [boundary_single, map_sum] at hw
  obtain ⟨i, _, hi⟩ := Finsupp.mem_support_finsetSum w hw
  refine ⟨i, w, ?_, rfl⟩
  rw [map_zsmul, Finsupp.mem_support_iff] at hi
  apply Finsupp.mem_support_iff.mpr
  intro hz
  exact hi (by rw [Finsupp.smul_apply, hz, smul_zero])

end W863WordSubdivision

-- W863WordMesh
/- Certified mesh of the surviving words of the signed, iterated subdivision
operator. Support is read after rational coefficients of identical words have
been combined. -/

namespace W863WordMesh

open OMA.S_wp_hodge_conjecture W863SubdivisionCenters W863SubdivisionFlags
open W863WordSubdivision
open scoped Function BigOperators

theorem surviving_flag {p j : ℕ} (v w : Word j (BarySimplex p))
    (hw : w ∈ (subdivide center j (Finsupp.single v 1)).support) : Flag v w := by
  classical
  induction j with
  | zero =>
    have e : w = v := by simpa [subdivide_zero] using hw
    subst w
    exact W863SubdivisionFlags.zero v
  | succ k ih =>
    obtain ⟨i, u, hu, rfl⟩ := mem_subdivide_single_succ center v w hw
    exact W863SubdivisionFlags.cons v i u (ih (drop v i) u hu)

def Diameter {p j : ℕ} (D : ℝ) (w : Word j (BarySimplex p)) : Prop :=
  ∀ a b, dist (w a) (w b) ≤ D

noncomputable def bounded (j p : ℕ) (D : ℝ) : Submodule ℚ (Words j (BarySimplex p)) :=
  Finsupp.supported ℚ ℚ {w | Diameter D w}

theorem mem_bounded {j p : ℕ} (D : ℝ) (c : Words j (BarySimplex p)) :
    c ∈ bounded j p D ↔ ∀ w ∈ c.support, Diameter D w := by
  change ((↑c.support : Set (Word j (BarySimplex p))) ⊆ {w | Diameter D w}) ↔ _
  exact ⟨fun h _ hw => h hw, fun h w hw => h w hw⟩

theorem one_step {j p : ℕ} (D : ℝ) (hD : 0 ≤ D) :
    bounded j p D ≤ (bounded j p (((j : ℝ) / (j+1)) * D)).comap (subdivide center j) := by
  classical
  rw [bounded, Finsupp.supported_eq_span_single ℚ _, Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  change subdivide center j (Finsupp.single v 1) ∈ bounded j p _
  apply (mem_bounded _ _).mpr
  intro w hw
  exact W863SubdivisionFlags.mesh (surviving_flag v w hw) hD hv

theorem iterated {j p : ℕ} (D : ℝ) (hD : 0 ≤ D) (c : Words j (BarySimplex p))
    (hc : c ∈ bounded j p D) (N : ℕ) :
    ((subdivide center j)^[N]) c ∈ bounded j p (((j : ℝ) / (j+1))^N * D) := by
  induction N with
  | zero => simpa using hc
  | succ N ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact one_step _ (mul_nonneg (pow_nonneg (by positivity) _) hD) ih

theorem mix_mem_hull {p j : ℕ} (w : Word j (BarySimplex p)) (u : BarySimplex j) :
    (W863AffineWords.mix w u).val ∈
      convexHull ℝ ((fun i => (w i).val) '' ((Finset.univ : Finset (Fin (j+1))) : Set _)) := by
  change (∑ i, u.val i • (w i).val) ∈ _
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => u.property.1 i) u.property.2
    (fun i _ => subset_convexHull ℝ _ ⟨i, Finset.mem_univ _, rfl⟩)

theorem mix_diameter {p j : ℕ} (w : Word j (BarySimplex p)) {D : ℝ} (hw : Diameter D w)
    (u v : BarySimplex j) : dist (W863AffineWords.mix w u) (W863AffineWords.mix w v) ≤ D :=
  W863SubdivisionMesh.hull_diameter (fun i => (w i).val) Finset.univ
    (fun a _ b _ => hw a b) (mix_mem_hull w u) (mix_mem_hull w v)

/-- The degree j is fixed and there is a single depth after which all outputs,
including the entire affine image of each surviving word, are small. -/
theorem eventually_small {j p : ℕ} (c : Words j (BarySimplex p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ w ∈ (((subdivide center j)^[N]) c).support,
      ∀ u v : BarySimplex j, dist (W863AffineWords.mix w u) (W863AffineWords.mix w v) < ε := by
  let D := Metric.diam (Set.univ : Set (BarySimplex p))
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hc : c ∈ bounded j p D := (mem_bounded D c).mpr fun w _ a b =>
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ (w a)) (Set.mem_univ (w b))
  obtain ⟨K, hK⟩ := W863SubdivisionFlags.eventually_small j D hε
  refine ⟨K, fun N hN w hw u v => ?_⟩
  exact (mix_diameter w ((mem_bounded _ _).mp (iterated D hD c hc N) w hw) u v).trans_lt (hK N hN)

end W863WordMesh

-- W863WordRealization
/- Evaluation on a singular simplex transports both the alternating
boundary and any operation natural under affine evaluation of vertex lists. -/
namespace W863WordRealization

open OMA.S_wp_hodge_conjecture W863AffineWords
open W863WordSubdivision hiding boundary
open scoped BigOperators

theorem mix_assoc {a b p : ℕ} (v : Word b (BarySimplex p)) (w : Word a (BarySimplex b))
    (u : BarySimplex a) : mix v (mix w u) = mix (mix v ∘ w) u := by
  apply Subtype.ext
  funext i
  simp only [mix_val_apply, Function.comp_apply, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ q, ∑ r, u.val r * (w r).val q * (v q).val i := rfl
    _ = ∑ r, ∑ q, u.val r * (w r).val q * (v q).val i := Finset.sum_comm
    _ = _ := by simp only [mul_assoc]

theorem mix_vertex {j n : ℕ} (v : Word j (BarySimplex n)) (a : Fin (j+1)) :
    mix v (_root_.stdSimplex.vertex (S := ℝ) a) = v a := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply]
  change (∑ b, (Pi.single a 1 : Fin (j+1) → ℝ) b * (v b).val i) = (v a).val i
  simp [Pi.single_apply, ite_mul]

noncomputable def original (j : ℕ) : Words j (BarySimplex j) :=
  Finsupp.single (fun i => _root_.stdSimplex.vertex (S := ℝ) i) 1

theorem map_original {j n : ℕ} (v : Word j (BarySimplex n)) :
    mapVertices (mix v) j (original j) = Finsupp.single v 1 := by
  unfold original
  rw [mapVertices_single]
  exact congrArg (fun w : Word j (BarySimplex n) => Finsupp.single w (1 : ℚ))
    (funext (mix_vertex v))

variable {E : Type*} [TopologicalSpace E]

theorem realize_original {j : ℕ} (s : Simplex j E) :
    realize s j (original j) = Finsupp.single s 1 := by
  unfold original
  rw [realize_single]
  exact congrArg (fun t : Simplex j E => Finsupp.single t (1 : ℚ))
    (ContinuousMap.ext fun u => congrArg s (mix_vertices u))

theorem realize_under {j n p : ℕ} (s : Simplex p E) (v : Word n (BarySimplex p))
    (c : Words j (BarySimplex n)) :
    realize (evaluate s v) j c = realize s j (mapVertices (mix v) j c) := by
  have h : realize (evaluate s v) j = (realize s j).comp (mapVertices (mix v) j) := by
    apply ext_single_one
    intro w
    rw [LinearMap.comp_apply, mapVertices_single, realize_single, realize_single]
    exact congrArg (fun t : Simplex j E => Finsupp.single t (1 : ℚ))
      (ContinuousMap.ext fun u => congrArg s (mix_assoc v w u))
  exact DFunLike.congr_fun h c

private theorem boundary_unit {j : ℕ} (s : Simplex (j+1) E) :
    boundary j (Finsupp.single s 1) =
      ∑ i : Fin (j+2), (-1 : ℤ)^i.val • Finsupp.single (simplexFace s i) (1 : ℚ) := by
  unfold boundary
  rw [Finsupp.linearCombination_single, one_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.smul_single, zsmul_eq_mul]
  simp

theorem realize_boundary {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words (j+1) (BarySimplex n)) :
    boundary j (realize s (j+1) c) = realize s j (W863WordSubdivision.boundary j c) := by
  have h : (boundary j).comp (realize s (j+1)) =
      (realize s j).comp (W863WordSubdivision.boundary j) := by
    apply ext_single_one
    intro v
    change boundary j (realize s (j+1) (Finsupp.single v 1)) =
      realize s j (W863WordSubdivision.boundary j (Finsupp.single v 1))
    rw [realize_single, boundary_unit, boundary_single, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, realize_single, evaluate_face, W863WordSubdivision.drop]
  exact DFunLike.congr_fun h c

/-- Use the same chain in the model simplex on every singular generator. -/
noncomputable def lift (j l : ℕ) (T : Words l (BarySimplex j)) : Chain j E →ₗ[ℚ] Chain l E :=
  Finsupp.linearCombination ℚ fun s => realize s l T

theorem lift_single (j l : ℕ) (T : Words l (BarySimplex j)) (s : Simplex j E) (q : ℚ) :
    lift j l T (Finsupp.single s q) = q • realize s l T := by
  unfold lift
  rw [Finsupp.linearCombination_single]

theorem lift_realize {j l n : ℕ} (F : (p : ℕ) → Words j (BarySimplex p) →ₗ[ℚ] Words l (BarySimplex p))
    (natural : ∀ (p : ℕ) (v : Word j (BarySimplex p)) (w : Words j (BarySimplex j)),
      mapVertices (mix v) l (F j w) = F p (mapVertices (mix v) j w))
    (s : Simplex n E) (c : Words j (BarySimplex n)) :
    lift j l (F j (original j)) (realize s j c) = realize s l (F n c) := by
  have h : (lift j l (F j (original j))).comp (realize s j) = (realize s l).comp (F n) := by
    apply ext_single_one
    intro v
    simp only [LinearMap.comp_apply, realize_single, lift_single, one_smul]
    rw [realize_under, natural, map_original]
  exact DFunLike.congr_fun h c

/-- Every nonzero output simplex maps into the image of a single nonzero input
simplex. This remains true even when multiple words have the same realization. -/
theorem lift_ranges (j l : ℕ) (T : Words l (BarySimplex j)) (c : Chain j E)
    (t : Simplex l E) (ht : lift j l T c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s := by
  classical
  let S := {t : Simplex l E | ∃ s ∈ c.support, Set.range t ⊆ Set.range s}
  let V := Finsupp.supported ℚ ℚ S
  have good (s : Simplex j E) (hs : s ∈ c.support) : realize s l T ∈ V := by
    change ↑(realize s l T).support ⊆ S
    intro z hz
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp
      (Finsupp.mapDomain_support (f := evaluate s) (s := T) hz)
    exact ⟨s, hs, by rintro _ ⟨u, rfl⟩; exact ⟨mix v u, rfl⟩⟩
  have total : lift j l T c ∈ V := by
    change (∑ s ∈ c.support, c s • realize s l T) ∈ V
    exact V.sum_mem fun s hs => V.smul_mem _ (good s hs)
  have hsub : ↑(lift j l T c).support ⊆ S := total
  exact hsub (Finsupp.mem_support_iff.mpr ht)

end W863WordRealization

-- W863WordHomotopy
/- A natural chain homotopy from subdivision to the identity on vertex
words. Cone each generator's discrepancy to its first vertex after removing
the correction already constructed on the boundary. -/

namespace W863WordHomotopy

open W863WordSubdivision

variable {V W : Type*}

noncomputable def homotopy (center : (j : ℕ) → Word j V → V) :
    (j : ℕ) → Words j V →ₗ[ℚ] Words (j+1) V
  | 0 => 0
  | j+1 => Finsupp.linearCombination ℚ fun v =>
      cone (v 0) (j+1)
        (Finsupp.single v 1 - subdivide center (j+1) (Finsupp.single v 1) -
          homotopy center j (boundary j (Finsupp.single v 1)))

private noncomputable def residual (center : (j : ℕ) → Word j V → V) (j : ℕ) :
    Words (j+1) V →ₗ[ℚ] Words (j+1) V :=
  (LinearMap.id - subdivide center (j+1)) - (homotopy center j).comp (boundary j)

private theorem residual_apply (center : (j : ℕ) → Word j V → V) (j : ℕ) (c : Words (j+1) V) :
    residual center j c = c - subdivide center (j+1) c - homotopy center j (boundary j c) := rfl

private theorem homotopy_unit (center : (j : ℕ) → Word j V → V) (j : ℕ) (v : Word (j+1) V) :
    homotopy center (j+1) (Finsupp.single v 1) =
      cone (v 0) (j+1) (residual center j (Finsupp.single v 1)) := by
  rw [residual_apply]
  change Finsupp.linearCombination ℚ _ (Finsupp.single v 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

private theorem step (center : (j : ℕ) → Word j V → V) (j : ℕ)
    (closed : ∀ c, boundary j (residual center j c) = 0) :
    (boundary (j+1)).comp (homotopy center (j+1)) = residual center j := by
  apply ext_single_one
  intro v
  rw [LinearMap.comp_apply, homotopy_unit, boundary_cone, closed, map_zero, sub_zero]

private theorem identityMaps (center : (j : ℕ) → Word j V → V) (j : ℕ) :
    (boundary (j+1)).comp (homotopy center (j+1)) = residual center j := by
  induction j with
  | zero =>
    apply step
    intro c
    rw [residual_apply, map_sub, map_sub, boundary_subdivide]
    simp only [homotopy, subdivide_zero, LinearMap.zero_apply, map_zero, sub_self]
  | succ j ih =>
    apply step
    intro c
    have prev := DFunLike.congr_fun ih (boundary (j+1) c)
    change boundary (j+1) (homotopy center (j+1) (boundary (j+1) c)) = _ at prev
    rw [residual_apply, map_sub, map_sub, boundary_subdivide, prev, residual_apply,
      boundary_boundary, map_zero, sub_zero, sub_self]

theorem boundary_homotopy_zero (center : (j : ℕ) → Word j V → V) (c : Words 0 V) :
    boundary 0 (homotopy center 0 c) = c - subdivide center 0 c := by
  simp only [homotopy, subdivide_zero, LinearMap.zero_apply, map_zero, sub_self]

theorem boundary_homotopy_succ (center : (j : ℕ) → Word j V → V) (j : ℕ) (c : Words (j+1) V) :
    boundary (j+1) (homotopy center (j+1) c) =
      c - subdivide center (j+1) c - homotopy center j (boundary j c) :=
  DFunLike.congr_fun (identityMaps center j) c

theorem map_homotopy (f : V → W) (vCenter : (j : ℕ) → Word j V → V)
    (wCenter : (j : ℕ) → Word j W → W)
    (centers : ∀ j v, f (vCenter j v) = wCenter j (f ∘ v)) (j : ℕ) (c : Words j V) :
    mapVertices f (j+1) (homotopy vCenter j c) = homotopy wCenter j (mapVertices f j c) := by
  have natural (j : ℕ) : (mapVertices f (j+1)).comp (homotopy vCenter j) =
      (homotopy wCenter j).comp (mapVertices f j) := by
    induction j with
    | zero =>
      apply LinearMap.ext
      intro a
      simp only [LinearMap.comp_apply, homotopy, LinearMap.zero_apply, map_zero]
    | succ j ih =>
      apply ext_single_one
      intro v
      simp only [LinearMap.comp_apply, mapVertices_single, homotopy_unit, map_cone,
        residual_apply, map_sub, map_subdivide f vCenter wCenter centers]
      have prev := DFunLike.congr_fun ih (boundary j (Finsupp.single v 1))
      change mapVertices f (j+1) (homotopy vCenter j _) = homotopy wCenter j _ at prev
      rw [prev, map_boundary, mapVertices_single]
      simp only [Function.comp_apply]
  exact DFunLike.congr_fun (natural j) c

end W863WordHomotopy

-- W863RegisteredSubdivision
/- Signed barycentric subdivision and its support-preserving chain
homotopy on the literal rational singular chains of the registered problem. -/
namespace W863RegisteredSubdivision

open OMA.S_wp_hodge_conjecture W863AffineWords W863WordRealization W863SubdivisionCenters
open W863WordSubdivision hiding boundary
open scoped BigOperators

variable {E : Type*} [TopologicalSpace E]

noncomputable def subdivision (j : ℕ) : Chain j E →ₗ[ℚ] Chain j E :=
  lift j j (subdivide center j (original j))

noncomputable def correction (j : ℕ) : Chain j E →ₗ[ℚ] Chain (j+1) E :=
  lift j (j+1) (W863WordHomotopy.homotopy center j (original j))

private theorem affine_center {a b p : ℕ} (v : Word b (BarySimplex p))
    (w : Word a (BarySimplex b)) : mix v (center a w) = center a (mix v ∘ w) :=
  mix_assoc v w _root_.stdSimplex.barycenter

theorem subdivision_realize {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words j (BarySimplex n)) :
    subdivision j (realize s j c) = realize s j (subdivide center j c) :=
  lift_realize (fun p => subdivide (center (p := p)) j)
    (fun _ v w => map_subdivide (mix v) _ _ (fun _ u => affine_center v u) j w) s c

theorem correction_realize {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words j (BarySimplex n)) :
    correction j (realize s j c) = realize s (j+1) (W863WordHomotopy.homotopy center j c) :=
  lift_realize (fun p => W863WordHomotopy.homotopy (center (p := p)) j)
    (fun _ v w => W863WordHomotopy.map_homotopy (mix v) _ _ (fun _ u => affine_center v u) j w) s c

private theorem ext_chain {j : ℕ} {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f g : Chain j E →ₗ[ℚ] M) (he : ∀ s, f (Finsupp.single s 1) = g (Finsupp.single s 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro s q
  have split : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [split, map_smul, map_smul, he]

theorem boundary_subdivision (j : ℕ) (c : Chain (j+1) E) :
    boundary j (subdivision (j+1) c) = subdivision j (boundary j c) := by
  have h : (boundary j).comp (subdivision (E := E) (j+1)) = (subdivision j).comp (boundary j) := by
    apply ext_chain
    intro s
    change boundary j (subdivision (j+1) (Finsupp.single s 1)) =
      subdivision j (boundary j (Finsupp.single s 1))
    rw [← realize_original s]
    simp only [subdivision_realize, realize_boundary, boundary_subdivide]
  exact DFunLike.congr_fun h c

theorem boundary_correction_zero (c : Chain 0 E) :
    boundary 0 (correction 0 c) = c - subdivision 0 c := by
  have h : (boundary 0).comp (correction (E := E) 0) = LinearMap.id - subdivision 0 := by
    apply ext_chain
    intro s
    change boundary 0 (correction 0 (Finsupp.single s 1)) =
      Finsupp.single s 1 - subdivision 0 (Finsupp.single s 1)
    rw [← realize_original s]
    simp only [correction_realize, subdivision_realize, realize_boundary,
      W863WordHomotopy.boundary_homotopy_zero, map_sub]
  exact DFunLike.congr_fun h c

theorem boundary_correction_succ (j : ℕ) (c : Chain (j+1) E) :
    boundary (j+1) (correction (j+1) c) =
      c - subdivision (j+1) c - correction j (boundary j c) := by
  have h : (boundary (j+1)).comp (correction (E := E) (j+1)) =
      (LinearMap.id - subdivision (j+1)) - (correction j).comp (boundary j) := by
    apply ext_chain
    intro s
    change boundary (j+1) (correction (j+1) (Finsupp.single s 1)) =
      Finsupp.single s 1 - subdivision (j+1) (Finsupp.single s 1) -
        correction j (boundary j (Finsupp.single s 1))
    rw [← realize_original s]
    simp only [correction_realize, subdivision_realize, realize_boundary,
      W863WordHomotopy.boundary_homotopy_succ, map_sub]
  exact DFunLike.congr_fun h c

theorem boundary_correction_cycle {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    boundary j (correction j c) = c - subdivision j c := by
  cases j with
  | zero => exact boundary_correction_zero c
  | succ j =>
    change boundary j c = 0 at hc
    rw [boundary_correction_succ, hc, map_zero, sub_zero]

theorem subdivision_ranges {j : ℕ} (c : Chain j E) (t : Simplex j E) (ht : subdivision j c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s :=
  lift_ranges j j _ c t ht

theorem correction_ranges {j : ℕ} (c : Chain j E) (t : Simplex (j+1) E) (ht : correction j c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s :=
  lift_ranges j (j+1) _ c t ht

theorem iterate_realize {n : ℕ} (s : Simplex n E) (j N : ℕ) (c : Words j (BarySimplex n)) :
    ((subdivision j)^[N]) (realize s j c) = realize s j (((subdivide center j)^[N]) c) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, subdivision_realize, Function.iterate_succ_apply']

theorem iterate_single {j : ℕ} (s : Simplex j E) (N : ℕ) :
    ((subdivision j)^[N]) (Finsupp.single s 1) =
      realize s j (((subdivide center j)^[N]) (original j)) := by
  rw [← realize_original s, iterate_realize]

private theorem iterate_decomp {j : ℕ} (N : ℕ) (c : Chain j E) :
    ((subdivision j)^[N]) c =
      ∑ s ∈ c.support, c s • ((subdivision j)^[N]) (Finsupp.single s 1) := by
  classical
  induction N with
  | zero =>
    change c = ∑ s ∈ c.support, c s • Finsupp.single s 1
    simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum] using (Finsupp.sum_single c).symm
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_smul, Function.iterate_succ_apply']

/-- The same iterate works on a finite chain and on each of its generators.
Any output with nonzero coefficient survives on at least one original generator. -/
theorem iterate_preimage {j : ℕ} (c : Chain j E) (N : ℕ) (t : Simplex j E)
    (ht : ((subdivision j)^[N]) c t ≠ 0) :
    ∃ s ∈ c.support, t ∈ (((subdivision j)^[N]) (Finsupp.single s 1)).support := by
  classical
  let A := {u : Simplex j E | ∃ s ∈ c.support,
    u ∈ (((subdivision j)^[N]) (Finsupp.single s 1)).support}
  let V := Finsupp.supported ℚ ℚ A
  have total : ((subdivision j)^[N]) c ∈ V := by
    rw [iterate_decomp N c]
    exact V.sum_mem fun s hs => V.smul_mem _ (show ((subdivision j)^[N]) (Finsupp.single s 1) ∈ V from
      fun _ hu => ⟨s, hs, hu⟩)
  have contained : ↑(((subdivision j)^[N]) c).support ⊆ A := total
  exact contained (Finsupp.mem_support_iff.mpr ht)

end W863RegisteredSubdivision

-- W863SmallChains
/- Lebesgue subdivision in the literal registered rational singular chains.
For an open family it is enough that its union covers the input chain's
actual simplices. A single depth works for every term and every later depth. -/

namespace W863SmallChains

open OMA.S_wp_hodge_conjecture W863AffineWords W863WordRealization
open W863SubdivisionCenters W863RegisteredSubdivision
open scoped Function
open Set

variable {E I : Type*} [TopologicalSpace E]

noncomputable def small (j : ℕ) (U : I → Set E) : Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | ∃ i, ∀ x, s x ∈ U i}

theorem mem_small {j : ℕ} (U : I → Set E) (c : Chain j E) :
    c ∈ small j U ↔ ∀ s ∈ c.support, ∃ i, ∀ x, s x ∈ U i := by
  change ((↑c.support : Set _) ⊆ {s : Simplex j E | ∃ i, ∀ x, s x ∈ U i}) ↔ _
  exact ⟨fun h _ hs => h hs, fun h s hs => h s hs⟩

theorem eventually_single {j : ℕ} (s : Simplex j E) (U : I → Set E)
    (opened : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, s x ∈ U i) :
    ∃ K : ℕ, ∀ N ≥ K, ((subdivision j)^[N]) (Finsupp.single s (1:ℚ)) ∈ small j U := by
  classical
  have covered : (Set.univ : Set (BarySimplex j)) ⊆ ⋃ i, s ⁻¹' U i := by
    intro x _
    obtain ⟨i, hi⟩ := cover x
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨δ, hδ, ball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun i => (opened i).preimage s.continuous) covered
  obtain ⟨K, mesh⟩ := W863WordMesh.eventually_small (original j) hδ
  refine ⟨K, fun N hN => ?_⟩
  rw [iterate_single]
  apply (mem_small U _).mpr
  intro t ht
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
    (f := evaluate s) (s := ((W863WordSubdivision.subdivide center j)^[N]) (original j)) ht)
  let z : BarySimplex j := _root_.stdSimplex.barycenter
  obtain ⟨i, hi⟩ := ball (mix w z) (Set.mem_univ _)
  exact ⟨i, fun x => hi (mesh N hN w hw x z)⟩

/-- Finite support permits one depth, even with duplicate or cancelling
simplices. No global Lebesgue number on the target space is necessary. -/
theorem eventually_subordinate {j : ℕ} (c : Chain j E) (U : I → Set E)
    (opened : ∀ i, IsOpen (U i)) (cover : ∀ s ∈ c.support, ∀ x, ∃ i, s x ∈ U i) :
    ∃ K : ℕ, ∀ N ≥ K, ((subdivision j)^[N]) c ∈ small j U := by
  classical
  have good (s : ↥c.support) := eventually_single s.val U opened (cover s.val s.property)
  let threshold (s : ↥c.support) := Classical.choose (good s)
  refine ⟨Finset.univ.sup threshold, fun N hN => ?_⟩
  apply (mem_small U _).mpr
  intro w hw
  obtain ⟨s, hs, sw⟩ := iterate_preimage c N w (Finsupp.mem_support_iff.mp hw)
  let t : ↥c.support := ⟨s, hs⟩
  have low : threshold t ≤ Finset.univ.sup threshold := Finset.le_sup (Finset.mem_univ t)
  exact (mem_small U _).mp (Classical.choose_spec (good t) N (low.trans hN)) w sw

/-- The diameter bound is strict and is uniform over all simplices that
survive at every depth beyond the selected input-chain threshold. -/
theorem eventually_diameter {A : Type*} [PseudoMetricSpace A] {j : ℕ} (c : Chain j A)
    {r : ℝ} (hr : 0 < r) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ s ∈ (((subdivision j)^[N]) c).support,
      ∀ x y, dist (s x) (s y) < r := by
  let U : A → Set A := fun a => Metric.ball a (r/2)
  have cov (s : Simplex j A) (_ : s ∈ c.support) (x : BarySimplex j) : ∃ a, s x ∈ U a :=
    ⟨s x, Metric.mem_ball_self (half_pos hr)⟩
  obtain ⟨K, hK⟩ := eventually_subordinate c U (fun _ => Metric.isOpen_ball) cov
  refine ⟨K, fun N hN s hs x y => ?_⟩
  obtain ⟨a, ha⟩ := (mem_small U _).mp (hK N hN) s hs
  have hx : dist (s x) a < r/2 := ha x
  have hy : dist (s y) a < r/2 := ha y
  calc
    _ ≤ dist (s x) a + dist a (s y) := dist_triangle _ _ _
    _ < r/2 + r/2 := add_lt_add hx (by rwa [dist_comm])
    _ = r := add_halves r

end W863SmallChains

-- W863SubdivisionInvariance
/- Every finite subdivision iterate of a supported cycle is homologous to
that cycle through a chain in the same subset. -/
namespace W863RegisteredSubdivision

open OMA.S_wp_hodge_conjecture W863SupportClasses

variable {E : Type*} [TopologicalSpace E]

private theorem inside_of_ranges {j l : ℕ} {X : Set E} {c : Chain j E} {a : Chain l E}
    (inside : ChainIn X c)
    (ranges : ∀ t, a t ≠ 0 → ∃ s ∈ c.support, Set.range t ⊆ Set.range s) : ChainIn X a := by
  intro t ht u
  obtain ⟨s, hs, sub⟩ := ranges t ht
  obtain ⟨v, he⟩ := sub (Set.mem_range_self u)
  rw [← he]
  exact inside s (Finsupp.mem_support_iff.mp hs) v

theorem iterate_inside {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E) (hx : ChainIn X c) :
    ChainIn X (((subdivision j)^[N]) c) := by
  induction N with
  | zero => exact hx
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact inside_of_ranges ih (subdivision_ranges _)

theorem correction_inside {j : ℕ} {X : Set E} (c : Chain j E) (hx : ChainIn X c) :
    ChainIn X (correction j c) := inside_of_ranges hx (correction_ranges c)

private theorem subdivision_cycle {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    IsCycle (subdivision j c) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j c = 0 at hc
    change boundary j (subdivision (j+1) c) = 0
    rw [boundary_subdivision, hc, map_zero]

theorem iterate_cycle {j : ℕ} (N : ℕ) (c : Chain j E) (hc : IsCycle c) :
    IsCycle (((subdivision j)^[N]) c) := by
  induction N with
  | zero => exact hc
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact subdivision_cycle _ ih

/-- Telescoping the individual supported corrections gives the original
cycle minus its iterate, with the registered boundary sign. -/
theorem iterate_filling {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E)
    (hx : ChainIn X c) (hc : IsCycle c) :
    ∃ b : Chain (j+1) E, ChainIn X b ∧ boundary j b = c - ((subdivision j)^[N]) c := by
  induction N with
  | zero =>
    exact ⟨0, (mem_supportedChains X _).mp (Submodule.zero_mem _), by simp⟩
  | succ N ih =>
    obtain ⟨b, hb, hbc⟩ := ih
    let d := ((subdivision j)^[N]) c
    have hdx : ChainIn X d := iterate_inside N c hx
    have hdc : IsCycle d := iterate_cycle N c hc
    refine ⟨b + correction j d, (mem_supportedChains X _).mp
      ((supportedChains (j+1) X).add_mem ((mem_supportedChains X _).mpr hb)
        ((mem_supportedChains X _).mpr (correction_inside d hdx))), ?_⟩
    rw [map_add, hbc, boundary_correction_cycle d hdc, Function.iterate_succ_apply']
    change c - d + (d - subdivision j d) = c - subdivision j d
    abel

theorem iterate_representative {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E)
    (hx : ChainIn X c) (hc : IsCycle c) :
    ChainIn X (((subdivision j)^[N]) c) ∧ IsCycle (((subdivision j)^[N]) c) ∧
      ∃ b : Chain (j+1) E, ChainIn X b ∧ boundary j b = c - ((subdivision j)^[N]) c :=
  ⟨iterate_inside N c hx, iterate_cycle N c hc, iterate_filling N c hx hc⟩

end W863RegisteredSubdivision

open OMA.S_wp_hodge_conjecture W863SmallChains W863RegisteredSubdivision

theorem two_opens :
  ∀ (E : Type) [TopologicalSpace E] (Y U V : Set E), IsOpen U → IsOpen V → Y ⊆ U ∪ V →
    ∀ (j : ℕ) (a : Chain j E), ChainIn Y a → IsCycle a →
    ∃ u : Chain j E, ChainIn Y u ∧ IsCycle u ∧
      (∀ s, u s ≠ 0 → (∀ x, s x ∈ U) ∨ (∀ x, s x ∈ V)) ∧
      ∃ b, ChainIn Y b ∧ boundary j b = a-u := by
  intro E tE Y U V opU opV cov j a ay az
  let O : Bool → Set E := fun k => if k then V else U
  have op (k : Bool) : IsOpen (O k) := by
    cases k
    · exact opU
    · exact opV
  have covered (s : Simplex j E) (hs : s ∈ a.support) (x : BarySimplex j) :
      ∃ k, s x ∈ O k := by
    rcases cov (ay s (Finsupp.mem_support_iff.mp hs) x) with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨N,hn⟩ := eventually_subordinate a O op covered
  obtain ⟨hy,hz,fill⟩ := iterate_representative N a ay az
  refine ⟨_,hy,hz,?_,fill⟩
  intro s hs
  obtain ⟨k,hk⟩ := (mem_small O _).mp (hn N le_rfl) s (Finsupp.mem_support_iff.mpr hs)
  cases k
  · exact Or.inl hk
  · exact Or.inr hk

end SmallChainsProof

end

section

open OMA.S_wp_hodge_conjecture MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section
namespace GraphTransfer

variable {q : ℕ}
variable {E D B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup B] [NormedSpace ℝ B]

-- Evaluation induction reused from the earlier simplex Stokes verification.
lemma eval_smooth {n : ℕ} {U E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : WithTop ℕ∞}
    {η : U → E [⋀^Fin n]→L[ℝ] ℂ} {v : U → Fin n → E}
    (hη : ContDiff ℝ r η) (hv : ∀ i, ContDiff ℝ r (fun x => v x i)) :
    ContDiff ℝ r (fun x => η x (v x)) := by
  induction n with
  | zero =>
    have eq : (fun x => η x (v x)) = fun x => η x 0 := by
      funext x
      rw [Subsingleton.elim (v x) 0]
    rw [eq]
    exact (ContinuousAlternatingMap.apply ℝ E ℂ (0 : Fin 0 → E)).contDiff.comp hη
  | succ n ih =>
    let l := (ContinuousAlternatingMap.curryLeftLI
      (𝕜 := ℝ) (E := E) (F := ℂ) (n := n)).toContinuousLinearMap
    have h := ih (v := fun x => Fin.tail (v x))
      ((l.contDiff.comp hη).clm_apply (hv 0)) (fun i => hv i.succ)
    have eq : (fun x => η x (v x)) =
        fun x => (l (η x) (v x 0)) (Fin.tail (v x)) := by
      funext x
      change η x (v x) = η x (Fin.cons (v x 0) (Fin.tail (v x)))
      rw [Fin.cons_self_tail]
    rw [eq]
    exact h

theorem from_evaluations [FiniteDimensional ℝ E] {r : ℕ∞ω} {a : D → E [⋀^Fin q]→L[ℝ] ℂ}
    (s : ∀ v, ContDiff ℝ r (fun x => a x v)) : ContDiff ℝ r a := by
  let I := Fin (Module.finrank ℝ E)
  let b : Module.Basis I ℝ E := Module.finBasis ℝ E
  let L : (E [⋀^Fin q]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin q → I) → ℂ) :=
    LinearMap.pi (fun v => (ContinuousAlternatingMap.apply ℝ E ℂ (fun i => b (v i))).toLinearMap)
  have inj : Function.Injective L := by
    intro u v he
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    apply b.ext_alternating
    intro w _
    exact congrFun he w
  obtain ⟨G,hG⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have cd : ContDiff ℝ r (fun x => L (a x)) :=
    contDiff_pi.mpr (fun w => s (fun i => b (w i)))
  have eq : a = G.toContinuousLinearMap ∘ (fun x => L (a x)) := by
    funext x
    exact (DFunLike.congr_fun hG (a x)).symm
  rw [eq]
  exact G.toContinuousLinearMap.contDiff.comp cd

def back (f : E → D) (a : AmbientForm D q) : AmbientForm E q :=
  fun x => (a (f x)).compContinuousLinearMap (fderiv ℝ f x)

lemma back_apply (f : E → D) (a : AmbientForm D q) (x : E) (v : Fin q → E) :
    back f a x v = a (f x) (fun i => fderiv ℝ f x (v i)) := rfl

theorem back_smooth [FiniteDimensional ℝ E] {f : E → D} (df : ContDiff ℝ ∞ f)
    {a : AmbientForm D q} (h : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (back f a) := by
  apply from_evaluations
  intro v
  have d : ContDiff ℝ ∞ (fderiv ℝ f) := df.fderiv_right (by simp)
  exact eval_smooth (v := fun x i => fderiv ℝ f x (v i)) (h.comp df)
    (fun i => d.clm_apply contDiff_const)

theorem back_comp {f : E → D} {g : D → B} (a : AmbientForm B q) {x : E}
    (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g (f x)) :
    back (g ∘ f) a x = back f (back g a) x := by
  unfold back
  rw [fderiv_comp x dg df]
  rfl

theorem back_eq {f g : E → D} (a : AmbientForm D q) {x : E} (h : f =ᶠ[𝓝 x] g) :
    back f a x = back g a x := by
  simp only [back,h.self_of_nhds,h.fderiv_eq]


end GraphTransfer
end

end

section

open OMA.S_wp_hodge_conjecture GraphTransfer MeasureTheory Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace ScalarDisk

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {q : ℕ} {P Q : AmbientForm E q} {f : E → ℂ} {x : E}

/-- Scalar functions regarded as degree-zero forms. -/
def asZero (f : E → ℂ) : AmbientForm E 0 :=
  fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f x)

lemma asZero_sm (s : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (asZero f) :=
  (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).toContinuousLinearEquiv.contDiff.comp s

lemma asZero_d (f : E → ℂ) (x v : E) :
    extDeriv (asZero f) x ![v] = fderiv ℝ f x v := by
  unfold asZero
  rw [extDeriv_constOfIsEmpty]
  rfl

lemma ext_sm (s : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (extDeriv P) :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=q) ℝ E ℂ).contDiff.comp
    (s.fderiv_right (by simp))

lemma ext_sub (sp : ContDiff ℝ ∞ P) (sq : ContDiff ℝ ∞ Q) (x : E) :
    extDeriv (P-Q) x = extDeriv P x - extDeriv Q x := by
  rw [sub_eq_add_neg,extDeriv_add (sp.differentiable (by simp) x)
    ((sq.differentiable (by simp) x).neg),← neg_one_smul ℝ Q,extDeriv_smul,neg_one_smul,sub_eq_add_neg]

end ScalarDisk
end

end

section

/-!
Stokes and tangency from @William7743's proof of R3.H2.R1.H2.
Charts and simplex coordinates adapted from @tharunekam. Projector identities
adapted from @AnilAlapati and @matthewalbert-tech.
https://github.com/William7743/open-math-agents/blob/013063e58e9bf4e17e662a02f3453ebe5f044e76/proofs/wp-hodge-conjecture.R3.H2.R1.H2.lean
https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean
-/
namespace VerifiedStokes

namespace W863SimplexInterior

open OMA.S_wp_hodge_conjecture
open Filter
open scoped Topology BigOperators

abbrev affine {j : ℕ} (t : BarySimplex j) : Param j := fun i => t.val i.succ

theorem affine_mem {j : ℕ} (t : BarySimplex j) :
    affine t ∈ OMA.S_wp_hodge_conjecture.stdSimplex j := by
  refine ⟨fun i => t.property.1 i.succ, ?_⟩
  have total := t.property.2
  rw [Fin.sum_univ_succ] at total
  change (∑ i : Fin j, t.val i.succ) ≤ 1
  linarith [t.property.1 0]

/-- Restore the omitted zeroth barycentric coordinate as one minus the other
coordinates' sum. This also applies to the zero-dimensional simplex. -/
noncomputable def bary {j : ℕ} (u : Param j)
    (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex j) : BarySimplex j :=
  ⟨Fin.cons (1 - ∑ i, u i) u, fun i => Fin.cases (sub_nonneg.mpr hu.2)
    (fun i => hu.1 i) i, by
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      exact sub_add_cancel _ _⟩

theorem affine_bary {j : ℕ} (u : Param j) (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex j) :
    affine (bary u hu) = u := by
  funext i
  change Fin.cons (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ b, u b) u i.succ = u i
  exact Fin.cons_succ (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ b, u b) u i

theorem bary_affine {j : ℕ} (t : BarySimplex j) : bary (affine t) (affine_mem t) = t := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun b => ?_) i
  · change 1 - (∑ b : Fin j, t.val b.succ) = t.val 0
    have total := t.property.2
    rw [Fin.sum_univ_succ] at total
    linarith
  · exact congrFun (affine_bary (affine t) (affine_mem t)) b

theorem extensions_eqOn {j : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex j E)
    (g h : Param j → E) (hg : ∀ t, g (affine t) = s t) (hh : ∀ t, h (affine t) = s t) :
    Set.EqOn g h (OMA.S_wp_hodge_conjecture.stdSimplex j) := by
  intro u hu
  simpa only [affine_bary] using (hg (bary u hu)).trans (hh (bary u hu)).symm

theorem extensions_germ {j : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex j E)
    (g h : Param j → E) (hg : ∀ t, g (affine t) = s t) (hh : ∀ t, h (affine t) = s t)
    {u : Param j} (hu : u ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex j)) :
    g =ᶠ[𝓝 u] h :=
  Filter.mem_of_superset (isOpen_interior.mem_nhds hu)
    (fun _ hv => extensions_eqOn s g h hg hh (interior_subset hv))

theorem extension_derivative {j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Simplex j E) (hs : IsSmoothSimplex s) (g : Param j → E)
    (hg : ∀ t, g (affine t) = s t) {u : Param j}
    (hu : u ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex j)) :
    simplexExtension s u = g u ∧ fderiv ℝ (simplexExtension s) u = fderiv ℝ g u := by
  have pick (t : BarySimplex j) : simplexExtension s (affine t) = s t := by
    rw [simplexExtension, dif_pos hs]
    exact hs.choose_spec.2 t
  exact ⟨extensions_eqOn s _ _ pick hg (interior_subset hu),
    (extensions_germ s _ _ pick hg hu).fderiv_eq⟩

end W863SimplexInterior

-- W863SimplexSlice
/- Slice the registered affine simplex along an arbitrary coordinate. This uses
the volume-preserving finite product splitting and ordinary Bochner Fubini;
the equality is in Lebesgue measure, with no factorial or Jacobian factor. -/

namespace W863SimplexSlice

open MeasureTheory Set
open OMA.S_wp_hodge_conjecture (Param)
open scoped BigOperators

noncomputable def height {n : ℕ} (u : Param n) : ℝ := 1 - ∑ j, u j

theorem closed_domain (n : ℕ) : IsClosed (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  have h : OMA.S_wp_hodge_conjecture.stdSimplex n = (⋂ j : Fin n, {u : Param n | 0 ≤ u j}) ∩
      {u : Param n | ∑ j, u j ≤ 1} := by
    ext u
    simp [OMA.S_wp_hodge_conjecture.stdSimplex]
  rw [h]
  exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_le (continuous_finsetSum Finset.univ fun j _ => continuous_apply j) continuous_const)

theorem compact_domain (n : ℕ) : IsCompact (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  apply (show IsCompact (Icc (0 : Param n) 1) from isCompact_Icc).of_isClosed_subset (closed_domain n)
  intro u hu
  refine ⟨hu.1, fun j => ?_⟩
  exact (Finset.single_le_sum (fun i _ => hu.1 i) (Finset.mem_univ j)).trans hu.2

theorem height_nonneg {n : ℕ} {u : Param n} (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n) : 0 ≤ height u :=
  sub_nonneg.mpr hu.2

theorem insert_mem_iff {n : ℕ} (i : Fin (n + 1)) (t : ℝ) (u : Param n) :
    i.insertNth t u ∈ OMA.S_wp_hodge_conjecture.stdSimplex (n + 1) ↔ u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n ∧ t ∈ Icc 0 (height u) := by
  let w : Param (n+1) := Fin.insertNth (α := fun _ : Fin (n+1) => ℝ) i t u
  change ((∀ r, 0 ≤ w r) ∧ (∑ r, w r) ≤ 1) ↔
    ((∀ j, 0 ≤ u j) ∧ (∑ j, u j) ≤ 1) ∧ 0 ≤ t ∧ t ≤ 1 - ∑ j, u j
  dsimp only [w]
  rw [Fin.forall_iff_succAbove i, Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  constructor
  · rintro ⟨⟨ht, hu⟩, hs⟩
    exact ⟨⟨hu, by linarith⟩, ht, by linarith⟩
  · rintro ⟨⟨hu, _⟩, ht, htop⟩
    exact ⟨⟨ht, hu⟩, by linarith⟩

/-- Every integrable function on the simplex admits the indicated coordinate slice. -/
theorem integral_slice {n : ℕ} (i : Fin (n + 1)) (f : Param (n + 1) → ℂ)
    (hf : IntegrableOn f (OMA.S_wp_hodge_conjecture.stdSimplex (n + 1))) :
    (∫ z in OMA.S_wp_hodge_conjecture.stdSimplex (n + 1), f z) =
      ∫ u in OMA.S_wp_hodge_conjecture.stdSimplex n, ∫ t in Icc 0 (height u), f (i.insertNth t u) := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hp : MeasurePreserving e.symm (volume : Measure (ℝ × Param n)) volume :=
    MeasurePreserving.symm e (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i)
  let g := (OMA.S_wp_hodge_conjecture.stdSimplex (n + 1)).indicator f
  have hg : Integrable g := (integrable_indicator_iff (closed_domain _).measurableSet).mpr hf
  let inner := fun u : Param n => ∫ t in Icc 0 (height u), f (i.insertNth t u)
  have point (u : Param n) (t : ℝ) :
      g (i.insertNth t u) = if u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n then
        (Icc 0 (height u)).indicator (fun r => f (i.insertNth r u)) t else 0 := by
    by_cases hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n <;> by_cases ht : t ∈ Icc 0 (height u) <;>
      simp [g, Set.indicator, insert_mem_iff, hu, ht]
  calc
    _ = ∫ z, g z := (integral_indicator (closed_domain _).measurableSet).symm
    _ = ∫ p : ℝ × Param n, g (e.symm p) := (hp.integral_comp' g).symm
    _ = ∫ u : Param n, ∫ t : ℝ, g (i.insertNth t u) :=
      integral_prod_symm _ (hp.integrable_comp_of_integrable hg)
    _ = ∫ u : Param n, (OMA.S_wp_hodge_conjecture.stdSimplex n).indicator inner u := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro u
      by_cases hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n
      · rw [Set.indicator_of_mem hu]
        calc
          _ = ∫ t : ℝ, (Icc 0 (height u)).indicator (fun r => f (i.insertNth r u)) t :=
            integral_congr_ae (Filter.Eventually.of_forall fun t => by
              simpa only [if_pos hu] using point u t)
          _ = inner u := integral_indicator measurableSet_Icc
      · rw [Set.indicator_of_notMem hu]
        calc
          _ = ∫ _t : ℝ, (0 : ℂ) :=
            integral_congr_ae (Filter.Eventually.of_forall fun t => by
              simpa only [if_neg hu] using point u t)
          _ = 0 := by simp
    _ = _ := integral_indicator (closed_domain _).measurableSet

end W863SimplexSlice

namespace W863BernsteinNatural


open OMA.S_wp_hodge_conjecture
open scoped BigOperators

theorem map_coord {j l : ℕ} (u : Fin (j+1) → Fin (l+1)) (x : BarySimplex j)
    (y : Fin (l+1)) :
    (_root_.stdSimplex.map u x).val y =
      ∑ a : Fin (j+1), if u a = y then x.val a else 0 := by
  classical
  change FunOnFinite.linearMap ℝ ℝ u x.val y = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
end W863BernsteinNatural

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
open OMA.S_wp_hodge_conjecture
namespace SimplexStokes
noncomputable section
variable {n : ℕ}

def basisVec (i : Fin n) : Param n := Pi.single i (1 : ℝ)

def topFrame (i : Fin n) : Param (n+1) :=
  basisVec i.succ - basisVec 0

/-- Column subtraction without choosing a matrix representation of the form. -/
lemma subtract_first {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E [⋀^Fin (n+1)]→L[ℝ] ℂ) (v : Fin (n+1) → E) :
    f (Fin.cons (v 0) (fun i : Fin n => v i.succ - v 0)) = f v := by
  classical
  let w : Finset (Fin n) → Fin (n+1) → E := fun s =>
    Fin.cons (v 0) (fun i : Fin n => if i ∈ s then v i.succ - v 0 else v i.succ)
  have h (s : Finset (Fin n)) : f (w s) = f v := by
    induction s using Finset.induction_on with
    | empty =>
      have eq : w ∅ = v := by
        funext i
        cases i using Fin.cases <;> simp [w]
      rw [eq]
    | @insert i s hi ih =>
      have eq : w (insert i s) = Function.update (w s) i.succ (w s i.succ - w s 0) := by
        funext j
        cases j using Fin.cases with
        | zero => simp [w,Ne.symm (Fin.succ_ne_zero i)]
        | succ j =>
          by_cases h : j = i
          · subst j; simp [w,hi]
          · simp [w,h]
      have zero : f (Function.update (w s) i.succ (w s 0)) = 0 :=
        f.map_eq_zero_of_eq _ (i := i.succ) (j := 0) (by simp [Ne.symm (Fin.succ_ne_zero i)]) (Fin.succ_ne_zero _)
      rw [eq,f.map_update_sub,Function.update_eq_self,zero,sub_zero,ih]
  simpa only [w,Finset.mem_univ,if_true] using h Finset.univ

/-- The slant facet carries the alternating sum of all coordinate minors. -/
lemma slant_orientation (η : Param (n+1) [⋀^Fin n]→L[ℝ] ℂ) :
    η topFrame = ∑ i : Fin (n+1), (-1) ^ i.val • η (i.removeNth basisVec) := by
  let L : Param (n+1) →L[ℝ] ℝ := ∑ i : Fin (n+1), ContinuousLinearMap.proj i
  have hL (i : Fin (n+1)) : L (basisVec i) = 1 := by
    simp [L,basisVec,Pi.single_apply]
  let F := ContinuousAlternatingMap.alternatizeUncurryFin (L.smulRight η)
  have base : F basisVec = ∑ i : Fin (n+1), (-1) ^ i.val • η (i.removeNth basisVec) := by
    simp only [F,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ContinuousLinearMap.smulRight_apply,hL,one_smul]
  rw [← base,← subtract_first F basisVec]
  unfold F
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_succ]
  simp [ContinuousLinearMap.smulRight_apply,hL]
  rfl

open W863SimplexSlice

abbrev Domain (n : ℕ) := OMA.S_wp_hodge_conjecture.stdSimplex n

def ins (i : Fin (n+1)) (t : ℝ) (x : Param n) : Param (n+1) :=
  i.insertNth t x

def topChart (i : Fin (n+1)) (x : Param n) : Param (n+1) :=
  ins i (height x) x

lemma swap_insert (i : Fin (n+1)) (a b : ℝ) (x : Param n) :
    ins i.castSucc a (ins i b x) = ins i.succ b (ins i a x) := by
  unfold ins
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · rw [← Fin.succAbove_succ_self i,Fin.insertNth_apply_succAbove,Fin.insertNth_apply_same]
  · apply Fin.insertNth_eq_iff.mpr
    constructor
    · rw [Fin.removeNth_apply,Fin.succAbove_castSucc_self,Fin.insertNth_apply_same]
    · rw [Fin.removeNth_removeNth_eq_swap,Fin.succAbove_castSucc_self,Fin.predAbove_castSucc_self,
        Fin.removeNth_insertNth,Fin.removeNth_insertNth]

lemma height_ins (i : Fin (n+1)) (t : ℝ) (x : Param n) :
    height (ins i t x) = height x - t := by
  unfold height ins
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  ring

lemma adjacent (i : Fin (n+1)) (t : ℝ) (x : Param n) :
    topChart i.castSucc (ins i t x) = topChart i.succ (ins i (height x-t) x) := by
  unfold topChart
  rw [height_ins,swap_insert,height_ins,sub_sub_cancel]

lemma continuous_height : Continuous (height (n := n)) :=
  continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_apply i)

lemma continuous_top (i : Fin (n+1)) : Continuous (topChart i) :=
  Continuous.finInsertNth (A := fun _ => ℝ) i continuous_height continuous_id

lemma continuous_base (i : Fin (n+1)) : Continuous (ins i 0) :=
  Continuous.finInsertNth (A := fun _ => ℝ) i continuous_const continuous_id

lemma integral_chart {f : Param (n+1) → ℂ} (hf : Continuous f)
    (i : Fin (n+1)) :
    (∫ x in Domain n, f (topChart i x)) = ∫ x in Domain n, f (topChart 0 x) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [← ih]
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      have integ (r : Fin (n+2)) :
          IntegrableOn (fun x => f (topChart r x)) (Domain (n+1)) :=
        (hf.comp (continuous_top r)).continuousOn.integrableOn_compact (compact_domain _)
      rw [integral_slice i _ (integ i.succ),integral_slice i _ (integ i.castSucc)]
      apply setIntegral_congr_fun (closed_domain _).measurableSet
      intro x hx
      have h := height_nonneg hx
      change (∫ t in Icc (0:ℝ) (height x), f (topChart i.succ (ins i t x))) =
        ∫ t in Icc (0:ℝ) (height x), f (topChart i.castSucc (ins i t x))
      simp only [adjacent,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h]
      simpa only [sub_self,sub_zero] using
        (intervalIntegral.integral_comp_sub_left (a := 0) (b := height x)
          (fun t => f (topChart i.succ (ins i t x))) (height x)).symm

lemma ins_affine (i : Fin (n+1)) (t : ℝ) (x : Param n) :
    ins i t x = ins i 0 x + t • basisVec i := by
  funext j
  revert j
  rw [Fin.forall_iff_succAbove i]
  constructor
  · simp [ins,basisVec]
  · intro k
    simp [ins,basisVec,i.succAbove_ne k]

lemma ins_deriv (i : Fin (n+1)) (x : Param n) (t : ℝ) :
    HasDerivAt (fun r => ins i r x) (basisVec i) t := by
  have eq : (fun r => ins i r x) = fun r => ins i 0 x + r • basisVec i :=
    funext fun _ => ins_affine i _ x
  rw [eq]
  simpa only [id_eq,one_smul] using
    (((hasDerivAt_id' t).smul_const (basisVec i)).const_add (ins i 0 x))

lemma derivative_slice (i : Fin (n+1)) {f : Param (n+1) → ℂ} (hf : ContDiff ℝ 1 f) :
    (∫ x in Domain (n+1), fderiv ℝ f x (basisVec i)) =
    (∫ x in Domain n, f (topChart i x)) - ∫ x in Domain n, f (ins i 0 x) := by
  have h : Continuous (fun x => fderiv ℝ f x (basisVec i)) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have top : IntegrableOn (fun x => f (topChart i x)) (Domain n) :=
    (hf.continuous.comp (continuous_top i)).continuousOn.integrableOn_compact (compact_domain _)
  have low : IntegrableOn (fun x => f (ins i 0 x)) (Domain n) :=
    (hf.continuous.comp (continuous_base i)).continuousOn.integrableOn_compact (compact_domain _)
  rw [integral_slice i _ (h.continuousOn.integrableOn_compact (compact_domain _)),← integral_sub top low]
  apply setIntegral_congr_fun (closed_domain _).measurableSet
  intro x hx
  have r : Continuous (fun t => ins i t x) := continuous_iff_continuousAt.mpr fun t =>
    (ins_deriv i x t).continuousAt
  change (∫ t in Icc 0 (height x), fderiv ℝ f (ins i t x) (basisVec i)) =
    f (ins i (height x) x) - f (ins i 0 x)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (height_nonneg hx)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun t => f (ins i t x)) (height_nonneg hx)
    (hf.continuous.comp r).continuousOn
    (fun t _ => ((hf.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt t
      (ins_deriv i x t))
    ((h.comp r).intervalIntegrable _ _)

lemma eval_smooth {U E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : WithTop ℕ∞}
    {η : U → E [⋀^Fin n]→L[ℝ] ℂ} {v : U → Fin n → E}
    (hη : ContDiff ℝ r η) (hv : ∀ i, ContDiff ℝ r (fun x => v x i)) :
    ContDiff ℝ r (fun x => η x (v x)) := by
  induction n with
  | zero =>
    have eq : (fun x => η x (v x)) = fun x => η x 0 := by
      funext x
      rw [Subsingleton.elim (v x) 0]
    rw [eq]
    exact (ContinuousAlternatingMap.apply ℝ E ℂ (0 : Fin 0 → E)).contDiff.comp hη
  | succ n ih =>
    let l := (ContinuousAlternatingMap.curryLeftLI
      (𝕜 := ℝ) (E := E) (F := ℂ) (n := n)).toContinuousLinearMap
    have h := ih (v := fun x => Fin.tail (v x))
      ((l.contDiff.comp hη).clm_apply (hv 0)) (fun i => hv i.succ)
    have eq : (fun x => η x (v x)) =
        fun x => (l (η x) (v x 0)) (Fin.tail (v x)) := by
      funext x
      change η x (v x) = η x (Fin.cons (v x 0) (Fin.tail (v x)))
      rw [Fin.cons_self_tail]
    rw [eq]
    exact h

lemma top_expansion (η : Param (n+1) [⋀^Fin n]→L[ℝ] ℂ) :
    η topFrame = ∑ i : Fin (n+1), (-1 : ℂ)^i.val * η (i.removeNth basisVec) := by
  simpa only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] using slant_orientation η

lemma d_expansion {η : AmbientForm (Param (n+1)) n} {x : Param (n+1)}
    (h : DifferentiableAt ℝ η x) :
    extDeriv η x basisVec = ∑ i : Fin (n+1), (-1 : ℂ)^i.val *
      fderiv ℝ (fun y => η y (i.removeNth basisVec)) x (basisVec i) := by
  simpa only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] using extDeriv_apply h basisVec

lemma int_linear {m : ℕ} (a : Fin m → ℂ) {f : Fin m → Param n → ℂ}
    (hf : ∀ i, Continuous (f i)) {g : Param n → ℂ} (eq : ∀ x, g x = ∑ i, a i * f i x) :
    (∫ x in Domain n, g x) = ∑ i, a i * ∫ x in Domain n, f i x := by
  have h (i : Fin m) (_ : i ∈ Finset.univ) :
      Integrable (fun x => a i * f i x) (volume.restrict (Domain n)) :=
    (continuous_const.mul (hf i)).continuousOn.integrableOn_compact (compact_domain _)
  rw [funext eq,integral_finsetSum _ h]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

set_option maxHeartbeats 600000 in
/-- Stokes in the registered affine simplex coordinates, including n = 0. -/
theorem stokes_domain {η : AmbientForm (Param (n+1)) n} (d : Differentiable ℝ η)
    (h : ∀ v : Fin n → Param (n+1), ContDiff ℝ 1 fun y => η y v) :
    (∫ x in Domain (n+1), extDeriv η x basisVec) =
      (∫ x in Domain n, η (topChart 0 x) topFrame) -
        ∑ i : Fin (n+1), (-1 : ℂ)^i.val * ∫ x in Domain n, η (ins i 0 x) (i.removeNth basisVec) := by
  let f := fun (i : Fin (n+1)) (x : Param (n+1)) => η x (i.removeNth basisVec)
  let a := fun i : Fin (n+1) => (-1 : ℂ)^i.val
  have hf (i) : ContDiff ℝ 1 (f i) := h _
  have hd (i) : Continuous (fun x => fderiv ℝ (f i) x (basisVec i)) :=
    ((hf i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ht (i) : Continuous (fun x => f i (topChart 0 x)) :=
    (hf i).continuous.comp (continuous_top _)
  rw [int_linear a hd (fun x => d_expansion (d x)),
      int_linear a ht (fun x => top_expansion (η (topChart 0 x))), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_slice i (hf i),integral_chart (hf i).continuous i,mul_sub]

open W863SimplexInterior W863BernsteinNatural

lemma face_val (t : BarySimplex n) (i : Fin (n+2)) (l : Fin (n+1)) :
    (_root_.stdSimplex.map i.succAbove t).val (i.succAbove l) = t.val l := by
  rw [map_coord]
  simp only [Fin.succAbove_right_inj,Finset.sum_ite_eq',Finset.mem_univ,if_true]

lemma top_affine (t : BarySimplex n) :
    affine (_root_.stdSimplex.map (0 : Fin (n+2)).succAbove t) =
      topChart 0 (affine t) := by
  funext i
  change (_root_.stdSimplex.map (0 : Fin (n+2)).succAbove t).val
    ((0 : Fin (n+2)).succAbove i) = _
  rw [face_val]
  cases i using Fin.cases with
  | zero =>
    rw [topChart,ins,Fin.insertNth_apply_same]
    have total := t.property.2
    rw [Fin.sum_univ_succ] at total
    exact eq_sub_of_add_eq total
  | succ i =>
    exact (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 (height (affine t))
      (affine t) i).symm

lemma base_affine (t : BarySimplex n) (i : Fin (n+1)) :
    affine (_root_.stdSimplex.map i.succ.succAbove t) =
      ins i 0 (affine t) := by
  symm
  unfold ins
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · change 0 = (_root_.stdSimplex.map i.succ.succAbove t).val i.succ
    rw [map_coord]
    simp [Fin.succAbove_ne]
  · funext l
    change t.val l.succ =
      (_root_.stdSimplex.map i.succ.succAbove t).val (i.succAbove l).succ
    rw [← Fin.succ_succAbove_succ,face_val]

lemma smooth_base (i : Fin (n+1)) : ContDiff ℝ ∞ (ins i 0) := by
  rw [contDiff_pi,Fin.forall_iff_succAbove i]
  simp only [ins,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  exact ⟨contDiff_const,fun j => contDiff_apply ℝ ℝ j⟩

lemma smooth_top : ContDiff ℝ ∞ (topChart (0 : Fin (n+1))) := by
  rw [contDiff_pi,Fin.forall_iff_succAbove 0]
  simp only [topChart,ins,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  exact ⟨contDiff_const.sub (ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i),
    fun j => contDiff_apply ℝ ℝ j⟩

lemma coord {m : ℕ} {g : Param n → Param m} {x : Param n}
    (h : DifferentiableAt ℝ g x) (v : Param n) (i : Fin m) :
    fderiv ℝ g x v i = fderiv ℝ (fun y => g y i) x v := by
  rw [fderiv_apply h]
  rfl

lemma dt (x : Param n) (l : Fin n) :
    fderiv ℝ (topChart 0) x (basisVec l) = topFrame l := by
  have h : DifferentiableAt ℝ (topChart (0 : Fin (n+1))) x :=
    (smooth_top.differentiable (by simp)) x
  funext i
  rw [coord h]
  cases i using Fin.cases with
  | zero =>
    have dh : HasFDerivAt height (0 - ∑ i : Fin n, ContinuousLinearMap.proj i :
        Param n →L[ℝ] ℝ) x := by
      exact (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).sub
        (HasFDerivAt.fun_sum fun i _ => hasFDerivAt_apply i x)
    simp only [topChart,ins,Fin.insertNth_apply_same]
    rw [dh.fderiv]
    simp [topFrame,basisVec,Pi.single_apply]
  | succ i =>
    have eq : (fun y : Param n => topChart 0 y i.succ) = fun y => y i := by
      funext y
      exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 (height y) y i
    rw [eq,(hasFDerivAt_apply (𝕜 := ℝ) i x).fderiv]
    simp [topFrame,basisVec,Pi.single_apply]

lemma db (x : Param n) (i : Fin (n+1)) (l : Fin n) :
    fderiv ℝ (ins i 0) x (basisVec l) = i.removeNth basisVec l := by
  have h : DifferentiableAt ℝ (ins i 0) x := ((smooth_base i).differentiable (by simp)) x
  funext j
  rw [coord h]
  revert j
  rw [Fin.forall_iff_succAbove i]
  constructor
  · simp [ins,Fin.removeNth_apply,basisVec]
  · intro j
    simp only [ins,Fin.insertNth_apply_succAbove,Fin.removeNth_apply]
    rw [(hasFDerivAt_apply (𝕜 := ℝ) j x).fderiv]
    simp [basisVec,Pi.single_apply]

lemma convex_domain : Convex ℝ (Domain n) := by
  intro x hx y hy a b ha hb hab
  constructor
  · exact fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)).trans (by simpa using hab.le)

lemma inside_ae : ∀ᵐ x ∂volume.restrict (Domain n), x ∈ interior (Domain n) := by
  rw [ae_restrict_iff' (closed_domain _).measurableSet]
  have hf : ∀ᵐ x : Param n, x ∉ frontier (Domain n) := by
    rw [ae_iff]
    simpa using (convex_domain (n := n)).addHaar_frontier volume
  exact hf.mono fun x h hx => by
    by_contra hn
    exact h ⟨subset_closure hx,hn⟩

variable {N : ℕ}
lemma period_formula (η : AmbientForm (HSpace N) n) (s : Simplex n (HSpace N))
    (g : Param n → HSpace N) (hg : ContDiff ℝ ∞ g) (he : ∀ t, g (affine t) = s t) :
    simplexPeriod η s = ∫ x in Domain n, η (g x) (fun i => fderiv ℝ g x (basisVec i)) := by
  have hs : IsSmoothSimplex s := ⟨g,contDiff_infty.mp hg,he⟩
  apply integral_congr_ae
  filter_upwards [inside_ae (n := n)] with x hx
  obtain ⟨e,d⟩ := extension_derivative s hs g he hx
  simp only [e,d,basisVec]

def pull (η : AmbientForm (HSpace N) n) (g : Param (n+1) → HSpace N) :
    AmbientForm (Param (n+1)) n :=
  fun x => (η (g x)).compContinuousLinearMap (fderiv ℝ g x)

theorem pull_smooth {η : AmbientForm (HSpace N) n} (hη : ContDiff ℝ 1 η)
    {g : Param (n+1) → HSpace N} (hg : ContDiff ℝ ∞ g) :
    Differentiable ℝ (pull η g) ∧
      ∀ v : Fin n → Param (n+1), ContDiff ℝ 1 (fun x => pull η g x v) := by
  have h := hη.comp (contDiff_infty.mp hg 1)
  have dh : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by decide)
  constructor
  · exact fun x => (h.differentiable one_ne_zero x).continuousAlternatingMapCompContinuousLinearMap
      (dh.differentiable one_ne_zero x)
  · intro v
    exact eval_smooth (v := fun x i => fderiv ℝ g x (v i)) h fun i =>
      dh.clm_apply contDiff_const

lemma face_period (η : AmbientForm (HSpace N) n) (s : Simplex (n+1) (HSpace N))
    (g : Param (n+1) → HSpace N) (hg : ContDiff ℝ ∞ g)
    (he : ∀ t, g (affine t) = s t)
    (i : Fin (n+2)) (τ : Param n → Param (n+1)) (v : Fin n → Param (n+1))
    (hτ : ContDiff ℝ ∞ τ)
    (hface : ∀ t : BarySimplex n,
      affine (_root_.stdSimplex.map i.succAbove t) = τ (affine t))
    (dτ : ∀ x l, fderiv ℝ τ x (basisVec l) = v l) :
    simplexPeriod η (simplexFace s i) =
      ∫ x in Domain n, pull η g (τ x) v := by
  have hf (t : BarySimplex n) : (g ∘ τ) (affine t) = simplexFace s i t := by
    rw [Function.comp_apply,← hface,he]
    rfl
  rw [period_formula η _ _ (hg.comp hτ) hf]
  apply integral_congr_ae
  filter_upwards with x
  rw [fderiv_comp x (hg.differentiable (by simp) _) (hτ.differentiable (by simp) _)]
  simp only [pull,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def,ContinuousLinearMap.comp_apply,dτ]

set_option maxHeartbeats 800000 in
/-- Exact orientation of all faces, using the registered arbitrary
extensions on both sides. -/
theorem stokes_simplex {η : AmbientForm (HSpace N) n} (hη : ContDiff ℝ 1 η)
    {s : Simplex (n+1) (HSpace N)} (hs : IsSmoothSimplex s) :
    (∑ i : Fin (n+2), (-1 : ℂ)^i.val * simplexPeriod η (simplexFace s i)) =
      simplexPeriod (extDeriv η) s := by
  obtain ⟨g,hg,he⟩ := hs
  have h : ContDiff ℝ ∞ g := contDiff_infty.mpr hg
  obtain ⟨dif,hp⟩ := pull_smooth hη h
  have st := stokes_domain dif hp
  have e : simplexPeriod (extDeriv η) s =
      ∫ x in Domain (n+1), extDeriv (pull η g) x basisVec := by
    rw [period_formula _ _ _ h he]
    apply integral_congr_ae
    filter_upwards with x
    unfold pull
    rw [extDeriv_pullback (hη.differentiable one_ne_zero (g x))
      (h.contDiffAt (x := x)) (by simp; decide)]
    rfl
  rw [e,st,Fin.sum_univ_succ,face_period η s g h he 0 (topChart 0) topFrame
    smooth_top top_affine dt]
  simp only [Fin.val_zero,pow_zero,one_mul,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [face_period η s g h he i.succ (ins i 0) (i.removeNth basisVec) (smooth_base i)
    (fun t => base_affine t i) (fun x => db x i)]
  simp [pow_succ,neg_mul]

def periods (η : AmbientForm (HSpace N) n) :
    Chain n (HSpace N) →ₗ[ℚ] ℂ :=
  Finsupp.linearCombination ℚ (simplexPeriod η)

theorem periods_eq (η : AmbientForm (HSpace N) n) (c : Chain n (HSpace N)) :
    periods η c = period η c := by
  simp only [periods,Finsupp.linearCombination_apply,period,Rat.smul_def]

theorem stokes_chain {η : AmbientForm (HSpace N) n} (hη : ContDiff ℝ 1 η)
    {c : Chain (n+1) (HSpace N)} (hs : IsSmoothChain c) :
    periods η (boundary n c) = periods (extDeriv η) c := by
  classical
  rw [boundary,Finsupp.linearCombination_apply,periods_eq _ c,period]
  unfold Finsupp.sum
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro s h
  dsimp only
  rw [map_smul,map_sum,← stokes_simplex hη (hs _ (Finsupp.mem_support_iff.mp h))]
  simp [periods,Finsupp.linearCombination_single,Rat.smul_def]

end
end SimplexStokes
end VerifiedStokes


open OMA.S_wp_hodge_conjecture Set Filter MeasureTheory
open VerifiedStokes.W863SimplexInterior VerifiedStokes.SimplexStokes
open scoped Topology ContDiff
noncomputable section
namespace GraphTransfer

variable {n N q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set (HSpace n)} {c : Chain q (HSpace n)}

lemma germ_in {s : Simplex q (HSpace n)} (hi : ∀ t, s t ∈ K)
    {g : Param q → HSpace n} (eg : ∀ t, g (affine t) = s t)
    {y : Param q} (hy : y ∈ interior (Domain q)) : ∀ᶠ w in 𝓝 y, g w ∈ K := by
  filter_upwards [mem_interior_iff_mem_nhds.mp hy] with w hw
  have e := eg (bary w hw)
  rw [affine_bary] at e
  rw [e]
  exact hi _

theorem period_tangent {a b : AmbientForm (HSpace n) q}
    (hu : ChainIn K c) (hs : IsSmoothChain c)
    (h : ∀ (g : Param q → HSpace n), ContDiff ℝ ∞ g → ∀ x,
      (∀ᶠ w in 𝓝 x, g w ∈ K) → back g a x = back g b x) :
    period a c = period b c := by
  unfold period Finsupp.sum
  apply Finset.sum_congr rfl
  intro s sm
  have ne := Finsupp.mem_support_iff.mp sm
  obtain ⟨g,d,e⟩ := hs s ne
  have dg := contDiff_infty.mpr d
  dsimp only
  rw [period_formula _ _ g dg e,period_formula _ _ g dg e]
  congr 1
  apply integral_congr_ae
  filter_upwards [inside_ae (n:=q)] with y hy
  exact DFunLike.congr_fun (h g dg y (germ_in (hu s ne) e hy)) basisVec


end GraphTransfer
end

end

section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology
open OMA.S_wp_hodge_conjecture
open GraphTransfer ScalarDisk
open VerifiedStokes.W863SimplexInterior VerifiedStokes.SimplexStokes
namespace LocalPotential
noncomputable section

variable {n d k : ℕ} {X : Set (HSpace n)} {θ : AmbientForm (HSpace n) 2}
  {W : Set (HSpace n)} {E : Type} [TopologicalSpace E]

def pt : BarySimplex 0 := _root_.stdSimplex.vertex 0

lemma zero_unique (t : BarySimplex 0) : pt = t := by
  apply Subtype.ext
  funext i
  have h := t.property.2
  rw [Fin.sum_univ_one] at h
  fin_cases i
  simpa [pt] using h.symm

lemma first_face (s : Simplex 1 E) : simplexFace s 0 pt = s (_root_.stdSimplex.vertex 1) := by
  change s (_root_.stdSimplex.map (0 : Fin 2).succAbove (_root_.stdSimplex.vertex 0)) = _
  rw [_root_.stdSimplex.map_vertex]
  rfl

lemma second_face (s : Simplex 1 E) : simplexFace s 1 pt = s (_root_.stdSimplex.vertex 0) := by
  change s (_root_.stdSimplex.map (1 : Fin 2).succAbove (_root_.stdSimplex.vertex 0)) = _
  rw [_root_.stdSimplex.map_vertex]
  rfl

lemma period_point (f : HSpace n → ℂ) (s : Simplex 0 (HSpace n)) :
    simplexPeriod (asZero f) s = f (s pt) := by
  have h : Domain 0 = Set.univ := by
    ext t
    simp [Domain,OMA.S_wp_hodge_conjecture.stdSimplex]
  rw [period_formula _ _ (fun _ => s pt) contDiff_const
    (fun t => congrArg s (zero_unique t)),h,setIntegral_univ,
    Measure.volume_pi_eq_dirac (0:Param 0),integral_dirac]
  rfl

lemma period_exact {f : HSpace n → ℂ} (sf : ContDiff ℝ ∞ f)
    {s : Simplex 1 (HSpace n)} (hs : IsSmoothSimplex s) :
    simplexPeriod (extDeriv (asZero f)) s =
      f (s (_root_.stdSimplex.vertex 1)) - f (s (_root_.stdSimplex.vertex 0)) := by
  rw [← stokes_simplex (contDiff_infty.mp (asZero_sm sf) 1) hs,Fin.sum_univ_two]
  simp [period_point,first_face,second_face,sub_eq_add_neg]

lemma on_smooth {q : ℕ} {s : Simplex q (HSpace n)} (hs : IsSmoothSimplex s)
    {K : Set (HSpace n)} (e : ∀ t, s t ∈ K)
    {α β : AmbientForm (HSpace n) q}
    (h : ∀ (g : Param q → HSpace n), ContDiff ℝ ∞ g → ∀ x,
      (∀ᶠ w in 𝓝 x, g w ∈ K) → back g α x = back g β x) :
    simplexPeriod α s = simplexPeriod β s := by
  classical
  have sm : IsSmoothChain (Finsupp.single s 1) := by
    intro t ht
    by_cases eq : t = s
    · exact eq.symm ▸ hs
    · exact (ht (Finsupp.single_eq_of_ne eq)).elim
  have hu : ChainIn K (Finsupp.single s 1) := by
    intro t ht
    by_cases eq : t = s
    · exact eq.symm ▸ e
    · exact (ht (Finsupp.single_eq_of_ne eq)).elim
  have calc' := period_tangent hu sm h
  rw [← periods_eq,← periods_eq] at calc'
  simpa [periods,Finsupp.linearCombination_single] using calc'

lemma period_sub {q : ℕ} {s : Simplex q (HSpace n)} (hs : IsSmoothSimplex s)
    {P Q : AmbientForm (HSpace n) q} (sp : ContDiff ℝ ∞ P) (sq : ContDiff ℝ ∞ Q) :
    simplexPeriod (P - Q) s = simplexPeriod P s - simplexPeriod Q s := by
  obtain ⟨g,hg,eg⟩ := hs
  have dg := contDiff_infty.mpr hg
  have it {A : AmbientForm (HSpace n) q} (sa : ContDiff ℝ ∞ A) :
      IntegrableOn (fun x => A (g x) (fun i => fderiv ℝ g x (basisVec i))) (Domain q) := by
    have c := (ContinuousAlternatingMap.apply ℝ (Param q) ℂ basisVec).continuous.comp
      (back_smooth dg sa).continuous
    exact c.continuousOn.integrableOn_compact (VerifiedStokes.W863SimplexSlice.compact_domain q)
  rw [period_formula _ _ _ dg eg,period_formula _ _ _ dg eg,period_formula _ _ _ dg eg]
  exact integral_sub (it sp) (it sq)

end
end LocalPotential

end

section

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
open Set Filter Function
open scoped Topology BigOperators
namespace CechReading
noncomputable section

variable {n r k j : ℕ} {X : Set (HSpace n)} {U : Fin r → Set (HSpace n)}
  {l : HSpace n → Fin r} {d : Fin r → Fin r → Fin r → ℚ}

def Cocycle (X : Set (HSpace n)) (U : Fin r → Set (HSpace n))
    (d : Fin r → Fin r → Fin r → ℚ) : Prop :=
  ∀ i j a b, ∀ x ∈ X ∩ U i ∩ U j ∩ U a ∩ U b,
    d j a b - d i a b + d i j b - d i j a = 0

def lives (Y : Set (HSpace n)) (s : Simplex k (HSpace n)) := ∀ t, s t ∈ Y

def point (s : Simplex k (HSpace n)) (i : Fin (k+1)) := s (_root_.stdSimplex.vertex i)

lemma coord (s : Simplex (k+1) (HSpace n)) (i : Fin (k+2)) (a : Fin (k+1)) :
    point (simplexFace s i) a = point s (i.succAbove a) := by
  simp [point,simplexFace]

lemma lives_face {Y : Set (HSpace n)} {s : Simplex (k+1) (HSpace n)}
    (hs : lives Y s) (i : Fin (k+2)) : lives Y (simplexFace s i) :=
  fun t => hs (_root_.stdSimplex.map i.succAbove t)

lemma lives_point {Y : Set (HSpace n)} {s : Simplex k (HSpace n)}
    (hs : lives Y s) (i : Fin (k+1)) : point s i ∈ Y := hs _

/-- Endpoints carry a point label. An edge carries one label containing the
whole edge, with priority given to the label of the first endpoint. -/
structure Marking (X : Set (HSpace n)) (U : Fin r → Set (HSpace n)) where
  lab : HSpace n → Fin r
  mem : ∀ x ∈ X, x ∈ U (lab x)
  tag : Simplex 1 (HSpace n) → Fin r
  covers : ∀ s, (∃ i, lives (X ∩ U i) s) → lives (X ∩ U (tag s)) s
  prefer : ∀ s, lives (X ∩ U (lab (point s 0))) s → tag s = lab (point s 0)

lemma mark (l : HSpace n → Fin r) (hU : X ⊆ ⋃ i, U i) :
    ∃ M : Marking X U, ∀ x, x ∈ U (l x) → M.lab x = l x := by
  classical
  have a (x : HSpace n) : ∃ i, (x ∈ X → x ∈ U i) ∧ (x ∈ U (l x) → i = l x) := by
    by_cases e : x ∈ U (l x)
    · exact ⟨l x,fun _ => e,fun _ => rfl⟩
    by_cases m : x ∈ X
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (hU m)
      exact ⟨i,fun _ => hi,fun hi' => (e hi').elim⟩
    exact ⟨l x,fun hm => (m hm).elim,fun _ => rfl⟩
  choose lab hl el using a
  have b (s : Simplex 1 (HSpace n)) :
      ∃ i, ((∃ i, lives (X ∩ U i) s) → lives (X ∩ U i) s) ∧
        (lives (X ∩ U (lab (point s 0))) s → i = lab (point s 0)) := by
    by_cases e : lives (X ∩ U (lab (point s 0))) s
    · exact ⟨_,fun _ => e,fun _ => rfl⟩
    by_cases m : ∃ i, lives (X ∩ U i) s
    · obtain ⟨i,hi⟩ := m
      exact ⟨i,fun _ => hi,fun hi' => (e hi').elim⟩
    exact ⟨_,fun hm => (m hm).elim,fun _ => rfl⟩
  choose tag cov pref using b
  exact ⟨⟨lab,hl,tag,cov,pref⟩,el⟩

namespace Marking
variable (M : Marking X U)

def readEdge (d : Fin r → Fin r → Fin r → ℚ) (i : Fin r) (s : Simplex 1 (HSpace n)) : ℚ :=
  d i (M.tag s) (M.lab (point s 1)) - d i (M.tag s) (M.lab (point s 0)) +
    d (M.tag s) (M.tag s) (M.tag s)

lemma change_index (hd : Cocycle X U d) {i j : Fin r} {s : Simplex 1 (HSpace n)}
    (hi : lives (X ∩ U i) s) (hj : lives (X ∩ U j) s) :
    M.readEdge d i s - M.readEdge d j s =
      d i j (M.lab (point s 1)) - d i j (M.lab (point s 0)) := by
  have m := M.covers s ⟨i,hi⟩
  have p (a : Fin 2) := hd i j (M.tag s) (M.lab (point s a)) (point s a)
    ⟨⟨⟨lives_point hi a,(lives_point hj a).2⟩,(lives_point m a).2⟩,
      M.mem _ (lives_point hi a).1⟩
  unfold readEdge
  linear_combination p 0 - p 1

lemma front (hd : Cocycle X U d) {i : Fin r} {s : Simplex 1 (HSpace n)}
    (hi : lives (X ∩ U i) s) (hm : lives (X ∩ U (M.lab (point s 0))) s) :
    M.readEdge d i s = d i (M.lab (point s 0)) (M.lab (point s 1)) := by
  let j := M.lab (point s 0)
  have h := (lives_point hm 0).2
  have p := hd i j j j (point s 0) ⟨⟨⟨lives_point hi 0,h⟩,h⟩,h⟩
  rw [readEdge,M.prefer s hm]
  dsimp [j] at p
  linear_combination p

def readPatch (d : Fin r → Fin r → Fin r → ℚ) (i : Fin r) (s : Simplex 2 (HSpace n)) : ℚ :=
  M.readEdge d i (simplexFace s 0) - M.readEdge d i (simplexFace s 1) +
    M.readEdge d i (simplexFace s 2)

lemma same (hd : Cocycle X U d) {i j : Fin r} {s : Simplex 2 (HSpace n)}
    (hi : lives (X ∩ U i) s) (hj : lives (X ∩ U j) s) :
    M.readPatch d i s = M.readPatch d j s := by
  have a (k : Fin 3) := M.change_index hd (lives_face hi k) (lives_face hj k)
  simp only [coord] at a
  have z := a 0
  have t := a 1
  have u := a 2
  norm_num [Fin.succAbove] at z t u
  simp +decide at u
  unfold readPatch
  linear_combination z - t + u

def table (d : Fin r → Fin r → Fin r → ℚ) (s : Simplex 2 (HSpace n)) : ℚ := by
  classical
  exact if h : ∃ i, lives (X ∩ U i) s then M.readPatch d h.choose s else 0

lemma local_read (hd : Cocycle X U d) {i : Fin r} {s : Simplex 2 (HSpace n)}
    (hi : lives (X ∩ U i) s) : M.table d s = M.readPatch d i s := by
  have h : ∃ j, lives (X ∩ U j) s := ⟨i,hi⟩
  rw [table,dif_pos h]
  exact M.same hd h.choose_spec hi

lemma vertex_read (hd : Cocycle X U d) {s : Simplex 2 (HSpace n)}
    (hm : ∀ a, lives (X ∩ U (M.lab (point s a))) s) :
    M.table d s = d (M.lab (point s 0)) (M.lab (point s 1)) (M.lab (point s 2)) := by
  let i := M.lab (point s 0)
  have h := hm 0
  have e (a : Fin 3) := M.front hd (lives_face h a)
    (by rw [coord]; exact lives_face (hm _) a)
  have z := e 0
  have t := e 1
  have u := e 2
  norm_num [coord,Fin.succAbove] at z t u
  simp +decide at u
  rw [M.local_read hd h,readPatch,z,t,u]
  have m := hd i i (M.lab (point s 1)) (M.lab (point s 2)) (point s 0)
    ⟨⟨⟨lives_point h 0,(lives_point h 0).2⟩,(lives_point (hm 1) 0).2⟩,(lives_point (hm 2) 0).2⟩
  dsimp only [i] at m
  linear_combination -m

end Marking

end
end CechReading

end

section

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
open Set Filter Function
open scoped Topology BigOperators
open SmallChainsProof.W863RegisteredSubdivision SmallChainsProof.W863SmallChains
open SmallChainsProof.W863SupportClasses
namespace CechReading
noncomputable section

variable {n r k j : ℕ} {X : Set (HSpace n)} {U : Fin r → Set (HSpace n)}
  {l : HSpace n → Fin r} {d : Fin r → Fin r → Fin r → ℚ}

def fine (X : Set (HSpace n)) (U : Fin r → Set (HSpace n)) (k : ℕ) :
    Submodule ℚ (Chain k (HSpace n)) :=
  Finsupp.supported ℚ ℚ {s | ∃ i, lives (X ∩ U i) s}

lemma in_fine {v : Chain k (HSpace n)} :
    v ∈ fine X U k ↔ ∀ s, v s ≠ 0 → ∃ i, lives (X ∩ U i) s := by
  rw [fine,Finsupp.mem_supported]
  exact ⟨fun h _ a => h (Finsupp.mem_support_iff.mpr a),
    fun h _ a => h _ (Finsupp.mem_support_iff.mp a)⟩

lemma face_in {s : Simplex (k+1) (HSpace n)} (h : lives X s) :
    ChainIn X (boundary k (Finsupp.single s 1)) := by
  apply (mem_supportedChains _ _).mp
  rw [WordPrism.edge_unit]
  apply (supportedChains k X).sum_mem
  intro i _
  apply (supportedChains k X).toAddSubgroup.zsmul_mem
  apply (mem_supportedChains X _).mpr
  exact WordPrism.on_single (lives (k:=k) X) (simplexFace s i) (lives_face h i) _

lemma fine_of_ranges {v : Chain k (HSpace n)} {w : Chain j (HSpace n)} (hz : v ∈ fine X U k)
    (h : ∀ s, w s ≠ 0 → ∃ t ∈ v.support, range s ⊆ range t) :
    w ∈ fine X U j := by
  apply in_fine.mpr
  intro s hs
  obtain ⟨t,ht,m⟩ := h s hs
  obtain ⟨i,e⟩ := in_fine.mp hz _ (Finsupp.mem_support_iff.mp ht)
  refine ⟨i,fun x => ?_⟩
  obtain ⟨y,eq⟩ := m (mem_range_self x)
  rw [← eq]
  exact e _

lemma fine_deep (op : ∀ i, IsOpen (U i)) (cov : X ⊆ ⋃ i, U i)
    {c : Chain k (HSpace n)} (hc : ChainIn X c) :
    ∃ N, ((subdivision k)^[N]) c ∈ fine X U k := by
  obtain ⟨N,m⟩ := eventually_subordinate c U op
    (fun s hs x => mem_iUnion.mp (cov (hc s (Finsupp.mem_support_iff.mp hs) x)))
  have e := (mem_small U _).mp (m N le_rfl)
  have sub := iterate_inside N c hc
  refine ⟨N,in_fine.mpr ?_⟩
  intro s hs
  obtain ⟨i,hi⟩ := e s (Finsupp.mem_support_iff.mpr hs)
  exact ⟨i,fun x => ⟨sub s hs x,hi x⟩⟩

namespace Marking
variable (M : Marking X U)

def readings (d : Fin r → Fin r → Fin r → ℚ) : Chain 2 (HSpace n) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (M.table d)

def on_patch (d : Fin r → Fin r → Fin r → ℚ) (i : Fin r) : Chain 1 (HSpace n) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (M.readEdge d i)

lemma simplex_d (hd : Cocycle X U d) {s : Simplex 2 (HSpace n)} {i : Fin r}
    (h : lives (X ∩ U i) s) :
    M.readings d (Finsupp.single s 1) = M.on_patch d i (boundary 1 (Finsupp.single s 1)) := by
  rw [readings,Finsupp.linearCombination_single,one_smul,M.local_read hd h,triangle_end]
  simp only [on_patch,map_add,map_sub,Finsupp.linearCombination_single,one_smul,readPatch]

lemma on_patch_d (hd : Cocycle X U d) {v : Chain 2 (HSpace n)} {i : Fin r}
    (h : ChainIn (X ∩ U i) v) :
    M.readings d v = M.on_patch d i (boundary 1 v) :=
  WordPrism.agree (M.readings d) ((M.on_patch d i).comp (boundary 1)) v
    (fun s hs => M.simplex_d hd (h s hs))

lemma kill_small (hd : Cocycle X U d) {v : Chain 3 (HSpace n)} (h : v ∈ fine X U 3) :
    M.readings d (boundary 2 v) = 0 := by
  refine WordPrism.agree ((M.readings d).comp (boundary 2)) 0 v ?_
  intro s hs
  obtain ⟨i,hi⟩ := in_fine.mp h s hs
  change M.readings d (boundary 2 (Finsupp.single s 1)) = 0
  rw [M.on_patch_d hd (face_in hi),WordPrism.edge_square,map_zero]

lemma comparison (hd : Cocycle X U d) {c : Chain 2 (HSpace n)} (hc : c ∈ fine X U 2)
    (cc : IsCycle c) (N : ℕ) :
    M.readings d (((subdivision 2)^[N]) c) = M.readings d c := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have hg : ((subdivision 2)^[N]) c ∈ fine X U 2 := by
      clear ih
      induction N with
      | zero => exact hc
      | succ N h =>
        rw [Function.iterate_succ_apply']
        exact fine_of_ranges h (subdivision_ranges _)
    have z := M.kill_small hd (fine_of_ranges hg (correction_ranges _))
    rw [boundary_correction_cycle _ (iterate_cycle N c cc),map_sub,sub_eq_zero] at z
    rw [Function.iterate_succ_apply',← z,ih]

lemma comm (c : Chain 3 (HSpace n)) (N : ℕ) :
    ((subdivision 2)^[N]) (boundary 2 c) = boundary 2 (((subdivision 3)^[N]) c) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,boundary_subdivision]

lemma kill_all (hd : Cocycle X U d) (op : ∀ i, IsOpen (U i)) (cov : X ⊆ ⋃ i, U i)
    {p : Chain 3 (HSpace n)} (hp : ChainIn X p) (hf : boundary 2 p ∈ fine X U 2) :
    M.readings d (boundary 2 p) = 0 := by
  obtain ⟨N,h⟩ := fine_deep op cov hp
  have hc : IsCycle (boundary 2 p) := WordPrism.edge_cycle 2 p
  rw [← M.comparison hd hf hc N,comm]
  exact M.kill_small hd h

/-- A cocycle on the small complex extends on the nose to a cocycle
on all continuous singular chains in X. Values away from X are arbitrary. -/
theorem extend (hd : Cocycle X U d) (op : ∀ i, IsOpen (U i)) (cov : X ⊆ ⋃ i, U i) :
    ∃ L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ, (∀ p, ChainIn X p → L (boundary 2 p) = 0) ∧
      ∀ v ∈ fine X U 2, L v = M.readings d v := by
  let S := fine X U 2
  let B := (supportedChains 3 X).map (boundary 2)
  let T := B.mkQ.comp S.subtype
  obtain ⟨f,hf⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨P,hP⟩ := ((M.readings d).comp (S.subtype.comp f)).exists_extend
  refine ⟨P.comp B.mkQ,?_,?_⟩
  · intro p hp
    have eq : boundary 2 p ∈ B := ⟨p,(mem_supportedChains X p).mpr hp,rfl⟩
    have z : B.mkQ (boundary 2 p) = 0 := (Submodule.Quotient.mk_eq_zero B).mpr eq
    rw [LinearMap.comp_apply,z,map_zero]
  · intro v hv
    let x : S := ⟨v,hv⟩
    let y := f (T.rangeRestrict x)
    have e : B.mkQ y.val = B.mkQ v := congrArg Subtype.val (LinearMap.congr_fun hf (T.rangeRestrict x))
    have mem : y.val - v ∈ B := (Submodule.Quotient.mk_eq_zero B).mp (by
      change B.mkQ (y.val-v) = 0
      rw [map_sub,e,sub_self])
    obtain ⟨p,hp,ep⟩ := mem
    have z := M.kill_all hd op cov ((mem_supportedChains X p).mp hp)
      (ep.symm ▸ S.sub_mem y.property hv)
    rw [ep,map_sub,sub_eq_zero] at z
    exact (LinearMap.congr_fun hP (T.rangeRestrict x)).trans z

end Marking
end
end CechReading

end

section

open OMA.S_wp_hodge_conjecture
open Set Filter Function
open scoped Topology BigOperators ContDiff
open SmallChainsProof.W863RegisteredSubdivision SmallChainsProof.W863AffineWords
open SmallChainsProof.W863WordRealization
open VerifiedStokes.W863SimplexInterior VerifiedStokes.SimplexStokes
namespace CechReading
noncomputable section

variable {n k j : ℕ} {X : Set (HSpace n)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def complete (p : Param k) : Fin (k+1) → ℝ := Fin.cons (1-∑ i, p i) p

lemma complete_affine (u : BarySimplex k) : complete (affine u) = u.val :=
  congrArg Subtype.val (bary_affine u)

lemma complete_sm (i : Fin (k+1)) : ContDiff ℝ ∞ (fun p : Param k => complete p i) := by
  cases i using Fin.cases with
  | zero =>
    simp only [complete,Fin.cons_zero]
    exact contDiff_const.sub (ContDiff.sum (fun _ _ => contDiff_apply ℝ ℝ _))
  | succ i =>
    simp only [complete,Fin.cons_succ]
    exact contDiff_apply ℝ ℝ i

lemma evaluate_sm {s : Simplex j E} (h : IsSmoothSimplex s)
    (v : Fin (k+1) → BarySimplex j) : IsSmoothSimplex (evaluate s v) := by
  obtain ⟨g,d,e⟩ := h
  let F (p : Param k) (i : Fin j) := ∑ b, complete p b * (v b).val i.succ
  have sf : ContDiff ℝ ∞ F := contDiff_pi.mpr fun i =>
    ContDiff.sum fun b _ => (complete_sm b).mul contDiff_const
  refine ⟨g ∘ F,contDiff_infty.mp ((contDiff_infty.mpr d).comp sf),fun t => ?_⟩
  have r : F (affine t) = affine (mix v t) := by
    funext i
    unfold F
    rw [complete_affine]
    exact (mix_val_apply v t i.succ).symm
  exact (congrArg g r).trans (e _)

lemma lift_sm (v : WordPrism.Words k (BarySimplex j)) {c : Chain j E} (h : IsSmoothChain c) :
    IsSmoothChain (lift j k v c) := by
  apply WordPrism.carry (lift j k v) c IsSmoothSimplex
  intro s hs
  rw [lift_single,one_smul]
  apply WordPrism.carry (realize s k) v IsSmoothSimplex
  intro w hw
  rw [realize_single]
  exact WordPrism.on_single IsSmoothSimplex _ (evaluate_sm (h s hs) w) _

lemma iterate_sm (N : ℕ) {c : Chain j E} (h : IsSmoothChain c) :
    IsSmoothChain (((subdivision j)^[N]) c) := by
  induction N with
  | zero => exact h
  | succ N ih =>
    rw [iterate_succ_apply']
    exact lift_sm _ ih

lemma correction_sm {c : Chain j E} (h : IsSmoothChain c) : IsSmoothChain (correction j c) :=
  lift_sm _ h

theorem period_deep {θ : AmbientForm (HSpace n) j} (s : ContDiff ℝ ∞ θ)
    (cl : ∀ x ∈ X, extDeriv θ x = 0) {c : Chain j (HSpace n)}
    (x : ChainIn X c) (sc : IsSmoothChain c) (z : IsCycle c) (N : ℕ) :
    periods θ (((subdivision j)^[N]) c) = periods θ c := by
  induction N with
  | zero => rfl
  | succ N ih =>
    let v := ((subdivision j)^[N]) c
    have xv : ChainIn X v := iterate_inside N c x
    have sv : IsSmoothChain v := iterate_sm N sc
    have zv : IsCycle v := iterate_cycle N c z
    have h : periods (extDeriv θ) (correction j v) = 0 := by
      rw [periods_eq]
      have eq : period (extDeriv θ) (correction j v) = period 0 (correction j v) := by
        apply GraphTransfer.period_tangent (correction_inside v xv) (correction_sm sv)
        intro g dg u hu
        rw [GraphTransfer.back,cl _ hu.self_of_nhds]
        rfl
      rw [eq]
      simp [period,Finsupp.sum,simplexPeriod]
    rw [← stokes_chain (contDiff_infty.mp s 1) (correction_sm sv),
      boundary_correction_cycle v zv,map_sub,sub_eq_zero] at h
    rw [iterate_succ_apply']
    exact h.symm.trans ih

end
end CechReading

end

section

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
open Set Filter Function ScalarDisk
open scoped Topology BigOperators ContDiff Manifold
namespace CechReading
noncomputable section

variable {n r k j : ℕ} {X : Set (HSpace n)} {U : Fin r → Set (HSpace n)}
  {d : Fin r → Fin r → Fin r → ℚ}

structure Weights (X : Set (HSpace n)) (U : Fin r → Set (HSpace n)) where
  w : Fin r → HSpace n → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (w i)
  freeze : ∀ x ∈ X, ∀ᶠ y in 𝓝 x, (∑ i, w i y) = 1 ∧ ∀ i, w i y ≠ 0 → x ∈ U i

lemma weights (cl : IsClosed X) (op : ∀ i, IsOpen (U i))
    (cov : X ⊆ ⋃ i, U i) : Nonempty (Weights X U) := by
  obtain ⟨V,hV,eV,fV⟩ := normal_exists_closure_subset cl (isOpen_iUnion op) cov
  obtain ⟨P,hP⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,HSpace n) isClosed_closure U op fV
  refine ⟨fun i => P i, fun i => contMDiff_iff_contDiff.mp (P i).contMDiff, ?_⟩
  intro x hx
  have h : ∀ᶠ y in 𝓝 x, ∀ i, P i y ≠ 0 → x ∈ U i := by
    apply eventually_all.mpr
    intro i
    by_cases hi : x ∈ U i
    · exact Eventually.of_forall fun _ _ => hi
    · have hn : x ∉ tsupport (P i) := fun hs => hi (hP i hs)
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
      exact fun hne => (hne hy).elim
  filter_upwards [h,hV.mem_nhds (eV hx)] with y hy hy'
  exact ⟨by simpa only [finsum_eq_sum_of_fintype] using P.sum_eq_one (subset_closure hy'),hy⟩

end
end CechReading

end

section

open OMA.S_wp_hodge_conjecture
open Set Filter Function ScalarDisk
open scoped Topology BigOperators ContDiff
namespace CechReading.Weights
noncomputable section

variable {n r : ℕ} {X : Set (HSpace n)} {U : Fin r → Set (HSpace n)}
  {d : Fin r → Fin r → Fin r → ℚ} (P : Weights X U)

section formula

variable (d : Fin r → Fin r → Fin r → ℚ)

def jump (i j : Fin r) (y : HSpace n) : ℂ := ∑ m, P.w m y • (-(d m i j:ℂ))

lemma jump_sm (i j : Fin r) : ContDiff ℝ ∞ (P.jump d i j) :=
  ContDiff.sum fun m _ => (P.smooth m).smul contDiff_const

def diff (i j : Fin r) := extDeriv (asZero (P.jump d i j))

lemma diff_sm (i j : Fin r) : ContDiff ℝ ∞ (P.diff d i j) :=
  ext_sm (asZero_sm (P.jump_sm d i j))

def localForm (i : Fin r) : AmbientForm (HSpace n) 1 :=
  fun y => ∑ m, P.w m y • P.diff d m i y

lemma local_sm (i : Fin r) : ContDiff ℝ ∞ (P.localForm d i) :=
  ContDiff.sum fun m _ => (P.smooth m).smul (P.diff_sm d m i)

def form : AmbientForm (HSpace n) 2 :=
  fun y => ∑ m, P.w m y • extDeriv (P.localForm d m) y

lemma smooth_form : ContDiff ℝ ∞ (P.form d) :=
  ContDiff.sum fun m _ => (P.smooth m).smul (ext_sm (P.local_sm d m))

end formula

lemma jumps (hd : Cocycle X U d) (i j k : Fin r) {x : HSpace n}
    (hx : x ∈ X) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    ∀ᶠ y in 𝓝 x, P.jump d j k y - P.jump d i k y + P.jump d i j y = -(d i j k : ℂ) := by
  filter_upwards [P.freeze x hx] with y hy
  unfold jump
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  trans ∑ m, P.w m y • (-(d i j k:ℂ))
  · refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hw : P.w m y = 0
    · simp [hw]
    · have h : (d i j k:ℂ) - d m j k + d m i k - d m i j = 0 := by
        exact_mod_cast hd m i j k x ⟨⟨⟨⟨hx,hy.2 m hw⟩,hi⟩,hj⟩,hk⟩
      rw [← smul_sub,← smul_add]
      congr 1
      linear_combination h
  · rw [← Finset.sum_smul,hy.1,one_smul]

lemma diffs (hd : Cocycle X U d) (i j k : Fin r) {x : HSpace n}
    (hx : x ∈ X) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    ∀ᶠ y in 𝓝 x, P.diff d i k y - P.diff d i j y = P.diff d j k y := by
  have h : (asZero (P.jump d j k) - (asZero (P.jump d i k) - asZero (P.jump d i j))) =ᶠ[𝓝 x]
      asZero (fun _ => -(d i j k:ℂ)) := by
    filter_upwards [P.jumps hd i j k hx hi hj hk] with y hy
    apply ContinuousAlternatingMap.ext
    intro v
    change P.jump d j k y - (P.jump d i k y - P.jump d i j y) = -(d i j k:ℂ)
    rwa [← sub_add]
  filter_upwards [h.extDeriv] with y hy
  rw [ext_sub (Q := asZero (P.jump d i k) - asZero (P.jump d i j)) (asZero_sm (P.jump_sm d j k))
      ((asZero_sm (P.jump_sm d i k)).sub (asZero_sm (P.jump_sm d i j))),
      ext_sub (asZero_sm (P.jump_sm d i k)) (asZero_sm (P.jump_sm d i j))] at hy
  have hc : extDeriv (asZero (fun _ : HSpace n => -(d i j k:ℂ))) y = 0 := by
    apply ContinuousAlternatingMap.ext
    intro v
    have e : v = ![v 0] := by ext a; fin_cases a; rfl
    rw [e,asZero_d]
    simp
  rw [hc,sub_eq_zero] at hy
  exact hy.symm

lemma patch (hd : Cocycle X U d) (i j : Fin r) {x : HSpace n}
    (hx : x ∈ X) (hi : x ∈ U i) (hj : x ∈ U j) :
    P.localForm d j - P.localForm d i =ᶠ[𝓝 x] P.diff d i j := by
  have h : ∀ᶠ y in 𝓝 x, ∀ m, x ∈ U m →
      P.diff d m j y - P.diff d m i y = P.diff d i j y := by
    apply eventually_all.mpr
    intro m
    exact eventually_all.mpr fun hm => P.diffs hd m i j hx hm hi hj
  filter_upwards [P.freeze x hx,h] with y hy he
  rw [Pi.sub_apply,localForm,localForm,← Finset.sum_sub_distrib]
  trans ∑ m, P.w m y • P.diff d i j y
  · refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hw : P.w m y = 0
    · simp [hw]
    · exact (smul_sub (P.w m y) (P.diff d m j y) (P.diff d m i y)).symm.trans
        (congrArg (fun a => P.w m y • a) (he m (hy.2 _ hw)))
  · rw [← Finset.sum_smul,hy.1,one_smul]

lemma patch_deriv (hd : Cocycle X U d) (i j : Fin r) {x : HSpace n}
    (hx : x ∈ X) (hi : x ∈ U i) (hj : x ∈ U j) :
    extDeriv (P.localForm d j) =ᶠ[𝓝 x] extDeriv (P.localForm d i) := by
  filter_upwards [(P.patch hd i j hx hi hj).extDeriv] with y hy
  rw [ext_sub (P.local_sm d j) (P.local_sm d i),diff,
    extDeriv_extDeriv (contDiff_infty.mp (asZero_sm (P.jump_sm d i j)) 2) (by simp),
    Pi.zero_apply,sub_eq_zero] at hy
  exact hy

lemma patch_form (hd : Cocycle X U d) (i : Fin r) {x : HSpace n}
    (hx : x ∈ X) (hi : x ∈ U i) :
    P.form d =ᶠ[𝓝 x] extDeriv (P.localForm d i) := by
  have h : ∀ᶠ y in 𝓝 x, ∀ m, x ∈ U m →
      extDeriv (P.localForm d m) y = extDeriv (P.localForm d i) y := by
    apply eventually_all.mpr
    intro m
    exact eventually_all.mpr fun hm => P.patch_deriv hd i m hx hi hm
  filter_upwards [P.freeze x hx,h] with y hy he
  unfold form
  trans ∑ m, P.w m y • extDeriv (P.localForm d i) y
  · refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hw : P.w m y = 0
    · simp [hw]
    · rw [he m (hy.2 _ hw)]
  · rw [← Finset.sum_smul,hy.1,one_smul]

lemma closed (hd : Cocycle X U d) (cov : X ⊆ ⋃ i, U i) (x : HSpace n) (hx : x ∈ X) :
    extDeriv (P.form d) x = 0 := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cov hx)
  rw [(P.patch_form hd i hx hi).extDeriv.self_of_nhds,
    extDeriv_extDeriv (contDiff_infty.mp (P.local_sm d i) 2) (by simp)]
  rfl

end
end CechReading.Weights

end

section

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
open Set Filter Function ScalarDisk GraphTransfer
open scoped Topology BigOperators ContDiff
open VerifiedStokes.SimplexStokes SmallChainsProof.W863RegisteredSubdivision
namespace CechReading
noncomputable section

variable {n r k : ℕ} {X : Set (HSpace n)} {U : Fin r → Set (HSpace n)}
  {d : Fin r → Fin r → Fin r → ℚ}

lemma integrals {P Q : AmbientForm (HSpace n) k} {s : Simplex k (HSpace n)}
    (ss : IsSmoothSimplex s) (h : ∀ t, P (s t) = Q (s t)) :
    simplexPeriod P s = simplexPeriod Q s := by
  apply LocalPotential.on_smooth ss (K:=range s) (fun t => mem_range_self _)
  intro g dg u hu
  obtain ⟨t,e⟩ := hu.self_of_nhds
  rw [back,back,← e,h]

namespace Marking
variable (M : Marking X U) (P : Weights X U)

def errorTerm (d : Fin r → Fin r → Fin r → ℚ) (s : Simplex 1 (HSpace n)) : ℂ :=
  simplexPeriod (P.localForm d (M.tag s)) s +
    P.jump d (M.tag s) (M.lab (point s 1)) (point s 1) -
    P.jump d (M.tag s) (M.lab (point s 0)) (point s 0) -
    (d (M.tag s) (M.tag s) (M.tag s) : ℂ)

lemma edge_integral (hd : Cocycle X U d) {s : Simplex 1 (HSpace n)}
    (ss : IsSmoothSimplex s) {i : Fin r} (hi : lives (X ∩ U i) s) :
    simplexPeriod (P.localForm d i) s =
      M.errorTerm P d s + (M.readEdge d i s : ℂ) -
      P.jump d i (M.lab (point s 1)) (point s 1) +
      P.jump d i (M.lab (point s 0)) (point s 0) := by
  have hj := M.covers s ⟨i,hi⟩
  have eq : simplexPeriod (P.localForm d (M.tag s) - P.localForm d i) s =
      simplexPeriod (P.diff d i (M.tag s)) s :=
    integrals ss fun t => (P.patch hd _ _ (hi t).1 (hi t).2 (hj t).2).self_of_nhds
  rw [LocalPotential.period_sub ss (P.local_sm _ _) (P.local_sm _ _),
    Weights.diff,LocalPotential.period_exact (P.jump_sm d _ _) ss] at eq
  have h (a : Fin 2) := (P.jumps hd i (M.tag s) (M.lab (point s a))
    (lives_point hi a).1 (lives_point hi a).2 (lives_point hj a).2
    (M.mem _ (lives_point hi a).1)).self_of_nhds
  have e₀ := h 0
  have e₁ := h 1
  unfold errorTerm readEdge
  push_cast
  unfold point at e₀ e₁ ⊢
  linear_combination -eq + e₀ - e₁

def errors (d : Fin r → Fin r → Fin r → ℚ) : Chain 1 (HSpace n) →ₗ[ℚ] ℂ :=
  Finsupp.linearCombination ℚ (M.errorTerm P d)

lemma triangle_integral (hd : Cocycle X U d) {s : Simplex 2 (HSpace n)}
    (ss : IsSmoothSimplex s) {i : Fin r} (hi : lives (X ∩ U i) s) :
    simplexPeriod (P.form d) s =
      M.errors P d (boundary 1 (Finsupp.single s 1)) + (M.table d s : ℂ) := by
  have eq : simplexPeriod (P.form d) s = simplexPeriod (extDeriv (P.localForm d i)) s :=
    integrals ss fun t => (P.patch_form hd _ (hi t).1 (hi t).2).self_of_nhds
  rw [eq,← stokes_simplex (contDiff_infty.mp (P.local_sm d i) 1) ss,
    Fin.sum_univ_three,Fin.val_zero,pow_zero,Fin.val_one,pow_one,
    show (2 : Fin 3).val = 2 from rfl,neg_one_sq,
    triangle_end,map_add,map_sub,M.local_read hd hi]
  have e (a : Fin 3) := M.edge_integral P hd (edge_smooth ss a) (lives_face hi a)
  simp only [coord] at e
  have z := e 0
  have t := e 1
  have u := e 2
  simp only [errors,Finsupp.linearCombination_single,one_smul,readPatch,z,t,u,
    show (0:Fin 3).succAbove 0 = 1 by decide,show (0:Fin 3).succAbove 1 = 2 by decide,
    show (1:Fin 3).succAbove 0 = 0 by decide,show (1:Fin 3).succAbove 1 = 2 by decide,
    show (2:Fin 3).succAbove 0 = 0 by decide,show (2:Fin 3).succAbove 1 = 1 by decide]
  push_cast
  ring

lemma integral_small (hd : Cocycle X U d) {c : Chain 2 (HSpace n)}
    (hc : c ∈ fine X U 2) (sc : IsSmoothChain c) :
    periods (P.form d) c = M.errors P d (boundary 1 c) + (M.readings d c : ℂ) := by
  let B := ((M.errors P d).comp (boundary 1)) + (Algebra.linearMap ℚ ℂ).comp (M.readings d)
  have aux : periods (P.form d) c = B c := by
    apply on_eq
    intro s hs
    obtain ⟨i,hi⟩ := in_fine.mp hc s hs
    simp only [periods, B, LinearMap.add_apply, LinearMap.comp_apply,readings,
      Algebra.linearMap_apply,Finsupp.linearCombination_single,one_smul]
    exact M.triangle_integral P hd (sc s hs) hi
  exact aux

theorem integral_all (hd : Cocycle X U d) (op : ∀ i, IsOpen (U i)) (cov : X ⊆ ⋃ i, U i)
    (L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ) (cl : ∀ p, ChainIn X p → L (boundary 2 p) = 0)
    (eq : ∀ v ∈ fine X U 2, L v = M.readings d v)
    (c : Chain 2 (HSpace n)) (hc : ChainIn X c) (sc : IsSmoothChain c) (z : IsCycle c) :
    period (P.form d) c = (L c : ℂ) := by
  obtain ⟨N,hN⟩ := fine_deep op cov hc
  obtain ⟨b,hb,eb⟩ := iterate_filling N c hc z
  have e := cl b hb
  rw [eb,map_sub,sub_eq_zero] at e
  have hz : boundary 1 (((subdivision 2)^[N]) c) = 0 := iterate_cycle N c z
  rw [← periods_eq,← period_deep (P.smooth_form d) (P.closed hd cov) hc sc z N,
    e,eq _ hN,M.integral_small P hd hN (iterate_sm N sc),hz,map_zero,zero_add]

end Marking
end
end CechReading

end

section

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
open Set Filter Function
open scoped Topology BigOperators ContDiff
namespace CechReading
noncomputable section

variable {n r k : ℕ} {X : Set (HSpace n)} {U : Fin r → Set (HSpace n)}
  {l : HSpace n → Fin r} {d : Fin r → Fin r → Fin r → ℚ}

def first (k : ℕ) : C(BarySimplex 2, BarySimplex (k+2)) :=
  ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val,by omega⟩ : Fin (k+3))),
    _root_.stdSimplex.continuous_map _⟩

def last (k : ℕ) : C(BarySimplex k, BarySimplex (k+2)) :=
  ⟨_root_.stdSimplex.map (fun i : Fin (k+1) => (⟨2+i.val,by omega⟩ : Fin (k+3))),
    _root_.stdSimplex.continuous_map _⟩

def sample (d : Fin r → Fin r → Fin r → ℚ) (l : HSpace n → Fin r)
    (s : Simplex (k+2) (HSpace n)) :=
  d (l (point s 0)) (l (point s 1)) (l (point s 2))

def marked (U : Fin r → Set (HSpace n)) (l : HSpace n → Fin r)
    (z : Chain k (HSpace n)) : Prop :=
  ∀ s, z s ≠ 0 → ∀ t i, s t ∈ U (l (point s i))

lemma point_first (s : Simplex (k+2) (HSpace n)) (i : Fin 3) :
    point (s.comp (first k)) i = point s ⟨i.val,by omega⟩ := by
  simp [point,first]

def readCap (d : Fin r → Fin r → Fin r → ℚ) (l : HSpace n → Fin r) (k : ℕ) :
    Chain (k+2) (HSpace n) →ₗ[ℚ] Chain k (HSpace n) :=
  Finsupp.linearCombination ℚ (fun s =>
    sample d l s • Finsupp.single (s.comp (last k)) (1:ℚ))

lemma expand (d : Fin r → Fin r → Fin r → ℚ) (l : HSpace n → Fin r) (z : Chain (k+2) (HSpace n)) :
    readCap d l k z =
      ∑ s ∈ z.support, (z s * sample d l s) • Finsupp.single (s.comp (last k)) (1:ℚ) := by
  simp only [readCap,Finsupp.linearCombination_apply,Finsupp.sum,smul_smul]

def cap (L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ) (k : ℕ) :
    Chain (k+2) (HSpace n) →ₗ[ℚ] Chain k (HSpace n) :=
  Finsupp.linearCombination ℚ (fun s =>
    L (Finsupp.single (s.comp (first k)) 1) • Finsupp.single (s.comp (last k)) (1:ℚ))

theorem realize (cl : IsClosed X) (op : ∀ i, IsOpen (U i)) (cov : X ⊆ ⋃ i, U i)
    {z : Chain (k+2) (HSpace n)} (iz : ChainIn X z) (mz : marked U l z)
    (hd : Cocycle X U d) :
    ∃ (P : Weights X U) (L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ),
      (∀ p, ChainIn X p → L (boundary 2 p) = 0) ∧
      (∀ v, ChainIn X v → IsSmoothChain v → IsCycle v → period (P.form d) v = (L v : ℂ)) ∧
      cap L k z = readCap d l k z := by
  obtain ⟨P⟩ := weights cl op cov
  obtain ⟨M,hm⟩ := mark l cov
  obtain ⟨L,cL,eL⟩ := M.extend hd op cov
  refine ⟨P,L,cL,M.integral_all P hd op cov L cL eL,?_⟩
  apply on_eq
  intro s hs
  have e (i : Fin 3) :
      M.lab (point (s.comp (first k)) i) = l (point s ⟨i.val,by omega⟩) := by
    rw [point_first]
    exact hm _ (mz s hs _ _)
  have m (i : Fin 3) : lives (X ∩ U (M.lab (point (s.comp (first k)) i))) (s.comp (first k)) := by
    rw [e]
    exact fun t => ⟨iz s hs _,mz s hs _ _⟩
  have f : Finsupp.single (s.comp (first k)) (1:ℚ) ∈ fine X U 2 :=
    in_fine.mpr (WordPrism.on_single (fun a => ∃ j, lives (X ∩ U j) a) _ ⟨_,m 0⟩ _)
  simp only [cap,readCap,Finsupp.linearCombination_single,one_smul,eL _ f,
    Marking.readings,M.vertex_read hd m,e,sample]
  rfl

end
end CechReading

end

section

/-
The following complex regularity theorem is taken from my proof of
wp-hodge-conjecture.R2.H1.R2.H2.R1.H2 in the same batch.
-/

section

open Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ComplexLocal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : E → F} {s : Set E} {x : E} {r M : ℝ}
lemma line_shift (v : E) (hv : ‖v‖ ≤ 1) {t : ℂ}
    (ht : t ∈ closedBall (0:ℂ) r) : x + t • v ∈ closedBall x r := by
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul]
  rw [mem_closedBall,dist_zero_right] at ht
  exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans ht

lemma line_deriv (v : E) (t : ℂ)
    (h : DifferentiableAt ℂ f (x + t • v)) :
    HasDerivAt (fun z : ℂ => f (x + z • v)) (fderiv ℂ f (x + t • v) v) t := by
  have a : HasDerivAt (fun z : ℂ => x + z • v) v t := by
    simpa using (((hasDerivAt_id' t).smul_const v).const_add x)
  exact h.hasFDerivAt.comp_hasDerivAt t a

lemma cauchy_apply (pr : 0 < r)
    (df : ∀ y ∈ closedBall x r, DifferentiableAt ℂ f y)
    (bound : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M)
    (v : E) (hv : ‖v‖ ≤ 1) : ‖fderiv ℂ f x v‖ ≤ M/r := by
  let g := fun t : ℂ => f (x + t • v)
  have dg (t : ℂ) (ht : t ∈ closedBall (0:ℂ) r) : DifferentiableAt ℂ g t :=
    (line_deriv v t (df _ (line_shift v hv ht))).differentiableAt
  have de : deriv g 0 = fderiv ℂ f x v := by
    have e := (line_deriv v 0 (df _ (line_shift v hv (mem_closedBall_self pr.le)))).deriv
    exact e.trans (by rw [zero_smul,add_zero])
  rw [← de]
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le pr ⟨?_,?_⟩ ?_
  · exact fun t ht => (dg t (ball_subset_closedBall ht)).differentiableWithinAt
  · exact fun t ht => (dg t (closure_ball_subset_closedBall ht)).continuousAt.continuousWithinAt
  · exact fun t ht => bound _ (line_shift v hv (sphere_subset_closedBall ht))

lemma cauchy_operator (pr : 0 < r) (pm : 0 ≤ M)
    (df : ∀ y ∈ closedBall x r, DifferentiableAt ℂ f y)
    (bound : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M) :
    ‖fderiv ℂ f x‖ ≤ M/r :=
  ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg pm pr.le)
    (fun v hv => cauchy_apply pr df bound v hv.le)

omit [NormedSpace ℂ E] in
lemma inner_ball {y : E} (hy : y ∈ ball x r) :
    closedBall y r ⊆ ball x (2*r) := by
  intro w hw
  rw [mem_closedBall] at hw
  rw [mem_ball] at hy ⊢
  linarith [dist_triangle w y x]

lemma cauchy_difference (pr : 0 < r) (pm : 0 ≤ M)
    (df : ∀ y ∈ ball x (2*r), DifferentiableAt ℂ f y)
    (dg : ∀ y ∈ ball x (2*r), DifferentiableAt ℂ g y)
    (bound : ∀ y ∈ ball x (2*r), dist (f y) (g y) ≤ M)
    {y : E} (hy : y ∈ ball x r) :
    dist (fderiv ℂ f y) (fderiv ℂ g y) ≤ M/r := by
  have sub := inner_ball hy
  have hm := sub (mem_closedBall_self pr.le)
  rw [dist_eq_norm,← fderiv_fun_sub (df y hm) (dg y hm)]
  apply cauchy_operator pr pm
  · exact fun z hz => (df z (sub hz)).sub (dg z (sub hz))
  · intro z hz
    rw [← dist_eq_norm]
    exact bound z (sub hz)

lemma uniform_holomorphic [CompleteSpace F] {a : ℕ → E → F}
    (pr : 0 < r) (da : ∀ n, ∀ y ∈ ball x (2*r), DifferentiableAt ℂ (a n) y)
    (lim : TendstoUniformlyOn a f atTop (ball x (2*r))) :
    DifferentiableAt ℂ f x := by
  let d := fun n => fderiv ℂ (a n)
  have cu : UniformCauchySeqOn d atTop (ball x r) := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    have e : 0 < (ε/2)*r := mul_pos (half_pos hε) pr
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp lim.uniformCauchySeqOn _ e
    refine ⟨N,fun i hi j hj y hy => ?_⟩
    have h := cauchy_difference pr e.le (da i) (da j)
      (fun z hz => (hN i hi j hj z hz).le) hy
    rw [mul_div_cancel_right₀ _ pr.ne'] at h
    exact h.trans_lt (half_lt_self hε)
  choose! D hD using fun y (hy : y ∈ ball x r) =>
    cauchy_map_iff_exists_tendsto.mp (cu.cauchy_map hy)
  have dd := cu.tendstoUniformlyOn_of_tendsto hD
  have sub : ball x r ⊆ ball x (2*r) := ball_subset_ball (by linarith)
  exact (hasFDerivAt_of_tendstoUniformlyOn isOpen_ball dd
    (fun n z hz => (da n z (sub hz)).hasFDerivAt)
    (fun z hz => lim.tendsto_at (sub hz)) (mem_ball_self pr)).differentiableAt

end ComplexLocal
end

end

section

open Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ComplexLocal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : E → F} {s : Set E} {x : E} {r M : ℝ}

lemma shift_deriv (df : DifferentiableAt ℂ f x) :
    HasFDerivAt (fun t => f (t+x)) (fderiv ℂ f x) (0:E) := by
  have d : HasFDerivAt f (fderiv ℂ f x) ((0:E)+x) := by rw [zero_add]; exact df.hasFDerivAt
  simpa only [ContinuousLinearMap.comp_id,Function.comp_def,id_eq] using d.comp 0 ((hasFDerivAt_id _).add_const x)

lemma shift_difference (pr : 0 < r)
    (df : ∀ y ∈ ball x (2*r), DifferentiableAt ℂ f y)
    {K : ℝ≥0} (lip : LipschitzOnWith K f (ball x (2*r))) {y z : E}
    (hy : y ∈ ball x r) (hz : z ∈ ball x r) :
    dist (fderiv ℂ f y) (fderiv ℂ f z) ≤ ((K:ℝ)/r) * dist y z := by
  have plus {a : E} (ha : a ∈ ball x r) {v : E} (hv : v ∈ closedBall (0:E) r) :
      v+a ∈ ball x (2*r) := by
    apply inner_ball ha
    simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_right,sub_zero] using hv
  have ny := plus hy (mem_closedBall_self pr.le)
  have nz := plus hz (mem_closedBall_self pr.le)
  rw [zero_add] at ny nz
  let h := fun v => f (v+y) - f (v+z)
  have e : fderiv ℂ h 0 = fderiv ℂ f y - fderiv ℂ f z :=
    ((shift_deriv (df y ny)).sub (shift_deriv (df z nz))).fderiv
  rw [dist_eq_norm (fderiv ℂ f y),← e,div_mul_eq_mul_div]
  refine cauchy_operator pr (by positivity) ?_ ?_
  · intro v hv
    exact ((df _ (plus hy hv)).comp v (differentiableAt_id.add_const y)).sub
      ((df _ (plus hz hv)).comp v (differentiableAt_id.add_const z))
  · intro v hv
    have p := lip.dist_le_mul _ (plus hy hv) _ (plus hz hv)
    rw [dist_eq_norm (v+y),add_sub_add_left_eq_sub,← dist_eq_norm,dist_eq_norm (f _)] at p
    exact p

lemma on_small_ball (hs : s ∈ 𝓝 x) (df : ∀ z ∈ s, DifferentiableAt ℂ f z) :
    ∃ r > (0:ℝ), ball x r ⊆ s ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℂ f) (ball x r) := by
  have cx := (df x (mem_of_mem_nhds hs)).continuousAt
  let M := ‖f x‖ + 1
  have pm : 0 < M := by unfold M; positivity
  have near : ∀ᶠ y in 𝓝 x, ‖f y‖ < M := cx.norm.eventually
    (gt_mem_nhds (show ‖f x‖ < M by unfold M; linarith))
  obtain ⟨a,pa,g⟩ := Metric.mem_nhds_iff.mp (inter_mem hs near)
  let r := a/4
  have pr : 0 < r := by unfold r; positivity
  have big : ball x (2*(2*r)) ⊆ ball x a := ball_subset_ball (by unfold r; linarith)
  have med : ball x (2*r) ⊆ ball x a := ball_subset_ball (by unfold r; linarith)
  have d : ∀ z ∈ ball x (2*r), DifferentiableAt ℂ f z := fun z hz => df z (g (med hz)).1
  let K : ℝ≥0 := ⟨M/(2*r),by positivity⟩
  have lip : LipschitzOnWith K f (ball x (2*r)) := by
    refine (convex_ball x _).lipschitzOnWith_of_nnnorm_fderiv_le d ?_
    intro y hy
    have b := (inner_ball hy).trans big
    change ‖fderiv ℂ f y‖ ≤ M/(2*r)
    exact cauchy_operator (by positivity) pm.le (fun z hz => df z (g (b hz)).1)
      (fun z hz => (g (b hz)).2.le)
  refine ⟨r,pr,fun _ h => (g (ball_subset_ball (show r ≤ a by unfold r; linarith) h)).1,
    ⟨(K:ℝ)/r,by positivity⟩,?_⟩
  exact LipschitzOnWith.of_dist_le_mul fun _ h _ i => shift_difference pr d lip h i

end ComplexLocal
end

end

section

open Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ComplexLocal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : E → F} {s : Set E} {x : E} {r M : ℝ}

lemma step_error (df : ∀ y ∈ ball x r, DifferentiableAt ℂ f y)
    {K : ℝ≥0} (lip : LipschitzOnWith K (fderiv ℂ f) (ball x r))
    (y : E) (hy : y ∈ ball x r) (v : E) (t : ℂ)
    (ht : t ≠ 0) (hz : y + t • v ∈ ball x r) :
    dist (fderiv ℂ f y v) (t⁻¹ • (f (y + t • v)-f y)) ≤ (K:ℝ)*‖v‖^2*‖t‖ := by
  let z := y+t • v
  have sub : segment ℝ y z ⊆ ball x r := (convex_ball _ _).segment_subset hy hz
  have rem : ‖f z-f y-fderiv ℂ f y (z-y)‖ ≤ (K:ℝ)*‖z-y‖*‖z-y‖ := by
    refine (convex_segment y z).norm_image_sub_le_of_norm_fderiv_le'
      (fun u h => df u (sub h)) ?_ (left_mem_segment ℝ y z) (right_mem_segment ℝ y z)
    intro u h
    have b := lip.dist_le_mul u (sub h) y hy
    rw [dist_eq_norm,dist_eq_norm] at b
    apply b.trans
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    have hs : segment ℝ y z ⊆ closedBall y ‖z-y‖ :=
      (convex_closedBall y _).segment_subset (mem_closedBall_self (norm_nonneg _))
        (by rw [mem_closedBall,dist_eq_norm])
    simpa only [mem_closedBall,dist_eq_norm] using hs h
  have ne : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht
  have e : z - y = t • v := add_sub_cancel_left _ _
  rw [dist_comm,dist_eq_norm]
  change ‖t⁻¹ • (f z-f y)-fderiv ℂ f y v‖ ≤ _
  rw [show t⁻¹ • (f z-f y)-fderiv ℂ f y v =
      t⁻¹ • (f z-f y-fderiv ℂ f y (z-y)) by rw [e,map_smul,smul_sub _ (f z-f y),inv_smul_smul₀ ht],
      norm_smul,norm_inv]
  refine (mul_le_mul_of_nonneg_left rem (by positivity : 0 ≤ ‖t‖⁻¹)).trans ?_
  rw [e,norm_smul]
  exact le_of_eq (by field_simp)

lemma partial_uniform (pr : 0 < r) (df : ∀ y ∈ ball x (2*r), DifferentiableAt ℂ f y)
    {K : ℝ≥0} (lip : LipschitzOnWith K (fderiv ℂ f) (ball x (2*r))) (v : E)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g : E → F, (∀ y ∈ ball x r, DifferentiableAt ℂ g y) ∧
      ∀ y ∈ ball x r, dist (fderiv ℂ f y v) (g y) < ε := by
  obtain ⟨a,pa,ha⟩ := exists_pos_mul_lt (lt_min hε pr) ((K:ℝ)*‖v‖^2+‖v‖)
  rw [add_mul,lt_min_iff] at ha
  let t := (a:ℂ)
  have ne : t ≠ 0 := by unfold t; exact_mod_cast pa.ne'
  have st (y : E) (hy : y ∈ ball x r) : y+t • v ∈ ball x (2*r) := by
    apply inner_ball hy
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
      show ‖t‖ = a by simp [t,abs_of_pos pa]]
    linarith [show 0 ≤ (K:ℝ)*‖v‖^2*a by positivity]
  have sub : ball x r ⊆ ball x (2*r) := ball_subset_ball (by linarith)
  refine ⟨fun y => t⁻¹ • (f (y+t • v)-f y),?_,?_⟩
  · intro y hy
    exact (((df _ (st _ hy)).comp y (differentiableAt_id.add_const _)).sub
      (df y (sub hy))).const_smul _
  · intro y hy
    apply (step_error df lip y (sub hy) v t ne (st y hy)).trans_lt
    rw [show ‖t‖ = a by simp [t,abs_of_pos pa]]
    linarith [show 0 ≤ ‖v‖*a by positivity]

lemma partial_holomorphic [CompleteSpace F] (hs : s ∈ 𝓝 x)
    (df : ∀ y ∈ s, DifferentiableAt ℂ f y) (v : E) :
    DifferentiableAt ℂ (fun y => fderiv ℂ f y v) x := by
  obtain ⟨b,pb,bsub,K,lip⟩ := on_small_ball hs df
  let r := b/4
  have pr : 0 < r := by unfold r; positivity
  have e : 2*(2*r)=b := by unfold r; ring
  rw [← e] at bsub lip
  obtain ⟨ε,_,pos,lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose a da ba using fun n => partial_uniform (by positivity : 0 < 2*r)
    (fun y hy => df y (bsub hy)) lip v (ε n) (pos n)
  refine uniform_holomorphic pr da (Metric.tendstoUniformlyOn_iff.mpr ?_)
  intro δ hδ
  exact (lim.eventually (gt_mem_nhds hδ)).mono fun n hn y hy => (ba n y hy).trans hn

end ComplexLocal
end

end

section

open scoped ContDiff
open Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ComplexLocal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : E → F} {s : Set E} {x : E} {r M : ℝ}

variable [FiniteDimensional ℂ E] [CompleteSpace F]

lemma fderiv_holomorphic (hs : IsOpen s) (df : DifferentiableOn ℂ f s) :
    DifferentiableOn ℂ (fderiv ℂ f) s := by
  let b := Module.finBasis ℂ E
  let mk := fun i => ContinuousLinearMap.smulRightL ℂ E F (b.coord i).toContinuousLinearMap
  have eq : fderiv ℂ f = fun y => ∑ i, mk i (fderiv ℂ f y (b i)) := by
    funext y
    ext v
    rw [sum_apply]
    change fderiv ℂ f y v = ∑ i, b.repr v i • fderiv ℂ f y (b i)
    simpa only [map_sum, map_smul] using congrArg (fderiv ℂ f y) (b.sum_repr v).symm
  rw [eq]
  intro x hx
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.fun_sum
  intro i _
  exact (mk i).differentiableAt.comp x (partial_holomorphic (hs.mem_nhds hx)
    (fun y hy => (df y hy).differentiableAt (hs.mem_nhds hy)) (b i))

theorem smooth (hs : IsOpen s) (df : DifferentiableOn ℂ f s) :
    ContDiffOn ℂ ∞ f s := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing F with
  | zero => rw [Nat.cast_zero]; exact contDiffOn_zero.mpr df.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hs]
    exact ⟨df, by simp, ih (fderiv_holomorphic hs df)⟩

end ComplexLocal
end

end

end

section

open Set Filter Function
open scoped ContDiff Topology
open OMA.S_wp_hodge_conjecture
namespace LocalPotential
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X : Set E} {x : E} {n d j : ℕ}

/- Smooth extension of any germ given by an open set of smooth points. -/
omit [FiniteDimensional ℝ F] in
lemma smooth_germ {p : E → F} (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ p y) :
    ∃ P : E → F, ContDiff ℝ ∞ P ∧ P =ᶠ[𝓝 x] p := by
  obtain ⟨f,sf,_,df,_,fx⟩ := exists_contDiff_tsupport_subset (n:=⊤)
    (show {y | ContDiffAt ℝ ∞ p y} ∈ 𝓝 x from h)
  let b : ContDiffBump (1:ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  have bz : b 0 = 0 := b.zero_of_le_dist (by norm_num [Real.dist_eq,b])
  let P (y : E) := b (f y) • p y
  refine ⟨P,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro y
    by_cases hy : y ∈ tsupport f
    · exact (b.contDiff.contDiffAt.comp y df.contDiffAt).smul (sf hy)
    · apply (contDiffAt_const (c:=(0:F))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      change f z = 0 at hz
      simp [P,hz,bz]
  · have hb : ∀ᶠ y in 𝓝 x, f y ∈ Metric.closedBall 1 b.rIn :=
      df.continuous.continuousAt.preimage_mem_nhds (by rw [fx]; exact Metric.closedBall_mem_nhds _ b.rIn_pos)
    filter_upwards [hb] with y hy
    simp [P,b.one_of_mem_closedBall hy]

/-- A smooth ambient extension of the inverse of an embedded parametrization. -/
lemma inverse_germ {U : Set F} {V : Set E} {p : F → E} {q : E → F} {u : F}
    (op : IsOpen U) (sm : ∀ v ∈ U, ContDiffAt ℝ ∞ p v) (hu : u ∈ U)
    (ov : IsOpen V) (img : p '' U = X ∩ V)
    (cq : ContinuousOn q (X ∩ V)) (left : ∀ v ∈ U, q (p v) = v)
    (reg : Injective (fderiv ℝ p u)) :
    ∃ Q : E → F, ContDiff ℝ ∞ Q ∧ ∀ᶠ y in 𝓝 (p u), y ∈ X → Q y = q y := by
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  let P := fderiv ℝ p u
  obtain ⟨l,hl⟩ := P.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr reg)
  let L : E →L[ℝ] F := l.toContinuousLinearMap
  let f := L ∘ p
  have smooth (v) (hv : v ∈ U) : ContDiffAt ℝ ∞ f v :=
    L.contDiff.contDiffAt.comp v (sm v hv)
  have d : HasFDerivAt f ((ContinuousLinearEquiv.refl ℝ F) : F →L[ℝ] F) u := by
    have eq : L.comp P = (ContinuousLinearEquiv.refl ℝ F : F →L[ℝ] F) := by
      ext x
      exact DFunLike.congr_fun hl x
    rw [← eq]
    exact L.hasFDerivAt.comp u ((sm _ hu).differentiableAt (by simp)).hasFDerivAt
  let e := (smooth _ hu).toOpenPartialHomeomorph f d (by simp)
  have src : u ∈ e.source := (smooth _ hu).mem_toOpenPartialHomeomorph_source d (by simp)
  have tgt : L (p u) ∈ e.target := e.map_source src
  have inv : ∀ᶠ v in 𝓝 u, (fderiv ℝ f v).IsInvertible := by
    exact ((smooth _ hu).continuousAt_fderiv (by simp)).preimage_mem_nhds
      (ContinuousLinearEquiv.isOpen.mem_nhds ⟨ContinuousLinearEquiv.refl ℝ F,d.fderiv.symm⟩)
  have te : Tendsto (e.symm ∘ L) (𝓝 (p u)) (𝓝 u) := by
    have z : e.symm (L (p u)) = u := e.left_inv src
    conv_rhs => rw [← z]
    exact (e.symm.continuousAt tgt).tendsto.comp L.continuous.continuousAt
  have hu' : p u ∈ X ∩ V := img ▸ mem_image_of_mem p hu
  have within : ∀ᶠ y in 𝓝 (p u), y ∈ X ∩ V → q y ∈ e.source := by
    rw [← eventually_nhdsWithin_iff]
    exact (cq (p u) hu').preimage_mem_nhdsWithin
      (e.open_source.mem_nhds (by rwa [left _ hu]))
  have aux : ∀ᶠ y in 𝓝 (p u), ContDiffAt ℝ ∞ (e.symm ∘ L) y ∧ (y ∈ X → e.symm (L y) = q y) := by
    filter_upwards [te.eventually (inter_mem (op.mem_nhds hu) inv), within,
      L.continuous.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds tgt),
      ov.mem_nhds hu'.2] with y hy wy ty vy
    have hv : e.symm (L y) ∈ U := hy.1
    obtain ⟨A,hA⟩ : (fderiv ℝ f (e.symm (L y))).IsInvertible := hy.2
    have di : HasFDerivAt f (A : F →L[ℝ] F) (e.symm (L y)) := by
      rw [hA]
      exact ((smooth _ hv).differentiableAt (by simp)).hasFDerivAt
    have de : ContDiffAt ℝ ∞ e.symm (L y) := e.contDiffAt_symm ty di (smooth _ hv)
    refine ⟨de.comp y L.contDiff.contDiffAt,?_⟩
    · intro xy
      have h := wy ⟨xy,vy⟩
      obtain ⟨v,hv',rfl⟩ := (show y ∈ p '' U by rw [img];exact ⟨xy,vy⟩)
      rw [left _ hv'] at h
      rw [left _ hv']
      exact e.left_inv h
  obtain ⟨Q,sQ,eq⟩ := smooth_germ (aux.mono fun _ h => h.1)
  refine ⟨Q,sQ,?_⟩
  filter_upwards [aux,eq] with y hy ey hx
  exact ey.trans (hy.2 hx)

end
end LocalPotential

end

section

open Set Filter Function
open scoped ContDiff Topology
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
namespace LocalPotential
noncomputable section

variable {n d : ℕ} {X : Set (HSpace n)}
  {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}

def plot (g : HChartSpace d → (Fin (n+1) → ℂ)) (x : HChartSpace d) := projPt (g x)

lemma plot_smooth (h : HolLiftInto X U g) (x) (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (plot g) x := by
  have glass : ContDiffAt ℝ ∞ g x :=
    ((ComplexLocal.smooth h.1 h.2.1).contDiffAt (h.1.mem_nhds hx)).restrict_scalars ℝ
  have coord := contDiffAt_pi.mp glass
  have bar (i : Fin (n+1)) : ContDiffAt ℝ ∞ (fun v => star (g v i)) x :=
    Complex.conjCLE.contDiff.contDiffAt.comp x (coord i)
  apply contDiffAt_pi.mpr
  intro ij
  simp only [plot,projPt, div_eq_mul_inv]
  exact ((coord ij.1).mul (bar ij.2)).mul ((ContDiffAt.sum (𝕜:=ℝ) (s:=Finset.univ)
    (f:=fun i u => g u i * star (g u i)) (fun i _ => (coord i).mul (bar i))).inv
    (normSum_ne_zero' (h.2.2 x hx).1))

/-- Smooth global functions in both directions, inverse on the local patch.
The forward function agrees there with a holomorphic homogeneous lift. -/
structure Chart (X : Set (HSpace n)) (d : ℕ) where
  U : Set (HChartSpace d)
  V : Set (HSpace n)
  g : HChartSpace d → (Fin (n+1) → ℂ)
  P : HChartSpace d → HSpace n
  Q : HSpace n → HChartSpace d
  sm : ContDiff ℝ ∞ P
  sq : ContDiff ℝ ∞ Q
  hol : HolLiftInto X U g
  op : IsOpen V
  rep : ∀ u ∈ U, P u = plot g u
  into : ∀ u ∈ U, P u ∈ V
  left : ∀ u ∈ U, Q (P u) = u
  right : ∀ y ∈ X ∩ V, Q y ∈ U ∧ P (Q y) = y
  reg : ∀ u ∈ U, Injective (fderiv ℝ (plot g) u)

theorem charts (hx : SmoothProj n d X) (x : HSpace n) (mx : x ∈ X) :
    ∃ C : Chart X d, x ∈ C.V := by
  obtain ⟨U,V,g,q,h,ov,xv,img,cq,left,reg⟩ := hx.2.2 x mx
  change plot g '' U = X ∩ V at img
  obtain ⟨u,hu,ex⟩ := (show x ∈ plot g '' U by rw [img]; exact ⟨mx,xv⟩)
  have qx : q x = u := ex ▸ (show q (plot g u) = u from left _ hu)
  have sp : ∀ᶠ y in 𝓝 u, ContDiffAt ℝ ∞ (plot g) y := by
    filter_upwards [h.1.mem_nhds hu] with y hy
    exact plot_smooth h y hy
  obtain ⟨P,sP,eP⟩ := smooth_germ sp
  obtain ⟨Q,sQ,eQ⟩ := inverse_germ (p:=plot g) h.1 (plot_smooth h) hu ov img cq left (reg _ hu)
  rw [ex] at eQ
  obtain ⟨D,dsub,dop,ud⟩ := _root_.mem_nhds_iff.mp (inter_mem (h.1.mem_nhds hu) eP)
  have qx' : Q x = u := (eQ.self_of_nhds mx).trans qx
  have pre : ∀ᶠ y in 𝓝 x, Q y ∈ D :=
    sQ.continuous.continuousAt.preimage_mem_nhds (dop.mem_nhds (by rwa [qx']))
  obtain ⟨B,bsub,bop,xb⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (ov.mem_nhds xv) (inter_mem eQ pre))
  let W := D ∩ P ⁻¹' B
  have sub : W ⊆ U := fun _ hw => (dsub hw.1).1
  have rep : ∀ v ∈ W, P v = plot g v := fun _ hw => (dsub hw.1).2
  have hw : HolLiftInto X W g := ⟨dop.inter (bop.preimage sP.continuous),h.2.1.mono sub,
    fun _ e => h.2.2 _ (sub e)⟩
  refine ⟨⟨W,B,g,P,Q,sP,sQ,hw,bop,rep,fun _ e => e.2,?_,?_,fun _ e => reg _ (sub e)⟩,xb⟩
  · intro v hv
    have pv : P v ∈ X := (rep v hv).symm ▸ (h.2.2 _ (sub hv)).2
    rw [(bsub hv.2).2.1 pv,rep _ hv]
    exact left _ (sub hv)
  · rintro y ⟨my,by'⟩
    have m : y ∈ X ∩ V := ⟨my,(bsub by').1⟩
    have eq : plot g (q y) = y := by
      rw [← img] at m
      obtain ⟨v,hv,rfl⟩ := m
      rw [show q (plot g v) = v from left _ hv]
    have hD : Q y ∈ D := (bsub by').2.2
    have right : P (Q y) = y := by
      calc
        _ = plot g (Q y) := (dsub hD).2
        _ = y := by rw [(bsub by').2.1 my,eq]
    exact ⟨⟨hD,show P (Q y) ∈ B by rwa [right]⟩,right⟩

end
end LocalPotential

end

section

open Set Filter Function
open scoped ContDiff Topology
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
open GraphTransfer ScalarDisk
namespace LocalPotential
noncomputable section

variable {n d : ℕ} {X : Set (HSpace n)}
  {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}
  {θ : AmbientForm (HSpace n) 2}

namespace Chart
variable (C : Chart X d)

lemma map_mem {u : HChartSpace d} (hu : u ∈ C.U) : C.P u ∈ X ∩ C.V := by
  refine ⟨?_,C.into _ hu⟩
  rw [C.rep _ hu]
  exact (C.hol.2.2 _ hu).2

lemma agrees {u : HChartSpace d} (hu : u ∈ C.U) : C.P =ᶠ[𝓝 u] plot C.g := by
  filter_upwards [C.hol.1.mem_nhds hu] with y hy
  exact C.rep _ hy

end Chart
end
end LocalPotential

end

section

open OMA.S_wp_hodge_conjecture
open Set Filter Function ScalarDisk GraphTransfer ContinuousAlternatingMap
open scoped Topology BigOperators ContDiff
namespace CupForms
noncomputable section

variable {n j k q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℂ} {B : AmbientForm E q} {x : E} {A : AmbientForm E 1}

abbrev Alt (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℕ) :=
  E [⋀^Fin q]→L[ℝ] ℂ

def linear : Alt E 1 →L[ℝ] E →L[ℝ] ℂ :=
  (ContinuousLinearMap.compL ℝ E (Alt E 0) ℂ
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).symm.toContinuousLinearEquiv.toContinuousLinearMap)
    ∘L (ContinuousAlternatingMap.curryLeftLI (n:=0) (𝕜:=ℝ) (E:=E) (F:=ℂ)).toContinuousLinearMap

lemma linear_apply (a : Alt E 1) (v : E) : linear a v = a ![v] := by
  change a (Fin.cons v (0 : Fin 0 → E)) = _
  congr 1
  ext i
  fin_cases i
  rfl

def times : Alt E q →L[ℝ] ℂ →L[ℝ] Alt E q :=
  (ContinuousLinearMap.lsmul ℝ ℂ).flip

def pair (a : Alt E 1) (b : Alt E q) : E →L[ℝ] Alt E q :=
  times b ∘L linear a

lemma pair_apply (a : Alt E 1) (b : Alt E q) (u : E) :
    pair a b u = a ![u] • b := by
  rw [pair,ContinuousLinearMap.comp_apply,linear_apply]
  rfl

def wedge (A : AmbientForm E 1) (B : AmbientForm E q) : AmbientForm E (q+1) :=
  fun x => alternatizeUncurryFin (pair (A x) (B x))

lemma smooth_linear {S T : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T] (g : S →L[ℝ] T) : ContDiff ℝ ∞ g :=
  g.contDiff

lemma scalar_times {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] {b : E → V} (sb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun y => (ContinuousLinearMap.lsmul ℝ ℂ).flip (b y)) :=
  ((ContinuousLinearMap.lsmul ℝ ℂ (E:=V)).flip.contDiff).comp sb

lemma clm_at {D V : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {S : E → D →L[ℝ] V}
    (h : DifferentiableAt ℝ S x) (w : D) :
    HasFDerivAt (fun y => S y w) ((fderiv ℝ S x).flip w) x := by
  exact (ContinuousLinearMap.apply ℝ V w).hasFDerivAt.comp x h.hasFDerivAt

lemma pair_sm (sa : ContDiff ℝ ∞ A) (sb : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (fun x => pair (A x) (B x)) :=
  by
    have h : ContDiff ℝ ∞ (fun y => times (B y)) :=
      scalar_times sb
    have g : ContDiff ℝ ∞ (fun y => linear (A y)) :=
      (smooth_linear (S:=Alt E 1) (T:=E →L[ℝ] ℂ) linear).comp sa
    exact h.clm_comp g

lemma wedge_sm (sa : ContDiff ℝ ∞ A) (sb : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (wedge A B) :=
  by
    let T : (E →L[ℝ] Alt E q) →L[ℝ] Alt E (q+1) := alternatizeUncurryFinCLM ℝ E ℂ
    have d : ContDiff ℝ ∞ T := smooth_linear (S:=E →L[ℝ] Alt E q) (T:=Alt E (q+1)) T
    exact d.comp (pair_sm sa sb)

lemma wedge_apply (A : AmbientForm E 1) (B : AmbientForm E q) (x : E) (v : Fin (q+1) → E) :
    wedge A B x v = ∑ i : Fin (q+1), (-1 : ℤ)^i.val •
      (A x ![v i] * B x (i.removeNth v)) := by
  simp only [wedge,alternatizeUncurryFin_apply,pair_apply,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]

lemma scalar_rule (sf : ContDiff ℝ ∞ f) (sb : ContDiff ℝ ∞ B) (x : E) :
    extDeriv (f • B) x =
      f x • extDeriv B x + wedge (extDeriv (asZero f)) B x := by
  have e : pair (extDeriv (asZero f) x) (B x) = (fderiv ℝ f x).smulRight (B x) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [pair_apply,asZero_d]
    rfl
  rw [wedge,e,extDeriv,extDeriv,fderiv_smul (sf.differentiable (by simp) x)
    (sb.differentiable (by simp) x),alternatizeUncurryFin_add,alternatizeUncurryFin_smul]

def layer (A : AmbientForm E 1) (B : AmbientForm E q) (x : E) :
    E →L[ℝ] E →L[ℝ] Alt E q := fderiv ℝ (fun y => pair (A y) (B y)) x

lemma deriv_layer (sa : ContDiff ℝ ∞ A) (sb : ContDiff ℝ ∞ B) (x v w : E) :
    layer A B x v w = (fderiv ℝ A x v) ![w] • B x + A x ![w] • fderiv ℝ B x v := by
  let S := fun y => pair (A y) (B y)
  have h : DifferentiableAt ℝ S x := (pair_sm sa sb).differentiable (by simp) x
  have d := clm_at h w
  have t := (((ContinuousAlternatingMap.apply ℝ E ℂ ![w]).hasFDerivAt.comp x
    ((sa.differentiable (by simp) x).hasFDerivAt)).smul
    (sb.differentiable (by simp) x).hasFDerivAt)
  have e : (fun y => S y w) =
      fun y => (ContinuousAlternatingMap.apply ℝ E ℂ ![w] ∘ A) y • B y := by
    funext y
    exact pair_apply _ _ _
  rw [e] at d
  have eq := DFunLike.congr_fun (d.unique t) v
  rw [add_comm]
  exact eq

lemma deriv_wedge (sa : ContDiff ℝ ∞ A) (sb : ContDiff ℝ ∞ B) (x : E) :
    extDeriv (wedge A B) x =
      alternatizeUncurryFin (alternatizeUncurryFinCLM ℝ E ℂ ∘L layer A B x) := by
  have h : DifferentiableAt ℝ (fun y => pair (A y) (B y)) x :=
    (pair_sm sa sb).differentiable (by simp) x
  have e : wedge A B =
      (alternatizeUncurryFinCLM ℝ E ℂ) ∘ (fun y => pair (A y) (B y)) := rfl
  rw [e,extDeriv,((alternatizeUncurryFinCLM ℝ E ℂ).hasFDerivAt.comp x h.hasFDerivAt).fderiv]
  rfl

end
end CupForms

end

section

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
open Set Filter Function CechReading
open scoped Topology BigOperators ContDiff
namespace CupDescent
noncomputable section

variable {n j q r : ℕ} {X : Set (HSpace n)} {U : Fin r → Set (HSpace n)}
  {l : HSpace n → Fin r} {d : Fin r → Fin r → Fin r → ℚ}

def label (l : HSpace n → Fin r) (s : Simplex j (HSpace n)) := l (point s 0)

def rem (s : Simplex (j+1) (HSpace n)) := simplexFace s 0

lemma lab_succ (l : HSpace n → Fin r) (s : Simplex (j+1) (HSpace n)) (i : Fin (j+1)) :
    label l (simplexFace s i.succ) = label l s := by
  simp only [label,coord,Fin.succ_succAbove_zero]

lemma rem_succ (s : Simplex (j+2) (HSpace n)) (i : Fin (j+2)) :
    rem (simplexFace s i.succ) = simplexFace (rem s) i := by
  apply ContinuousMap.ext
  intro x
  simp only [rem,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    Fin.succAbove_zero,_root_.stdSimplex.map_comp_apply]
  congr 2
  exact funext (Fin.succ_succAbove_succ i)

lemma rem_rear (s : Simplex (j+2) (HSpace n)) : rem (rem s) = s.comp (last j) := by
  apply ContinuousMap.ext
  intro x
  simp only [rem,simplexFace,last,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    Fin.succAbove_zero,_root_.stdSimplex.map_comp_apply]
  congr 2
  funext i
  exact Fin.ext (by simp; omega)

lemma lab_drop (l : HSpace n → Fin r) (s : Simplex (j+1) (HSpace n)) :
    label l (rem s) = l (point s 1) := by
  simp only [label,rem,coord,Fin.succAbove_zero,Fin.succ_zero_eq_one]

lemma lab_twice (l : HSpace n → Fin r) (s : Simplex (j+2) (HSpace n)) :
    label l (rem (rem s)) = l (point s 2) := by
  rw [lab_drop,rem,coord,Fin.succAbove_zero,Fin.succ_one_eq_two]

def delta (F : Simplex j (HSpace n) → ℂ) (s : Simplex (j+1) (HSpace n)) :=
  ∑ i : Fin (j+2), (-1 : ℂ)^i.val * F (simplexFace s i)

lemma delta_succ (F : Simplex j (HSpace n) → ℂ) (s : Simplex (j+1) (HSpace n)) :
    delta F s = F (rem s) -
      ∑ i : Fin (j+1), (-1 : ℂ)^i.val * F (simplexFace s i.succ) := by
  rw [delta,Fin.sum_univ_succ]
  simp [rem,pow_succ,neg_mul,sub_eq_add_neg,Finset.sum_neg_distrib]

def select (l : HSpace n → Fin r) (A : Fin r → Simplex j (HSpace n) → ℂ)
    (s : Simplex j (HSpace n)) := A (label l s) s

lemma delta_select (l : HSpace n → Fin r) (A : Fin r → Simplex j (HSpace n) → ℂ)
    (s : Simplex (j+1) (HSpace n)) :
    delta (select l A) s = delta (A (label l s)) s +
      (A (label l (rem s)) (rem s) - A (label l s) (rem s)) := by
  rw [delta_succ,delta_succ]
  simp only [select,lab_succ]
  abel

def lift (l : HSpace n → Fin r) (F : Fin r → Fin r → Simplex j (HSpace n) → ℂ)
    (s : Simplex (j+1) (HSpace n)) := select l (F (label l s)) (rem s)

lemma delta_lift (l : HSpace n → Fin r) (F : Fin r → Fin r → Simplex j (HSpace n) → ℂ)
    (s : Simplex (j+2) (HSpace n)) :
    delta (lift l F) s =
      F (label l (rem s)) (label l (rem (rem s))) (rem (rem s)) -
      delta (select l (F (label l s))) (rem s) := by
  rw [delta_succ]
  simp only [lift,lab_succ,rem_succ,delta,select]

lemma account (l : HSpace n → Fin r) (d : Fin r → Fin r → Fin r → ℚ)
    (T : Simplex (j+2) (HSpace n) → ℂ) (K : Simplex j (HSpace n) → ℂ)
    (A : Fin r → Simplex (j+1) (HSpace n) → ℂ)
    (F : Fin r → Fin r → Simplex j (HSpace n) → ℂ)
    (s : Simplex (j+2) (HSpace n))
    (hA : T s = delta (A (label l s)) s)
    (hF : A (label l (rem s)) (rem s) - A (label l s) (rem s) =
      delta (F (label l s) (label l (rem s))) (rem s))
    (hK : F (label l (rem s)) (label l (rem (rem s))) (rem (rem s)) -
      F (label l s) (label l (rem (rem s))) (rem (rem s)) +
      F (label l s) (label l (rem s)) (rem (rem s)) =
      -(sample d l s:ℂ) * K (rem (rem s))) :
    T s = delta (select l A) s + delta (lift l F) s +
      (sample d l s:ℂ) * K (s.comp (last j)) := by
  rw [delta_select,delta_lift,delta_select,← rem_rear]
  linear_combination hA - hF - hK

def chainRead (F : Simplex j (HSpace n) → ℂ) := Finsupp.linearCombination ℚ F

lemma delta_chain (F : Simplex j (HSpace n) → ℂ) (s : Simplex (j+1) (HSpace n)) :
    chainRead F (boundary j (Finsupp.single s 1)) = delta F s := by
  simp only [boundary,Finsupp.linearCombination_single,one_smul,map_sum,chainRead,delta,
    Rat.smul_def,Rat.cast_pow,Rat.cast_neg,Rat.cast_one]

lemma account_chain (l : HSpace n → Fin r) (d : Fin r → Fin r → Fin r → ℚ)
    (T : Simplex (j+2) (HSpace n) → ℂ) (K : Simplex j (HSpace n) → ℂ)
    (A W : Simplex (j+1) (HSpace n) → ℂ) {z : Chain (j+2) (HSpace n)}
    (hz : IsCycle z) (h : ∀ s, z s ≠ 0 →
      T s = delta A s + delta W s + (sample d l s:ℂ) * K (s.comp (last j))) :
    chainRead T z = chainRead K (readCap d l j z) := by
  have e : chainRead T z =
      ((chainRead A).comp (boundary (j+1)) + (chainRead W).comp (boundary (j+1)) +
        (chainRead K).comp (readCap d l j)) z := by
    apply on_eq
    intro s hs
    simp only [LinearMap.add_apply,LinearMap.comp_apply,delta_chain]
    simp only [readCap,chainRead,Finsupp.linearCombination_single,one_smul,map_smul,Rat.smul_def]
    exact h s hs
  change boundary (j+1) z = 0 at hz
  simpa only [LinearMap.add_apply,LinearMap.comp_apply,hz,map_zero,zero_add] using e

end
end CupDescent

end

section

open OMA.S_wp_hodge_conjecture
open Set Filter Function ScalarDisk GraphTransfer ContinuousAlternatingMap
open scoped Topology BigOperators ContDiff
namespace CupForms
noncomputable section

variable {n j k q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℂ} {B : AmbientForm E q} {x : E} {A : AmbientForm E 1}

/-- Evaluation of the product of a two-form and a q-form. The second index
is indexed in the tuple left after deletion of the first index. -/
def product (θ : AmbientForm E 2) (B : AmbientForm E q) (x : E) (v : Fin (q+2) → E) : ℂ :=
  ∑ i : Fin (q+1), ∑ j ≥ i, (-1 : ℤ)^(i.val + j.val) •
    (θ x ![v i.castSucc,v j.succ] * B x (j.removeNth (i.castSucc.removeNth v)))

lemma two (A : AmbientForm E 1) (x u v : E) :
    extDeriv A x ![u,v] = (fderiv ℝ A x u) ![v] - (fderiv ℝ A x v) ![u] := by
  have e : (0:Fin 2).removeNth ![u,v] = ![v] := by ext i; fin_cases i; rfl
  have h : (1:Fin 2).removeNth ![u,v] = ![u] := by ext i; fin_cases i; rfl
  rw [extDeriv,alternatizeUncurryFin_apply,Fin.sum_univ_two,e,h]
  simp [sub_eq_add_neg]

def cross (A : AmbientForm E 1) (B : AmbientForm E q) (x : E) :
    E →L[ℝ] E →L[ℝ] Alt E q := 
  ((ContinuousLinearMap.compL ℝ E (Alt E q) (Alt E q)).flip (fderiv ℝ B x)) ∘L
    ((ContinuousLinearMap.lsmul ℝ ℂ (E:=Alt E q)) ∘L linear (A x))

lemma cross_apply (A : AmbientForm E 1) (B : AmbientForm E q) (x u v : E) :
    cross A B x u v = A x ![u] • fderiv ℝ B x v := by
  rw [cross,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,linear_apply]
  rfl

lemma wedge_deriv (A : AmbientForm E 1) (B : AmbientForm E q) (x : E) :
    wedge A (extDeriv B) x =
      alternatizeUncurryFin (alternatizeUncurryFinCLM ℝ E ℂ ∘L cross A B x) := by
  have eq : pair (A x) (extDeriv B x) =
      alternatizeUncurryFinCLM ℝ E ℂ ∘L cross A B x := by
    apply ContinuousLinearMap.ext
    intro u
    rw [pair_apply,ContinuousLinearMap.comp_apply,alternatizeUncurryFinCLM_apply,
      cross,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,linear_apply]
    exact (alternatizeUncurryFin_smul (A x ![u]) (fderiv ℝ B x)).symm
  rw [wedge,eq]

lemma deriv_rule (sa : ContDiff ℝ ∞ A) (sb : ContDiff ℝ ∞ B) (x : E)
    (v : Fin (q+2) → E) :
    extDeriv (wedge A B) x v + wedge A (extDeriv B) x v =
      product (extDeriv A) B x v := by
  rw [deriv_wedge sa sb,wedge_deriv,
    alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_apply,
    alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_apply,product,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_add,deriv_layer sa sb,deriv_layer sa sb,cross_apply,cross_apply,
    ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.add_apply,
    two]
  simp only [ContinuousAlternatingMap.smul_apply,smul_eq_mul,sub_mul]
  congr 1
  abel

end
end CupForms

end

section

open OMA.S_wp_hodge_conjecture
open Set Filter Function ScalarDisk GraphTransfer LocalPotential
open scoped Topology BigOperators ContDiff
open VerifiedStokes.SimplexStokes
namespace CupForms
noncomputable section

variable {n d q k : ℕ} {X : Set (HSpace n)}
  {η : AmbientForm (HSpace n) q}

/-- The restriction of the differential vanishes on all smooth plots in X. -/
def Flat (X : Set (HSpace n)) (η : AmbientForm (HSpace n) q) : Prop :=
  ∀ m : ℕ, ∀ (p : Param m → HSpace n), ContDiff ℝ ∞ p → ∀ u,
    (∀ᶠ y in 𝓝 u, p y ∈ X) → back p (extDeriv η) u = 0

lemma flat_lift (hx : SmoothProj n d X)
    (e : ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ u ∈ U,
      ∀ v : Fin (q+1) → HChartSpace d, extDeriv η (plot g u)
        (fun i => fderiv ℝ (plot g) u (v i)) = 0) :
    Flat X η := by
  intro m p sp u h
  obtain ⟨C,hv⟩ := charts hx _ h.self_of_nhds
  have eq : C.P ∘ (C.Q ∘ p) =ᶠ[𝓝 u] p := by
    filter_upwards [h,sp.continuous.continuousAt.preimage_mem_nhds (C.op.mem_nhds hv)] with y hy hvy
    exact (C.right _ ⟨hy,hvy⟩).2
  have mem := (C.right _ ⟨h.self_of_nhds,hv⟩).1
  have t : back C.P (extDeriv η) (C.Q (p u)) = 0 := by
    rw [back_eq _ (C.agrees mem)]
    apply ContinuousAlternatingMap.ext
    intro v
    exact e _ _ C.hol _ mem v
  rw [← back_eq (extDeriv η) eq,back_comp _ ((C.sq.comp sp).differentiable (by simp) u)
    (C.sm.differentiable (by simp) _)]
  change (back C.P (extDeriv η) (C.Q (p u))).compContinuousLinearMap _ = _
  rw [t]
  rfl

lemma off_flat (hx : SmoothProj n d X) {γ : AmbientForm (HSpace n) (2*k)}
    (hγ : OffDiagonalTest X d k γ) : Flat X γ := by
  obtain ⟨_,a,b,_,_,h⟩ := hγ
  exact flat_lift hx fun U g hg u hu => (h U g hg u hu).1

lemma flat_zero (dη : Flat X η)
    {b : Chain (q+1) (HSpace n)} (ib : ChainIn X b) (sb : IsSmoothChain b) :
    periods (extDeriv η) b = 0 := by
  have e : period (extDeriv η) b = period 0 b := by
    apply period_tangent ib sb
    intro p sp u h
    rw [dη _ _ sp _ h]
    rfl
  rw [periods_eq,e]
  simp [period,Finsupp.sum,simplexPeriod]

lemma periods_diff (sη : ContDiff ℝ ∞ η) (dη : Flat X η)
    {c v : Chain q (HSpace n)} {b : Chain (q+1) (HSpace n)}
    (ib : ChainIn X b) (sb : IsSmoothChain b) (eb : boundary q b = c-v) :
    period η c = period η v := by
  have h := flat_zero dη ib sb
  rw [← stokes_chain (contDiff_infty.mp sη 1) sb,eb,map_sub,sub_eq_zero,periods_eq,periods_eq] at h
  exact h

end
end CupForms

end

section

open OMA.S_wp_hodge_conjecture
open Set Filter Function ScalarDisk GraphTransfer ContinuousAlternatingMap
open scoped Topology BigOperators ContDiff
namespace CupForms
noncomputable section

variable {n j k q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℂ} {B : AmbientForm E q} {x : E} {A : AmbientForm E 1}
  {θ : AmbientForm E 2} {X : Set (HSpace n)}

/-- The first factor has degree two, so the two inserted slots give a
factor of two under alternation. -/
def doubleInsertion (a : Alt E 2) (b : Alt E q) : E →L[ℝ] E →L[ℝ] Alt E q :=
  (ContinuousLinearMap.compL ℝ E ℂ (Alt E q) (times b)) ∘L
    (linear ∘L a.curryLeft)

lemma doubleInsertion_apply (a : Alt E 2) (b : Alt E q) (u v : E) :
    doubleInsertion a b u v = a ![u,v] • b := by
  change times b (linear (a.curryLeft u) v) = _
  rw [linear_apply]
  have ev : a.curryLeft u ![v] = a ![u,v] := by
    change a (Fin.cons u ![v]) = _
    congr 1
  rw [ev]
  rfl

lemma exchange (a : Alt E 2) (u v : E) : a ![v,u] = -a ![u,v] := by
  have e : ![v,u] = ![u,v] ∘ Equiv.swap (0:Fin 2) 1 := by
    ext i
    fin_cases i <;> simp
  rw [e]
  exact a.toAlternatingMap.map_swap _ (by decide : (0:Fin 2) ≠ 1)

def cup (θ : AmbientForm E 2) (B : AmbientForm E q) : AmbientForm E (q+2) :=
  fun x => (2:ℂ)⁻¹ • alternatizeUncurryFin
    (alternatizeUncurryFinCLM ℝ E ℂ ∘L doubleInsertion (θ x) (B x))

lemma cup_apply (θ : AmbientForm E 2) (B : AmbientForm E q) (x : E) (v : Fin (q+2) → E) :
    cup θ B x v = product θ B x v := by
  rw [cup,ContinuousAlternatingMap.smul_apply,
    alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_apply,product,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [doubleInsertion_apply,doubleInsertion_apply,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.smul_apply,exchange _ (v i.castSucc) (v j.succ),
    smul_comm (2:ℂ)⁻¹]
  congr 1
  simp only [smul_eq_mul]
  ring

lemma differential (sa : ContDiff ℝ ∞ A) (sb : ContDiff ℝ ∞ B) (x : E) :
    extDeriv (wedge A B) x + wedge A (extDeriv B) x = cup (extDeriv A) B x := by
  ext v
  rw [ContinuousAlternatingMap.add_apply,cup_apply,deriv_rule sa sb]

end
end CupForms

end

section

open OMA.S_wp_hodge_conjecture
open Set Filter Function ScalarDisk GraphTransfer LocalPotential CechReading MeasureTheory
open scoped Topology BigOperators ContDiff
open VerifiedStokes.SimplexStokes
namespace CupForms
noncomputable section

variable {n k q r : ℕ} {X : Set (HSpace n)} {U : Fin r → Set (HSpace n)}
  {d : Fin r → Fin r → Fin r → ℚ}
  {f : HSpace n → ℂ} {η : AmbientForm (HSpace n) q}
  {A : AmbientForm (HSpace n) 1} {θ : AmbientForm (HSpace n) 2}

lemma wedge_zero (A : AmbientForm (HSpace n) 1) (dη : Flat X η)
    {m : ℕ} {p : Param m → HSpace n} (sp : ContDiff ℝ ∞ p) {x}
    (h : ∀ᶠ y in 𝓝 x, p y ∈ X) (v : Fin (q+2) → Param m) :
    wedge A (extDeriv η) (p x) (fun a => fderiv ℝ p x (v a)) = 0 := by
  rw [wedge_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have e : extDeriv η (p x) (i.removeNth fun a => fderiv ℝ p x (v a)) = 0 :=
    DFunLike.congr_fun (dη _ _ sp _ h) (i.removeNth v)
  rw [e,mul_zero,smul_zero]

lemma local_wedge (sη : ContDiff ℝ ∞ η) (dη : Flat X η) (sa : ContDiff ℝ ∞ A)
    {s : Simplex (q+2) (HSpace n)} (ss : IsSmoothSimplex s) (xs : lives X s)
    (eq : ∀ t, θ (s t) = extDeriv A (s t)) :
    simplexPeriod (cup θ η) s = CupDescent.delta (simplexPeriod (wedge A η)) s := by
  have h : simplexPeriod (cup θ η) s = simplexPeriod (cup (extDeriv A) η) s :=
    integrals ss fun t => by rw [cup,cup,eq]
  rw [h,CupDescent.delta,stokes_simplex (contDiff_infty.mp (wedge_sm sa sη) 1) ss]
  apply on_smooth ss xs
  intro p sp x hx
  apply ContinuousAlternatingMap.ext
  intro v
  rw [back_apply,back_apply,← differential sa sη,ContinuousAlternatingMap.add_apply,
    wedge_zero A dη sp hx,add_zero]

lemma wedge_minus (P Q : AmbientForm (HSpace n) 1) (η : AmbientForm (HSpace n) q)
    (x : HSpace n) :
    wedge P η x - wedge Q η x = wedge (P-Q) η x := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ContinuousAlternatingMap.sub_apply,wedge_apply,Pi.sub_apply,
    ← Finset.sum_sub_distrib,sub_mul,smul_sub]

lemma local_scalar (sη : ContDiff ℝ ∞ η) (dη : Flat X η)
    (sf : ContDiff ℝ ∞ f) {s : Simplex (q+1) (HSpace n)}
    (ss : IsSmoothSimplex s) (xs : lives X s) :
    simplexPeriod (wedge (extDeriv (asZero f)) η) s =
      CupDescent.delta (simplexPeriod (f • η)) s := by
  rw [CupDescent.delta,stokes_simplex (contDiff_infty.mp
    (show ContDiff ℝ ∞ (f • η) from sf.smul sη) 1) ss]
  apply on_smooth ss xs
  intro p sp x hx
  apply ContinuousAlternatingMap.ext
  intro v
  have e : extDeriv η (p x) (fun a => fderiv ℝ p x (v a)) = 0 :=
    DFunLike.congr_fun (dη _ _ sp _ hx) v
  rw [back_apply,back_apply,scalar_rule sf sη,ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply,e,smul_zero,zero_add]

lemma scale_period (b : ℂ) (η : AmbientForm (HSpace n) q)
    (s : Simplex q (HSpace n)) :
    simplexPeriod (b • η) s = b * simplexPeriod η s := by
  simp only [simplexPeriod,Pi.smul_apply,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul,integral_const_mul]

end
end CupForms

end

section

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
open Set Filter Function ScalarDisk GraphTransfer LocalPotential CechReading CupForms
open scoped Topology BigOperators ContDiff
open VerifiedStokes.SimplexStokes
namespace CupDescent
noncomputable section

variable {n k q r : ℕ} {X : Set (HSpace n)} {U : Fin r → Set (HSpace n)}
  {d : Fin r → Fin r → Fin r → ℚ} {l : HSpace n → Fin r}
  {η : AmbientForm (HSpace n) q}

def localA (P : Weights X U) (d : Fin r → Fin r → Fin r → ℚ)
    (η : AmbientForm (HSpace n) q) (i : Fin r) :=
  simplexPeriod (wedge (P.localForm d i) η)

def localF (P : Weights X U) (d : Fin r → Fin r → Fin r → ℚ)
    (η : AmbientForm (HSpace n) q) (i j : Fin r) :=
  simplexPeriod (P.jump d i j • η)

variable (P : Weights X U)

lemma overlap (hd : Cocycle X U d) (sη : ContDiff ℝ ∞ η) (dη : Flat X η)
    {i j : Fin r} {s : Simplex (q+1) (HSpace n)} (ss : IsSmoothSimplex s)
    (xs : lives X s) (hi : lives (U i) s) (hj : lives (U j) s) :
    localA P d η j s - localA P d η i s = delta (localF P d η i j) s := by
  rw [localA,localA,← period_sub ss (wedge_sm (P.local_sm _ _) sη)
    (wedge_sm (P.local_sm _ _) sη),localF,← local_scalar sη dη (P.jump_sm d _ _) ss xs]
  apply integrals ss
  intro t
  have h := (P.patch hd i j (xs t) (hi t) (hj t)).self_of_nhds
  rw [Pi.sub_apply,wedge_minus,wedge,wedge,h,Weights.diff]

lemma triple (hd : Cocycle X U d) (sη : ContDiff ℝ ∞ η)
    {i j k : Fin r} {s : Simplex q (HSpace n)} (ss : IsSmoothSimplex s)
    (xs : lives X s) (hi : lives (U i) s) (hj : lives (U j) s) (hk : lives (U k) s) :
    localF P d η j k s - localF P d η i k s + localF P d η i j s =
      -(d i j k:ℂ) * simplexPeriod η s := by
  have sm (a b : Fin r) : ContDiff ℝ ∞ (P.jump d a b • η) := (P.jump_sm _ _ _).smul sη
  have ce : ContDiff ℝ ∞ (-(d i j k:ℂ) • η) := sη.const_smul (-(d i j k:ℂ))
  rw [localF,localF,localF,← period_sub ss (sm j k) (sm i k),← scale_period,← eq_sub_iff_add_eq,
    ← period_sub ss ce (sm i j)]
  apply integrals ss
  intro t
  have e := (P.jumps hd i j k (xs t) (hi t) (hj t) (hk t)).self_of_nhds
  apply ContinuousAlternatingMap.ext
  intro v
  change (P.jump d j k (s t) • η (s t) - P.jump d i k (s t) • η (s t)) v =
    (-(d i j k:ℂ) • η (s t) - P.jump d i j (s t) • η (s t)) v
  simp only [ContinuousAlternatingMap.sub_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  rw [← sub_mul,← sub_mul,eq_sub_iff_add_eq.mpr e]

lemma smooth_face {s : Simplex (q+1) (HSpace n)} (ss : IsSmoothSimplex s) :
    IsSmoothSimplex (rem s) := by
  obtain ⟨g,hg,eq⟩ := ss
  let a (p : Param q) := CechReading.complete p
  have d : ContDiff ℝ ∞ a := contDiff_pi.mpr fun i => CechReading.complete_sm i
  refine ⟨g ∘ a,contDiff_infty.mp ((contDiff_infty.mpr hg).comp d),fun t => ?_⟩
  let u := _root_.stdSimplex.map (0 : Fin (q+2)).succAbove t
  have h : a (fun i => t.val i.succ) = fun i => u.val i.succ := by
    change CechReading.complete (VerifiedStokes.W863SimplexInterior.affine t) = _
    rw [CechReading.complete_affine]
    funext i
    change _ = FunOnFinite.linearMap ℝ ℝ _ t.val i.succ
    rw [FunOnFinite.linearMap_apply_apply,Fin.succAbove_zero]
    simp [Finset.sum_filter]
  exact (congrArg g h).trans (eq u)

end
end CupDescent

end

section

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
open Set Filter Function CechReading CupForms
open scoped Topology BigOperators ContDiff
namespace CupDescent
noncomputable section

variable {n r q : ℕ} {X : Set (HSpace n)} {U : Fin r → Set (HSpace n)}
    {l : HSpace n → Fin r} {d : Fin r → Fin r → Fin r → ℚ}
    {η : AmbientForm (HSpace n) q} (P : Weights X U)

lemma defect (hd : Cocycle X U d) (sη : ContDiff ℝ ∞ η) (dη : Flat X η)
    {s : Simplex (q+2) (HSpace n)} (x : lives X s) (ss : IsSmoothSimplex s)
    (m : ∀ t i, s t ∈ U (l (point s i))) :
    simplexPeriod (cup (P.form d) η) s =
      (chainRead (select l (localA P d η)) + chainRead (lift l (localF P d η)))
        (boundary (q+1) (Finsupp.single s 1)) +
      (sample d l s:ℂ) * simplexPeriod η (s.comp (last q)) := by
  rw [LinearMap.add_apply,delta_chain,delta_chain]
  have ma (i : Fin (q+3)) : lives (U (l (point s i))) s := fun t => m t i
  have ma0 : lives (U (label l s)) s := ma 0
  have ma1 : lives (U (label l (rem s))) s := by rw [lab_drop]; exact ma 1
  have ma2 : lives (U (label l (rem (rem s)))) s := by rw [lab_twice]; exact ma 2
  have face {Y : Set (HSpace n)} (h : lives Y s) : lives Y (rem s) := lives_face h _
  have both {Y : Set (HSpace n)} (h : lives Y s) : lives Y (rem (rem s)) :=
    lives_face (face h) _
  have t := smooth_face ss
  refine account l d (simplexPeriod (cup (P.form d) η)) (simplexPeriod η)
    (localA P d η) (localF P d η) s ?_ ?_ ?_
  · exact local_wedge sη dη (P.local_sm d (label l s)) ss x
      (fun u => (P.patch_form hd _ (x u) (ma0 u)).self_of_nhds)
  · exact overlap P hd sη dη t (face x) (face ma0) (face ma1)
  · have h := triple P hd sη (smooth_face t) (both x) (both ma0) (both ma1) (both ma2)
    rw [lab_twice,lab_drop] at h
    rw [lab_twice,lab_drop]
    exact h

lemma triangle_value (M : Marking X U) (hl : ∀ x, x ∈ U (l x) → M.lab x = l x)
    (hd : Cocycle X U d) (L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ)
    (eL : ∀ v ∈ fine X U 2, L v = M.readings d v) {s : Simplex 2 (HSpace n)}
    (xs : lives X s) (m : ∀ t i, s t ∈ U (l (point s i))) :
    L (Finsupp.single s 1) = (d (l (point s 0)) (l (point s 1)) (l (point s 2))) := by
  have e (i : Fin 3) : M.lab (point s i) = l (point s i) := hl _ (m _ _)
  have h (i : Fin 3) : lives (X ∩ U (M.lab (point s i))) s := by
    rw [e]
    exact fun t => ⟨xs t,m t i⟩
  have f : Finsupp.single s (1:ℚ) ∈ fine X U 2 :=
    in_fine.mpr (WordPrism.on_single (fun a => ∃ j, lives (X ∩ U j) a) s ⟨_,h 0⟩ _)
  rw [eL _ f,Marking.readings,Finsupp.linearCombination_single,one_smul,M.vertex_read hd h,
    e,e,e]

theorem comparison : OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro n k X hx r U l d op cov hd
  obtain ⟨P⟩ := weights (projective_compact hx.1).isClosed op cov
  obtain ⟨M,hm⟩ := mark l cov
  obtain ⟨L,cL,eL⟩ := M.extend hd op cov
  refine ⟨P.form d,L,P.smooth_form d,P.closed hd cov,cL,
    M.integral_all P hd op cov L cL eL,?_,?_⟩
  · intro s xs v m
    exact triangle_value M hm hd L eL xs m
  · intro η hη
    refine ⟨cup (P.form d) η,
      chainRead (select l (localA P d η)) + chainRead (lift l (localF P d η)),
      fun x v => cup_apply _ _ x v,?_⟩
    intro rear a s xs ss m
    exact defect P hd (l:=l) (contDiff_infty.mpr hη.1) (off_flat hx hη) xs ss m

end
end CupDescent

end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1.H2 := by
  exact CupDescent.comparison
