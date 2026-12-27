import OMAReductions.R_wp_hodge_conjecture_R2_H1_R2
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Localizing the first Chern cap using a frame on a dense open set

Credit: @William7743. Original statement by @Hennyrick. Uses R2 by
@matthewalbert-tech and R2.H1.R2 by @William7743. The Alexander-Whitney
lemmas are from my earlier R1.H3.R1.H1.R1 (#326411). The mapped boundary
calculation generalizes that of R2.H1.R2.

This is a conditional reduction. H1 follows classically from Serre,
Geometrie algebrique et geometrie analytique (1956), Proposition 18
in rank one, by taking a frame on a nonempty Zariski open set.
H2 is ordinary dimension drop in the formulation with linear equations.
H3 is a topological subdivision statement for compact projective pairs.
One takes the inverse images of two open sets. The first is a
neighborhood allowing cycles to be moved to T and the second is the
complement of T. Subdivision and its correction preserve
the old simplex images. No part of GAGA is inferred from this topology.

A vertex label function need not be continuous. It cannot just be
reapplied to new vertices after subdivision. Instead augment the target
by tags with the topology induced by projection. Tag every parameter
point by the first active old vertex. This operation preserves faces.
On the complement of T, lift a local frame along each edge and use its
logarithmic change to correct the transition log. On a triangle, one
log of the first frame on the entire triangle proves the formula even
for repeated tags. Project from complex to rational coefficients.
The corrected cap is supported over the pieces meeting T and differs
from the requested cap by boundaries. The proof works also for k = 0.
-/

open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators

namespace OMA.R_wp_hodge_conjecture_R2_H1_R2_H4_R1

/-- The analytic input, a weak consequence of algebraization. Only a
continuous frame off some proper algebraic set is asked for. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∀ (r : ℕ) (U : Fin r → Set (HSpace n)) (g : Fin r → Fin r → HSpace n → ℂ),
    (∀ i, IsOpen (U i)) → (X ⊆ ⋃ i, U i) →
    (∀ i j, ContinuousOn (g i j) (X ∩ U i ∩ U j)) →
    (∀ i j, ∀ x ∈ X ∩ U i ∩ U j, g i j x ≠ 0) →
    (∀ i j (V : Set (HChartSpace (k+1))) p, HolLiftInto X V p →
      ∀ y ∈ V, projPt (p y) ∈ U i ∩ U j →
        DifferentiableAt ℂ (fun w => g i j (projPt (p w))) y) →
    (∀ i j a, ∀ x ∈ X ∩ U i ∩ U j ∩ U a, g i j x * g j a x = g i a x) →
    ∃ T, T ⊆ X ∧ (X \ T).Nonempty ∧ ProjAlg n T ∧
      ∃ h : Fin r → HSpace n → ℂ,
      (∀ i, ContinuousOn (h i) ((X \ T) ∩ U i)) ∧
      (∀ i, ∀ x ∈ (X \ T) ∩ U i, h i x ≠ 0) ∧
      (∀ i j, ∀ x ∈ (X \ T) ∩ U i ∩ U j, h i x = g i j x * h j x)

/-- Dimension drop on a connected smooth projective variety. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∀ T, T ⊆ X → (X \ T).Nonempty → ProjAlg n T → SmallSupport n k T

/-- Subdivide so that every cycle carried by projected pieces meeting T
can be moved to T. Both the new cycle and the connecting chain must stay
simplex by simplex in old images. No line bundle data or cochains. -/
def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ T, T ⊆ X → ProjAlg n T →
    ∀ (M : Type) (_ : TopologicalSpace M) (P : C(M,HSpace n))
      (j : ℕ) (a : Chain j M), ChainIn (P ⁻¹' X) a → IsCycle a →
    ∃ (u : Chain j M) (b : Chain (j+1) M), IsCycle u ∧ boundary j b = a-u ∧
      (∀ s, u s ≠ 0 → ∃ r, a r ≠ 0 ∧ range s ⊆ range r) ∧
      (∀ s, b s ≠ 0 → ∃ r, a r ≠ 0 ∧ range s ⊆ range r) ∧
      ∀ (m : ℕ) (w : Chain m (HSpace n)),
      ChainIn {x | ∃ s, u s ≠ 0 ∧ (∃ v, P (s v) ∈ T) ∧ ∃ y, P (s y) = x} w →
      IsCycle w → ∃ z, ChainIn T z ∧ IsCycle z ∧
        ∃ e, ChainIn X e ∧ boundary m e = w-z

section

variable {j k : ℕ}

lemma active_vertex (x : BarySimplex j) :
    ∃ i : Fin (j+1), x.val i ≠ 0 ∧ ∀ r, x.val r ≠ 0 → i ≤ r := by
  let R := Finset.univ.filter (fun i => x.val i ≠ 0)
  have hR : R.Nonempty := by
    by_contra e
    have h (i) : x.val i = 0 := by
      by_contra ne
      exact e ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩⟩
    have g : ∑ i, x.val i = 1 := x.property.2
    simp [h] at g
  refine ⟨R.min' hR, (Finset.mem_filter.mp (R.min'_mem hR)).2, ?_⟩
  exact fun i hi => Finset.min'_le R i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)

lemma transfer_active {u : Fin (j+1) → Fin (k+1)} (hu : StrictMono u)
    {x : BarySimplex j} {i : Fin (j+1)} (hi : x.val i ≠ 0)
    (lo : ∀ r, x.val r ≠ 0 → i ≤ r) {a : Fin (k+1)}
    (ha : (_root_.stdSimplex.map u x).val a ≠ 0)
    (low : ∀ b, (_root_.stdSimplex.map u x).val b ≠ 0 → a ≤ b) : a = u i := by
  have at_im (p) : (_root_.stdSimplex.map u x).val (u p) = x.val p := by
    change FunOnFinite.linearMap ℝ ℝ u x.val (u p) = _
    rw [FunOnFinite.linearMap_apply_apply]
    simp [Finset.sum_filter,hu.injective.eq_iff]
  refine le_antisymm (low _ (by rwa [at_im])) ?_
  by_contra! h
  apply ha
  change FunOnFinite.linearMap ℝ ℝ u x.val a = _
  rw [FunOnFinite.linearMap_apply_apply]
  refine Finset.sum_eq_zero fun b hb => ?_
  by_contra ne
  exact (not_le.mpr h) ((hu.monotone (lo b ne)).trans_eq (Finset.mem_filter.mp hb).2)

/-- Label the whole simplex by the first vertex with nonzero barycentric
coordinate. Projection is continuous. The tag itself need not be. -/
lemma tags {E I : Type} [TopologicalSpace E] (l : E → I) :
    ∃ (M : Type) (_ : TopologicalSpace M) (p : C(M,E)) (lab : M → I)
      (lift : ∀ j, Simplex j E → Simplex j M),
    (∀ j s, p.comp (lift j s) = s) ∧
    (∀ j (s : Simplex j E) i,
      lab (lift j s (_root_.stdSimplex.vertex i)) = l (s (_root_.stdSimplex.vertex i))) ∧
    (∀ j (s : Simplex j E) x, ∃ i,
      lab (lift j s x) = l (s (_root_.stdSimplex.vertex i))) ∧
    (∀ j (s : Simplex (j+1) E) i,
      simplexFace (lift (j+1) s) i = lift j (simplexFace s i)) := by
  classical
  choose a nz lo using fun (j : ℕ) (x : BarySimplex j) => active_vertex x
  let _ : TopologicalSpace (E × I) := TopologicalSpace.induced Prod.fst inferInstance
  let p : C(E × I,E) := ⟨Prod.fst,continuous_induced_dom⟩
  let lift : ∀ j, Simplex j E → Simplex j (E × I) := fun j s =>
    ⟨fun x => (s x,l (s (_root_.stdSimplex.vertex (a j x)))),
      continuous_induced_rng.mpr s.continuous⟩
  refine ⟨E × I,inferInstance,p,Prod.snd,lift,fun _ _ => rfl,?_,?_,?_⟩
  · intro j s i
    have e : a j (_root_.stdSimplex.vertex i) = i := by
      by_contra hn
      have nn := nz j (_root_.stdSimplex.vertex i)
      simp only [_root_.stdSimplex.vertex,Pi.single_eq_of_ne hn,ne_eq,not_true_eq_false] at nn
    change l (s (_root_.stdSimplex.vertex (a _ (_root_.stdSimplex.vertex i)))) = _
    rw [e]
  · intro j s x
    exact ⟨a j x,rfl⟩
  · intro j s i
    apply ContinuousMap.ext
    intro x
    refine Prod.ext rfl ?_
    change l (s (_root_.stdSimplex.vertex (a _ (_root_.stdSimplex.map i.succAbove x)))) =
      l (s (_root_.stdSimplex.map i.succAbove (_root_.stdSimplex.vertex (a j x))))
    rw [transfer_active (Fin.strictMono_succAbove i) (nz j x) (lo j x)
      (nz _ _) (lo _ _),_root_.stdSimplex.map_vertex]

lemma mapped_boundary {E M : Type} [TopologicalSpace E] [TopologicalSpace M]
    (f : ∀ i, Simplex i E → Simplex i M)
    (ff : ∀ i (s : Simplex (i+1) E) a, simplexFace (f (i+1) s) a = f i (simplexFace s a))
    (b : Chain (j+1) E) :
    boundary j (Finsupp.mapDomain (f (j+1)) b) = Finsupp.mapDomain (f j) (boundary j b) := by
  induction b using Finsupp.induction with
  | zero => simp only [Finsupp.mapDomain_zero, map_zero]
  | single_add s q b _ _ ih =>
    rw [Finsupp.mapDomain_add, map_add, ih, map_add, Finsupp.mapDomain_add]
    congr 1
    rw [Finsupp.mapDomain_single, boundary, Finsupp.linearCombination_single,
      boundary, Finsupp.linearCombination_single, Finsupp.mapDomain_smul, Finsupp.mapDomain_finsetSum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finsupp.mapDomain_single,ff]

lemma mapped_cycle {E M : Type} [TopologicalSpace E] [TopologicalSpace M]
    (f : ∀ i, Simplex i E → Simplex i M)
    (ff : ∀ i (s : Simplex (i+1) E) a, simplexFace (f (i+1) s) a = f i (simplexFace s a))
    {c : Chain j E} (z : IsCycle c) : IsCycle (Finsupp.mapDomain (f j) c) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j c = 0 at z
    change boundary j _ = 0
    rw [mapped_boundary f ff, z, Finsupp.mapDomain_zero]

end

section

variable {j : ℕ}

/-- A logarithm on one parameter simplex. The argument need not be
smooth and there is no global choice of a logarithm on a chart. -/
lemma lift_exp (g : BarySimplex j → ℂ) (hg : Continuous g) (ng : ∀ x, g x ≠ 0) :
    ∃ f : BarySimplex j → ℂ, Continuous f ∧ ∀ x, Complex.exp (f x) = g x := by
  let cv := convex_stdSimplex ℝ (Fin (j+1))
  let _ : ContractibleSpace (BarySimplex j) :=
    cv.contractibleSpace ⟨_,(_root_.stdSimplex.vertex 0).property⟩
  let _ : LocallyPathConnectedSpace (BarySimplex j) := cv.locallyPathConnectedSpace _
  let a : BarySimplex j := _root_.stdSimplex.vertex 0
  obtain ⟨F,⟨_,e⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨g,hg⟩ : C(BarySimplex j,ℂ)) (a₀ := a) (Complex.exp_log (ng a)) (fun x => ng x)
  exact ⟨F,F.continuous,fun x => congrFun e x⟩

lemma same_increment {f g : BarySimplex j → ℂ} (hf : Continuous f) (hg : Continuous g)
    (eq : ∀ x, Complex.exp (f x) = Complex.exp (g x)) (a b : BarySimplex j) :
    f b - f a = g b - g a := by
  let _ : ContractibleSpace (BarySimplex j) :=
    (convex_stdSimplex ℝ (Fin (j+1))).contractibleSpace
      ⟨_,(_root_.stdSimplex.vertex 0).property⟩
  have h : (fun x => f x - f a) = (fun x => g x - g a) := by
    apply Complex.isCoveringMap_exp.eq_of_comp_eq (hf.sub continuous_const)
      (hg.sub continuous_const) _ a (by simp)
    funext x
    apply Subtype.ext
    change Complex.exp (f x - f a) = Complex.exp (g x - g a)
    rw [Complex.exp_sub,Complex.exp_sub,eq,eq]
  exact congrFun h b

/-- Any continuous branch along an edge gives the same difference. -/
lemma change_along {E I : Type} [TopologicalSpace E] (h : I → E → ℂ) :
    ∃ a : Simplex 1 E → I → ℂ, ∀ s i (f : BarySimplex 1 → ℂ), Continuous f →
      (∀ x, Complex.exp (f x) = h i (s x)) →
      a s i = f (_root_.stdSimplex.vertex 1) - f (_root_.stdSimplex.vertex 0) := by
  classical
  suffices go : ∀ s : Simplex 1 E, ∀ i, ∃ c : ℂ, ∀ f : BarySimplex 1 → ℂ, Continuous f →
      (∀ x, Complex.exp (f x) = h i (s x)) →
      c = f (_root_.stdSimplex.vertex 1) - f (_root_.stdSimplex.vertex 0) by
    choose a e using go
    exact ⟨a,e⟩
  intro s i
  by_cases ex : ∃ g : BarySimplex 1 → ℂ, Continuous g ∧ ∀ x, Complex.exp (g x) = h i (s x)
  · obtain ⟨g,hg,eg⟩ := ex
    refine ⟨g (_root_.stdSimplex.vertex 1) - g (_root_.stdSimplex.vertex 0),?_⟩
    intro f hf ef
    exact same_increment hg hf (fun x => (eg x).trans (ef x).symm) _ _
  · exact ⟨0,fun f hf ef => (ex ⟨f,hf,ef⟩).elim⟩

end

section

variable {M I : Type} [TopologicalSpace M]

lemma vertex_on_face {j : ℕ} (s : Simplex (j+1) M) (i : Fin (j+2)) (b : Fin (j+1)) :
    simplexFace s i (_root_.stdSimplex.vertex b) = s (_root_.stdSimplex.vertex (i.succAbove b)) := by
  change s (_root_.stdSimplex.map i.succAbove (_root_.stdSimplex.vertex b)) = _
  rw [_root_.stdSimplex.map_vertex]

/-- The only logarithms of the frame are on entire parameter simplices.
Subtract the change of the first chart's log along an edge, evaluating
the transition log at the final vertex. -/
lemma edge_primitive (V : I → Set M) (l : M → I) (h : I → M → ℂ)
    (f : I → I → M → ℂ) (d : I → I → I → ℤ)
    (ch : ∀ i, ContinuousOn (h i) (V i)) (nz : ∀ i, ∀ x ∈ V i, h i x ≠ 0)
    (cf : ∀ i j, ContinuousOn (f i j) (V i ∩ V j))
    (eh : ∀ i j, ∀ x ∈ V i ∩ V j, h i x =
      Complex.exp (f i j x * (2*Real.pi*Complex.I)) * h j x)
    (dd : ∀ i j k, ∀ x ∈ V i ∩ V j ∩ V k,
      f j k x - f i k x + f i j x = (d i j k : ℂ)) :
    ∃ B : Simplex 1 M → ℂ, ∀ s : Simplex 2 M,
      (∀ x a, s x ∈ V (l (s (_root_.stdSimplex.vertex a)))) →
      B (simplexFace s 0) - B (simplexFace s 1) + B (simplexFace s 2) =
        (d (l (s (_root_.stdSimplex.vertex 0))) (l (s (_root_.stdSimplex.vertex 1)))
          (l (s (_root_.stdSimplex.vertex 2))) : ℂ) := by
  obtain ⟨a,ea⟩ := change_along h
  let τ : ℂ := 2*Real.pi*Complex.I
  have nτ : τ ≠ 0 := by
    unfold τ
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  let B := fun r : Simplex 1 M =>
    f (l (r (_root_.stdSimplex.vertex 0))) (l (r (_root_.stdSimplex.vertex 1)))
      (r (_root_.stdSimplex.vertex 1)) - a r (l (r (_root_.stdSimplex.vertex 0))) / τ
  refine ⟨B,?_⟩
  intro s mem
  let v := fun b : Fin 3 => _root_.stdSimplex.vertex (S := ℝ) b
  let i := l (s (v 0))
  let j := l (s (v 1))
  let k := l (s (v 2))
  obtain ⟨P,cP,hP⟩ := lift_exp (h i ∘ s)
    ((ch i).comp_continuous s.continuous (fun x => mem x 0)) (fun x => nz i _ (mem x 0))
  let Q := fun x => P x - f i j (s x) * τ
  have cQ : Continuous Q :=
    cP.sub (((cf i j).comp_continuous s.continuous
      (fun x => ⟨mem x 0,mem x 1⟩)).mul continuous_const)
  have hQ (x) : Complex.exp (Q x) = h j (s x) := by
    unfold Q
    rw [Complex.exp_sub,hP,Function.comp_apply,
      eh i j _ ⟨mem x 0,mem x 1⟩,mul_comm]
    exact mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)
  have edge (m : Fin 3) (u : I) (A : BarySimplex 2 → ℂ)
      (cA : Continuous A) (eq : ∀ x, Complex.exp (A x) = h u (s x)) :
      a (simplexFace s m) u = A (v (m.succAbove 1)) - A (v (m.succAbove 0)) := by
    have e := ea (simplexFace s m) u (A ∘ _root_.stdSimplex.map m.succAbove)
      (cA.comp (_root_.stdSimplex.continuous_map _)) (fun x => eq _)
    simpa only [Function.comp_apply,_root_.stdSimplex.map_vertex] using e
  dsimp only [B]
  simp only [vertex_on_face]
  change (f j k (s (v 2)) - a (simplexFace s 0) j / τ) -
    (f i k (s (v 2)) - a (simplexFace s 1) i / τ) +
    (f i j (s (v 1)) - a (simplexFace s 2) i / τ) = (d i j k : ℂ)
  rw [edge 0 j Q cQ hQ,edge 1 i P cP hP,edge 2 i P cP hP,
    ← dd i j k _ ⟨⟨mem (v 2) 0,mem (v 2) 1⟩,mem (v 2) 2⟩]
  change (f j k (s (v 2)) - (Q (v 2)-Q (v 1)) / τ) -
    (f i k (s (v 2)) - (P (v 2)-P (v 0)) / τ) +
    (f i j (s (v 1)) - (P (v 1)-P (v 0)) / τ) = _
  dsimp only [Q]
  field_simp
  ring

end

section

variable {E G : Type} [TopologicalSpace E] [TopologicalSpace G] {p t j k n d m : ℕ}

theorem atom_decomp (c : Chain j E) :
    ∑ σ ∈ c.support, c σ • (Finsupp.single σ (1 : ℚ)) = c := by
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using
    (show ∑ σ ∈ c.support, Finsupp.single σ (c σ) = c from Finsupp.sum_single c)

theorem on_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L M : Chain j E →ₗ[ℚ] V) (c : Chain j E)
    (h : ∀ σ, c σ ≠ 0 → L (Finsupp.single σ 1) = M (Finsupp.single σ 1)) : L c = M c := by
  rw [← atom_decomp c,map_sum,map_sum]
  exact Finset.sum_congr rfl fun σ hs ↦ by
    rw [map_smul,map_smul,h σ (Finsupp.mem_support_iff.mp hs)]

theorem map_ext {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L M : Chain j E →ₗ[ℚ] V} (h : ∀ σ, L (Finsupp.single σ 1) = M (Finsupp.single σ 1)) : L = M :=
  LinearMap.ext fun c ↦ on_eq _ _ c fun σ _ ↦ h σ

theorem boundary_atom (σ : Simplex (j+1) E) :
    boundary j (Finsupp.single σ 1) = ∑ i : Fin (j+2), ((-1:ℚ)^i.val) • (Finsupp.single (simplexFace σ i) (1 : ℚ)) := by
  simp only [boundary,Finsupp.linearCombination_single,one_smul,
    Finsupp.smul_single, smul_eq_mul, mul_one]

theorem face_pair (σ : Simplex (j+2) E) (i : Fin (j+3)) (k : Fin (j+2)) :
    simplexFace (simplexFace σ (i.succAbove k)) (k.predAbove i) =
    simplexFace (simplexFace σ i) k := by
  apply ContinuousMap.ext
  intro x
  change σ (_root_.stdSimplex.map _ (_root_.stdSimplex.map _ x)) =
    σ (_root_.stdSimplex.map _ (_root_.stdSimplex.map _ x))
  rw [_root_.stdSimplex.map_comp_apply,_root_.stdSimplex.map_comp_apply]
  congr 2
  exact funext (Fin.succAbove_succAbove_succAbove_predAbove i k)

theorem sign_pair (i : Fin (j+3)) (k : Fin (j+2)) :
    (-1:ℚ) ^ (i.succAbove k).val * (-1:ℚ) ^ (k.predAbove i).val =
      - ((-1:ℚ) ^ i.val * (-1:ℚ) ^ k.val) := by
  rw [← pow_add, ← pow_add]
  rcases lt_or_ge k.castSucc i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]
    have he : k.castSucc.val + (i.pred (by intro e; rw [e] at h; exact (Fin.not_lt_zero _) h)).val + 1 = i.val + k.val := by
      simp only [Fin.val_castSucc,Fin.val_pred]; omega
    rw [← he,pow_succ]; ring
  · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_le_castSucc _ _ h]
    have he : k.succ.val + (i.castPred (by intro e; rw [e] at h; exact (not_lt.mpr h) (Fin.castSucc_lt_last k))).val = i.val + k.val + 1 := by
      simp only [Fin.val_succ,Fin.coe_castPred]; omega
    rw [he,pow_succ]; ring

theorem boundary_boundary (c : Chain (j+2) E) :
    boundary j (boundary (j+1) c) = 0 := by
  suffices h : (boundary (E:=E) j).comp (boundary (j+1)) = 0 from
    DFunLike.congr_fun h c
  apply map_ext
  intro σ
  simp only [LinearMap.comp_apply, boundary_atom, map_sum, map_smul, Finset.smul_sum,
    smul_smul, LinearMap.zero_apply]
  let f := fun p : Fin (j+3) × Fin (j+2) =>
    ((-1:ℚ)^p.1.val * (-1:ℚ)^p.2.val) • (Finsupp.single (simplexFace (simplexFace σ p.1) p.2) (1 : ℚ))
  suffices h : ∑ p, f p = 0 by rw [Fintype.sum_prod_type] at h; exact h
  apply Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1))
  · rintro ⟨i,k⟩ _
    simp only [f,face_pair,sign_pair,neg_smul, add_neg_cancel]
  · rintro ⟨i,k⟩ _ _ he
    exact Fin.succAbove_ne i k (congrArg Prod.fst he)
  · rintro ⟨i,k⟩ _
    simp only [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]
  · intro p _; exact Finset.mem_univ _


lemma split_faces {M : Type} [AddCommMonoid M] (d : t + p = j)
    (f : Fin (j+2) → M) :
    ∑ i, f i =
      (∑ i : Fin (p+1), f ⟨i.val, by omega⟩) +
      (∑ i : Fin (t+1), f ⟨p+i.val+1, by omega⟩) := by
  let e : Fin (p+1) ⊕ Fin (t+1) → Fin (j+2) :=
    Sum.elim (fun i => ⟨i.val, by omega⟩) (fun i => ⟨p+i.val+1, by omega⟩)
  have he : Function.Bijective e := by
    constructor
    · rintro (i|i) (a|a) h <;>
        simp only [e, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h <;>
        (try simp only [Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff]) <;> omega
    · intro i
      by_cases h : i.val ≤ p
      · exact ⟨.inl ⟨i.val, by omega⟩, rfl⟩
      · refine ⟨.inr ⟨i.val-p-1, by omega⟩, Fin.ext ?_⟩
        simp only [e,Sum.elim_inr]
        omega
  rw [← Equiv.sum_comp (Equiv.ofBijective e he) f, Fintype.sum_sum_type]
  rfl

section Cap

variable {fr : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex p V}
  {bk : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex t V}
  {C₀ : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → (Chain p V →ₗ[ℚ] ℚ) → Chain j V →ₗ[ℚ] Chain t V}

/-- The two blocks of faces and the common face at the cut. -/
lemma cut_faces
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (d : t+p=j) (s : Simplex (j+1) E) :
    (∀ i : Fin (p+1),
      fr p t d (simplexFace s ⟨i.val, by omega⟩) =
        simplexFace (fr (p+1) t (by omega) s) i.castSucc ∧
      bk p t d (simplexFace s ⟨i.val, by omega⟩) = bk (p+1) t (by omega) s) ∧
    (∀ i : Fin (t+1),
      fr p t d (simplexFace s ⟨p+i.val+1, by omega⟩) = fr p (t+1) (by omega) s ∧
      bk p t d (simplexFace s ⟨p+i.val+1, by omega⟩) =
        simplexFace (bk p (t+1) (by omega) s) i.succ) ∧
    simplexFace (fr (p+1) t (by omega) s) (Fin.last (p+1)) = fr p (t+1) (by omega) s ∧
    simplexFace (bk p (t+1) (by omega) s) 0 = bk (p+1) t (by omega) s := by
  refine ⟨fun i => ⟨?_,?_⟩,fun i => ⟨?_,?_⟩,?_,?_⟩
  all_goals
    apply ContinuousMap.ext
    intro x
    simp only [hf,hb,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      _root_.stdSimplex.map_comp_apply]
    congr 2
    funext a
    apply Fin.ext
    simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
      Fin.val_succ, Fin.val_last, Fin.val_zero, apply_ite Fin.val] <;>
    split_ifs <;> omega

/-- Alexander–Whitney on the exact singular chains of the statement. -/
lemma cap_boundary
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (d : t+p=j) (α : Chain p E →ₗ[ℚ] ℚ) (c : Chain (j+1) E) :
    C₀ p t d α (boundary j c) =
      C₀ (p+1) t (by omega) (α.comp (boundary p)) c +
        (-1:ℚ)^p • boundary t (C₀ p (t+1) (by omega) α c) := by
  suffices he : (C₀ p t d α).comp (boundary j) =
      C₀ (p+1) t (by omega) (α.comp (boundary p)) +
        (-1:ℚ)^p • (boundary t).comp (C₀ p (t+1) (by omega) α) from
    DFunLike.congr_fun he c
  apply map_ext
  intro s
  obtain ⟨hl,hr,hf',hb'⟩ := cut_faces hf hb d s
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,boundary_atom,
    map_sum,map_smul,hc,Finset.sum_smul,Finset.smul_sum]
  rw [split_faces d,Fin.sum_univ_castSucc (n := p+1), Fin.sum_univ_succ (n := t+1)]
  simp only [hf',hb',Fin.val_last,Fin.val_zero,Fin.val_castSucc,Fin.val_succ,
    pow_zero,one_smul,pow_succ, mul_neg_one, neg_smul, smul_eq_mul,← smul_smul]
  rw [add_assoc,neg_add_cancel_left]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [(hl i).1,(hl i).2]
  · apply Finset.sum_congr rfl
    intro i _
    rw [(hr i).1,(hr i).2, pow_add, mul_smul,smul_neg,smul_neg]
    congr 2
    exact smul_comm _ _ _

lemma single_in {A : Set E} (s : Simplex j E) (h : ∀ x, s x ∈ A) :
    ChainIn A (Finsupp.single s 1) := by
  intro r hr
  by_cases he : r = s
  · exact he.symm ▸ h
  · simp [Ne.symm he] at hr

lemma linear_in {A : Set G} (L : Chain j E →ₗ[ℚ] Chain t G) (c : Chain j E)
    (h : ∀ s, c s ≠ 0 → ChainIn A (L (Finsupp.single s 1))) :
    ChainIn A (L c) := by
  rw [← atom_decomp c,map_sum]
  intro r hr x
  by_contra hx
  apply hr
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro s hs
  rw [map_smul,Finsupp.smul_apply]
  have he : (L (Finsupp.single s 1)) r = 0 := by
    by_contra hn
    exact hx (h s (Finsupp.mem_support_iff.mp hs) r hn x)
  rw [he,smul_zero]

lemma cap_in
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (d : t+p=j) (α : Chain p E →ₗ[ℚ] ℚ)
    {A : Set E} {c : Chain j E} (hs : ChainIn A c) :
    ChainIn A (C₀ p t d α c) := by
  apply linear_in
  intro s h r hr
  rw [hc,Finsupp.smul_apply] at hr
  apply single_in (bk p t d s) _ r (right_ne_zero_of_smul hr)
  rw [hb]
  exact fun x => hs s h _


lemma cap_coboundary
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (β : Chain 1 E →ₗ[ℚ] ℚ) {c : Chain (t+2) E} (z : IsCycle c) :
    boundary t (C₀ 1 (t+1) rfl β c) =
      C₀ 2 t rfl (β.comp (boundary 1)) c := by
  have e := cap_boundary hf hb hc (show t+1=t+1 from rfl) β c
  change boundary (t+1) c = 0 at z
  rw [z,map_zero,pow_one,neg_one_smul,← sub_eq_add_neg] at e
  exact (sub_eq_zero.mp e.symm).symm

end Cap

end

section

variable {M I : Type} [TopologicalSpace M]

omit [TopologicalSpace M] in
lemma on_four (V : I → Set M) (f : I → I → M → ℂ) (d : I → I → I → ℤ)
    (df : ∀ i j k, ∀ x ∈ V i ∩ V j ∩ V k,
      f j k x - f i k x + f i j x = (d i j k : ℂ))
    (i j k m : I) (x : M) (a : x ∈ V i) (b : x ∈ V j) (c : x ∈ V k) (e : x ∈ V m) :
    (d j k m : ℚ) - d i k m + d i j m - d i j k = 0 := by
  have v : (d j k m : ℂ) - d i k m + d i j m - d i j k = 0 := by
    rw [← df j k m x ⟨⟨b,c⟩,e⟩,← df i k m x ⟨⟨a,c⟩,e⟩,
      ← df i j m x ⟨⟨a,b⟩,e⟩,← df i j k x ⟨⟨a,b⟩,c⟩]
    ring
  exact_mod_cast (show d j k m - d i k m + d i j m - d i j k = 0 by exact_mod_cast v)

lemma three_faces (s : Simplex 2 M) (β : Chain 1 M →ₗ[ℚ] ℚ) :
    β (boundary 1 (Finsupp.single s 1)) =
      β (Finsupp.single (simplexFace s 0) 1) - β (Finsupp.single (simplexFace s 1) 1) +
      β (Finsupp.single (simplexFace s 2) 1) := by
  rw [boundary_atom,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  simp [sub_eq_add_neg,add_assoc]

lemma four_faces (s : Simplex 3 M) (α : Chain 2 M →ₗ[ℚ] ℚ) :
    α (boundary 2 (Finsupp.single s 1)) =
      α (Finsupp.single (simplexFace s 0) 1) - α (Finsupp.single (simplexFace s 1) 1) +
      α (Finsupp.single (simplexFace s 2) 1) - α (Finsupp.single (simplexFace s 3) 1) := by
  rw [boundary_atom,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  simp [sub_eq_add_neg,add_assoc]
  rw [show (-1:ℚ)^3 = -1 by norm_num,Finsupp.single_neg,map_neg]

lemma make_cochains (V W : I → Set M) (l : M → I) (f : I → I → M → ℂ)
    (d : I → I → I → ℤ)
    (df : ∀ i j k, ∀ x ∈ V i ∩ V j ∩ V k,
      f j k x - f i k x + f i j x = (d i j k : ℂ))
    (B : Simplex 1 M → ℂ) (eB : ∀ s : Simplex 2 M,
      (∀ x a, s x ∈ W (l (s (_root_.stdSimplex.vertex a)))) →
      B (simplexFace s 0) - B (simplexFace s 1) + B (simplexFace s 2) =
        (d (l (s (_root_.stdSimplex.vertex 0))) (l (s (_root_.stdSimplex.vertex 1)))
          (l (s (_root_.stdSimplex.vertex 2))) : ℂ)) :
    ∃ (α : Chain 2 M →ₗ[ℚ] ℚ) (β : Chain 1 M →ₗ[ℚ] ℚ),
    (∀ s, α (Finsupp.single s 1) = (d (l (s (_root_.stdSimplex.vertex 0)))
      (l (s (_root_.stdSimplex.vertex 1))) (l (s (_root_.stdSimplex.vertex 2))) : ℚ)) ∧
    (∀ s : Simplex 3 M, (∀ x a, s x ∈ V (l (s (_root_.stdSimplex.vertex a)))) →
       α (boundary 2 (Finsupp.single s 1)) = 0) ∧
    ∀ s : Simplex 2 M, (∀ x a, s x ∈ W (l (s (_root_.stdSimplex.vertex a)))) →
      α (Finsupp.single s 1) = β (boundary 1 (Finsupp.single s 1)) := by
  obtain ⟨p,hp⟩ := OMA.R_wp_hodge_conjecture_R2_H1_R2.rational_retraction
  have pi (z : ℤ) : p (z : ℂ) = (z : ℚ) := by
    simpa [hp] using OMA.R_wp_hodge_conjecture_R2_H1_R2.retract_mul p (z : ℚ) 1
  let α : Chain 2 M →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ fun s =>
    (d (l (s (_root_.stdSimplex.vertex 0))) (l (s (_root_.stdSimplex.vertex 1)))
      (l (s (_root_.stdSimplex.vertex 2))) : ℚ)
  let β : Chain 1 M →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ (p ∘ B)
  have ha (s : Simplex 2 M) : α (Finsupp.single s 1) =
      (d (l (s (_root_.stdSimplex.vertex 0))) (l (s (_root_.stdSimplex.vertex 1)))
        (l (s (_root_.stdSimplex.vertex 2))) : ℚ) := by
    simp only [α,Finsupp.linearCombination_single,one_smul]
  refine ⟨α,β,ha,?_,?_⟩
  · intro s hm
    rw [four_faces,ha,ha,ha,ha]
    simp only [vertex_on_face]
    let x := _root_.stdSimplex.vertex (0 : Fin 4) (S := ℝ)
    exact on_four V f d df _ _ _ _ (s x) (hm x 0) (hm x 1) (hm x 2) (hm x 3)
  · intro s hm
    have e := congrArg p (eB s hm)
    rw [map_add,map_sub,pi] at e
    rw [ha,three_faces]
    simpa only [β,Finsupp.linearCombination_single,one_smul,Function.comp_apply] using e.symm

end

section

variable {E G : Type} [TopologicalSpace E] [TopologicalSpace G] {p t j k n d m : ℕ}

variable {fr : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex p V}
  {bk : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex t V}
  {C₀ : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → (Chain p V →ₗ[ℚ] ℚ) → Chain j V →ₗ[ℚ] Chain t V}


lemma cap_closed_carried
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    {a : Chain j E} {b : Chain (t+3) E} (α : Chain 2 E →ₗ[ℚ] ℚ)
    (car : ∀ s, b s ≠ 0 → ∃ r, a r ≠ 0 ∧ range s ⊆ range r)
    (closed : ∀ s : Simplex 3 E, (∃ r, a r ≠ 0 ∧ range s ⊆ range r) →
      α (boundary 2 (Finsupp.single s 1)) = 0) :
    boundary t (C₀ 2 (t+1) rfl α b) = C₀ 2 t rfl α (boundary (t+2) b) := by
  have zero : C₀ 3 t rfl (α.comp (boundary 2)) b = 0 := by
    rw [← atom_decomp b,map_sum]
    apply Finset.sum_eq_zero
    intro s hs
    rw [map_smul,hc,LinearMap.comp_apply,closed _ ?_,zero_smul,smul_zero]
    obtain ⟨r,hr,sub⟩ := car s (Finsupp.mem_support_iff.mp hs)
    refine ⟨r,hr,Subset.trans ?_ sub⟩
    rw [hf]
    rintro _ ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  have e := cap_boundary hf hb hc (show t+2=t+2 from rfl) α b
  rw [zero,zero_add] at e
  simpa using e.symm

lemma cap_cycle_carried
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    {a : Chain j E} {u : Chain (t+2) E} (α : Chain 2 E →ₗ[ℚ] ℚ)
    (car : ∀ s, u s ≠ 0 → ∃ r, a r ≠ 0 ∧ range s ⊆ range r)
    (closed : ∀ s : Simplex 3 E, (∃ r, a r ≠ 0 ∧ range s ⊆ range r) →
      α (boundary 2 (Finsupp.single s 1)) = 0)
    (z : IsCycle u) :
    IsCycle (C₀ 2 t rfl α u) := by
  cases t with
  | zero => trivial
  | succ t =>
    change boundary (t+2) u = 0 at z
    change boundary t _ = 0
    rw [cap_closed_carried hf hb hc α car closed,z,map_zero]

lemma cap_adjust
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    {u : Chain (t+2) E} (z : IsCycle u)
    (α : Chain 2 E →ₗ[ℚ] ℚ) (β : Chain 1 E →ₗ[ℚ] ℚ) :
    C₀ 2 t rfl (α-β.comp (boundary 1)) u =
      C₀ 2 t rfl α u - boundary t (C₀ 1 (t+1) rfl β u) := by
  rw [cap_coboundary hf hb hc β z]
  change _ = (C₀ 2 t rfl α - C₀ 2 t rfl (β.comp (boundary 1))) u
  apply on_eq
  intro s _
  rw [LinearMap.sub_apply,hc,hc,hc,LinearMap.sub_apply,sub_smul]

lemma cap_residue
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (P : C(E,G)) (T : Set G)
    {a u : Chain (t+2) E} (car : ∀ s, u s ≠ 0 → ∃ r, a r ≠ 0 ∧ range s ⊆ range r)
    (γ : Chain 2 E →ₗ[ℚ] ℚ)
    (off : ∀ s : Simplex 2 E, (∃ r, a r ≠ 0 ∧ range s ⊆ range r) →
      (∀ x, P (s x) ∉ T) → γ (Finsupp.single s 1) = 0) :
    ChainIn (P ⁻¹' {x | ∃ s, u s ≠ 0 ∧ (∃ v, P (s v) ∈ T) ∧ ∃ y, P (s y) = x})
      (C₀ 2 t rfl γ u) := by
  apply linear_in
  intro s hs r hr
  rw [hc,Finsupp.smul_apply] at hr
  have meet : ∃ y, P (s y) ∈ T := by
    by_contra! none
    apply hr
    rw [off _ ?_ ?_,zero_smul]
    · obtain ⟨v,hv,sub⟩ := car s hs
      refine ⟨v,hv,Subset.trans ?_ sub⟩
      rw [hf]
      rintro _ ⟨x,rfl⟩
      exact ⟨_,rfl⟩
    · rw [hf]
      exact fun x => none _
  apply single_in (bk 2 t rfl s) _ r (right_ne_zero_of_smul hr)
  intro y
  refine ⟨s,hs,meet,?_⟩
  rw [hb]
  exact ⟨_,rfl⟩

end

section

variable {E G : Type} [TopologicalSpace E] [TopologicalSpace G] {p t j k n d m : ℕ}

variable {fr : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex p V}
  {bk : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex t V}
  {C₀ : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → (Chain p V →ₗ[ℚ] ℚ) → Chain j V →ₗ[ℚ] Chain t V}


lemma push_location (P : C(E,G)) {X : Set G} {w : Chain j E}
    (hw : ChainIn (P ⁻¹' X) w) :
    ChainIn X (Finsupp.mapDomain (fun s : Simplex j E => P.comp s) w) := by
  classical
  intro s hs t
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hs))
  exact hw u (Finsupp.mem_support_iff.mp hu) t

lemma carry_from_old {X : Set E} {a : Chain j E} {u : Chain k E}
    (ha : ChainIn X a) (car : ∀ s, u s ≠ 0 → ∃ r, a r ≠ 0 ∧ range s ⊆ range r) :
    ChainIn X u := by
  intro s hs x
  obtain ⟨r,hr,sub⟩ := car s hs
  obtain ⟨y,e⟩ := sub ⟨x,rfl⟩
  exact e ▸ ha r hr y

lemma wide_push (L : Chain j G →ₗ[ℚ] ℚ) (X : Set G)
    (closed : ∀ e, ChainIn X e → L (boundary j e) = 0)
    (P : C(E,G)) {b : Chain (j+1) E} (hb : ChainIn (P ⁻¹' X) b) :
    L (Finsupp.mapDomain (fun s : Simplex j E => P.comp s) (boundary j b)) = 0 := by
  have e := closed _ (push_location P hb)
  rw [mapped_boundary (fun _ s => P.comp s) (fun _ _ _ => rfl) b] at e
  exact e

lemma supported_cap (small : H3)
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    {X T : Set (HSpace n)} (hX : SmoothProj n d X) (sub : T ⊆ X) (alg : ProjAlg n T)
    (P : C(E,HSpace n)) {a : Chain (t+2) E} (ha : ChainIn (P ⁻¹' X) a) (za : IsCycle a)
    (α : Chain 2 E →ₗ[ℚ] ℚ) (β : Chain 1 E →ₗ[ℚ] ℚ)
    (closed : ∀ s : Simplex 3 E, (∃ r, a r ≠ 0 ∧ range s ⊆ range r) →
      α (boundary 2 (Finsupp.single s 1)) = 0)
    (off : ∀ s : Simplex 2 E, (∃ r, a r ≠ 0 ∧ range s ⊆ range r) →
      (∀ x, P (s x) ∉ T) → α (Finsupp.single s 1) = β (boundary 1 (Finsupp.single s 1))) :
    ∃ w : Chain t (HSpace n), ChainIn T w ∧ IsCycle w ∧
      ∀ L : Chain t (HSpace n) →ₗ[ℚ] ℚ, (∀ e, ChainIn X e → L (boundary t e) = 0) →
        L (Finsupp.mapDomain (fun s : Simplex t E => P.comp s) (C₀ 2 t rfl α a)) = L w := by
  obtain ⟨u,b,zu,eb,cu,cb,move⟩ := small n d X hX T sub alg E _ P _ a ha za
  let γ := α - β.comp (boundary 1)
  have cg (s : Simplex 3 E) (hs : ∃ r, a r ≠ 0 ∧ range s ⊆ range r) :
      γ (boundary 2 (Finsupp.single s 1)) = 0 := by
    rw [show γ = α - β.comp (boundary 1) from rfl,LinearMap.sub_apply,
      LinearMap.comp_apply,boundary_boundary,map_zero,sub_zero,closed s hs]
  have vg := cap_cycle_carried hf hb hc γ cu cg zu
  have loc := cap_residue hf hb hc P T cu γ (fun s hs ne =>
    sub_eq_zero.mpr (off s hs ne))
  obtain ⟨w,hw,zw,e,he,be⟩ := move t _ (push_location P loc)
    (mapped_cycle (fun _ s => P.comp s) (fun _ _ _ => rfl) vg)
  refine ⟨w,hw,zw,?_⟩
  intro L hL
  have one := wide_push L X hL P (cap_in hb hc (show t+1+2=t+3 from rfl) α
    (carry_from_old ha cb))
  have two := wide_push L X hL P (cap_in hb hc (show t+1+1=t+2 from rfl) β
    (carry_from_old ha cu))
  have three := hL e he
  rw [cap_closed_carried hf hb hc α cb closed,eb,map_sub,Finsupp.mapDomain_sub,map_sub] at one
  rw [be,map_sub,cap_adjust hf hb hc zu α β,Finsupp.mapDomain_sub,map_sub,two,
    sub_zero] at three
  exact (sub_eq_zero.mp one).trans (sub_eq_zero.mp three)

end

section

variable {E G : Type} [TopologicalSpace E] [TopologicalSpace G] {p t j k n d m : ℕ}

variable {fr : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex p V}
  {bk : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex t V}
  {C₀ : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → (Chain p V →ₗ[ℚ] ℚ) → Chain j V →ₗ[ℚ] Chain t V}


variable {I : Type}

lemma read_pairing
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (P : C(E,G)) (l : G → I) (b : E → I) (D : I → I → I → ℤ)
    (lift : Simplex (t+2) G → Simplex (t+2) E) (pv : ∀ s, P.comp (lift s) = s)
    (vl : ∀ (s : Simplex (t+2) G) i,
      b (lift s (_root_.stdSimplex.vertex i)) = l (s (_root_.stdSimplex.vertex i)))
    (α : Chain 2 E →ₗ[ℚ] ℚ)
    (val : ∀ s, α (Finsupp.single s 1) = (D (b (s (_root_.stdSimplex.vertex 0)))
      (b (s (_root_.stdSimplex.vertex 1))) (b (s (_root_.stdSimplex.vertex 2))) : ℚ))
    (a : Chain (t+2) G) (L : Chain t G →ₗ[ℚ] ℚ) :
    let face : C(BarySimplex t, BarySimplex (t+2)) :=
      ⟨_root_.stdSimplex.map (fun i : Fin (t+1) => (⟨2+i.val, by omega⟩ : Fin (t+3))),
        _root_.stdSimplex.continuous_map _⟩
    let v := fun (s : Simplex (t+2) G) (i : Fin (t+3)) => l (s (_root_.stdSimplex.vertex i))
    ∑ s ∈ a.support, ((a s * L (Finsupp.single (s.comp face) 1) : ℚ) : ℂ) *
      (D (v s 0) (v s 1) (v s 2) : ℂ) =
    (L (Finsupp.mapDomain (fun r : Simplex t E => P.comp r)
      (C₀ 2 t rfl α (Finsupp.mapDomain lift a))) : ℂ) := by
  intro face v
  have da : Finsupp.mapDomain lift a =
      ∑ s ∈ a.support, a s • (Finsupp.single (lift s) 1 : Chain (t+2) E) := by
    calc
      _ = Finsupp.mapDomain lift (∑ s ∈ a.support, a s • (Finsupp.single s 1 : Chain (t+2) G)) :=
        congrArg (Finsupp.mapDomain lift) (atom_decomp a).symm
      _ = _ := by simp only [Finsupp.mapDomain_finsetSum,Finsupp.mapDomain_smul,
        Finsupp.mapDomain_single]
  rw [da,map_sum,Finsupp.mapDomain_finsetSum,map_sum,Rat.cast_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e : P.comp (bk 2 t rfl (lift s)) = s.comp face := by
    rw [hb,← ContinuousMap.comp_assoc,pv]
  have read : α (Finsupp.single (fr 2 t rfl (lift s)) 1) =
      (D (v s 0) (v s 1) (v s 2) : ℚ) := by
    rw [val,hf]
    simp only [ContinuousMap.comp_apply,ContinuousMap.coe_mk,_root_.stdSimplex.map_vertex,vl]
    rfl
  rw [map_smul,hc,read,Finsupp.mapDomain_smul,Finsupp.mapDomain_smul,
    Finsupp.mapDomain_single,e,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  push_cast
  ring

end

section

variable {E M I : Type} [TopologicalSpace E] [TopologicalSpace M] {t : ℕ}

/-- Each point of any carried simplex projects into every member
attached to its vertices. No vertex incidence is required of a new
simplex besides inclusion in an old range. -/
lemma keeps_marks (P : C(M,E)) (X : Set E) (U : I → Set E)
    (l : E → I) (b : M → I)
    (lift : Simplex t E → Simplex t M) (pv : ∀ s, P.comp (lift s) = s)
    (vl : ∀ (s : Simplex t E) x, ∃ i,
      b (lift s x) = l (s (_root_.stdSimplex.vertex i)))
    {z : Chain t E} (hz : ChainIn X z)
    (hit : ∀ s, z s ≠ 0 → ∀ x i, s x ∈ U (l (s (_root_.stdSimplex.vertex i)))) :
    ChainIn (P ⁻¹' X) (Finsupp.mapDomain lift z) ∧
    ∀ j (s : Simplex j M), (∃ v, Finsupp.mapDomain lift z v ≠ 0 ∧ range s ⊆ range v) →
      ∀ x i, P (s x) ∈ X ∩ U (b (s (_root_.stdSimplex.vertex i))) := by
  classical
  have m (v) (hv : Finsupp.mapDomain lift z v ≠ 0) (x y) : P (v x) ∈ X ∩ U (b (v y)) := by
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp
      (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hv))
    obtain ⟨i,e⟩ := vl s y
    have h := Finsupp.mem_support_iff.mp hs
    change (P.comp (lift s)) x ∈ X ∩ U (b (lift s y))
    rw [pv,e]
    exact ⟨hz s h x,hit s h x i⟩
  refine ⟨fun v hv x => (m v hv x x).1,?_⟩
  rintro j s ⟨v,hv,sub⟩ x i
  obtain ⟨a,ea⟩ := sub ⟨x,rfl⟩
  obtain ⟨c,ec⟩ := sub ⟨_root_.stdSimplex.vertex i,rfl⟩
  rw [← ea,← ec]
  exact m v hv a c

lemma pull_frame (P : C(M,E)) (X T : Set E) (U : I → Set E) (b : M → I)
    (h : I → E → ℂ) (f : I → I → E → ℂ) (d : I → I → I → ℤ)
    (ch : ∀ i, ContinuousOn (h i) ((X \ T) ∩ U i))
    (nz : ∀ i, ∀ x ∈ (X \ T) ∩ U i, h i x ≠ 0)
    (cf : ∀ i j, ContinuousOn (f i j) (X ∩ U i ∩ U j))
    (eh : ∀ i j, ∀ x ∈ (X \ T) ∩ U i ∩ U j,
      h i x = Complex.exp (f i j x * (2*Real.pi*Complex.I)) * h j x)
    (df : ∀ i j k, ∀ x ∈ X ∩ U i ∩ U j ∩ U k,
      f j k x - f i k x + f i j x = (d i j k : ℂ))
    {a : Chain t M}
    (hit : ∀ j (s : Simplex j M), (∃ v, a v ≠ 0 ∧ range s ⊆ range v) →
      ∀ x i, P (s x) ∈ X ∩ U (b (s (_root_.stdSimplex.vertex i)))) :
    ∃ (α : Chain 2 M →ₗ[ℚ] ℚ) (β : Chain 1 M →ₗ[ℚ] ℚ),
    (∀ s, α (Finsupp.single s 1) = (d (b (s (_root_.stdSimplex.vertex 0)))
      (b (s (_root_.stdSimplex.vertex 1))) (b (s (_root_.stdSimplex.vertex 2))) : ℚ)) ∧
    (∀ s : Simplex 3 M, (∃ r, a r ≠ 0 ∧ range s ⊆ range r) →
      α (boundary 2 (Finsupp.single s 1)) = 0) ∧
    ∀ s : Simplex 2 M, (∃ r, a r ≠ 0 ∧ range s ⊆ range r) →
      (∀ x, P (s x) ∉ T) → α (Finsupp.single s 1) = β (boundary 1 (Finsupp.single s 1)) := by
  let V := fun i => P ⁻¹' (X ∩ U i)
  let W := fun i => P ⁻¹' ((X \ T) ∩ U i)
  let F := fun i j => f i j ∘ P
  have df' : ∀ i j k, ∀ x ∈ V i ∩ V j ∩ V k,
      F j k x - F i k x + F i j x = (d i j k : ℂ) :=
    fun i j k x hx => df i j k _ ⟨⟨hx.1.1,hx.1.2.2⟩,hx.2.2⟩
  obtain ⟨B,eB⟩ := edge_primitive W b (fun i => h i ∘ P) F d
    (fun i => (ch i).comp P.continuous.continuousOn fun _ hx => hx)
    (fun i _ hx => nz i _ hx)
    (fun i j => (cf i j).comp P.continuous.continuousOn
      fun _ hx => ⟨⟨hx.1.1.1,hx.1.2⟩,hx.2.2⟩)
    (fun i j x hx => eh i j _ ⟨hx.1,hx.2.2⟩)
    (fun i j k x hx => df' i j k x
      ⟨⟨⟨hx.1.1.1.1,hx.1.1.2⟩,⟨hx.1.2.1.1,hx.1.2.2⟩⟩,⟨hx.2.1.1,hx.2.2⟩⟩)
  obtain ⟨α,β,val,cl,ex⟩ := make_cochains V W b F d df' B eB
  refine ⟨α,β,val,fun s hs => cl s (hit _ s hs),?_⟩
  intro s hs off
  exact ex s fun x i => ⟨⟨(hit _ s hs x i).1,off x⟩,(hit _ s hs x i).2⟩

end

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R2_H1_R2.H4 := by
  classical
  intro frames dim move
  let fr : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex p V :=
    fun {V} [_] p t {j} d s => s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩
  let bk : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex t V :=
    fun {V} [_] p t {j} d s => s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩
  let C₀ : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → (Chain p V →ₗ[ℚ] ℚ) → Chain j V →ₗ[ℚ] Chain t V :=
    fun {V} [_] p t {j} d α => Finsupp.linearCombination ℚ fun s =>
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ)
  have hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩ := by
    intros
    rfl
  have hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩ := by
    intros
    rfl
  have hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ) := by
    intros
    simp only [C₀,Finsupp.linearCombination_single,one_smul]
  intro n k X hX r U l t d f g op cv ht zt hit cf gg hol df face v
  have cg (i j) : ContinuousOn (g i j) (X ∩ U i ∩ U j) := by
    refine ((cf i j).mul (continuousOn_const (c := (2*Real.pi*Complex.I : ℂ)))).cexp.congr ?_
    exact fun x hx => (gg i j x hx).2
  obtain ⟨T,sub,proper,alg,h,ch,nz,eh⟩ := frames n k X hX r U g op cv cg
    (fun i j x hx => (gg i j x hx).1) hol (fun i j a x hx => (df i j a x hx).2)
  refine ⟨T,sub,dim n k X hX T sub proper alg,?_⟩
  obtain ⟨M,tm,P,b,lift,pv,vl,car,ff⟩ := tags l
  obtain ⟨inX,keep⟩ := keeps_marks P X U l b (lift _) (pv _) (car _) ht hit
  obtain ⟨α,β,val,closed,off⟩ := pull_frame P X T U b h f d ch nz cf
    (fun i j x hx => (eh i j x hx).trans (congrArg (fun z => z * h j x)
      (gg i j x ⟨⟨hx.1.1.1,hx.1.2⟩,hx.2⟩).2))
    (fun i j a x hx => (df i j a x hx).1) keep
  obtain ⟨w,hw,zw,test⟩ := supported_cap move hf hb hc hX sub alg P inX
    (mapped_cycle lift ff zt) α β closed off
  refine ⟨w,hw,zw,?_⟩
  intro L hL
  exact (read_pairing hf hb hc P l b d (lift _) (pv _) (vl _) α val t L).trans
    (congrArg (fun q : ℚ => (q : ℂ)) (test L hL))

end OMA.R_wp_hodge_conjecture_R2_H1_R2_H4_R1
