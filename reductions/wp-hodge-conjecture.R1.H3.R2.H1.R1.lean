import OMAReductions.R_wp_hodge_conjecture_R1_H3_R2
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Detecting a primitive middle cycle by finite polynomial tests

Credit: @William7743. Original statement by @Hennyrick. R1 by @AnilAlapati.
R1.H3.R2 is my earlier reduction. I use the projector compactness proof
adapted from @tharunekam below. For the geometric background on dimension
and on cochains near the diagonal see respectively
https://stacks.math.columbia.edu/tag/00P5 and https://arxiv.org/abs/2112.14181 .

This is a conditional reduction. The unknown estimate is H1. A rational
reading on sufficiently short ordered tuples detects the given class.
Fix D before seeing the test polynomials and the tolerance. For any
finite challenge we ask for a finite set S on which the reading is
non-exact at the requested scale. For each list of (D+1)^(k+1) forms of
degree (k+1)D, one norm-one linear combination should be small on all
columns of all projectors of S. The sets can vary, with no bound on their
cardinalities and no compatibility between different challenges.

The exponent is suggested by the degree-k bound for the growth of the
Hilbert function on a k-dimensional projective support. If D could be
chosen after S, the test would be empty by counting the columns of S.
Finding the required sets for a general Hodge input remains open.
H2 is a separate topological comparison for ordered vertex cochains
on projective pairs, including singular supports.

The Lean proof uses compactness of the product of the coefficient spheres.
Only finitely many conditions at a positive tolerance would be needed
to force exactness if every limiting zero set allowed it. For the dimension
bound we give a direct interpolation argument. From any m+1 avoiding
rows with m greater than k, use a product grid in k+1 of the ratios to
the first row. A nonzero coefficient supplies a grid point missing from
the projected zero set. Pivoting there eliminates one row. Iteration
gives the required number of hyperplanes in the literal definition.
-/

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1
open OMA.R_wp_hodge_conjecture_R1_H3_R2
open Set
open scoped BigOperators

namespace OMA.R_wp_hodge_conjecture_R1_H3_R2_H1_R1

/-- The polynomial estimate. A single degree is fixed before any
finite challenge. The output has just a finite set of projective
points with a non-exact local reading. There is no hypothesis on
a supporting variety, a filling by integral currents, or convergence
of the point sets. -/
def H1 : Prop :=
  ∀ (n k : ℕ), 2 ≤ k → ∀ X : Set (HSpace n), SmoothProj n (2*k) X →
    ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ form, OffDiagonalTest X (2*k) k form → period form c = 0) →
    (∃ l : Fin (n+1) → ℂ, ChainIn {x | ∃ z, z ≠ 0 ∧ projPt z = x ∧
      (∑ i, l i * z i) ≠ 0} c) →
    ∀ (δ : ℝ), 0 < δ → ∀ f : (Fin (2*k+1) → HSpace n) → ℚ,
    (∀ v : Fin (2*k+2) → HSpace n, (∀ i, v i ∈ X) →
      (∀ i j, dist (v i) (v j) < δ) →
      ∑ i : Fin (2*k+2), (-1:ℚ)^i.val * f (v ∘ i.succAbove) = 0) →
    (∃ u, ChainIn X u ∧ IsCycle u ∧
      (∃ b, ChainIn X b ∧ boundary (2*k) b = c-u) ∧
      (∀ s, u s ≠ 0 → ∀ x y, dist (s x) (s y) < δ) ∧
      (∑ s ∈ u.support, u s * f (fun i => s (_root_.stdSimplex.vertex i))) ≠ 0) →
    ∃ D : ℕ, 0 < D ∧
      ∀ P : Finset ((Fin (k+1) → Fin (D+1)) → MvPolynomial (Fin (n+1)) ℂ),
        (∀ p ∈ P, ∀ a, (p a).IsHomogeneous ((k+1)*D)) →
      ∀ ε : ℝ, 0 < ε →
        ∃ S : Finset (HSpace n), (∀ x ∈ S, x ∈ X) ∧
          (∀ g : (Fin (2*k) → HSpace n) → ℚ,
            ∃ v : Fin (2*k+1) → HSpace n, (∀ i, v i ∈ S) ∧
            (∀ i j, dist (v i) (v j) < ε) ∧
            f v ≠ ∑ i : Fin (2*k+1), (-1:ℚ)^i.val * g (v ∘ i.succAbove)) ∧
          ∀ p ∈ P, ∃ a : (Fin (k+1) → Fin (D+1)) → ℂ, ‖a‖ = 1 ∧
            ∀ x ∈ S, ∀ j, ‖∑ e, a e *
              MvPolynomial.eval (fun i => x (i,j)) (p e)‖ < ε

/-- A comparison with ordered vertex cochains. The same local
reading f must work for every subvariety on which L vanishes. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), ProjAlg n X →
    ∀ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
      (∀ b, ChainIn X b → L (boundary (2*k) b) = 0) →
    ∃ δ > (0 : ℝ), ∃ f : (Fin (2*k+1) → HSpace n) → ℚ,
      (∀ v : Fin (2*k+2) → HSpace n, (∀ i, v i ∈ X) →
        (∀ i j, dist (v i) (v j) < δ) →
        ∑ i : Fin (2*k+2), (-1:ℚ)^i.val * f (v ∘ i.succAbove) = 0) ∧
      (∀ c, ChainIn X c → IsCycle c →
        ∃ u, ChainIn X u ∧ IsCycle u ∧
          (∃ b, ChainIn X b ∧ boundary (2*k) b = c-u) ∧
          (∀ s, u s ≠ 0 → ∀ x y, dist (s x) (s y) < δ) ∧
          (∑ s ∈ u.support, u s * f (fun i => s (_root_.stdSimplex.vertex i))) = L c) ∧
      ∀ Y, Y ⊆ X → ProjAlg n Y →
        (∀ a, ChainIn Y a → IsCycle a → L a = 0) →
        ∃ V, IsOpen V ∧ Y ⊆ V ∧ ∃ ρ > (0 : ℝ),
          ∃ g : (Fin (2*k) → HSpace n) → ℚ,
          ∀ v : Fin (2*k+1) → HSpace n, (∀ i, v i ∈ X ∩ V) →
            (∀ i j, dist (v i) (v j) < ρ) →
            f v = ∑ i : Fin (2*k+1), (-1:ℚ)^i.val * g (v ∘ i.succAbove)

namespace PairCompact
open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators
theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546 (via LTS Wiki)
-- Adapted to local definitions with a direct continuity proof.
open Metric in
lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z
      simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
      exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
    · intro hx
      obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
      have normalized : ‖a • z‖ = 1 := by
        rw [norm_smul]
        simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hz']
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [eval_smul hd, hzero p hp, mul_zero]
      · exact (projPt_smul z ha).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)

end PairCompact

section

/-- Finite challenges become uniform over a compact space. -/
lemma compact_tests {A I : Type} [TopologicalSpace A] {S : Set A}
    (hs : IsCompact S) (F : Finset I → ℝ → Set A)
    (mono : ∀ {P Q : Finset I} {r s : ℝ}, P ⊆ Q → 0 < s → s ≤ r → F P r ⊆ F Q s)
    (localF : ∀ x ∈ S, ∃ P r, 0 < r ∧ x ∈ interior (F P r)) :
    ∃ P r, 0 < r ∧ S ⊆ F P r := by
  classical
  let U (i : Finset I × {r : ℝ // 0 < r}) := interior (F i.1 i.2.val)
  have cov : S ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨P,r,h,hi⟩ := localF x hx
    exact mem_iUnion.mpr ⟨(P,⟨r,h⟩),hi⟩
  have dir : Directed (· ⊆ ·) U := by
    rintro ⟨P,r,hr⟩ ⟨Q,s,hq⟩
    have t := lt_min hr hq
    exact ⟨(P ∪ Q,⟨min r s,t⟩),
      interior_mono (mono Finset.subset_union_left t (min_le_left _ _)),
      interior_mono (mono Finset.subset_union_right t (min_le_right _ _))⟩
  let : Nonempty {r : ℝ // 0 < r} := ⟨1,one_pos⟩
  obtain ⟨⟨P,r,hr⟩,sub⟩ := hs.elim_directed_cover U (fun _ => isOpen_interior) cov dir
  exact ⟨P,r,hr,sub.trans interior_subset⟩

/-- A family of finite sets subject to finitely many approximate
relations localizes near the exact simultaneous zero set for one
choice of all parameters, if the parameter space is compact. -/
lemma capture {K I E : Type} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace E] {X : Set E} (hx : IsCompact X)
    (d : I → K × E → ℂ) (hd : ∀ i, Continuous (d i))
    (bad : ℝ → Finset E → Prop)
    (inc : ∀ {r s S}, r ≤ s → bad r S → bad s S)
    (attempt : ∀ P : Finset I, ∀ r > (0:ℝ), ∃ (a : K) (S : Finset E),
      (∀ x ∈ S, x ∈ X) ∧ bad r S ∧ ∀ i ∈ P, ∀ x ∈ S, ‖d i (a,x)‖ < r) :
    ∃ a : K, ∀ V : Set E, IsOpen V → (∀ x ∈ X, (∀ i, d i (a,x) = 0) → x ∈ V) →
      ∀ ρ > (0:ℝ), ∃ S : Finset E, (∀ x ∈ S, x ∈ X ∩ V) ∧ bad ρ S := by
  classical
  by_contra! no
  let F (P : Finset I) (r : ℝ) : Set K :=
    {a | ∀ S : Finset E, (∀ x ∈ S, x ∈ X) → bad r S →
      ∃ i ∈ P, ∃ x ∈ S, r < ‖d i (a,x)‖}
  have mono : ∀ {P Q : Finset I} {r s : ℝ}, P ⊆ Q → 0 < s → s ≤ r → F P r ⊆ F Q s := by
    intro P Q r s pq _ le a ha S hs hb
    obtain ⟨i,hi,x,hx',lt⟩ := ha S hs (inc le hb)
    exact ⟨i,pq hi,x,hx',le.trans_lt lt⟩
  have loc (a : K) (_ : a ∈ (univ : Set K)) :
      ∃ P r, 0 < r ∧ a ∈ interior (F P r) := by
    obtain ⟨V,op,zeros,ρ,pos,none⟩ := no a
    let G (P : Finset I) (r : ℝ) : Set (K × E) := {p | ∃ i ∈ P, r < ‖d i p‖}
    have go (P r) : IsOpen (G P r) := by
      rw [show G P r = ⋃ i ∈ P, {p | r < ‖d i p‖} by ext; simp [G]]
      exact isOpen_biUnion (fun i _ => isOpen_lt continuous_const (hd i).norm)
    have gm : ∀ {P Q : Finset I} {r s : ℝ}, P ⊆ Q → 0 < s → s ≤ r → G P r ⊆ G Q s := by
      rintro P Q r s pq _ le p ⟨i,hi,h⟩
      exact ⟨i,pq hi,le.trans_lt h⟩
    have gl : ∀ p ∈ ({a} : Set K) ×ˢ (X \ V),
        ∃ P r, 0 < r ∧ p ∈ interior (G P r) := by
      rintro ⟨b,x⟩ ⟨(e : b = a),hx',out⟩
      subst b
      have ne : ¬ ∀ i, d i (a,x) = 0 := fun h => out (zeros x hx' h)
      obtain ⟨i,hi⟩ := not_forall.mp ne
      have p := norm_pos_iff.mpr hi
      refine ⟨{i},_,half_pos p,?_⟩
      rw [(go _ _).interior_eq]
      exact ⟨i,Finset.mem_singleton_self _,half_lt_self p⟩
    obtain ⟨P,r,hr,sub⟩ := compact_tests (isCompact_singleton.prod (hx.diff op)) G gm gl
    obtain ⟨U,W,ou,_,au,xw,tube⟩ :=
      generalized_tube_lemma isCompact_singleton (hx.diff op) (go _ _) sub
    refine ⟨P,min r ρ,lt_min hr pos,mem_interior_iff_mem_nhds.mpr ?_⟩
    apply Filter.mem_of_superset (ou.mem_nhds (au (mem_singleton a)))
    intro b hb S hs hbad
    have ex : ¬ ∀ x ∈ S, x ∈ X ∩ V := fun h =>
      none S h (inc (min_le_right _ _) hbad)
    push Not at ex
    obtain ⟨x,hxs,h⟩ := ex
    have out : x ∉ V := fun v => h ⟨hs x hxs,v⟩
    obtain ⟨i,hi,lt⟩ := tube (show (b,x) ∈ U ×ˢ W from ⟨hb,xw ⟨hs x hxs,out⟩⟩)
    exact ⟨i,hi,x,hxs,(min_le_left _ _).trans_lt lt⟩
  obtain ⟨P,r,hr,all⟩ := compact_tests isCompact_univ F mono loc
  obtain ⟨a,S,hs,hb,near⟩ := attempt P r hr
  obtain ⟨i,hi,x,hx',lt⟩ := all (mem_univ a) S hs hb
  exact (not_lt.mpr lt.le) (near i hi x hx')

end

section

open MvPolynomial

/-- A rectangular interpolation grid removes one row of any system
avoiding Y. The grid has (D+1)^(k+1) points and uses homogeneous
polynomials of degree (k+1)D, regardless of the number of excess rows. -/
lemma fewer_rows {n k m D : ℕ} {Y : Set (HSpace n)} (lt : k < m)
    (dep : ∀ p : (Fin (k+1) → Fin (D+1)) → MvPolynomial (Fin (n+1)) ℂ,
      (∀ e, (p e).IsHomogeneous ((k+1)*D)) →
      ∃ a : (Fin (k+1) → Fin (D+1)) → ℂ, ‖a‖ = 1 ∧
        ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
        ∑ e, a e * eval z (p e) = 0)
    (B : Fin (m+1) → Fin (n+1) → ℂ)
    (hb : ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
      ∃ i, (∑ j, B i j * z j) ≠ 0) :
    ∃ A : Fin m → Fin (n+1) → ℂ,
      ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
      ∃ i, (∑ j, A i j * z j) ≠ 0 := by
  classical
  let u := Fin.castLEEmb (show k+1 ≤ m from lt)
  let G (i : Fin (k+1)) (t : Fin (D+1)) : MvPolynomial (Fin (n+1)) ℂ :=
    ∑ j, C (B (u i).succ j - (t.val : ℂ) * B 0 j) * X j
  let P (e : Fin (k+1) → Fin (D+1)) :=
    ∏ i : Fin (k+1), ∏ t ∈ Finset.univ.erase (e i), G i t
  have hom (e) : (P e).IsHomogeneous ((k+1)*D) := by
    have hg (i t) : (G i t).IsHomogeneous 1 :=
      IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _)
    have row (i) : (∏ t ∈ Finset.univ.erase (e i), G i t).IsHomogeneous D := by
      have h := IsHomogeneous.prod (Finset.univ.erase (e i)) (G i) (fun _ => 1)
        (fun t _ => hg i t)
      simpa [Finset.card_erase_of_mem (Finset.mem_univ (e i))] using h
    have h := IsHomogeneous.prod Finset.univ
      (fun i => ∏ t ∈ Finset.univ.erase (e i), G i t) (fun _ => D) (fun i _ => row i)
    simpa [P] using h
  obtain ⟨a,unitA,rel⟩ := dep P hom
  obtain ⟨e,ae⟩ : ∃ e, a e ≠ 0 := by
    by_contra! h
    have ha : a = 0 := funext h
    simp [ha] at unitA
  let b : Fin m → Fin (D+1) := Function.extend u e (fun _ => 0)
  have bu (i) : b (u i) = e i := u.injective.extend_apply _ _ _
  let A (i : Fin m) (j : Fin (n+1)) := B i.succ j - ((b i).val : ℂ) * B 0 j
  refine ⟨A,?_⟩
  intro z hz zy
  by_contra! vanish
  let v (i) := ∑ j, B i j * z j
  have eq (i : Fin m) : v i.succ = ((b i).val : ℂ) * v 0 := by
    have h := vanish i
    simp only [A,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum] at h
    exact sub_eq_zero.mp h
  have vn : v 0 ≠ 0 := by
    intro h
    obtain ⟨i,hi⟩ := hb z hz zy
    change v i ≠ 0 at hi
    refine hi ?_
    cases i using Fin.cases with
    | zero => exact h
    | succ j => rw [eq,h,mul_zero]
  have gev (i t) : eval z (G i t) =
      (((e i).val : ℂ) - (t.val : ℂ)) * v 0 := by
    simp only [G,map_sum,map_mul,eval_C,eval_X,sub_mul,mul_assoc,
      Finset.sum_sub_distrib,← Finset.mul_sum]
    change v (u i).succ - (t.val : ℂ) * v 0 = _
    rw [eq,bu]
  have diag : eval z (P e) ≠ 0 := by
    simp only [P,map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro t ht
    rw [gev]
    refine mul_ne_zero (sub_ne_zero.mpr ?_) vn
    exact fun h => (Finset.mem_erase.mp ht).1
      (Fin.ext (Nat.cast_injective (R:=ℂ) h.symm))
  have off (a' : Fin (k+1) → Fin (D+1)) (ne : a' ≠ e) : eval z (P a') = 0 := by
    obtain ⟨i,hi⟩ : ∃ i, e i ≠ a' i := Function.ne_iff.mp (Ne.symm ne)
    simp only [P,map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩)
    rw [gev,sub_self,zero_mul]
  have hrel := rel z hz zy
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ e)
    (fun a' _ ne => by rw [off a' ne,mul_zero])] at hrel
  exact mul_ne_zero ae diag hrel

end

section

open MvPolynomial

lemma exact_rows {n k D : ℕ} {Y : Set (HSpace n)}
    (alg : ProjAlg n Y)
    (dep : ∀ p : (Fin (k+1) → Fin (D+1)) → MvPolynomial (Fin (n+1)) ℂ,
      (∀ e, (p e).IsHomogeneous ((k+1)*D)) →
      ∃ a : (Fin (k+1) → Fin (D+1)) → ℂ, ‖a‖ = 1 ∧
        ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
        ∑ e, a e * eval z (p e) = 0) : SmallSupport n k Y := by
  classical
  let Good (m : ℕ) := ∃ B : Fin m → Fin (n+1) → ℂ,
    ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
      ∃ i, (∑ j, B i j * z j) ≠ 0
  have init : Good (n+1) := by
    refine ⟨fun i j => if i = j then 1 else 0,?_⟩
    intro z ne _
    obtain ⟨i,h⟩ := Function.ne_iff.mp ne
    exact ⟨i,by simpa using h⟩
  have down (m) (h : Good m) : Good (k+1) := by
    induction m with
    | zero =>
      obtain ⟨A,h⟩ := h
      exact ⟨0,fun z ne zy => False.elim (Fin.elim0 (h z ne zy).choose)⟩
    | succ m ih =>
      obtain ⟨B,h⟩ := h
      by_cases e : k < m
      · exact ih (fewer_rows e dep B h)
      let u := Fin.castLEEmb (show m+1 ≤ k+1 by omega)
      let A := Function.extend u B (fun _ => 0)
      refine ⟨A,?_⟩
      intro z ne zy
      obtain ⟨i,hi⟩ := h z ne zy
      exact ⟨u i,by simpa only [A,u.injective.extend_apply] using hi⟩
  exact ⟨alg,down _ init⟩

lemma columns {n d : ℕ} {q : MvPolynomial (Fin (n+1)) ℂ}
    (hq : q.IsHomogeneous d) (z : Fin (n+1) → ℂ) (hz : z ≠ 0) :
    (∀ j, eval (fun i => projPt z (i,j)) q = 0) ↔ eval z q = 0 := by
  let a (j) := star (z j) / (∑ i, z i * star (z i))
  have read (j) : eval (fun i => projPt z (i,j)) q = (a j)^d * eval z q := by
    rw [← PairCompact.eval_smul hq]
    apply congrArg (fun u : Fin (n+1) → ℂ => eval u q)
    funext i
    simp only [projPt,Pi.smul_apply,smul_eq_mul,a]
    ring
  constructor
  · intro h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
    have ha : a j ≠ 0 := div_ne_zero (star_ne_zero.mpr hj) (PairCompact.normSum_ne_zero' hz)
    exact (mul_eq_zero.mp ((read j).symm.trans (h j))).resolve_left (pow_ne_zero _ ha)
  · intro h j
    rw [read,h,mul_zero]

/-- Impose an arbitrary family of homogeneous equations on the
matrix columns, without choosing affine charts on their common zero set. -/
lemma zero_support {n k D : ℕ} {Z : Set (HSpace n)} (hz : ProjAlg n Z)
    (a : {p : (Fin (k+1) → Fin (D+1)) → MvPolynomial (Fin (n+1)) ℂ //
            ∀ e, (p e).IsHomogeneous ((k+1)*D)} →
          (Fin (k+1) → Fin (D+1)) → ℂ)
    (ha : ∀ p, ‖a p‖ = 1) :
    SmallSupport n k {x | x ∈ Z ∧ ∀ p, ∀ j,
      ∑ e, a p e * eval (fun i => x (i,j)) (p.val e) = 0} := by
  classical
  let I := Fin (k+1) → Fin (D+1)
  let P := {p : I → MvPolynomial (Fin (n+1)) ℂ // ∀ e, (p e).IsHomogeneous ((k+1)*D)}
  let q (p : P) := ∑ e, C (a p e) * p.val e
  have hq (p) : (q p).IsHomogeneous ((k+1)*D) := by
    apply IsHomogeneous.sum
    intro e _
    simpa only [zero_add] using (isHomogeneous_C (Fin (n+1)) (a p e)).mul (p.property e)
  have val (p) (z) : eval z (q p) = ∑ e, a p e * eval z (p.val e) := by
    simp only [q,map_sum,map_mul,eval_C]
  have cols (p) (z) (ne : z ≠ 0) :
      (∀ j, ∑ e, a p e * eval (fun i => projPt z (i,j)) (p.val e) = 0) ↔
      eval z (q p) = 0 := by
    rw [← columns (hq p) z ne]
    simp only [val]
  apply exact_rows (D:=D)
  · obtain ⟨E,he,mem⟩ := hz
    refine ⟨E ∪ range q,?_,?_⟩
    · rintro f (h|⟨p,rfl⟩)
      · exact he f h
      · exact ⟨_,hq p⟩
    intro x
    constructor
    · rintro ⟨inZ,h⟩
      obtain ⟨z,ne,rfl,t⟩ := (mem _).mp inZ
      refine ⟨z,ne,rfl,?_⟩
      rintro f (s|⟨p,rfl⟩)
      · exact t f s
      · exact (cols p z ne).mp (h p)
    · rintro ⟨z,ne,rfl,t⟩
      exact ⟨(mem _).mpr ⟨z,ne,rfl,fun f s => t f (Or.inl s)⟩,
        fun p => (cols p z ne).mpr (t (q p) (Or.inr ⟨p,rfl⟩))⟩
  · intro p hp
    let f : P := ⟨p,hp⟩
    refine ⟨a f,ha f,?_⟩
    intro z ne h
    exact (val f z).symm.trans ((cols f z ne).mp (h.2 f))

end

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R1_H3_R2.H1 := by
  classical
  intro low comparison n k hk X hx L closed c hc sc zc diag away detect
  obtain ⟨δ,pos,f,check,read,localize⟩ := comparison n k X hx.1 L closed
  obtain ⟨u,hu,zu,fill,mesh,eq⟩ := read c hc zc
  obtain ⟨D,_,challenge⟩ := low n k hk X hx c hc sc zc diag away δ pos f check
    ⟨u,hu,zu,fill,mesh,eq.trans_ne detect⟩
  let I := Fin (k+1) → Fin (D+1)
  let P := {p : I → MvPolynomial (Fin (n+1)) ℂ // ∀ e, (p e).IsHomogeneous ((k+1)*D)}
  let W := Metric.sphere (0 : I → ℂ) 1
  let K := P → ↥W
  have unitA (a : ↥W) : ‖a.val‖ = 1 := by
    simpa only [W,Metric.mem_sphere,dist_zero_right] using a.property
  let : CompactSpace ↥W := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let d (i : P × Fin (n+1)) (z : K × HSpace n) :=
    ∑ e, (z.1 i.1).val e * MvPolynomial.eval (fun l => z.2 (l,i.2)) (i.1.val e)
  have cd (i) : Continuous (d i) := by
    apply continuous_finsetSum
    intro e _
    have left : Continuous (fun z : K × HSpace n => (z.1 i.1).val e) :=
      (continuous_apply e).comp
        (continuous_subtype_val.comp ((continuous_apply i.1).comp continuous_fst))
    exact left.mul ((MvPolynomial.continuous_eval (i.1.val e)).comp
      (continuous_pi fun l => (continuous_apply (l,i.2)).comp continuous_snd))
  let bad (r : ℝ) (S : Finset (HSpace n)) : Prop :=
    ∀ g : (Fin (2*k) → HSpace n) → ℚ,
      ∃ v : Fin (2*k+1) → HSpace n, (∀ i, v i ∈ S) ∧
      (∀ i j, dist (v i) (v j) < r) ∧
      f v ≠ ∑ i : Fin (2*k+1), (-1:ℚ)^i.val * g (v ∘ i.succAbove)
  have inc : ∀ {r s S}, r ≤ s → bad r S → bad s S := by
    intro r s S rs h g
    obtain ⟨v,hv,close,ne⟩ := h g
    exact ⟨v,hv,fun i j => (close i j).trans_le rs,ne⟩
  have attempt (T : Finset (P × Fin (n+1))) (r : ℝ) (hr : 0 < r) :
      ∃ (a : K) (S : Finset (HSpace n)),
        (∀ x ∈ S, x ∈ X) ∧ bad r S ∧ ∀ i ∈ T, ∀ x ∈ S, ‖d i (a,x)‖ < r := by
    let R := T.image fun i => i.1.val
    have good : ∀ p ∈ R, ∀ e, (p e).IsHomogeneous ((k+1)*D) := by
      intro p hp
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
      exact i.1.property
    obtain ⟨S,sub,hb,tests⟩ := challenge R good r hr
    have chooseA (p : P) : ∃ a : ↥W, p.val ∈ R → ∀ x ∈ S, ∀ j,
        ‖∑ e, a.val e * MvPolynomial.eval (fun i => x (i,j)) (p.val e)‖ < r := by
      by_cases h : p.val ∈ R
      · obtain ⟨a,one,near⟩ := tests p.val h
        exact ⟨⟨a,by simpa only [W,Metric.mem_sphere,dist_zero_right] using one⟩,fun _ => near⟩
      · have ok : (1 : I → ℂ) ∈ W := by simp [W,I]
        exact ⟨⟨1,ok⟩,fun t => False.elim (h t)⟩
    choose a ha using chooseA
    exact ⟨a,S,sub,hb,fun i hi x xS => ha i.1 (Finset.mem_image_of_mem _ hi) x xS i.2⟩
  obtain ⟨a,cap⟩ := capture (K:=K) (PairCompact.projective_compact hx.1) d cd bad inc attempt
  let Y := {x | x ∈ X ∧ ∀ p : P, ∀ j,
    ∑ e, (a p).val e * MvPolynomial.eval (fun i => x (i,j)) (p.val e) = 0}
  have sm : SmallSupport n k Y :=
    zero_support (D:=D) hx.1 (fun p => (a p).val) (fun p => unitA (a p))
  have sub : Y ⊆ X := fun _ h => h.1
  refine ⟨Y,sub,sm,?_⟩
  by_contra! vanish
  obtain ⟨V,op,yV,ρ,hρ,g,localG⟩ := localize Y sub sm.1 vanish
  obtain ⟨S,inside,nonexact⟩ :=
    cap V op (fun x h e => yV ⟨h,fun p j => e (p,j)⟩) ρ hρ
  obtain ⟨v,hv,small,ne⟩ := nonexact g
  exact ne (localG v (fun i => inside _ (hv i)) small)

end OMA.R_wp_hodge_conjecture_R1_H3_R2_H1_R1
