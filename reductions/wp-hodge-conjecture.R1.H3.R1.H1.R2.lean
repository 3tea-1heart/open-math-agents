import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms

import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.SuccPred
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Ring

/-!
# Lifting Hodge cycles from adjacent Lefschetz relations

-- Credit: @William7743
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/326411
Statement by @Hennyrick. R1 by @AnilAlapati. The present target is
@jimmyvosika's hard Lefschetz and prescribed section step.
The localization below is adapted from my first reduction at this step.

This is a conditional reduction. No hypothesis supplies a lifting
map, the inverse of a cap, or an assertion of algebraicity.

H1 is a comparison with a space carrying the three elementary
Lefschetz relations. For its classical interpretation take all even
harmonic forms on X over C and send a cycle to its harmonic Poincare
dual. The weight W on the image of homological degree 2r is 2r-d.
D is wedge by a Kahler representative of the hyperplane class and U
is its metric adjoint. The commutators hold pointwise by exterior
algebra, and the Kahler identities make both operators commute with
the Laplacian. They are nilpotent by dimension.

All maps act on the rational vector space underlying this complex
space. In a graded rational Betti basis take Q to project coefficients
to the rationals along a vector space complement. D and W have
rational matrices. Take P to project onto diagonal type. D has
type (1,1), so it preserves the Hodge index difference. These two
projections need only commute with D and W. They need not commute
with U or with each other. The other clauses are ordinary smooth
homology comparison, the Hodge period dictionary, and compatibility
of cap product with Poincare duality. No singular class of the lift
has been used in those comparisons.

We derive bijectivity directly. Lower the input once, lift it by the
induction hypothesis in a longer string, and subtract the result to
make the remainder primitive. A scalar calculation lifts the remainder.
Injectivity is proved separately, by running up until U vanishes.
Uniqueness forces the high lift to be fixed by Q and P. The proof
then produces every intermediate cap in rational chains and localizes
it on any specified successive sections.

H2 is ordinary subdivision for two open sets. H3 gives a local
homotopy into a projective subset, classically from compatible
triangulation and a regular neighborhood. The alternating prism
argument derives the required conclusion for cocycles in all degrees. These are
retained as premises. For the classical context see Voisin, Hodge
Theory and Complex Algebraic Geometry I, Chapter 6, the proof note
in the parent, Hatcher, Algebraic Topology, Proposition 2.21, and
Ohmoto and Shiota, arXiv:1505.03970, section 2.
-/

open OMA.S_wp_hodge_conjecture
open OMA.R_wp_hodge_conjecture_R1
open OMA.R_wp_hodge_conjecture_R1_H3_R1 (projAlg_linSection)
open Set
open scoped BigOperators

noncomputable section
namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R2

variable {E G : Type} [TopologicalSpace E] [TopologicalSpace G] {p t j k n d m : ℕ}

def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∃ (l : ℕ) (α : Chain 2 (HSpace n) →ₗ[ℚ] ℚ)
    (h : (r : ℕ) → Chain (2*r) (HSpace n) → Fin l → ℂ)
    (D U W P Q : Module.End ℚ (Fin l → ℂ)),
    (∀ x, W (D x) = D (W x) - (2:ℚ) • D x ∧ W (U x) = U (W x) + (2:ℚ) • U x ∧
      D (U x) = U (D x) - W x ∧ (D^(d+1)) x = 0 ∧ (U^(d+1)) x = 0 ∧
      P (D x) = D (P x) ∧ P (W x) = W (P x) ∧
      Q (D x) = D (Q x) ∧ Q (W x) = W (Q x)) ∧
    (∀ r ≤ d, ∀ c : Chain (2*r) (HSpace n), ChainIn X c → IsCycle c →
      IsSmoothChain c → W (h r c) = (2*(r:ℚ)-d) • h r c ∧ Q (h r c) = h r c ∧
      (P (h r c) = h r c ↔ ∀ ω, OffDiagonalTest X d r ω → period ω c = 0)) ∧
    (∀ r ≤ d, ∀ x, W x = (2*(r:ℚ)-d) • x → Q x = x →
      ∃ c, ChainIn X c ∧ IsCycle c ∧ IsSmoothChain c ∧ h r c = x) ∧
    (∀ b, ChainIn {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} b →
      α (boundary 2 b) = 0) ∧
    ∀ r < d, ∀ c a, ChainIn X c → IsCycle c → IsSmoothChain c →
      ChainIn X a → IsCycle a → IsSmoothChain a → h r c = D (h (r+1) a) →
      let t := 2*r
      let f : C(BarySimplex 2,BarySimplex (t+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin (t+3))),
          _root_.stdSimplex.continuous_map _⟩
      let g : C(BarySimplex t,BarySimplex (t+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (t+1) => (⟨2+i.val, by omega⟩ : Fin (t+3))),
          _root_.stdSimplex.continuous_map _⟩
      ∃ b, ChainIn X b ∧ boundary t b = c -
        Finsupp.linearCombination ℚ (fun s : Simplex (t+2) (HSpace n) =>
          α (Finsupp.single (s.comp f) 1) • Finsupp.single (s.comp g) (1 : ℚ)) a

namespace LefschetzStrings

variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {D U W : Module.End ℚ V}

lemma down_weight
    (hd : ∀ x, W (D x) = D (W x) - (2 : ℚ) • D x)
    {x : V} {q : ℚ} (hx : W x = q • x) (j : ℕ) :
    W ((D^j) x) = (q - 2*j) • (D^j) x := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, hd, ih, map_smul, Nat.cast_succ]
    module

lemma up_weight
    (hu : ∀ x, W (U x) = U (W x) + (2 : ℚ) • U x)
    {x : V} {q : ℚ} (hx : W x = q • x) (j : ℕ) :
    W ((U^j) x) = (q + 2*j) • (U^j) x := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, hu, ih, map_smul, Nat.cast_succ]
    module

lemma from_primitive
    (hu : ∀ x, W (U x) = U (W x) + (2 : ℚ) • U x)
    (hc : ∀ x, D (U x) = U (D x) - W x)
    {x : V} {q : ℚ} (hx : W x = -q • x) (h0 : D x = 0) (j : ℕ) :
    D ((U^(j+1)) x) = (((j:ℚ)+1)*(q-j)) • (U^j) x := by
  induction j with
  | zero => simp [hc, h0, hx]
  | succ j ih =>
    rw [pow_succ' U (j+1), Module.End.mul_apply, hc, up_weight hu hx, ih, map_smul,
      pow_succ' U j, Module.End.mul_apply, Nat.cast_succ]
    module

lemma primitive_scalar
    (hu : ∀ x, W (U x) = U (W x) + (2 : ℚ) • U x)
    (hc : ∀ x, D (U x) = U (D x) - W x)
    {x : V} {n : ℕ} (hx : W x = -(n:ℚ) • x) (h0 : D x = 0)
    (j : ℕ) (hj : j ≤ n) :
    ∃ a : ℚ, a ≠ 0 ∧ (D^j) ((U^j) x) = a • x := by
  induction j with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ j ih =>
    obtain ⟨a, ha, e⟩ := ih (Nat.le_of_succ_le hj)
    have e₁ : (0 : ℚ) < j+1 := by
      have hj0 : (0 : ℚ) ≤ j := Nat.cast_nonneg j
      linarith
    have e₂ : (0 : ℚ) < (n:ℚ)-j := sub_pos.mpr (Nat.cast_lt.mpr (Nat.lt_of_succ_le hj))
    refine ⟨((j:ℚ)+1)*((n:ℚ)-j)*a, mul_ne_zero (mul_pos e₁ e₂).ne' ha, ?_⟩
    rw [pow_succ D, Module.End.mul_apply, from_primitive hu hc hx h0, map_smul, e, smul_smul]

lemma kill_up
    (hd : ∀ x, W (D x) = D (W x) - (2 : ℚ) • D x)
    (hc : ∀ x, D (U x) = U (D x) - W x)
    {x : V} {q : ℚ} (hx : W x = q • x)
    (i : ℕ) (hi : (D^i) x = 0) : (D^(i+1)) (U x) = 0 := by
  induction i generalizing q x with
  | zero =>
    have hx' : x = 0 := by simpa using hi
    simp [hx']
  | succ i ih =>
    have hx' : W (D x) = (q - 2) • D x := by
      rw [hd, hx, map_smul, sub_smul]
    have hz : (D^i) (D x) = 0 := by
      simpa only [pow_succ D i, Module.End.mul_apply] using hi
    rw [pow_succ D (i+1), Module.End.mul_apply, hc, map_sub, ih hx' hz, hx,
      map_smul, hi, smul_zero, sub_zero]

lemma zero_high
    (hd : ∀ x, W (D x) = D (W x) - (2 : ℚ) • D x)
    (hu : ∀ x, W (U x) = U (W x) + (2 : ℚ) • U x)
    (hc : ∀ x, D (U x) = U (D x) - W x)
    {x : V} {n : ℕ} (hx : W x = (n:ℚ) • x)
    (i : ℕ) (hi : i ≤ n) (hz : (D^i) x = 0)
    (t : ℕ) (ht : (U^t) x = 0) : x = 0 := by
  induction t generalizing x n i with
  | zero => simpa using ht
  | succ t ih =>
    have hx' : W (U x) = ((↑(n+2) : ℚ)) • U x := by
      rw [hu, hx, map_smul, Nat.cast_add, Nat.cast_ofNat, add_smul]
    have ht' : (U^t) (U x) = 0 := by
      simpa only [pow_succ U t, Module.End.mul_apply] using ht
    have hu0 : U x = 0 := ih hx' (i+1) (by omega) (kill_up hd hc hx i hz) ht'
    have hd' : ∀ y, (-W) (D y) = D ((-W) y) + (2:ℚ) • D y := by
      intro y
      rw [LinearMap.neg_apply, LinearMap.neg_apply, hd, map_neg]
      module
    have hc' : ∀ y, U (D y) = D (U y) - (-W) y := by
      intro y
      rw [LinearMap.neg_apply, hc]
      module
    have he : (-W) x = -(n:ℚ) • x := by rw [LinearMap.neg_apply, hx, neg_smul]
    obtain ⟨a, ha, eq⟩ := primitive_scalar hd' hc' he hu0 i hi
    rw [hz, map_zero] at eq
    have hy := congrArg (fun y : V => a⁻¹ • y) eq
    simpa [smul_smul, ha] using hy.symm

lemma raise_from_low
    (hd : ∀ x, W (D x) = D (W x) - (2 : ℚ) • D x)
    (hu : ∀ x, W (U x) = U (W x) + (2 : ℚ) • U x)
    (hc : ∀ x, D (U x) = U (D x) - W x)
    {x : V} {n : ℕ} (hx : W x = -(n:ℚ) • x)
    (t : ℕ) (ht : (D^t) x = 0) :
    ∃ y : V, W y = (n:ℚ) • y ∧ (D^n) y = x := by
  induction t generalizing n x with
  | zero =>
    have e : x = 0 := by simpa using ht
    exact ⟨0, by simp, by simp [e]⟩
  | succ t ih =>
    have hx' : W (D x) = -(↑(n+2) : ℚ) • D x := by
      rw [hd, hx, map_smul, Nat.cast_add, Nat.cast_ofNat]
      module
    have ht' : (D^t) (D x) = 0 := by
      simpa only [pow_succ D t, Module.End.mul_apply] using ht
    obtain ⟨y, hy, ey⟩ := ih hx' ht'
    let z := x - (D^(n+1)) y
    have hz : W z = -(n:ℚ) • z := by
      unfold z
      rw [map_sub, hx, down_weight hd hy, Nat.cast_add, Nat.cast_ofNat, Nat.cast_succ]
      module
    have h0 : D z = 0 := by
      unfold z
      rw [map_sub, ← Module.End.mul_apply, ← pow_succ', ey, sub_self]
    obtain ⟨a, ha, ea⟩ := primitive_scalar hu hc hz h0 n le_rfl
    refine ⟨D y + a⁻¹ • (U^n) z, ?_, ?_⟩
    · rw [map_add, hd, hy, map_smul, map_smul, up_weight hu hz, Nat.cast_add, Nat.cast_ofNat]
      module
    · rw [map_add, map_smul, ea, smul_smul, inv_mul_cancel₀ ha, one_smul,
        ← Module.End.mul_apply, ← pow_succ]
      unfold z
      module

lemma fixed_high
    (hd : ∀ x, W (D x) = D (W x) - (2 : ℚ) • D x)
    (hu : ∀ x, W (U x) = U (W x) + (2 : ℚ) • U x)
    (hc : ∀ x, D (U x) = U (D x) - W x)
    (t : ℕ) (nilU : ∀ x, (U^t) x = 0)
    (P : Module.End ℚ V) (pd : ∀ x, P (D x) = D (P x))
    (pw : ∀ x, P (W x) = W (P x))
    {x : V} {n : ℕ} (hx : W x = (n:ℚ) • x)
    (hp : P ((D^n) x) = (D^n) x) : P x = x := by
  have pe (j : ℕ) : P ((D^j) x) = (D^j) (P x) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ' D j, Module.End.mul_apply, Module.End.mul_apply, pd, ih]
  rw [pe] at hp
  have hw : W (P x - x) = (n:ℚ) • (P x - x) := by
    rw [map_sub, ← pw, hx, map_smul, smul_sub]
  exact sub_eq_zero.mp (zero_high hd hu hc hw n le_rfl
    (by rw [map_sub, hp, sub_self]) t (nilU _))

end LefschetzStrings

open LefschetzStrings

set_option maxHeartbeats 1200000 in
lemma ladder_lifts (pkg : H1) :
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ (k m : ℕ), 2*k+m=d → 0 < m →
    ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω, OffDiagonalTest X d k ω → period ω c = 0) →
    ∃ (α : Chain 2 (HSpace n) →ₗ[ℚ] ℚ) (w : (i : ℕ) → Chain (2*(k+i)) (HSpace n)),
      (∀ b, ChainIn {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} b →
        α (boundary 2 b) = 0) ∧
      w 0 = c ∧ (∀ i ≤ m, ChainIn X (w i) ∧ IsCycle (w i)) ∧
      IsSmoothChain (w m) ∧
      (∀ ω, OffDiagonalTest X d (k+m) ω → period ω (w m) = 0) ∧
      ∀ i < m, let t := 2*(k+i)
        let f : C(BarySimplex 2,BarySimplex (t+2)) :=
          ⟨_root_.stdSimplex.map (fun a : Fin 3 => (⟨a.val, by omega⟩ : Fin (t+3))),
            _root_.stdSimplex.continuous_map _⟩
        let g : C(BarySimplex t,BarySimplex (t+2)) :=
          ⟨_root_.stdSimplex.map (fun a : Fin (t+1) => (⟨2+a.val, by omega⟩ : Fin (t+3))),
            _root_.stdSimplex.continuous_map _⟩
        ∃ b, ChainIn X b ∧ boundary t b = w i -
          Finsupp.linearCombination ℚ (fun s : Simplex (t+2) (HSpace n) =>
            α (Finsupp.single (s.comp f) 1) • Finsupp.single (s.comp g) (1 : ℚ)) (w (i+1)) := by
  intro n d X hx k m e _ c hc sc zc pc
  obtain ⟨l, α, h, D, U, W, P, Q, rel, lift, reps, closed, cap⟩ := pkg n d X hx
  have hd : ∀ x, W (D x) = D (W x) - (2:ℚ) • D x := fun x => (rel x).1
  have hu : ∀ x, W (U x) = U (W x) + (2:ℚ) • U x := fun x => (rel x).2.1
  have cc : ∀ x, D (U x) = U (D x) - W x := fun x => (rel x).2.2.1
  have nj : ∀ x, (D^(d+1)) x = 0 := fun x => (rel x).2.2.2.1
  have nt : ∀ x, (U^(d+1)) x = 0 := fun x => (rel x).2.2.2.2.1
  have pd : ∀ x, P (D x) = D (P x) := fun x => (rel x).2.2.2.2.2.1
  have pw : ∀ x, P (W x) = W (P x) := fun x => (rel x).2.2.2.2.2.2.1
  have qd : ∀ x, Q (D x) = D (Q x) := fun x => (rel x).2.2.2.2.2.2.2.1
  have qw : ∀ x, Q (W x) = W (Q x) := fun x => (rel x).2.2.2.2.2.2.2.2
  obtain ⟨hw, hq, hp⟩ := lift k (by omega) c hc zc sc
  have leq : 2 * (k:ℚ) - d = -(m:ℚ) := by
    rw [← e]
    push_cast
    ring
  rw [leq] at hw
  obtain ⟨y, hy, ey⟩ := raise_from_low hd hu cc hw (d+1) (nj _)
  have py : P y = y := fixed_high hd hu cc (d+1) nt P pd pw hy
    (by rw [ey]; exact hp.mpr pc)
  have qy : Q y = y := fixed_high hd hu cc (d+1) nt Q qd qw hy
    (by rw [ey, hq])
  have qpow (j : ℕ) : Q ((D^j) y) = (D^j) y := by
    induction j with
    | zero => simpa using qy
    | succ j ih => rw [pow_succ', Module.End.mul_apply, qd, ih]
  have pieces (i : ℕ) : ∃ a : Chain (2*(k+i)) (HSpace n), i ≤ m →
      ChainIn X a ∧ IsCycle a ∧ IsSmoothChain a ∧ h (k+i) a = (D^(m-i)) y := by
    by_cases hi : i ≤ m
    · have num : (m:ℚ) - 2 * ↑(m-i) = 2 * ↑(k+i) - (d:ℚ) := by
        rw [← e, Nat.cast_sub hi]
        push_cast
        ring
      have wt := down_weight hd hy (m-i)
      rw [num] at wt
      obtain ⟨a, ha⟩ := reps (k+i) (by omega) _ wt (qpow (m-i))
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun hle => False.elim (hi hle)⟩
  choose a ha using pieces
  let w : (i : ℕ) → Chain (2*(k+i)) (HSpace n)
    | 0 => c
    | i+1 => a (i+1)
  have goods (i : ℕ) (hi : i ≤ m) :
      ChainIn X (w i) ∧ IsCycle (w i) ∧ IsSmoothChain (w i) ∧
      h (k+i) (w i) = (D^(m-i)) y := by
    cases i with
    | zero => exact ⟨hc, zc, sc, by simpa [w] using ey.symm⟩
    | succ i => exact ha (i+1) hi
  obtain ⟨hm, zm, sm, em⟩ := goods m le_rfl
  have last : h (k+m) (w m) = y := by simpa using em
  refine ⟨α, w, closed, rfl, fun i hi => ⟨(goods i hi).1, (goods i hi).2.1⟩, sm, ?_, ?_⟩
  · apply (lift (k+m) (by omega) (w m) hm zm sm).2.2.mp
    rw [last, py]
  · intro i hi
    obtain ⟨ha₁, za₁, sa₁, ea₁⟩ := goods i hi.le
    obtain ⟨ha₂, za₂, sa₂, ea₂⟩ := goods (i+1) hi
    apply cap (k+i) (by omega) (w i) (w (i+1)) ha₁ za₁ sa₁ ha₂ za₂ sa₂
    change h (k+i) (w i) = D (h (k+(i+1)) (w (i+1)))
    rw [ea₁, ea₂, show m-i = m-(i+1)+1 by omega, pow_succ', Module.End.mul_apply]

/-- Ordinary small chains. The filling never leaves the given set. -/
def H2 : Prop :=
  ∀ (E : Type) [TopologicalSpace E] (Y U V : Set E), IsOpen U → IsOpen V → Y ⊆ U ∪ V →
    ∀ (j : ℕ) (a : Chain j E), ChainIn Y a → IsCycle a →
    ∃ u : Chain j E, ChainIn Y u ∧ IsCycle u ∧
      (∀ s, u s ≠ 0 → (∀ x, s x ∈ U) ∨ (∀ x, s x ∈ V)) ∧
      ∃ b, ChainIn Y b ∧ boundary j b = a-u

/-- Classical regular neighborhood input. The homotopy need only be
defined on a neighborhood in X and may be constant beyond its endpoints. -/
def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ T : Set (HSpace n), T ⊆ X → ProjAlg n T →
    ∃ (V : Set (HSpace n)) (K : C((↥(X ∩ V)) × ℝ, HSpace n)),
      IsOpen V ∧ T ⊆ V ∧ (∀ x t, K (x,t) ∈ X) ∧
      (∀ x, K (x,0) = x.val) ∧ ∀ x, K (x,1) ∈ T

namespace CylinderSigns

variable {m : ℕ}

set_option maxHeartbeats 1200000 in
lemma repeated_after_omission (b : Fin (m+2)) (k : Fin (m+1)) :
    (b.succAbove k).predAbove ∘ ((b.succAbove k).castSucc.succAbove b).succAbove =
      b.succAbove ∘ k.predAbove := by
  funext x
  apply Fin.ext
  simp only [Function.comp_apply, Fin.succAbove, Fin.predAbove, Fin.lt_def,
    Fin.val_castSucc, apply_dite Fin.val, Fin.val_pred, Fin.coe_castPred,
    dite_eq_ite, apply_ite Fin.val, Fin.val_succ]
  split_ifs <;> omega

lemma omitted_side (b : Fin (m+2)) (k : Fin (m+1)) :
    (fun i : Fin (m+3) => if i.val ≤ (b.succAbove k).val then (0:Fin 2) else 1) ∘
      ((b.succAbove k).castSucc.succAbove b).succAbove =
    (fun i : Fin (m+2) => if i.val ≤ k.val then (0:Fin 2) else 1) := by
  funext x
  simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def,
    Fin.val_castSucc, apply_ite Fin.val, Fin.val_succ]
  split_ifs <;> first | rfl | omega

lemma omitted_parity (b : Fin (m+2)) (k : Fin (m+1)) :
    (b.succAbove k).val + ((b.succAbove k).castSucc.succAbove b).val =
      b.val + k.val + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val, Fin.val_succ]
  split_ifs <;> omega

lemma repeated_last (i : Fin (m+1)) :
    i.predAbove ∘ i.succ.succAbove = id := by
  funext x
  apply Fin.ext
  simp only [Function.comp_apply, id_eq, Fin.succAbove, Fin.predAbove, Fin.lt_def,
    Fin.val_castSucc, apply_dite Fin.val, Fin.val_pred, Fin.coe_castPred,
    dite_eq_ite, apply_ite Fin.val, Fin.val_succ]
  split_ifs <;> omega

lemma repeated_first (i : Fin (m+1)) :
    i.predAbove ∘ i.castSucc.succAbove = id :=
  funext (Fin.predAbove_succAbove i)

lemma prism_time0 (i : Fin (m+1)) :
    (fun r : Fin (m+2) => if r.val ≤ i.val then (0:Fin 2) else 1) ∘
      i.castSucc.succAbove =
    (fun r : Fin (m+1) => if r.val < i.val then (0:Fin 2) else 1) := by
  funext x
  simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
    apply_ite Fin.val, Fin.val_succ]
  split_ifs <;> first | rfl | omega

lemma prism_time1 (i : Fin (m+1)) :
    (fun r : Fin (m+2) => if r.val ≤ i.val then (0:Fin 2) else 1) ∘
      i.succ.succAbove =
    (fun r : Fin (m+1) => if r.val < i.val + 1 then (0:Fin 2) else 1) := by
  funext x
  simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
    apply_ite Fin.val, Fin.val_succ]
  split_ifs <;> first | rfl | omega

lemma prism_sum (R : Fin (m+2) → Fin (m+3) → ℚ) (B : ℕ → ℚ)
    (A : Fin (m+2) → Fin (m+1) → ℚ)
    (row : ∀ i, ∑ r, R i r = 0)
    (a : ∀ i, R i i.castSucc = B i.val) (b : ∀ i, R i i.succ = - B (i.val+1))
    (cross : ∀ i k, R (i.succAbove k) ((i.succAbove k).castSucc.succAbove i) = - A i k) :
    B 0 - B (m+2) = ∑ i, ∑ k, A i k := by
  have he : (∑ i, ∑ r, R i r) = 0 := by simp [row]
  have hrow (i : Fin (m+2)) :
      ∑ r, R i r = B i.val + ∑ k, R i (i.castSucc.succAbove k) := by
    rw [Fin.sum_univ_succAbove (R i) i.castSucc, a]
  simp_rw [hrow] at he
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i k => R i (i.castSucc.succAbove k))] at he
  have hcol (k : Fin (m+2)) :
      ∑ i, R i (i.castSucc.succAbove k) = -B (k.val+1) - ∑ j, A k j := by
    rw [Fin.sum_univ_succAbove (fun i => R i (i.castSucc.succAbove k)) k,
      Fin.succAbove_castSucc_of_le k k le_rfl, b]
    simp only [cross, Finset.sum_neg_distrib, sub_eq_add_neg]
  simp_rw [hcol] at he
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Fin.sum_univ_succ (fun i : Fin (m+2) => B i.val),
    Fin.sum_univ_castSucc (fun i : Fin (m+2) => B (i.val+1))] at he
  simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last] at he
  exact sub_eq_zero.mp (show (B 0 - B (m+2)) - (∑ i, ∑ k, A i k) = 0 by
    rw [← he]; ring)

set_option maxHeartbeats 1000000 in
lemma prism_from_faces
    (v : (Fin (m+2) → Fin (m+2)) → (Fin (m+2) → Fin 2) → ℚ)
    (h : ∀ (f : Fin (m+3) → Fin (m+2)) (u : Fin (m+3) → Fin 2),
      ∑ r : Fin (m+3), (-1:ℚ)^r.val * v (f ∘ r.succAbove) (u ∘ r.succAbove) = 0) :
    v id (fun _ => 1) - v id (fun _ => 0) =
      ∑ i : Fin (m+2), (-1:ℚ)^i.val * ∑ k : Fin (m+1), (-1:ℚ)^k.val *
        v (i.succAbove ∘ k.predAbove) (fun r => if r.val ≤ k.val then 0 else 1) := by
  let R := fun (i : Fin (m+2)) (r : Fin (m+3)) => (-1:ℚ)^(i.val+r.val) *
    v (i.predAbove ∘ r.succAbove)
      ((fun l : Fin (m+3) => if l.val ≤ i.val then (0:Fin 2) else 1) ∘ r.succAbove)
  let B := fun j : ℕ => v id (fun r => if r.val < j then 0 else 1)
  let A := fun (i : Fin (m+2)) (k : Fin (m+1)) => (-1:ℚ)^(i.val+k.val) *
    v (i.succAbove ∘ k.predAbove) (fun r => if r.val ≤ k.val then 0 else 1)
  have eq : B 0 - B (m+2) = ∑ i, ∑ k, A i k := by
    apply prism_sum R
    · intro i
      simp only [R, pow_add, mul_assoc, ← Finset.mul_sum, h, mul_zero]
    · intro i
      simp only [R, Fin.val_castSucc, repeated_first, prism_time0, B, ← two_mul,
        pow_mul, neg_one_sq, one_pow, one_mul]
    · intro i
      simp only [R, Fin.val_succ, repeated_last, prism_time1, B, ← add_assoc,
        ← two_mul, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]
    · intro i k
      simp only [R, A, repeated_after_omission, omitted_side, omitted_parity, pow_succ]
      ring
  have b0 : B 0 = v id (fun _ => 1) := by simp [B]
  have b1 : B (m+2) = v id (fun _ => 0) := by
    unfold B
    congr 1
    funext r
    exact if_pos r.isLt
  rw [b0, b1] at eq
  rw [eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  simp only [A, pow_add, mul_assoc]

end CylinderSigns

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

lemma cap_zero
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (d : t+p=j) (α : Chain p E →ₗ[ℚ] ℚ)
    {A : Set E} {c : Chain j E} (hs : ChainIn A c)
    (hα : ∀ b, ChainIn A b → α b = 0) :
    C₀ p t d α c = 0 := by
  rw [← atom_decomp c,map_sum]
  apply Finset.sum_eq_zero
  intro s h
  rw [map_smul,hc,hα _ (single_in _ ?_),zero_smul,smul_zero]
  rw [hf]
  exact fun x => hs s (Finsupp.mem_support_iff.mp h) _

lemma cap_cycle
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
    (α : Chain 2 E →ₗ[ℚ] ℚ) {A : Set E}
    (hα : ∀ b, ChainIn A b → α (boundary 2 b) = 0)
    {c : Chain (t+2) E} (hs : ChainIn A c) (z : IsCycle c) :
    IsCycle (C₀ 2 t rfl α c) := by
  cases t with
  | zero => trivial
  | succ t =>
    change boundary t _ = 0
    have e := cap_boundary hf hb hc (show t+2=t+2 from rfl) α c
    change boundary (t+2) c = 0 at z
    rw [z,map_zero,cap_zero hf hc _ _ hs hα, zero_add] at e
    simpa using e.symm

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

/-- Cancellation of the twelve oriented facets in the triangular prism. -/
lemma prism_facets (v : (Fin 3 → Fin 3) → (Fin 3 → Fin 2) → ℚ)
    (h : ∀ (f : Fin 4 → Fin 3) (u : Fin 4 → Fin 2),
      ∑ i : Fin 4, (-1:ℚ)^i.val * v (f ∘ i.succAbove) (u ∘ i.succAbove) = 0) :
    v id (fun _ => 1) - v id (fun _ => 0) =
      ∑ i : Fin 3, (-1:ℚ)^i.val *
        (v (i.succAbove ∘ ![0,0,1]) ![0,1,1] - v (i.succAbove ∘ ![0,1,1]) ![0,0,1]) := by
  have h0 := h ![0,0,1,2] ![0,1,1,1]
  have h1 := h ![0,1,1,2] ![0,0,1,1]
  have h2 := h ![0,1,2,2] ![0,0,0,1]
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_four] at h0 h1 h2
  let w (a b c : Fin 3) (x y z : Fin 2) := v ![a,b,c] ![x,y,z]
  have expand (f : Fin 3 → Fin 3) (u : Fin 3 → Fin 2) :
      v f u = w (f 0) (f 1) (f 2) (u 0) (u 1) (u 2) := by
    unfold w
    congr 1 <;> funext i <;> fin_cases i <;> rfl
  simp only [expand] at h0 h1 h2 ⊢
  norm_num at h0 h1 h2 ⊢
  linarith!

/-- Pullbacks of a 2-cocycle by maps homotopic just on D differ there by a
coboundary. No continuity of the homotopy over the exceptional set is assumed. -/
lemma local_prism {D : Set E} {P : Set G} (F J : C(E,G))
    (K : C((↥D) × ℝ, G)) (hk : ∀ x t, K (x,t) ∈ P)
    (h0 : ∀ x, K (x,0) = F x.val) (h1 : ∀ x, K (x,1) = J x.val)
    (α : Chain 2 G →ₗ[ℚ] ℚ) (hα : ∀ b, ChainIn P b → α (boundary 2 b) = 0) :
    ∃ β : Chain 1 E →ₗ[ℚ] ℚ, ∀ s : Simplex 2 E, (∀ x, s x ∈ D) →
      α (Finsupp.single (J.comp s) 1) - α (Finsupp.single (F.comp s) 1) =
        β (boundary 1 (Finsupp.single s 1)) := by
  classical
  let T : ∀ {r k : ℕ} (s : Simplex r E), (∀ x, s x ∈ D) →
      (Fin (k+1) → Fin (r+1)) → (Fin (k+1) → Fin 2) → Simplex k G :=
    fun {r k} s hs f u =>
      ⟨fun y => K (⟨s (_root_.stdSimplex.map f y), hs _⟩, (_root_.stdSimplex.map u y).val 1),
        K.continuous.comp (((s.continuous.comp (_root_.stdSimplex.continuous_map f)).subtype_mk _).prodMk
          ((continuous_apply 1).comp (continuous_subtype_val.comp (_root_.stdSimplex.continuous_map u))))⟩
  let val := fun (s : Simplex 1 E) => if hs : ∀ x, s x ∈ D then
      α (Finsupp.single (T s hs ![0,0,1] ![0,1,1]) 1) -
        α (Finsupp.single (T s hs ![0,1,1] ![0,0,1]) 1)
    else 0
  refine ⟨Finsupp.linearCombination ℚ val, ?_⟩
  intro s hs
  let v := fun (f : Fin 3 → Fin 3) (u : Fin 3 → Fin 2) =>
    α (Finsupp.single (T s hs f u) 1)
  have h : ∀ (f : Fin 4 → Fin 3) (u : Fin 4 → Fin 2),
      ∑ i : Fin 4, (-1:ℚ)^i.val * v (f ∘ i.succAbove) (u ∘ i.succAbove) = 0 := by
    intro f u
    have e := hα _ (single_in (T s hs f u) (fun x => hk _ _))
    rw [boundary_atom,map_sum] at e
    rw [← e]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul]
    have hface : simplexFace (T s hs f u) i =
        T s hs (f ∘ i.succAbove) (u ∘ i.succAbove) := by
      apply ContinuousMap.ext
      intro x
      simp only [T,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
        _root_.stdSimplex.map_comp_apply]
    rw [hface]
  have top : T s hs id (fun _ => 1) = J.comp s := by
    apply ContinuousMap.ext
    intro x
    have e : (_root_.stdSimplex.map (fun _ : Fin 3 => (1 : Fin 2)) x).val 1 = 1 := by
      simp [_root_.stdSimplex.map,FunOnFinite.linearMap_apply_apply,_root_.stdSimplex.sum_eq_one]
    simp only [T,ContinuousMap.coe_mk,ContinuousMap.comp_apply,_root_.stdSimplex.map_id_apply,e,h1]
  have bot : T s hs id (fun _ => 0) = F.comp s := by
    apply ContinuousMap.ext
    intro x
    have e : (_root_.stdSimplex.map (fun _ : Fin 3 => (0 : Fin 2)) x).val 1 = 0 := by
      simp [_root_.stdSimplex.map,FunOnFinite.linearMap_apply_apply]
    simp only [T,ContinuousMap.coe_mk,ContinuousMap.comp_apply,_root_.stdSimplex.map_id_apply,e,h0]
  rw [← top,← bot,boundary_atom,map_sum]
  refine (prism_facets v h).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  have hi : ∀ x, simplexFace s i x ∈ D := fun x => hs _
  have ef (f : Fin 3 → Fin 2) (u : Fin 3 → Fin 2) :
      T (simplexFace s i) hi f u = T s hs (i.succAbove ∘ f) u := by
    apply ContinuousMap.ext
    intro x
    simp only [T,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      _root_.stdSimplex.map_comp_apply]
  rw [map_smul,Finsupp.linearCombination_single,one_smul,smul_eq_mul]
  simp only [val,dif_pos hi,ef,v]

theorem projPt_smul (z : Fin (n+1) → ℂ) {c : ℂ} (hc : c ≠ 0) :
    projPt (fun i ↦ c * z i) = projPt z := by
  by_cases hz : z = 0
  · subst z
    exact congrArg projPt (funext fun i => mul_zero c)
  have hn : (fun i => c * z i) ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    exact fun eq => mul_ne_zero hc hi (congrFun eq i)
  exact (projPt_eq_iff hn hz).mpr ⟨c,hc,fun _ => rfl⟩

lemma projector_continuous {z : Fin (n+1) → ℂ} (hz : z ≠ 0) :
    ContinuousAt projPt z := by
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ => (continuous_apply i).mul (continuous_apply i).star)).continuousAt
    (sum_mul_star_ne_zero hz)

/-- A linear projection is homotopic to inclusion off its center. Work in
the projector model. A nonzero column provides a local continuous lift. -/
lemma projection_path {D : Set E} (F J : C(E,HSpace n))
    (R : (Fin (n+1) → ℂ) →ₗ[ℂ] (Fin (n+1) → ℂ)) (hR : ∀ z, R (R z) = R z)
    (h : ∀ x ∈ D, ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = F x ∧
      R z ≠ 0 ∧ projPt (R z) = J x) :
    ∃ K : C((↥D) × ℝ, HSpace n), (∀ x a, K (x,a) ∈
      {x : HSpace n | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x}) ∧
      (∀ x, K (x,0) = F x.val) ∧ ∀ x, K (x,1) = J x.val := by
  classical
  choose z hz hf hn hj using fun x : D => h x.val x.property
  let L := fun (t : ℝ) (w : Fin (n+1) → ℂ) => (1-(t:ℂ)) • w + (t:ℂ) • R w
  have Lne (x : D) (t : ℝ) : L t (z x) ≠ 0 := by
    intro he
    have he' := congrArg R he
    simp only [L,map_add,map_smul,hR,map_zero,← add_smul,sub_add_cancel,one_smul] at he'
    exact hn x he'
  let H := fun y : (↥D) × ℝ => projPt (L y.2 (z y.1))
  have hH : Continuous H := by
    apply continuous_iff_continuousAt.mpr
    intro y
    obtain ⟨i,hi⟩ : ∃ i, z y.1 i ≠ 0 := by
      by_contra! he
      exact hz y.1 (funext he)
    let col := fun w : (↥D) × ℝ => fun j => F w.1.val (j,i)
    have hc : Continuous col := continuous_pi fun j =>
      (continuous_apply (j,i)).comp (F.continuous.comp (continuous_subtype_val.comp continuous_fst))
    let a := fun x : D => star (z x i) / (∑ j, z x j * star (z x j))
    have eq (w : (↥D) × ℝ) : col w = a w.1 • z w.1 := by
      funext j
      simp only [col,← hf,projPt,a,Pi.smul_apply,smul_eq_mul]
      ring
    have nc : col y ≠ 0 := by
      rw [eq]
      exact smul_ne_zero (div_ne_zero (star_ne_zero.mpr hi) (sum_mul_star_ne_zero (hz _))) (hz _)
    have fit (w : (↥D) × ℝ) (hw : col w ≠ 0) :
        L w.2 (col w) = a w.1 • L w.2 (z w.1) ∧ a w.1 ≠ 0 := by
      rw [eq] at hw ⊢
      refine ⟨?_,left_ne_zero_of_smul hw⟩
      simp only [L,map_smul,smul_add]
      rw [smul_comm (1-(w.2:ℂ)) (a w.1),smul_comm (w.2:ℂ) (a w.1)]
    have nl : L y.2 (col y) ≠ 0 := by
      rw [(fit y nc).1]
      exact smul_ne_zero (fit y nc).2 (Lne _ _)
    have cl : Continuous (fun w : (↥D) × ℝ => L w.2 (col w)) := by
      have ct : Continuous (fun w : (↥D) × ℝ => (w.2:ℂ)) :=
        Complex.continuous_ofReal.comp continuous_snd
      exact ((continuous_const.sub ct).smul hc).add (ct.smul (R.continuous_of_finiteDimensional.comp hc))
    apply ((projector_continuous nl).comp (f := fun w : (↥D) × ℝ => L w.2 (col w)) cl.continuousAt).congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually_ne nc] with w hw
    exact (congrArg projPt (fit w hw).1 |>.trans (projPt_smul _ (fit w hw).2)).symm
  refine ⟨⟨H,hH⟩,fun x t => ⟨_,Lne x t,rfl⟩,?_,?_⟩
  · intro x
    simpa [H,L] using hf x
  · intro x
    simpa [H,L] using hj x

lemma ambient_projective {X : Set (HSpace n)} (hX : ProjAlg n X) :
    X ⊆ {x : HSpace n | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} := by
  obtain ⟨_,_,h⟩ := hX
  intro x hx
  obtain ⟨z,hz,he,_⟩ := (h x).mp hx
  exact ⟨z,hz,he⟩

/-- The pullback to a point may be nonzero as a cochain on unnormalized
singular chains. The constant 1-cochain corrects that term. -/
lemma constant_primitive (x : E) (α : Chain 2 E →ₗ[ℚ] ℚ) :
    ∃ K : Chain 1 E →ₗ[ℚ] ℚ, ∀ s : Simplex 2 E,
      K (boundary 1 (Finsupp.single s 1)) =
        α (Finsupp.single ((ContinuousMap.const E x).comp s) 1) := by
  let a := α (Finsupp.single (ContinuousMap.const (BarySimplex 2) x) 1)
  let K := Finsupp.linearCombination ℚ (fun _ : Simplex 1 E => a)
  refine ⟨K,fun s => ?_⟩
  change K (boundary 1 (Finsupp.single s 1)) = a
  rw [boundary_atom,map_sum]
  simp [K,Fin.sum_univ_succ,Finsupp.linearCombination_single]

lemma open_affine (l : Fin (n+1) → ℂ) :
    IsOpen {x : HSpace n | ∃ i, ∑ j, l j * x (j,i) ≠ 0} := by
  simp only [Set.ofPred_exists]
  exact isOpen_iUnion fun i => isOpen_ne_fun
    (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply (j,i)))
    continuous_const

lemma affine_coord (l z : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    (∑ j, l j * projPt z (j,i)) =
      ((∑ j, l j * z j) * star (z i)) / (∑ j, z j * star (z j)) := by
  simp only [projPt,Finset.sum_mul,Finset.sum_div,mul_div_assoc',mul_assoc]

lemma affine_iff (l z : Fin (n+1) → ℂ) (hz : z ≠ 0) :
    (∃ i, ∑ j, l j * projPt z (j,i) ≠ 0) ↔ (∑ j, l j * z j) ≠ 0 := by
  constructor
  · rintro ⟨i,hi⟩ h
    exact hi (by rw [affine_coord,h,zero_mul,zero_div])
  · intro h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    refine ⟨i,?_⟩
    rw [affine_coord]
    exact div_ne_zero (mul_ne_zero h (star_ne_zero.mpr hi)) (sum_mul_star_ne_zero hz)

/-- Contract the affine complement in projective space itself. A linear
form identically zero is permitted and gives an empty complement. -/
lemma chart_primitive (l : Fin (n+1) → ℂ) (α : Chain 2 (HSpace n) →ₗ[ℚ] ℚ)
    (hα : ∀ b, ChainIn {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} b →
      α (boundary 2 b) = 0) :
    ∃ β : Chain 1 (HSpace n) →ₗ[ℚ] ℚ, ∀ s : Simplex 2 (HSpace n),
      (∀ x, ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = s x ∧ (∑ j, l j * z j) ≠ 0) →
      α (Finsupp.single s 1) = β (boundary 1 (Finsupp.single s 1)) := by
  let D := {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧ (∑ j, l j * z j) ≠ 0}
  rcases D.eq_empty_or_nonempty with he | ⟨_,u,_,_,hu⟩
  · refine ⟨0,fun s hs => ?_⟩
    have ht : s (_root_.stdSimplex.vertex 0) ∈ D := hs _
    rw [he] at ht
    exact ht.elim
  let A : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ := ∑ j, l j • LinearMap.proj j
  have eA (z) : A z = ∑ j, l j * z j := by
    simp [A,LinearMap.sum_apply]
  have au : A u ≠ 0 := by rwa [eA]
  have un : u ≠ 0 := fun h => au (by rw [h,map_zero])
  let R : (Fin (n+1) → ℂ) →ₗ[ℂ] (Fin (n+1) → ℂ) := ((A u)⁻¹ • A).smulRight u
  have eR (z) : R z = ((A u)⁻¹ * A z) • u := rfl
  have rr (z) : R (R z) = R z := by
    rw [eR (R z),eR z,map_smul,smul_eq_mul]
    congr 1
    field_simp
  let F := ContinuousMap.id (HSpace n)
  let J := ContinuousMap.const (HSpace n) (projPt u)
  obtain ⟨H,hH,h0,h1⟩ := projection_path (D := D) F J R rr (by
    rintro _ ⟨z,hz,rfl,hl⟩
    have hn : (A u)⁻¹ * A z ≠ 0 := mul_ne_zero (inv_ne_zero au) (by rwa [eA])
    refine ⟨z,hz,rfl,?_,?_⟩
    · rw [eR]
      exact smul_ne_zero hn un
    · rw [eR]
      exact projPt_smul _ hn)
  obtain ⟨β,hβ⟩ := local_prism F J H hH h0 h1 α hα
  obtain ⟨K,hK⟩ := constant_primitive (projPt u) α
  refine ⟨K-β,fun s hs => ?_⟩
  rw [LinearMap.sub_apply,hK,hβ s hs |>.symm]
  exact (sub_sub_cancel _ _).symm

-- Elementary chain facts from @matthewalbert-tech's R2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/reductions/wp-hodge-conjecture.R2.lean#L67-L97 (via LTS Wiki)
theorem chainIn_add {j : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E} {b e : Chain j E}
    (hb : ChainIn X b) (he : ChainIn X e) : ChainIn X (b + e) := by
  intro s hs t
  by_cases h : b s = 0
  · have h' : e s ≠ 0 := by
      intro h'
      apply hs
      rw [Finsupp.add_apply, h, h', add_zero]
    exact he s h' t
  · exact hb s h t

theorem chainIn_mono {j : ℕ} {E : Type*} [TopologicalSpace E] {X Z : Set E} {b : Chain j E}
    (h : X ⊆ Z) (hb : ChainIn X b) : ChainIn Z b := fun s hs t => h (hb s hs t)

section Basic
variable {E : Type*} [TopologicalSpace E]

theorem chainIn_zero' {k : ℕ} (X : Set E) : ChainIn X (0 : Chain k E) := by
  intro s hs
  exact absurd rfl hs

end Basic

lemma scale_in {n r : ℕ} {X : Set (HSpace n)} {a : Chain r (HSpace n)}
    (q : ℚ) (ha : ChainIn X a) : ChainIn X (q • a) := by
  intro s hs
  apply ha
  intro h
  exact hs (by rw [Finsupp.smul_apply, h, smul_zero])

lemma sub_cycles {a b : Chain j E} (ha : IsCycle a) (hb : IsCycle b) :
    IsCycle (a-b) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j a = 0 at ha
    change boundary j b = 0 at hb
    change boundary j _ = 0
    rw [map_sub,ha,hb,sub_zero]

lemma boundary_cycle (c : Chain (j+1) E) : IsCycle (boundary j c) := by
  cases j with
  | zero => trivial
  | succ j => exact boundary_boundary c

open CylinderSigns

set_option maxHeartbeats 2400000 in
lemma contract_cocycle {Z D Y : Set E}
    (K : C((↥D) × ℝ,E)) (hk : ∀ x t, K (x,t) ∈ Z)
    (h0 : ∀ x, K (x,0) = x.val) (h1 : ∀ x, K (x,1) ∈ Y)
    (L : Chain j E →ₗ[ℚ] ℚ) (hl : ∀ b, ChainIn Z b → L (boundary j b) = 0)
    (hz : ∀ a, ChainIn Y a → L a = 0) :
    ∀ c, ChainIn D c → IsCycle c → L c = 0 := by
  classical
  let T : ∀ {r k : ℕ} (s : Simplex r E), (∀ x, s x ∈ D) →
      (Fin (k+1) → Fin (r+1)) → (Fin (k+1) → Fin 2) → Simplex k E :=
    fun {r k} s hs f u =>
      ⟨fun y => K (⟨s (_root_.stdSimplex.map f y), hs _⟩, (_root_.stdSimplex.map u y).val 1),
        K.continuous.comp (((s.continuous.comp (_root_.stdSimplex.continuous_map f)).subtype_mk _).prodMk
          ((continuous_apply 1).comp (continuous_subtype_val.comp (_root_.stdSimplex.continuous_map u))))⟩
  have law (s : Simplex j E) (hs : ∀ x, s x ∈ D)
      (f : Fin (j+2) → Fin (j+1)) (u : Fin (j+2) → Fin 2) :
      ∑ i : Fin (j+2), (-1:ℚ)^i.val *
        L (Finsupp.single (T s hs (f ∘ i.succAbove) (u ∘ i.succAbove)) 1) = 0 := by
    have e := hl _ (single_in (T s hs f u) (fun x => hk _ _))
    rw [boundary_atom, map_sum] at e
    rw [← e]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul]
    have hface : simplexFace (T s hs f u) i =
        T s hs (f ∘ i.succAbove) (u ∘ i.succAbove) := by
      apply ContinuousMap.ext
      intro x
      simp only [T,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
        _root_.stdSimplex.map_comp_apply]
    rw [hface]
  have top (s : Simplex j E) (hs : ∀ x, s x ∈ D) :
      L (Finsupp.single (T s hs id (fun _ => 1)) 1) = 0 := by
    apply hz
    apply single_in
    intro x
    have e : (_root_.stdSimplex.map (fun _ : Fin (j+1) => (1 : Fin 2)) x).val 1 = 1 := by
      simp [_root_.stdSimplex.map, FunOnFinite.linearMap_apply_apply, _root_.stdSimplex.sum_eq_one]
    simp only [T, ContinuousMap.coe_mk, _root_.stdSimplex.map_id_apply, e]
    exact h1 _
  have bot (s : Simplex j E) (hs : ∀ x, s x ∈ D) :
      T s hs id (fun _ => 0) = s := by
    apply ContinuousMap.ext
    intro x
    have e : (_root_.stdSimplex.map (fun _ : Fin (j+1) => (0 : Fin 2)) x).val 1 = 0 := by
      simp [_root_.stdSimplex.map,FunOnFinite.linearMap_apply_apply]
    simp only [T, ContinuousMap.coe_mk, _root_.stdSimplex.map_id_apply, e, h0]
  cases j with
  | zero =>
    intro c hc _
    suffices L c = (0 : Chain 0 E →ₗ[ℚ] ℚ) c from this
    apply on_eq
    intro s hs
    have h := law s (hc s hs) (fun _ => 0) id
    have e₁ : (id : Fin 2 → Fin 2) ∘ (0 : Fin 2).succAbove =
        (fun _ : Fin 1 => (1:Fin 2)) := by
      funext p
      rw [Subsingleton.elim p 0]
      rfl
    have e₀ : (id : Fin 2 → Fin 2) ∘ (1 : Fin 2).succAbove =
        (fun _ : Fin 1 => (0:Fin 2)) := by
      funext p
      rw [Subsingleton.elim p 0]
      rfl
    have ef (i : Fin 2) : (fun _ : Fin 2 => (0:Fin 1)) ∘ i.succAbove = id :=
      Subsingleton.elim _ _
    rw [Fin.sum_univ_two, e₁, e₀, ef, ef, top, bot] at h
    simpa using h
  | succ m =>
    let val := fun (s : Simplex m E) => if hs : ∀ x, s x ∈ D then
      ∑ k : Fin (m+1), (-1:ℚ)^k.val *
        L (Finsupp.single (T s hs k.predAbove
          (fun r => if r.val ≤ k.val then 0 else 1)) 1)
      else 0
    let β := Finsupp.linearCombination ℚ val
    intro c hc zc
    have eq : (-L) c = (β.comp (boundary m)) c := by
      apply on_eq
      intro s hs
      have h := hc s hs
      let v := fun (f : Fin (m+2) → Fin (m+2)) (u : Fin (m+2) → Fin 2) =>
        L (Finsupp.single (T s h f u) 1)
      have ev := prism_from_faces v (law s h)
      have left : -L (Finsupp.single s 1) = v id (fun _ => 1) - v id (fun _ => 0) := by
        unfold v
        rw [top, bot, zero_sub]
      rw [LinearMap.neg_apply, left, ev, LinearMap.comp_apply, boundary_atom, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hi : ∀ x, simplexFace s i x ∈ D := fun x => h _
      have ef (f : Fin (m+2) → Fin (m+1)) (u : Fin (m+2) → Fin 2) :
          T (simplexFace s i) hi f u = T s h (i.succAbove ∘ f) u := by
        apply ContinuousMap.ext
        intro x
        simp only [T,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
          _root_.stdSimplex.map_comp_apply]
      simp only [β, map_smul, Finsupp.linearCombination_single, one_mul, smul_eq_mul,
        val, dif_pos hi, ef, v]
    change boundary m c = 0 at zc
    rw [LinearMap.comp_apply, zc, map_zero, LinearMap.neg_apply] at eq
    exact neg_eq_zero.mp eq

/-- Any class carried arbitrarily close to T is carried on T. We separate
using the sum of all chains in T and the boundaries in X. The representative
thus obtained is automatically a cycle. -/
lemma from_neighborhoods (tame : H3) {X T : Set (HSpace n)}
    (hX : SmoothProj n d X) (sub : T ⊆ X) (alg : ProjAlg n T)
    {c : Chain j (HSpace n)} (zc : IsCycle c)
    (near : ∀ V, IsOpen V → T ⊆ V →
      ∃ a : Chain j (HSpace n), ChainIn (X ∩ V) a ∧ IsCycle a ∧
        ∃ b, ChainIn X b ∧ boundary j b = c-a) :
    ∃ a : Chain j (HSpace n), ChainIn T a ∧ IsCycle a ∧
        ∃ b, ChainIn X b ∧ boundary j b = c-a := by
  let W : Submodule ℚ (Chain j (HSpace n)) :=
    { carrier := {v | ∃ a : Chain j (HSpace n), ChainIn T a ∧
        ∃ b, ChainIn X b ∧ boundary j b = v-a}
      zero_mem' := ⟨0,chainIn_zero' _,0,chainIn_zero' _,by rw [map_zero,sub_zero]⟩
      add_mem' := by
        rintro v w ⟨a,ha,b,hb,eb⟩ ⟨u,hu,f,hf,ef⟩
        refine ⟨a+u,chainIn_add ha hu,b+f,chainIn_add hb hf,?_⟩
        rw [map_add,eb,ef]
        abel
      smul_mem' := by
        rintro q v ⟨a,ha,b,hb,eb⟩
        exact ⟨q • a,scale_in q ha,q • b,scale_in q hb,by rw [map_smul,eb,smul_sub]⟩ }
  have hc : c ∈ W := by
    by_contra hn
    obtain ⟨L,nz,hL⟩ := Submodule.exists_le_ker_of_notMem hn
    have closed (b) (hb : ChainIn X b) : L (boundary j b) = 0 :=
      hL ⟨0,chainIn_zero' _,b,hb,(sub_zero _).symm⟩
    have trivial (a) (ha : ChainIn T a) : L a = 0 :=
      hL ⟨a,ha,0,chainIn_zero' _,by rw [map_zero,sub_self]⟩
    obtain ⟨V,K,vo,hV,hk,h0,h1⟩ := tame n d X hX T sub alg
    have h := contract_cocycle K hk h0 h1 L closed trivial
    obtain ⟨a,ha,za,b,hb,eb⟩ := near V vo hV
    have eq := closed b hb
    rw [eb,map_sub,h a ha za,sub_zero] at eq
    exact nz eq
  obtain ⟨a,ha,b,hb,eb⟩ := hc
  refine ⟨a,ha,?_,b,hb,eb⟩
  have eq : c-boundary j b = a := by rw [eb,sub_sub_cancel]
  exact eq ▸ sub_cycles zc (boundary_cycle b)

/-- Cutting commutes with taking homologous representatives. -/
lemma cap_filling
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb' : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    {A : Set E} (α : Chain 2 E →ₗ[ℚ] ℚ)
    (closed : ∀ b, ChainIn A b → α (boundary 2 b) = 0)
    {u v : Chain (t+2) E} {b : Chain (t+2+1) E} (hb : ChainIn A b)
    (eb : boundary (t+2) b = u-v) :
    ChainIn A (C₀ 2 (t+1) rfl α b) ∧
      boundary t (C₀ 2 (t+1) rfl α b) = C₀ 2 t rfl α u - C₀ 2 t rfl α v := by
  refine ⟨cap_in hb' hc _ α hb,?_⟩
  have eq := cap_boundary hf hb' hc (show t+2=t+2 from rfl) α b
  rw [eb,map_sub,cap_zero hf hc _ _ hb closed,zero_add] at eq
  simpa using eq.symm

/-- On a sufficiently fine representative, the correction vanishes
simplex by simplex away from the hyperplane. The remaining back faces
are carried in the chosen neighborhood. -/
lemma near_cut (small : H2)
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
    {X Y : Set (HSpace n)} (sub : Y ⊆ X) (alg : ProjAlg n Y)
    (l : Fin (n+1) → ℂ) (α : Chain 2 (HSpace n) →ₗ[ℚ] ℚ)
    (hα : ∀ b, ChainIn {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} b →
      α (boundary 2 b) = 0)
    {a : Chain (t+2) (HSpace n)} (ha : ChainIn Y a) (za : IsCycle a)
    (V : Set (HSpace n)) (vo : IsOpen V)
    (hV : {x ∈ Y | ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z = x →
      ∑ j, l j * z j = 0} ⊆ V) :
    ∃ v : Chain t (HSpace n), ChainIn (X ∩ V) v ∧ IsCycle v ∧
      ∃ b, ChainIn X b ∧ boundary t b = C₀ 2 t rfl α a - v := by
  let U := {x : HSpace n | ∃ i, ∑ j, l j * x (j,i) ≠ 0}
  have cover : Y ⊆ U ∪ V := by
    intro x hx
    by_cases he : x ∈ U
    · exact Or.inl he
    refine Or.inr (hV ⟨hx,?_⟩)
    rintro z hz rfl
    exact Classical.byContradiction fun hn => he ((affine_iff l z hz).mpr hn)
  obtain ⟨u,hu,zu,hsub,b,hb',eb⟩ := small _ Y U V (open_affine l) vo cover _ a ha za
  have closed (b) (h : ChainIn Y b) := hα b (chainIn_mono (ambient_projective alg) h)
  obtain ⟨K,hK⟩ := chart_primitive l α hα
  let e := C₀ 1 (t+1) rfl K u
  have hcorr : ChainIn Y e := cap_in hb hc _ _ hu
  have ecorr : boundary t e = C₀ 2 t rfl (K.comp (boundary 1)) u :=
    cap_coboundary hf hb hc K zu
  obtain ⟨hf',ef⟩ := cap_filling hf hb hc α closed hb' eb
  refine ⟨C₀ 2 t rfl α u - boundary t e,?_,
    sub_cycles (cap_cycle hf hb hc α closed hu zu) (boundary_cycle e),
    C₀ 2 (t+1) rfl α b + e,chainIn_mono sub (chainIn_add hf' hcorr),?_⟩
  · rw [ecorr]
    refine linear_in (C₀ 2 t rfl α - C₀ 2 t rfl (K.comp (boundary 1))) u ?_
    intro s hs
    simp only [LinearMap.sub_apply,hc,LinearMap.comp_apply,← sub_smul]
    rcases hsub s hs with h | h
    · have hd (x) : ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = fr 2 t rfl s x ∧
          (∑ j, l j * z j) ≠ 0 := by
        rw [hf]
        let v := _root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin (t+3))) x
        obtain ⟨z,hz,he⟩ := ambient_projective alg (hu s hs v)
        have hv := h v
        rw [← he] at hv
        exact ⟨z,hz,he,(affine_iff l z hz).mp hv⟩
      rw [hK _ hd,sub_self,zero_smul]
      exact chainIn_zero' _
    · intro r hr
      rw [Finsupp.smul_apply] at hr
      refine single_in _ ?_ r (right_ne_zero_of_smul hr)
      rw [hb]
      exact fun x => ⟨sub (hu s hs _),h _⟩
  · rw [map_add,ef]
    abel

/-- No dimension or position hypotheses on Y or on the linear form. -/
lemma local_cut (small : H2) (tame : H3)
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
    {X Y : Set (HSpace n)} (hX : SmoothProj n d X)
    (sub : Y ⊆ X) (alg : ProjAlg n Y)
    (l : Fin (n+1) → ℂ) (α : Chain 2 (HSpace n) →ₗ[ℚ] ℚ)
    (hα : ∀ b, ChainIn {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} b →
      α (boundary 2 b) = 0)
    {a : Chain (t+2) (HSpace n)} (ha : ChainIn Y a) (za : IsCycle a) :
    ∃ v : Chain t (HSpace n), ChainIn
      {x ∈ Y | ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z = x →
        ∑ j, l j * z j = 0} v ∧ IsCycle v ∧
      ∃ b, ChainIn X b ∧ boundary t b = C₀ 2 t rfl α a - v := by
  have closed (b) (h : ChainIn Y b) := hα b (chainIn_mono (ambient_projective alg) h)
  apply from_neighborhoods tame hX (fun _ h => sub h.1) _ (cap_cycle hf hb hc α closed ha za)
  · exact near_cut small hf hb hc sub alg l α hα ha za
  · simpa only [Fin.forall_fin_one] using projAlg_linSection alg (fun _ : Fin 1 => l)

/-- Iterate one cut at a time, from the last form to the first. The
relative representative stays in every section already imposed.
Only the fillings need to lie in X. -/
lemma iterate_cut (small : H2) (tame : H3)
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
    {X : Set (HSpace n)} (hX : SmoothProj n d X)
    (α : Chain 2 (HSpace n) →ₗ[ℚ] ℚ)
    (hα : ∀ b, ChainIn {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} b →
      α (boundary 2 b) = 0)
    (w : (i : ℕ) → Chain (2*(k+i)) (HSpace n))
    (m : ℕ) (step : ∀ i < m, ∃ b, ChainIn X b ∧ boundary (2*(k+i)) b =
      w i - C₀ 2 (2*(k+i)) rfl α (w (i+1)))
    {Y : Set (HSpace n)} (sub : Y ⊆ X) (alg : ProjAlg n Y)
    {a : Chain (2*(k+m)) (HSpace n)} (ha : ChainIn Y a) (za : IsCycle a)
    (hom : ∃ b, ChainIn X b ∧ boundary (2*(k+m)) b = w m-a)
    (L : Fin m → Fin (n+1) → ℂ) :
    ∃ v : Chain (2*k) (HSpace n), ChainIn
      {x ∈ Y | ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z = x →
        ∀ i, ∑ j, L i j * z j = 0} v ∧ IsCycle v ∧
      ∃ b, ChainIn X b ∧ boundary (2*k) b = w 0-v := by
  induction m generalizing Y with
  | zero =>
    refine ⟨a,chainIn_mono ?_ ha,za,hom⟩
    exact fun x hx => ⟨hx,fun _ _ _ i => Fin.elim0 i⟩
  | succ m ih =>
    let l := L (Fin.last m)
    let T := {x ∈ Y | ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z = x →
      ∑ j, l j * z j = 0}
    have hT : ProjAlg n T := by
      simpa only [Fin.forall_fin_one] using projAlg_linSection alg (fun _ : Fin 1 => l)
    have closed (b) (h : ChainIn X b) := hα b (chainIn_mono (ambient_projective hX.1) h)
    obtain ⟨u,hu,zu,f,hf',ef⟩ := local_cut small tame hf hb hc hX sub alg l α hα
      (t := 2*(k+m)) ha za
    obtain ⟨b,bin,eb⟩ := hom
    obtain ⟨hin,e⟩ := cap_filling hf hb hc α closed (t := 2*(k+m)) bin eb
    obtain ⟨g,hg,eg⟩ := step m m.lt_succ_self
    have eu : ∃ r, ChainIn X r ∧ boundary (2*(k+m)) r = w m-u := by
      refine ⟨g + C₀ 2 (2*(k+m)+1) rfl α b + f,
        chainIn_add (chainIn_add hg hin) hf',?_⟩
      rw [map_add,map_add,eg,e,ef]
      abel
    obtain ⟨v,hv,zv,out⟩ := ih (fun i hi => step i (by omega))
      (fun _ h => sub h.1) hT hu zu eu (fun i => L i.castSucc)
    refine ⟨v,chainIn_mono ?_ hv,zv,out⟩
    rintro x ⟨⟨hx,hx'⟩,hh⟩
    refine ⟨hx,?_⟩
    intro z hz he i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hx' z hz he
    · exact hh z hz he j

end Cap

/-- For the asserted localization the linear forms need not even extend
to an avoidance witness. Use only the prescribed prefix. -/
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R1_H3_R1.H1 := by
  intro pack small tame
  have lef := ladder_lifts pack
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
  intro n d X hX k hk c hcin sc zc pc
  let m := d-2*k
  obtain ⟨α,w,hα,e0,cl,sw,pw,links⟩ :=
    lef n d X hX k m (by omega) (by omega) c hcin sc zc pc
  have top (q : ℕ) (eq : k+m=q) :
      ∃ v : Chain (2*q) (HSpace n), ChainIn X v ∧ IsSmoothChain v ∧ IsCycle v ∧
        (∀ ω, OffDiagonalTest X d q ω → period ω v = 0) ∧
        ∀ Y, Y ⊆ X → ProjAlg n Y →
        ∀ a : Chain (2*q) (HSpace n), ChainIn Y a → IsCycle a →
        (∃ b, ChainIn X b ∧ boundary (2*q) b = v-a) →
        ∀ L : Fin m → Fin (n+1) → ℂ,
        ∃ u : Chain (2*k) (HSpace n), ChainIn
          {x ∈ Y | ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z = x →
            ∀ i, ∑ j, L i j * z j = 0} u ∧ IsCycle u ∧
            ∃ f, ChainIn X f ∧ boundary (2*k) f = c-u := by
    subst q
    refine ⟨w m,(cl m le_rfl).1,sw,(cl m le_rfl).2,pw,?_⟩
    intro Y sub alg a ha za hom L
    rw [← e0]
    exact iterate_cut small tame hf hb hc hX α hα w m links sub alg ha za hom L
  obtain ⟨v,hv,sv,zv,pv,all⟩ := top (d-k) (by omega)
  refine ⟨v,hv,sv,zv,pv,?_⟩
  intro Y sub alg a ha za hom L _
  exact all Y sub alg a ha za hom (fun i => L (Fin.castLE (by omega) i))

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R2
