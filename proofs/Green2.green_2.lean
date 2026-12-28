import FormalConjectures.GreensOpenProblems.«2»
import Mathlib

/-! # Restricted sumsets and Green's second problem

For each fixed natural k, every sufficiently large finite set A of integers
contains S of size at least (log |A|)^k with no sum of two distinct members
in A. The threshold may depend on k. The requested case is k = 100.

We use the ordered midpoint induction with degree 101 (2k+1), project
the odd parts, and transfer through the larger sign class directly to the
filtered maximum. The proof does not claim a uniform rate as k grows.
-/

-- Problem: Green2.green_2
-- Credit: @EugeneDraitsev (port, integration, and proof for the filtered maximum)
-- Mathematics: Samuel Korsky, Sum-Avoiding Subsets and a Problem of Erdős and Moser,
-- https://hexagonmath.org/abs/2612.09193v1, Theorem 1.1 (2026-12-27).
-- Source: https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/b21119fe64d2f4faabc4bfc919941d222f863674
-- Original fixed-exponent Lean argument by @NianSi-AI with Codex, same day.
-- Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
-- Modified: merged the selected P787 modules, backported from 4.36.0 to 4.33.1,
-- parameterized the ordered and transfer estimates by the exponent, removed
-- the real-set transfers and worked directly with integer subsets.
-- Statement: The Formal Conjectures Authors, 2026, Apache 2.0.
-- Source: https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66/FormalConjectures/GreensOpenProblems/2.lean
-- The reused Bohr and sampling lemmas are credited again where they are used.
-- The positive-integer reduction draws on the Beker formalization by @aliuyar1234
-- and on work by @Genbox, © 2026 Guillaume Baud and the Left to Solve contributors.
-- https://github.com/lefttosolve2/open-math-agents/pull/76
-- https://github.com/lefttosolve2/open-math-agents/pull/67851

-- Interface
section
namespace AV787

/-- Reduction to a positive density set of residues. -/
def Projection : Prop :=
  ∀ T : Finset ℤ, T.Nonempty →
    ∃ m : ℕ, 0 < m ∧ Odd m ∧ T.card ≤ m ∧
    ∃ (π : ℤ → ZMod m) (c : ℤ → Fin 2),
      m ≤ 10 * (T.image π).card ∧
      ∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T, c u = c v →
        u + v = w + w → π u + π v = π w + π w

/-- Independent sets for the ordered midpoint graph. -/
def Free {m : ℕ} (H E : Finset (ZMod m)) (f : ZMod m → ℕ) (B : Finset (ZMod m)) : Prop :=
  B ⊆ H ∧ ∀ u ∈ B, ∀ v ∈ B, u ≠ v → f u = f v →
    ∀ w : ZMod m, u + v = w + w → w ∉ E ∧ (w ∈ H → f w ≤ f u)

def OrderedBound (e : ℕ) : Prop :=
  ∀ᶠ m : ℕ in Filter.atTop, 0 < m → Odd m →
    ∀ (H : Finset (ZMod m)) (f : ZMod m → ℕ), m ≤ 10 * H.card →
      ∃ B : Finset (ZMod m), Free H ∅ f B ∧ (Real.log (m : ℝ)) ^ e ≤ (B.card : ℝ)

end AV787
end

section
noncomputable section

namespace AV787

open Finset

variable {m : ℕ}

def den (P A : Finset (ZMod m)) : ℝ := ((P ∩ A).card : ℝ) / P.card

def hits (P F : Finset (ZMod m)) (v : ZMod m) : ℝ :=
  ((P.filter fun u => ∃ w ∈ F, u + v = w + w).card : ℝ) / P.card

def DensePairs (A F : Finset (ZMod m)) (K : ℝ) : Prop :=
  ∀ W : Finset (ZMod m), W ⊆ A → K < (W.card : ℝ) →
    ∃ u ∈ W, ∃ v ∈ W, u ≠ v ∧ ∃ w ∈ F, u + v = w + w

/-- The two analytic inputs for the induction, following Korsky §§3-6.
    The level l is an upper bound on a region's complexity. -/
structure Geometry (m r : ℕ) [NeZero m] (K ε : ℝ) where
  region : Finset (ZMod m) → ℝ → Prop
  stable : Finset (ZMod m) → ℝ → Finset (ZMod m) → Prop
  start : region univ 1
  level : ∀ {P l}, region P l → 0 ≤ l
  large : ∀ {P l}, region P l → l ≤ (r : ℝ)^20 → 1 / ε ≤ (P.card : ℝ)
  stabilize : ∀ {P l H E} {δ : ℝ} {n : ℕ}, region P l → l ≤ (r : ℝ)^19 →
    1 / K^r ≤ δ → δ ≤ 1 / K → δ^3 ≤ den P H → den P E ≤ δ * den P H →
    1 ≤ n → n ≤ 2*r → ∀ A : Fin n → Finset (ZMod m), (∀ j, A j ⊆ H) →
    ∃ Q l', region Q l' ∧ l' ≤ l + (r : ℝ)^16 ∧ δ^5 ≤ den Q H ∧
      den Q E ≤ K * δ * den Q H ∧
      ∀ j, δ * den Q H ≤ den Q (A j) → stable Q l' (A j)
  split : ∀ {P l A F}, region P l → l ≤ (r : ℝ)^19 → stable P l A →
    1 / K^(9*r) ≤ den P A → den P F ≤ 2 * den P A → DensePairs A F K →
    (1 / K^5) * den P A ≤ den P F ∧
    ∀ E : Finset (ZMod m), ∃ Q : Fin r → Finset (ZMod m),
      (∀ i, ∃ l', region (Q i) l' ∧ l' ≤ l + (r : ℝ)^12) ∧
      (∀ i, 1 / K^10 ≤ den (Q i) A ∧
        den (Q i) E ≤ K^20 * (den P E + ε) / den P A) ∧
      ∀ i j, i < j → ∀ v ∈ Q j, hits (Q i) F v ≤ K^20 * den P F

def HasModels : Prop :=
  ∀ᶠ r : ℕ in Filter.atTop, ∀ (m : ℕ) [NeZero m], Odd m →
    (r : ℝ)^100 ≤ Real.log (m : ℝ) →
    Nonempty (Geometry m r ((2 : ℝ)^r) (1 / ((2 : ℝ)^r)^(r^2)))

end AV787
end
end

section
namespace AV787

open Finset

def Stable {m : ℕ} (r : ℕ) (ε : ℝ)
    (reg : Finset (ZMod m) → ℝ → Prop)
    (P : Finset (ZMod m)) (l : ℝ) (A : Finset (ZMod m)) : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (Q : ι → Finset (ZMod m)),
    (∀ i, ∃ l', reg (Q i) l' ∧ l' ≤ l + (r : ℝ)^12) →
    (∀ F, |((∑ i, den (Q i) F) / (Fintype.card ι : ℝ)) - den P F| ≤ 10 * ε) →
    (∑ i, |den (Q i) A - den P A|) / (Fintype.card ι : ℝ) ≤ den P A / 10000

def CanStabilize : Prop :=
  ∀ᶠ r : ℕ in Filter.atTop, ∀ (m : ℕ) [NeZero m]
    (reg : Finset (ZMod m) → ℝ → Prop),
    (∀ {P l}, reg P l → 0 ≤ l) →
    (∀ {P l}, reg P l → l ≤ (r : ℝ)^20 → P.Nonempty) →
    let K := (2 : ℝ)^r
    let ε := 1 / K^(r^2)
    ∀ {P l H E} {δ : ℝ} {n : ℕ}, reg P l → l ≤ (r : ℝ)^19 →
      1 / K^r ≤ δ → δ ≤ 1 / K → δ^3 ≤ den P H → den P E ≤ δ * den P H →
      1 ≤ n → n ≤ 2*r → ∀ A : Fin n → Finset (ZMod m), (∀ j, A j ⊆ H) →
      ∃ Q l', reg Q l' ∧ l' ≤ l + (r : ℝ)^16 ∧ δ^5 ≤ den Q H ∧
        den Q E ≤ K * δ * den Q H ∧
        ∀ j, δ * den Q H ≤ den Q (A j) → Stable r ε reg Q l' (A j)

end AV787
end

section
noncomputable section

namespace AV787

open Finset
open scoped Pointwise

variable {m : ℕ} [NeZero m]

def av (S : Finset (ZMod m)) (f : ZMod m → ℝ) : ℝ :=
  (∑ u ∈ S, f u) / (S.card : ℝ)

def smallShift (ε : ℝ) (B C : Finset (ZMod m)) : Prop :=
  C ⊆ B ∧ ∀ v ∈ C, ∀ f : ZMod m → ℝ, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
    |av B (fun x => f (x+v)) - av B f| ≤ ε/10

def corr (U T : Finset (ZMod m)) (v : ZMod m) : ℝ :=
  ((T.filter fun f => f - v ∈ U).card : ℝ) / T.card

/-- The geometric facts needed for the region construction. -/
structure Frame (m r : ℕ) [NeZero m] (K ε : ℝ) where
  ball : Finset (ZMod m) → ℝ → Prop
  initial : ball univ 1
  level : ∀ {D l}, ball D l → 0 ≤ l
  nonempty : ∀ {D l}, ball D l → D.Nonempty
  symmetric : ∀ {D l}, ball D l → ∀ x ∈ D, -x ∈ D
  large : ∀ {D l}, ball D l → l ≤ (r : ℝ)^20 → 1 / ε ≤ (D.card : ℝ)
  double : ∀ {D l}, ball D l → ball (D.image fun x => x+x) l
  shrink : ∀ {D l}, ball D l → l ≤ (r : ℝ)^20 →
    ∃ C l', ball C l' ∧ l' ≤ l + (r : ℝ)^4 ∧ smallShift ε D C
  concentrate : ∀ {D l U T}, ball D l → l ≤ 2*(r : ℝ)^19 →
    U.Nonempty → T.Nonempty → (U.card : ℝ) ≤ K^3 * T.card →
    1 / K^(10*r) * D.card ≤ ((D.filter fun v => 1 / K^5 ≤ corr U T v).card : ℝ) →
    ∃ W l' z, ball W l' ∧ l' ≤ l + (r : ℝ)^10 ∧ smallShift ε D W ∧
      z ∈ D + D ∧ 1 / K^9 ≤ av T (fun f => den (W.image fun w => z + f + w) U)

def Frame.reg {r : ℕ} {K ε : ℝ} (b : Frame m r K ε) (P : Finset (ZMod m)) (l : ℝ) : Prop :=
  ∃ a D, b.ball D l ∧ P = D.image (fun x => a + x)

def CanSplit : Prop :=
  ∀ᶠ r : ℕ in Filter.atTop, ∀ (m : ℕ) [NeZero m], Odd m →
    let K := (2 : ℝ)^r
    let ε := 1 / K^(r^2)
    ∀ b : Frame m r K ε,
    ∀ {P l A F}, b.reg P l → l ≤ (r : ℝ)^19 → Stable r ε b.reg P l A →
      1 / K^(9*r) ≤ den P A → den P F ≤ 2 * den P A → DensePairs A F K →
      (1 / K^5) * den P A ≤ den P F ∧
      ∀ E : Finset (ZMod m), ∃ Q : Fin r → Finset (ZMod m),
        (∀ i, ∃ l', b.reg (Q i) l' ∧ l' ≤ l + (r : ℝ)^12) ∧
        (∀ i, 1 / K^10 ≤ den (Q i) A ∧
          den (Q i) E ≤ K^20 * (den P E + ε) / den P A) ∧
        ∀ i j, i < j → ∀ v ∈ Q j, hits (Q i) F v ≤ K^20 * den P F

end AV787
end
end

section
noncomputable section
namespace AV787

open Finset
open scoped Pointwise
variable {m : ℕ} [NeZero m]

def goodSums (K : ℝ) (D C U T : Finset (ZMod m)) : Finset (ZMod m) :=
  (D + C).filter fun v => 1 / K^7 ≤ corr U T v

def pairMass (X Y S : Finset (ZMod m)) (w : ZMod m) : ℝ :=
  (((X ×ˢ Y).filter fun e => e.1 + e.2 - w ∈ S).card : ℝ) / ((X.card : ℝ) * Y.card)

def CanSift : Prop :=
  ∀ᶠ r : ℕ in Filter.atTop, ∀ (m : ℕ) [NeZero m],
    let K := (2 : ℝ)^r
    let ε := 1 / K^(r^2)
    ∀ D C U T : Finset (ZMod m), D.Nonempty → C.Nonempty → smallShift ε D C →
      U.Nonempty → T.Nonempty → (U.card : ℝ) ≤ K^3 * T.card →
      1 / K^(10*r) * D.card ≤ ((D.filter fun v => 1 / K^5 ≤ corr U T v).card : ℝ) →
      ∃ X ⊆ D, ∃ Y ⊆ C, X.Nonempty ∧ Y.Nonempty ∧
        (D.card : ℝ) ≤ K^(220*r) * X.card ∧ (C.card : ℝ) ≤ K^(220*r) * Y.card ∧
        3/4 ≤ pairMass X Y (goodSums K D C U T) 0

end AV787
end
end

section
noncomputable section
namespace AV787

def Smp (b c : ℝ) (r : ℕ) : ℕ :=
  ⌈64 * (⌈1 + Real.log (min 1 (c / b))⁻¹⌉₊ : ℕ) /
    ((((1 / 16 : ℝ) / ((1000 * r^2 : ℕ) : ℝ)) / Real.exp 1) / 2) ^ 2⌉₊

def Dim (b c : ℝ) (r : ℕ) : ℕ :=
  ⌈8 * (1 + Real.log 4 + Smp b c r * Real.log (((2 : ℝ)^r)^(250*r)))⌉₊ + 1

def HasScales : Prop :=
  ∀ᶠ r : ℕ in Filter.atTop,
    let K := (2 : ℝ)^r
    ∀ (b c : ℝ), 0 < b → 0 < c → b ≤ 2 * K^(220*r) * c →
      ((Dim b c r : ℕ) : ℝ) ≤ (r : ℝ)^9 ∧
      (1 / K^(300*r) + 2 * (1 / 2 : ℝ)^(1000*r^2)) * Real.sqrt (b/c) ≤ 1/8
end AV787
end
end

-- Bohr
/-
Ported selections from Left to Solve, Open Math Agents, Erdos787.erdos_787.variants.beker.
https://github.com/lefttosolve2/open-math-agents/blob/787a61cc524e6714023d95383d05c17d558f7c81/proofs/Erdos787.erdos_787.variants.beker.lean
Git blob 535f8227dbccbcd6f847cbb52f98db05e46fe88d.
Based on the earlier Beker formalization by @aliuyar1234, PR 67851,
including the Kelley-Meka work, plby/lean-proofs, LeanAPAP and AddCombi.
Copyright 2026 Guillaume Baud and the Left to Solve contributors, Apache License 2.0.
Changes by @NianSi-AI with Codex: selected lemmas, removed problem dependency,
adjusted imports and visibility, adapted for toolchain 4.36.0.
-/
namespace Erdos787Beker
open Finset
open scoped BigOperators Pointwise NNReal
abbrev AddCharacter (G : Type*) [AddCommGroup G] := G →+ AddCircle (1 : ℝ)
structure BohrSet (G : Type*) [AddCommGroup G] where
  frequencies : Finset (AddCharacter G)
  width : AddCharacter G → NNReal
noncomputable def uniformMass {G : Type*} [DecidableEq G] (A : Finset G) (x : G) : ℝ :=
  if x ∈ A then (#A : ℝ)⁻¹ else 0
noncomputable def massConv {G : Type*} [AddCommGroup G] [Fintype G] (f g : G → ℝ) (x : G) : ℝ :=
  ∑ y, f (x - y) * g y
theorem exists_translate_of_mass_le_conv {G : Type*} [AddCommGroup G] [Fintype G]
    (μ ν η w : G → ℝ) {C : ℝ} (hw : ∀ x, 0 ≤ w x) (hη : ∀ x, 0 ≤ η x) (hsum : ∑ x, η x = 1)
    (hdom : ∀ x, μ x ≤ C * massConv ν η x) :
    ∃ y, ∑ x, w x * μ x ≤ C * ∑ x, w x * ν (x - y) := by
  classical
  let ev (y : G) := C * ∑ x, w x * ν (x - y)
  obtain ⟨y, _, hy⟩ := exists_max_image univ ev univ_nonempty
  refine ⟨y, (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hdom x) (hw x)).trans ?_⟩
  calc ∑ x, w x * (C * massConv ν η x) = ∑ z, η z * ev z := by
        simp only [massConv, ev, mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ z, η z * ev y := sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hy z hz) (hη z)
    _ = ev y := by rw [← sum_mul, hsum, one_mul]
namespace BohrSet
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
def rank (B : BohrSet G) : ℕ := B.frequencies.card
def dilate (B : BohrSet G) (t : NNReal) : BohrSet G := ⟨B.frequencies, fun γ => t * B.width γ⟩
@[simp] lemma dilate_frequencies (B : BohrSet G) (t : NNReal) : (B.dilate t).frequencies = B.frequencies := rfl
@[simp] lemma dilate_width (B : BohrSet G) (t : NNReal) (γ : AddCharacter G) : (B.dilate t).width γ = t * B.width γ := rfl
@[simp] lemma dilate_rank (B : BohrSet G) (t : NNReal) : (B.dilate t).rank = B.rank := rfl
@[simp] lemma dilate_one (B : BohrSet G) : B.dilate 1 = B := by cases B; simp [dilate]
@[simp] lemma dilate_dilate (B : BohrSet G) (s t : NNReal) : (B.dilate s).dilate t = B.dilate (t * s) := by cases B; simp [dilate, mul_assoc]
noncomputable def carrier [Fintype G] (B : BohrSet G) : Finset G := by
  classical exact univ.filter fun x => ∀ γ ∈ B.frequencies, ‖γ x‖ ≤ (B.width γ : ℝ)
@[simp] lemma mem_carrier [Fintype G] (B : BohrSet G) (x : G) :
    x ∈ B.carrier ↔ ∀ γ ∈ B.frequencies, ‖γ x‖ ≤ (B.width γ : ℝ) := by classical simp [carrier]
lemma zero_mem [Fintype G] (B : BohrSet G) : 0 ∈ B.carrier := (mem_carrier B 0).mpr fun _ _ => by simp
lemma carrier_nonempty [Fintype G] (B : BohrSet G) : B.carrier.Nonempty := ⟨0, B.zero_mem⟩
lemma neg_mem_iff [Fintype G] {B : BohrSet G} {x : G} : -x ∈ B.carrier ↔ x ∈ B.carrier := by
  simp only [mem_carrier, map_neg, norm_neg]
lemma carrier_mono [Fintype G] {B : BohrSet G} {s t : NNReal} (h : s ≤ t) :
    (B.dilate s).carrier ⊆ (B.dilate t).carrier := fun x hx =>
  (mem_carrier _ _).mpr fun γ hγ => ((mem_carrier _ _).mp hx γ hγ).trans (by dsimp [dilate]; gcongr)
lemma add_mem_dilate [Fintype G] {B : BohrSet G} {s t : NNReal} {x y : G}
    (hx : x ∈ (B.dilate s).carrier) (hy : y ∈ (B.dilate t).carrier) : x + y ∈ (B.dilate (s + t)).carrier :=
  (mem_carrier _ _).mpr fun γ hγ => by
    rw [map_add]
    exact (norm_add_le _ _).trans ((add_le_add ((mem_carrier _ _).mp hx γ hγ) ((mem_carrier _ _).mp hy γ hγ)).trans_eq
      (by simp [dilate]; ring))
lemma sub_mem_dilate [Fintype G] {B : BohrSet G} {s t : NNReal} {x y : G}
    (hx : x ∈ (B.dilate s).carrier) (hy : y ∈ (B.dilate t).carrier) : x - y ∈ (B.dilate (s + t)).carrier := by
  rw [sub_eq_add_neg]; exact add_mem_dilate hx (neg_mem_iff.mpr hy)
noncomputable def map (B : BohrSet G) (e : G ≃+ H) : BohrSet H := by
  classical exact ⟨B.frequencies.image fun γ => γ.comp e.symm.toAddMonoidHom, fun δ => B.width (δ.comp e.toAddMonoidHom)⟩
@[simp] lemma map_width (B : BohrSet G) (e : G ≃+ H) (δ : AddCharacter H) :
    (B.map e).width δ = B.width (δ.comp e.toAddMonoidHom) := by classical simp [map]
@[simp] lemma mem_map_frequencies (B : BohrSet G) (e : G ≃+ H) (δ : AddCharacter H) :
    δ ∈ (B.map e).frequencies ↔ ∃ γ ∈ B.frequencies, γ.comp e.symm.toAddMonoidHom = δ := by classical simp [map]
@[simp] lemma rank_map (B : BohrSet G) (e : G ≃+ H) : (B.map e).rank = B.rank := by
  classical
  exact card_image_iff.mpr (fun γ _ δ _ h => by ext x; simpa using DFunLike.congr_fun h (e x))
@[simp] lemma map_mem_carrier [Fintype G] [Fintype H] (B : BohrSet G) (e : G ≃+ H) (x : G) :
    e x ∈ (B.map e).carrier ↔ x ∈ B.carrier := by
  classical
  have hw (γ : AddCharacter G) : (B.map e).width (γ.comp e.symm.toAddMonoidHom) = B.width γ :=
    (map_width B e _).trans (congrArg B.width (by ext y; simp))
  rw [mem_carrier, mem_carrier]
  constructor
  · intro hx γ hγ
    have h := hx _ ((mem_map_frequencies B e _).mpr ⟨γ, hγ, rfl⟩)
    rw [hw] at h; simpa using h
  · intro hx δ hδ
    obtain ⟨γ, hγ, rfl⟩ := (mem_map_frequencies B e δ).mp hδ
    rw [hw]; simpa using hx γ hγ
@[simp] lemma card_map [Fintype G] [Fintype H] (B : BohrSet G) (e : G ≃+ H) :
    (B.map e).carrier.card = B.carrier.card := by
  classical exact (card_bijective e e.bijective fun x => (map_mem_carrier B e x).symm).symm
noncomputable def doublingEquiv (N : ℕ) (hN : Odd N) : ZMod N ≃+ ZMod N :=
  AddEquiv.ofBijective ({ toFun := fun x => x + x, map_zero' := by simp, map_add' := fun _ _ => by abel } : ZMod N →+ ZMod N) (by
    simpa [two_mul] using IsUnit.isUnit_iff_mulLeft_bijective.mp
      ((ZMod.isUnit_iff_coprime 2 N).2 (Nat.coprime_two_left.mpr hN)))
@[simp] lemma doublingEquiv_apply (N : ℕ) (hN : Odd N) (x : ZMod N) : doublingEquiv N hN x = x + x := by simp [doublingEquiv]
def Regular [Fintype G] (B : BohrSet G) : Prop :=
  let d : ℕ := max B.rank 1
  ∀ τ : ℝ≥0, τ ≤ 1 / (100 * (d : ℝ≥0)) →
    (1 - 100 * (d : ℝ) * τ) * B.carrier.card ≤ (B.dilate (1 - τ)).carrier.card ∧
    ((B.dilate (1 + τ)).carrier.card : ℝ) ≤ (1 + 100 * (d : ℝ) * τ) * B.carrier.card
lemma regular_map [Fintype G] [Fintype H] (B : BohrSet G) (e : G ≃+ H) (hB : B.Regular) : (B.map e).Regular := by
  classical
  unfold Regular at hB ⊢; simp only [rank_map]
  intro τ hτ; have h := hB τ hτ
  have dm (t : NNReal) : (B.map e).dilate t = (B.dilate t).map e := rfl
  simpa only [dm, card_map] using h
lemma regular_translate_variation [Fintype G] [DecidableEq G] {B : BohrSet G} (hB : B.Regular) {τ : ℝ≥0}
    (hτ : τ ≤ 1 / (100 * (max B.rank 1 : ℕ) : ℝ≥0)) {t : G} (ht : t ∈ (B.dilate τ).carrier) :
    ∑ x : G, |uniformMass B.carrier (x - t) - uniformMass B.carrier x| ≤ 200 * ((max B.rank 1 : ℕ) : ℝ) * τ := by
  let d := max B.rank 1
  have hτ1 : τ ≤ 1 := hτ.trans ((div_le_one (by positivity)).mpr (by exact_mod_cast (show 1 ≤ 100 * d by omega)))
  let W := (B.dilate (1 + τ)).carrier \ (B.dilate (1 - τ)).carrier
  have hsub : ∀ x : G, |uniformMass B.carrier (x - t) - uniformMass B.carrier x| ≤
      if x ∈ W then (B.carrier.card : ℝ)⁻¹ else 0 := fun x => by
    by_cases h1 : x - t ∈ B.carrier <;> by_cases h2 : x ∈ B.carrier
    · simp [uniformMass, h1, h2]; split_ifs <;> positivity
    · have hW : x ∈ W := mem_sdiff.mpr ⟨by simpa using add_mem_dilate (by simpa using h1 : x - t ∈ (B.dilate 1).carrier) ht,
        fun hx => h2 (by simpa using carrier_mono (B := B) tsub_le_self hx)⟩
      simp [uniformMass, h1, h2, hW, abs_of_nonneg]
    · have hW : x ∈ W := mem_sdiff.mpr ⟨carrier_mono (B := B) (le_add_of_nonneg_right zero_le) (by simpa using h2),
        fun hx => h1 (by have := add_mem_dilate hx (neg_mem_iff.mpr ht); rw [tsub_add_cancel_of_le hτ1, dilate_one] at this; simpa [sub_eq_add_neg] using this)⟩
      simp [uniformMass, h1, h2, hW, abs_of_nonneg]
    · simp [uniformMass, h1, h2]; split_ifs <;> positivity
  have hsum : ∑ x : G, |uniformMass B.carrier (x - t) - uniformMass B.carrier x| ≤ (W.card : ℝ) / B.carrier.card :=
    (sum_le_sum fun x _ => hsub x).trans_eq (by simp [sum_ite_mem, div_eq_mul_inv])
  have hle : (B.dilate (1 - τ)).carrier ⊆ (B.dilate (1 + τ)).carrier :=
    carrier_mono (tsub_le_self.trans (le_add_of_nonneg_right zero_le))
  have hWcard : (W.card : ℝ) = ((B.dilate (1 + τ)).carrier.card : ℝ) - (B.dilate (1 - τ)).carrier.card := by
    rw [card_sdiff_of_subset hle, Nat.cast_sub (card_le_card hle)]
  have hBc : (0 : ℝ) < B.carrier.card := Nat.cast_pos.mpr B.carrier_nonempty.card_pos
  have jt := hB τ hτ
  refine hsum.trans ((div_le_iff₀ hBc).mpr ?_); rw [hWcard]; nlinarith [jt.1, jt.2]
noncomputable def phase (z : AddCircle (1 : ℝ)) : ℝ :=
  (QuotientAddGroup.equivIcoMod (p := (1 : ℝ)) (by norm_num) (-1 / 2) z).1
@[simp] lemma coe_phase (z : AddCircle (1 : ℝ)) : ((phase z : ℝ) : AddCircle (1 : ℝ)) = z := by
  let e := QuotientAddGroup.equivIcoMod (p := (1 : ℝ)) (by norm_num) (-1 / 2)
  have h := e.symm_apply_apply z
  change ((phase z : ℝ) : AddCircle (1 : ℝ)) = z
  simpa only [e, phase, QuotientAddGroup.equivIcoMod_symm_apply] using h
lemma abs_phase_le_half (z : AddCircle (1 : ℝ)) : |phase z| ≤ 1 / 2 := by
  have hz := (QuotientAddGroup.equivIcoMod (p := (1 : ℝ)) (by norm_num) (-1 / 2) z).2
  change -1 / 2 ≤ phase z ∧ phase z < -1 / 2 + 1 at hz
  rw [abs_le]; constructor <;> linarith
lemma norm_eq_abs_phase (z : AddCircle (1 : ℝ)) : ‖z‖ = |phase z| := by
  conv_lhs => rw [← coe_phase z]
  exact (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)).2 (by simpa using abs_phase_le_half z)
lemma card_le_narrow [Fintype G] (B : BohrSet G) (scale : NNReal) {m : ℕ} (hm : 0 < m) :
    (B.dilate scale).carrier.card ≤ (2 * m + 1) ^ B.rank * (B.dilate (scale / (m : NNReal))).carrier.card := by
  classical
  let bin (w r : ℝ) : Fin (2 * m + 1) := ⟨min ⌊(r + w) * (m : ℝ) / w⌋₊ (2 * m), Nat.lt_succ_iff.mpr (Nat.min_le_right _ _)⟩
  let q : ↥(B.dilate scale).carrier → (B.frequencies → Fin (2 * m + 1)) :=
    fun x γ => bin ((scale : ℝ) * B.width γ.1) (phase (γ.1 x.1))
  have hsub {x y : ↥(B.dilate scale).carrier} (hxy : q x = q y) : x.1 - y.1 ∈ (B.dilate (scale / (m : NNReal))).carrier := by
    rw [mem_carrier]; intro γ hγ
    have hx := (mem_carrier _ _).mp x.2 γ hγ; have hy := (mem_carrier _ _).mp y.2 γ hγ
    simp only [dilate_width, NNReal.coe_mul] at hx hy ⊢
    rw [norm_eq_abs_phase] at hx hy
    have hdist : ‖γ (x.1 - y.1)‖ ≤ |phase (γ x.1) - phase (γ y.1)| := by
      have h1 : (((phase (γ x.1) - phase (γ y.1) : ℝ) : ℝ) : AddCircle (1 : ℝ)) = γ (x.1 - y.1) := by simp [map_sub]
      rw [← h1]
      simpa only [Real.norm_eq_abs] using (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ)) :
        ‖((phase (γ x.1) - phase (γ y.1) : ℝ) : AddCircle (1 : ℝ))‖ ≤ ‖phase (γ x.1) - phase (γ y.1)‖)
    refine hdist.trans ?_
    set w := (scale : ℝ) * B.width γ; set r := phase (γ x.1); set s := phase (γ y.1)
    have hbin : bin w r = bin w s := congrFun hxy ⟨γ, hγ⟩
    have hbd : |r - s| ≤ w / (m : ℝ) := by
      by_cases hw0 : w = 0
      · rw [hw0] at hx hy ⊢; simp [abs_eq_zero.mp (le_antisymm hx (abs_nonneg _)), abs_eq_zero.mp (le_antisymm hy (abs_nonneg _))]
      have hw : 0 < w := lt_of_le_of_ne (by positivity) (Ne.symm hw0)
      have hmR : (0 : ℝ) < m := by exact_mod_cast hm
      let ur := (r + w) * (m : ℝ) / w; let us := (s + w) * (m : ℝ) / w
      have hr' := abs_le.mp hx; have hs' := abs_le.mp hy
      have hur0 : 0 ≤ ur := div_nonneg (mul_nonneg (by linarith) hmR.le) hw.le
      have hus0 : 0 ≤ us := div_nonneg (mul_nonneg (by linarith) hmR.le) hw.le
      have hur_le : ⌊ur⌋₊ ≤ 2 * m := Nat.lt_succ_iff.mp ((Nat.floor_lt hur0).mpr
        (((div_le_iff₀ hw).mpr (by push_cast; nlinarith : (r + w) * (m : ℝ) ≤ (2 * m : ℕ) * w)).trans_lt
          (by exact_mod_cast Nat.lt_succ_self (2 * m))))
      have hus_le : ⌊us⌋₊ ≤ 2 * m := Nat.lt_succ_iff.mp ((Nat.floor_lt hus0).mpr
        (((div_le_iff₀ hw).mpr (by push_cast; nlinarith : (s + w) * (m : ℝ) ≤ (2 * m : ℕ) * w)).trans_lt
          (by exact_mod_cast Nat.lt_succ_self (2 * m))))
      have hfl : ⌊ur⌋₊ = ⌊us⌋₊ := by
        simpa only [bin, ur, us, Nat.min_eq_left hur_le, Nat.min_eq_left hus_le] using congrArg Fin.val hbin
      have hdiff : ur - us = (r - s) * (m : ℝ) / w := by dsimp [ur, us]; field_simp; ring
      have h1 : ur - us < 1 := by linarith [Nat.lt_floor_add_one ur, Nat.floor_le hus0, show (⌊ur⌋₊ : ℝ) = ⌊us⌋₊ by exact_mod_cast hfl]
      have h2 : -1 < ur - us := by linarith [Nat.lt_floor_add_one us, Nat.floor_le hur0, show (⌊ur⌋₊ : ℝ) = ⌊us⌋₊ by exact_mod_cast hfl]
      rw [hdiff] at h1 h2
      have d1 : (r - s) * (m : ℝ) < w := by simpa using (div_lt_iff₀ hw).mp h1
      have d2 : -w < (r - s) * (m : ℝ) := by simpa using (lt_div_iff₀ hw).mp h2
      exact (abs_lt.mpr ⟨by simpa [neg_div] using (div_lt_iff₀ hmR).mpr d2, (lt_div_iff₀ hmR).mpr d1⟩).le
    exact hbd.trans_eq (by dsimp [w]; push_cast; field_simp)
  have hfib (a : B.frequencies → Fin (2 * m + 1)) : Fintype.card {x // q x = a} ≤ (B.dilate (scale / (m : NNReal))).carrier.card := by
    by_cases hne : Nonempty {x // q x = a}
    · let x₀ := Classical.choice hne
      let f : {x // q x = a} → ↥(B.dilate (scale / (m : NNReal))).carrier := fun x => ⟨x.1.1 - x₀.1.1, hsub (x.2.trans x₀.2.symm)⟩
      exact (Fintype.card_le_of_injective f fun x y h => Subtype.ext (Subtype.ext (sub_left_injective (congrArg Subtype.val h)))).trans_eq (Fintype.card_coe _)
    · simp [not_nonempty_iff.mp hne]
  have hS : Fintype.card (B.frequencies → Fin (2 * m + 1)) = (2 * m + 1) ^ B.rank := by rw [Fintype.card_pi]; simp [rank]
  rw [← Fintype.card_coe (B.dilate scale).carrier, ← hS]
  by_contra h
  obtain ⟨a, ha⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := q) (n := (B.dilate (scale / (m : NNReal))).carrier.card) (by omega)
  exact not_lt_of_ge ((Fintype.card_subtype _).symm.trans_le (hfib a)) ha
lemma exists_regular_dilate [Fintype G] (B : BohrSet G) :
    ∃ scale : NNReal, 1 / 2 ≤ scale ∧ scale ≤ 1 ∧ (B.dilate scale).Regular := by
  classical
  let d : ℕ := max B.rank 1
  have hd : (0 : ℝ) < d := by positivity
  let f (s : ℝ) : ℝ := Real.log ((B.dilate s.toNNReal).carrier.card : ℝ) / d
  have hf_mono : Monotone f := fun s t hst => div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast (B.dilate _).carrier_nonempty.card_pos)
      (by exact_mod_cast card_le_card (carrier_mono (Real.toNNReal_mono hst)))) hd.le
  have hf_grow : f (5 / 4) - f (1 / 4) < 5 := by
    have hpack : (B.dilate (5 / 4)).carrier.card ≤ 11 ^ B.rank * (B.dilate (1 / 4)).carrier.card := by
      simpa [show (5 / 4 : NNReal) / (5 : NNReal) = 1 / 4 by norm_num] using B.card_le_narrow (5 / 4) (m := 5) (by norm_num)
    have c1 : (0 : ℝ) < (B.dilate (1 / 4)).carrier.card := by exact_mod_cast (B.dilate (1 / 4)).carrier_nonempty.card_pos
    have c5 : (0 : ℝ) < (B.dilate (5 / 4)).carrier.card := by exact_mod_cast (B.dilate (5 / 4)).carrier_nonempty.card_pos
    have hlog := Real.log_le_log c5 (show ((B.dilate (5 / 4)).carrier.card : ℝ) ≤ (11 : ℝ) ^ B.rank * (B.dilate (1 / 4)).carrier.card by exact_mod_cast hpack)
    rw [Real.log_mul (by positivity) c1.ne', Real.log_pow] at hlog
    have h11 : Real.log 11 < 5 := by
      have h : Real.log 11 ≤ Real.log ((2 : ℝ) ^ 4) := Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h; norm_num at h; linarith [Real.log_two_lt_d9]
    have hrank : (B.rank : ℝ) ≤ d := by exact_mod_cast le_max_left B.rank 1
    have hbd : (B.rank : ℝ) * Real.log 11 < 5 * d := by nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 11)]
    dsimp [f]; rw [div_sub_div_same, div_lt_iff₀ hd]
    have e5 : (5 / 4 : ℝ).toNNReal = 5 / 4 := NNReal.eq (by norm_num)
    have e1 : (1 / 4 : ℝ).toNNReal = 1 / 4 := NNReal.eq (by norm_num)
    rw [e5, e1]; linarith
  have hctrl : ∃ x ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ y ∈ Set.Icc (1 / 4 : ℝ) (5 / 4), |f y - f x| ≤ 60 * |y - x| := by
    by_contra! hbad
    let bad : Set (ℝ × ℝ) := {p | 1 / 4 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 5 / 4 ∧ 60 * (p.2 - p.1) < f p.2 - f p.1}
    let ctr (p : ℝ × ℝ) := (p.1 + p.2) / 2; let rad (p : ℝ × ℝ) := (p.2 - p.1) / 2
    obtain ⟨u, hu_sub, hu_disj, hu_cov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
      bad ctr rad (1 / 2) (fun p hp => by dsimp [bad, rad] at hp ⊢; linarith) 5 (by norm_num)
    have hcov : Set.Icc (1 / 2 : ℝ) 1 ⊆ ⋃ b : ↥u, Metric.ball (ctr b.1) (6 * rad b.1) := fun x hx => by
      obtain ⟨y, hy, hxy⟩ := hbad x hx
      let p := (min x y, max x y)
      have hp : p ∈ bad := by
        dsimp [bad, p]
        rcases le_total x y with hle | hle
        · rw [min_eq_left hle, max_eq_right hle]
          rw [abs_of_nonneg (sub_nonneg.mpr (hf_mono hle)), abs_of_nonneg (sub_nonneg.mpr hle)] at hxy
          exact ⟨by linarith [hx.1], lt_of_le_of_ne hle fun h => by subst h; norm_num at hxy, hy.2, hxy⟩
        · rw [min_eq_right hle, max_eq_left hle]
          rw [abs_sub_comm (f y) (f x), abs_of_nonneg (sub_nonneg.mpr (hf_mono hle)),
            abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr hle)] at hxy
          exact ⟨hy.1, lt_of_le_of_ne hle fun h => by subst h; norm_num at hxy, by linarith [hx.2], hxy⟩
      obtain ⟨b, hbu, hbx⟩ := hu_cov p hp
      have hxp : x ∈ Metric.closedBall (ctr p) (rad p) := by
        rw [Real.closedBall_eq_Icc]; dsimp [ctr, rad, p]; constructor <;> rcases le_total x y with hle | hle <;> simp [hle] <;> linarith
      have hb : dist x (ctr b) ≤ 5 * rad b := Metric.mem_closedBall.mp (hbx hxp)
      exact Set.mem_iUnion.mpr ⟨⟨b, hbu⟩, Metric.mem_ball.mpr (by have := (hu_sub hbu).2.1; dsimp [rad] at hb ⊢; linarith)⟩
    obtain ⟨v, hv⟩ := isCompact_Icc.elim_finite_subcover (fun b : ↥u => Metric.ball (ctr b.1) (6 * rad b.1)) (fun _ => Metric.isOpen_ball) hcov
    have hv_ne : v.Nonempty := by
      by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
      simpa [h0] using hv (show (1 / 2 : ℝ) ∈ Set.Icc (1 / 2) 1 by norm_num)
    have hlen : (1 / 2 : ℝ) ≤ 6 * ∑ b ∈ v, (b.1.2 - b.1.1) := by
      have hnn : 0 ≤ 6 * ∑ b ∈ v, (b.1.2 - b.1.1) := mul_nonneg (by norm_num) (sum_nonneg fun b _ => by linarith [(hu_sub b.2).2.1])
      rw [← ENNReal.ofReal_le_ofReal_iff hnn, show ENNReal.ofReal (1 / 2 : ℝ) = MeasureTheory.volume (Set.Icc (1 / 2 : ℝ) 1) by rw [Real.volume_Icc]; norm_num]
      refine (MeasureTheory.measure_mono hv).trans ((MeasureTheory.measure_biUnion_finset_le v _).trans_eq ?_)
      simp only [Real.volume_ball]; rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => by dsimp [rad]; linarith [(hu_sub b.2).2.1]]
      congr 1; rw [mul_sum]; exact sum_congr rfl fun b _ => by dsimp [rad]; ring
    let F : Finset (ℝ × ℝ) := v.map ⟨Subtype.val, Subtype.val_injective⟩
    have hF_in : ∀ ⦃z⦄, z ∈ F → (1 / 4 : ℝ) ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ 5 / 4 := fun z hz => by
      obtain ⟨b, _, rfl⟩ := mem_map.mp hz; have hb := hu_sub b.2; exact ⟨hb.1, hb.2.1.le, hb.2.2.1⟩
    have hF_disj : (F : Set (ℝ × ℝ)).PairwiseDisjoint fun z => Set.Icc z.1 z.2 := fun z hz w hw hzw => by
      obtain ⟨bz, _, rfl⟩ := mem_map.mp hz; obtain ⟨bw, _, rfl⟩ := mem_map.mp hw
      have hcb (p : ℝ × ℝ) : Metric.closedBall (ctr p) (rad p) = Set.Icc p.1 p.2 := by rw [Real.closedBall_eq_Icc]; dsimp [ctr, rad]; congr <;> ring
      have hd' := hu_disj bz.2 bw.2 (by simpa using hzw)
      change Disjoint (Metric.closedBall (ctr bz) (rad bz)) (Metric.closedBall (ctr bw) (rad bw)) at hd'
      rwa [hcb, hcb] at hd'
    have htel : ∑ z ∈ F, (f z.2 - f z.1) ≤ f (5 / 4) - f (1 / 4) := by
      rw [← F.sum_intervalGapsWithin_add_sum_eq_sub rfl (a := (1 / 4 : ℝ)) (b := (5 / 4 : ℝ)) f, le_add_iff_nonneg_left]
      exact sum_nonneg fun i _ => sub_nonneg.mpr (hf_mono (F.intervalGapsWithin_fst_le_snd rfl _ (by norm_num) hF_in hF_disj))
    have hgt : 60 * ∑ b ∈ v, (b.1.2 - b.1.1) < ∑ z ∈ F, (f z.2 - f z.1) := by
      rw [sum_map, mul_sum]; exact sum_lt_sum_of_nonempty hv_ne fun b _ => (hu_sub b.2).2.2.2
    linarith
  obtain ⟨r, hr, hJ⟩ := hctrl
  let scale : NNReal := r.toNNReal
  have hsr : (scale : ℝ) = r := Real.coe_toNNReal r (by linarith [hr.1])
  have hlo : (1 / 2 : NNReal) ≤ scale := NNReal.coe_le_coe.mp (by rw [hsr]; norm_num; exact hr.1)
  have hhi : scale ≤ 1 := NNReal.coe_le_coe.mp (by rw [hsr]; norm_num; exact hr.2)
  refine ⟨scale, hlo, hhi, ?_⟩
  simp only [Regular, dilate_rank, dilate_dilate]
  intro τ hτ
  have hτR : (τ : ℝ) ≤ 1 / (100 * (d : ℝ)) := by exact_mod_cast hτ
  have hτ1 : τ ≤ 1 := hτ.trans ((div_le_one (by positivity)).mpr (by exact_mod_cast (show 1 ≤ 100 * d by omega)))
  have hτ100 : (τ : ℝ) ≤ 1 / 100 := hτR.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by
    have : (1 : ℝ) ≤ d := by exact_mod_cast le_max_right B.rank 1
    linarith))
  let s1 : NNReal := (1 - τ) * scale; let s2 : NNReal := (1 + τ) * scale
  have hs1 : (s1 : ℝ) = (1 - (τ : ℝ)) * r := by dsimp [s1]; rw [NNReal.coe_sub hτ1, hsr]; simp
  have hs2 : (s2 : ℝ) = (1 + (τ : ℝ)) * r := by dsimp [s2]; rw [hsr]
  have bnd {s : NNReal} (hs : (s : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (5 / 4)) (hd' : |(s : ℝ) - r| ≤ τ) :
      |Real.log ((B.dilate s).carrier.card : ℝ) - Real.log ((B.dilate scale).carrier.card : ℝ)| ≤ 60 * d * τ := by
    have h := hJ (s : ℝ) hs
    simp only [f, Real.toNNReal_coe, show r.toNNReal = scale from rfl, div_sub_div_same, abs_div, abs_of_pos hd] at h
    exact ((div_le_iff₀ hd).mp h).trans (by nlinarith)
  have e1 := bnd ⟨by rw [hs1]; nlinarith [hr.1, hr.2], by rw [hs1]; nlinarith [hr.1, hr.2, NNReal.coe_nonneg τ]⟩
    (by rw [hs1, show (1 - (τ : ℝ)) * r - r = -(τ * r) by ring, abs_neg, abs_of_nonneg (by nlinarith [hr.1, NNReal.coe_nonneg τ])]; nlinarith [hr.2, NNReal.coe_nonneg τ])
  have e2 := bnd ⟨by rw [hs2]; nlinarith [hr.1, NNReal.coe_nonneg τ], by rw [hs2]; nlinarith [hr.2, NNReal.coe_nonneg τ]⟩
    (by rw [hs2, show (1 + (τ : ℝ)) * r - r = τ * r by ring, abs_of_nonneg (by nlinarith [hr.1, NNReal.coe_nonneg τ])]; nlinarith [hr.2, NNReal.coe_nonneg τ])
  let u : ℝ := 100 * d * τ
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by dsimp [u]; exact (mul_le_mul_of_nonneg_left hτR (by positivity)).trans_eq (by field_simp)
  have hsc : (0 : ℝ) < (B.dilate scale).carrier.card := by exact_mod_cast (B.dilate scale).carrier_nonempty.card_pos
  constructor
  · change (1 - u) * ((B.dilate scale).carrier.card : ℝ) ≤ (B.dilate s1).carrier.card
    by_cases hu : u = 1
    · rw [hu]; norm_num
    · have h1u : 0 < 1 - u := sub_pos.mpr (lt_of_le_of_ne hu1 hu)
      have hcs1 : (0 : ℝ) < (B.dilate s1).carrier.card := by exact_mod_cast (B.dilate s1).carrier_nonempty.card_pos
      rw [← Real.log_le_log_iff (mul_pos h1u hsc) hcs1, Real.log_mul h1u.ne' hsc.ne']
      linarith [Real.log_le_sub_one_of_pos h1u, (abs_le.mp e1).1, show 60 * (d : ℝ) * τ = 3 / 5 * u by dsimp [u]; ring]
  · change ((B.dilate s2).carrier.card : ℝ) ≤ (1 + u) * (B.dilate scale).carrier.card
    have hcs2 : (0 : ℝ) < (B.dilate s2).carrier.card := by exact_mod_cast (B.dilate s2).carrier_nonempty.card_pos
    rw [← Real.log_le_log_iff hcs2 (mul_pos (by linarith) hsc), Real.log_mul (by linarith) hsc.ne']
    have hpv : 3 / 5 * u ≤ 2 * u / (u + 2) := (le_div_iff₀ (by linarith)).mpr (by nlinarith)
    linarith [Real.le_log_one_add_of_nonneg hu0, (abs_le.mp e2).2, show 60 * (d : ℝ) * τ = 3 / 5 * u by dsimp [u]; ring]
theorem card_widen_le_two [Fintype G] (B : BohrSet G) (hreg : B.Regular) {τ : ℝ≥0}
    (hτ : τ ≤ 1 / (100 * (max B.rank 1 : ℕ) : ℝ≥0)) : ((B.dilate (1 + τ)).carrier.card : ℝ) ≤ 2 * B.carrier.card := by
  have ht : (τ : ℝ) ≤ 1 / (100 * ((max B.rank 1 : ℕ) : ℝ)) := by exact_mod_cast hτ
  exact (hreg τ hτ).2.trans (mul_le_mul_of_nonneg_right
    (by linarith [(le_div_iff₀ (by positivity : 0 < 100 * ((max B.rank 1 : ℕ) : ℝ))).mp ht]) (by positivity))
theorem uniformMass_le_two_conv [Fintype G] [DecidableEq G] (B : BohrSet G) (hreg : B.Regular)
    (δ : ℝ≥0) (k : ℕ) (hscale : (k : ℝ≥0) * δ ≤ 1 / (100 * (max B.rank 1 : ℕ) : ℝ≥0))
    (ν : G → ℝ) (hν : ∀ y, 0 ≤ ν y) (hsum : ∑ y, ν y = 1)
    (hsupp : ∀ y, ν y ≠ 0 → y ∈ k • (B.dilate δ).carrier) (x : G) :
    uniformMass B.carrier x ≤ 2 * massConv (uniformMass (B.dilate (1 + k * δ)).carrier) ν x := by
  classical
  have hnsm (n : ℕ) : n • (B.dilate δ).carrier ⊆ (B.dilate (n * δ)).carrier := by
    induction n with
    | zero => simp [(B.dilate 0).zero_mem]
    | succ n ih => intro z hz; rw [succ_nsmul] at hz; obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
                   simpa [add_mul] using add_mem_dilate (ih ha) hb
  let W := (B.dilate (1 + k * δ)).carrier
  by_cases hx : x ∈ B.carrier
  · have he (y : G) : uniformMass W (x - y) * ν y = (W.card : ℝ)⁻¹ * ν y := by
      by_cases hy : ν y = 0
      · simp [hy]
      · simp [uniformMass, W, sub_mem_dilate (by simpa using hx : x ∈ (B.dilate 1).carrier) (hnsm k (hsupp y hy))]
    change uniformMass B.carrier x ≤ 2 * massConv (uniformMass W) ν x
    simp only [uniformMass, if_pos hx, massConv] at he ⊢
    simp_rw [he]; rw [← mul_sum, hsum, mul_one]
    have hp : (0 : ℝ) < B.carrier.card := by exact_mod_cast B.carrier_nonempty.card_pos
    have hw : (0 : ℝ) < W.card := by exact_mod_cast (B.dilate _).carrier_nonempty.card_pos
    rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hp hw, one_mul]
    exact B.card_widen_le_two hreg hscale
  · simp only [uniformMass, if_neg hx, massConv]
    exact mul_nonneg (by norm_num) (sum_nonneg fun y _ => mul_nonneg (by positivity) (hν y))
theorem size_lower_bound [Fintype G] (B : BohrSet G) (ρ : ℝ≥0) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hw : ∀ γ ∈ B.frequencies, ρ ≤ B.width γ) : ((ρ : ℝ) / 6) ^ B.rank * Fintype.card G ≤ B.carrier.card := by
  classical
  let U : BohrSet G := ⟨B.frequencies, fun _ => 1⟩
  have hU : U.carrier = univ := eq_univ_of_forall fun x => (mem_carrier _ _).mpr fun γ _ => by
    change ‖γ x‖ ≤ (1 : ℝ); rw [norm_eq_abs_phase]; linarith [abs_phase_le_half (γ x)]
  let m : ℕ := ⌈1 / (ρ : ℝ)⌉₊
  have hρR : 0 < (ρ : ℝ) := by exact_mod_cast hρ
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hw' : 1 / (m : ℝ) ≤ ρ := (div_le_iff₀ hmR).mpr (by linarith [(div_le_iff₀ hρR).mp (Nat.le_ceil (1 / (ρ : ℝ)))])
  have hincl : (U.dilate (1 / (m : ℝ≥0))).carrier ⊆ B.carrier := fun x hx => (mem_carrier _ _).mpr fun γ hγ => by
    have h : ‖γ x‖ ≤ ((1 / (m : ℝ≥0) : ℝ≥0) : ℝ) * 1 := (mem_carrier _ _).mp hx γ hγ
    push_cast at h; exact (by simpa using h : ‖γ x‖ ≤ 1 / (m : ℝ)).trans (hw'.trans (by exact_mod_cast hw γ hγ))
  have hpack := (U.card_le_narrow 1 hm).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2 * m + 1 ≤ 3 * m) _))
  rw [dilate_one, hU, card_univ] at hpack
  have hg : (Fintype.card G : ℝ) ≤ (3 * (m : ℝ)) ^ B.rank * B.carrier.card := by
    exact_mod_cast hpack.trans (Nat.mul_le_mul_left _ (card_le_card hincl))
  have hmprod : (ρ : ℝ) * m ≤ 2 := by
    have ht := (lt_div_iff₀ hρR).mp (show (m : ℝ) - 1 < 1 / (ρ : ℝ) by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / (ρ : ℝ))])
    have hh : (ρ : ℝ) ≤ 1 := by exact_mod_cast hρ₁
    nlinarith
  calc ((ρ : ℝ) / 6) ^ B.rank * Fintype.card G ≤ ((ρ : ℝ) / 6) ^ B.rank * ((3 * (m : ℝ)) ^ B.rank * B.carrier.card) := by gcongr
    _ = (((ρ : ℝ) / 6) * (3 * m)) ^ B.rank * B.carrier.card := by rw [mul_pow ((ρ : ℝ) / 6) (3 * (m : ℝ)), mul_assoc]
    _ ≤ 1 * (B.carrier.card : ℝ) := mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) (by nlinarith)) (by positivity)
    _ = _ := one_mul _
end BohrSet

lemma survivor_sum {V Z : Type*} [Fintype Z] [DecidableEq Z] (F : Finset V) (n : V → Finset Z) (p : ℕ) :
    ∑ t : Fin p → Z, (((F.filter fun x => ∀ i, t i ∈ n x).card) : ℝ) = ∑ x ∈ F, ((n x).card : ℝ) ^ p := by
  classical
  have hnat : ∑ t : Fin p → Z, (F.filter fun x => ∀ i, t i ∈ n x).card = ∑ x ∈ F, (n x).card ^ p := by
    simp_rw [card_filter]; rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_boole, show univ.filter (fun t : Fin p → Z => ∀ i, t i ∈ n x) = Fintype.piFinset (fun _ => n x) by ext; simp,
      Fintype.card_piFinset_const]; rfl
  exact_mod_cast hnat

theorem asymmetric_sifting {X Y Z : Type*} [Fintype Z] [DecidableEq Z] [DecidableEq X] [DecidableEq Y]
    (B : Finset X) (D : Finset Y) (hB : B.Nonempty) (hD : D.Nonempty) (L : X → Finset Z) (R : Y → Finset Z)
    (p : ℕ) {l r M δ : ℝ} (hl : 0 < l) (hr : 0 < r) (hM : 0 < M) (hδ : 0 < δ)
    (hL : ∀ x ∈ B, ((L x).card : ℝ) ≤ l) (hR : ∀ y ∈ D, ((R y).card : ℝ) ≤ r)
    (hmom : B.card * (D.card : ℝ) * M ≤ ∑ e ∈ B ×ˢ D, ((L e.1 ∩ R e.2).card : ℝ) ^ p) :
    ∃ S ⊆ B, ∃ T ⊆ D, B.card * M / (4 * r ^ p) < S.card ∧ D.card * M / (4 * l ^ p) < T.card ∧
      (((S ×ˢ T).filter (fun e => ((L e.1 ∩ R e.2).card : ℝ) ^ p < δ * M / 2)).card : ℝ) < δ * S.card * T.card := by
  classical
  let N (e : X × Y) := L e.1 ∩ R e.2
  let E := (B ×ˢ D).filter fun e => ((N e).card : ℝ) ^ p < δ * M / 2
  have hu : ∑ e ∈ E, ((N e).card : ℝ) ^ p < B.card * (D.card : ℝ) * (δ * M / 2) := by
    rw [sum_filter]
    exact (sum_lt_sum_of_nonempty (hB.product hD) fun e _ => by split_ifs with h; exact h; positivity).trans_eq
      (by simp [card_product])
  let a := B.card * M / (4 * r ^ p); let b := D.card * M / (4 * l ^ p)
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hgain : δ * (a * (∑ y ∈ D, ((R y).card : ℝ) ^ p) + b * (∑ x ∈ B, ((L x).card : ℝ) ^ p)) +
      (∑ e ∈ E, ((N e).card : ℝ) ^ p) < δ * ∑ e ∈ B ×ˢ D, ((N e).card : ℝ) ^ p := by
    have hR' : ∑ y ∈ D, ((R y).card : ℝ) ^ p ≤ D.card * r ^ p := (sum_le_sum fun y hy => pow_le_pow_left₀ (by positivity) (hR y hy) _).trans_eq (by simp)
    have hL' : ∑ x ∈ B, ((L x).card : ℝ) ^ p ≤ B.card * l ^ p := (sum_le_sum fun x hx => pow_le_pow_left₀ (by positivity) (hL x hx) _).trans_eq (by simp)
    have h1 := add_le_add (mul_le_mul_of_nonneg_left hR' ha) (mul_le_mul_of_nonneg_left hL' hb)
    have h2 : a * (D.card * r ^ p) + b * (B.card * l ^ p) = B.card * (D.card : ℝ) * M / 2 := by dsimp [a, b]; field_simp; ring
    linarith only [mul_le_mul_of_nonneg_left (h1.trans h2.le) hδ.le, hu, mul_le_mul_of_nonneg_left hmom hδ.le]
  have hrect (t : Fin p → Z) : ((B ×ˢ D).filter fun e => ∀ i, t i ∈ N e) = (B.filter fun x => ∀ i, t i ∈ L x) ×ˢ (D.filter fun y => ∀ i, t i ∈ R y) := by
    ext e; simp only [N, mem_filter, mem_product, mem_inter]; grind
  rw [← survivor_sum D R p, ← survivor_sum B L p, ← survivor_sum E N p, ← survivor_sum (B ×ˢ D) N p] at hgain
  simp only [mul_sum, ← sum_add_distrib, hrect, card_product, Nat.cast_mul] at hgain
  obtain ⟨t, _, ht⟩ := exists_lt_of_sum_lt hgain
  let S := B.filter fun x => ∀ i, t i ∈ L x; let T := D.filter fun y => ∀ i, t i ∈ R y
  have hlt : a * T.card + b * S.card < (S.card : ℝ) * T.card := by
    by_contra! h; linarith only [ht, Nat.cast_nonneg (α := ℝ) (E.filter fun e => ∀ i, t i ∈ N e).card, mul_le_mul_of_nonneg_left h hδ.le]
  have hsub : (S ×ˢ T).filter (fun e => ((N e).card : ℝ) ^ p < δ * M / 2) ⊆ E.filter fun e => ∀ i, t i ∈ N e := fun e he => by
    obtain ⟨hp, hlt'⟩ := mem_filter.mp he; obtain ⟨hs, ht'⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hs).1, (mem_filter.mp ht').1⟩, hlt'⟩,
      fun i => mem_inter.mpr ⟨(mem_filter.mp hs).2 i, (mem_filter.mp ht').2 i⟩⟩
  refine ⟨S, filter_subset _ _, T, filter_subset _ _,
    by by_contra! hx; dsimp [a] at hlt; linarith only [hlt, mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) T.card), mul_nonneg hb (Nat.cast_nonneg (α := ℝ) S.card)],
    by by_contra! hy; dsimp [b] at hlt; linarith only [hlt, mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) S.card), mul_nonneg ha (Nat.cast_nonneg (α := ℝ) T.card)], ?_⟩
  have hh : (((S ×ˢ T).filter (fun e => ((N e).card : ℝ) ^ p < δ * M / 2)).card : ℝ) ≤ (E.filter fun e => ∀ i, t i ∈ N e).card := by
    exact_mod_cast card_le_card hsub
  have hAB : 0 ≤ a * T.card + b * S.card := add_nonneg (mul_nonneg ha (Nat.cast_nonneg _)) (mul_nonneg hb (Nat.cast_nonneg _))
  linarith only [ht, hh, mul_nonneg hδ.le hAB, mul_assoc δ (S.card : ℝ) (T.card : ℝ)]

lemma uniformMass_nonneg {G : Type*} [DecidableEq G] (A : Finset G) (y : G) : 0 ≤ uniformMass A y := by
  unfold uniformMass; split_ifs <;> positivity

lemma sum_uniformMass {G : Type*} [Fintype G] [DecidableEq G] {A : Finset G} (hA : A.Nonempty) :
    ∑ y, uniformMass A y = 1 := by simp [uniformMass, hA.card_ne_zero]

lemma massConv_comm {G : Type*} [Fintype G] [AddCommGroup G] (f g : G → ℝ) (x : G) :
    massConv f g x = massConv g f x :=
  Fintype.sum_equiv (Equiv.subLeft x) _ _ fun _ => by simp [mul_comm]

theorem BohrSet.uniformMass_conv_error {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (B : BohrSet G) (hB : B.Regular) (A : Finset G) (hA : A.Nonempty) (hAB : A ⊆ B.carrier)
    {τ : ℝ≥0} (hτ : τ ≤ 1 / (100 * (max B.rank 1 : ℕ) : ℝ≥0)) {x : G} (hx : x ∈ (B.dilate τ).carrier) :
    |massConv (uniformMass B.carrier) (uniformMass A) x - (B.carrier.card : ℝ)⁻¹| ≤
      (200 * ((max B.rank 1 : ℕ) : ℝ) * τ) * (A.card : ℝ)⁻¹ := by
  have he (y : G) : uniformMass B.carrier (x - y) = uniformMass B.carrier (y - x) := by
    rw [show x - y = -(y - x) by abel]; simp only [uniformMass, BohrSet.neg_mem_iff]
  have hid : ∑ y, uniformMass B.carrier y * uniformMass A y = (B.carrier.card : ℝ)⁻¹ := by
    convert (congrArg ((B.carrier.card : ℝ)⁻¹ * ·) (sum_uniformMass hA)).trans (mul_one _) using 1
    rw [mul_sum]; refine sum_congr rfl fun y _ => ?_
    by_cases h : y ∈ A
    · simp [uniformMass, h, hAB h]
    · simp [uniformMass, h]
  rw [← hid, massConv, ← sum_sub_distrib]; simp_rw [he, ← sub_mul]
  calc _ ≤ ∑ y, |(uniformMass B.carrier (y - x) - uniformMass B.carrier y) * uniformMass A y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, |uniformMass B.carrier (y - x) - uniformMass B.carrier y| * (A.card : ℝ)⁻¹ :=
      sum_le_sum fun y _ => by
        rw [abs_mul, abs_of_nonneg (uniformMass_nonneg _ _)]
        exact mul_le_mul_of_nonneg_left (by unfold uniformMass; split_ifs <;> first | rfl | positivity) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (BohrSet.regular_translate_variation hB hτ hx) (by positivity)

end Erdos787Beker

-- Samples
/-
Ported selections from Left to Solve, Open Math Agents, Erdos787.erdos_787.variants.beker.
https://github.com/lefttosolve2/open-math-agents/blob/787a61cc524e6714023d95383d05c17d558f7c81/proofs/Erdos787.erdos_787.variants.beker.lean
Git blob 535f8227dbccbcd6f847cbb52f98db05e46fe88d.
Based on the earlier Beker formalization by @aliuyar1234, PR 67851,
including the Kelley-Meka work, plby/lean-proofs, LeanAPAP and AddCombi.
Copyright 2026 Guillaume Baud and the Left to Solve contributors, Apache License 2.0.
Changes by @NianSi-AI with Codex: selected lemmas, removed problem dependency,
adjusted imports and visibility, adapted for toolchain 4.36.0.
-/
namespace Erdos787Beker
open Finset
open scoped BigOperators Pointwise NNReal
open scoped ComplexConjugate ZMod
noncomputable def smoothedPairing {G : Type*} [AddCommGroup G] [Fintype G] (w g f : G → ℝ) (b : G) : ℝ :=
  ∑ z, w z * ∑ y, g y * f (y + z - b)

noncomputable def smoothMass {G : Type*} [Fintype G] [AddCommGroup G] (u w : G → ℝ) : ℕ → G → ℝ
  | 0 => w
  | r + 1 => massConv u (smoothMass u w r)

theorem smoothed_pairing_variation {P : ℕ} [NeZero P] (A B X : Finset (ZMod P)) (w : ZMod P → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hw1 : ∑ z, w z = 1) (r : ℕ) (t : ZMod P) {ν : ℝ} (hν : 0 ≤ ν)
    (hphase : ∀ k : ZMod P, 1 / 2 ≤ ‖ZMod.dft (fun x => (uniformMass X x : ℂ)) k‖ → ‖ZMod.stdAddChar (k * t) - 1‖ ≤ ν) :
    let F := smoothedPairing (smoothMass (uniformMass X) w r) (uniformMass B) (uniformMass A)
    |F t - F 0| ≤ (ν + 2 * (1 / 2 : ℝ) ^ r) / Real.sqrt ((A.card : ℝ) * B.card) := by
  classical
  dsimp only
  let χ := ZMod.stdAddChar (N := P)
  have hdft_conv (f g : ZMod P → ℝ) (k : ZMod P) :
      ZMod.dft (fun x => (massConv f g x : ℂ)) k = ZMod.dft (fun x => (f x : ℂ)) k * ZMod.dft (fun x => (g x : ℂ)) k := by
    simp only [ZMod.dft_apply, massConv, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_; rw [sum_mul]
    exact Fintype.sum_equiv (Equiv.subRight y) _ _ fun x => by
      change χ (-(x * k)) * ((f (x - y) : ℂ) * (g y : ℂ)) = χ (-((x - y) * k)) * (f (x - y) : ℂ) * (χ (-(y * k)) * (g y : ℂ))
      rw [show -(x * k) = -((x - y) * k) + -(y * k) by ring, AddChar.map_add_eq_mul]; ring
  have hdft_sm (u w' : ZMod P → ℝ) (n : ℕ) (k : ZMod P) :
      ZMod.dft (fun x => (smoothMass u w' n x : ℂ)) k = ZMod.dft (fun x => (u x : ℂ)) k ^ n * ZMod.dft (fun x => (w' x : ℂ)) k := by
    induction n with
    | zero => simp [smoothMass]
    | succ n ih => rw [smoothMass, hdft_conv, ih, pow_succ]; ring
  have hdft_prob (u : ZMod P → ℝ) (hu : ∀ z, 0 ≤ u z) (hu1 : ∑ z, u z = 1) (k : ZMod P) :
      ‖ZMod.dft (fun x => (u x : ℂ)) k‖ ≤ 1 := by
    rw [ZMod.dft_apply]
    exact (norm_sum_le _ _).trans (by simp only [norm_smul, AddChar.norm_apply, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hu _), hu1, le_refl])
  have hparseval (f : ZMod P → ℂ) : ∑ k, ‖ZMod.dft f k‖ ^ 2 = (P : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
    have inv (x : ZMod P) : ∑ k, χ (k * x) * ZMod.dft f k = (P : ℂ) * f x := by
      have hx := congrFun (ZMod.dft.symm_apply_apply f) x
      rw [ZMod.invDFT_apply, smul_eq_mul] at hx; simp only [smul_eq_mul] at hx
      exact (inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr (NeZero.ne P))).mp hx
    have adj (x : ZMod P) : ∑ k, χ (-(x * k)) * conj (ZMod.dft f k) = (P : ℂ) * conj (f x) := by
      simpa only [map_sum, map_mul, map_natCast, ← AddChar.map_neg_eq_conj, mul_comm _ x] using congrArg (starRingEnd ℂ) (inv x)
    have heq : ∑ k, ZMod.dft f k * conj (ZMod.dft f k) = (P : ℂ) * ∑ x, f x * conj (f x) :=
      calc _ = ∑ k, ∑ x, f x * (χ (-(x * k)) * conj (ZMod.dft f k)) := sum_congr rfl fun k _ => by
            conv_lhs => lhs; rw [show ZMod.dft f k = ∑ x, χ (-(x * k)) * f x by simp [χ, ZMod.dft_apply]]
            rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [sum_comm, mul_sum]; exact sum_congr rfl fun x _ => by rw [← mul_sum, adj]; ring
    simpa only [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_inj] using heq
  have hen (S : Finset (ZMod P)) : ∑ k, ‖ZMod.dft (fun x => (uniformMass S x : ℂ)) k‖ ^ 2 = (P : ℝ) / S.card := by
    rw [hparseval, div_eq_mul_inv]; congr 1
    by_cases h : S.Nonempty
    · simp [uniformMass, h.card_ne_zero, sq]
    · simp [not_nonempty_iff_eq_empty.mp h, uniformMass]
  let U := fun k => ZMod.dft (fun x => (uniformMass X x : ℂ)) k
  let F := fun k => ZMod.dft (fun x => (uniformMass (-A) x : ℂ)) k *
    ZMod.dft (fun x => (uniformMass B x : ℂ)) k * ZMod.dft (fun x => (w x : ℂ)) k
  let f := smoothedPairing (smoothMass (uniformMass X) w r) (uniformMass B) (uniformMass A)
  have hpair : f = massConv (massConv (fun x => uniformMass (-A) x) (uniformMass B)) (smoothMass (uniformMass X) w r) := by
    funext x; unfold f smoothedPairing massConv
    refine sum_congr rfl fun z _ => ?_; rw [mul_comm]; congr 1
    refine sum_congr rfl fun y _ => ?_; rw [mul_comm]; congr 1
    simp [uniformMass, show -(x - z - y) = y + z - x by abel]
  have hcoeff : ZMod.dft (fun x => (f x : ℂ)) = fun k => U k ^ r * F k := by
    funext k; rw [hpair, hdft_conv, hdft_conv, hdft_sm]; dsimp only [U, F]; ring
  have hinv := congrArg ZMod.dft.symm hcoeff; rw [ZMod.dft.symm_apply_apply] at hinv
  have hU1 (k : ZMod P) : ‖U k‖ ≤ 1 := by
    by_cases h : X.Nonempty
    · exact hdft_prob _ (uniformMass_nonneg X) (sum_uniformMass h) k
    · simp [U, not_nonempty_iff_eq_empty.mp h, uniformMass, ZMod.dft_apply]
  have hdiff : |f t - f 0| ≤ (P : ℝ)⁻¹ * ((ν + 2 * (1 / 2 : ℝ) ^ r) * ∑ k, ‖F k‖) := by
    have h1 : ‖ZMod.dft.symm (fun k => U k ^ r * F k) (0 + t) - ZMod.dft.symm (fun k => U k ^ r * F k) 0‖ ≤
        (P : ℝ)⁻¹ * ((ν + 2 * (1 / 2 : ℝ) ^ r) * ∑ k, ‖F k‖) := by
      simp only [ZMod.invDFT_apply, smul_eq_mul, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ((sum_le_sum fun k _ => ?_).trans_eq (mul_sum ..).symm)) (by positivity)
      rw [mul_add, AddChar.map_add_eq_mul, show χ (k * 0) * χ (k * t) * (U k ^ r * F k) - χ (k * 0) * (U k ^ r * F k) =
        χ (k * 0) * (χ (k * t) - 1) * U k ^ r * F k by ring]
      simp only [norm_mul, norm_pow, AddChar.norm_apply, one_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      by_cases h : 1 / 2 ≤ ‖U k‖
      · exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hU1 k))).trans ((hphase k h).trans (le_add_of_nonneg_right (by positivity)))
      · have hc : ‖χ (k * t) - 1‖ ≤ 2 := by have := norm_sub_le (χ (k * t)) 1; rw [AddChar.norm_apply, norm_one] at this; linarith
        exact (mul_le_mul hc (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge h) r) (by positivity) (by norm_num)).trans (by linarith)
    simpa only [← hinv, zero_add, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h1
  have hmass : ∑ k, ‖F k‖ ≤ Real.sqrt ((P : ℝ) / A.card) * Real.sqrt ((P : ℝ) / B.card) := by
    refine (sum_le_sum fun k _ => by simp only [F, norm_mul]; exact mul_le_of_le_one_right (by positivity) (hdft_prob w hw hw1 k)).trans ?_
    simpa only [hen, card_neg] using Real.sum_mul_le_sqrt_mul_sqrt univ
      (fun k => ‖ZMod.dft (fun x => (uniformMass (-A) x : ℂ)) k‖)
      (fun k => ‖ZMod.dft (fun x => (uniformMass B x : ℂ)) k‖)
  calc |f t - f 0| ≤ (P : ℝ)⁻¹ * ((ν + 2 * (1 / 2 : ℝ) ^ r) * (Real.sqrt ((P : ℝ) / A.card) * Real.sqrt ((P : ℝ) / B.card))) := hdiff.trans (by gcongr)
    _ = _ := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
      have hP : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
      simp only [div_eq_mul_inv, mul_inv_rev]
      calc _ = ((P : ℝ)⁻¹ * Real.sqrt P ^ 2) * ((ν + 2 * (1 * 2⁻¹ : ℝ) ^ r) * ((Real.sqrt B.card)⁻¹ * (Real.sqrt A.card)⁻¹)) := by ring
        _ = _ := by rw [Real.sq_sqrt (by positivity), inv_mul_cancel₀ hP, one_mul]

lemma cosh_le_exp_half_sq (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  have anti {f f' : ℝ → ℝ} (hd : ∀ u, HasDerivAt f (f' u) u) (h : ∀ u ≥ 0, f' u ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
      f t ≤ f 0 :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hd u).deriv]; exact h u (interior_subset hu)) Set.self_mem_Ici ht ht
  have h1 (u : ℝ) (hu : 0 ≤ u) : Real.sinh u - u * Real.cosh u ≤ 0 := by
    simpa using anti (fun y => ((Real.hasDerivAt_sinh y).sub ((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y))).congr_deriv (by simp))
      (fun y hy => neg_nonpos.mpr (mul_nonneg hy (Real.sinh_nonneg_iff.mpr hy))) hu
  have h2 : Real.exp (-(|x| ^ 2 / 2)) * Real.cosh |x| ≤ 1 := by
    have hd2 (y : ℝ) : HasDerivAt (fun z => Real.exp (-(z ^ 2 / 2)) * Real.cosh z)
        (Real.exp (-(y ^ 2 / 2)) * (Real.sinh y - y * Real.cosh y)) y := by
      have hp : HasDerivAt (fun z => -(z ^ 2 / 2)) (-y) y :=
        (((hasDerivAt_pow 2 y).div_const 2).neg).congr_deriv (by simp)
      exact (hp.exp.mul (Real.hasDerivAt_cosh y)).congr_deriv (by ring)
    simpa using anti hd2 (fun y hy => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (h1 y hy)) (abs_nonneg x)
  rw [sq_abs, Real.cosh_abs, Real.exp_neg] at h2
  exact ((inv_mul_le_iff₀ (Real.exp_pos _)).mp h2).trans_eq (mul_one _)

lemma norm_one_sub_mul_le {a b : ℂ} (ha : ‖a‖ = 1) : ‖1 - a * b‖ ≤ ‖1 - a‖ + ‖1 - b‖ := by
  have h : 1 - a * b = (1 - a) + a * (1 - b) := by ring
  simpa [h, norm_mul, ha] using norm_add_le (1 - a) (a * (1 - b))

lemma norm_one_sub_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) (hf : ∀ i ∈ s, ‖f i‖ = 1) :
    ‖1 - ∏ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖1 - f i‖ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact (norm_one_sub_mul_le (hf a (mem_insert_self a s))).trans
      (add_le_add_right (ih fun i hi => hf i (mem_insert_of_mem hi)) _)

lemma rademacher_even_moment {k : ℕ} (a : Fin k → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (∑ σ : Fin k → Bool, (∑ i, (if σ i then (1 : ℝ) else -1) * a i) ^ (2 * m)) / (2 ^ k : ℝ) ≤
      2 * (2 * Real.exp 1 * m) ^ m * (∑ i, a i ^ 2) ^ m := by
  let sgn (b : Bool) : ℝ := if b then 1 else -1
  let V : ℝ := ∑ i, a i ^ 2
  by_cases hV0 : V = 0
  · have ha0 (i : Fin k) : a i = 0 := sq_eq_zero_iff.mp (le_antisymm
      (hV0 ▸ single_le_sum (f := fun j => a j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)) (sq_nonneg _))
    simp [ha0, show 2 * m ≠ 0 by omega, show m ≠ 0 by omega]
  have hVpos : 0 < V := lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hV0)
  let lam : ℝ := Real.sqrt (2 * m / V)
  have hlam_sq : lam ^ 2 = 2 * m / V := Real.sq_sqrt (by positivity)
  have hmgf (t : ℝ) : (∑ σ : Fin k → Bool, Real.exp (t * ∑ i, sgn (σ i) * a i)) / (2 ^ k : ℝ) =
      ∏ i : Fin k, Real.cosh (t * a i) := by
    have hprod : ∑ σ : Fin k → Bool, Real.exp (t * ∑ i, sgn (σ i) * a i) =
        ∏ i : Fin k, (Real.exp (t * a i) + Real.exp (-(t * a i))) := by
      simp_rw [mul_sum, Real.exp_sum]
      rw [← Fintype.prod_sum (fun i b => Real.exp (t * (sgn b * a i)))]
      exact prod_congr rfl fun i _ => by simp [sgn]
    rw [hprod, show (2 ^ k : ℝ) = ∏ _i : Fin k, (2 : ℝ) by simp, ← prod_div_distrib]
    exact prod_congr rfl fun i _ => (Real.cosh_eq _).symm
  have hcosh : ∏ i : Fin k, Real.cosh (lam * a i) ≤ Real.exp m := by
    calc ∏ i : Fin k, Real.cosh (lam * a i)
        ≤ ∏ i : Fin k, Real.exp ((lam * a i) ^ 2 / 2) :=
          Finset.prod_le_prod (fun _ _ => (Real.cosh_pos _).le) fun _ _ => cosh_le_exp_half_sq _
      _ = Real.exp (∑ i : Fin k, (lam * a i) ^ 2 / 2) := (Real.exp_sum _ _).symm
      _ = Real.exp m := by
          congr 1
          have : ∑ i : Fin k, (lam * a i) ^ 2 / 2 = lam ^ 2 / 2 * V := by
            simp only [V, mul_pow, mul_sum]; exact sum_congr rfl fun _ _ => by ring
          rw [this, hlam_sq]; field_simp
  have hsum : lam ^ (2 * m) * ((∑ σ : Fin k → Bool, (∑ i, sgn (σ i) * a i) ^ (2 * m)) / (2 ^ k : ℝ)) ≤
      2 * ((2 * m).factorial : ℝ) * Real.exp m := by
    rw [← mul_div_assoc, mul_sum]; simp_rw [← mul_pow]
    calc (∑ σ : Fin k → Bool, (lam * ∑ i, sgn (σ i) * a i) ^ (2 * m)) / (2 ^ k : ℝ)
        ≤ (∑ σ : Fin k → Bool, ((2 * m).factorial : ℝ) *
            (Real.exp (lam * ∑ i, sgn (σ i) * a i) + Real.exp ((-lam) * ∑ i, sgn (σ i) * a i))) / (2 ^ k : ℝ) := by
          gcongr with σ
          set u := lam * ∑ i, sgn (σ i) * a i
          have hp := ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (2 * m)))).mp
            ((single_le_sum (f := fun i => |u| ^ i / (i.factorial : ℝ)) (fun _ _ => by positivity)
              (mem_range.mpr (Nat.lt_succ_self _))).trans (Real.sum_le_exp_of_nonneg (abs_nonneg u) _))).trans_eq (mul_comm _ _)
          rw [(even_two_mul m).pow_abs] at hp
          refine hp.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
          rw [show (-lam) * ∑ i, sgn (σ i) * a i = -u by simp only [u]; ring]
          rcases le_or_gt 0 u with hu | hu
          · rw [abs_of_nonneg hu]; linarith [Real.exp_pos (-u)]
          · rw [abs_of_neg hu]; linarith [Real.exp_pos u]
      _ = ((2 * m).factorial : ℝ) * (2 * ∏ i : Fin k, Real.cosh (lam * a i)) := by
          rw [← mul_sum, sum_add_distrib, mul_div_assoc, add_div, hmgf lam, hmgf (-lam)]
          simp_rw [neg_mul, Real.cosh_neg]; ring
      _ ≤ 2 * ((2 * m).factorial : ℝ) * Real.exp m := by nlinarith [hcosh, Nat.cast_nonneg (α := ℝ) (2 * m).factorial]
  rw [pow_mul, hlam_sq] at hsum
  have hfac : ((2 * m).factorial : ℝ) ≤ (2 * (m : ℝ)) ^ (2 * m) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr (Nat.factorial_le_pow (2 * m))
  refine le_of_mul_le_mul_left (hsum.trans ?_) (by positivity : 0 < (2 * (m : ℝ) / V) ^ m)
  calc 2 * ((2 * m).factorial : ℝ) * Real.exp m
      ≤ 2 * (2 * (m : ℝ)) ^ (2 * m) * Real.exp m := by gcongr
    _ = (2 * (m : ℝ) / V) ^ m * (2 * (2 * Real.exp 1 * m) ^ m * V ^ m) := by
        rw [show Real.exp (m : ℝ) = Real.exp 1 ^ m by rw [← Real.exp_nat_mul, mul_one],
          div_pow, show (2 * (m : ℝ)) ^ (2 * m) = (2 * (m : ℝ)) ^ m * (2 * (m : ℝ)) ^ m by rw [← pow_add, ← two_mul],
          show (2 * Real.exp 1 * (m : ℝ)) ^ m = (2 * (m : ℝ)) ^ m * Real.exp 1 ^ m by rw [← mul_pow]; congr 1; ring]
        field_simp [hVpos.ne']

lemma avg_pow_even_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) (m : ℕ) :
    ((∑ i ∈ s, f i) / s.card) ^ (2 * m) ≤ (∑ i ∈ s, f i ^ (2 * m)) / s.card := by
  have hj := (convexOn_pow (2 * m)).map_sum_le (t := s) (w := fun _ => (s.card : ℝ)⁻¹)
    (p := fun i => |f i|) (fun _ _ => by positivity) (by simp [hs.card_ne_zero]) (fun _ _ => Set.mem_Ici.mpr (abs_nonneg _))
  simp only [smul_eq_mul, (even_two_mul m).pow_abs] at hj
  rw [← mul_sum, ← mul_sum, ← div_eq_inv_mul, ← div_eq_inv_mul] at hj
  refine (le_trans ?_ hj)
  rw [← (even_two_mul m).pow_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  rw [abs_div, abs_of_pos (a := (s.card : ℝ)) (Nat.cast_pos.mpr hs.card_pos)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

lemma empirical_indicator_moment {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (A : Finset G) (hA : A.Nonempty) (f : G → ℝ) (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1)
    {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    let Ak := Fintype.piFinset (fun _ : Fin k => A)
    let μ := (∑ a ∈ A, f a) / A.card
    (∑ t ∈ Ak, ((∑ i : Fin k, f (t i)) / k - μ) ^ (2 * m)) / (Ak.card : ℝ) ≤
      2 * (4 * Real.exp 1 * m / k) ^ m * μ := by
  intro Ak μ
  have hAc : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hAk_card : (Ak.card : ℝ) = (A.card : ℝ) ^ k := by simp [Ak]
  have hAk_ne : Ak.Nonempty := card_pos.mp (by simp [Ak, pow_pos hA.card_pos])
  have hAk_pos : (0 : ℝ) < Ak.card := Nat.cast_pos.mpr hAk_ne.card_pos
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have havg_coord (i : Fin k) : (∑ t' ∈ Ak, f (t' i)) / Ak.card = μ := by
    have hsum : ∑ t' ∈ Ak, f (t' i) = (A.card : ℝ) ^ (k - 1) * ∑ a ∈ A, f a := by
      have hp := (Fintype.prod_sum fun j : Fin k => fun a : G => if a ∈ A then (if j = i then f a else 1) else 0).symm
      have hrhs : ∏ j : Fin k, ∑ a : G, (if a ∈ A then (if j = i then f a else 1) else 0) =
          (A.card : ℝ) ^ (k - 1) * ∑ a ∈ A, f a := by
        rw [← mul_prod_erase _ _ (mem_univ i), mul_comm]
        congr 1
        · calc ∏ j ∈ univ.erase i, ∑ a : G, (if a ∈ A then (if j = i then f a else 1) else 0)
              = ∏ _j ∈ univ.erase i, (A.card : ℝ) := prod_congr rfl fun j hj => by simp [ne_of_mem_erase hj]
            _ = (A.card : ℝ) ^ (k - 1) := by simp [card_erase_of_mem]
        · simp [sum_ite_mem]
      rw [← hrhs, ← hp]; symm
      refine (sum_subset (subset_univ Ak) fun t _ ht => ?_).symm.trans (sum_congr rfl fun t ht => ?_)
      · have : ∃ j : Fin k, t j ∉ A := by by_contra hall; push Not at hall; exact ht (Fintype.mem_piFinset.mpr hall)
        obtain ⟨j, hj⟩ := this; exact prod_eq_zero (mem_univ j) (if_neg hj)
      · rw [prod_eq_single i (fun j _ hj => by simp [Fintype.mem_piFinset.mp ht j, hj]) (fun h => (h (mem_univ i)).elim)]
        simp [Fintype.mem_piFinset.mp ht i]
    rw [hsum, hAk_card, show (A.card : ℝ) ^ k = (A.card : ℝ) ^ (k - 1) * A.card by rw [← pow_succ, Nat.sub_add_cancel hk]]
    dsimp [μ]; field_simp [hAc.ne']
  have hsymm (t : Fin k → G) : (∑ i : Fin k, (f (t i) - μ)) ^ (2 * m) ≤
      (∑ t' ∈ Ak, (∑ i : Fin k, (f (t i) - f (t' i))) ^ (2 * m)) / Ak.card := by
    have hmean : ∑ i : Fin k, (f (t i) - μ) = (∑ t' ∈ Ak, ∑ i : Fin k, (f (t i) - f (t' i))) / Ak.card := by
      rw [sum_comm, sum_div]
      exact sum_congr rfl fun i _ => by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hAk_pos.ne', havg_coord i]
    rw [hmean]; exact avg_pow_even_le Ak hAk_ne _ m
  let sgn (b : Bool) : ℝ := if b then 1 else -1
  have hsign (σ : Fin k → Bool) :
      ∑ p ∈ Ak ×ˢ Ak, (∑ i : Fin k, (f (p.1 i) - f (p.2 i))) ^ (2 * m) =
      ∑ p ∈ Ak ×ˢ Ak, (∑ i : Fin k, sgn (σ i) * (f (p.1 i) - f (p.2 i))) ^ (2 * m) := by
    let sw (p : (Fin k → G) × (Fin k → G)) :=
      (fun i => if σ i then p.1 i else p.2 i, fun i => if σ i then p.2 i else p.1 i)
    have hmem : ∀ p ∈ Ak ×ˢ Ak, sw p ∈ Ak ×ˢ Ak := fun p hp => by
      obtain ⟨h1, h2⟩ := mem_product.mp hp
      refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, Fintype.mem_piFinset.mpr fun i => ?_⟩
      · dsimp [sw]; split_ifs; exact Fintype.mem_piFinset.mp h1 i; exact Fintype.mem_piFinset.mp h2 i
      · dsimp [sw]; split_ifs; exact Fintype.mem_piFinset.mp h2 i; exact Fintype.mem_piFinset.mp h1 i
    have hinv (p) : sw (sw p) = p := by ext i <;> (dsimp [sw]; cases σ i <;> rfl)
    refine sum_bij (fun p _ => sw p) hmem (fun _ _ _ _ h => by simpa [hinv] using congrArg sw h)
      (fun p hp => ⟨sw p, hmem p hp, hinv p⟩) fun p _ => by
        congr 1; exact sum_congr rfl fun i _ => by dsimp [sw, sgn]; cases σ i <;> simp [neg_sub]
  have h1 : ∑ t ∈ Ak, (∑ i : Fin k, (f (t i) - μ)) ^ (2 * m) ≤
      (∑ p ∈ Ak ×ˢ Ak, (∑ i : Fin k, (f (p.1 i) - f (p.2 i))) ^ (2 * m)) / Ak.card := by
    rw [sum_product, sum_div]; exact sum_le_sum fun t _ => hsymm t
  have h2 : ∑ p ∈ Ak ×ˢ Ak, (∑ i : Fin k, (f (p.1 i) - f (p.2 i))) ^ (2 * m) ≤
      2 * (2 * Real.exp 1 * m) ^ m * (2 * k : ℝ) ^ (m - 1) *
        ∑ p ∈ Ak ×ˢ Ak, ∑ i : Fin k, (f (p.1 i) + f (p.2 i)) := by
    have havg : ∑ p ∈ Ak ×ˢ Ak, (∑ i : Fin k, (f (p.1 i) - f (p.2 i))) ^ (2 * m) =
        ∑ p ∈ Ak ×ˢ Ak, (∑ σ : Fin k → Bool, (∑ i, sgn (σ i) * (f (p.1 i) - f (p.2 i))) ^ (2 * m)) / (2 ^ k : ℝ) := by
      rw [← sum_div, sum_comm]; simp_rw [← hsign, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity : (2 ^ k : ℝ) ≠ 0)]
    rw [havg, mul_sum]
    refine sum_le_sum fun p _ => (rademacher_even_moment (fun i => f (p.1 i) - f (p.2 i)) hm).trans ?_
    rw [mul_assoc (2 * (2 * Real.exp 1 * m) ^ m)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set S := ∑ i : Fin k, (f (p.1 i) + f (p.2 i))
    have hsq : ∑ i : Fin k, (f (p.1 i) - f (p.2 i)) ^ 2 ≤ S :=
      sum_le_sum fun i _ => by nlinarith [hf0 (p.1 i), hf1 (p.1 i), hf0 (p.2 i), hf1 (p.2 i)]
    have hS_le : S ≤ 2 * k := (sum_le_sum (g := fun _ => (2 : ℝ)) fun i _ => by linarith [hf1 (p.1 i), hf1 (p.2 i)]).trans (by simp [mul_comm])
    calc (∑ i : Fin k, (f (p.1 i) - f (p.2 i)) ^ 2) ^ m
        ≤ S ^ m := pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) hsq m
      _ = S ^ (m - 1) * S := by rw [← pow_succ, Nat.sub_add_cancel hm]
      _ ≤ (2 * k : ℝ) ^ (m - 1) * S := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (sum_nonneg fun _ _ => add_nonneg (hf0 _) (hf0 _)) hS_le _)
          (sum_nonneg fun _ _ => add_nonneg (hf0 _) (hf0 _))
  have hsum_Ak : ∑ t ∈ Ak, ∑ i : Fin k, f (t i) = k * μ * Ak.card := by
    rw [sum_comm]; simp_rw [show ∀ i : Fin k, ∑ t ∈ Ak, f (t i) = μ * Ak.card from fun i =>
      (div_eq_iff hAk_pos.ne').mp (havg_coord i)]
    simp; ring
  have h4 : ∑ p ∈ Ak ×ˢ Ak, ∑ i : Fin k, (f (p.1 i) + f (p.2 i)) = 2 * k * μ * (Ak.card : ℝ) ^ 2 := by
    rw [sum_product]; simp_rw [sum_add_distrib, sum_const, nsmul_eq_mul, hsum_Ak]
    rw [← mul_sum, hsum_Ak]; ring
  have hrew (t : Fin k → G) : ((∑ i : Fin k, f (t i)) / k - μ) ^ (2 * m) =
      (∑ i : Fin k, (f (t i) - μ)) ^ (2 * m) / (k : ℝ) ^ (2 * m) := by
    rw [← div_pow]; congr 1
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hk_pos.ne']
  simp_rw [hrew]; rw [← sum_div, div_right_comm]
  have htot : (∑ t ∈ Ak, (∑ i : Fin k, (f (t i) - μ)) ^ (2 * m)) / Ak.card ≤ 2 * (4 * Real.exp 1 * m * k) ^ m * μ := by
    calc (∑ t ∈ Ak, (∑ i : Fin k, (f (t i) - μ)) ^ (2 * m)) / Ak.card
        ≤ (∑ p ∈ Ak ×ˢ Ak, (∑ i : Fin k, (f (p.1 i) - f (p.2 i))) ^ (2 * m)) / (Ak.card : ℝ) ^ 2 := by
          rw [sq, ← div_div]; exact div_le_div_of_nonneg_right h1 hAk_pos.le
      _ ≤ 2 * (2 * Real.exp 1 * m) ^ m * (2 * k : ℝ) ^ (m - 1) * (2 * k * μ) := by
          rw [div_le_iff₀ (sq_pos_of_pos hAk_pos)]; exact h2.trans_eq (by rw [h4]; ring)
      _ = 2 * (4 * Real.exp 1 * m * k) ^ m * μ := by
          have hp : (2 * k : ℝ) ^ (m - 1) * (2 * k) = (2 * k : ℝ) ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
          have hm' : (2 * Real.exp 1 * m) ^ m * (2 * k : ℝ) ^ m = (4 * Real.exp 1 * m * k) ^ m := by rw [← mul_pow]; congr 1; ring
          linear_combination 2 * (2 * Real.exp 1 * m) ^ m * μ * hp + 2 * μ * hm'
  calc _ ≤ (2 * (4 * Real.exp 1 * m * k) ^ m * μ) / (k : ℝ) ^ (2 * m) := by gcongr
    _ = 2 * (4 * Real.exp 1 * m / k) ^ m * μ := by
        rw [div_pow, mul_pow, show (k : ℝ) ^ (2 * m) = (k : ℝ) ^ m * (k : ℝ) ^ m by rw [← pow_add, ← two_mul]]
        field_simp [hk_pos.ne']

noncomputable def almostPeriodSamples {G : Type*} (B C : Finset G) (ε : ℝ) (r : ℕ) : ℕ :=
  ⌈64 * (⌈1 + Real.log (min 1 ((C.card : ℝ) / B.card))⁻¹⌉₊ : ℕ) /
    (((ε / r) / Real.exp 1) / 2) ^ 2⌉₊

theorem asymmetric_sampling {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (A B C S : Finset G) (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hS : S.Nonempty) {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K)
    (hsmall : ((A + S).card : ℝ) ≤ K * A.card) {r : ℕ} (hr : r ≠ 0) :
    ∃ (T : Finset G) (z : G), T ⊆ S ∧ z ∈ T ∧
      (S.card : ℝ) / (2 * K ^ (almostPeriodSamples B C ε r)) ≤ T.card ∧
      let F : G → ℝ := massConv (massConv (uniformMass A) (fun x => if x ∈ B then 1 else 0)) (uniformMass C)
      ∀ x, |smoothMass (uniformMass (-z +ᵥ T)) F r x - F x| ≤ ε := by
  classical
  let indB (x : G) : ℝ := if x ∈ B then 1 else 0
  let g (y : G) : ℝ := massConv (uniformMass A) indB y
  let F (x : G) : ℝ := massConv g (uniformMass C) x
  let q : ℝ := min 1 ((C.card : ℝ) / B.card)
  let m : ℕ := ⌈1 + Real.log q⁻¹⌉₊
  let k : ℕ := almostPeriodSamples B C ε r
  have hAc : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hBc : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  have hCc : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC.card_pos
  have hSc : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hrp : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
  have hq_pos : 0 < q := lt_min one_pos (by positivity)
  have hm_ge1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by
    linarith [Real.log_nonneg ((one_le_inv₀ hq_pos).mpr (min_le_left _ _))])).ne'
  have hk_ge : 256 * Real.exp 1 ^ 2 * m / (ε / r) ^ 2 ≤ k :=
    (le_of_eq (by field_simp; ring)).trans (Nat.le_ceil (64 * (m : ℝ) / (((ε / r) / Real.exp 1) / 2) ^ 2))
  have hk_pos : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk_ge
  have hk_ge1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by intro h; simp [h] at hk_pos)
  have hBC_le : (B.card : ℝ) / C.card ≤ Real.exp ((m : ℝ) - 1) := by
    have hinv : (B.card : ℝ) / C.card ≤ q⁻¹ := by
      rw [← inv_div]; exact inv_anti₀ hq_pos (min_le_right _ _)
    exact hinv.trans (by rw [← Real.exp_log (inv_pos.mpr hq_pos)]; exact Real.exp_le_exp.mpr (by linarith [Nat.le_ceil (1 + Real.log q⁻¹)]))
  let Ak := Fintype.piFinset (fun _ : Fin k => A)
  have hAk_ne : Ak.Nonempty := card_pos.mp (by simp [Ak, pow_pos hA.card_pos])
  have hAk_pos : (0 : ℝ) < Ak.card := Nat.cast_pos.mpr hAk_ne.card_pos
  have hAk_card : (Ak.card : ℝ) = (A.card : ℝ) ^ k := by simp [Ak]
  let gt (t : Fin k → G) (y : G) : ℝ := (∑ i : Fin k, indB (y - t i)) / k
  let Ft (t : Fin k → G) (x : G) : ℝ := massConv (gt t) (uniformMass C) x
  have hg_eq (y : G) : g y = (∑ a ∈ A, indB (y - a)) / A.card := by
    change ∑ z, uniformMass A (y - z) * indB z = _
    rw [← Fintype.sum_equiv (Equiv.subLeft y) (fun a => uniformMass A a * indB (y - a))
      (fun z => uniformMass A (y - z) * indB z) fun a => by simp [Equiv.subLeft_apply]]
    simp only [uniformMass, ite_mul, zero_mul, sum_ite_mem, univ_inter, ← mul_sum, div_eq_inv_mul]
  have hg_sum : ∑ y : G, g y = B.card := by
    simp_rw [hg_eq, ← sum_div]; rw [sum_comm]
    have hs (a : G) : ∑ y : G, indB (y - a) = B.card := by
      rw [Fintype.sum_equiv (Equiv.subRight a) (fun y => indB (y - a)) indB fun _ => rfl]; simp [indB]
    simp [hs, hAc.ne']
  let M (t : Fin k → G) : ℝ := (∑ y : G, (gt t y - g y) ^ (2 * m)) / C.card
  have hM_avg : (∑ t ∈ Ak, M t) / Ak.card ≤ (ε / (2 * r)) ^ (2 * m) / 2 := by
    have h1 : (∑ t ∈ Ak, ∑ y : G, (gt t y - g y) ^ (2 * m)) / Ak.card ≤ 2 * (4 * Real.exp 1 * m / k) ^ m * B.card := by
      rw [sum_comm, sum_div, ← hg_sum, mul_sum]
      refine sum_le_sum fun y _ => by
        simpa only [gt, hg_eq] using empirical_indicator_moment A hA (fun a => indB (y - a))
          (fun _ => by dsimp [indB]; split_ifs <;> norm_num) (fun _ => by dsimp [indB]; split_ifs <;> norm_num) hk_ge1 hm_ge1
    have h2 : (∑ t ∈ Ak, M t) / Ak.card ≤ 2 * (4 * Real.exp 1 * m / k) ^ m * ((B.card : ℝ) / C.card) := by
      simp only [M, ← sum_div]; rw [div_right_comm]
      exact (div_le_div_of_nonneg_right h1 hCc.le).trans_eq (by ring)
    refine h2.trans ?_
    have he1 : (4 : ℝ) ≤ 2 * Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hcoef : 4 * ((B.card : ℝ) / C.card) ≤ (2 * Real.exp 1) ^ m := by
      calc 4 * ((B.card : ℝ) / C.card) ≤ 2 * Real.exp 1 * Real.exp ((m : ℝ) - 1) :=
            mul_le_mul he1 hBC_le (by positivity) (by positivity)
        _ = 2 * Real.exp 1 ^ m := by rw [mul_assoc, ← Real.exp_add, show 1 + ((m : ℝ) - 1) = m by ring, ← Real.exp_nat_mul, mul_one]
        _ ≤ 2 ^ m * Real.exp 1 ^ m := by gcongr; exact le_self_pow₀ (by norm_num) (by omega)
        _ = (2 * Real.exp 1) ^ m := (mul_pow _ _ _).symm
    have hbase : 8 * Real.exp 1 ^ 2 * m / k ≤ (ε / (2 * r)) ^ 2 := by
      rw [div_le_iff₀ hk_pos]
      nlinarith [(div_le_iff₀ (by positivity : 0 < (ε / r) ^ 2)).mp hk_ge, show (ε / (2 * r)) ^ 2 = (ε / r) ^ 2 / 4 by ring]
    have hf : 2 * (2 * (4 * Real.exp 1 * m / k) ^ m * ((B.card : ℝ) / C.card)) ≤ ((ε / (2 * r)) ^ 2) ^ m :=
      calc _ = (4 * Real.exp 1 * m / k) ^ m * (4 * ((B.card : ℝ) / C.card)) := by ring
        _ ≤ (4 * Real.exp 1 * m / k) ^ m * (2 * Real.exp 1) ^ m := by gcongr
        _ = (8 * Real.exp 1 ^ 2 * m / k) ^ m := by rw [← mul_pow]; congr 1; ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hbase m
    rw [pow_mul]; linarith
  let Good := Ak.filter (fun t => M t ≤ (ε / (2 * r)) ^ (2 * m))
  have hGood_card : (Ak.card : ℝ) / 2 ≤ Good.card := by
    let Bad := Ak \ Good
    have hBad : (Bad.card : ℝ) * (ε / (2 * r)) ^ (2 * m) ≤ ∑ t ∈ Ak, M t := by
      calc _ = ∑ _t ∈ Bad, (ε / (2 * r)) ^ (2 * m) := by simp
        _ ≤ ∑ t ∈ Bad, M t := sum_le_sum fun t ht => by
            have ⟨h1, h2⟩ := mem_sdiff.mp ht; by_contra hlt; push Not at hlt; exact h2 (mem_filter.mpr ⟨h1, hlt.le⟩)
        _ ≤ ∑ t ∈ Ak, M t := sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ =>
            div_nonneg (sum_nonneg fun _ _ => (even_two_mul m).pow_nonneg _) hCc.le
    have hsum_le : ∑ t ∈ Ak, M t ≤ (Ak.card : ℝ) * ((ε / (2 * r)) ^ (2 * m) / 2) :=
      ((div_le_iff₀ hAk_pos).mp hM_avg).trans_eq (mul_comm _ _)
    have hp : 0 < (ε / (2 * r)) ^ (2 * m) := by positivity
    have hpart : (Good.card : ℝ) + Bad.card = Ak.card := by
      have h : Bad.card + Good.card = Ak.card := card_sdiff_add_card_eq_card (filter_subset _ Ak)
      exact_mod_cast (by omega : Good.card + Bad.card = Ak.card)
    nlinarith
  have hGood_pt (t : Fin k → G) (ht : t ∈ Good) (x : G) : |Ft t x - F x| ≤ ε / (2 * r) := by
    have hdiff : Ft t x - F x = (∑ c ∈ C, (gt t (x - c) - g (x - c))) / C.card := by
      simp only [Ft, F, massConv, uniformMass, mul_ite, mul_zero, sum_ite_mem, univ_inter,
        ← sum_sub_distrib, ← sub_mul, ← sum_mul, div_eq_mul_inv]
    have hpow : |Ft t x - F x| ^ (2 * m) ≤ (ε / (2 * r)) ^ (2 * m) := by
      rw [(even_two_mul m).pow_abs, hdiff]
      refine ((avg_pow_even_le C hC _ m).trans ?_).trans (mem_filter.mp ht).2
      refine div_le_div_of_nonneg_right ((sum_le_univ_sum_of_nonneg fun _ =>
        (even_two_mul m).pow_nonneg _).trans_eq (Fintype.sum_equiv (Equiv.subLeft x) _ _ fun _ => rfl)) hCc.le
    by_contra hlt; push Not at hlt
    linarith [pow_lt_pow_left₀ hlt (by positivity) (by omega : 2 * m ≠ 0)]
  let ASk := Fintype.piFinset (fun _ : Fin k => A + S)
  let fib (u : Fin k → G) := S.filter (fun s => (fun i => u i - s) ∈ Good)
  have hfib_sum : ∑ u ∈ ASk, (fib u).card = Good.card * S.card := by
    rw [← card_product, ← card_sigma]
    symm
    refine card_bij (fun p _ => ⟨fun i => p.1 i + p.2, p.2⟩) (fun p hp => by
        obtain ⟨h1, h2⟩ := mem_product.mp hp
        exact mem_sigma.mpr ⟨Fintype.mem_piFinset.mpr fun i => add_mem_add (Fintype.mem_piFinset.mp (filter_subset _ Ak h1) i) h2,
          mem_filter.mpr ⟨h2, by simpa using h1⟩⟩)
      (fun p₁ _ p₂ _ h => by
        have h2 : p₁.2 = p₂.2 := congrArg Sigma.snd h
        have h1 : (fun i => p₁.1 i + p₁.2) = fun i => p₂.1 i + p₂.2 := congrArg Sigma.fst h
        exact Prod.ext (funext fun i => add_right_cancel (b := p₂.2) (by simpa [h2] using congrFun h1 i)) h2)
      (fun q hq => by
        obtain ⟨hsS, hg⟩ := mem_filter.mp (mem_sigma.mp hq).2
        exact ⟨(fun i => q.1 i - q.2, q.2), mem_product.mpr ⟨hg, hsS⟩, by ext <;> simp⟩)
  obtain ⟨u, _, hmax⟩ := exists_max_image ASk (fun u => ((fib u).card : ℝ))
    (card_pos.mp (by simp [ASk, pow_pos (hA.add hS).card_pos]))
  let T := fib u
  have hT_size : (S.card : ℝ) / (2 * K ^ k) ≤ T.card := by
    have h1 : (Good.card : ℝ) * S.card ≤ ASk.card * T.card := by
      have hs : ∑ v ∈ ASk, ((fib v).card : ℝ) = Good.card * S.card := by exact_mod_cast hfib_sum
      exact hs.symm.trans_le ((sum_le_sum fun v hv => hmax v hv).trans_eq (by simp [T]))
    have hASk_le : (ASk.card : ℝ) ≤ K ^ k * Ak.card := by
      rw [hAk_card, show (ASk.card : ℝ) = ((A + S).card : ℝ) ^ k by simp [ASk], ← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hsmall k
    rw [div_le_iff₀ (by positivity)]
    have h2 : (Ak.card : ℝ) / 2 * S.card ≤ (K ^ k * Ak.card) * T.card :=
      ((mul_le_mul_of_nonneg_right hGood_card hSc.le).trans h1).trans (mul_le_mul_of_nonneg_right hASk_le (Nat.cast_nonneg _))
    exact le_of_mul_le_mul_left (by linarith : Ak.card * S.card ≤ Ak.card * (T.card * (2 * K ^ k))) hAk_pos
  obtain ⟨z, hz⟩ := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hT_size))
  refine ⟨T, z, filter_subset _ S, hz, hT_size, ?_⟩
  have hshift (y : G) (hy : y ∈ -z +ᵥ T) (x : G) : |F (x - y) - F x| ≤ ε / r := by
    obtain ⟨s, hs, rfl⟩ := mem_vadd_finset.mp hy
    have hFrel (w : G) : Ft (fun i => u i - s) w = Ft (fun i => u i - z) (w + (s - z)) := by
      refine sum_congr rfl fun c _ => ?_; congr 1; dsimp [gt]; congr 1
      exact sum_congr rfl fun i _ => by congr 1; abel
    have h1 := hGood_pt _ (mem_filter.mp hs).2 (x - (-z +ᵥ s))
    rw [hFrel, show x - (-z +ᵥ s) + (s - z) = x by simp [vadd_eq_add]; abel, abs_sub_comm] at h1
    linarith [abs_sub_le (F (x - (-z +ᵥ s))) (Ft (fun i => u i - z) x) (F x), hGood_pt _ (mem_filter.mp hz).2 x,
      show ε / (2 * r) + ε / (2 * r) = ε / r by ring]
  have hind (j : ℕ) : ∀ x : G, |smoothMass (uniformMass (-z +ᵥ T)) F j x - F x| ≤ j * (ε / r) := by
    induction j with
    | zero => intro x; simp [smoothMass]
    | succ j ih =>
      intro x; let X := -z +ᵥ T
      have hX_ne : X.Nonempty := ⟨0, mem_vadd_finset.mpr ⟨z, hz, by simp⟩⟩
      have hsum1 : ∑ y : G, uniformMass X y = 1 := by simp [uniformMass, hX_ne.card_ne_zero]
      have hsplit : smoothMass (uniformMass X) F (j + 1) x - F x =
          ∑ y : G, uniformMass X y * ((smoothMass (uniformMass X) F j (x - y) - F (x - y)) + (F (x - y) - F x)) := by
        change (∑ y : G, uniformMass X (x - y) * smoothMass (uniformMass X) F j y) - F x = _
        rw [Fintype.sum_equiv (Equiv.subLeft x) _ (fun y => uniformMass X y * smoothMass (uniformMass X) F j (x - y))
          (fun y => by simp [Equiv.subLeft_apply])]
        conv_lhs => rw [show F x = ∑ y : G, uniformMass X y * F x by rw [← sum_mul, hsum1, one_mul]]
        rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
      rw [hsplit]
      calc |∑ y : G, _| ≤ ∑ y : G, |_| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ y : G, uniformMass X y * ((j : ℝ) * (ε / r) + ε / r) := sum_le_sum fun y _ => by
            by_cases hy : y ∈ X
            · have hu : 0 ≤ uniformMass X y := by simp [uniformMass, hy]
              rw [abs_mul, abs_of_nonneg hu]
              exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (ih (x - y)) (hshift y hy x))) hu
            · simp [uniformMass, hy]
        _ = ((j + 1 : ℕ) : ℝ) * (ε / r) := by rw [← sum_mul, hsum1, one_mul]; push_cast; ring
  exact fun x => (hind r x).trans_eq (mul_div_cancel₀ _ hrp.ne')

private noncomputable def toAddCharacter {G : Type*} [Fintype G] [AddCommGroup G]
    (ψ : AddChar G ℂ) : AddCharacter G := by
  let e := AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)
  have he (u : AddCircle (1 : ℝ)) : e u = AddCircle.toCircle u := AddCircle.homeomorphCircle_apply _ u
  exact
    { toFun := fun x => e.symm ((AddChar.circleEquivComplex.symm ψ) x)
      map_zero' := e.injective (by rw [e.apply_symm_apply, he, AddCircle.toCircle_zero, AddChar.map_zero_eq_one])
      map_add' := fun x y => e.injective (by
        rw [e.apply_symm_apply, he, AddCircle.toCircle_add, ← he, ← he, e.apply_symm_apply, e.apply_symm_apply, AddChar.map_add_eq_mul]) }

lemma norm_one_sub_char_le {G : Type*} [Fintype G] [AddCommGroup G] (ψ : AddChar G ℂ) (x : G) :
    ‖1 - ψ x‖ ≤ 2 * Real.pi * ‖toAddCharacter ψ x‖ := by
  let a := BohrSet.phase (toAddCharacter ψ x)
  have hψ : ψ x = Complex.exp (((2 * Real.pi * a : ℝ) : ℂ) * Complex.I) := by
    have h1 : (AddCircle.toCircle (toAddCharacter ψ x) : ℂ) = ψ x := by
      have : AddCircle.toCircle (toAddCharacter ψ x) = (AddChar.circleEquivComplex.symm ψ) x := by
        rw [← AddCircle.homeomorphCircle_apply (by norm_num : (1 : ℝ) ≠ 0)]; simp [toAddCharacter]
      rw [this]; exact DFunLike.congr_fun (AddChar.circleEquivComplex.apply_symm_apply ψ) x
    rw [← h1, show toAddCharacter ψ x = (a : AddCircle (1 : ℝ)) from (BohrSet.coe_phase _).symm]
    simp only [AddCircle.toCircle_apply_mk, Circle.coe_exp]; congr 1; push_cast; field_simp
  rw [hψ, BohrSet.norm_eq_abs_phase]
  have hsq : ‖(1 : ℂ) - Complex.exp (((2 * Real.pi * a : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤ (2 * Real.pi * |a|) ^ 2 := by
    set θ := 2 * Real.pi * a
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
      Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub]
    have hcos := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at hcos
    have hs : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := θ / 2)) 2
    have hth : (2 * Real.pi * |a|) ^ 2 = θ ^ 2 := by simp only [θ, mul_pow, sq_abs]
    rw [hth]; nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq (θ / 2)]
  exact le_of_sq_le_sq hsq (by positivity)

private def LocalDissoc {G : Type*} [AddCommGroup G] (B' : Finset G) (Δ : Finset (AddChar G ℂ)) : Prop :=
  ∀ S ⊆ Δ, S.Nonempty → ∀ U ⊆ S, ‖∑ y ∈ B', ((∑ γ ∈ U, γ) - ∑ γ ∈ S \ U, γ) y‖ ≤ (B'.card : ℝ) / 2

lemma local_chang_card_bound {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (X B' Bplus : Finset G) (hX : X.Nonempty) (hB' : B'.Nonempty) (Δ : Finset (AddChar G ℂ))
    (hspec : ∀ γ ∈ Δ, (X.card : ℝ) / 2 ≤ ‖∑ x ∈ X, γ x‖) (hdissoc : LocalDissoc B' Δ)
    (hcov : ∀ x ∈ X, ∀ t : Fin (2 * Δ.card) → G, (∀ i, t i ∈ B') → x - ∑ i, t i ∈ Bplus) :
    Real.exp ((Δ.card : ℝ) / 8) ≤ 2 * (Bplus.card : ℝ) / X.card := by
  classical
  let r := 2 * Δ.card
  let B'r := Fintype.piFinset (fun _ : Fin r => B')
  have hB'c : (0 : ℝ) < B'.card := Nat.cast_pos.mpr hB'.card_pos
  have hXc : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
  have hB'r_card : (B'r.card : ℝ) = (B'.card : ℝ) ^ r := by simp [B'r]
  have hB'r_pos : (0 : ℝ) < B'r.card := by rw [hB'r_card]; positivity
  let h (x : G) : ℝ := (∑ t ∈ B'r, if x - ∑ i, t i ∈ Bplus then (1 : ℝ) else 0) / B'r.card
  have hh_nn (x : G) : 0 ≤ h x := div_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) hB'r_pos.le
  have hh_one (x : G) (hx : x ∈ X) : h x = 1 := by
    simp only [h]
    rw [sum_congr rfl fun t ht => if_pos (hcov x hx t fun i => Fintype.mem_piFinset.mp ht i),
      sum_const, nsmul_eq_mul, mul_one, div_self hB'r_pos.ne']
  have hh_char (χ : AddChar G ℂ) : ∑ x : G, (h x : ℂ) * χ x =
      (∑ z ∈ Bplus, χ z) * ((∑ y ∈ B', χ y) / (B'.card : ℂ)) ^ r := by
    have h1 (x : G) : (h x : ℂ) * χ x = (∑ t ∈ B'r, (if x - ∑ i, t i ∈ Bplus then (1 : ℂ) else 0) * χ x) / (B'r.card : ℂ) := by
      simp only [h, Complex.ofReal_div, Complex.ofReal_sum, div_mul_eq_mul_div, sum_mul]
      congr 1; exact sum_congr rfl fun _ _ => by split_ifs <;> simp
    simp_rw [h1, ← sum_div]; rw [sum_comm]
    have hin (t : Fin r → G) : ∑ x : G, (if x - ∑ i, t i ∈ Bplus then (1 : ℂ) else 0) * χ x =
        (∑ z ∈ Bplus, χ z) * ∏ i : Fin r, χ (t i) := by
      rw [Fintype.sum_equiv (Equiv.subRight (∑ i, t i)) _
        (fun z => (if z ∈ Bplus then (1 : ℂ) else 0) * χ (z + ∑ i, t i))
        fun x => by simp [Equiv.subRight_apply, sub_add_cancel]]
      have hχs (s : Finset (Fin r)) : χ (∑ i ∈ s, t i) = ∏ i ∈ s, χ (t i) := by
        induction s using Finset.induction <;> simp [*, AddChar.map_add_eq_mul]
      simp only [ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter, AddChar.map_add_eq_mul, hχs, ← sum_mul]
    simp_rw [hin]; rw [← mul_sum]
    have hprod : ∑ t ∈ B'r, ∏ i : Fin r, χ (t i) = (∑ y ∈ B', χ y) ^ r := by
      have hp := (Fintype.prod_sum (fun _ : Fin r => fun y : G => if y ∈ B' then χ y else 0)).symm
      simp only [prod_const, card_univ, Fintype.card_fin, sum_ite_mem, univ_inter] at hp
      rw [← hp]; symm
      refine (sum_subset (subset_univ B'r) fun t _ ht => ?_).symm.trans (sum_congr rfl fun t ht =>
        prod_congr rfl fun i _ => if_pos (Fintype.mem_piFinset.mp ht i))
      have : ∃ i : Fin r, t i ∉ B' := by by_contra hall; push Not at hall; exact ht (Fintype.mem_piFinset.mpr hall)
      obtain ⟨i, hi⟩ := this; exact prod_eq_zero (mem_univ i) (if_neg hi)
    rw [hprod, show (B'r.card : ℂ) = (B'.card : ℂ) ^ r by exact_mod_cast hB'r_card, mul_div_assoc, div_pow]
  let θ (γ : AddChar G ℂ) : ℂ := let s := ∑ x ∈ X, γ x; if s = 0 then 1 else starRingEnd ℂ s / (‖s‖ : ℂ)
  have hθ_norm (γ : AddChar G ℂ) : ‖θ γ‖ = 1 := by
    dsimp [θ]; split_ifs with hs
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (norm_pos_iff.mpr hs), div_self (norm_ne_zero_iff.mpr hs)]
  have hθ_sum (γ : AddChar G ℂ) (hγ : γ ∈ Δ) : (X.card : ℝ) / 2 ≤ ∑ x ∈ X, (θ γ * γ x).re := by
    have hs : ∑ x ∈ X, γ x ≠ 0 := fun h0 => by linarith [hspec γ hγ, h0 ▸ norm_zero (E := ℂ)]
    have heq : ∑ x ∈ X, (θ γ * γ x).re = ‖∑ x ∈ X, γ x‖ := by
      rw [← Complex.re_sum, ← mul_sum]
      simp only [θ, if_neg hs, div_mul_eq_mul_div, Complex.conj_mul', sq]
      rw [mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hs)), Complex.ofReal_re]
    linarith [hspec γ hγ]
  let c := Real.cosh (1 / 2); let s := Real.sinh (1 / 2) / c
  have hc_pos : 0 < c := Real.cosh_pos _
  have hs_pos : 0 < s := div_pos (Real.sinh_pos_iff.mpr (by norm_num)) hc_pos
  have hs_lt1 : s < 1 := (div_lt_one hc_pos).mpr (by
    linarith [Real.exp_pos (-(1 / 2 : ℝ)), show Real.cosh (1 / 2) - Real.sinh (1 / 2) = Real.exp (-(1 / 2)) by rw [Real.cosh_eq, Real.sinh_eq]; ring])
  let R (x : G) : ℝ := ∏ γ ∈ Δ, (1 + s * (θ γ * γ x).re)
  have habs_re (γ : AddChar G ℂ) (x : G) : |(θ γ * γ x).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, hθ_norm, AddChar.norm_apply, mul_one])
  have hR_nn (x : G) : 0 ≤ R x := prod_nonneg fun γ _ => by nlinarith [(abs_le.mp (habs_re γ x)).1]
  have hlb : (X.card : ℝ) * Real.exp ((Δ.card : ℝ) / 4) ≤ c ^ Δ.card * ∑ x : G, h x * R x := by
    have havg : (Δ.card : ℝ) / 4 ≤ (X.card : ℝ)⁻¹ * ∑ x ∈ X, (1 / 2 : ℝ) * ∑ γ ∈ Δ, (θ γ * γ x).re := by
      rw [le_inv_mul_iff₀ hXc, ← mul_sum, sum_comm]
      have := sum_le_sum hθ_sum; simp only [sum_const, nsmul_eq_mul] at this; linarith
    have hj := convexOn_exp.map_sum_le (t := X) (w := fun _ => (X.card : ℝ)⁻¹)
      (p := fun x => (1 / 2 : ℝ) * ∑ γ ∈ Δ, (θ γ * γ x).re) (fun _ _ => by positivity) (by simp [hX.card_ne_zero]) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hj; rw [← mul_sum (s := X) (a := (X.card : ℝ)⁻¹), ← mul_sum (s := X) (a := (X.card : ℝ)⁻¹)] at hj
    have hjen : (X.card : ℝ) * Real.exp ((Δ.card : ℝ) / 4) ≤ ∑ x ∈ X, Real.exp ((1 / 2 : ℝ) * ∑ γ ∈ Δ, (θ γ * γ x).re) :=
      (le_inv_mul_iff₀ hXc).mp ((Real.exp_le_exp.mpr havg).trans hj)
    refine hjen.trans ((sum_le_sum fun x hx => ?_).trans ((mul_sum _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg fun x => mul_nonneg (hh_nn x) (hR_nn x)) (pow_nonneg hc_pos.le _))))
    rw [hh_one x hx, one_mul, mul_sum, Real.exp_sum, ← prod_const, ← prod_mul_distrib]
    refine Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun γ _ => ?_
    set u := (θ γ * γ x).re
    have ⟨h1, h2⟩ := abs_le.mp (habs_re γ x)
    have hc := convexOn_exp.2 (Set.mem_univ (1 / 2 : ℝ)) (Set.mem_univ (-(1 / 2 : ℝ)))
      (show 0 ≤ (1 + u) / 2 by linarith) (show 0 ≤ (1 - u) / 2 by linarith) (by ring)
    simp only [smul_eq_mul] at hc
    calc Real.exp (1 / 2 * u) = Real.exp ((1 + u) / 2 * (1 / 2) + (1 - u) / 2 * -(1 / 2)) := by ring_nf
      _ ≤ (1 + u) / 2 * Real.exp (1 / 2) + (1 - u) / 2 * Real.exp (-(1 / 2)) := hc
      _ = c * (1 + s * u) := by dsimp [c, s]; rw [Real.cosh_eq, Real.sinh_eq]; field_simp [hc_pos.ne']; ring
  let χs (S U : Finset (AddChar G ℂ)) : AddChar G ℂ := (∑ γ ∈ U, γ) - ∑ γ ∈ S \ U, γ
  let wt (S U : Finset (AddChar G ℂ)) : ℂ := ((s / 2 : ℝ) : ℂ) ^ S.card * (∏ γ ∈ U, θ γ) * ∏ γ ∈ S \ U, starRingEnd ℂ (θ γ)
  have hub : ∑ x : G, h x * R x ≤ 2 * (Bplus.card : ℝ) := by
    have hR_exp (x : G) : (R x : ℂ) = ∑ S ∈ Δ.powerset, ∑ U ∈ S.powerset, wt S U * χs S U x := by
      have hterm (γ : AddChar G ℂ) : ((1 + s * (θ γ * γ x).re : ℝ) : ℂ) =
          (((s / 2 : ℝ) : ℂ) * θ γ * γ x + ((s / 2 : ℝ) : ℂ) * starRingEnd ℂ (θ γ) * (-γ) x) + 1 := by
        push_cast; rw [Complex.re_eq_add_conj, map_mul, ← AddChar.map_neg_eq_conj, AddChar.neg_apply]; ring
      simp only [R, Complex.ofReal_prod, hterm]; rw [prod_add]
      refine sum_congr rfl fun S _ => ?_; simp only [prod_const_one, mul_one]; rw [prod_add]
      refine sum_congr rfl fun U hU => ?_
      have hcard : U.card + (S \ U).card = S.card := by rw [add_comm]; exact card_sdiff_add_card_eq_card (mem_powerset.mp hU)
      simp only [prod_mul_distrib, prod_const, wt, χs]
      have hneg : ∏ γ ∈ S \ U, (-γ) x = (∏ γ ∈ S \ U, γ x)⁻¹ := by
        rw [← prod_inv_distrib]; exact prod_congr rfl fun _ _ => by rw [AddChar.neg_apply, AddChar.map_neg_eq_inv]
      rw [sub_eq_add_neg, AddChar.add_apply, AddChar.sum_apply, AddChar.neg_apply, AddChar.map_neg_eq_inv,
        AddChar.sum_apply, ← hneg, ← hcard, pow_add]; ring
    have hsumC : ((∑ x : G, h x * R x : ℝ) : ℂ) = (Bplus.card : ℂ) +
        ∑ S ∈ Δ.powerset.erase ∅, ∑ U ∈ S.powerset, wt S U *
          ((∑ z ∈ Bplus, χs S U z) * ((∑ y ∈ B', χs S U y) / (B'.card : ℂ)) ^ r) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, hR_exp, mul_sum]; rw [sum_comm]
      rw [← add_sum_erase _ _ (empty_mem_powerset Δ)]
      congr 1
      · have h0 := hh_char 0; simp [wt, χs] at h0 ⊢
        rw [div_self (Nat.cast_ne_zero.mpr hB'.card_ne_zero : (B'.card : ℂ) ≠ 0), one_pow, mul_one] at h0; exact h0
      · refine sum_congr rfl fun S _ => ?_; rw [sum_comm]
        refine sum_congr rfl fun U _ => ?_
        rw [← hh_char (χs S U), mul_sum]; exact sum_congr rfl fun _ _ => by ring
    have hnorm : ‖((∑ x : G, h x * R x : ℝ) : ℂ)‖ ≤ 2 * (Bplus.card : ℝ) := by
      rw [hsumC]; refine (norm_add_le _ _).trans ?_; rw [Complex.norm_natCast]
      have h2 : ‖∑ S ∈ Δ.powerset.erase ∅, ∑ U ∈ S.powerset, wt S U *
          ((∑ z ∈ Bplus, χs S U z) * ((∑ y ∈ B', χs S U y) / (B'.card : ℂ)) ^ r)‖ ≤ Bplus.card := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ S ∈ Δ.powerset.erase ∅, ‖∑ U ∈ S.powerset, _‖
            ≤ ∑ S ∈ Δ.powerset.erase ∅, ∑ U ∈ S.powerset, (s / 2) ^ S.card * (Bplus.card : ℝ) * (1 / 2 : ℝ) ^ r := by
              refine sum_le_sum fun S hS => (norm_sum_le _ _).trans (sum_le_sum fun U hU => ?_)
              simp only [wt, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_prod, hθ_norm,
                Complex.norm_conj, prod_const_one, mul_one, norm_div, Complex.norm_natCast,
                abs_of_pos hs_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              have hbp : ‖∑ z ∈ Bplus, χs S U z‖ ≤ Bplus.card := (norm_sum_le _ _).trans (by simp [AddChar.norm_apply])
              have hbd : ‖∑ y ∈ B', χs S U y‖ / B'.card ≤ 1 / 2 := (div_le_iff₀ hB'c).mpr (by
                simpa [div_eq_inv_mul, mul_comm] using hdissoc S (mem_powerset.mp (mem_of_mem_erase hS))
                  (nonempty_iff_ne_empty.mpr (ne_of_mem_erase hS)) U (mem_powerset.mp hU))
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul hbp (pow_le_pow_left₀ (by positivity) hbd r) (by positivity) (Nat.cast_nonneg _)) (by positivity)
          _ ≤ ∑ S ∈ Δ.powerset, ∑ _U ∈ S.powerset, (s / 2) ^ S.card * (Bplus.card : ℝ) * (1 / 2 : ℝ) ^ r :=
              sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => sum_nonneg fun _ _ => by positivity
          _ = (Bplus.card : ℝ) * ((1 + s) ^ Δ.card * (1 / 2 : ℝ) ^ r) := by
              have hin (S : Finset (AddChar G ℂ)) : ∑ _U ∈ S.powerset, (s / 2) ^ S.card * (Bplus.card : ℝ) * (1 / 2 : ℝ) ^ r =
                  s ^ S.card * ((Bplus.card : ℝ) * (1 / 2 : ℝ) ^ r) := by
                rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
                have : (2 : ℝ) ^ S.card * (s / 2) ^ S.card = s ^ S.card := by rw [← mul_pow]; congr 1; ring
                linear_combination ((Bplus.card : ℝ) * (1 / 2 : ℝ) ^ r) * this
              rw [sum_congr rfl fun S _ => hin S, ← sum_mul]
              have hp : ∑ S ∈ Δ.powerset, s ^ S.card = (1 + s) ^ Δ.card := by
                simpa [prod_const, add_comm] using (Finset.prod_add (fun _ : AddChar G ℂ => s) (fun _ => (1 : ℝ)) Δ).symm
              rw [hp]; ring
          _ ≤ Bplus.card := by
              refine (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)).trans_eq (mul_one _)
              calc (1 + s) ^ Δ.card * (1 / 2 : ℝ) ^ r
                  ≤ (2 : ℝ) ^ Δ.card * ((1 / 2 : ℝ) ^ Δ.card) ^ 2 := by
                    rw [show (1 / 2 : ℝ) ^ r = ((1 / 2 : ℝ) ^ Δ.card) ^ 2 by dsimp [r]; rw [mul_comm, pow_mul]]
                    gcongr; linarith
                _ = ((2 * (1 / 2 : ℝ)) ^ Δ.card) * (1 / 2 : ℝ) ^ Δ.card := by rw [mul_pow]; ring
                _ ≤ 1 := by norm_num; exact pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun x _ => mul_nonneg (hh_nn x) (hR_nn x))] at hnorm
    exact hnorm
  have hc_le : c ^ Δ.card ≤ Real.exp ((Δ.card : ℝ) / 8) :=
    (pow_le_pow_left₀ hc_pos.le (cosh_le_exp_half_sq _) _).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
  have hcomb : (X.card : ℝ) * (Real.exp ((Δ.card : ℝ) / 8) * Real.exp ((Δ.card : ℝ) / 8)) ≤
      Real.exp ((Δ.card : ℝ) / 8) * (2 * (Bplus.card : ℝ)) := by
    rw [← Real.exp_add, show (Δ.card : ℝ) / 8 + (Δ.card : ℝ) / 8 = (Δ.card : ℝ) / 4 by ring]
    exact hlb.trans (mul_le_mul hc_le hub (sum_nonneg fun x _ => mul_nonneg (hh_nn x) (hR_nn x)) (Real.exp_pos _).le)
  rw [le_div_iff₀ hXc]
  exact le_of_mul_le_mul_left (by linarith : Real.exp ((Δ.card : ℝ) / 8) * (Real.exp ((Δ.card : ℝ) / 8) * X.card) ≤ _) (Real.exp_pos _)

private noncomputable def spectralDimension {G : Type*} [Fintype G] [AddCommGroup G]
    (B : BohrSet G) (X : Finset G) : ℕ :=
  ⌈8 * (1 + Real.log (2 * B.carrier.card / (X.card : ℝ)))⌉₊ + 1

open scoped Classical in
theorem regular_spectral_refinement {G : Type*} [Fintype G] [AddCommGroup G]
    (B : BohrSet G) (hB : B.Regular) (X : Finset G) (hX : X.Nonempty) (hXB : X ⊆ B.carrier)
    (ρ ν : ℝ≥0) (hρ : ρ ≤ 1) (hwidth : ∀ γ ∈ B.frequencies, ρ ≤ B.width γ) (hν : ν ≤ 1) :
    ∃ (D : Finset (AddCharacter G)) (R : BohrSet G) (ρ' : ℝ≥0),
      D.card ≤ spectralDimension B X ∧ R.frequencies = B.frequencies ∪ D ∧ R.Regular ∧
      (∀ γ, R.width γ = ρ') ∧
      ρ * ν / (400000 * (max B.rank 1 : ℕ) ^ 2 * (2 * (spectralDimension B X : ℝ≥0) + 1)) ≤ ρ' ∧
      ∀ t ∈ R.carrier, ∀ ψ : AddChar G ℂ, (X.card : ℝ) / 2 ≤ ‖∑ x ∈ X, ψ x‖ → ‖1 - ψ t‖ ≤ ν := by
  classical
  let d : ℝ≥0 := (max B.rank 1 : ℕ); let n := spectralDimension B X
  have hd : 1 ≤ d := by dsimp [d]; exact_mod_cast le_max_right B.rank 1
  have hd₀ : 0 < d := zero_lt_one.trans_le hd
  let a : ℝ≥0 := (100 * d * (2 * (n : ℝ≥0) + 1))⁻¹
  obtain ⟨u, hu_lo, hu_hi, hreg'⟩ := (B.dilate a).exists_regular_dilate
  let B' := (B.dilate a).dilate u; let τ : ℝ≥0 := 1 / (100 * d); let Bplus := B.dilate (1 + τ)
  have hBplus : (Bplus.carrier.card : ℝ) ≤ 2 * B.carrier.card := B.card_widen_le_two hB le_rfl
  have hlt_n (Δ : Finset (AddChar G ℂ)) (hsp : ∀ γ ∈ Δ, (X.card : ℝ) / 2 ≤ ‖∑ x ∈ X, γ x‖)
      (hdiss : LocalDissoc B'.carrier Δ) : Δ.card < n := by
    by_contra hge; push Not at hge
    obtain ⟨Δ₀, hΔ₀_sub, hΔ₀_card⟩ := exists_subset_card_eq hge
    have hcov : ∀ x ∈ X, ∀ t : Fin (2 * Δ₀.card) → G, (∀ i, t i ∈ B'.carrier) → x - ∑ i, t i ∈ Bplus.carrier := by
      intro x hx t ht; rw [BohrSet.mem_carrier]; intro γ hγ
      have htri : ‖γ (x - ∑ i, t i)‖ ≤ ‖γ x‖ + ∑ i, ‖γ (t i)‖ := by
        rw [map_sub, map_sum]; exact (norm_sub_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      have hsum_le : ∑ i : Fin (2 * Δ₀.card), ‖γ (t i)‖ ≤ (2 * (n : ℝ)) * ((a * B.width γ : ℝ≥0) : ℝ) := by
        calc _ ≤ ∑ _i : Fin (2 * Δ₀.card), ((u * a * B.width γ : ℝ≥0) : ℝ) := sum_le_sum fun i _ => by
              simpa [B', BohrSet.dilate, mul_assoc] using (B'.mem_carrier (t i)).mp (ht i) γ hγ
          _ = (2 * (n : ℝ)) * ((u * a * B.width γ : ℝ≥0) : ℝ) := by
              rw [sum_const, card_univ, Fintype.card_fin, hΔ₀_card, nsmul_eq_mul]; push_cast; ring
          _ ≤ _ := by
              gcongr; exact_mod_cast (mul_le_of_le_one_left zero_le hu_hi : u * a ≤ a)
      have h2na : (2 * (n : ℝ)) * (a : ℝ) ≤ (τ : ℝ) := by
        have hdR : (0 : ℝ) < d := by exact_mod_cast hd₀
        dsimp [a, τ]; push_cast; rw [one_div, mul_inv_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
        nlinarith
      have hxγ := (B.mem_carrier x).mp (hXB hx) γ hγ
      change ‖γ (x - ∑ i, t i)‖ ≤ (((1 + τ) * B.width γ : ℝ≥0) : ℝ)
      have hm : (2 * (n : ℝ)) * ((a * B.width γ : ℝ≥0) : ℝ) ≤ (τ : ℝ) * (B.width γ : ℝ) := by
        push_cast; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2na (NNReal.coe_nonneg _)
      push_cast; linarith
    have hbd := local_chang_card_bound X B'.carrier Bplus.carrier hX B'.carrier_nonempty Δ₀
      (fun γ hγ => hsp γ (hΔ₀_sub hγ)) (fun S hS hSne U hU => hdiss S (hS.trans hΔ₀_sub) hSne U hU) hcov
    rw [hΔ₀_card] at hbd
    have hXc : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
    have hBc : (0 : ℝ) < B.carrier.card := Nat.cast_pos.mpr B.carrier_nonempty.card_pos
    have hupper : Real.exp ((n : ℝ) / 8) ≤ 4 * (B.carrier.card : ℝ) / X.card :=
      hbd.trans ((div_le_div_iff_of_pos_right hXc).mpr (by linarith))
    have hstrict : 4 * (B.carrier.card : ℝ) / X.card < Real.exp ((n : ℝ) / 8) :=
      calc 4 * (B.carrier.card : ℝ) / X.card = 2 * (2 * (B.carrier.card : ℝ) / X.card) := by ring
        _ < Real.exp 1 * (2 * (B.carrier.card : ℝ) / X.card) := by
            gcongr; linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        _ = Real.exp (1 + Real.log (2 * (B.carrier.card : ℝ) / X.card)) := by rw [Real.exp_add, Real.exp_log (by positivity)]
        _ < Real.exp ((n : ℝ) / 8) := Real.exp_lt_exp.mpr (by
            have := Nat.le_ceil (8 * (1 + Real.log (2 * B.carrier.card / (X.card : ℝ))))
            dsimp [n, spectralDimension]; push_cast; linarith)
    linarith
  let P (k : ℕ) : Prop := ∃ Δ : Finset (AddChar G ℂ), Δ.card = k ∧
    (∀ γ ∈ Δ, (X.card : ℝ) / 2 ≤ ‖∑ x ∈ X, γ x‖) ∧ LocalDissoc B'.carrier Δ
  let S_k := (range n).filter P
  have hSk_ne : S_k.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _), ⟨∅, rfl, by simp, fun S hS hSne => by simp [subset_empty.mp hS] at hSne⟩⟩⟩
  obtain ⟨Δ, hΔ_card, hΔ_spec, hΔ_diss⟩ := (mem_filter.mp (max'_mem S_k hSk_ne)).2
  have hΔ_le : Δ.card ≤ n := (hΔ_card.trans_lt (mem_range.mp (mem_filter.mp (max'_mem S_k hSk_ne)).1)).le
  let D := Δ.image toAddCharacter; let σ : ℝ≥0 := ν / (1000 * d); let w : ℝ≥0 := ρ * a * σ / 2
  let base : BohrSet G := ⟨B.frequencies ∪ D, fun _ => w⟩
  obtain ⟨scale, hscale_lo, hscale_hi, hR⟩ := base.exists_regular_dilate
  refine ⟨D, base.dilate scale, scale * w, card_image_le.trans hΔ_le, rfl, hR, fun _ => rfl, ?_, ?_⟩
  · change ρ * ν / (400000 * d ^ 2 * (2 * (n : ℝ≥0) + 1)) ≤ scale * w
    calc _ = (1 / 2 : ℝ≥0) * w := by rw [show w = ρ * a * (ν / (1000 * d)) / 2 from rfl]; dsimp [a]; field_simp; ring
      _ ≤ scale * w := by gcongr
  have hsw : scale * w ≤ w := mul_le_of_le_one_left zero_le hscale_hi
  have hσ_le : σ ≤ 1 / (100 * d) := by
    rw [← NNReal.coe_le_coe]; dsimp [σ]
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd₀
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (ν : ℝ) ≤ 1 by exact_mod_cast hν]
  have hw_phase : 2 * Real.pi * ((Δ.card : ℝ) * (w : ℝ)) ≤ (ν : ℝ) / 2 := by
    have hnw : (n : ℝ) * (w : ℝ) ≤ (ν : ℝ) / 100 := by
      have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hρR : (ρ : ℝ) ≤ 1 := by exact_mod_cast hρ
      have hνR : (0 : ℝ) ≤ ν := NNReal.coe_nonneg ν
      have hσR : (σ : ℝ) ≤ ν := by dsimp [σ]; exact div_le_self hνR (by linarith)
      have haR : (a : ℝ) * (100 * (n : ℝ)) ≤ 1 := by
        dsimp [a]; push_cast; rw [inv_mul_le_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      calc (n : ℝ) * (w : ℝ) = (n : ℝ) * ((ρ : ℝ) * (a : ℝ) * (σ : ℝ) / 2) := by push_cast [w]; ring
        _ ≤ (n : ℝ) * (1 * (a : ℝ) * (ν : ℝ) / 2) := by gcongr
        _ ≤ (ν : ℝ) / 100 := by nlinarith
    have h1 : (Δ.card : ℝ) * (w : ℝ) ≤ (ν : ℝ) / 100 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hΔ_le) (NNReal.coe_nonneg w)).trans hnw
    nlinarith [Real.pi_lt_four, NNReal.coe_nonneg ν, mul_nonneg (Nat.cast_nonneg (α := ℝ) Δ.card) (NNReal.coe_nonneg w)]
  intro t ht ψ hψ
  have hchar_bd (γ : AddChar G ℂ) (hγ : γ ∈ Δ) : ‖1 - γ t‖ ≤ 2 * Real.pi * (w : ℝ) := by
    have htγ : ‖toAddCharacter γ t‖ ≤ ((scale * w : ℝ≥0) : ℝ) :=
      ((base.dilate scale).mem_carrier t).mp ht _ (mem_union_right _ (mem_image_of_mem _ hγ))
    exact (norm_one_sub_char_le γ t).trans (mul_le_mul_of_nonneg_left (htγ.trans (by exact_mod_cast hsw)) (by positivity))
  by_cases hψΔ : ψ ∈ Δ
  · have h1 : (1 : ℝ) ≤ Δ.card := by exact_mod_cast card_pos.mpr ⟨ψ, hψΔ⟩
    calc ‖1 - ψ t‖ ≤ 2 * Real.pi * (w : ℝ) := hchar_bd ψ hψΔ
      _ ≤ 2 * Real.pi * ((Δ.card : ℝ) * (w : ℝ)) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (NNReal.coe_nonneg w) h1) (by positivity)
      _ ≤ (ν : ℝ) := by linarith [NNReal.coe_nonneg ν]
  · have hnot_diss : ¬ LocalDissoc B'.carrier (insert ψ Δ) := fun hdiss => by
      have hsp' : ∀ γ ∈ insert ψ Δ, (X.card : ℝ) / 2 ≤ ‖∑ x ∈ X, γ x‖ := fun γ hγ => by
        rcases mem_insert.mp hγ with rfl | hγ'; exact hψ; exact hΔ_spec γ hγ'
      have hci : (insert ψ Δ).card = S_k.max' hSk_ne + 1 := by rw [card_insert_of_notMem hψΔ, hΔ_card]
      have hmem : S_k.max' hSk_ne + 1 ∈ S_k := mem_filter.mpr ⟨mem_range.mpr (hci ▸ hlt_n _ hsp' hdiss), ⟨_, hci, hsp', hdiss⟩⟩
      exact absurd (le_max' S_k _ hmem) (by omega)
    unfold LocalDissoc at hnot_diss; push Not at hnot_diss
    obtain ⟨S, hS_sub, hS_ne, U, hU_sub, hbig⟩ := hnot_diss
    have hψS : ψ ∈ S := by
      by_contra hnot
      linarith [hΔ_diss S (fun γ hγ => (mem_insert.mp (hS_sub hγ)).resolve_left fun h => hnot (h ▸ hγ)) hS_ne U hU_sub]
    let S' := S.erase ψ
    have hS'Δ : S' ⊆ Δ := fun γ hγ => (mem_insert.mp (hS_sub (mem_of_mem_erase hγ))).resolve_left (ne_of_mem_erase hγ)
    let U' := if ψ ∈ U then U.erase ψ else S' \ U
    have hU'S' : U' ⊆ S' := by dsimp [U']; split_ifs; exact erase_subset_erase ψ hU_sub; exact sdiff_subset
    let χ : AddChar G ℂ := ψ + ((∑ γ ∈ U', γ) - ∑ γ ∈ S' \ U', γ)
    have hχ_big : (B'.carrier.card : ℝ) / 2 < ‖∑ y ∈ B'.carrier, χ y‖ := by
      by_cases hψU : ψ ∈ U
      · have hU'_eq : U' = U.erase ψ := if_pos hψU
        have hdiff_eq : S' \ U' = S \ U := by
          ext γ; simp only [S', hU'_eq, mem_sdiff, mem_erase]
          exact ⟨fun ⟨⟨hne, hγS⟩, hn⟩ => ⟨hγS, fun h => hn ⟨hne, h⟩⟩, fun ⟨hγS, hn⟩ => ⟨⟨fun h => hn (h ▸ hψU), hγS⟩, fun h => hn h.2⟩⟩
        have hχ_eq : χ = (∑ γ ∈ U, γ) - ∑ γ ∈ S \ U, γ := by
          dsimp [χ]; rw [hdiff_eq, hU'_eq, ← add_sub_assoc, add_sum_erase U (fun γ => γ) hψU]
        rwa [hχ_eq]
      · have hU'_eq : U' = S' \ U := if_neg hψU
        have hdiff_eq : S' \ U' = U := by
          ext γ; simp only [S', hU'_eq, mem_sdiff, mem_erase]
          exact ⟨fun ⟨⟨hne, hγS⟩, hn⟩ => by by_contra h; exact hn ⟨⟨hne, hγS⟩, h⟩,
            fun hγU => ⟨⟨fun e => hψU (e ▸ hγU), hU_sub hγU⟩, fun h => h.2 hγU⟩⟩
        have hSU_eq : (S \ U).erase ψ = S' \ U := by ext γ; simp only [S', mem_erase, mem_sdiff]; tauto
        have hχ_eq : χ = -((∑ γ ∈ U, γ) - ∑ γ ∈ S \ U, γ) := by
          dsimp [χ]; rw [hdiff_eq, hU'_eq, ← hSU_eq, neg_sub, ← add_sub_assoc, add_sum_erase (S \ U) (fun γ => γ) (mem_sdiff.mpr ⟨hψS, hψU⟩)]
        simpa only [hχ_eq, AddChar.neg_apply, AddChar.map_neg_eq_conj, ← map_sum, Complex.norm_conj] using hbig
    have htB' : t ∈ (B'.dilate σ).carrier := by
      rw [BohrSet.mem_carrier]; intro γ hγ
      have htγ : ‖γ t‖ ≤ ((scale * w : ℝ≥0) : ℝ) := ((base.dilate scale).mem_carrier t).mp ht γ (mem_union_left _ hγ)
      refine htγ.trans (NNReal.coe_le_coe.mpr (hsw.trans ?_))
      have hρB := hwidth γ hγ
      change ρ * a * σ / 2 ≤ σ * (u * (a * B.width γ))
      calc ρ * a * σ / 2 = σ * ((1 / 2) * (a * ρ)) := by ring
        _ ≤ σ * (u * (a * B.width γ)) := by gcongr
    have hvar : ∑ y : G, |uniformMass B'.carrier (y - t) - uniformMass B'.carrier y| ≤ 200 * (d : ℝ) * (σ : ℝ) :=
      B'.regular_translate_variation hreg' hσ_le htB'
    have hχ_t : ‖1 - χ t‖ ≤ 400 * (d : ℝ) * (σ : ℝ) := by
      have hB'c : (0 : ℝ) < B'.carrier.card := Nat.cast_pos.mpr B'.carrier_nonempty.card_pos
      have hA : ∑ y : G, (uniformMass B'.carrier y : ℂ) * χ y = (∑ y ∈ B'.carrier, χ y) / (B'.carrier.card : ℂ) := by
        simp only [uniformMass, apply_ite Complex.ofReal, Complex.ofReal_inv, Complex.ofReal_natCast,
          Complex.ofReal_zero, ite_mul, zero_mul, sum_ite_mem, univ_inter, ← mul_sum, div_eq_inv_mul]
      have hB : ∑ y : G, (uniformMass B'.carrier (y - t) : ℂ) * χ y = χ t * ((∑ y ∈ B'.carrier, χ y) / (B'.carrier.card : ℂ)) := by
        rw [← hA, mul_sum]
        refine Fintype.sum_equiv (Equiv.subRight t) _ _ fun y => ?_
        have hy : χ y = χ (y - t) * χ t := by rw [← AddChar.map_add_eq_mul, sub_add_cancel]
        simp only [Equiv.subRight_apply, hy]; ring
      have hmul : ‖1 - χ t‖ * (‖∑ y ∈ B'.carrier, χ y‖ / B'.carrier.card) ≤ 200 * (d : ℝ) * (σ : ℝ) :=
        calc _ = ‖(1 - χ t) * ((∑ y ∈ B'.carrier, χ y) / (B'.carrier.card : ℂ))‖ := by rw [norm_mul, norm_div, Complex.norm_natCast]
          _ = ‖∑ y : G, ((uniformMass B'.carrier y - uniformMass B'.carrier (y - t) : ℝ) : ℂ) * χ y‖ := by
              congr 1; simp only [Complex.ofReal_sub, sub_mul, sum_sub_distrib, hA, hB]; ring
          _ ≤ ∑ y : G, ‖((uniformMass B'.carrier y - uniformMass B'.carrier (y - t) : ℝ) : ℂ) * χ y‖ := norm_sum_le _ _
          _ = ∑ y : G, |uniformMass B'.carrier (y - t) - uniformMass B'.carrier y| :=
              sum_congr rfl fun y _ => by rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
          _ ≤ _ := hvar
      have hhalf : (1 / 2 : ℝ) < ‖∑ y ∈ B'.carrier, χ y‖ / B'.carrier.card := (lt_div_iff₀ hB'c).mpr (by linarith)
      nlinarith [norm_nonneg (1 - χ t)]
    have hψ_prod : ψ t = χ t * ((∏ γ ∈ S' \ U', γ t) * ∏ γ ∈ U', (γ t)⁻¹) := by
      have hχt : χ t = ψ t * (∏ γ ∈ U', γ t) * (∏ γ ∈ S' \ U', γ t)⁻¹ := by
        simp only [χ, AddChar.add_apply, sub_eq_add_neg, AddChar.neg_apply, AddChar.map_neg_eq_inv, AddChar.sum_apply, mul_assoc]
      have hne1 : ∏ γ ∈ U', γ t ≠ 0 := prod_ne_zero_iff.mpr fun γ _ => norm_ne_zero_iff.mp (by rw [AddChar.norm_apply]; norm_num)
      have hne2 : ∏ γ ∈ S' \ U', γ t ≠ 0 := prod_ne_zero_iff.mpr fun γ _ => norm_ne_zero_iff.mp (by rw [AddChar.norm_apply]; norm_num)
      rw [hχt, prod_inv_distrib]; field_simp [hne1, hne2]
    have hnorm_p1 : ‖∏ γ ∈ S' \ U', γ t‖ = 1 := by simp [norm_prod, AddChar.norm_apply]
    have h1 := (norm_one_sub_mul_le (b := (∏ γ ∈ S' \ U', γ t) * ∏ γ ∈ U', (γ t)⁻¹) (AddChar.norm_apply χ t)).trans
      (add_le_add_right (norm_one_sub_mul_le (b := ∏ γ ∈ U', (γ t)⁻¹) hnorm_p1) _)
    have hp1 : ‖1 - ∏ γ ∈ S' \ U', γ t‖ ≤ ((S' \ U').card : ℝ) * (2 * Real.pi * (w : ℝ)) :=
      (norm_one_sub_prod_le _ _ fun _ _ => AddChar.norm_apply _ _).trans
        ((sum_le_sum (g := fun _ => 2 * Real.pi * (w : ℝ)) fun γ hγ => hchar_bd γ (hS'Δ (sdiff_subset hγ))).trans_eq (by simp))
    have hp2 : ‖1 - ∏ γ ∈ U', (γ t)⁻¹‖ ≤ (U'.card : ℝ) * (2 * Real.pi * (w : ℝ)) :=
      (norm_one_sub_prod_le _ _ fun _ _ => by rw [norm_inv, AddChar.norm_apply, inv_one]).trans
        ((sum_le_sum (g := fun _ => 2 * Real.pi * (w : ℝ)) fun γ hγ => by
          have hne : γ t ≠ 0 := norm_ne_zero_iff.mp (by rw [AddChar.norm_apply]; norm_num)
          have heq : 1 - (γ t)⁻¹ = -(γ t)⁻¹ * (1 - γ t) := by field_simp [hne]; ring
          rw [heq, norm_mul, norm_neg, norm_inv, AddChar.norm_apply, inv_one, one_mul]
          exact hchar_bd γ (hS'Δ (hU'S' hγ))).trans_eq (by simp))
    have hcard_sum : ((S' \ U').card : ℝ) + U'.card ≤ Δ.card := by
      exact_mod_cast (card_sdiff_add_card_eq_card hU'S').trans_le (card_le_card hS'Δ)
    have h400 : 400 * (d : ℝ) * (σ : ℝ) = 2 * (ν : ℝ) / 5 := by
      dsimp [σ]; have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd₀.ne'
      field_simp [hdR]; ring
    rw [hψ_prod]
    calc _ ≤ ‖1 - χ t‖ + (‖1 - ∏ γ ∈ S' \ U', γ t‖ + ‖1 - ∏ γ ∈ U', (γ t)⁻¹‖) := h1
      _ ≤ 2 * (ν : ℝ) / 5 + ((S' \ U').card + U'.card : ℝ) * (2 * Real.pi * (w : ℝ)) := by linarith
      _ ≤ 2 * (ν : ℝ) / 5 + 2 * Real.pi * ((Δ.card : ℝ) * (w : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hcard_sum (by positivity : (0 : ℝ) ≤ 2 * Real.pi * w); linarith
      _ ≤ (ν : ℝ) := by linarith [NNReal.coe_nonneg ν]

theorem dft_translated_weight {P : ℕ} [NeZero P] (S : Finset (ZMod P)) (z k : ZMod P) :
    ‖ZMod.dft (fun x => (uniformMass (z +ᵥ S) x : ℂ)) k‖ = ‖∑ x ∈ S, ZMod.stdAddChar (k * x)‖ / S.card := by
  let χ := ZMod.stdAddChar (N := P); let T := z +ᵥ S
  have heq : ZMod.dft (fun x => (uniformMass T x : ℂ)) k = ((T.card : ℂ))⁻¹ * ∑ x ∈ T, χ (-(x * k)) := by
    simp only [ZMod.dft_apply, smul_eq_mul, mul_sum, uniformMass]
    refine sum_congr_of_eq_on_inter (fun _ _ hn => by simp [hn]) (fun x _ hn => (hn (mem_univ x)).elim)
      fun _ _ hx => by simp [hx, χ, mul_comm]
  have hsum : ∑ x ∈ T, χ (-(x * k)) = χ (-(z * k)) * conj (∑ x ∈ S, χ (k * x)) := by
    simp only [T, vadd_finset_def, vadd_eq_add]
    rw [sum_image (fun _ _ _ _ => add_left_cancel (a := z))]
    simp only [add_mul, neg_add, AddChar.map_add_eq_mul, map_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by simp only [mul_comm k, AddChar.map_neg_eq_conj]
  rw [heq, hsum, norm_mul, norm_mul, Complex.norm_conj, AddChar.norm_apply, one_mul]
  have cardT : T.card = S.card := by
    simp only [T, vadd_finset_def, vadd_eq_add]
    exact card_image_of_injective _ (fun _ _ => add_left_cancel)
  simp [cardT, χ, div_eq_mul_inv, mul_comm]

noncomputable def sampleDimensionBound {G : Type*} (B C : Finset G) (ε K : ℝ) (r : ℕ) : ℕ :=
  ⌈8 * (1 + Real.log 4 + almostPeriodSamples B C ε r * Real.log K)⌉₊ + 1

open scoped Classical in
theorem asymmetric_structured_sampling {P : ℕ} [NeZero P] (B₀ : BohrSet (ZMod P)) (hB₀ : B₀.Regular)
    (A B C : Finset (ZMod P)) (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K) (hsmall : ((A + B₀.carrier).card : ℝ) ≤ K * A.card)
    (r : ℕ) (hr : r ≠ 0) (ρ ν : ℝ≥0) (hρ : ρ ≤ 1) (hν : ν ≤ 1)
    (hwidth : ∀ γ ∈ B₀.frequencies, ρ ≤ B₀.width γ) :
    ∃ (X : Finset (ZMod P)) (D : Finset (AddCharacter (ZMod P))) (R : BohrSet (ZMod P))
      (ρ' : ℝ≥0), X.Nonempty ∧ R.Regular ∧ R.frequencies = B₀.frequencies ∪ D ∧
      D.card ≤ sampleDimensionBound B C ε K r ∧ (∀ γ, R.width γ = ρ') ∧
      ρ * ν / (400000 * (max B₀.rank 1 : ℕ) ^ 2 * (2 * (sampleDimensionBound B C ε K r : ℝ≥0) + 1)) ≤ ρ' ∧
      (∀ t ∈ R.carrier, ∀ k : ZMod P, 1 / 2 ≤ ‖ZMod.dft (fun x => (uniformMass X x : ℂ)) k‖ →
        ‖ZMod.stdAddChar (k * t) - 1‖ ≤ ν) ∧
      let F : ZMod P → ℝ := massConv (massConv (uniformMass A) (fun x => if x ∈ B then 1 else 0)) (uniformMass C)
      ∀ x, |smoothMass (uniformMass X) F r x - F x| ≤ ε := by
  classical
  obtain ⟨T, z, hT, hz, hsize, hper⟩ := asymmetric_sampling A B C B₀.carrier hA hB hC B₀.carrier_nonempty hε hK hsmall hr
  have hT₀ : T.Nonempty := ⟨z, hz⟩
  obtain ⟨D, R, ρ', hD, hF, hR, hw, hρ', hphase⟩ := regular_spectral_refinement B₀ hB₀ T hT₀ hT ρ ν hρ hwidth hν
  have hbd : spectralDimension B₀ T ≤ sampleDimensionBound B C ε K r := by
    unfold spectralDimension sampleDimensionBound
    apply Nat.add_le_add_right; apply Nat.ceil_mono
    have ht : (0 : ℝ) < T.card := Nat.cast_pos.mpr hT₀.card_pos
    have hb : (0 : ℝ) < B₀.carrier.card := Nat.cast_pos.mpr B₀.carrier_nonempty.card_pos
    have hraw := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * K ^ almostPeriodSamples B C ε r)).mp hsize
    have hlog := Real.log_le_log (by positivity : 0 < 2 * (B₀.carrier.card : ℝ) / T.card)
      ((div_le_iff₀ ht).mpr (by linarith : 2 * (B₀.carrier.card : ℝ) ≤ 4 * K ^ almostPeriodSamples B C ε r * T.card))
    rw [Real.log_mul (by norm_num) (pow_pos hK _).ne', Real.log_pow] at hlog; linarith
  refine ⟨-z +ᵥ T, D, R, ρ', ⟨0, mem_vadd_finset.mpr ⟨z, hz, by simp⟩⟩, hR, hF,
    hD.trans hbd, hw, le_trans (by gcongr) hρ', fun t ht k hk => ?_, hper⟩
  rw [dft_translated_weight T] at hk
  simpa only [AddChar.mulShift_apply, norm_sub_rev] using hphase t ht (ZMod.stdAddChar.mulShift k) (by
    simp only [AddChar.mulShift_apply]; linarith [(le_div_iff₀ (Nat.cast_pos.mpr hT₀.card_pos : (0 : ℝ) < T.card)).mp hk])

theorem sample_mass_transfer {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (U V S X : Finset G) (r : ℕ) {ε : ℝ}
    (h : let F : G → ℝ := massConv (massConv (uniformMass U) (fun x => if x ∈ -S then 1 else 0)) (uniformMass V)
        |smoothMass (uniformMass X) F r 0 - F 0| ≤ ε) :
    let w := massConv (uniformMass U) (uniformMass V)
    (∑ z ∈ S, w z) - ε ≤ ∑ z ∈ S, smoothMass (uniformMass X) w r z := by
  have massConv_assoc (f g h : G → ℝ) : massConv (massConv f g) h = massConv f (massConv g h) := by
    funext x; simp only [massConv, sum_mul, mul_sum]
    rw [sum_comm (s := univ) (t := univ) (f := fun z y => f (x - z) * (g (z - y) * h y))]
    refine sum_congr rfl fun y _ => Fintype.sum_equiv (Equiv.addRight y) _ _ fun a => ?_
    change f (x - y - a) * g a * h y = f (x - (a + y)) * (g (a + y - y) * h y)
    rw [show x - (a + y) = x - y - a by abel, add_sub_cancel_right, mul_assoc]
  have sm_mc (u w g : G → ℝ) (k : ℕ) : smoothMass u (massConv w g) k = massConv (smoothMass u w k) g := by
    induction k with
    | zero => rfl
    | succ k ih => rw [smoothMass, ih, ← massConv_assoc, smoothMass]
  let w := massConv (uniformMass U) (uniformMass V)
  let test : G → ℝ := fun x => if x ∈ -S then 1 else 0
  have heq : massConv (massConv (uniformMass U) test) (uniformMass V) = massConv w test := by
    rw [massConv_assoc, show massConv test (uniformMass V) = massConv (uniformMass V) test from
      funext fun x => massConv_comm test _ x, ← massConv_assoc]
  have href (f : G → ℝ) : massConv f test 0 = ∑ z ∈ S, f z := by
    simp only [massConv, test, zero_sub, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
    exact sum_bij (fun y _ => -y) (fun _ hy => by simpa using hy) (fun _ _ _ _ h => neg_injective h)
      (fun z hz => ⟨-z, by simpa using hz, neg_neg z⟩) fun _ _ => rfl
  dsimp only at h ⊢; rw [heq, sm_mc, href, href] at h; linarith [(abs_le.mp h).1]


theorem massConv_probability {G : Type*} [Fintype G] [AddCommGroup G] (f g : G → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hf₁ : ∑ x, f x = 1) (hg₁ : ∑ x, g x = 1) :
    (∀ z, 0 ≤ massConv f g z) ∧ ∑ z, massConv f g z = 1 :=
  ⟨fun _ => sum_nonneg fun y _ => mul_nonneg (hf _) (hg y), by
    simp only [massConv]; rw [sum_comm]; simp_rw [← sum_mul]
    have hsh (y : G) : ∑ z, f (z - y) = ∑ z, f z := Fintype.sum_equiv (Equiv.subRight y) _ _ fun _ => rfl
    simp [hsh, hf₁, hg₁]⟩

noncomputable def smoothingLength (ν : ℝ) : ℕ := ⌈Real.log (2 / ν) / Real.log 2⌉₊

end Erdos787Beker

-- Ball
section
namespace AV787

open Erdos787Beker Finset
open scoped Pointwise NNReal
variable {m : ℕ} [NeZero m]

def Fits (B : BohrSet (ZMod m)) (ρ : ℝ≥0) (l : ℝ) : Prop :=
  B.Regular ∧ (B.rank : ℝ) ≤ l ∧ 0 < ρ ∧ ρ ≤ 1 ∧
    -Real.log (ρ : ℝ) ≤ l ∧ ∀ γ, B.width γ = ρ

def Ball (D : Finset (ZMod m)) (l : ℝ) : Prop :=
  ∃ B : BohrSet (ZMod m), ∃ ρ : ℝ≥0, D = B.carrier ∧ Fits B ρ l

structure BallFacts (m r : ℕ) [NeZero m] (ε : ℝ) : Prop where
  initial : Ball (univ : Finset (ZMod m)) 1
  level : ∀ {D : Finset (ZMod m)} {l}, Ball D l → 0 ≤ l
  nonempty : ∀ {D : Finset (ZMod m)} {l}, Ball D l → D.Nonempty
  symmetric : ∀ {D : Finset (ZMod m)} {l}, Ball D l → ∀ x ∈ D, -x ∈ D
  large : ∀ {D : Finset (ZMod m)} {l}, Ball D l → l ≤ (r : ℝ)^20 → 1 / ε ≤ (D.card : ℝ)
  double : ∀ {D : Finset (ZMod m)} {l}, Ball D l → Ball (D.image fun x => x+x) l
  shrink : ∀ {D : Finset (ZMod m)} {l}, Ball D l → l ≤ (r : ℝ)^20 →
    ∃ C l', Ball C l' ∧ l' ≤ l + (r : ℝ)^4 ∧ smallShift ε D C ∧
      ((D+C).card : ℝ) ≤ 2 * D.card

def CanMakeBalls : Prop :=
  ∀ᶠ r : ℕ in Filter.atTop, ∀ (m : ℕ) [NeZero m], Odd m →
    (r : ℝ)^100 ≤ Real.log (m : ℝ) → BallFacts m r (1 / ((2 : ℝ)^r)^(r^2))

end AV787
end

section
noncomputable section

namespace AV787

open Finset Erdos787Beker
open scoped Pointwise NNReal

variable {m : ℕ} [NeZero m]

def RadiusEstimate (r : ℕ) : Prop :=
  ∀ {l b d ρ : ℝ}, -Real.log ρ ≤ l → 0 < ρ → 1 ≤ b → b ≤ (r:ℝ)^20 →
    0 ≤ d → d ≤ (r:ℝ)^9 →
    -Real.log (ρ * (1 / ((2:ℝ)^r)^(300*r)) / (400000 * b^2 * (2*d+1)) / 2) ≤ l + (r:ℝ)^9

open scoped Classical in
theorem narrow {r : ℕ} (hest : RadiusEstimate r) (hr : 1 ≤ r)
    (B R : BohrSet (ZMod m)) (J : Finset (AddCharacter (ZMod m)))
    (ρ ν ρ' : ℝ≥0) (d : ℕ) {l : ℝ} (hB : Fits B ρ l) (hl : l ≤ (r:ℝ)^20)
    (hν : (ν:ℝ) = 1 / ((2:ℝ)^r)^(300*r))
    (hJ : R.frequencies = B.frequencies ∪ J) (hcard : J.card ≤ d)
    (hd : (d:ℝ) ≤ (r:ℝ)^9) (hflat : ∀ γ, R.width γ = ρ')
    (hsize : ρ * ν / (400000 * (max B.rank 1 : ℕ)^2 * (2*(d:ℝ≥0)+1)) ≤ ρ') :
    ∃ W : Finset (ZMod m), Ball W (l + (r:ℝ)^9) ∧ W ⊆ B.carrier ∧ W ⊆ R.carrier := by
  obtain ⟨_,hrank,hpos,hu,hlog,hwidth⟩ := hB
  let b := max B.rank 1
  have hb : (1:ℝ) ≤ b := by exact_mod_cast le_max_right B.rank 1
  have hb' : (b:ℝ) ≤ (r:ℝ)^20 := by
    dsimp [b]
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (hrank.trans hl) (one_le_pow₀ (by exact_mod_cast hr))
  have hv : (0:ℝ≥0) < ν := by
    change (0:ℝ) < ν
    rw [hν]
    positivity
  have hv1 : ν ≤ 1 := by
    change (ν:ℝ) ≤ 1
    rw [hν]
    exact one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (one_le_pow₀ (by norm_num))) |>.trans (by norm_num)
  let q := ρ * ν / (400000 * (b:ℝ≥0)^2 * (2*(d:ℝ≥0)+1))
  have hb₁ : (1:ℝ≥0) ≤ (b:ℝ≥0) := by exact_mod_cast le_max_right B.rank 1
  have hden : (1:ℝ≥0) ≤ 400000 * (b:ℝ≥0)^2 * (2*(d:ℝ≥0)+1) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hb₁))
      (le_add_self)
  have hq : 0 < q := div_pos (mul_pos hpos hv) (lt_of_lt_of_le zero_lt_one hden)
  have hqρ : q ≤ ρ := (div_le_self (by positivity) hden).trans (mul_le_of_le_one_right (by positivity) hv1)
  let F : BohrSet (ZMod m) := ⟨R.frequencies, fun _ => q⟩
  obtain ⟨s,hs,hs',hsreg⟩ := F.exists_regular_dilate
  have hspos : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have sw : s*q ≤ q := mul_le_of_le_one_left hq.le hs'
  have hsq : q/2 ≤ s*q := by
    rw [show q/2=(1/2:ℝ≥0)*q by rw [one_div,inv_mul_eq_div]]
    exact mul_le_mul_of_nonneg_right hs hq.le
  have hcost := hest hlog (by exact_mod_cast hpos) hb hb' (Nat.cast_nonneg _) hd
  have hlog' : -Real.log ((s*q:ℝ≥0) : ℝ) ≤ l+(r:ℝ)^9 := by
    have ht : (0:ℝ) < ((q/2:ℝ≥0):ℝ) := by exact_mod_cast (show (0:ℝ≥0)<q/2 by positivity)
    refine le_trans (neg_le_neg (Real.log_le_log ht (by exact_mod_cast hsq))) ?_
    dsimp only [q]
    push_cast
    rw [hν]
    exact hcost
  have hrank' : ((F.dilate s).rank : ℝ) ≤ l+(r:ℝ)^9 := by
    change (R.frequencies.card : ℝ) ≤ _
    rw [hJ]
    have hbd : (B.frequencies ∪ J).card ≤ B.rank + d :=
      (card_union_le _ _).trans (Nat.add_le_add_left hcard _)
    exact le_trans (Nat.cast_le.mpr hbd) (by rw [Nat.cast_add]; exact add_le_add hrank hd)
  refine ⟨(F.dilate s).carrier, ⟨F.dilate s,s*q,rfl,hsreg,hrank',mul_pos hspos hq,sw.trans (hqρ.trans hu),hlog',fun _ => rfl⟩,?_,?_⟩
  · intro x hx
    rw [BohrSet.mem_carrier] at hx ⊢
    intro γ hγ
    have hγ' : γ ∈ R.frequencies := hJ.symm ▸ mem_union_left J hγ
    have hvv : ‖γ x‖ ≤ ((s*q:ℝ≥0):ℝ) := hx γ hγ'
    rw [hwidth]
    exact hvv.trans (by exact_mod_cast sw.trans hqρ)
  · intro x hx
    rw [BohrSet.mem_carrier] at hx ⊢
    intro γ hγ
    have hvv : ‖γ x‖ ≤ ((s*q:ℝ≥0):ℝ) := hx γ hγ
    rw [hflat]
    exact hvv.trans (by exact_mod_cast sw.trans hsize)

end AV787
end
end

-- Counting
section
/-
Section 3 of Korsky, including the ordered midpoint induction,
and two pieces of the concentration argument in Section 5.
The sifting step uses Erdos787Beker.asymmetric_sifting from AVBohr.
-/

namespace AV787
open Finset
open scoped Classical
variable {m : ℕ} {H E B C : Finset (ZMod m)} {f : ZMod m → ℕ}

theorem free_union (hb : Free H E f B) (hc : Free H E f C)
    (h : ∀ x ∈ B, ∀ y ∈ C, f x ≠ f y) : Free H E f (B ∪ C) := by
  refine ⟨union_subset hb.1 hc.1, ?_⟩
  intro u hu v hv hne heq
  rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv with hv|hv
  · exact hb.2 u hu v hv hne heq
  · exact (h u hu v hv heq).elim
  · exact (h v hv u hu heq.symm).elim
  · exact hc.2 u hu v hv hne heq

/-- Partition the labels by threshold crossings of the maximum cardinality below
each cut. Two successive integer quotients isolate any heavy single label. -/
theorem blocks {s r : ℕ} (hs : 0 < s)
    (bad : ∀ B, Free H E f B → B.card < s * r) :
    ∃ I : ZMod m → ℕ, (∀ u, I u < 2*r) ∧
      (∀ u v, f u ≤ f v → I u ≤ I v) ∧
      (∀ j B, Free H E f B → (∀ u ∈ B, I u = j) → s ≤ B.card →
        ∀ x y, I x = j → I y = j → f x = f y) := by
  classical
  have ex (n : ℕ) : ∃ W, Free H E f W ∧ (∀ x ∈ W, f x < n) ∧
      ∀ U, Free H E f U → (∀ x ∈ U, f x < n) → U.card ≤ W.card := by
    let V := H.powerset.filter (fun W => Free H E f W ∧ ∀ x ∈ W, f x < n)
    have hV : V.Nonempty := by
      refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset H), ?_⟩⟩
      simp [Free]
    obtain ⟨W,hW,hmax⟩ := V.exists_max_image Finset.card hV
    exact ⟨W,(mem_filter.mp hW).2.1,(mem_filter.mp hW).2.2,
      fun U hU hlt => hmax U (mem_filter.mpr ⟨mem_powerset.mpr hU.1,hU,hlt⟩)⟩
  choose W hw hwlt hmax using ex
  let d := fun n => (W n).card / s
  have hmono : Monotone d :=
    fun i j hij => Nat.div_le_div_right (hmax j _ (hw i)
      (fun x hx => lt_of_lt_of_le (hwlt i x hx) hij))
  have hd (n : ℕ) : d n < r := by
    exact (Nat.div_lt_iff_lt_mul hs).2 (by rw [Nat.mul_comm]; exact bad _ (hw n))
  let I := fun u => d (f u) + d (f u + 1)
  have imono (u v : ZMod m) (h : f u ≤ f v) : I u ≤ I v :=
    Nat.add_le_add (hmono h) (hmono (Nat.succ_le_succ h))
  refine ⟨I, ?_, imono, ?_⟩
  · intro u
    dsimp [I]
    have := hd (f u)
    have := hd (f u + 1)
    omega
  intro j B hB hI hcard x y hx hy
  have hbe : B.Nonempty := card_pos.mp (lt_of_lt_of_le hs hcard)
  obtain ⟨a,ha,ha'⟩ := B.exists_min_image f hbe
  obtain ⟨b,hb,hb'⟩ := B.exists_max_image f hbe
  have sep : ∀ u ∈ W (f a), ∀ v ∈ B, f u ≠ f v := by
    intro u hu v hv
    exact ne_of_lt (lt_of_lt_of_le (hwlt _ u hu) (ha' v hv))
  have dis : Disjoint (W (f a)) B :=
    disjoint_left.mpr (fun {u} hu hu' => sep u hu u hu' rfl)
  have hab : d (f a) < d (f b + 1) := by
    have hh := hmax (f b+1) _ (free_union (hw (f a)) hB sep) (by
      intro u hu
      rcases mem_union.mp hu with hu|hu
      · exact Nat.lt_succ_of_le ((hwlt _ u hu).le.trans (hb' a ha))
      · exact Nat.lt_succ_of_le (hb' _ hu))
    rw [card_union_of_disjoint dis] at hh
    have next := Nat.div_le_div_right (show (W (f a)).card+s ≤ (W (f b+1)).card by omega) (c := s)
    rw [Nat.add_div_right _ hs] at next
    exact next
  have hja := hI a ha
  have hjb := hI b hb
  change d (f a) + d (f a + 1) = j at hja
  change d (f b) + d (f b + 1) = j at hjb
  have hle := hmono (ha' b hb)
  have hle' : d (f a+1) ≤ d (f b+1) := hmono (Nat.succ_le_succ (ha' b hb))
  have hcross : d (f a) < d (f a + 1) := by omega
  have uniq (u : ZMod m) (hu : I u = j) : f u = f a := by
    change d (f u) + d (f u + 1) = j at hu
    rcases lt_trichotomy (f u) (f a) with h|h|h
    · have := hmono (show f u + 1 ≤ f a from h)
      have := hmono h.le
      omega
    · exact h
    · have := hmono (show f a + 1 ≤ f u from h)
      have hax : d (f a+1) ≤ d (f u+1) := hmono (Nat.succ_le_succ h.le)
      omega
  exact (uniq _ hx).trans (uniq _ hy).symm
end AV787

namespace AV787
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ} {P H E B V A F D : Finset (ZMod m)} {f : ZMod m → ℕ}

def clean (P A F V : Finset (ZMod m)) : Finset (ZMod m) :=
  (P ∩ A).filter (fun u => u ∉ V ∧ ∀ v ∈ V, ¬ ∃ w ∈ F, u + v = w + w)

lemma clean_in : clean P A F V ⊆ A :=
  fun _ h => (mem_inter.mp (mem_filter.mp h).1).2

def Upward (H A : Finset (ZMod m)) (f : ZMod m → ℕ) : Prop :=
  A ⊆ H ∧ ∀ u ∈ A, ∀ w ∈ H, f u < f w → w ∈ A

lemma lift_free (ha : Upward H A f) (hd : D ⊆ A)
    (h : Free D (E ∪ (A \ D)) f B) : Free H E f B := by
  refine ⟨h.1.trans (hd.trans ha.1),?_⟩
  intro u hu v hv hne heq w hw
  obtain ⟨he, hD⟩ := h.2 u hu v hv hne heq w hw
  refine ⟨fun he' => he (mem_union_left _ he'),?_⟩
  intro hH
  by_contra! hlt
  have hA := ha.2 u (hd (h.1 hu)) w hH hlt
  exact he (mem_union_right _ (mem_sdiff.mpr ⟨hA,fun h' => hlt.not_ge (hD h')⟩))

lemma block_free {T : Finset (ZMod m)} (ha : Upward H A f)
    (h : Free (A \ T) (E ∪ T) f B) : Free H E f B := by
  apply lift_free ha sdiff_subset
  refine ⟨h.1,?_⟩
  intro u hu v hv hne heq w hw
  obtain ⟨he,hw'⟩ := h.2 u hu v hv hne heq w hw
  exact ⟨fun z => he (by simp only [mem_union,mem_sdiff] at *; tauto),hw'⟩

lemma dense_of_forbidden {K : ℝ} (ha : A ⊆ H) (he : E ⊆ F)
    (hc : ∀ u ∈ A, ∀ w ∈ H, f u < f w → w ∈ F)
    (bad : ∀ B, Free H E f B → (B.card:ℝ) ≤ K) :
    DensePairs A F K := by
  intro W hw hK
  by_contra hn
  apply hK.not_ge
  apply bad
  refine ⟨hw.trans ha,?_⟩
  intro u hu v hv hne _ w heq
  have hf : w ∉ F := fun h => hn ⟨u,hu,v,hv,hne,w,h,heq⟩
  exact ⟨fun h => hf (he h),fun h => le_of_not_gt (fun h' => hf (hc u (hw hu) w h h'))⟩

lemma clean_add (ha : Upward H A f) (he : E ⊆ F) (hf : A ⊆ F) (hv : Free H E f V)
    (hb : Free (clean P A F V) (E ∪ (A \ clean P A F V)) f B) :
    Free H E f (B ∪ V) ∧ (B ∪ V).card = B.card + V.card := by
  have hb' := lift_free ha clean_in hb
  have cross (u : ZMod m) (hu : u ∈ B) (v : ZMod m) (hv : v ∈ V) (w : ZMod m)
      (hw : u + v = w + w) : w ∉ F := by
    exact fun h => (mem_filter.mp (hb.1 hu)).2.2 v hv ⟨w,h,hw⟩
  have ok (u : ZMod m) (hu : u ∈ B) (v : ZMod m) (hv : v ∈ V) (w : ZMod m)
      (hw : u + v = w + w) : w ∉ E ∧ (w ∈ H → f w ≤ f u) := by
    have h := cross u hu v hv w hw
    exact ⟨fun h' => h (he h'), fun h' => le_of_not_gt (fun hlt =>
      h (hf (ha.2 u (clean_in (hb.1 hu)) w h' hlt)))⟩
  refine ⟨⟨union_subset hb'.1 hv.1,?_⟩,card_union_of_disjoint (disjoint_left.mpr ?_)⟩
  · intro u hu v hv' hne heq w hw
    rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv' with hv'|hv'
    · exact hb'.2 _ hu _ hv' hne heq w hw
    · exact ok _ hu _ hv' w hw
    · rw [heq]
      exact ok _ hv' _ hu w ((add_comm v u).trans hw)
    · exact hv.2 _ hu _ hv' hne heq w hw
  · intro x hx
    exact (mem_filter.mp (hb.1 hx)).2.1

/-- Insert sets in decreasing order of their region index. -/
lemma backwards {s r : ℕ} (ha : Upward H A f) (he : E ⊆ F) (hf : A ⊆ F)
    (Q : Fin r → Finset (ZMod m))
    (step : ∀ (i : Fin r) V, Free H E f V → (∀ v ∈ V, ∃ j, i < j ∧ v ∈ Q j) →
      ∃ B, Free (clean (Q i) A F V) (E ∪ (A \ clean (Q i) A F V)) f B ∧ s ≤ B.card) :
    ∃ B, Free H E f B ∧ s*r ≤ B.card := by
  have go (n : ℕ) (hn : n ≤ r) : ∃ V, Free H E f V ∧ s*n ≤ V.card ∧
      ∀ v ∈ V, ∃ j : Fin r, r ≤ j.val + n ∧ v ∈ Q j := by
    induction n with
    | zero => exact ⟨∅,by simp [Free]⟩
    | succ n ih =>
      obtain ⟨V,hv,hc,hq⟩ := ih (by omega)
      let i : Fin r := ⟨r-(n+1),by omega⟩
      obtain ⟨B,hb,hs⟩ := step i V hv (by
        intro v h
        obtain ⟨j,hj,hm⟩ := hq v h
        exact ⟨j,show i.val < j.val by dsimp [i]; omega,hm⟩)
      obtain ⟨hnew,hcard⟩ := clean_add ha he hf hv hb
      refine ⟨B ∪ V,hnew,?_,?_⟩
      · rw [hcard,Nat.mul_succ]
        omega
      · intro v h
        rcases mem_union.mp h with h|h
        · exact ⟨i,by dsimp [i]; omega,(mem_inter.mp (mem_filter.mp (hb.1 h)).1).1⟩
        · obtain ⟨j,hj,hm⟩ := hq v h
          exact ⟨j,by omega,hm⟩
  obtain ⟨B,hb,hc,_⟩ := go r le_rfl
  exact ⟨B,hb,hc⟩
end
end AV787

namespace AV787
noncomputable section
open Finset
open scoped Classical
variable {m : ℕ} {P H E B V A F T : Finset (ZMod m)} {f : ZMod m → ℕ}

lemma d_nonneg (P A : Finset (ZMod m)) : 0 ≤ den P A := by
  unfold den; positivity

lemma d_mono (P : Finset (ZMod m)) (h : A ⊆ B) : den P A ≤ den P B := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (inter_subset_inter (Subset.refl P) h)

lemma d_empty (P : Finset (ZMod m)) : den P ∅ = 0 := by simp [den]

lemma d_unit (P A : Finset (ZMod m)) : den P A ≤ 1 := by
  by_cases h : 0 < P.card
  · apply (div_le_iff₀ (Nat.cast_pos (α := ℝ) |>.mpr h)).2
    rw [one_mul]
    exact_mod_cast card_le_card (inter_subset_left (s₁ := P) (s₂ := A))
  · have : P.card = 0 := by omega
    simp [den,this]

lemma d_union (P A B : Finset (ZMod m)) : den P (A ∪ B) ≤ den P A + den P B := by
  unfold den
  rw [← add_div, inter_union_distrib_left]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_union_le _ _

lemma d_split (P A B : Finset (ZMod m)) : den P A ≤ den P (A \ B) + den P B := by
  apply le_trans _ (d_union _ _ _)
  exact d_mono _ (by intro u hu; simp only [mem_union,mem_sdiff]; tauto)

lemma clean_cost {K ε b : ℝ} (he : 0 < ε) (hp : 1 / ε ≤ (P.card:ℝ)) (hb : 0 ≤ b)
    (hv : (V.card:ℝ) ≤ K) (hi : ∀ v ∈ V, hits P F v ≤ b) (A : Finset (ZMod m)) :
    den P (A \ clean P A F V) ≤ K * ε + K * b := by
  let U (v : ZMod m) := P.filter fun u => ∃ w ∈ F, u + v = w + w
  have hs : (P ∩ (A \ clean P A F V)) ⊆ V ∪ V.biUnion U := by
    intro u hu
    obtain ⟨huP,hu'⟩ := mem_inter.mp hu
    obtain ⟨huA,hn⟩ := mem_sdiff.mp hu'
    by_cases hV : u ∈ V
    · exact mem_union_left _ hV
    · apply mem_union_right
      by_contra h
      apply hn
      refine mem_filter.mpr ⟨mem_inter.mpr ⟨huP,huA⟩,hV,?_⟩
      intro v hv heq
      exact h (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨huP,heq⟩⟩)
  have hcard : (P ∩ (A \ clean P A F V)).card ≤ V.card + ∑ v ∈ V, (U v).card :=
    (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have hp' : (0:ℝ) < P.card := lt_of_lt_of_le (by positivity) hp
  have hinv : 1 / (P.card:ℝ) ≤ ε := (div_le_iff₀ hp').2 (by
    rw [mul_comm]
    exact (div_le_iff₀ he).1 hp)
  calc
    _ ≤ (V.card:ℝ) / P.card + ∑ v ∈ V, hits P F v := by
      unfold den hits
      rw [← Finset.sum_div, ← add_div]
      apply div_le_div_of_nonneg_right _ hp'.le
      exact_mod_cast hcard
    _ ≤ K*ε + ∑ _v ∈ V, b := by
      apply add_le_add _ (sum_le_sum hi)
      convert mul_le_mul hv hinv (by positivity) (le_trans (Nat.cast_nonneg _) hv) using 1
      ring
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hv hb)

/-- The last sufficiently dense tail, together with the next (possibly empty) one. -/
lemma last_tail {n : ℕ} {I : ZMod m → ℕ} (hr : 0 < n) (hi : ∀ u, I u < n)
    (hm : ∀ u v, f u ≤ f v → I u ≤ I v)
    {z : ℝ} (hz : 0 < z) (hd : z ≤ den P H) :
    ∃ j : Fin n, let A := H.filter (fun u => j.val ≤ I u)
                 let T := H.filter (fun u => j.val < I u)
                 Upward H A f ∧ z ≤ den P A ∧ den P T < z ∧
                   ∀ u ∈ A \ T, I u = j.val := by
  let U (j : Fin n) := H.filter (fun u => j.val ≤ I u)
  let R := univ.filter (fun j : Fin n => z ≤ den P (U j))
  have hR : R.Nonempty := by
    refine ⟨⟨0,hr⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    simpa [U] using hd
  obtain ⟨j,hj,hmax⟩ := exists_max_image R Fin.val hR
  refine ⟨j,⟨filter_subset _ _,?_⟩,(mem_filter.mp hj).2,?_,?_⟩
  · intro u hu w hw h
    exact mem_filter.mpr ⟨hw,(mem_filter.mp hu).2.trans (hm _ _ h.le)⟩
  · by_contra! h
    have hlt : j.val+1 < n := by
      by_contra! h'
      have hem : H.filter (fun u => j.val < I u) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro u hu
        have := (mem_filter.mp hu).2
        have := hi u
        omega
      rw [hem,d_empty] at h
      exact hz.not_ge h
    have : j.val+1 ≤ j.val := hmax ⟨j.val+1,hlt⟩ (mem_filter.mpr ⟨mem_univ _,h⟩)
    omega
  · intro u hu
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
    obtain ⟨hH,hI⟩ := mem_filter.mp hu
    exact le_antisymm (le_of_not_gt fun h => hn (mem_filter.mpr ⟨hH,h⟩)) hI
end
end AV787

namespace AV787
noncomputable section
def tol (K : ℝ) (t : ℕ) : ℝ := 1 / K^(100 * 10^t)

lemma tol_step (K : ℝ) (t : ℕ) : tol K (t+1) = (tol K t)^10 := by
  simp only [tol,div_pow,one_pow,← pow_mul, Nat.pow_succ 10 t, Nat.mul_assoc]

lemma invpow_antitone {K : ℝ} (hK : 1 ≤ K) {a b : ℕ} (h : a ≤ b) :
    1 / K^b ≤ 1 / K^a := by
  have : 0 < K := lt_of_lt_of_le (by norm_num) hK
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hK h)

structure Safe (K ε η : ℝ) (r : ℕ) : Prop where
  hK : 2 ≤ K
  hp : 0 < η
  tiny : K^31 * η ≤ 1/100
  ep : 0 < ε
  small : ε ≤ η^60
  lower : 1 / K^(9*r) ≤ η^54

lemma safe_tol {K : ℝ} {t r : ℕ} (hK : 2 ≤ K) (hr : 100 * 10^(t+1) ≤ r) :
    Safe K (1 / K^(r^2)) (tol K t) r := by
  have hk : 1 ≤ K := by linarith
  have hk0 : 0 < K := by linarith
  let a := 100*10^t
  have ha : 100 ≤ a := Nat.le_mul_of_pos_right _ (by positivity)
  have hr' : a * 10 ≤ r := by simpa only [a,pow_succ,Nat.mul_assoc] using hr
  change Safe K (1/K^(r^2)) (1/K^a) r
  refine ⟨hK,by positivity,?_,by positivity,?_,?_⟩
  · have h7 : (100:ℝ) ≤ K^7 :=
      le_trans (by norm_num : (100:ℝ) ≤ 2^7) (pow_le_pow_left₀ (by norm_num) hK _)
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    calc
      _ ≤ K^31 * K^7 := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = K^(31+7) := (pow_add _ _ _).symm
      _ ≤ K^a := pow_le_pow_right₀ hk (by omega)
  · rw [div_pow,one_pow,← pow_mul]
    apply invpow_antitone hk
    exact le_trans (show a * 60 ≤ r * 6 by omega)
      (by rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega))
  · rw [div_pow,one_pow,← pow_mul]
    exact invpow_antitone hk (by omega)

namespace Safe
variable {K ε η x α e : ℝ} {r : ℕ} (s : Safe K ε η r)
include s

lemma K1 : 1 ≤ K := by linarith [s.hK]
lemma Kpos : 0 < K := by linarith [s.hK]

lemma tiny_pow {n : ℕ} (hn : n ≤ 31) : K^n * η ≤ (1:ℝ)/100 :=
  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ s.K1 hn) s.hp.le).trans s.tiny

lemma eta_small : η ≤ (1:ℝ)/100 := by
  simpa using s.tiny_pow (show 0 ≤ 31 by decide)
lemma eta_one : η ≤ 1 := by linarith [s.eta_small]
lemma eta_anti {a b : ℕ} (h : a ≤ b) : η^b ≤ η^a :=
  pow_le_pow_of_le_one s.hp.le s.eta_one h
lemma eta_le {a : ℕ} (h : 1 ≤ a) : η^a ≤ η := by
  simpa using s.eta_anti h

lemma err_abs (hx : x ≤ 1) (he : e ≤ K * η^10 * x) : e ≤ η^4 := by
  have hk := s.Kpos
  have hp := s.hp
  have hh : K * η ≤ 1 := by
    simpa using (s.tiny_pow (show 1 ≤ 31 by decide)).trans (by norm_num : (1:ℝ)/100 ≤ 1)
  calc
    e ≤ K * η^10 * x := he
    _ ≤ K * η^10 := mul_le_of_le_one_right (by positivity) hx
    _ = K * η * η^9 := by ring
    _ ≤ η^9 := mul_le_of_le_one_left (by positivity) hh
    _ ≤ η^4 := s.eta_anti (by decide)

lemma alpha_min (hx : η^50 ≤ x) (ha : η^4 * x ≤ α) : η^54 ≤ α := by
  have hp := s.hp
  exact (show η^54 = η^4 * η^50 by ring).le.trans
    ((mul_le_mul_of_nonneg_left hx (by positivity)).trans ha)

lemma high {b t : ℝ} (ha : η^2 < α) (ht : t ≤ η^4) (hb : α ≤ b + t)
    (he : e ≤ η^4) : η^3 ≤ b ∧ e+t ≤ η*b ∧ e+t < (1 / K^5) * α := by
  have hp := s.hp
  have hk := s.Kpos
  have hq : 4*η ≤ 1 := by linarith [s.eta_small]
  have he4 : 4*η^4 ≤ η^3 := by
    calc
      _ = 4*η*η^3 := by ring
      _ ≤ η^3 := mul_le_of_le_one_left (by positivity) hq
  have he3 : 4*η^3 ≤ η^2 := by
    calc
      _ = 4*η*η^2 := by ring
      _ ≤ η^2 := mul_le_of_le_one_left (by positivity) hq
  have hb2 : η^2 ≤ 2*b := by linarith [show 0 < η^3 by positivity]
  refine ⟨by linarith [show 0 < η^3 by positivity],?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left hb2 hp.le
    linarith
  · rw [div_mul_eq_mul_div,one_mul,lt_div_iff₀ (by positivity)]
    have h5 : 2*(K^5*η) ≤ 1 := by linarith [s.tiny_pow (show 5 ≤ 31 by decide)]
    calc
      _ ≤ 2*η^4*K^5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 2*(K^5*η)*η^3 := by ring
      _ ≤ η^3 := mul_le_of_le_one_left (by positivity) h5
      _ ≤ η^2 := s.eta_anti (by decide)
      _ < α := ha
end Safe
end
end AV787

namespace AV787.Safe
variable {K ε η x α e : ℝ} {r : ℕ} (s : Safe K ε η r)
include s

lemma low {τ e' z b : ℝ} (hx : η^50 ≤ x) (ha : η^4 * x ≤ α)
    (he : e ≤ K * η^10 * x) (hl : α ≤ η^2) (ht : τ ≤ 2*α)
    (he' : e' ≤ K^20 * (e+ε) / α) (hn : 0 ≤ e')
    (hc : z ≤ K * ε + K * (K^20 * τ)) (hd : 1 / K^10 ≤ b+z) :
    η^3 ≤ b ∧ e'+z ≤ η*b := by
  have hk := s.Kpos
  have hp := s.hp
  have ha0 : η^54 ≤ α := s.alpha_min hx ha
  have hapos : 0 < α := lt_of_lt_of_le (by positivity) ha0
  have hep : ε ≤ η^2*α := by
    calc
      _ ≤ η^60 := s.small
      _ ≤ η^56 := s.eta_anti (by decide)
      _ = η^2*η^54 := by ring
      _ ≤ η^2*α := mul_le_mul_of_nonneg_left ha0 (by positivity)
  have he0 : e ≤ K*η^2 * α := by
    calc
      _ ≤ K*η^10*x := he
      _ = K*η^6*(η^4*x) := by ring
      _ ≤ K*η^6*α := mul_le_mul_of_nonneg_left ha (by positivity)
      _ ≤ K*η^2*α := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (s.eta_anti (by decide)) hk.le) hapos.le
  have fee : e' ≤ 2*K^21*η^2 := by
    apply he'.trans
    rw [div_le_iff₀ hapos]
    calc
      _ ≤ K^20*(K*η^2*α + K*(η^2*α)) :=
        mul_le_mul_of_nonneg_left (add_le_add he0
          (hep.trans (le_mul_of_one_le_left (by positivity) s.K1))) (by positivity)
      _ = _ := by ring
  have loss : z ≤ 3*K^21*η^2 := by
    apply hc.trans
    calc
      _ ≤ K^21*η^2+K*(K^20*(2*η^2)) := by
        apply add_le_add
        · exact mul_le_mul (by simpa using pow_le_pow_right₀ s.K1 (show 1 ≤ 21 by decide))
            (s.small.trans (s.eta_anti (by decide))) s.ep.le (by positivity)
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (ht.trans (by gcongr)) (by positivity)) hk.le
      _ = _ := by ring
  have combined : e'+z ≤ η*(1/(2*K^10)) := by
    calc
      _ ≤ 5*K^21*η^2 := by linarith
      _ ≤ η*(1/(2*K^10)) := by
        rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
        calc
          _ = 10*(K^31*η)*η := by ring
          _ ≤ η := mul_le_of_le_one_left hp.le (by linarith [s.tiny])
  have hb : 1/(2*K^10) ≤ b := by
    have hc1 : e'+z ≤ 1/(2*K^10) :=
      combined.trans (mul_le_of_le_one_left (by positivity) s.eta_one)
    have hhalf : (1:ℝ)/K^10 = 2*(1/(2*K^10)) := by field_simp
    linarith
  refine ⟨?_,combined.trans (mul_le_mul_of_nonneg_left hb hp.le)⟩
  apply le_trans (s.eta_le (by decide)) (le_trans _ hb)
  rw [le_div_iff₀ (by positivity)]
  linarith [s.tiny_pow (show 10 ≤ 31 by decide)]

end AV787.Safe

namespace AV787
open Finset
open scoped Classical
noncomputable section
variable {m r s : ℕ} [NeZero m] {K ε η l : ℝ}

lemma advance (g : Geometry m r K ε) (safe : Safe K ε η r) (hr : 2 ≤ r)
    (H E A T P : Finset (ZMod m)) (f : ZMod m → ℕ) (I : ZMod m → ℕ) (j : ℕ)
    (reg : g.region P l) (level : l + (r:ℝ)^12 ≤ (r:ℝ)^19)
    (stable : g.stable P l A)
    (mon : ∀ u v, f u ≤ f v → I u ≤ I v)
    (htdef : T = H.filter (fun u => j < I u)) (up : Upward H A f)
    (hblock : ∀ u ∈ A \ T, I u = j)
    (hheavy : ∀ B, Free H E f B → (∀ u ∈ B, I u = j) → s ≤ B.card →
      ∀ x y, I x = j → I y = j → f x = f y)
    (hx : η^50 ≤ den P H) (he : den P E ≤ K * η^10 * den P H)
    (ha : η^4 * den P H ≤ den P A) (ht : den P T < η^4 * den P H)
    (bad : ∀ B, Free H E f B → (B.card:ℝ) ≤ K)
    (ih : ∀ (Q : Finset (ZMod m)) (q : ℝ), g.region Q q → q ≤ l + (r:ℝ)^12 →
      ∀ U Z : Finset (ZMod m), η^3 ≤ den Q U → den Q Z ≤ η * den Q U →
        ∃ B, Free U Z f B ∧ s ≤ B.card) :
    ∃ B, Free H E f B ∧ s*r ≤ B.card := by
  have hp := safe.hp
  have hk := safe.Kpos
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have ll : l ≤ (r:ℝ)^19 := (le_add_of_nonneg_right (by positivity)).trans level
  have hmin := safe.lower.trans (safe.alpha_min hx ha)
  have err := safe.err_abs (d_unit P H) he
  have ht' : den P T ≤ η^4 :=
    ht.le.trans (mul_le_of_le_one_right (by positivity) (d_unit _ _))
  by_cases hc : η^2 < den P A
  · obtain ⟨hL,hZ,hsmall⟩ := safe.high hc ht' (d_split P A T) err
    obtain ⟨B,hB,hsize⟩ := ih P l reg (le_add_of_nonneg_right (by positivity)) (A \ T)
      (E ∪ T) hL ((d_union _ _ _).trans hZ)
    have same := hheavy B (block_free up hB) (fun u hu => hblock u (hB.1 hu)) hsize
    have incl (u : ZMod m) (hu : u ∈ A) (w : ZMod m) (hw : w ∈ H)
        (hlt : f u < f w) : w ∈ E ∪ T := by
      apply mem_union_right
      by_contra hnot
      have hwu := up.2 u hu w hw hlt
      have hnt : u ∉ T := by
        intro h
        apply hnot
        rw [htdef] at h ⊢
        exact mem_filter.mpr ⟨hw,lt_of_lt_of_le (mem_filter.mp h).2 (mon u w hlt.le)⟩
      exact hlt.ne (same u w (hblock _ (mem_sdiff.mpr ⟨hu,hnt⟩))
        (hblock _ (mem_sdiff.mpr ⟨hwu,hnot⟩)))
    have pair := dense_of_forbidden up.1 (subset_union_left (s₁ := E) (s₂ := T)) incl bad
    have htau : den P (E ∪ T) ≤ 2*den P A := by
      have hm : η^4 ≤ η^2 := safe.eta_anti (by decide)
      linarith [d_union P E T]
    exact (hsmall.not_ge ((g.split reg ll stable hmin htau pair).1.trans (d_union P E T))).elim
  · have h1 : K*η ≤ 1 := by
      simpa using (safe.tiny_pow (show 1 ≤ 31 by decide)).trans (by norm_num : (1:ℝ)/100 ≤ 1)
    have he' : den P E ≤ den P A := calc
      _ ≤ K*η^10*den P H := he
      _ = (K*η)*η^9*den P H := by ring
      _ ≤ η^4*den P H := by
        exact mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_left (by positivity) h1).trans (safe.eta_anti (by decide)))
          (d_nonneg _ _)
      _ ≤ _ := ha
    have htau : den P (E ∪ A) ≤ 2*den P A := by linarith [d_union P E A]
    have pair := dense_of_forbidden up.1 (subset_union_left (s₁ := E) (s₂ := A))
      (fun u hu w hw hlt => mem_union_right _ (up.2 u hu w hw hlt)) bad
    obtain ⟨Q,hreg,hden,hhits⟩ := (g.split reg ll stable hmin htau pair).2 E
    apply backwards up (subset_union_left (s₁ := E) (s₂ := A)) subset_union_right Q
    intro i V hv hvq
    obtain ⟨q,hq,hq'⟩ := hreg i
    have hlarge := g.large hq (hq'.trans (level.trans (pow_le_pow_right₀ hr1 (by decide))))
    have hcost := clean_cost safe.ep hlarge
      (show 0 ≤ K^20 * den P (E ∪ A) from mul_nonneg (by positivity) (d_nonneg _ _))
      (bad V hv) (fun v h => by
        obtain ⟨j,hj,hj'⟩ := hvq v h
        exact hhits i j hj v hj') A
    obtain ⟨h1,h2⟩ := safe.low hx ha he (le_of_not_gt hc) htau
      (hden i).2 (d_nonneg _ _) hcost ((hden i).1.trans (by
        have h := d_split (Q i) A (clean (Q i) A (E ∪ A) V)
        rw [add_comm] at h
        exact h))
    exact ih (Q i) q hq hq' _ _ h1 ((d_union _ _ _).trans h2)
end
end AV787

namespace AV787
open Finset
open scoped Classical
variable {m r : ℕ} [NeZero m] {K : ℝ}

/-- The induction of Korsky §3, with an explicit remaining budget. -/
theorem grow (g : Geometry m r K (1/K^(r^2))) (hr : 2 ≤ r) (hk : 2 ≤ K)
    (f : ZMod m → ℕ) (t : ℕ) (ht : 100*10^t ≤ r) (hK : (r:ℝ)^t ≤ K)
    (P : Finset (ZMod m)) (l : ℝ) (reg : g.region P l)
    (hl : l + (t:ℝ)*(r:ℝ)^17 ≤ (r:ℝ)^19) (H E : Finset (ZMod m))
    (hx : (tol K t)^3 ≤ den P H) (he : den P E ≤ tol K t * den P H) :
    ∃ B, Free H E f B ∧ r^t ≤ B.card := by
  have hk1 : 1 ≤ K := by linarith
  have hk0 : 0 < K := by linarith
  have hr2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : (1:ℝ) ≤ r := by linarith
  induction t generalizing P l H E with
  | zero =>
    have hpos : 0 < den P H := lt_of_lt_of_le (by unfold tol; positivity) hx
    have hn : H.Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn, d_empty] at hpos
      exact (lt_irrefl _ hpos)
    obtain ⟨u,hu⟩ := hn
    refine ⟨{u},⟨singleton_subset_iff.mpr hu,?_⟩,by simp⟩
    intro v hv w hw hne
    exact (hne ((mem_singleton.mp hv).trans (mem_singleton.mp hw).symm)).elim
  | succ t ih =>
    have hs := safe_tol hk ht
    let η := tol K t
    have hp : 0 < η := hs.hp
    have hpay : (r:ℝ)^16 + (r:ℝ)^12 ≤ (r:ℝ)^17 := by
      have h16 : (r:ℝ)^12 ≤ (r:ℝ)^16 := pow_le_pow_right₀ hr1 (by decide)
      have h17 : 2*(r:ℝ)^16 ≤ (r:ℝ)^17 := by
        rw [pow_succ (r:ℝ) 16,mul_comm]
        gcongr
      linarith
    have hlevel : l ≤ (r:ℝ)^19 := (le_add_of_nonneg_right (by positivity)).trans hl
    have hslo : 1/K^r ≤ tol K (t+1) := invpow_antitone hk1 ht
    have hshi : tol K (t+1) ≤ 1 / K := by
      have hn : 1 ≤ 100*10^(t+1) := by exact Nat.succ_le_of_lt (by positivity)
      simpa [tol] using invpow_antitone hk1 hn
    by_contra hn
    have bad (B : Finset (ZMod m)) (hb : Free H E f B) : B.card < r^t*r := by
      rw [← pow_succ]
      exact lt_of_not_ge (fun h => hn ⟨B,hb,h⟩)
    obtain ⟨I,hi,hm,hw⟩ := blocks (show 0 < r^t from pow_pos (by omega) _) bad
    let U (j : Fin (2*r)) := H.filter (fun u => j.val ≤ I u)
    obtain ⟨Q,q,hq,hq',hd,he',st⟩ := g.stabilize reg hlevel hslo hshi hx he
      (n := 2*r) (by omega) le_rfl U (fun _ => filter_subset _ _)
    rw [tol_step,← pow_mul] at hd
    change η^50 ≤ den Q H at hd
    rw [tol_step] at he'
    change den Q E ≤ K * η^10 * den Q H at he'
    have hdx : 0 < den Q H := lt_of_lt_of_le (by positivity) hd
    have hsub : η^4 * den Q H ≤ den Q H :=
      mul_le_of_le_one_left hdx.le ((hs.eta_le (by decide)).trans hs.eta_one)
    obtain ⟨j,hup,hU,hT,hblock⟩ :=
      last_tail (P := Q) (by omega : 0 < 2*r) hi hm (by positivity) hsub
    have hst := st j (le_trans (mul_le_mul_of_nonneg_right
      (by rw [tol_step]; exact hs.eta_anti (by decide)) hdx.le) hU)
    have hremain : q+(r:ℝ)^12+(t:ℝ)*(r:ℝ)^17 ≤ (r:ℝ)^19 := by
      rw [Nat.cast_succ,add_mul,one_mul] at hl
      linarith
    have hsmall : q + (r:ℝ)^12 ≤ (r:ℝ)^19 :=
      (le_add_of_nonneg_right (by positivity)).trans hremain
    have hbK (B : Finset (ZMod m)) (hb : Free H E f B) : (B.card:ℝ) ≤ K := by
      apply le_trans _ hK
      exact_mod_cast (by rw [pow_succ]; exact (bad B hb).le : B.card ≤ r^(t+1))
    apply hn
    rw [pow_succ]
    apply advance g hs hr H E (U j) (H.filter (fun u => j.val < I u)) Q f I j.val
      hq hsmall hst hm rfl hup hblock (hw j.val) hd he' hU hT hbK
    intro R a hR hR' A Z hA hZ
    have ht' : 100*10^t ≤ r :=
      (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.le_succ _))).trans ht
    exact ih ht' ((pow_le_pow_right₀ hr1 (Nat.le_succ _)).trans hK) R a hR
      (by linarith) A Z hA hZ

end AV787

namespace AV787
open Filter Finset
open scoped Classical

lemma unrestricted {r d m : ℕ} [NeZero m] {K : ℝ}
    (g : Geometry m r K (1/K^(r^2))) (hk : 2 ≤ K) (hr : 2 ≤ r) (hd : d ≤ r)
    (ht : 100*10^d ≤ r) (hK : (r:ℝ)^d ≤ K)
    (H : Finset (ZMod m)) (f : ZMod m → ℕ) (hH : m ≤ 10*H.card) :
    ∃ B, Free H ∅ f B ∧ r^d ≤ B.card := by
  have hr2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : (1:ℝ) ≤ r := by linarith
  have hk0 : 0 < K := by linarith
  have hcard : 1/10 ≤ den (univ : Finset (ZMod m)) H := by
    have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
    rw [den,univ_inter,card_univ,ZMod.card,le_div_iff₀ hm]
    have hh : (m:ℝ) ≤ 10 * (H.card:ℝ) := by exact_mod_cast hH
    linarith
  have hinit : tol K d ^ 3 ≤ 1/10 := by
    rw [tol,div_pow,one_pow,← pow_mul]
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10)
    have hn : 1 ≤ (10:ℕ)^d := Nat.succ_le_of_lt (by positivity)
    calc
      _ ≤ (2:ℝ)^4 := by norm_num
      _ ≤ K^4 := pow_le_pow_left₀ (by norm_num) hk _
      _ ≤ K^_ := pow_le_pow_right₀ (by linarith) (by omega)
  have hl : 1 + (d:ℝ)*(r:ℝ)^17 ≤ (r:ℝ)^19 := by
    have hd' : (d:ℝ) ≤ r := by exact_mod_cast hd
    have h18 : 1 ≤ (r:ℝ)^18 := one_le_pow₀ hr1
    have hstep : 2*(r:ℝ)^18 ≤ (r:ℝ)^19 := by
      rw [pow_succ (r:ℝ) 18,mul_comm]
      gcongr
    have hstep' : (d:ℝ)*(r:ℝ)^17 ≤ (r:ℝ)^18 := by
      rw [pow_succ (r:ℝ) 17,mul_comm]
      gcongr
    linarith
  apply grow g hr hk f d ht hK _ 1 g.start hl H ∅ (hinit.trans hcard)
  rw [d_empty]
  exact mul_nonneg (by unfold tol; positivity) (d_nonneg _ _)

set_option maxRecDepth 4096 in
lemma fit_power {p : ℕ} {x : ℝ} (hp : 2 ≤ p) (hx : (p:ℝ)^100 ≤ x) :
    ∃ r : ℕ, p ≤ r ∧ (r:ℝ)^100 ≤ x ∧ x < ((r:ℝ)+1)^100 := by
  have ex : ∃ n : ℕ, x < (n:ℝ)^100 := by
    obtain ⟨n,hn⟩ := exists_nat_gt (max 1 x)
    have h := (lt_of_le_of_lt (le_max_left _ _) hn).le
    apply Exists.intro n
    exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hn)
      (by simpa using pow_le_pow_right₀ h (show 1 ≤ 100 by decide))
  have hgt : p < Nat.find ex := by
    by_contra! hn
    have hle : (Nat.find ex:ℝ) ≤ p := by exact_mod_cast hn
    exact (Nat.find_spec ex).not_ge ((pow_le_pow_left₀ (by positivity) hle 100).trans hx)
  let r := Nat.find ex - 1
  have hr : r + 1 = Nat.find ex := by dsimp [r]; omega
  refine ⟨r,by omega,le_of_not_gt (Nat.find_min ex (show r < Nat.find ex by omega)),?_⟩
  rw [← Nat.cast_add_one,hr]
  exact Nat.find_spec ex

lemma power_event (d : ℕ) : ∀ᶠ r : ℕ in atTop, (r:ℝ)^d ≤ (2:ℝ)^r := by
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt d
    (by norm_num : (1:ℝ) < 2)).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with r h
  simpa using ((div_lt_iff₀ (by positivity : (0:ℝ) < 2^r)).mp h).le

set_option maxRecDepth 4096 in
lemma ordered_of_degree (models : HasModels) (e d : ℕ) (hd : 101*e = d) : OrderedBound e := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (models.and (power_event d))
  let p := N + d + 2^100 + 100*10^d + 2
  have hp : 2 ≤ p := by dsimp [p]; omega
  have ev : ∀ᶠ m : ℕ in atTop, (p:ℝ)^100 ≤ Real.log (m:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  unfold OrderedBound
  filter_upwards [ev] with m hm
  intro hm0 ho H f hH
  let : NeZero m := ⟨hm0.ne'⟩
  obtain ⟨r,hpr,hlo,hhi⟩ := fit_power hp hm
  have hf : N ≤ r := by dsimp [p] at hpr; omega
  have hr : 2 ≤ r := hp.trans hpr
  obtain ⟨hg,hpow⟩ := hN r hf
  obtain ⟨g⟩ := hg m ho hlo
  have hk : (2:ℝ) ≤ 2^r := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ r by omega)
  obtain ⟨B,hb,hc⟩ := unrestricted g hk hr (d := d)
    (by dsimp [p] at hpr; omega) (by dsimp [p] at hpr; omega) hpow H f hH
  refine ⟨B,hb,?_⟩
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have h2 : (2:ℝ)^100 ≤ r := by exact_mod_cast (show 2^100 ≤ r by dsimp [p] at hpr; omega)
  have hlog : Real.log (m:ℝ) ≤ (r:ℝ)^101 := calc
    _ ≤ ((r:ℝ)+1)^100 := hhi.le
    _ ≤ (2*(r:ℝ))^100 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = (2:ℝ)^100 * (r:ℝ)^100 := mul_pow _ _ _
    _ ≤ (r:ℝ)^101 := by
      rw [pow_succ (r:ℝ) 100,mul_comm]
      gcongr
  calc
    _ ≤ ((r:ℝ)^101)^e := pow_le_pow_left₀
      (lt_of_lt_of_le (by positivity) hlo).le hlog _
    _ = (r:ℝ)^d := by rw [←pow_mul, hd]
    _ ≤ (B.card:ℝ) := by exact_mod_cast hc

theorem ordered (models : HasModels) (e : ℕ) : OrderedBound e :=
  ordered_of_degree models e _ rfl

end AV787

namespace AV787.Sifting
noncomputable section
open Finset
open scoped Pointwise Classical
variable {m : ℕ} {K ε : ℝ} {p : ℕ} {D C U T : Finset (ZMod m)}

def left (U : Finset (ZMod m)) (x : ZMod m) := U.image (fun u => u+x)
def right (T : Finset (ZMod m)) (y : ZMod m) := T.image (fun t => t-y)
def size (K t : ℝ) (p : ℕ) : ℝ := 1 / (2*K^p) * (1/K^5*t)^p

lemma count_eq (U T : Finset (ZMod m)) (x y : ZMod m) :
    (left U x ∩ right T y).card = (T.filter (fun f => f - (x+y) ∈ U)).card := by
  symm
  refine card_bij (fun f _ => f-y) ?_ ?_ ?_
  · intro f h
    obtain ⟨ht,hu⟩ := mem_filter.mp h
    exact mem_inter.mpr ⟨mem_image.mpr ⟨f-(x+y),hu,by abel⟩,mem_image.mpr ⟨f,ht,rfl⟩⟩
  · intro f _ g _ h
    exact sub_left_injective h
  · intro v hv
    obtain ⟨hl,hr⟩ := mem_inter.mp hv
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hr
    obtain ⟨u,hu,heq⟩ := mem_image.mp hl
    refine ⟨t,mem_filter.mpr ⟨ht,?_⟩,rfl⟩
    rw [show t-(x+y) = u by rw [show t-(x+y) = t-y-x by abel, ←heq]; abel]
    exact hu

lemma count_corr (U T : Finset (ZMod m)) (x y : ZMod m) :
    corr U T (x+y) = ((left U x ∩ right T y).card:ℝ)/T.card := by
  rw [count_eq]; rfl

lemma many (hk : 0 < K) (hd : D.Nonempty) (hs : smallShift ε D C) (hε : ε ≤ 1/K^p)
    (hc : 1/K^p * D.card ≤ ((D.filter fun v => 1/K^5 ≤ corr U T v).card : ℝ))
    (y : ZMod m) (hy : y ∈ C) :
    1/(2*K^p) * D.card ≤ ((D.filter fun x => 1/K^5 ≤ corr U T (x+y)).card : ℝ) := by
  let f (x : ZMod m) := if 1/K^5 ≤ corr U T x then (1:ℝ) else 0
  have he := hs.2 y hy f (by intro x; dsimp [f]; split <;> norm_num)
    (by intro x; dsimp [f]; split <;> norm_num)
  simp only [av,f,sum_boole] at he
  have hD : (0:ℝ) < D.card := Nat.cast_pos.mpr hd.card_pos
  rw [← le_div_iff₀ hD] at hc ⊢
  have hn := (abs_le.mp he).1
  rw [show (1:ℝ)/(2*K^p) = (1/K^p)/2 by ring]
  linarith [show 0 ≤ 1/K^p by positivity]

lemma moment (hk : 0 < K) (hd : D.Nonempty) (hs : smallShift ε D C)
    (ht : T.Nonempty) (hε : ε ≤ 1/K^p)
    (hc : 1/K^p * D.card ≤ ((D.filter fun v => 1/K^5 ≤ corr U T v).card : ℝ)) :
    (D.card:ℝ) * C.card * size K T.card p ≤
      ∑ e ∈ D ×ˢ C, ((left U e.1 ∩ right T e.2).card:ℝ)^p := by
  have ht' : (0:ℝ) < T.card := Nat.cast_pos.mpr ht.card_pos
  rw [sum_product_right]
  calc
    _ = ∑ _ ∈ C, (1/(2*K^p)*D.card)*(1/K^5*(T.card:ℝ))^p := by
      rw [sum_const,nsmul_eq_mul]
      unfold size
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro y hy
      let W := D.filter (fun x => 1/K^5 ≤ corr U T (x+y))
      calc
        _ ≤ (W.card:ℝ)*(1/K^5*(T.card:ℝ))^p :=
          mul_le_mul_of_nonneg_right (many hk hd hs hε hc y hy) (by positivity)
        _ = ∑ _ ∈ W, (1/K^5*(T.card:ℝ))^p := by rw [sum_const,nsmul_eq_mul]
        _ ≤ ∑ x ∈ W, ((left U x ∩ right T y).card:ℝ)^p := by
          apply sum_le_sum
          intro x hx
          have h := (mem_filter.mp hx).2
          rw [count_corr] at h
          exact pow_le_pow_left₀ (by positivity) ((le_div_iff₀ ht').mp h) _
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by
          intro x _ _; positivity)
end
end AV787.Sifting

namespace AV787.Sifting
open Finset
open scoped Pointwise
noncomputable section
variable {K n a t v x : ℝ} {p : ℕ}

lemma size_eq (K t : ℝ) (p : ℕ) :
    size K t p = t^p / (2*(K^p)^6) := by
  rw [size,mul_pow,div_pow,one_pow,pow_right_comm K 5 p]
  ring

lemma sifting_small (hK : 0 < K) (hR : 32 ≤ K^p) (ht : 0 < t)
    (hn : 0 ≤ v) (h : v/t < 1/K^7) :
    v^p < (1/4) * size K t p / 2 := by
  have h' : v ≤ t/K^7 := by
    simpa only [div_mul_eq_mul_div,one_mul] using ((div_lt_iff₀ ht).mp h).le
  rw [size_eq]
  calc
    v^p ≤ (t/K^7)^p := pow_le_pow_left₀ hn h' _
    _ = t^p/(K^p)^7 := by rw [div_pow,pow_right_comm K 7 p]
    _ < t^p/(16*(K^p)^6) := by
      apply div_lt_div_of_pos_left (by positivity) (by positivity)
      rw [pow_succ (K^p) 6, mul_comm 16]
      exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
    _ = _ := by ring

lemma sifting_size (hK : 0 < K) (hR : 32 ≤ K^p) (ht : 0 < t) (ha : 0 < a)
    (hn : 0 < n) (ha' : a ≤ K^3*t) (h : n*size K t p/(4*a^p)<x) :
    0 < x ∧ n ≤ K^(22*p) * x := by
  have hm : 0 < size K t p := by unfold size; positivity
  have h1 : 1 ≤ K^p := by linarith
  have h13 : 8 ≤ (K^p)^13 := by
    have h' : K^p ≤ (K^p)^13 := by simpa using pow_le_pow_right₀ h1 (show 1 ≤ 13 by decide)
    linarith
  have key : 4*a^p ≤ K^(22*p) * size K t p := by
    rw [Nat.mul_comm 22,pow_mul,size_eq]
    calc
      _ ≤ 4*(K^3*t)^p := by gcongr
      _ = 4*(K^p)^3*t^p := by rw [mul_pow,pow_right_comm K 3 p]; ring
      _ = (8*(K^p)^9)*(t^p/(2*(K^p)^6)) := by field_simp; ring
      _ ≤ ((K^p)^13*(K^p)^9)*(t^p/(2*(K^p)^6)) := by gcongr
      _ = _ := by ring
  refine ⟨lt_of_lt_of_le (by positivity) h.le,?_⟩
  calc
    n ≤ K^(22*p)*(n*size K t p/(4*a^p)) := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left key hn.le).trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left h.le (by positivity)

lemma proportion {m : ℕ} {X Y D C U T : Finset (ZMod m)} (hK : 0 < K)
    (hR : 32 ≤ K^p) (ht : (0:ℝ) < T.card) (hx : X ⊆ D) (hy : Y ⊆ C)
    (hx0 : (0:ℝ) < X.card) (hy0 : (0:ℝ) < Y.card)
    (hb : (((X ×ˢ Y).filter (fun e =>
      ((left U e.1 ∩ right T e.2).card:ℝ)^p < (1/4) * size K T.card p / 2)).card:ℝ)
        < 1/4*X.card*Y.card) :
    3/4 ≤ pairMass X Y (goodSums K D C U T) 0 := by
  let G (e : ZMod m × ZMod m) := e.1+e.2-0 ∈ goodSums K D C U T
  have sub : ((X ×ˢ Y).filter fun e => ¬ G e) ⊆ (X ×ˢ Y).filter (fun e =>
      ((left U e.1 ∩ right T e.2).card:ℝ)^p < (1/4)*size K T.card p/2) := by
    intro e he
    obtain ⟨hxy,hbad⟩ := mem_filter.mp he
    obtain ⟨hu,hv⟩ := mem_product.mp hxy
    refine mem_filter.mpr ⟨hxy,sifting_small hK hR ht (Nat.cast_nonneg _) ?_⟩
    rw [← count_corr]
    exact lt_of_not_ge fun h => hbad (by
      dsimp [G,goodSums]
      rw [sub_zero]
      exact mem_filter.mpr ⟨add_mem_add (hx hu) (hy hv),h⟩)
  have he := lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card sub)) hb
  have count := congrArg (fun n : ℕ => (n:ℝ)) (card_filter_add_card_filter_not (s:=X ×ˢ Y) G)
  simp only [Nat.cast_add,card_product,Nat.cast_mul] at count
  unfold pairMass
  rw [le_div_iff₀ (by positivity)]
  change 3/4 * ((X.card:ℝ)*Y.card) ≤ (((X ×ˢ Y).filter G).card:ℝ)
  linarith
end
end AV787.Sifting

namespace AV787
open Finset Filter Sifting
open scoped Pointwise

/-- Sifting in Korsky §5. Take the 10r-th moment and use the asymmetric
sifting lemma from the Beker formalization on the translates U+x and T-y. -/
theorem sifter : CanSift := by
  unfold CanSift
  filter_upwards [eventually_ge_atTop 10] with r hr
  intro m inst K ε
  let p := 10*r
  have hK2 : 2 ≤ K := by
    simpa [K] using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ r by omega)
  have hk : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hp : 5 ≤ p := by dsimp [p]; omega
  have hR : 32 ≤ K^p := by
    calc
      (32:ℝ) = 2^5 := by norm_num
      _ ≤ K^5 := pow_le_pow_left₀ (by norm_num) hK2 _
      _ ≤ K^p := pow_le_pow_right₀ hK1 hp
  have he : 1 / K^(r^2) ≤ 1 / K^p := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ hK1 (by rw [pow_two]; exact Nat.mul_le_mul_right r hr)
  intro D C U T hd hc hs hu ht hut hC
  have Ht : (0:ℝ) < T.card := Nat.cast_pos.mpr ht.card_pos
  have Hu : (0:ℝ) < U.card := Nat.cast_pos.mpr hu.card_pos
  have hd' : (0:ℝ) < D.card := Nat.cast_pos.mpr hd.card_pos
  have hc' : (0:ℝ) < C.card := Nat.cast_pos.mpr hc.card_pos
  have hm := moment hk hd hs ht he hC
  obtain ⟨X,hX,Y,hY,hx,hy,hb⟩ :=
    Erdos787Beker.asymmetric_sifting D C hd hc (left U) (right T) p Hu Ht
      (show 0 < size K T.card p by unfold size; positivity) (show (0:ℝ) < 1/4 by norm_num)
      (fun _ _ => Nat.cast_le.mpr card_image_le) (fun _ _ => Nat.cast_le.mpr card_image_le) hm
  have hTT : (T.card:ℝ) ≤ K^3 * T.card :=
    le_mul_of_one_le_left Ht.le (one_le_pow₀ hK1)
  obtain ⟨hx',hx''⟩ := sifting_size hk hR Ht Ht hd' hTT hx
  obtain ⟨hy',hy''⟩ := sifting_size hk hR Ht Hu hc' hut hy
  rw [show 22*p=220*r by dsimp [p]; omega] at hx'' hy''
  exact ⟨X,hX,Y,hY,card_pos.mp (Nat.cast_pos.mp hx'),card_pos.mp (Nat.cast_pos.mp hy'),
    hx'',hy'',proportion hk hR Ht hX hY hx' hy' hb⟩

end AV787

namespace AV787
open Finset
open scoped Pointwise
noncomputable section
variable {m : ℕ} {K : ℝ} {D C U T X Y W : Finset (ZMod m)}

lemma rect_mean {S : Finset (ZMod m)} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hp : ∀ t ∈ W, 1/2 ≤ pairMass X Y S t) :
    ∃ x ∈ X, ∃ y ∈ Y, (W.card:ℝ)/2 ≤
      ∑ w ∈ W, if x+y-w ∈ S then (1:ℝ) else 0 := by
  have hx : (0:ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
  have hy : (0:ℝ) < Y.card := Nat.cast_pos.mpr hY.card_pos
  have hs : (∑ _ ∈ X ×ˢ Y, (W.card:ℝ)/2) ≤
      ∑ e ∈ X ×ˢ Y, ∑ t ∈ W, if e.1+e.2-t ∈ S then (1:ℝ) else 0 := by
    rw [sum_comm]
    calc
      _ = ∑ _ ∈ W, (1/2:ℝ)*((X.card:ℝ)*Y.card) := by
        rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_product,Nat.cast_mul]
        ring
      _ ≤ _ := by
        apply sum_le_sum
        intro t h
        rw [sum_boole]
        exact (le_div_iff₀ (mul_pos hx hy)).mp (hp t h)
  obtain ⟨⟨x,y⟩,he,hxy⟩ := exists_le_of_sum_le (hX.product hY) hs
  obtain ⟨hx,hy⟩ := mem_product.mp he
  exact ⟨x,hx,y,hy,hxy⟩

lemma av_shift_corr (X U T : Finset (ZMod m)) (b : ZMod m) :
    av T (fun f => den (X.image fun w => -b + f + w) U) =
    av X (fun w => corr U T (b-w)) := by
  have count (f : ZMod m) : den (X.image fun w => -b + f + w) U =
      (∑ w ∈ X, if f - (b-w) ∈ U then (1:ℝ) else 0) / X.card := by
    have hi : Function.Injective (fun w : ZMod m => -b + f + w) :=
      fun _ _ h => add_left_cancel h
    rw [den,card_image_of_injective _ hi,sum_boole]
    congr 2
    symm
    refine card_bij (fun w _ => -b + f + w) ?_ ?_ ?_
    · intro w h
      obtain ⟨hw,hu⟩ := mem_filter.mp h
      exact mem_inter.mpr ⟨mem_image.mpr ⟨w,hw,rfl⟩,by rwa [show -b+f+w = f-(b-w) by abel]⟩
    · exact fun _ _ _ _ eq => hi eq
    · intro z hz
      obtain ⟨hz,hu⟩ := mem_inter.mp hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact ⟨w,mem_filter.mpr ⟨hw,by rwa [show f-(b-w) = -b+f+w by abel]⟩,rfl⟩
  simp only [av,count,corr,← Finset.sum_div]
  rw [sum_comm,div_right_comm]
  simp only [sum_boole]

/-- Fix a pair after averaging over the almost periods. The sign in the
translate follows from the convention f−v used by corr. -/
theorem fix_sum (hk : 2 ≤ K) (hd : ∀ d ∈ D, -d ∈ D) (hc : C ⊆ D)
    (hx : X ⊆ D) (hy : Y ⊆ C) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hw : W.Nonempty) (ht : T.Nonempty)
    (hp : ∀ t ∈ W, 1/2 ≤ pairMass X Y (goodSums K D C U T) t) :
    ∃ z ∈ D + D, 1 / K^9 ≤ av T (fun f => den (W.image fun w => z + f + w) U) := by
  obtain ⟨x,hx',y,hy',h⟩ := rect_mean hX hY hp
  refine ⟨-(x+y),by rw [neg_add]; exact add_mem_add (hd x (hx hx')) (hd y (hc (hy hy'))),?_⟩
  rw [av_shift_corr,av]
  have hw' : (0:ℝ) < W.card := Nat.cast_pos.mpr hw.card_pos
  have ht' : (0:ℝ) < T.card := Nat.cast_pos.mpr ht.card_pos
  have hk0 : 0 < K := by linarith
  rw [le_div_iff₀ hw']
  calc
    _ ≤ (1/K^7) * (W.card/2:ℝ) := by
      rw [show (1/K^7)*(W.card/2:ℝ) = 1/(2*K^7)*W.card by ring]
      apply mul_le_mul_of_nonneg_right _ hw'.le
      apply one_div_le_one_div_of_le (by positivity)
      have h2 : 2 ≤ K^2 := by nlinarith
      calc
        _ ≤ K^2*K^7 := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = K^9 := by ring
    _ ≤ (1/K^7) * (∑ w ∈ W, if x+y-w ∈ goodSums K D C U T then (1:ℝ) else 0) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun w _ => ?_
      split_ifs with hh
      · rw [mul_one]
        exact (mem_filter.mp hh).2
      · rw [mul_zero]
        unfold corr
        positivity
end
end AV787
end

section
namespace AV787

theorem radius_bound {r : ℕ} (hr : 10^6 ≤ r) {l b d ρ : ℝ}
    (hL : -Real.log ρ ≤ l) (hρ : 0 < ρ) (hb : 1 ≤ b) (hb' : b ≤ (r:ℝ)^20)
    (hd : 0 ≤ d) (hd' : d ≤ (r:ℝ)^9) :
    -Real.log (ρ * (1 / ((2:ℝ)^r)^(300*r)) / (400000 * b^2 * (2*d+1)) / 2)
      ≤ l + (r:ℝ)^9 := by
  have hr' : (1000000:ℝ) ≤ r := by exact_mod_cast (by norm_num at hr; exact hr : 1000000 ≤ r)
  have hr1 : (1:ℝ) ≤ r := by linarith
  have hr0 : (0:ℝ) < r := by linarith
  have hb0 : 0 < b := by linarith
  have hd0 : 0 < 2*d+1 := by positivity
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have h4 : Real.log 400000 ≤ 400000 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<400000)]
  have hlog := Real.log_le_sub_one_of_pos hr0
  have hblog : Real.log b ≤ 20 * r := by
    have h := Real.log_le_log hb0 hb'
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have hdlog : Real.log (2*d+1) ≤ 2 + 9*r := by
    have h := Real.log_le_log hd0
      (show 2*d+1 ≤ 3 * (r:ℝ)^9 by linarith [one_le_pow₀ (n := 9) hr1])
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
    push_cast at h
    linarith
  have hbase : ((300:ℝ)*r)*(r*Real.log 2) ≤ 300*(r:ℝ)^2 := by
    calc
      _ = 300*(r:ℝ)^2*Real.log 2 := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h2
  have htop : 300*(r:ℝ)^2 + 49*r + 400003 ≤ (r:ℝ)^9 := by
    calc
      _ ≤ 301*(r:ℝ)^2 := by nlinarith [mul_le_mul_of_nonneg_right hr' hr0.le]
      _ ≤ (r:ℝ)^3 := by
        rw [pow_succ (r:ℝ) 2,mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := pow_le_pow_right₀ hr1 (by decide)
  rw [Real.log_div (by positivity) (by norm_num),
    Real.log_div (by positivity) (by positivity),
    Real.log_mul hρ.ne' (by positivity), Real.log_div one_ne_zero (by positivity),
    Real.log_one, Real.log_pow, Real.log_pow,
    Real.log_mul (by positivity) hd0.ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_pow]
  push_cast
  linarith
end AV787
end

section
namespace AV787
open Finset Filter

theorem assemble (split : CanSplit) (stab : CanStabilize)
    (frames : ∀ᶠ r : ℕ in atTop, ∀ (m : ℕ) [NeZero m], Odd m →
      (r : ℝ)^100 ≤ Real.log (m : ℝ) →
      Nonempty (Frame m r ((2 : ℝ)^r) (1 / ((2 : ℝ)^r)^(r^2)))) : HasModels := by
  unfold CanSplit at split
  unfold CanStabilize at stab
  unfold HasModels
  filter_upwards [split,stab,frames] with r hsp hst hf
  intro m inst ho hm
  obtain ⟨b⟩ := hf m ho hm
  have start : b.reg univ 1 := ⟨0,univ,b.initial,by simp⟩
  have level : ∀ {P l}, b.reg P l → 0 ≤ l := by
    rintro P l ⟨a,D,hD,_⟩
    exact b.level hD
  have ne : ∀ {P l}, b.reg P l → l ≤ (r:ℝ)^20 → P.Nonempty := by
    rintro P l ⟨a,D,hD,rfl⟩ _
    exact (b.nonempty hD).image _
  refine ⟨{ region := b.reg
            stable := Stable r (1/((2:ℝ)^r)^(r^2)) b.reg
            start := start
            level := level
            large := ?_
            stabilize := hst m b.reg level ne
            split := hsp m ho b }⟩
  rintro P l ⟨a,D,hD,rfl⟩ hl
  rw [card_image_of_injective D (show Function.Injective (fun x => a+x) from
    fun _ _ h => add_left_cancel h)]
  exact b.large hD hl

end AV787
end

-- Frequencies
section
noncomputable section

namespace AV787
open Finset Erdos787Beker
open scoped BigOperators Pointwise NNReal ZMod

variable {m : ℕ} [NeZero m]

theorem uavg (S : Finset (ZMod m)) (f : ZMod m → ℝ) :
    (∑ x, uniformMass S x * f x) = av S f := by
  simp [uniformMass, av, ite_mul, sum_ite_mem, ← mul_sum, div_eq_inv_mul]

omit [NeZero m] in
theorem pair_formula (X Y S : Finset (ZMod m)) (w : ZMod m) :
    pairMass X Y S w =
      av X (fun x => av Y (fun y => if x+y-w ∈ S then 1 else 0)) := by
  unfold pairMass av
  rw [← sum_boole (R := ℝ), sum_product]
  rw [← sum_div, div_mul_eq_div_div, div_right_comm]

omit [NeZero m] in
theorem pair_comm (X Y S : Finset (ZMod m)) (w : ZMod m) :
    pairMass X Y S w = pairMass Y X S w := by
  rw [pair_formula, pair_formula]
  simp only [av, ← sum_div]
  rw [sum_comm, div_right_comm]
  simp only [add_comm]

theorem pair_conv (X Y S : Finset (ZMod m)) :
    massConv (massConv (uniformMass Y)
      (fun x => if x ∈ -S then 1 else 0)) (uniformMass X) = pairMass X Y S := by
  funext w
  rw [pair_formula, ← uavg]
  unfold massConv
  refine sum_congr rfl fun x _ => ?_
  rw [mul_comm _ (uniformMass X x), ← uavg]
  congr 1
  refine Fintype.sum_equiv (Equiv.subLeft (w-x)) _ _ fun z => ?_
  simp only [Equiv.subLeft_apply, mem_neg, neg_eq_iff_eq_neg, exists_eq_right]
  rw [show x+(w-x-z)-w = -z by abel]

theorem pair_kernel (X Y S : Finset (ZMod m)) (t : ZMod m) :
    smoothedPairing (uniformMass Y) (uniformMass X) (uniformMass S) t =
    pairMass X Y S t / S.card := by
  rw [pair_comm, pair_formula, ← uavg, Finset.sum_div]
  unfold smoothedPairing
  refine sum_congr rfl fun y _ => ?_
  rw [← uavg, mul_div_assoc, Finset.sum_div]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [add_comm x y, mul_div_assoc]
  simp [uniformMass, ite_div]

theorem kernel_step (u w g f : ZMod m → ℝ) :
    smoothedPairing (massConv u w) g f = massConv u (smoothedPairing w g f) := by
  funext t
  rw [massConv_comm u (smoothedPairing w g f) t]
  have eq : massConv u w = massConv w u := funext (massConv_comm _ _)
  rw [eq]
  simp only [massConv, smoothedPairing, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun z => ?_
  simp only [Equiv.subRight_apply, show ∀ x : ZMod m, x+(z-a)-(t-a) = x+z-t from
    fun x => by abel]
  ring

theorem kernel_iter (u : ZMod m → ℝ) (X Y S : Finset (ZMod m)) (p : ℕ) (t : ZMod m) :
    smoothedPairing (smoothMass u (uniformMass Y) p) (uniformMass X) (uniformMass S) t =
      smoothMass u (pairMass X Y S) p t / S.card := by
  induction p generalizing t with
  | zero => exact pair_kernel X Y S t
  | succ p ih =>
    rw [smoothMass, smoothMass, kernel_step]
    simp only [massConv, ih, ← mul_div_assoc, ← sum_div]

theorem scaled_sqrt {x s a : ℝ} (hx : 0 < x) (hs : 0 < s)
    (h : a * Real.sqrt (s/x) ≤ 1/8) :
    (a / Real.sqrt (s*x)) * s ≤ 1/8 := by
  rw [Real.sqrt_div hs.le] at h
  rw [Real.sqrt_mul hs.le]
  refine le_trans (le_of_eq ?_) h
  have hn := Real.sqrt_pos.2 hx
  have hm := Real.sqrt_pos.2 hs
  field_simp
  nlinarith [congrArg ((· * a) : ℝ → ℝ) (Real.sq_sqrt hs.le)]

theorem vary_pair_mass (X Y S N : Finset (ZMod m)) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hS : S.Nonempty) (p : ℕ) (t : ZMod m) (ν : ℝ) (hv : 0 ≤ ν)
    (hb : (ν + 2 * (1/2 : ℝ)^p) * Real.sqrt ((S.card : ℝ)/X.card) ≤ 1/8)
    (hphase : ∀ k : ZMod m, 1 / 2 ≤ ‖ZMod.dft (fun x => (uniformMass N x : ℂ)) k‖ →
      ‖ZMod.stdAddChar (k * t) - 1‖ ≤ ν)
    (hsm : ∀ x, |smoothMass (uniformMass N) (pairMass X Y S) p x - pairMass X Y S x| ≤ 1/16)
    (h0 : 3/4 ≤ pairMass X Y S 0) : 1/2 ≤ pairMass X Y S t := by
  have hpos : (0:ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hi := smoothed_pairing_variation S X N (uniformMass Y)
    (uniformMass_nonneg Y) (sum_uniformMass hY) p t hv hphase
  dsimp only at hi
  rw [kernel_iter, kernel_iter, ← sub_div, abs_div, abs_of_pos hpos] at hi
  have hw := (div_le_iff₀ hpos).mp hi
  have hle := scaled_sqrt (Nat.cast_pos.mpr hX.card_pos) hpos hb
  linarith [(abs_le.mp (hw.trans hle)).1, (abs_le.mp (hsm 0)).1, (abs_le.mp (hsm t)).2]

end AV787
end
end

section
noncomputable section

namespace AV787
open Finset Erdos787Beker
open scoped Pointwise NNReal ZMod

variable {m : ℕ} [NeZero m]

set_option maxRecDepth 4096 in
def ScaleOK (r : ℕ) : Prop :=
  let K := (2 : ℝ)^r
  ∀ (b c : ℝ), 0 < b → 0 < c → b ≤ 2 * K^(220*r) * c →
    ((Dim b c r : ℕ) : ℝ) ≤ (r : ℝ)^9 ∧
    (1 / K^(300*r) + 2 * (1 / 2 : ℝ)^(1000*r^2)) * Real.sqrt (b/c) ≤ 1/8

set_option maxRecDepth 4096 in
theorem spectral_period {r : ℕ} (hr : 1 ≤ r)
    (hest : RadiusEstimate r) (scale : ScaleOK r)
    {X Y S B : Finset (ZMod m)} (hX : X.Nonempty) (hY : Y.Nonempty) (hS : S.Nonempty)
    {l : ℝ} (hB : Ball B l) (hl : l ≤ (r:ℝ)^20)
    (hbase : (S.card:ℝ) ≤ 2*((2:ℝ)^r)^(220*r) * X.card)
    (hsmall : ((Y+B).card:ℝ) ≤ ((2:ℝ)^r)^(250*r) * Y.card)
    (h0 : 3/4 ≤ pairMass X Y S 0) :
    ∃ W : Finset (ZMod m), Ball W (l + (r:ℝ)^9) ∧ W ⊆ B ∧
      ∀ t ∈ W, 1/2 ≤ pairMass X Y S t := by
  classical
  obtain ⟨B₀,ρ,rfl,hB₀⟩ := hB
  let K := (2:ℝ)^r
  let ν := (1 / K^(300*r)).toNNReal
  have hν : (ν:ℝ) = 1 / K^(300*r) := Real.coe_toNNReal _ (by unfold K; positivity)
  have hν₁ : ν ≤ 1 := by
    change (ν:ℝ) ≤ 1
    rw [hν]
    exact (div_le_one (by unfold K; positivity)).2 (one_le_pow₀ (one_le_pow₀ (by norm_num)))
  have hb := scale S.card X.card (Nat.cast_pos.mpr hS.card_pos) (Nat.cast_pos.mpr hX.card_pos) hbase
  have hcard : (-S).card = S.card := card_neg S
  have hsn : (-S).Nonempty := card_pos.mp (by rw [hcard]; exact hS.card_pos)
  have hp : 0 < r := by omega
  obtain ⟨N,J,R,ρ',_,_,hfreq,hJ,hw,hρ',hphase,hsm⟩ :=
    asymmetric_structured_sampling B₀ hB₀.1 Y (-S) X hY hsn hX
      (by norm_num : (0:ℝ)<1/16) (by positivity) hsmall (1000*r^2)
      (by positivity) ρ ν hB₀.2.2.2.1 hν₁ (by intro γ _; exact (hB₀.2.2.2.2.2 γ).symm.le)
  have hd : ((sampleDimensionBound (-S) X (1/16) (K^(250*r)) (1000*r^2) : ℕ):ℝ) ≤ (r:ℝ)^9 := by
    change (Dim (-S).card X.card r : ℝ) ≤ _
    rw [hcard]
    exact hb.1
  obtain ⟨W,hW,hWB,hWR⟩ := narrow hest hr B₀ R J ρ ν ρ' _ hB₀ hl hν hfreq hJ hd hw hρ'
  refine ⟨W,hW,hWB,?_⟩
  intro t ht
  dsimp only at hsm
  rw [pair_conv] at hsm
  apply vary_pair_mass X Y S N hX hY hS (1000*r^2) t (ν:ℝ) ν.coe_nonneg _ (hphase t (hWR ht)) hsm h0
  rw [hν]
  exact hb.2

end AV787
end
end

section
noncomputable section

namespace AV787
open Finset Filter
open scoped Pointwise

theorem level_bounds {r l l' : ℝ} (hr : 4 ≤ r) (hl : l ≤ 2*r^19)
    (hl' : l' ≤ l + 2*r^4) :
    l' ≤ r^20 ∧ l' + r^9 ≤ l + r^10 := by
  have h1 : 1 ≤ r := by linarith
  have h4 : r^4 ≤ r^9 := pow_le_pow_right₀ h1 (by decide)
  have h9 : r^9 ≤ r^19 := pow_le_pow_right₀ h1 (by decide)
  constructor
  · rw [show (20:ℕ) = 19+1 by rfl, pow_succ]
    linarith [mul_le_mul_of_nonneg_left hr (show 0≤r^19 from (one_le_pow₀ h1).trans' (by norm_num))]
  · rw [show r^10 = r^9 * r from pow_succ r 9]
    have hpos : 0 ≤ r^9 := (one_le_pow₀ h1).trans' (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hr hpos]

theorem sums_size {r : ℕ} {K : ℝ} (hk : 2 ≤ K) (hr : 1 ≤ r) {m : ℕ}
    {Y B C : Finset (ZMod m)} (hCB : ((C+B).card:ℝ) ≤ 2*C.card)
    (hYC : Y ⊆ C) (hY : (C.card:ℝ) ≤ K^(220*r) * Y.card) :
    ((Y+B).card:ℝ) ≤ K^(250*r) * Y.card := by
  have hp : 2*K^(220*r) ≤ K^(250*r) := by
    have k1 : 1 ≤ K := by linarith
    calc
      _ ≤ K * K^(220*r) := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = K^(220*r+1) := (pow_succ' _ _).symm
      _ ≤ K^(250*r) := pow_le_pow_right₀ k1 (by omega)
  have sub : Y+B ⊆ C+B := add_subset_add hYC Subset.rfl
  calc
    _ ≤ ((C+B).card:ℝ) := Nat.cast_le.mpr (card_le_card sub)
    _ ≤ 2*C.card := hCB
    _ ≤ 2*(K^(220*r) * Y.card) := by gcongr
    _ ≤ K^(250*r) * Y.card := by rw [← mul_assoc]; gcongr

set_option maxRecDepth 4096 in
theorem build_frames (hb : CanMakeBalls) (hscale : HasScales) :
    ∀ᶠ r : ℕ in atTop, ∀ (m : ℕ) [NeZero m], Odd m →
      (r:ℝ)^100 ≤ Real.log (m:ℝ) →
      Nonempty (Frame m r ((2:ℝ)^r) (1 / ((2:ℝ)^r)^(r^2))) := by
  unfold CanMakeBalls at hb
  unfold HasScales at hscale
  have si := sifter
  unfold CanSift at si
  filter_upwards [hb, hscale, si, eventually_ge_atTop (10^6)] with r hbr hs hsi hr
  intro m hm odd big
  have b := hbr m odd big
  let K := (2:ℝ)^r
  let ε := 1 / K^(r^2)
  have hr1 : 1 ≤ r := by omega
  have hr4 : (4:ℝ) ≤ r := by exact_mod_cast (show 4 ≤ r by omega)
  have hk : 2 ≤ K := le_self_pow₀ (by norm_num) (by omega)
  have rad : RadiusEstimate r := by
    intro l b' d ρ
    exact radius_bound hr
  refine ⟨{ ball := Ball
            initial := b.initial
            level := b.level
            nonempty := b.nonempty
            symmetric := b.symmetric
            large := b.large
            double := b.double
            shrink := ?_
            concentrate := ?_ }⟩
  · intro D l hD hl
    obtain ⟨C,c,hC,hc,hshift,_⟩ := b.shrink hD hl
    exact ⟨C,c,hC,hc,hshift⟩
  intro D l U T hD hl hU hT hut hot
  have top := level_bounds hr4 hl (show l ≤ l + 2*(r:ℝ)^4 from le_add_of_nonneg_right (by positivity))
  obtain ⟨C,c,hC,hc,hDC,hcov⟩ := b.shrink hD top.1
  obtain ⟨B,t,hB,ht,hCB,hcov'⟩ := b.shrink hC
    (level_bounds hr4 hl (show c ≤ l + 2*(r:ℝ)^4 by linarith [sq_nonneg ((r:ℝ)^2)])).1
  have hbnd := level_bounds hr4 hl (show t ≤ l + 2*(r:ℝ)^4 by linarith)
  obtain ⟨X,hx,Y,hy,hX,hY,hDX,hCY,h0⟩ :=
    hsi m D C U T (b.nonempty hD) (b.nonempty hC) hDC hU hT hut hot
  let S := goodSums K D C U T
  have h0' : 3/4 ≤ pairMass X Y S 0 := h0
  have hS : S.Nonempty := by
    by_contra! he
    norm_num [he,pairMass] at h0'
  have hbase : (S.card:ℝ) ≤ 2*K^(220*r) * X.card := by
    have sub : S ⊆ D+C := filter_subset _ _
    refine le_trans (Nat.cast_le.mpr (card_le_card sub)) (hcov.trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hDX (by norm_num)
  have hsum := sums_size hk hr1 hcov' hy hCY
  obtain ⟨W,hW,hWB,hpair⟩ := spectral_period hr1 rad hs hX hY hS hB hbnd.1 hbase hsum h0'
  obtain ⟨z,hz,havg⟩ := fix_sum hk (b.symmetric hD) hDC.1 hx hy hX hY (b.nonempty hW) hT hpair
  have hWC := hWB.trans hCB.1
  exact ⟨W,_,z,hW,hbnd.2,⟨hWC.trans hDC.1,fun v hv => hDC.2 v (hWC hv)⟩,hz,havg⟩

end AV787
end
end

-- Densities
/- A finite version of the projection argument in §2 of Samuel Korsky,
*Sum-Avoiding Subsets and a Problem of Erdős and Moser* (2026).
Here we average over a prime field and take the target modulus 4|T|+1. -/
namespace AV787.Proj
open Finset

def raw (m : ℕ) {q : ℕ} (a : ZMod q) (x : ℤ) : ℤ := m * (a.val:ℤ) * x / q
def proj (m : ℕ) {q : ℕ} (a : ZMod q) (x : ℤ) : ZMod m := raw m a x
def colour (m : ℕ) {q : ℕ} (a : ZMod q) (x : ℤ) : Fin 2 :=
  ⟨(raw m a x % 2).toNat, by omega⟩

lemma bounds (m : ℕ) {q : ℕ} (hq : 0<q) (a : ZMod q) (x : ℤ) :
    (q:ℤ) * raw m a x ≤ m * (a.val:ℤ) * x ∧
    m * (a.val:ℤ) * x < (q:ℤ) * raw m a x + q := by
  let v : ℤ := m * (a.val:ℤ) * x
  have h := Int.mul_ediv_add_emod v q
  have hr := Int.emod_lt_of_pos v (show 0 < (q:ℤ) by omega)
  have hn := Int.emod_nonneg v (show (q:ℤ) ≠ 0 by omega)
  change (q:ℤ)*(v/q) ≤ v ∧ v < (q:ℤ)*(v/q)+q
  omega

lemma midpoint (m : ℕ) {q : ℕ} (hq : 0<q) (a : ZMod q) {u v w : ℤ}
    (hc : colour m a u = colour m a v) (he : u+v = w+w) :
    proj m a u + proj m a v = proj m a w + proj m a w := by
  have hh := congrArg Fin.val hc
  simp only [colour] at hh
  obtain ⟨hu,hu'⟩ := bounds m hq a u
  obtain ⟨hv,hv'⟩ := bounds m hq a v
  obtain ⟨hw,hw'⟩ := bounds m hq a w
  have hmul := congrArg (fun z => (m:ℤ)*(a.val:ℤ)*z) he
  have hqp : 0 < (q:ℤ) := by omega
  have h₁ : raw m a u + raw m a v < raw m a w + raw m a w + 2 := by
    apply lt_of_mul_lt_mul_left _ hqp.le
    linarith only [hu,hv,hw',hmul]
  have h₂ : raw m a w + raw m a w < raw m a u + raw m a v + 2 := by
    apply lt_of_mul_lt_mul_left _ hqp.le
    linarith only [hu',hv',hw,hmul]
  have h : raw m a u + raw m a v = raw m a w + raw m a w := by omega
  unfold proj
  rw [← Int.cast_add, ← Int.cast_add, h]

lemma collision {m q : ℕ} [NeZero q] (hm : 0 < m) (a : ZMod q) {u v : ℤ}
    (hc : proj m a u = proj m a v) :
    a * ((u-v:ℤ) : ZMod q) ∈ (Icc (-((q/m:ℕ):ℤ)) (q/m:ℕ)).image (fun z : ℤ => (z : ZMod q)) := by
  have hq : 0 < q := NeZero.pos q
  obtain ⟨hu,hu'⟩ := bounds m hq a u
  obtain ⟨hv,hv'⟩ := bounds m hq a v
  have hz : ((raw m a u - raw m a v : ℤ) : ZMod m) = 0 := by
    rw [Int.cast_sub,sub_eq_zero]; exact hc
  obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp hz
  let y : ℤ := (a.val:ℤ) * (u-v) - q*z
  have hy : ((m:ℤ)*y).natAbs ≤ q := by
    have he : (m:ℤ)*y = (m:ℤ)*(a.val:ℤ)*u - m*(a.val:ℤ)*v -
        q*(raw m a u - raw m a v) := by
      rw [hz]; unfold y; ring
    rw [he,mul_sub]; omega
  rw [Int.natAbs_mul,Int.natAbs_natCast, Nat.mul_comm] at hy
  have hb := (Nat.le_div_iff_mul_le hm).mpr hy
  refine mem_image.mpr ⟨y,mem_Icc.mpr (by omega),?_⟩
  simp only [y, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
    ZMod.natCast_self,zero_mul,sub_zero]

end AV787.Proj

namespace AV787
namespace Proj
open Finset

lemma single {q m : ℕ} [Fact q.Prime] (hm : 0 < m) {u v : ℤ}
    (hne : u ≠ v) (hsmall : (u-v).natAbs < q) :
    (univ.filter (fun a : ZMod q => proj m a u = proj m a v)).card ≤ 2*(q/m)+1 := by
  have hz : ((u-v:ℤ) : ZMod q) ≠ 0 := by
    intro h
    have hd := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    rw [Int.natAbs_natCast] at hd
    exact hsmall.not_ge (Nat.le_of_dvd (by omega) hd)
  let s := Icc (-((q/m:ℕ):ℤ)) ((q/m:ℕ):ℤ)
  let t := s.image (fun z : ℤ => (z:ZMod q))
  refine le_trans (b := t.card) ?_ ?_
  · apply card_le_card_of_injOn (fun a : ZMod q => a * ((u-v:ℤ):ZMod q))
    · exact fun a ha => collision hm a (mem_filter.mp ha).2
    · exact fun _ _ _ _ he => mul_right_cancel₀ hz he
  · refine card_image_le.trans ?_
    rw [show s = _ from rfl,Int.card_Icc]
    omega

def bad (q m : ℕ) [Fact q.Prime] (T : Finset ℤ) (u : ℤ) : Finset (ZMod q) :=
  (T.erase u).biUnion fun v => univ.filter fun a => proj m a u = proj m a v

lemma row {q m : ℕ} [Fact q.Prime] {T : Finset ℤ}
    (hm : m=4*T.card+1) (hbig : m*m ≤ q) (hT : ∀ u ∈ T, ∀ v ∈ T, (u-v).natAbs<q)
    {u : ℤ} (hu : u ∈ T) : 2*(bad q m T u).card ≤ q := by
  have hmp : 0 < m := by omega
  have hq : m ≤ q/m := (Nat.le_div_iff_mul_le hmp).mpr hbig
  have h₁ : (bad q m T u).card ≤ T.card * (2*(q/m)+1) := by
    apply card_biUnion_le.trans
    refine (sum_le_sum (g := fun _ => 2*(q/m)+1) ?_).trans ?_
    · intro v hv
      obtain ⟨hv,ht⟩ := mem_erase.mp hv
      exact single hmp (Ne.symm hv) (hT _ hu v ht)
    · rw [sum_const,nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_erase_le)
  have h₂ : 2*(T.card*(2*(q/m)+1)) ≤ m*(q/m) := by
    rw [hm] at hq ⊢
    nlinarith
  exact (Nat.mul_le_mul_left 2 h₁).trans (h₂.trans (Nat.mul_div_le q m))

lemma choose_multiplier {q : ℕ} [Fact q.Prime] (T : Finset ℤ) (C : ℤ → Finset (ZMod q))
    (h : ∀ u ∈ T, 2*(C u).card ≤ q) :
    ∃ a : ZMod q, T.card ≤ 2*(T.filter fun u => a ∉ C u).card := by
  classical
  have he : (∑ a : ZMod q, 2*(T.filter fun u => a ∈ C u).card) =
      ∑ u ∈ T, 2*(C u).card := by
    rw [← mul_sum,← mul_sum]
    congr 1
    simp_rw [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    rw [← sum_filter]
    simp
  by_contra! he'
  have ht : (∑ _a : ZMod q, T.card) <
      ∑ a : ZMod q, 2*(T.filter fun u => a ∈ C u).card := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro a _
    have hb := card_filter_add_card_filter_not (s:=T) (fun u => a ∈ C u)
    have := he' a
    omega
  have hu := ht.trans_le (he.le.trans (sum_le_sum h))
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hu
  exact (Nat.lt_irrefl _) (hu.trans_eq (Nat.mul_comm _ _))

end Proj
open Finset Proj

theorem project : Projection := by
  intro T hT
  let m := 4*T.card+1
  let B := T.sup Int.natAbs
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (m*m+2*B+1)
  let : Fact q.Prime := ⟨hp⟩
  have hd : ∀ u ∈ T, ∀ v ∈ T, (u-v).natAbs<q := by
    intro u hu v hv
    have h₁ : u.natAbs ≤ B := Finset.le_sup hu
    have h₂ : v.natAbs ≤ B := Finset.le_sup hv
    omega
  obtain ⟨a,ha⟩ := choose_multiplier T (bad q m T)
    (fun u hu => row (T:=T) (q:=q) (m:=m) rfl (by omega) hd hu)
  have hcard : (T.filter fun u => a ∉ bad q m T u).card ≤ (T.image (proj m a)).card := by
    apply card_le_card_of_injOn (proj m a)
    · exact fun u hu => mem_image_of_mem _ (mem_filter.mp hu).1
    · intro u hu v hv he
      by_contra hn
      exact (mem_filter.mp hu).2 (mem_biUnion.mpr
        ⟨v,mem_erase.mpr ⟨Ne.symm hn,(mem_filter.mp hv).1⟩,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
  have ht := card_pos.mpr hT
  refine ⟨m,by unfold m; omega,⟨2*T.card,by unfold m;omega⟩,by unfold m;omega,
    proj m a,colour m a,by have : m=4*T.card+1 := rfl; omega,?_⟩
  intro u _ v _ w _ hc he
  exact midpoint m hp.pos a hc he

end AV787

/- A direct tangent-line proof of the descent behind Samuel Korsky,
*Sum-Avoiding Subsets and a Problem of Erdős and Moser*, §4.
We compare with the current densities, avoiding a change of probability law.
-/
noncomputable section
namespace AV787.Level
open Finset

lemma tilted {p q c : ℝ} (hp : 0<p) (hq : 0<q)
    (hc : -(1/1000000) ≤ c) (hc' : c ≤ 1/1000000) :
    p * Real.log (q/p) ≤ q-p + c*(q-p) + p/500000000000 := by
  have h : 0 < 1+c := by linarith
  have ht := Real.log_le_sub_one_of_pos (show 0<(1+c)*(q/p) by positivity)
  rw [Real.log_mul h.ne' (by positivity)] at ht
  have hu := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at hu
  have hv : (1+c)⁻¹ ≤ 1-c+1/500000000000 := by
    apply (inv_le_iff_one_le_mul₀ h).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr hc)]
  have hz : p*((1+c)*(q/p)) = (1+c)*q := by field_simp
  linarith only [mul_le_mul_of_nonneg_left ht hp.le,
    mul_le_mul_of_nonneg_left (show -Real.log (1+c) ≤ -c+1/500000000000 by linarith only [hu,hv]) hp.le,hz]

lemma loss {p q : ℝ} (hp : 0<p) (hq : 0<q) :
    p*Real.log (q/p) ≤ q-p-|q-p|/1000000+p/500000000000 := by
  rcases le_total p q with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [tilted (c:= -(1/1000000)) hp hq le_rfl (by norm_num)]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [tilted (c:=1/1000000) hp hq (by norm_num) le_rfl]

lemma loss_zero {p q : ℝ} (hp : p=0) (hq : 0≤q) (a b : ℝ) :
    p*a ≤ p*b + (q-p) - |q-p|/1000000+p/500000000000 := by
  rw [hp,sub_zero,abs_of_nonneg hq]
  linarith

def mark (δ x v : ℝ) := Real.log (1+v/(δ*x))
def ratio (δ x y v w : ℝ) := (δ*y+w)/(δ*x+v)

lemma log_mark {δ x y v w : ℝ} (hd : 0<δ) (hx : 0<x) (hy : 0≤y)
    (hv : 0≤v) (hw : 0≤w) :
    (y/x)*mark δ y w ≤ (y/x)*mark δ x v + (ratio δ x y v w-y/x)
      - |ratio δ x y v w-y/x|/1000000+(y/x)/500000000000 := by
  rcases hy.eq_or_lt with eq|hy
  · exact loss_zero (by rw [← eq,zero_div]) (by unfold ratio; positivity) _ _
  have h : 0 < ratio δ x y v w := by unfold ratio; positivity
  have he : (1+w/(δ*y))/(1+v/(δ*x)) = ratio δ x y v w/(y/x) := by
    unfold ratio
    have h1 : 0 < δ*x+v := by positivity
    have h2 : 0 < 1+v/(δ*x) := by positivity
    field_simp
  have ht := loss (show 0<y/x by positivity) h
  rw [← he,Real.log_div (by positivity) (by positivity)] at ht
  unfold mark
  linarith only [ht]

lemma log_base {x y : ℝ} (hx : 0<x) (hy : 0≤y) :
    (y/x)*Real.log (1/y) ≤ (y/x)*Real.log (1/x) + (1-y/x)
      - |1-y/x|/1000000+(y/x)/500000000000 := by
  rcases hy.eq_or_lt with eq|hy
  · exact loss_zero (by rw [← eq,zero_div]) (by norm_num) _ _
  have ht := loss (show 0<y/x by positivity) (show (0:ℝ)<1 by norm_num)
  rw [show (1:ℝ)/(y/x)=(1/y)/(1/x) by field_simp,Real.log_div (by positivity) (by positivity)] at ht
  linarith only [ht]

lemma gain {δ x y v w : ℝ} (hd : 0<δ) (hx : 0<x)
    (hv : δ*x≤v) :
    |w-v|/v/2000000 ≤ |1-y/x|/1000000+|ratio δ x y v w-y/x|/1000000 := by
  have h : 0 < v := lt_of_lt_of_le (by positivity) hv
  have he : w-v=(δ*x+v)*(ratio δ x y v w-y/x)-v*(1-y/x) := by
    unfold ratio
    have h1 : 0 < δ*x+v := by positivity
    field_simp
    ring
  have ht := abs_sub ((δ*x+v)*(ratio δ x y v w-y/x)) (v*(1-y/x))
  rw [← he,abs_mul,abs_mul v,abs_of_pos h,abs_of_pos (show 0<δ*x+v by positivity)] at ht
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2000000)).mpr
  apply (div_le_iff₀ h).mpr
  nlinarith only [ht,mul_le_mul_of_nonneg_right hv (abs_nonneg (ratio δ x y v w-y/x)),
    mul_nonneg h.le (abs_nonneg (1-y/x))]

end AV787.Level
end

noncomputable section
namespace AV787.Level
open Finset

variable {n : ℕ} {δ x y ξ ζ : ℝ} {v w : Fin n → ℝ}

def energy (δ x ξ : ℝ) (v : Fin n → ℝ) :=
  n*(Real.log (1/x)+ξ/(δ*x)) + ∑ i, mark δ x (v i)

lemma marks_step (hd : 0<δ) (hx : 0<x) (hy : 0≤y)
    (hv : ∀ i, 0≤v i) (hw : ∀ i, 0≤w i) (j : Fin n) :
    (y/x)*(∑ i, mark δ y (w i)) ≤ (y/x)*(∑ i, mark δ x (v i)) +
      (∑ i, (ratio δ x y (v i) (w i)-1)) + n*(1-y/x)
      - |ratio δ x y (v j) (w j)-y/x|/1000000+(y/x)/500000000000 := by
  let cost (i : Fin n) :=
    (y/x)*mark δ y (w i) - (y/x)*mark δ x (v i) - (ratio δ x y (v i) (w i)-1) - (1-y/x)
  have hs : ∑ i, cost i ≤ cost j := by
    rw [← sum_erase_add _ _ (mem_univ j)]
    apply add_le_of_nonpos_left
    apply sum_nonpos
    intro i _
    rcases hy.eq_or_lt with e|e
    · have hq : 0 ≤ ratio δ x y (v i) (w i) := by
        have := hw i; have := hv i; unfold ratio; positivity
      unfold cost
      rw [← e] at *
      simp only [zero_div,zero_mul]
      linarith
    · have hv' := hv i
      have hw' := hw i
      have hq : 0 < ratio δ x y (v i) (w i) := by unfold ratio; positivity
      have he : (1+w i/(δ*y))/(1+v i/(δ*x)) = ratio δ x y (v i) (w i)/(y/x) := by
        unfold ratio
        have h1 : 0 < δ*x+v i := by positivity
        have h2 : 0 < 1+v i/(δ*x) := by positivity
        field_simp
      have hp : 0 < y/x := by positivity
      have ht := Real.log_le_sub_one_of_pos (div_pos hq hp)
      have ht' := mul_le_mul_of_nonneg_left ht hp.le
      rw [mul_sub, mul_div_cancel₀ _ hp.ne', ← he,
        Real.log_div (by positivity) (by positivity)] at ht'
      unfold cost mark
      linarith only [ht']
  unfold cost at hs
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib, ← mul_sum,← mul_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  linarith only [hs,log_mark hd hx hy (hv j) (hw j)]

lemma base_step (hn : 1≤n) (hx : 0<x) (hy : 0≤y) :
    n*((y/x)*Real.log (1/y)) ≤ n*((y/x)*Real.log (1/x)) + n*(1-y/x)
      - |1-y/x|/1000000+(y/x)/500000000000 := by
  have ht : (y/x)*Real.log (1/y) ≤ (y/x)*Real.log (1/x)+(1-y/x) := by
    rcases hy.eq_or_lt with h|h
    · simp [← h]
    have he := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (show 0 < 1/(y/x) by positivity)) (show 0≤y/x by positivity)
    rw [mul_sub,mul_div_cancel₀ _ (show y/x≠0 by positivity),
      show (1:ℝ)/(y/x)=(1/y)/(1/x) by field_simp,Real.log_div (by positivity) (by positivity)] at he
    linarith only [he]
  have hn' : 0 ≤ (n:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hn)
  linarith only [log_base hx hy, mul_le_mul_of_nonneg_left ht hn']

lemma step (hn : 1≤n) (hd : 0<δ) (hx : 0<x) (hy : 0≤y)
    (hζ : 0≤ζ) (hv : ∀ i, 0≤v i) (hw : ∀ i, 0≤w i)
    (j : Fin n) (hj : δ*x≤v j)
    (hbad : 0 < y → energy δ x ξ v - 1/1000000000000 ≤ energy δ y ζ w) :
    |w j-v j|/v j/2000000 ≤
      (2+ξ/(δ*x)) * n * (1-y/x) + n*((ζ-ξ)/(δ*x)) +
      (∑ i, (ratio δ x y (v i) (w i)-1)) + (y/x)/200000000000 := by
  have h1 : (y/x)*(energy δ x ξ v-1/1000000000000) ≤ (y/x)*energy δ y ζ w := by
    rcases hy.eq_or_lt with h|h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left (hbad h) (by positivity)
  have h2 : (y/x)*(ζ/(δ*y)) ≤ ζ/(δ*x) := by
    rcases hy.eq_or_lt with h|h
    · rw [← h, zero_div,zero_mul]; positivity
    exact le_of_eq (by field_simp)
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) n)
  unfold energy at h1
  rw [sub_div ζ ξ]
  linarith only [h1,h3,marks_step hd hx hy hv hw j,base_step hn hx hy,gain (y:=y) (w:=w j) hd hx hj]

end AV787.Level
end

noncomputable section
namespace AV787.Level
open Finset

variable {ι : Type} [Fintype ι] [Nonempty ι]
omit [Nonempty ι] in
def mean (f : ι → ℝ) : ℝ := (∑ i, f i)/(Fintype.card ι : ℝ)
lemma mean_c (a : ℝ) : mean (fun _ : ι => a) = a := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [mean,sum_const,card_univ,nsmul_eq_mul]
  field_simp
omit [Nonempty ι] in
lemma mean_add (x y : ι → ℝ) : mean (fun i => x i+y i) = mean x+mean y := by
  simp only [mean,sum_add_distrib,add_div]
omit [Nonempty ι] in
lemma mean_sub (x y : ι → ℝ) : mean (fun i => x i-y i) = mean x-mean y := by
  simp only [mean,sum_sub_distrib,sub_div]
omit [Nonempty ι] in
lemma mean_mul (a : ℝ) (x : ι → ℝ) : mean (fun i => a*x i) = a*mean x := by
  simp only [mean,← mul_sum,mul_div_assoc]
omit [Nonempty ι] in
lemma mean_div (x : ι → ℝ) (a : ℝ) : mean (fun i => x i/a) = mean x/a := by
  simp only [mean,div_eq_mul_inv,← sum_mul]
  exact mul_right_comm _ _ _
omit [Nonempty ι] in
lemma mean_sum {n : ℕ} (x : ι → Fin n → ℝ) :
    mean (fun l => ∑ i, x l i) = ∑ i, mean (fun l => x l i) := by
  unfold mean
  rw [sum_comm]
  simp only [div_eq_mul_inv,← sum_mul]
omit [Nonempty ι] in
lemma mean_le {x y : ι → ℝ} (h : ∀ i, x i ≤ y i) : mean x ≤ mean y := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

variable {δ x ε K ξ v : ℝ} {y w : ι → ℝ}

lemma mean_ratio (hd : 0<δ) (hu : δ≤1) (hx : 0<x) (hv : 0≤v) (he : 0≤ε)
    (hy : |mean y - x| ≤ 10*ε) (hw : |mean w - v| ≤ 10*ε) :
    mean (fun i => ratio δ x (y i) v (w i) - 1) ≤ 2*(10*ε/(δ*x)) := by
  unfold ratio
  rw [mean_sub,mean_c,mean_div,mean_add,mean_mul]
  have he' : 0 ≤ 10*ε/(δ*x) := by positivity
  have hs : 10*ε/(δ*x) * (δ*x)=10*ε := div_mul_cancel₀ _ (by positivity)
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  linarith only [hs, mul_le_mul_of_nonneg_left (abs_le.mp hy).2 hd.le,
    (abs_le.mp hw).2,mul_le_mul_of_nonneg_right hu he,mul_nonneg he' hv]

lemma compact_budget {N T R p a : ℝ}
    (hK : 100000000000000 ≤ K) (hn : N≤K) (hn' : 0≤N)
    (hr : 0≤R) (hsmall : K^3*R≤1)
    (ht : 0≤T) (ht' : T≤K)
    (hp : 1-p≤R) (hp' : p≤1+R) (ha : a≤R) :
    (2+T)*N*(1-p)+N*a+N*(2*R)+p/200000000000 ≤ 1/20000000000 := by
  have hk : 1≤K := by linarith
  have hk' : 0≤K := by linarith
  have hkr : K^2*R ≤ 1/100000000000000 := by
    have := mul_le_mul_of_nonneg_right hK (mul_nonneg (sq_nonneg K) hr)
    linarith only [this,hsmall]
  have hr1 : R≤1 := by nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ hk (n:=2)) hr]
  have hc : (2+T)*N*(1-p)+N*a+N*(2*R) ≤ 2*K^2*R := by
    calc
      _ ≤ (2+T)*N*R+N*R+N*(2*R) := by
        exact add_le_add_left (add_le_add
          (mul_le_mul_of_nonneg_left hp (by positivity)) (mul_le_mul_of_nonneg_left ha hn')) _
      _ = (5+T)*N*R := by ring
      _ ≤ (2*K)*K*R := mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith) hn hn' (by positivity)) hr
      _ = _ := by ring
  linarith only [hc,hkr,hr1,hp']

lemma small_oscillation {n : ℕ} {v : Fin n → ℝ} {w : ι → Fin n → ℝ} {ζ : ι → ℝ}
    (hK : 100000000000000 ≤ K) (hn : 1≤n) (hn' : (n:ℝ)≤K)
    (hd : 0<δ) (hu : δ≤1) (hx : 0<x) (he : 0≤ε)
    (hsmall : K^3*(10*ε/(δ*x))≤1)
    (hξ : 0≤ξ) (hcost : ξ≤K*δ*x) (hv : ∀ j, 0≤v j)
    (hy : ∀ i, 0≤y i) (hζ : ∀ i, 0≤ζ i) (hw : ∀ i j, 0≤w i j)
    (hm : |mean y - x| ≤ 10*ε) (hm' : |mean ζ - ξ| ≤ 10*ε)
    (hmw : ∀ j, |mean (fun i => w i j) - v j| ≤ 10*ε)
    (j : Fin n) (hj : δ*x ≤ v j)
    (hbad : ∀ i, 0<y i → energy δ x ξ v - 1/1000000000000 ≤ energy δ (y i) (ζ i) (w i)) :
    mean (fun i => |w i j-v j|) ≤ v j / 10000 := by
  let R := 10*ε/(δ*x)
  have hr : 0≤R := by unfold R; positivity
  have ht := mean_le (fun i => step hn hd hx (hy i) (hζ i) hv (hw i) j hj (hbad i))
  rw [mean_div, mean_div, mean_add, mean_add, mean_add, mean_mul, mean_sub, mean_c,
    mean_div, mean_mul, mean_div, mean_sub, mean_c, mean_sum, mean_div, mean_div] at ht
  have hs : (∑ k, mean fun i => ratio δ x (y i) (v k) (w i k)-1) ≤ n*(2*R) := by
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (sum_le_sum (s:=univ) fun k _ => mean_ratio hd hu hx (hv k) he hm (hmw k))
  have hm₁ : 1 - mean y/x ≤ R := by
    rw [← div_self hx.ne', ← sub_div]
    exact div_le_div₀ (by positivity) (by linarith only [(abs_le.mp hm).1])
      (by positivity) (by nlinarith)
  have hm₂ : mean y/x ≤ 1+R := by
    rw [← sub_le_iff_le_add', ← div_self hx.ne', ← sub_div]
    exact div_le_div₀ (by positivity) (abs_le.mp hm).2 (by positivity) (by nlinarith)
  have hm₃ : (mean ζ-ξ)/(δ*x) ≤ R :=
    div_le_div_of_nonneg_right (abs_le.mp hm').2 (by positivity)
  have he₁ := compact_budget hK hn' (by positivity) hr hsmall
    (show 0≤ξ/(δ*x) by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith))
    hm₁ hm₂ hm₃
  have he₂ : mean (fun i => |w i j-v j|)/v j/2000000 ≤ 1/20000000000 :=
    ht.trans ((add_le_add_left (add_le_add_right hs _) _).trans he₁)
  have hp : 0 < v j := lt_of_lt_of_le (by positivity) hj
  have he₃ := (div_le_iff₀ hp).mp ((div_le_iff₀ (by norm_num : (0:ℝ)<2000000)).mp he₂)
  linarith only [he₃]

end AV787.Level
end

noncomputable section
namespace AV787.Level
open Finset

variable {n : ℕ} {δ x ξ K ε : ℝ} {v : Fin n → ℝ}

lemma initial (hd : 0<δ) (hd1 : δ≤1) (hl : 2 ≤ Real.log (1/δ))
    (hx : δ^3 ≤ x) (hξ : ξ ≤ δ*x)
    (hv : ∀ i, 0 ≤ v i) (hv' : ∀ i, v i ≤ x) :
    energy δ x ξ v ≤ 5*n*Real.log (1/δ) := by
  have hx0 : 0<x := lt_of_lt_of_le (by positivity) hx
  have ht : Real.log (1/x) ≤ 3*Real.log (1/δ) := by
    have he : 1/x ≤ (1/δ)^3 := by
      rw [div_pow,one_pow]
      exact one_div_le_one_div_of_le (by positivity) hx
    have h := Real.log_le_log (by positivity) he
    rw [Real.log_pow] at h
    norm_num at h ⊢
    exact h
  have hs : ξ/(δ*x) ≤ 1 := (div_le_one (by positivity)).mpr hξ
  have hj : ∀ i, mark δ x (v i) ≤ 1+Real.log (1/δ) := by
    intro i
    have hvi := hv i
    have hy : 1+v i/(δ*x) ≤ 2*(1/δ) := by
      have ha : v i/(δ*x) ≤ 1/δ := by
        apply (div_le_iff₀ (by positivity)).mpr
        rw [← mul_assoc,one_div,inv_mul_cancel₀ hd.ne',one_mul]
        exact hv' i
      linarith only [ha,(one_le_div hd).mpr hd1]
    have hc := Real.log_le_log (by positivity) hy
    rw [Real.log_mul (by norm_num) (by positivity)] at hc
    unfold mark
    linarith only [hc,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hj' := sum_le_sum (s:=univ) fun i _ => hj i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hj'
  unfold energy
  linarith only [hj',mul_le_mul_of_nonneg_left (add_le_add ht hs) (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) n)]

lemma barriers (hn : 1≤n) (hd : 0<δ) (hx : 0<x) (hx' : x≤1)
    (hξ : 0≤ξ) (hv : ∀ i, 0≤v i) :
    0 ≤ energy δ x ξ v ∧ n*Real.log (1/x) ≤ energy δ x ξ v ∧
    n*(ξ/(δ*x)) ≤ energy δ x ξ v := by
  have h1 := Real.log_nonneg ((one_le_div hx).mpr hx')
  have h2 : 0 ≤ ξ/(δ*x) := by positivity
  have h3 : 0 ≤ ∑ i, mark δ x (v i) := by
    apply sum_nonneg
    intro i _
    have := hv i
    exact Real.log_nonneg (by exact le_add_of_nonneg_right (by positivity))
  have hp' : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold energy
  rw [mul_add]
  have h4 := mul_nonneg hp'.le h1
  have h5 := mul_nonneg hp'.le h2
  exact ⟨by linarith,by linarith,by linarith⟩

lemma maintain (hn : 1≤n) (hd : 0<δ) (hx : 0<x) (hx' : x≤1)
    (hξ : 0≤ξ) (hv : ∀ i, 0≤v i)
    (hlog : 5*Real.log (1/δ) ≤ K) (hu : energy δ x ξ v ≤ 5*n*Real.log (1/δ)) :
    δ^5 ≤ x ∧ ξ ≤ K*δ*x := by
  obtain ⟨_,h₁,h₂⟩ := barriers hn hd hx hx' hξ hv
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have ha : Real.log (1/x) ≤ 5*Real.log (1/δ) := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [h₁,hu]
  have hb : ξ/(δ*x) ≤ 5*Real.log (1/δ) := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [h₂,hu]
  constructor
  · rw [one_div,one_div,Real.log_inv,Real.log_inv] at ha
    apply (Real.log_le_log_iff (by positivity) hx).mp
    rw [Real.log_pow]
    norm_num
    linarith only [ha]
  · rw [mul_assoc]
    exact (div_le_iff₀ (by positivity)).mp (hb.trans hlog)

lemma tiny_error {r : ℕ} (hK : 10≤K) (hr : 10≤r)
    (hd : 1/K^r ≤ δ) (hx : δ^5 ≤ x) :
    K^3*(10*(1/K^(r^2))/(δ*x))≤1 := by
  have hp : 0<K := by linarith
  have hd' : 0<δ := lt_of_lt_of_le (by positivity) hd
  have hx' : 0<x := lt_of_lt_of_le (by positivity) hx
  have he : (1/K^r)^6 ≤ δ*x := calc
    _ ≤ δ^6 := pow_le_pow_left₀ (by positivity) hd _
    _ = δ*δ^5 := pow_succ' _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hx hd'.le
  rw [← mul_div_assoc,div_le_one (by positivity)]
  refine le_trans ?_ he
  rw [div_pow,one_pow,← pow_mul,← mul_div_assoc,← mul_div_assoc]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  simp only [one_mul,mul_one]
  calc
    _ ≤ (K^3*K)*K^(r*6) := by gcongr
    _ = K^(4+r*6) := by rw [pow_add,show K^3*K=K^4 from (pow_succ _ _).symm]
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by nlinarith)

end AV787.Level
end

noncomputable section
namespace AV787.Level
open Finset

lemma cube_le {r : ℕ} (hr : 10 ≤ r) : (r:ℝ)^3 ≤ (2:ℝ)^r := by
  induction r,hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    have h : (10:ℝ) ≤ r := by exact_mod_cast hr
    have h₁ : (r:ℝ)+1 ≤ 11/10*r := by linarith
    have h₂ := pow_le_pow_left₀ (by positivity) h₁ 3
    rw [pow_succ (2:ℝ),Nat.cast_succ]
    nlinarith only [ih,h₂,show 0≤(r:ℝ)^3 by positivity]

structure Budget (r n : ℕ) (K ε δ : ℝ) : Prop where
  large : 100000000000000 ≤ K
  size : (n:ℝ) ≤ K
  dp : 0<δ
  du : δ≤1
  ep : 0≤ε
  el : 2 ≤ Real.log (1/δ)
  cl : 5*Real.log (1/δ) ≤ K
  fuel : 5*n*Real.log (1/δ) < (r:ℝ)^4/1000000000000
  tiny : ∀ x : ℝ, δ^5≤x → K^3*(10*ε/(δ*x)) ≤ 1

lemma budget {r n : ℕ} {δ : ℝ} (hr : 100000000000000 ≤ r) (hn : n ≤ 2*r)
    (hd : 1/((2:ℝ)^r)^r ≤ δ) (hu : δ ≤ 1/(2:ℝ)^r) :
    Budget r n ((2:ℝ)^r) (1/((2:ℝ)^r)^(r^2)) δ := by
  let K := (2:ℝ)^r
  have hr' : (100000000000000 : ℝ) ≤ r := by exact_mod_cast hr
  have h₁ : 2*(r:ℝ)^2 ≤ (r:ℝ)^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right
      (show (2:ℝ)≤r by linarith) (sq_nonneg (r:ℝ))]
  have h₂ : (r:ℝ)^3 ≤ K := cube_le (by omega)
  have h₃ : (2:ℝ)*r ≤ K := by nlinarith
  have hk : 100000000000000 ≤ K := by linarith
  have hk' : 0<K := by linarith
  have hn' : (n:ℝ) ≤ 2*r := by exact_mod_cast hn
  have hdp : 0<δ := lt_of_lt_of_le (by positivity) hd
  have hl : Real.log (1/δ) ≤ (r:ℝ)^2 := by
    have hs : 1/δ ≤ K^r := (div_le_iff₀ hdp).mpr (by
      rw [mul_comm];exact (div_le_iff₀ (by positivity)).mp hd)
    have h := Real.log_le_log (by positivity) hs
    rw [Real.log_pow,show K=(2:ℝ)^r from rfl,Real.log_pow] at h
    have ha : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [h,mul_le_mul_of_nonneg_left ha (sq_nonneg (r:ℝ))]
  have hu' : (2:ℝ)^4 ≤ 1/δ := by
    have hw : K ≤ 1/δ := (le_div_iff₀ hdp).mpr (by
      rw [mul_comm]; exact (le_div_iff₀ hk').mp hu)
    exact le_trans (by linarith : (2:ℝ)^4≤K) hw
  refine ⟨hk,hn'.trans h₃,hdp,hu.trans ((div_le_one hk').mpr (by linarith)),by positivity,?_,?_,?_,
    fun x hx => tiny_error (show 10≤K by linarith) (by omega : 10≤r) hd hx⟩
  · have hc := Real.log_le_log (by norm_num) hu'
    have hv := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ)⁻¹)
    rw [Real.log_inv] at hv
    rw [Real.log_pow] at hc
    norm_num at hc
    simp only [one_div,Real.log_inv]
    linarith only [hv,hc]
  · have hh := mul_le_mul_of_nonneg_right (show (5:ℝ)≤r by linarith) (sq_nonneg (r:ℝ))
    change _ ≤ K
    linarith only [hh,h₂,hl]
  · have ha := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) n)
    have hb := mul_le_mul_of_nonneg_right hn' (sq_nonneg (r:ℝ))
    have hc := mul_lt_mul_of_pos_right (show (10000000000000:ℝ)<r by linarith)
      (show 0<(r:ℝ)^3 by positivity)
    linarith only [ha,hb,hc]

end AV787.Level
end

noncomputable section
namespace AV787.Level
open Finset

variable {m n r : ℕ} {K ε δ : ℝ}
lemma den_nonneg (P H : Finset (ZMod m)) : 0 ≤ den P H := by unfold den; positivity
lemma den_below_one (P H : Finset (ZMod m)) : den P H ≤ 1 := by
  unfold den
  by_cases h : P.card=0
  · simp [h]
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast card_le_card (show P ∩ H ⊆ P from inter_subset_left))
lemma den_sub (P : Finset (ZMod m)) {A H : Finset (ZMod m)} (h : A ⊆ H) :
    den P A ≤ den P H := by
  unfold den
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (show P ∩ A ⊆ P ∩ H from inter_subset_inter_left h)) (by positivity)

def cost (δ : ℝ) (H E : Finset (ZMod m)) (A : Fin n → Finset (ZMod m)) (P : Finset (ZMod m)) :=
  energy δ (den P H) (den P E) (fun j => den P (A j))

theorem descending (B : Budget r n K ε δ) (hn : 1≤n)
    (reg : Finset (ZMod m) → ℝ → Prop)
    {P H E : Finset (ZMod m)} {l : ℝ}
    (hp : reg P l) (hx : δ^3 ≤ den P H) (hξ : den P E ≤ δ*den P H)
    (A : Fin n → Finset (ZMod m)) (hA : ∀ j, A j ⊆ H) :
    ∃ Q l', reg Q l' ∧ l' ≤ l + (r:ℝ)^16 ∧ δ^5 ≤ den Q H ∧
      den Q E ≤ K * δ * den Q H ∧
      ∀ j, δ * den Q H ≤ den Q (A j) → Stable r ε reg Q l' (A j) := by
  by_contra hgoal
  have hd := B.dp
  let F := cost δ H E A
  have run (t : ℕ) (ht : t ≤ r^4) :
      ∃ Q l', reg Q l' ∧ l' ≤ l + (t:ℝ)*(r:ℝ)^12 ∧ 0 < den Q H ∧
        F Q ≤ 5*n*Real.log (1/δ) - (t:ℝ)/1000000000000 := by
    induction t with
    | zero =>
      refine ⟨P,l,hp,by simp,lt_of_lt_of_le (by positivity) hx,?_⟩
      simp only [Nat.cast_zero,zero_div,sub_zero]
      exact initial hd B.du B.el hx hξ (fun j => den_nonneg P (A j)) (fun j => den_sub P (hA j))
    | succ t ih =>
      obtain ⟨Q,z,hQ,hz,hpos,hf⟩ := ih (by omega)
      have ub : F Q ≤ 5*n*Real.log (1/δ) :=
        hf.trans (sub_le_self _ (by positivity))
      obtain ⟨hdq,heq⟩ := maintain hn hd hpos (den_below_one Q H)
        (den_nonneg Q E) (fun j => den_nonneg Q (A j)) B.cl ub
      have hl : z ≤ l + (r:ℝ)^16 := by
        have h₁ : (t:ℝ) ≤ (r:ℝ)^4 := by exact_mod_cast (show t ≤ r^4 by omega)
        apply hz.trans
        rw [show (r:ℝ)^16=(r:ℝ)^4*(r:ℝ)^12 from pow_add _ 4 12]
        exact add_le_add_right (mul_le_mul_of_nonneg_right h₁ (by positivity)) _
      by_contra hnxt
      refine hgoal ⟨Q,z,hQ,hl,hdq,heq,?_⟩
      intro j hj ι fI nI R hR hmean
      refine small_oscillation (v:=fun i => den Q (A i)) (w:=fun t i => den (R t) (A i))
        (x:=den Q H) (y:=fun t => den (R t) H) (ξ:=den Q E) (ζ:=fun t => den (R t) E)
        B.large hn B.size hd B.du hpos B.ep (B.tiny _ hdq)
        (den_nonneg Q E) heq (fun i => den_nonneg Q (A i)) (fun t => den_nonneg (R t) H)
        (fun t => den_nonneg (R t) E) (fun t i => den_nonneg (R t) (A i))
        (hmean H) (hmean E) (fun i => hmean (A i)) j hj ?_
      intro i hi
      obtain ⟨z',hR',hz'⟩ := hR i
      change F Q - 1/1000000000000 ≤ F (R i)
      apply le_of_not_gt
      intro h
      refine hnxt ⟨R i,z',hR',?_,hi,?_⟩
      · rw [Nat.cast_succ]
        linarith only [hz,hz']
      · rw [Nat.cast_succ]
        linarith only [hf,h]
  obtain ⟨Q,z,_,_,hpos,hf⟩ := run (r^4) le_rfl
  have h0 : 0≤F Q := (barriers hn hd hpos (den_below_one Q H)
    (den_nonneg Q E) (fun i => den_nonneg Q (A i))).1
  rw [Nat.cast_pow] at hf
  linarith only [h0,hf,B.fuel]

end AV787.Level

namespace AV787
theorem stabilizer : CanStabilize := by
  refine Filter.eventually_atTop.2 ⟨100000000000000,?_⟩
  intro r hr m _ reg _ _ K ε P l H E δ n hp _ hd hu hx hξ hn hn' A hA
  exact Level.descending (Level.budget hr hn' hd hu) hn reg hp hx hξ A hA
end AV787
end

noncomputable section
namespace AV787.Scale

lemma log_two : Real.log 2 ≤ 1 := by
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma exp_one : Real.exp 1 ≤ 4 := by
  have hv := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ)⁻¹)
  rw [Real.log_inv] at hv
  have h : 1 ≤ Real.log 4 := by
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num
    linarith
  simpa only [Real.exp_log (show (0:ℝ)<4 by norm_num)] using Real.exp_le_exp.mpr h

lemma clog {r : ℕ} {b c : ℝ} (hr : 1 ≤ (r:ℝ))
    (hb : 0<b) (hc : 0<c) (hs : b ≤ 2*((2:ℝ)^r)^(220*r)*c) :
    ⌈1 + Real.log (min 1 (c / b))⁻¹⌉₊ ≤ 223 * r^2 := by
  have hv : (min 1 (c/b))⁻¹ ≤ 2*((2:ℝ)^r)^(220*r) := by
    have hp : 0 < min 1 (c/b) := lt_min one_pos (by positivity)
    apply (inv_le_iff_one_le_mul₀ hp).mpr
    rcases le_total 1 (c/b) with h | h
    · rw [min_eq_left h,mul_one]
      have hu := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=r)
      linarith only [one_le_pow₀ hu (n:=220*r)]
    · rw [min_eq_right h, ← mul_div_assoc, le_div_iff₀ hb, one_mul]
      exact hs
  have hp : 0 < min 1 (c/b) := lt_min one_pos (by positivity)
  have hl := Real.log_le_log (inv_pos.mpr hp) hv
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow] at hl
  apply Nat.ceil_le.mpr
  push_cast at hl ⊢
  linarith only [hl,log_two,mul_le_mul_of_nonneg_left log_two (sq_nonneg (r:ℝ)),
    one_le_pow₀ hr (n:=2)]

lemma smp {r : ℕ} {b c : ℝ} (hr : 1 ≤ (r:ℝ))
    (hb : 0<b) (hc : 0<c) (hs : b ≤ 2*((2:ℝ)^r)^(220*r)*c) :
    (Smp b c r : ℝ) ≤ 300000000000000 * (r:ℝ)^6 := by
  have hp : 0 < (r:ℝ) := by linarith
  let t := ⌈1 + Real.log (min 1 (c/b))⁻¹⌉₊
  have ht : (t:ℝ) ≤ 223*(r:ℝ)^2 := by exact_mod_cast clog hr hb hc hs
  have he := pow_le_pow_left₀ (Real.exp_pos 1).le exp_one 2
  have hf : 64*(t:ℝ) / ((1/16 / (1000*(r:ℝ)^2) / Real.exp 1) / 2)^2 ≤
      300000000000000 * (r:ℝ)^6 := by
    rw [show 64*(t:ℝ) / ((1/16 / (1000*(r:ℝ)^2) / Real.exp 1) / 2)^2 =
      64 * (t:ℝ) * (32000^2 * (r:ℝ)^4) * Real.exp 1 ^ 2 by field_simp; ring]
    calc
      _ ≤ 64 * (223*(r:ℝ)^2) * (32000^2 * (r:ℝ)^4) * (4:ℝ)^2 := by
        gcongr
      _ ≤ _ := by linarith only [show 0 ≤ (r:ℝ)^6 by positivity]
  have hu : Smp b c r ≤ 300000000000000 * r^6 := by
    apply Nat.ceil_le.mpr
    push_cast
    exact hf
  exact_mod_cast hu

lemma dim {r : ℕ} {b c : ℝ} (hr : 1000000000000000000 ≤ (r:ℝ))
    (hb : 0<b) (hc : 0<c) (hs : b ≤ 2*((2:ℝ)^r)^(220*r)*c) :
    (Dim b c r : ℝ) ≤ (r:ℝ)^9 := by
  have hr' : 1 ≤ (r:ℝ) := by linarith
  have hr9 := mul_le_mul_of_nonneg_right hr (show 0≤(r:ℝ)^8 by positivity)
  have hz : Real.log (((2:ℝ)^r)^(250*r)) ≤ 250*(r:ℝ)^2 := by
    rw [Real.log_pow,Real.log_pow]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left log_two (sq_nonneg (r:ℝ))]
  have hw := mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) (Smp b c r))
  have hs' := mul_le_mul_of_nonneg_right (smp hr' hb hc hs) (show 0≤250*(r:ℝ)^2 by positivity)
  have h : 8 * (1 + Real.log 4 + Smp b c r * Real.log (((2 : ℝ)^r)^(250*r))) ≤
      700000000000000000 * (r:ℝ)^8 := by
    linarith only [hw,hs',Real.log_le_sub_one_of_pos (show 0<(4:ℝ) by norm_num),
      one_le_pow₀ hr' (n:=8)]
  have ht : Dim b c r ≤ 700000000000000000 * r^8 + 1 := by
    apply Nat.add_le_add_right
    apply Nat.ceil_le.mpr
    push_cast
    exact h
  have ht' : (Dim b c r : ℝ) ≤ 700000000000000000 * (r:ℝ)^8 + 1 := by exact_mod_cast ht
  linarith only [ht',hr9,one_le_pow₀ hr' (n:=8)]

end AV787.Scale
end

noncomputable section
namespace AV787

private lemma scale_tail {a b : ℝ} (hb : 0<b) (hu : 48*a≤b) :
    (6*a)/b ≤ 1/8 := (div_le_iff₀ hb).mpr (by linarith only [hu])

set_option maxRecDepth 4096 in
private lemma scale_error {z b c : ℝ} (hz : 2 ≤ z) (hc : 0<c)
    (hs : b ≤ 2*z^220*c) :
    (1/z^300 + 2 * (1/z^1000)) * Real.sqrt (b/c) ≤ 1/8 := by
  have hz' : 1≤z := by linarith
  have hz0 : 0<z := by linarith
  have hq : Real.sqrt (b/c) ≤ 2*z^220 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ((div_le_iff₀ hc).mpr hs).trans ?_⟩
    exact le_self_pow₀ (by linarith only [one_le_pow₀ hz' (n:=220)]) (by decide)
  have hm : ∀ i j : ℕ, i ≤ j → 1/z^j ≤ 1/z^i :=
    fun i _ hij => one_div_le_one_div_of_le (pow_pos hz0 i) (pow_le_pow_right₀ hz' hij)
  have ha := hm 300 1000 (by decide)
  have hu : (48:ℝ)*z^220 ≤ z^300 := by
    rw [show (300:ℕ)=80+220 by decide,pow_add]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hh := pow_le_pow_left₀ (by norm_num) hz 6
    exact le_trans (by linarith only [hh] : (48:ℝ) ≤ z^6) (pow_le_pow_right₀ hz' (by decide))
  calc
    _ ≤ (1/z^300 + 2 * (1/z^300)) * (2*z^220) := mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha (by norm_num))) hq (Real.sqrt_nonneg _) (by positivity)
    _ = (6*z^220)/z^300 := by ring
    _ ≤ _ := scale_tail (pow_pos hz0 300) hu

theorem scales : HasScales := by
  refine Filter.eventually_atTop.mpr ⟨1000000000000000000, fun r hr => ?_⟩
  dsimp only
  intro b c hb hc hs
  refine ⟨Scale.dim (by exact_mod_cast hr) hb hc hs, ?_⟩
  have hr' : 1≤r^2 := one_le_pow₀ (by omega : 1≤r)
  have hz : 2 ≤ (2:ℝ)^(r^2) := by
    simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) hr'
  rw [← pow_mul,show r*(220*r) = r^2*220 by ring,pow_mul] at hs
  rw [← pow_mul,show r*(300*r) = r^2*300 by ring,pow_mul,
    one_div (2:ℝ),inv_pow,show 1000*r^2=r^2*1000 by ring,pow_mul,← one_div]
  exact scale_error hz hc hs

end AV787
end

noncomputable section
namespace AV787
open Erdos787Beker Finset
open scoped Pointwise NNReal
variable {m : ℕ} [NeZero m]

theorem Ball.initial : Ball (univ : Finset (ZMod m)) 1 := by
  let B : BohrSet (ZMod m) := ⟨∅,fun _ => 1⟩
  have hall (s : ℝ≥0) : (B.dilate s).carrier = univ := by
    ext x
    simp [B]
  have hB : B.carrier = univ := by simpa using hall 1
  refine ⟨B,1,hB.symm,?_,by simp [B,BohrSet.rank],by norm_num,le_rfl,by simp,fun _ => rfl⟩
  intro τ _
  simp only [hB,hall]
  constructor
  · exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))
  · exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))

theorem Ball.level {D : Finset (ZMod m)} {l} (h : Ball D l) : 0 ≤ l := by
  obtain ⟨B,ρ,_,hf⟩ := h
  exact le_trans (Nat.cast_nonneg B.rank) hf.2.1

theorem Ball.nonempty {D : Finset (ZMod m)} {l} (h : Ball D l) : D.Nonempty := by
  obtain ⟨B,ρ,rfl,_⟩ := h
  exact B.carrier_nonempty

theorem Ball.symmetric {D : Finset (ZMod m)} {l} (h : Ball D l) :
    ∀ x ∈ D, -x ∈ D := by
  obtain ⟨B,ρ,rfl,_⟩ := h
  exact fun _ hx => BohrSet.neg_mem_iff.mpr hx

theorem Ball.double (ho : Odd m) {D : Finset (ZMod m)} {l} (h : Ball D l) :
    Ball (D.image fun x => x+x) l := by
  obtain ⟨B,ρ,rfl,hreg,hr,hρ,hρ1,hl,hw⟩ := h
  let e := BohrSet.doublingEquiv m ho
  refine ⟨B.map e,ρ,?_,B.regular_map e hreg,by simpa using hr,hρ,hρ1,hl,?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (B.map_mem_carrier e y).mpr hy
    · intro hx
      obtain ⟨y,rfl⟩ := e.surjective x
      exact mem_image.mpr ⟨y,(B.map_mem_carrier e y).mp hx,rfl⟩
  · intro γ
    rw [BohrSet.map_width,hw]

lemma av_uniform (S : Finset (ZMod m)) (f : ZMod m → ℝ) :
    av S f = ∑ x, uniformMass S x * f x := by
  simp only [uniformMass,ite_mul,zero_mul,sum_ite_mem,univ_inter,← mul_sum,av,div_eq_mul_inv]
  ring

lemma av_translate (S : Finset (ZMod m)) (f : ZMod m → ℝ) (v : ZMod m) :
    av S (fun x => f (x+v)) = ∑ x, uniformMass S (x-v) * f x := by
  rw [av_uniform]
  apply Fintype.sum_equiv (Equiv.addRight v)
  intro x
  simp

lemma smallShift_dilate {B : BohrSet (ZMod m)} (hB : B.Regular) {τ : ℝ≥0}
    (ht : τ ≤ 1 / (100 * (max B.rank 1 : ℕ) : ℝ≥0)) {ε : ℝ}
    (he : 200 * ((max B.rank 1 : ℕ) : ℝ) * τ ≤ ε/10) :
    smallShift ε B.carrier (B.dilate τ).carrier := by
  have ht1 : τ ≤ 1 := ht.trans ((div_le_one (by positivity)).mpr
    (by exact_mod_cast (show 1 ≤ 100 * max B.rank 1 by omega)))
  refine ⟨by simpa using (BohrSet.carrier_mono (B:=B) ht1), ?_⟩
  intro v hv f hf hu
  rw [av_translate,av_uniform,← sum_sub_distrib]
  simp_rw [← sub_mul]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    ((BohrSet.regular_translate_variation hB ht hv).trans he))
  exact sum_le_sum fun x _ => by
    rw [abs_mul,abs_of_nonneg (hf x)]
    exact mul_le_of_le_one_right (abs_nonneg _) (hu x)

lemma widen_dilate {B : BohrSet (ZMod m)} (hB : B.Regular) {τ : ℝ≥0}
    (ht : τ ≤ 1 / (100 * (max B.rank 1 : ℕ) : ℝ≥0)) :
    ((B.carrier+(B.dilate τ).carrier).card : ℝ) ≤ 2 * B.carrier.card := by
  refine le_trans ?_ (B.card_widen_le_two hB ht)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro u hu
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hu
  exact BohrSet.add_mem_dilate (s:=1) (by simpa using hx) hy

end AV787
end

noncomputable section
namespace AV787
open Erdos787Beker Finset
open scoped Pointwise NNReal
variable {m : ℕ} [NeZero m]

theorem Ball.large {r : ℕ} (hr : 10 ≤ (r:ℝ))
    (hm : (r:ℝ)^100 ≤ Real.log (m:ℝ)) {D : Finset (ZMod m)} {l}
    (h : Ball D l) (hl : l ≤ (r:ℝ)^20) :
    1 / (1 / ((2:ℝ)^r)^(r^2)) ≤ (D.card : ℝ) := by
  obtain ⟨B,ρ,rfl,_,hd,hρ,hρ1,hw,hw'⟩ := h
  have hcard := B.size_lower_bound ρ hρ hρ1 (fun γ _ => (hw' γ).symm.le)
  rw [ZMod.card] at hcard
  have hρr : 0 < (ρ:ℝ) := by exact_mod_cast hρ
  have hm' : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  simp only [one_div, inv_inv]
  refine le_trans ?_ hcard
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_pow,Real.log_mul (by positivity) hm'.ne',
    Real.log_pow,Real.log_div hρr.ne' (by norm_num)]
  push_cast
  have hr' : 1 ≤ (r:ℝ) := by linarith
  have hk : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show 0<(2:ℝ) by norm_num)]
  have h6 : Real.log 6 ≤ 5 := by
    linarith only [Real.log_le_sub_one_of_pos (show 0<(6:ℝ) by norm_num)]
  have hv : Real.log 6 - Real.log (ρ:ℝ) ≤ 6*(r:ℝ)^20 := by
    linarith only [hw,hl,h6,one_le_pow₀ hr' (n:=20)]
  have hv' : (B.rank:ℝ) * (Real.log 6 - Real.log (ρ:ℝ)) ≤ 6*(r:ℝ)^40 := by
    calc
      _ ≤ (B.rank:ℝ) * (6*(r:ℝ)^20) := mul_le_mul_of_nonneg_left hv (by positivity)
      _ ≤ (r:ℝ)^20 * (6*(r:ℝ)^20) := mul_le_mul_of_nonneg_right (hd.trans hl) (by positivity)
      _ = _ := by ring
  have h3 := mul_le_mul_of_nonneg_left hk (show 0 ≤ (r:ℝ)^3 by positivity)
  have h340 := pow_le_pow_right₀ hr' (by decide : (3:ℕ) ≤ 40)
  have h401 := mul_le_mul_of_nonneg_right hr (show 0≤(r:ℝ)^40 by positivity)
  have h4100 := pow_le_pow_right₀ hr' (by decide : (41:ℕ) ≤ 100)
  linarith only [hv',hm,h3,h340,h401,h4100,show 0≤(r:ℝ)^40 by positivity]

end AV787
end

noncomputable section
namespace AV787
open Erdos787Beker Finset
open scoped Pointwise NNReal

lemma shrink_scale {r d : ℕ} (hr : 10000 ≤ (r:ℝ)) (hd : 1 ≤ d)
    (hl : (d:ℝ) ≤ (r:ℝ)^20) :
    ∃ τ : ℝ≥0, 0 < τ ∧ τ ≤ 1 / (100 * (d : ℝ≥0)) ∧
      200 * (d:ℝ) * τ ≤ (1 / ((2:ℝ)^r)^(r^2))/10 ∧
      -Real.log (τ:ℝ) + 1 ≤ (r:ℝ)^4 := by
  let K := ((2:ℝ)^r)^(r^2)
  have hk : 1 ≤ K := one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ)≤2))
  have hkp : 0 < K := one_pos.trans_le hk
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hdp : 0 < (d:ℝ) := one_pos.trans_le hd'
  let τ : ℝ≥0 := ⟨1/(2000*(d:ℝ)*K),by positivity⟩
  have he : (τ:ℝ) = 1/(2000*(d:ℝ)*K) := rfl
  have hp : 0 < (τ:ℝ) := by rw [he]; positivity
  refine ⟨τ,by exact_mod_cast hp,?_,?_,?_⟩
  · have ht : (τ:ℝ) ≤ 1/(100*(d:ℝ)) := by
      rw [he]
      apply one_div_le_one_div_of_le (by positivity)
      linarith only [hd',mul_le_mul_of_nonneg_left hk hdp.le]
    exact_mod_cast ht
  · rw [he]
    change _ ≤ (1/K)/10
    exact le_of_eq (by field_simp; ring)
  · have hr' : 1 ≤ (r:ℝ) := by linarith
    have hrp : 0 < (r:ℝ) := one_pos.trans_le hr'
    have hk' : Real.log K ≤ (r:ℝ)^3 := by
      have ht : Real.log 2 ≤ 1 := by
        linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
      unfold K
      rw [Real.log_pow, Real.log_pow]
      push_cast
      linarith only [mul_le_mul_of_nonneg_right ht (show 0≤(r:ℝ)^3 by positivity)]
    have hlog := Real.log_le_log hdp hl
    rw [Real.log_pow] at hlog
    norm_num at hlog
    have h3 : (r:ℝ) ≤ (r:ℝ)^3 := le_self_pow₀ hr' (by decide)
    rw [he,one_div,Real.log_inv,neg_neg,Real.log_mul (by positivity) hkp.ne',
      Real.log_mul (by norm_num) hdp.ne']
    linarith only [hr,h3,hk',hlog,Real.log_le_sub_one_of_pos hrp,
      Real.log_le_sub_one_of_pos (by norm_num : 0<(2000:ℝ)),
      mul_le_mul_of_nonneg_right hr (show 0≤(r:ℝ)^3 by positivity)]

lemma fine_scale {r d : ℕ} (hr : 10000 ≤ (r:ℝ)) (hd : 1 ≤ d)
    (hl : (d:ℝ) ≤ (r:ℝ)^20) :
    ∃ τ : ℝ≥0, ∀ s : ℝ≥0, 1 / 2 ≤ s → s ≤ 1 →
      0 < s*τ ∧ s*τ ≤ 1 / (100 * (d : ℝ≥0)) ∧ s*τ ≤ 1 ∧
      200 * (d:ℝ) * ↑(s*τ) ≤ (1 / ((2:ℝ)^r)^(r^2))/10 ∧
      -Real.log (↑(s*τ) : ℝ) ≤ (r:ℝ)^4 := by
  obtain ⟨τ,hτ,ht,he,hlog⟩ := shrink_scale hr hd hl
  refine ⟨τ,fun s hs hu => ?_⟩
  have hs' : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have hh : s*τ ≤ τ := mul_le_of_le_one_left (by positivity) hu
  have hτ1 : τ ≤ 1 := ht.trans ((div_le_one (by positivity)).mpr
    (by exact_mod_cast (show 1 ≤ 100*d by omega)))
  refine ⟨mul_pos hs' hτ,hh.trans ht,hh.trans hτ1,?_,?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (by positivity)) he
  · have h1 : (1:ℝ)/2 ≤ (s:ℝ) := by exact_mod_cast hs
    have h2 := Real.log_le_log (by norm_num) h1
    rw [one_div,Real.log_inv] at h2
    rw [NNReal.coe_mul,Real.log_mul (by positivity) (by positivity)]
    linarith only [hlog,h2,Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]

end AV787
end

noncomputable section
namespace AV787
open Erdos787Beker Finset
open scoped Pointwise NNReal
variable {m : ℕ} [NeZero m]

lemma Fits.dilate {B : BohrSet (ZMod m)} {ρ : ℝ≥0} {l : ℝ} (h : Fits B ρ l)
    {s : ℝ≥0} (hs : 0<s) (hu : s≤1) {a : ℝ} (hl : -Real.log (s:ℝ) ≤ a)
    (hreg : (B.dilate s).Regular) : Fits (B.dilate s) (s*ρ) (l+a) := by
  obtain ⟨_,hr,hρ,hρ1,hw,hw'⟩ := h
  have hsp : 0 < (s:ℝ) := by exact_mod_cast hs
  have hρp : 0 < (ρ:ℝ) := by exact_mod_cast hρ
  refine ⟨hreg,?_,mul_pos hs hρ,(mul_le_of_le_one_left hρ.le hu).trans hρ1,?_,?_⟩
  · rw [BohrSet.dilate_rank]
    have hsl : Real.log (s:ℝ) ≤ 0 := Real.log_nonpos hsp.le (by exact_mod_cast hu)
    linarith only [hr,hl,hsl]
  · rw [NNReal.coe_mul, Real.log_mul hsp.ne' hρp.ne']
    linarith only [hw,hl]
  · intro γ
    rw [BohrSet.dilate_width,hw']

theorem Ball.shrink {r : ℕ} (hr : 10000 ≤ (r:ℝ))
    {D : Finset (ZMod m)} {l} (h : Ball D l) (hl : l ≤ (r:ℝ)^20) :
    ∃ C l', Ball C l' ∧ l' ≤ l + (r:ℝ)^4 ∧
      smallShift (1 / ((2:ℝ)^r)^(r^2)) D C ∧
      ((D+C).card : ℝ) ≤ 2 * D.card := by
  obtain ⟨B,ρ,rfl,hf⟩ := h
  have hu : ((max B.rank 1 : ℕ) : ℝ) ≤ (r:ℝ)^20 := by
    push_cast
    exact max_le (hf.2.1.trans hl) (one_le_pow₀ (by linarith))
  obtain ⟨τ,ht⟩ := fine_scale hr (le_max_right B.rank 1) hu
  obtain ⟨s,hs,hs1,hreg⟩ := (B.dilate τ).exists_regular_dilate
  rw [BohrSet.dilate_dilate] at hreg
  obtain ⟨hp,ht',hu',he,hlog⟩ := ht s hs hs1
  exact ⟨(B.dilate (s*τ)).carrier,l+(r:ℝ)^4,
    ⟨_,_,rfl,hf.dilate hp hu' hlog hreg⟩,le_rfl,
    smallShift_dilate hf.1 ht' he,widen_dilate hf.1 ht'⟩

theorem balls : CanMakeBalls := by
  refine Filter.eventually_atTop.mpr ⟨10000,fun r hr m _ ho hm => ?_⟩
  have hr' : 10000 ≤ (r:ℝ) := by exact_mod_cast hr
  exact ⟨Ball.initial,Ball.level,Ball.nonempty,Ball.symmetric,
    Ball.large (by linarith only [hr']) hm,Ball.double ho,Ball.shrink hr'⟩

end AV787
end

-- Regions
/-
The region choice argument in Samuel Korsky, §6 of Hexagon Math 2612.09193v1,
https://hexagonmath.org/abs/2612.09193v1. All estimates are stated for the
abstract finite-frame interface. No results about a particular frame are used.
-/


/- The high-degree vertices of (12), following Korsky, Hexagon Math 2612.09193v1 (https://hexagonmath.org/abs/2612.09193v1), §6. -/
namespace AV787.Split
open Finset
noncomputable section

variable {m : ℕ} {A F U : Finset (ZMod m)} {o : ZMod m}

def pt (o y : ZMod m) : ZMod m := o+(y+y)

theorem double_inj (ho : Odd m) : Function.Injective (fun x : ZMod m => x+x) := by
  have h := IsUnit.isUnit_iff_mulLeft_bijective.mp
    ((ZMod.isUnit_iff_coprime 2 m).2 (Nat.coprime_two_left.mpr ho))
  simpa [two_mul] using h.1

theorem pt_inj (ho : Odd m) (o : ZMod m) : Function.Injective (pt o) :=
  fun _ _ h => double_inj ho (add_left_cancel h)

def mates (o : ZMod m) (F U : Finset (ZMod m)) (y : ZMod m) :=
  U.filter fun u => o+y+u ∈ F

def heavy (o : ZMod m) (F U : Finset (ZMod m)) (z : ℝ) :=
  U.filter fun y => z ≤ ((mates o F U y).card:ℝ)

def clean (o : ZMod m) (F S : Finset (ZMod m)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → o+a+b ∉ F

theorem low_cover (o : ZMod m) (F L : Finset (ZMod m)) :
    ∃ S ⊆ L, clean o F S ∧ L ⊆ S.biUnion (fun a => insert a (mates o F L a)) := by
  classical
  let family := L.powerset.filter (clean o F)
  have he : (∅ : Finset (ZMod m)) ∈ family := by simp [family,clean]
  obtain ⟨S,hS,hmax⟩ := exists_max_image family card ⟨_,he⟩
  obtain ⟨hs,hc⟩ := mem_filter.mp hS
  have hs' := mem_powerset.mp hs
  refine ⟨S,hs',hc,?_⟩
  intro y hy
  by_contra hn
  have hnot : y ∉ S := fun h => hn (mem_biUnion.mpr ⟨y,h,mem_insert_self _ _⟩)
  have hn' : ∀ a ∈ S, o+a+y ∉ F := fun a ha h =>
    hn (mem_biUnion.mpr ⟨a,ha,mem_insert_of_mem (mem_filter.mpr ⟨hy,h⟩)⟩)
  have hgood : insert y S ∈ family := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hy hs'),?_⟩
    intro a ha b hb hab
    rcases mem_insert.mp ha with hEq|ha'
    · subst a
      rcases mem_insert.mp hb with rfl|hb'
      · exact (hab rfl).elim
      · rw [add_right_comm]; exact hn' _ hb'
    · rcases mem_insert.mp hb with rfl|hb'
      · exact hn' _ ha'
      · exact hc a ha' b hb' hab
  have hh := hmax _ hgood
  rw [card_insert_of_notMem hnot] at hh
  omega

theorem clean_bound {K : ℝ} (ho : Odd m)
    (hd : DensePairs A F K) (ha : ∀ y ∈ U, pt o y ∈ A)
    (hs : clean o F U) : (U.card:ℝ) ≤ K := by
  by_contra! hn
  have he : (U.image (pt o)).card = U.card := card_image_of_injective U (pt_inj ho _)
  obtain ⟨a,ha',b,hb',hne,w,hw,heq⟩ := hd (U.image (pt o))
    (image_subset_iff.mpr ha) (by rwa [he])
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha'
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb'
  have hf : o+x+y = w := by
    apply double_inj ho
    change _+_ = w+w
    rw [←heq]
    unfold pt
    abel
  exact hs x hx y hy (fun h => hne (congrArg (pt o) h)) (hf.symm ▸ hw)

theorem many_heavy {K s : ℝ} (ho : Odd m)
    (hd : DensePairs A F K) (ha : ∀ y ∈ U, pt o y ∈ A)
    (hK : 0 < K) (hs : K ≤ s/10) (hu : s/2 ≤ U.card) :
    s/4 ≤ ((heavy o F U (s/(10*K))).card:ℝ) := by
  classical
  let z := s/(10*K)
  let H := heavy o F U z
  let L := U.filter (fun y => ¬ z ≤ ((mates o F U y).card:ℝ))
  have hu' : H.card+L.card = U.card := card_filter_add_card_filter_not (s:=U) (fun y => z ≤ ((mates o F U y).card:ℝ))
  have hL : L ⊆ U := filter_subset _ _
  obtain ⟨S,hS,hc,hcover⟩ := low_cover o F L
  have hsc : (S.card:ℝ) ≤ K := clean_bound ho hd (fun y hy => ha y (hL (hS hy))) hc
  have hbound : (L.card:ℝ) ≤ K*(1+z) := by
    have hz : 0 ≤ z := div_nonneg (by linarith) (by positivity)
    calc
      _ ≤ ∑ a ∈ S, ((insert a (mates o F L a)).card:ℝ) := by
        exact_mod_cast (card_le_card hcover).trans card_biUnion_le
      _ ≤ ∑ _a ∈ S, (1+z) := by
        apply sum_le_sum
        intro a h
        have hn : ((mates o F U a).card:ℝ) < z := lt_of_not_ge (mem_filter.mp (hS h)).2
        have hm : mates o F L a ⊆ mates o F U a := filter_subset_filter _ hL
        have hw : ((insert a (mates o F L a)).card:ℝ) ≤ (mates o F U a).card + (1:ℝ) := by
          exact_mod_cast (card_insert_le a (mates o F L a)).trans
            (Nat.add_le_add_right (card_le_card hm) 1)
        linarith
      _ = (S.card:ℝ)*(1+z) := by simp [mul_add]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsc (by positivity)
  have hz' : K*(1+z) = K+s/10 := by unfold z; field_simp
  rw [hz'] at hbound
  have hw : (H.card:ℝ)+(L.card:ℝ)=U.card := by exact_mod_cast hu'
  change _ ≤ (H.card:ℝ)
  linarith

end
end AV787.Split


namespace AV787.Split
open Finset
noncomputable section
variable {m : ℕ}
variable {P Q : Finset (ZMod m)} {f g : (ZMod m) → ℝ} {c : ℝ}

lemma card_p (hp : P.Nonempty) : 0 < (P.card:ℝ) :=
  by exact_mod_cast card_pos.mpr hp

lemma av_mono (h : ∀ y ∈ P, f y ≤ g y) : av P f ≤ av P g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

lemma av_eq (h : ∀ y ∈ P, f y = g y) : av P f = av P g :=
  congrArg (fun z : ℝ => z / P.card) (sum_congr rfl h)

lemma av_const (hP : P.Nonempty) (c : ℝ) : av P (fun _ => c) = c := by
  have h := card_p hP
  unfold av
  rw [sum_const,nsmul_eq_mul]
  field_simp

lemma av_nonneg (h : ∀ x ∈ P, 0 ≤ f x) : 0 ≤ av P f :=
  div_nonneg (sum_nonneg h) (by positivity)

lemma av_upper (hp : P.Nonempty) (h : ∀ x ∈ P, f x ≤ c) : av P f ≤ c :=
  (av_mono (g := fun _ => c) h).trans_eq (av_const hp c)

lemma av_lower (hp : P.Nonempty) (h : ∀ x ∈ P, c ≤ f x) : c ≤ av P f :=
  (av_const hp c).symm.trans_le (av_mono (f := fun _ => c) h)

lemma av_pick_lower (hp : P.Nonempty) (f : (ZMod m) → ℝ) : ∃ x ∈ P, av P f ≤ f x := by
  obtain ⟨x,hx,hm⟩ := exists_max_image P f hp
  exact ⟨x,hx,av_upper hp hm⟩

lemma av_pick_upper (hp : P.Nonempty) (f : (ZMod m) → ℝ) : ∃ x ∈ P, f x ≤ av P f := by
  obtain ⟨x,hx,hm⟩ := exists_min_image P f hp
  exact ⟨x,hx,av_lower hp hm⟩

lemma av_add (P : Finset (ZMod m)) (f g : (ZMod m) → ℝ) :
    av P (fun y => f y + g y) = av P f + av P g := by
  simp only [av,sum_add_distrib,add_div]

lemma av_sub (P : Finset (ZMod m)) (f g : (ZMod m) → ℝ) :
    av P (fun y => f y - g y) = av P f - av P g := by
  simp only [av,sum_sub_distrib,sub_div]

lemma av_mul (P : Finset (ZMod m)) (b : ℝ) (f : (ZMod m) → ℝ) :
    av P (fun y => b * f y) = b * av P f := by
  simp only [av,←mul_sum,mul_div_assoc]

lemma av_div (P : Finset (ZMod m)) (f : (ZMod m) → ℝ) (b : ℝ) :
    av P (fun y => f y / b) = av P f / b := by
  simp only [av,←sum_div,div_div,mul_comm]

lemma av_sum {α : Type} (P : Finset (ZMod m)) (s : Finset α) (f : α → (ZMod m) → ℝ) :
    av P (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, av P (f i) := by
  unfold av
  rw [sum_comm, sum_div]

lemma av_swap (P Q : Finset (ZMod m)) (f : (ZMod m) → (ZMod m) → ℝ) :
    av P (fun x => av Q (f x)) = av Q (fun y => av P (fun x => f x y)) := by
  unfold av
  rw [←sum_div,←sum_div,sum_comm,div_div,div_div,mul_comm]

lemma av_prod (P Q : Finset (ZMod m)) (f : (ZMod m) → (ZMod m) → ℝ) :
    (∑ i : ↥P × ↥Q, f i.1 i.2) / (Fintype.card (↥P × ↥Q):ℝ) =
      av P (fun x => av Q (f x)) := by
  rw [Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,
    Nat.cast_mul]
  have he : (∑ x : ↥P, ∑ y : ↥Q, f x y) =
      ∑ x ∈ P, ∑ y ∈ Q, f x y := by
    simp_rw [sum_coe_sort]
    exact sum_coe_sort P (fun x => ∑ y ∈ Q, f x y)
  rw [he]
  unfold av
  rw [←sum_div,div_div,mul_comm]

lemma av_abs (P : Finset (ZMod m)) (f : (ZMod m) → ℝ) :
    |av P f| ≤ av P (fun y => |f y|) := by
  unfold av
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) P.card)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

lemma av_gap {c' : ℝ} (hp : P.Nonempty) (h : ∀ x ∈ P, |f x - c| ≤ c') :
    |av P f - c| ≤ c' := by
  calc
    _ = |av P (fun x => f x-c)| := by rw [av_sub P f (fun _ => c), av_const hp]
    _ ≤ _ := (av_abs _ _).trans (av_upper hp h)

def ind (A : Finset (ZMod m)) (x : (ZMod m)) : ℝ := if x∈A then 1 else 0

lemma ind_lo (A : Finset (ZMod m)) (x : (ZMod m)) : 0 ≤ ind A x := by unfold ind;split <;> norm_num
lemma ind_hi (A : Finset (ZMod m)) (x : (ZMod m)) : ind A x ≤ 1 := by unfold ind;split <;> norm_num
lemma ind_one {A : Finset (ZMod m)} {x : (ZMod m)} (hx : x ∈ A) : ind A x = 1 := by simp [ind,hx]
lemma ind_zero {A : Finset (ZMod m)} {x : (ZMod m)} (hx : x ∉ A) : ind A x = 0 := by simp [ind,hx]

lemma sum_ind (P A : Finset (ZMod m)) : ∑ x ∈ P, ind A x = ((P ∩ A).card:ℝ) := by
  simp only [ind,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 2

lemma den_av (P A : Finset (ZMod m)) : den P A = av P (ind A) := by rw [den,av,sum_ind]

lemma den_lo (P A : Finset (ZMod m)) : 0 ≤ den P A := by unfold den;positivity
lemma den_hi (P A : Finset (ZMod m)) : den P A ≤ 1 := by
  rcases P.eq_empty_or_nonempty with he|he
  · rw [den,he,card_empty,Nat.cast_zero,div_zero];norm_num
  rw [den_av]
  exact av_upper he (fun x _ => ind_hi _ x)

lemma den_image (P A : Finset (ZMod m)) (p : (ZMod m) → (ZMod m)) (hp : Function.Injective p) :
    den (P.image p) A = av P (fun x => ind A (p x)) := by
  rw [den_av]
  simp only [av,card_image_of_injective _ hp, sum_image hp.injOn]

lemma translated {P Q : Finset (ZMod m)} {ε : ℝ} (hp : smallShift ε P Q)
    {y : (ZMod m)} (hy : y∈Q) (f : (ZMod m) → ℝ) (hl : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ 1) :
    |av P (fun x => f (x + (y+y))) - av P f| ≤ ε/10 + ε/10 := by
  have h := hp.2 y hy f hl hu
  have h' := hp.2 y hy (fun x => f (x+y)) (fun x => hl _) (fun x => hu _)
  simp only [add_assoc] at h'
  exact (abs_sub_le _ _ _).trans (add_le_add h' h)

lemma gap_av (hp : P.Nonempty) (h : ∀ x∈P, |f x - g x| ≤ c) :
    |av P f - av P g| ≤ c := by
  rw [←av_sub]
  exact (av_abs _ _).trans (av_upper hp h)

end
end AV787.Split


namespace AV787.Split
open Finset
noncomputable section

variable {m : ℕ} {ε : ℝ}
variable {P C D W : Finset (ZMod m)}

def zone (o b : ZMod m) (W : Finset (ZMod m)) :=
  W.image fun w => pt o (b+w)

/-- Mean number of potential forbidden partners in the small coordinate set. -/
def grad (C F : Finset (ZMod m)) (o y : ZMod m) : ℝ :=
  av C (fun u => ind F (o+y+u))

def cross (F : Finset (ZMod m)) (o b : ZMod m) (W : Finset (ZMod m)) (y : ZMod m) : ℝ :=
  av W (fun w => ind F (o+b+y+w))

lemma grad_nn (C F : Finset (ZMod m)) (o y : ZMod m) : 0 ≤ grad C F o y :=
  av_nonneg (fun _ _ => ind_lo _ _)

lemma cross_nn (F : Finset (ZMod m)) (o b : ZMod m) (W : Finset (ZMod m)) (y : ZMod m) :
    0 ≤ cross F o b W y := av_nonneg (fun _ _ => ind_lo _ _)

lemma grad_shift (h : smallShift ε C D) (F : Finset (ZMod m)) (o y : ZMod m)
    {w : ZMod m} (hw : w ∈ D) :
    |grad C F o (y+w)-grad C F o y| ≤ ε/10 := by
  have he := h.2 w hw (fun t => ind F (o+y+t))
    (fun _ => ind_lo _ _) (fun _ => ind_hi _ _)
  unfold grad
  simpa only [add_assoc,add_comm w] using he

lemma cross_shift (h : smallShift ε W D) (F : Finset (ZMod m)) (o b y : ZMod m)
    {w : ZMod m} (hw : w ∈ D) :
    |cross F o b W (y+w)-cross F o b W y| ≤ ε/10 := by
  have he := h.2 w hw (fun t => ind F (o+b+y+t))
    (fun _ => ind_lo _ _) (fun _ => ind_hi _ _)
  unfold cross
  simpa only [add_assoc,add_comm w] using he

lemma cross_av (h : smallShift ε C W) (hw : W.Nonempty)
    (F : Finset (ZMod m)) (o b : ZMod m) :
    |av C (cross F o b W) - grad C F o b| ≤ ε/10 := by
  unfold cross grad
  rw [av_swap C W (fun y w => ind F (o+b+y+w))]
  refine av_gap hw ?_
  intro w hw'
  have he := h.2 w hw' (fun t => ind F (o+b+t))
    (fun _ => ind_lo _ _) (fun _ => ind_hi _ _)
  simpa only [add_assoc] using he

lemma zone_inj (ho : Odd m) (o b : ZMod m) :
    Function.Injective (fun w => pt o (b+w)) :=
  fun _ _ h => add_left_cancel (pt_inj ho o h)

lemma zone_av (ho : Odd m) (o b : ZMod m) (W F : Finset (ZMod m)) :
    den (zone o b W) F = av W (fun w => ind F (pt o (b+w))) :=
  den_image W F _ (zone_inj ho o b)

lemma hits_cross (ho : Odd m) (o b y : ZMod m) (W F : Finset (ZMod m)) :
    hits (zone o b W) F (pt o y) = cross F o b W y := by
  have iff (w : ZMod m) : (∃ a∈F, pt o (b+w) + pt o y = a+a) ↔ o+b+y+w ∈ F := by
    constructor
    · rintro ⟨a,ha,h⟩
      have hh : o+b+y+w = a := by
        apply double_inj ho
        change _+_ = a+a
        rw [←h]
        unfold pt
        abel
      exact hh.symm ▸ ha
    · intro h
      exact ⟨_,h,by unfold pt; abel⟩
  have hfi : (zone o b W).filter (fun x => ∃ a ∈ F, x + pt o y = a+a) =
      (W.filter (fun w => o+b+y+w ∈ F)).image (fun w => pt o (b+w)) := by
    ext x
    simp only [zone,mem_image,mem_filter]
    constructor
    · rintro ⟨⟨w,hw,rfl⟩,hh⟩
      exact ⟨w,⟨hw,(iff w).mp hh⟩,rfl⟩
    · rintro ⟨w,⟨hw,hh⟩,rfl⟩
      exact ⟨⟨w,hw,rfl⟩,(iff w).mpr hh⟩
  unfold hits
  rw [hfi,card_image_of_injective _ (zone_inj ho _ _)]
  unfold cross av zone
  rw [card_image_of_injective _ (zone_inj ho _ _)]
  simp only [ind,←sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma av_shift (hs : smallShift ε C W) (hw : W.Nonempty)
    (f : ZMod m → ℝ) (hl : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ 1) :
    |av C (fun y => av W (fun w => f (y+w))) - av C f| ≤ ε/10 := by
  rw [av_swap C W (fun y w => f (y+w))]
  exact av_gap hw (fun w h => hs.2 _ h f hl hu)

lemma avg_angle (hs : smallShift ε P C) (hc : C.Nonempty) (F : Finset (ZMod m)) :
    |av P (fun o => av C (fun y => ind F (pt o y))) - den P F| ≤ ε/10 + ε/10 := by
  rw [den_av, av_swap P C (fun o y => ind F (pt o y))]
  exact av_gap hc (fun y h => translated hs h _ (ind_lo F) (ind_hi F))

lemma avg_grad (hs : smallShift ε P C) (hc : C.Nonempty) (F : Finset (ZMod m)) :
    |av P (fun o => av C (grad C F o)) - den P F| ≤ ε/10 + ε/10 := by
  let b := fun t => av C (fun u => ind F (t+u))
  have hb : |av P b - den P F| ≤ ε/10 := by
    rw [den_av]
    exact av_shift hs hc _ (ind_lo F) (ind_hi F)
  have h' : |av P (fun o => av C (grad C F o)) - av P b| ≤ ε/10 :=
    av_shift hs hc b (fun y => av_nonneg (fun _ _ => ind_lo _ _))
      (fun y => av_upper hc (fun _ _ => ind_hi _ _))
  exact (abs_sub_le _ _ _).trans (add_le_add h' hb)

lemma descend {W' : Finset (ZMod m)} (h : smallShift ε W W') (h' : D ⊆ W') :
    smallShift ε W D := ⟨h'.trans h.1,fun _ hv => h.2 _ (h' hv)⟩

variable [NeZero m] {r : ℕ} {K l : ℝ} {b : Frame m r K ε}

lemma zone_reg (hw : b.ball W l) (o a : ZMod m) : b.reg (zone o a W) l := by
  refine ⟨pt o a,_,b.double hw,?_⟩
  unfold zone
  rw [image_image]
  apply image_congr
  intro i _
  unfold pt
  simp only [Function.comp_apply]
  abel

end
end AV787.Split


/- Choosing one origin for every local scale, following (9) and (10)
in Korsky, Hexagon Math 2612.09193v1 (https://hexagonmath.org/abs/2612.09193v1), §6. -/

namespace AV787.Split
open Finset
noncomputable section

variable {m : ℕ} {P B C : Finset (ZMod m)} {ε : ℝ}

lemma av_image_add (B : Finset (ZMod m)) (a : ZMod m) (f : ZMod m → ℝ) :
    av (B.image (fun x => a+x)) f = av B (fun x => f (a+x)) := by
  have hh : Function.Injective (fun x => a+x) := fun _ _ h => add_left_cancel h
  simp only [av,card_image_of_injective _ hh,sum_image hh.injOn]

lemma at_origin (a : ZMod m) (hP : P = B.image (fun x => a+x))
    (h : smallShift ε B C) (hc : C.Nonempty) (f : ZMod m → ℝ)
    (hl : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ 1) :
    |av P (fun x => av C (fun y => f (x+y))) - av P f| ≤ ε/10 := by
  rw [hP,av_image_add,av_image_add]
  simpa only [add_assoc] using av_shift h hc (fun x => f (a+x))
    (fun _ => hl _) (fun _ => hu _)

lemma base_angle (a : ZMod m) (hP : P = B.image (fun x => a+x))
    (h : smallShift ε B C) (hc : C.Nonempty) (F : Finset (ZMod m)) :
    |av P (fun o => av C (fun y => ind F (pt o y))) - den P F| ≤ ε/10 + ε/10 := by
  rw [den_av,hP,av_image_add,av_image_add,
    av_swap B C (fun x y => ind F (pt (a+x) y))]
  refine av_gap hc ?_
  intro y hy
  simpa only [pt,add_assoc] using translated h hy (fun x => ind F (a+x))
    (fun _ => ind_lo _ _) (fun _ => ind_hi _ _)

lemma base_grad (a : ZMod m) (hP : P = B.image (fun x => a+x))
    (h : smallShift ε B C) (hc : C.Nonempty) (F : Finset (ZMod m)) :
    |av P (fun o => av C (grad C F o)) - den P F| ≤ ε/10 + ε/10 := by
  let g := fun o => av C (fun y => ind F (o+y))
  have h₁ : |av P g - den P F| ≤ ε/10 := by
    rw [den_av]
    exact at_origin a hP h hc _ (ind_lo F) (ind_hi F)
  have h₂ : |av P (fun o => av C (grad C F o)) - av P g| ≤ ε/10 :=
    at_origin a hP h hc g (fun _ => av_nonneg (fun _ _ => ind_lo _ _))
      (fun _ => av_upper hc (fun _ _ => ind_hi _ _))
  exact (abs_sub_le _ _ _).trans (add_le_add h₂ h₁)

lemma three_choices {f g k : ZMod m → ℝ} {x y z : ℝ} (hp : P.Nonempty)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (hk : ∀ i, 0 ≤ k i)
    (hu : av P f ≤ x) (hv : av P g ≤ y) (hw : av P k ≤ z) :
    ∃ o ∈ P, f o ≤ 100*x ∧ g o ≤ 100*y ∧ k o ≤ 100*z := by
  obtain ⟨o,ho,he⟩ := av_pick_upper hp (fun i => f i/x+g i/y+k i/z)
  rw [av_add,av_add,av_div,av_div,av_div] at he
  have ha := div_le_one_of_le₀ hu hx.le
  have hb := div_le_one_of_le₀ hv hy.le
  have hc := div_le_one_of_le₀ hw hz.le
  have h₁ := div_nonneg (hf o) hx.le
  have h₂ := div_nonneg (hg o) hy.le
  have h₃ := div_nonneg (hk o) hz.le
  exact ⟨o,ho,(div_le_iff₀ hx).mp (by linarith),
    (div_le_iff₀ hy).mp (by linarith),(div_le_iff₀ hz).mp (by linarith)⟩

variable [NeZero m] {r : ℕ} {K l : ℝ} {b : Frame m r K ε}
variable {A F E : Finset (ZMod m)}

def variation (P C A : Finset (ZMod m)) (o : ZMod m) (W : Finset (ZMod m)) : ℝ :=
  av C (fun y => |den (zone o y W) A - den P A|)

def Scale (b : Frame m r K ε) (l : ℝ) (C W : Finset (ZMod m)) : Prop :=
    smallShift ε C W ∧ ∃ l', b.ball W l' ∧ l' ≤ l + (r:ℝ)^12

structure Origin (b : Frame m r K ε) (l : ℝ) (P C A F E : Finset (ZMod m))
    (o : ZMod m) : Prop where
  g : av C (grad C F o) ≤ 100*(den P F + ε)
  e : av C (fun y => ind E (pt o y)) ≤ 100*(den P E + ε)
  var : ∀ W, Scale b l C W → variation P C A o W ≤ den P A / 50

theorem stable_variation (a : ZMod m) (hP : P = B.image (fun x => a+x))
    (hp : P.Nonempty) (hc : C.Nonempty) (h : smallShift ε B C) (he : 0 ≤ ε)
    (ho : Odd m) (hs : Stable r ε b.reg P l A)
    (W : ZMod m → Finset (ZMod m)) (hw : ∀ o, Scale b l C (W o)) :
    av P (fun o => variation P C A o (W o)) ≤ den P A / 10000 := by
  let _ : Nonempty ↥P := hp.to_subtype
  let _ : Nonempty ↥C := hc.to_subtype
  let Q (i : ↥P × ↥C) := zone i.1.val i.2.val (W i.1.val)
  have hr : ∀ i, ∃ l', b.reg (Q i) l' ∧ l' ≤ l + (r:ℝ)^12 := by
    intro i
    obtain ⟨l',hl',hu⟩ := (hw i.1.val).2
    exact ⟨l',zone_reg hl' _ _,hu⟩
  have href : ∀ J, |((∑ i, den (Q i) J) / (Fintype.card (↥P × ↥C):ℝ)) - den P J| ≤ 10*ε := by
    intro J
    unfold Q
    rw [av_prod P C (fun o y => den (zone o y (W o)) J)]
    have h₁ : ∀ o, |av C (fun y => den (zone o y (W o)) J) -
        av C (fun y => ind J (pt o y))| ≤ ε/10 := by
      intro o
      obtain ⟨_,hw',_⟩ := (hw o).2
      simp_rw [zone_av ho]
      exact av_shift (hw o).1 (b.nonempty hw') (fun y => ind J (pt o y))
        (fun _ => ind_lo _ _) (fun _ => ind_hi _ _)
    have h₂ := gap_av hp (fun o _ => h₁ o)
    refine (abs_sub_le _ _ _).trans ((add_le_add h₂ (base_angle a hP h hc J)).trans ?_)
    linarith
  have hh := hs (↥P × ↥C) Q hr href
  unfold Q at hh
  rw [av_prod P C (fun o y => |den (zone o y (W o)) A-den P A|)] at hh
  exact hh

theorem choose_origin (a : ZMod m) (hP : P = B.image (fun x => a+x))
    (hp : P.Nonempty) (hc : C.Nonempty) (h : smallShift ε B C) (he : 0 < ε)
    (ho : Odd m) (hs : Stable r ε b.reg P l A) (hα : 0 < den P A)
    (F E : Finset (ZMod m)) (hW : ∃ W, Scale b l C W) :
    ∃ o : ZMod m, Origin b l P C A F E o := by
  classical
  let R := C.powerset.filter (Scale b l C)
  have hr (W : Finset (ZMod m)) : W ∈ R ↔ Scale b l C W := by
    exact ⟨fun hh => (mem_filter.mp hh).2,
      fun hh => mem_filter.mpr ⟨mem_powerset.mpr hh.1.1,hh⟩⟩
  obtain ⟨W₀,hw₀⟩ := hW
  have hr' : R.Nonempty := ⟨W₀,(hr _).mpr hw₀⟩
  have ex (o : ZMod m) := exists_max_image R (variation P C A o) hr'
  choose W hR hmax using ex
  have hvar := stable_variation a hP hp hc h he.le ho hs W (fun o => (hr _).mp (hR o))
  have h₁ : av P (fun o => av C (grad C F o)) ≤ den P F + ε := by
    linarith only [he,(abs_le.mp (base_grad a hP h hc F)).2]
  have h₂ : av P (fun o => av C (fun y => ind E (pt o y))) ≤ den P E + ε := by
    linarith only [he,(abs_le.mp (base_angle a hP h hc E)).2]
  obtain ⟨o,_,hF,hE,hV⟩ := three_choices hp
    (add_pos_of_nonneg_of_pos (den_lo P F) he) (add_pos_of_nonneg_of_pos (den_lo P E) he)
    (show 0 < den P A / 10000 by positivity)
    (fun o => av_nonneg (fun y _ => grad_nn C F o y))
    (fun o => av_nonneg (fun y _ => ind_lo E (pt o y)))
    (fun o => av_nonneg (fun y _ => abs_nonneg (den (zone o y (W o)) A - den P A)))
    h₁ h₂ hvar
  refine ⟨o,hF,hE,?_⟩
  intro L hL
  exact (hmax o L ((hr _).mpr hL)).trans (hV.trans (by linarith))

end
end AV787.Split


/- The density argument in (11). Use one weighted sum of the earlier tests.
A point outside C is temporarily allowed in the shifted average, and the
small shift estimate returns to the uniform distribution on C at the end. -/
namespace AV787.Split
open Finset
noncomputable section

variable {m j : ℕ} {K J ε : ℝ} {C L : Finset (ZMod m)}
variable {g : ZMod m → ℝ} {q : ℕ → ZMod m → ℝ}

def loss (K : ℝ) (j : ℕ) (g : ZMod m → ℝ) (q : ℕ → ZMod m → ℝ) (y : ZMod m) : ℝ :=
  K^2*g y + ∑ i ∈ range j, q i y

lemma loss_nn (K : ℝ) (j : ℕ) (hg : ∀ y, 0 ≤ g y) (hq : ∀ i < j, ∀ y, 0 ≤ q i y)
    (y : ZMod m) : 0 ≤ loss K j g q y := by
  unfold loss
  exact add_nonneg (mul_nonneg (sq_nonneg _) (hg y))
    (sum_nonneg (fun i hi => hq i (mem_range.mp hi) y))

lemma loss_parts {y : ZMod m} (hK : 0 < K) (hg : ∀ y, 0 ≤ g y)
    (hq : ∀ i < j, ∀ y, 0 ≤ q i y)
    (h : loss K j g q y ≤ K^4*J) :
    g y ≤ K^2*J ∧ ∀ i < j, q i y ≤ K^4*J := by
  unfold loss at h
  have hn : ∀ i ∈ range j, 0 ≤ q i y := fun i hi => hq i (mem_range.mp hi) y
  constructor
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hK)
    nlinarith only [h,sum_nonneg hn]
  · intro i hi
    exact (single_le_sum hn (mem_range.mpr hi)).trans
      (le_trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (hg y))) h)

lemma loss_mean (hK : 10000 ≤ K) (hj : (j:ℝ) ≤ K) (hJ : 0 ≤ J)
    (hg : av C g ≤ 100*J)
    (hq : ∀ i < j, av C (q i) ≤ 3*K^2*J) :
    av C (loss K j g q) ≤ K^4*J/10 := by
  have h₁ : 100 + 3*K ≤ K^2/10 := by nlinarith
  have h₂ : (∑ i ∈ range j, av C (q i)) ≤ K*(3*K^2*J) := by
    calc
      _ ≤ ∑ _i ∈ range j, 3*K^2*J :=
        sum_le_sum (fun i hi => hq i (mem_range.mp hi))
      _ = (j:ℝ)*(3*K^2*J) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hj (by positivity)
  unfold loss
  rw [av_add,av_mul,av_sum]
  nlinarith only [h₂,mul_le_mul_of_nonneg_left hg (sq_nonneg K),
    mul_le_mul_of_nonneg_right h₁ (mul_nonneg (sq_nonneg K) hJ)]

lemma loss_move (hK : 10000 ≤ K) (hj : (j:ℝ) ≤ K) (he : 0 ≤ ε) (hJ : ε ≤ J)
    {y w : ZMod m} (hg : |g (y+w)-g y| ≤ ε/10)
    (hq : ∀ i < j, |q i (y+w)-q i y| ≤ ε/10) :
    loss K j g q (y+w) ≤ loss K j g q y + K^4*J/2 := by
  have hd : (∑ i ∈ range j, (q i (y+w)-q i y)) ≤ K*(ε/10) := by
    calc
      _ ≤ ∑ _i ∈ range j, ε/10 := sum_le_sum (fun i hi => (abs_le.mp (hq i (mem_range.mp hi))).2)
      _ = (j:ℝ)*(ε/10) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hj (by positivity)
  rw [sum_sub_distrib] at hd
  have hu : K^2+K ≤ 5*K^4 := by
    have h : 1 ≤ K := by linarith
    have h₂ : K^2 ≤ K^4 := pow_le_pow_right₀ h (by norm_num)
    nlinarith
  unfold loss
  nlinarith only [hd,mul_le_mul_of_nonneg_left (abs_le.mp hg).2 (sq_nonneg K),
    mul_le_mul_of_nonneg_right hu he,mul_le_mul_of_nonneg_left hJ (pow_nonneg (by linarith : 0 ≤ K) 4)]

variable [NeZero m] {A : Finset (ZMod m)} {o : ZMod m} {α R : ℝ} {cost : ZMod m → ℝ}

def passed (o : ZMod m) (A : Finset (ZMod m)) (cost : ZMod m → ℝ) (R : ℝ) :=
  univ.filter fun y => pt o y ∈ A ∧ cost y ≤ R

theorem passed_den (ho : Odd m) (hc : C.Nonempty) (hl : L.Nonempty)
    (hshift : smallShift ε C L) (hs : ε ≤ α) (ha : 0 < α)
    (hR : 0 < R) (hn : ∀ y, 0 ≤ cost y) (hprice : av C cost ≤ R/10)
    (hvar : av C (fun y => |den (zone o y L) A - α|) ≤ α/50)
    (hm : ∀ y, ∀ w∈L, cost (y+w) ≤ cost y + R/2) :
    α/2 ≤ den C (passed o A cost R) ∧ den C (passed o A cost R) ≤ 2*α := by
  let V := passed o A cost R
  let p := fun y => den (zone o y L) A
  let t := fun y => av L (fun w => ind V (y+w))
  let d := fun y => |p y - α|
  have hdiff : |av C t - den C V| ≤ ε/10 := by
    rw [den_av]
    exact av_shift hshift hl (ind V) (ind_lo _) (ind_hi _)
  have hup : ∀ y, t y ≤ p y := by
    intro y
    unfold p t
    rw [zone_av ho]
    apply av_mono
    intro w _
    by_cases hh : y+w∈V
    · rw [ind_one hh,ind_one (mem_filter.mp hh).2.1]
    · rw [ind_zero hh];exact ind_lo _ _
  have hpass : ∀ y, cost y ≤ R/2 → p y ≤ t y := by
    intro y hy
    unfold p t
    rw [zone_av ho]
    apply av_mono
    intro w hw
    by_cases hh : pt o (y+w) ∈ A
    · have hh' : y+w ∈ V := mem_filter.mpr ⟨mem_univ _,hh,by linarith only [hy,hm y w hw]⟩
      rw [ind_one hh,ind_one hh']
    · rw [ind_zero hh]; exact ind_lo _ _
  have hlow : ∀ y, α ≤ t y+d y+(2*α/R)*cost y := by
    intro y
    have hy : α - p y ≤ d y := by unfold d; linarith only [neg_le_abs (p y-α)]
    rcases le_or_gt (cost y) (R/2) with h|h
    · linarith only [hy,hpass y h,mul_nonneg (show 0 ≤ 2*α/R by positivity) (hn y)]
    · have hh : α ≤ (2*α/R)*cost y := by
        rw [div_mul_eq_mul_div,le_div_iff₀ hR]
        nlinarith only [mul_le_mul_of_nonneg_left h.le ha.le]
      have ht : 0 ≤ t y := av_nonneg (fun _ _ => ind_lo _ _)
      exact hh.trans (le_add_of_nonneg_left (add_nonneg ht (abs_nonneg _)))
  have hb := av_lower hc (fun y _ => hlow y)
  rw [av_add,av_add,av_mul] at hb
  have ht : av C t ≤ av C (fun y => α + d y) := by
    apply av_mono
    intro y _
    unfold d
    linarith only [hup y, le_abs_self (p y-α)]
  rw [av_add C (fun _ => α) d,av_const hc] at ht
  have hpc : 2*α/R * av C cost ≤ α/5 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hR]
    nlinarith only [mul_le_mul_of_nonneg_left hprice ha.le]
  change av C d ≤ α/50 at hvar
  change α/2 ≤ den C V ∧ den C V ≤ 2*α
  constructor <;> linarith only [hs,ha,hb,ht,hpc,hvar,(abs_le.mp hdiff).1,(abs_le.mp hdiff).2]

end
end AV787.Split


namespace AV787.Split
noncomputable section

structure Budget (r : ℕ) (K ε α : ℝ) : Prop where
  hr : 20 ≤ r
  hK : 10000 ≤ K
  rK : (r:ℝ) ≤ K
  ep : 0 < ε
  ap : 0 < α
  tiny : ε*K^5 ≤ α/100
  count : 1/K^(10*r) ≤ α/8

variable {r : ℕ} {K ε α τ : ℝ}

theorem mk_budget (hr : 20 ≤ r) (hK : K = (2:ℝ)^r)
    (he : ε = 1/K^(r^2)) (ha : 1/K^(9*r) ≤ α) : Budget r K ε α := by
  have hb : (10000:ℝ) ≤ K := by
    rw [hK]
    exact le_trans (by norm_num : (10000:ℝ) ≤ (2:ℝ)^20)
      (pow_le_pow_right₀ (by norm_num) hr)
  have hk : 1 ≤ K := by linarith
  have hp : 0 < K := by linarith
  have hu : (r:ℝ) ≤ K := by
    rw [hK]
    exact_mod_cast (Nat.lt_two_pow_self (n:=r)).le
  have hep : 0 < ε := he.symm ▸ (by positivity : 0 < 1/K^(r^2))
  have hap : 0 < α := lt_of_lt_of_le (by positivity) ha
  refine ⟨hr,hb,hu,hep,hap,?_,?_⟩
  · refine le_trans ?_ (div_le_div_of_nonneg_right ha (by norm_num))
    rw [he]
    have ht : 100*K^5*K^(9*r) ≤ K^(r^2) := by
      calc
        _ ≤ K*K^5*K^(9*r) := by gcongr;linarith
        _ = K^(1+5+9*r) := by rw [pow_add,pow_add,pow_one]
        _ ≤ _ := pow_le_pow_right₀ hk (by nlinarith)
    field_simp
    linarith only [ht]
  · refine le_trans ?_ (div_le_div_of_nonneg_right ha (by norm_num))
    have ht : 8*K^(9*r) ≤ K^(10*r) := by
      calc
        _ ≤ K*K^(9*r) := by gcongr;linarith
        _ = K^(1+9*r) := by rw [pow_add,pow_one]
        _ ≤ _ := pow_le_pow_right₀ hk (by omega)
    field_simp
    linarith only [ht]

namespace Budget

variable (b : Budget r K ε α)
include b

lemma kp : 0 < K := by linarith [b.hK]
lemma one : 1 ≤ K := by linarith [b.hK]
lemma small : ε*K ≤ α/100 :=
  (mul_le_mul_of_nonneg_left (le_self_pow₀ b.one (show (5:ℕ) ≠ 0 by decide)) b.ep.le).trans b.tiny
lemma eps : ε ≤ α := by
  have h := mul_le_mul_of_nonneg_left b.one b.ep.le
  linarith only [h,b.small,b.ap]
lemma eps' : ε ≤ α/(20*K) := by
  have hp := b.kp
  rw [le_div_iff₀ (by positivity)]
  linarith only [b.small,b.ap]

lemma enough {c : ℝ} (hc : 1/ε ≤ c) : K ≤ α*c/10 := by
  have hp := b.ep
  have h := mul_le_mul_of_nonneg_left hc b.ap.le
  rw [← mul_div_assoc,mul_one] at h
  have h' : 100*K ≤ α/ε := by
    rw [le_div_iff₀ hp]
    linarith only [b.small]
  linarith only [h,h',b.kp]

lemma sq_big : 100 ≤ K^2 := by nlinarith only [b.hK]

lemma tau_bound (h : α/(10*K) ≤ K^2*(τ+ε)) : (1/K^5)*α ≤ τ := by
  have hk := b.kp
  have he := b.ep
  have ha := b.ap
  rw [div_le_iff₀ (by positivity)] at h
  have ht : 0 < τ+ε := pos_of_mul_pos_right
    (show 0 < (10*K^3)*(τ+ε) by nlinarith only [h,ha]) (by positivity)
  have hw := mul_le_mul_of_nonneg_right b.sq_big (mul_nonneg (pow_nonneg hk.le 3) ht.le)
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  linarith only [hw,h,b.tiny,ha]

lemma final_cost (ht : (1/K^5)*α ≤ τ) : 2*K^4*(τ+ε) ≤ K^20*τ := by
  have hk := b.kp
  have ha := b.ap
  have ht' : 0 < τ := lt_of_lt_of_le (by positivity) ht
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)] at ht
  have he : ε ≤ τ := by
    apply le_of_mul_le_mul_right _ (show 0 < K^5 by positivity)
    linarith only [b.tiny,ht,ha]
  have hm : 4*K^4 ≤ K^20 := by
    calc
      _ ≤ K*K^4 := by gcongr;linarith [b.hK]
      _ = K^5 := by ring
      _ ≤ _ := pow_le_pow_right₀ b.one (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left he (pow_nonneg hk.le 4),
    mul_le_mul_of_nonneg_right hm ht'.le]

lemma e_pay : 1/K^10 + 2020*K/K^20 ≤ 1/K^9 := by
  have hk := b.kp
  have ha : (2020:ℝ) ≤ K^9 := by
    refine le_trans (show (2020:ℝ) ≤ K by linarith [b.hK]) ?_
    exact le_self_pow₀ b.one (by norm_num)
  have hc : 2*K^9 ≤ K^10 := by
    calc
      _ ≤ K*K^9 := by gcongr;linarith [b.hK]
      _ = K^10 := by ring
  field_simp
  linarith only [hc,ha]

end Budget

end
end AV787.Split


/- The transition from (12) to the hypotheses of the correlation lemma. -/
namespace AV787.Split
open Finset
noncomputable section

variable {m r : ℕ} {K ε α τ : ℝ} {o y : ZMod m}
variable {C D F U Y A : Finset (ZMod m)}

lemma av_taken (C Y : Finset (ZMod m)) (f : ZMod m → ZMod m) :
    av C (fun x => ind Y (f x)) = ((C.filter fun x => f x ∈ Y).card:ℝ)/C.card := by
  simp only [av,ind,←sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma partner_price (o y : ZMod m) (C F : Finset (ZMod m)) :
    grad C F o y = ((mates o F C y).card:ℝ)/C.card := av_taken C F (fun x => o+y+x)

lemma many_shifts (hC : C.Nonempty) (hD : D.Nonempty)
    (hs : smallShift ε C D) (he : ε ≤ α) (ha : 0 < α)
    (hY : Y ⊆ C) (hy : α*C.card/4 ≤ (Y.card:ℝ)) :
    ∃ y₀ ∈ C, α/8*D.card ≤ ((D.filter fun v => y₀+v ∈ Y).card:ℝ) := by
  obtain ⟨x,hx,hh⟩ := av_pick_lower hC (fun y => av D (fun v => ind Y (y+v)))
  have hd : av C (ind Y) = (Y.card:ℝ) / C.card := by
    rw [←den_av,den,inter_eq_right.mpr hY]
  have hl : α/4 ≤ av C (ind Y) := by
    rw [hd,le_div_iff₀ (card_p hC)]
    linarith only [hy]
  have hε := (abs_le.mp (av_shift hs hD (ind Y) (ind_lo _) (ind_hi _))).1
  refine ⟨x,hx,?_⟩
  have he' : α/8 ≤ av D (fun v => ind Y (x+v)) := by linarith only [hh,hl,he,hε,ha]
  rw [av_taken,le_div_iff₀ (card_p hD)] at he'
  exact he'

lemma escaped (hc : C.Nonempty) (hs : smallShift ε C D)
    {v : ZMod m} (hv : v ∈ D) :
    ((C.filter fun u => u+v ∉ C).card:ℝ) ≤ (ε/10)*C.card := by
  have h := (abs_le.mp (hs.2 v hv (ind C) (ind_lo _) (ind_hi _))).1
  have hself : av C (ind C) = 1 := by
    rw [←den_av,den,inter_self,div_self (card_p hc).ne']
  rw [hself,av_taken] at h
  have hu := (le_div_iff₀ (card_p hc)).mp
    (show 1-ε/10 ≤ ((C.filter fun u => u+v ∈ C).card:ℝ)/C.card by linarith only [h])
  have he : ((C.filter fun u => u+v ∈ C).card:ℝ) +
      (C.filter fun u => u+v ∉ C).card = C.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=C) (fun u => u+v ∈ C)
  linarith only [hu,he]

lemma lost_partners {v : ZMod m} (o y : ZMod m) (F : Finset (ZMod m))
    (hu : U ⊆ C) :
    (mates o F U (y+v)).card ≤
      ((mates o F C y).filter (fun f => f-v∈U)).card +
        (C.filter fun u => u+v∉C).card := by
  let S := mates o F U (y+v)
  have h₁ : (S.filter (fun u => u+v∈C)).card ≤
      ((mates o F C y).filter fun f => f-v∈U).card := by
    apply card_le_card_of_injOn (fun u => u+v)
    · intro u hu'
      obtain ⟨hx,hC⟩ := mem_filter.mp hu'
      obtain ⟨hU,hF⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hC,?_⟩,by simpa using hU⟩
      rwa [show o+y+(u+v) = o+(y+v)+u by abel]
    · intro a _ b _ hh; exact add_right_cancel hh
  have h₂ : (S.filter fun u => u+v∉C).card ≤ (C.filter fun u => u+v∉C).card :=
    card_le_card (filter_subset_filter _ ((filter_subset _ _).trans hu))
  have h := Nat.add_le_add h₁ h₂
  rw [card_filter_add_card_filter_not] at h
  exact h

lemma kept (bg : Budget r K ε α) (hc : C.Nonempty) (hs : smallShift ε C D)
    (hu : U ⊆ C) {v : ZMod m} (hv : v ∈ D)
    (hv' : y+v ∈ heavy o F U (α*C.card/(10*K))) :
    α*C.card/(20*K) ≤ (((mates o F C y).filter (fun f => f-v∈U)).card:ℝ) := by
  have hh : α*C.card/(10*K) ≤ ((mates o F U (y+v)).card:ℝ) := (mem_filter.mp hv').2
  have h : ((mates o F U (y+v)).card:ℝ) ≤
      ((mates o F C y).filter (fun f => f-v∈U)).card + ((C.filter fun u => u+v∉C).card:ℝ) := by
    exact_mod_cast lost_partners (v:=v) o y F hu
  have he := escaped hc hs hv
  have hb := mul_le_mul_of_nonneg_right bg.eps' (Nat.cast_nonneg (α:=ℝ) C.card)
  rw [div_mul_eq_mul_div] at hb
  have ht : α*C.card/(10*K) = 2*(α*C.card/(20*K)) := by ring
  have hp : 0 ≤ ε*(C.card:ℝ) := mul_nonneg bg.ep.le (by positivity)
  linarith only [hh,h,he,hb,ht,hp]

lemma origin_tau (bg : Budget r K ε α) (hc : C.Nonempty) (hu : U ⊆ C)
    (hg : ∀ x∈U, grad C F o x ≤ K^2*(τ+ε))
    (hy : y ∈ heavy o F U (α*C.card/(10*K))) :
    (1/K^5)*α ≤ τ := by
  have hp := card_p hc
  have h₁ : α*C.card/(10*K) ≤ ((mates o F U y).card:ℝ) := (mem_filter.mp hy).2
  have h₂ : ((mates o F U y).card:ℝ) ≤ (mates o F C y).card := by
    exact_mod_cast card_le_card (filter_subset_filter (fun u => o+y+u∈F) hu)
  apply bg.tau_bound
  apply le_trans _ (hg y (mem_filter.mp hy).1)
  rw [partner_price,le_div_iff₀ hp,div_mul_eq_mul_div]
  exact h₁.trans h₂

lemma t_bound (bg : Budget r K ε α) (hs : smallShift ε C D)
    (ht : τ ≤ 2*α) (hg : ∀ x∈U, grad C F o x ≤ K^2*(τ+ε))
    {v : ZMod m} (hv : v∈D) (hx : y+v∈U) (hc : C.Nonempty) :
    ((mates o F C y).card:ℝ) ≤ 4*K^2*α*C.card := by
  have hh := (abs_le.mp (grad_shift hs F o y hv)).1
  have hg' := hg _ hx
  have h₁ := mul_le_mul_of_nonneg_left (show τ+ε ≤ 3*α by linarith [bg.eps]) (sq_nonneg K)
  have h₂ := mul_le_mul_of_nonneg_right bg.sq_big bg.ap.le
  have h₃ : grad C F o y ≤ 4*K^2*α := by linarith only [hh,hg',h₁,h₂,bg.eps,bg.ap]
  rw [partner_price,div_le_iff₀ (card_p hc)] at h₃
  exact h₃


theorem ready (bg : Budget r K ε α) (hc : C.Nonempty) (hD : D.Nonempty)
    (hs : smallShift ε C D) (ht : τ ≤ 2*α) (hu : U ⊆ C)
    (hstar : α*C.card/4 ≤ ((heavy o F U (α*C.card/(10*K))).card:ℝ))
    (hu' : (U.card:ℝ) ≤ 2*α*C.card)
    (hg : ∀ x∈U, grad C F o x ≤ K^2*(τ+ε)) :
    (1/K^5)*α ≤ τ ∧ ∃ T ⊆ C, T.Nonempty ∧
      α*C.card/(20*K) ≤ (T.card:ℝ) ∧ (U.card:ℝ) ≤ K^3*T.card ∧
      1/K^(10*r)*D.card ≤ ((D.filter fun v => 1/K^5 ≤ corr U T v).card:ℝ) := by
  let Y := heavy o F U (α*C.card/(10*K))
  have hy : Y ⊆ C := (filter_subset _ _).trans hu
  obtain ⟨x,_,h₁⟩ := many_shifts hc hD hs bg.eps bg.ap hy hstar
  let V := D.filter (fun v => x+v∈Y)
  have ha := bg.ap
  have hk := bg.kp
  have hd := card_p hD
  have hp := card_p hc
  have hv0 : 0 < (V.card:ℝ) := lt_of_lt_of_le (by positivity) h₁
  obtain ⟨v,hv⟩ := card_pos.mp (by exact_mod_cast hv0 : 0 < V.card)
  obtain ⟨hvD,hvy⟩ := mem_filter.mp hv
  let T := mates o F C x
  have hupper : (T.card:ℝ) ≤ 4*K^2*α*C.card :=
    t_bound bg hs ht hg hvD (mem_filter.mp hvy).1 hc
  have hl : α*C.card/(20*K) ≤ (T.card:ℝ) :=
    (kept bg hc hs hu hvD hvy).trans (Nat.cast_le.mpr (card_filter_le _ _))
  have htp : 0 < (T.card:ℝ) := lt_of_lt_of_le (by positivity) hl
  refine ⟨origin_tau bg hc hu hg hvy,T, filter_subset _ _,
    card_pos.mp (by exact_mod_cast htp),hl,?_,?_⟩
  · calc
      _ ≤ 2*α*C.card := hu'
      _ ≤ K^3*(α*C.card/(20*K)) := by
        field_simp
        linarith only [bg.sq_big]
      _ ≤ K^3*T.card := mul_le_mul_of_nonneg_left hl (by positivity)
  · have hsub : V ⊆ D.filter fun v => 1/K^5 ≤ corr U T v := by
      intro w hw
      obtain ⟨hwD,hwy⟩ := mem_filter.mp hw
      refine mem_filter.mpr ⟨hwD,?_⟩
      rw [corr,le_div_iff₀ htp]
      calc
        _ ≤ 1/K^5 * (4*K^2*α*C.card) :=
          mul_le_mul_of_nonneg_left hupper (by positivity)
        _ ≤ α*C.card/(20*K) := by
          field_simp
          linarith only [bg.sq_big]
        _ ≤ _ := kept bg hc hs hu hwD hwy
    exact (mul_le_mul_of_nonneg_right bg.count hd.le).trans
      (h₁.trans (Nat.cast_le.mpr (card_le_card hsub)))

end
end AV787.Split


/- Pick a translate with high retained density and small loss to E. -/
namespace AV787.Split
open Finset
open scoped Pointwise
noncomputable section

variable {m r : ℕ} {K ε α d : ℝ}
variable {C D W U T A E : Finset (ZMod m)} {o z : ZMod m}

theorem shift_three (hs : smallShift ε C D) (hz : z ∈ D+D) {w : ZMod m} (hw : w ∈ D)
    (f : ZMod m → ℝ) (hl : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ 1) :
    av C (fun x => f (z+x+w)) ≤ av C f + 3*(ε/10) := by
  obtain ⟨v,hv,u,hu',rfl⟩ := mem_add.mp hz
  have h₁ := (abs_le.mp (hs.2 w hw f hl hu)).2
  have h₂ := (abs_le.mp (hs.2 u hu' (fun x => f (x+w)) (fun _ => hl _) (fun _ => hu _))).2
  have h₃ := (abs_le.mp (hs.2 v hv (fun x => f (x+u+w)) (fun _ => hl _) (fun _ => hu _))).2
  have he (x : ZMod m) : v+u+x+w = x+v+u+w := by abel
  simp_rw [he]
  linarith only [h₁,h₂,h₃]

lemma weigh_av {P : Finset (ZMod m)} (hp : P.Nonempty) (f : ZMod m → ℝ) :
    P.card * av P f = ∑ x ∈ P, f x := by
  have := card_p hp
  unfold av
  field_simp

theorem price_E (bg : Budget r K ε α) (ho : Odd m) (hs : smallShift ε C D)
    (hc : C.Nonempty) (hz : z ∈ D+D) (hw : W.Nonempty) (hwD : W ⊆ D)
    (ht : T ⊆ C) (ht' : T.Nonempty) (hsize : α*C.card/(20*K) ≤ (T.card:ℝ))
    (he : av C (fun x => ind E (pt o x)) ≤ 100*(d+ε)) (hd : 0 ≤ d) :
    α * av T (fun f => den (zone o (z+f) W) E) ≤ 2020*K*(d+ε) := by
  let e := fun f => den (zone o (z+f) W) E
  have hub : av C e ≤ 101*(d+ε) := by
    unfold e
    simp_rw [zone_av ho]
    rw [av_swap C W (fun f w => ind E (pt o (z+f+w)))]
    apply av_upper hw
    intro w hw'
    have h := shift_three hs hz (hwD hw') (fun x => ind E (pt o x))
      (fun _ => ind_lo _ _) (fun _ => ind_hi _ _)
    linarith only [he,h,bg.ep,hd]
  have hq : α*C.card/(20*K) * av T e ≤ C.card * (101*(d+ε)) := by
    calc
      _ ≤ T.card * av T e := mul_le_mul_of_nonneg_right hsize
        (av_nonneg (fun _ _ => den_lo _ _))
      _ = ∑ f∈T,e f := weigh_av ht' e
      _ ≤ ∑ f∈C,e f := sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => den_lo _ _)
      _ = C.card * av C e := (weigh_av hc e).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hub (by positivity)
  change α * av T e ≤ _
  have hk := bg.kp
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hq
  apply le_of_mul_le_mul_left _ (card_p hc)
  linarith only [hq]

lemma pick_profitable (bg : Budget r K ε α) (hd : 0 ≤ d)
    (ht : T.Nonempty) {p e : ZMod m → ℝ}
    (hp : ∀ f, p f ≤ 1) (he : ∀ f, 0 ≤ e f)
    (hpi : 1/K^9 ≤ av T p) (hei : α*av T e ≤ 2020*K*(d+ε)) :
    ∃ f ∈ T, 1/K^10 ≤ p f ∧ e f ≤ K^20*(d+ε)/α := by
  have hk := bg.kp
  have ha := bg.ap
  have hpos := add_pos_of_nonneg_of_pos hd bg.ep
  let c := α/(K^20*(d+ε))
  have hc : 0 < c := by unfold c;positivity
  have hcost : c*av T e ≤ 2020*K/K^20 := by
    unfold c
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hei (by positivity : 0 ≤ K^20)]
  obtain ⟨f,hf,h⟩ := av_pick_lower ht (fun y => p y-c*e y)
  rw [av_sub,av_mul] at h
  have h' : 1/K^10 ≤ p f - c*e f := by linarith only [hpi,h,hcost,bg.e_pay]
  refine ⟨f,hf,?_,?_⟩
  · linarith only [h',mul_nonneg hc.le (he f)]
  · have hce : c*e f ≤ 1 := by linarith only [hp f,h',show 0 ≤ 1/K^10 by positivity]
    unfold c at hce
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul] at hce
    rw [le_div_iff₀ ha,mul_comm]
    exact hce

theorem pick_translate (bg : Budget r K ε α) (ho : Odd m)
    (hs : smallShift ε C D) (hc : C.Nonempty) (hz : z ∈ D+D)
    (hw : W.Nonempty) (hwD : W ⊆ D)
    (ht : T ⊆ C) (ht' : T.Nonempty) (hsize : α*C.card/(20*K) ≤ (T.card:ℝ))
    (he : av C (fun x => ind E (pt o x)) ≤ 100*(d+ε)) (hd : 0 ≤ d)
    (hu : ∀ u∈U, pt o u∈A)
    (hconc : 1/K^9 ≤ av T (fun f => den (W.image fun w => z+f+w) U)) :
    ∃ x, 1/K^10 ≤ den (zone o x W) A ∧
      den (zone o x W) E ≤ K^20*(d+ε)/α ∧ ∃ w∈W, x+w∈U := by
  have hcost := price_E bg ho hs hc hz hw hwD ht ht' hsize he hd
  obtain ⟨f,_,hU,hE⟩ := pick_profitable bg hd ht' (fun _ => den_hi _ _)
    (fun _ => den_lo _ _) hconc hcost
  refine ⟨z+f,?_,hE,?_⟩
  · rw [zone_av ho]
    rw [den_image _ _ _ (fun _ _ h => add_left_cancel h)] at hU
    refine hU.trans (av_mono ?_)
    intro w _
    by_cases hh : z+f+w ∈ U
    · rw [ind_one hh,ind_one (hu _ hh)]
    · rw [ind_zero hh]; exact ind_lo _ _
  · have hk := bg.kp
    have hu' : 0 < den (W.image fun w => z+f+w) U := lt_of_lt_of_le (by positivity) hU
    have hne : ((W.image fun w => z+f+w) ∩ U).Nonempty := by
      by_contra hempty
      rw [den,not_nonempty_iff_eq_empty.mp hempty,card_empty,Nat.cast_zero,zero_div] at hu'
      exact lt_irrefl _ hu'
    obtain ⟨y,hy⟩ := hne
    obtain ⟨hw',hy'⟩ := mem_inter.mp hy
    obtain ⟨w,hw'',rfl⟩ := mem_image.mp hw'
    exact ⟨w,hw'',hy'⟩

end
end AV787.Split


namespace AV787.Split
open Finset
noncomputable section

variable {m r j : ℕ} [NeZero m] {K ε l lD : ℝ} {b : Frame m r K ε}
variable {P C D A F E : Finset (ZMod m)} {o : ZMod m} {q : ℕ → ZMod m → ℝ}

def Quiet (D : Finset (ZMod m)) (ε : ℝ) (f : ZMod m → ℝ) : Prop :=
  ∀ (L : Finset (ZMod m)), smallShift ε D L →
    ∀ y, ∀ v ∈ L, |f (y+v)-f y| ≤ ε/10

theorem retain (bg : Budget r K ε (den P A)) (ho : Odd m)
    (hC : C.Nonempty) (hD : smallShift ε C D)
    (hL : ∃ L, Scale b l C L ∧ smallShift ε D L)
    (hbase : Origin b l P C A F E o)
    (hj : j < r) (hq : ∀ i < j, ∀ y, 0 ≤ q i y)
    (hav : ∀ i < j, av C (q i) ≤ 3*K^2*(den P F + ε))
    (hquiet : ∀ i < j, Quiet D ε (q i)) :
    ∃ U ⊆ C,
      (∀ u ∈ U, pt o u ∈ A) ∧
      den P A*C.card/2 ≤ U.card ∧ (U.card:ℝ) ≤ 2*den P A*C.card ∧
      (∀ u∈U, grad C F o u ≤ K^2*(den P F+ε)) ∧
      (∀ u∈U, ∀ i < j, q i u ≤ K^4*(den P F+ε)) := by
  obtain ⟨L,hscale,hl⟩ := hL
  obtain ⟨_,hl',_⟩ := hscale.2
  have hg := grad_nn C F o
  have he : ε ≤ den P F+ε := le_add_of_nonneg_left (den_lo _ _)
  have hJ := bg.ep.trans_le he
  have hjk : (j:ℝ) ≤ K := (Nat.cast_le.mpr hj.le).trans bg.rK
  have hk := bg.kp
  let cost := loss K j (grad C F o) q
  let R := K^4*(den P F+ε)
  have hm : ∀ y, ∀ w∈L, cost (y+w) ≤ cost y + R/2 := by
    intro y w hw
    exact loss_move bg.hK hjk bg.ep.le he (grad_shift (descend hD hl.1) F o y hw)
      (fun i hi => hquiet i hi L hl y w hw)
  have hpass := passed_den ho hC (b.nonempty hl') hscale.1 bg.eps bg.ap
    (show 0 < R by unfold R; positivity) (loss_nn K j hg hq)
    (loss_mean bg.hK hjk hJ.le hbase.g hav) (hbase.var L hscale) hm
  let U := C ∩ passed o A cost R
  have h₁ : den P A/2 ≤ (U.card:ℝ)/C.card := hpass.1
  have h₂ : (U.card:ℝ)/C.card ≤ 2*den P A := hpass.2
  have hy : ∀ y∈U, pt o y∈A ∧ cost y ≤ R := fun y h =>
    (mem_filter.mp (mem_inter.mp h).2).2
  refine ⟨U,inter_subset_left,fun u hu => (hy u hu).1,?_,
    (div_le_iff₀ (card_p hC)).mp h₂,?_,?_⟩
  · linarith only [(le_div_iff₀ (card_p hC)).mp h₁]
  · exact fun u hu => (loss_parts hk hg hq (hy u hu).2).1
  · exact fun u hu => (loss_parts hk hg hq (hy u hu).2).2

theorem region_step (bg : Budget r K ε (den P A)) (ho : Odd m)
    (hc : C.Nonempty) (hsize : 1/ε ≤ C.card)
    (hd : b.ball D lD) (hlevel : lD ≤ 2*(r:ℝ)^19) (hD : smallShift ε C D)
    (hL : ∃ L, Scale b l C L ∧ smallShift ε D L)
    (hbase : Origin b l P C A F E o) (ht : den P F ≤ 2*den P A)
    (hdense : DensePairs A F K)
    (hj : j < r) (hq : ∀ i < j, ∀ y, 0 ≤ q i y)
    (hav : ∀ i < j, av C (q i) ≤ 3*K^2*(den P F + ε))
    (hquiet : ∀ i < j, Quiet D ε (q i)) :
    (1/K^5)*den P A ≤ den P F ∧
    ∃ W l' x, b.ball W l' ∧ l' ≤ lD + (r:ℝ)^10 ∧
      smallShift ε D W ∧
      grad C F o x ≤ 2*K^2*(den P F+ε) ∧
      1/K^10 ≤ den (zone o x W) A ∧ den (zone o x W) E ≤ K^20*(den P E+ε)/den P A ∧
      ∀ i < j, ∀ v∈W, q i (x+v) ≤ K^20*den P F := by
  obtain ⟨U,hu,ha,h₁,h₂,hg,hq'⟩ := retain bg ho hc hD hL hbase hj hq hav hquiet
  have hh := many_heavy ho hdense ha bg.kp (bg.enough hsize) h₁
  obtain ⟨htau,T,hTC,hT,hlo,hU,hshifts⟩ :=
    ready bg hc (b.nonempty hd) hD ht hu hh h₂ hg
  have hUne : U.Nonempty := card_pos.mp (by
    have h := lt_of_lt_of_le (show (0:ℝ) < den P A*C.card/2 from
      div_pos (mul_pos bg.ap (card_p hc)) (by norm_num)) h₁
    exact_mod_cast h)
  obtain ⟨W,l',z,hW,hWl,hs,hz,hconc⟩ := b.concentrate hd hlevel hUne hT hU hshifts
  obtain ⟨x,hA,hE,w,hw,hx⟩ := pick_translate bg ho hD hc hz (b.nonempty hW)
    hs.1 hTC hT hlo hbase.e (den_lo _ _) ha hconc
  have he : ε ≤ den P F+ε := le_add_of_nonneg_left (den_lo P F)
  have hJ : 0 ≤ den P F+ε := bg.ep.le.trans he
  refine ⟨htau,W,l',x,hW,hWl,hs,?_,hA,hE,?_⟩
  · have hshift := (abs_le.mp (grad_shift hD F o x (hs.1 hw))).1
    have hh₁ := mul_le_mul_of_nonneg_right bg.sq_big hJ
    linarith only [hshift,hg _ hx,hh₁,he,bg.ep]
  · intro i hi v hv
    have h₃ := (abs_le.mp (hquiet i hi W hs x v hv)).2
    have h₄ := (abs_le.mp (hquiet i hi W hs x w hw)).1
    have h₅ := mul_le_mul_of_nonneg_right (one_le_pow₀ bg.one (n:=4)) hJ
    refine le_trans ?_ (bg.final_cost htau)
    linarith only [h₃,h₄,h₅,hq' _ hx i hi,he,bg.ep]

end
end AV787.Split


namespace AV787.Split
open Finset
noncomputable section

variable {m r j : ℕ} [NeZero m] {l lD K ε : ℝ} {b : Frame m r K ε}
variable {P A F E C D : Finset (ZMod m)} {o : ZMod m}

/-- Complexity after the first two auxiliary shrinks and j applications of
the concentration lemma. -/
def cap (r : ℕ) (l : ℝ) (j : ℕ) : ℝ :=
  l + 2*(r:ℝ)^4 + (j:ℝ)*(r:ℝ)^10

lemma cap_next (r j : ℕ) (l : ℝ) : cap r l (j+1) = cap r l j + (r:ℝ)^10 := by
  simp only [cap,Nat.cast_add,Nat.cast_one]
  ring

lemma cap_room (hr : 20 ≤ r) (hj : j ≤ r) (l : ℝ) :
    cap r l j + (r:ℝ)^4 ≤ l + (r:ℝ)^12 := by
  have hp : (20:ℝ) ≤ r := by exact_mod_cast hr
  have hu : (j:ℝ) ≤ r := by exact_mod_cast hj
  have h₁ : (r:ℝ)^4 ≤ (r:ℝ)^11 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_right hp (show 0 ≤ (r:ℝ)^11 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hu (show 0 ≤ (r:ℝ)^10 by positivity)
  unfold cap
  linarith only [h₁,h₂,h₃,show 0 ≤ (r:ℝ)^11 by positivity]

lemma room (hr : 20 ≤ r) (hl : l ≤ (r:ℝ)^19) :
    l + (r:ℝ)^12 ≤ 2*(r:ℝ)^19 ∧ 2*(r:ℝ)^19 ≤ (r:ℝ)^20 := by
  have hp : (20:ℝ) ≤ r := by exact_mod_cast hr
  have h₁ : (r:ℝ)^12 ≤ (r:ℝ)^19 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_right hp (show 0 ≤ (r:ℝ)^19 by positivity)
  constructor <;> linarith only [hl,h₁,h₂,show 0 ≤ (r:ℝ)^19 by positivity]

def test (o : ZMod m) (F Q : Finset (ZMod m)) (y : ZMod m) :=
  hits Q F (pt o y)

omit [NeZero m] in
lemma test_nn (o y : ZMod m) (F Q : Finset (ZMod m)) : 0 ≤ test o F Q y := by
  unfold test hits
  positivity

structure Prefix (b : Frame m r K ε) (l : ℝ) (P A F E C : Finset (ZMod m))
    (o : ZMod m) (j : ℕ) (Q : ℕ → Finset (ZMod m))
    (D : Finset (ZMod m)) (lD : ℝ) : Prop where
  ball : b.ball D lD
  paid : lD ≤ cap r l j
  shift : smallShift ε C D
  lower : 0 < j → (1/K^5)*den P A ≤ den P F
  reg : ∀ i < j, ∃ l', b.reg (Q i) l' ∧ l' ≤ l + (r:ℝ)^12
  val : ∀ i < j, 1/K^10 ≤ den (Q i) A ∧ den (Q i) E ≤ K^20*(den P E + ε)/den P A
  mean : ∀ i < j, av C (test o F (Q i)) ≤ 3*K^2*(den P F+ε)
  quiet : ∀ i < j, Quiet D ε (test o F (Q i))
  cross : ∀ i k, i < k → k < j → ∀ v ∈ Q k, hits (Q i) F v ≤ K^20*den P F

theorem extend_prefix (bg : Budget r K ε (den P A)) (ho : Odd m)
    (hc : C.Nonempty) (hsize : 1/ε ≤ C.card)
    (base : Origin b l P C A F E o) (hl : l ≤ (r:ℝ)^19)
    (ht : den P F ≤ 2*den P A) (hdense : DensePairs A F K)
    {Q : ℕ → Finset (ZMod m)} (pre : Prefix b l P A F E C o j Q D lD) (hj : j < r) :
    ∃ Q' W l', Prefix b l P A F E C o (j+1) Q' W l' := by
  have hr := bg.hr
  have hlev : lD + (r:ℝ)^4 ≤ l + (r:ℝ)^12 :=
    (add_le_add_left pre.paid _).trans (cap_room hr hj.le l)
  have hlev' : lD ≤ 2*(r:ℝ)^19 := by
    linarith only [hlev,(room hr hl).1, show 0 ≤ (r:ℝ)^4 by positivity]
  obtain ⟨L,lL,hball,hlL,hsh⟩ := b.shrink pre.ball (hlev'.trans (room hr hl).2)
  have hL : ∃ L, Scale b l C L ∧ smallShift ε D L :=
    ⟨L,⟨descend pre.shift hsh.1, lL, hball,hlL.trans hlev⟩,hsh⟩
  let q := fun i => test o F (Q i)
  obtain ⟨htau,W,l',x,hw,hw',hsmall,hg,ha,he,hcross⟩ :=
    region_step (q:=q) bg ho hc hsize pre.ball hlev' pre.shift hL base ht hdense hj
      (fun i _ y => test_nn o y F (Q i)) pre.mean pre.quiet
  let Q' := fun i => if i=j then zone o x W else Q i
  have hw0 : smallShift ε C W := descend pre.shift hsmall.1
  have hw₁ : l' ≤ cap r l (j+1) := by rw [cap_next]; linarith only [hw',pre.paid]
  have hnew : test o F (zone o x W) = cross F o x W :=
    funext (fun y => hits_cross ho o x y W F)
  refine ⟨Q',W,l',hw,hw₁,hw0,fun _ => htau,?_,?_,?_,?_,?_⟩
  · intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with hei|hei
    · subst i
      have ht' := cap_room hr hj l
      refine ⟨l',?_,by linarith only [hw₁,ht',show 0 ≤ (r:ℝ)^4 by positivity]⟩
      simpa only [Q',ite_true] using zone_reg hw o x
    · simpa only [Q',if_neg hei.ne] using pre.reg i hei
  · intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with hei|hei
    · subst i
      simpa only [Q',ite_true] using And.intro ha he
    · simpa only [Q',if_neg hei.ne] using pre.val i hei
  · intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with hei|hei
    · subst i
      simp only [Q',ite_true,hnew]
      have hh := (abs_le.mp (cross_av hw0 (b.nonempty hw) F o x)).2
      have hp := mul_le_mul_of_nonneg_right bg.sq_big (add_nonneg (den_lo P F) bg.ep.le)
      linarith only [hh,hp,hg,den_lo P F,bg.ep]
    · simpa only [Q',if_neg hei.ne] using pre.mean i hei
  · intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with hei|hei
    · subst i
      simp only [Q',ite_true,hnew]
      exact fun _ h y _ hv => cross_shift h F o x y hv
    · simp only [Q',if_neg hei.ne]
      exact fun _ h => pre.quiet i hei _ (descend hsmall h.1)
  · intro i k hik hk
    have hij : i < j := by omega
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with hek|hek
    · subst k
      simp only [Q',ite_true,if_neg hij.ne]
      intro v hv
      obtain ⟨w,hw'',rfl⟩ := mem_image.mp hv
      exact hcross i hij w hw''
    · simpa only [Q',if_neg hij.ne,if_neg hek.ne] using pre.cross i k hik hek


theorem at_region (bg : Budget r K ε (den P A)) (ho : Odd m)
    (hP : b.reg P l) (hl : l ≤ (r:ℝ)^19) (hs : Stable r ε b.reg P l A)
    (ht : den P F ≤ 2*den P A) (hdense : DensePairs A F K) (E : Finset (ZMod m)) :
    (1/K^5)*den P A ≤ den P F ∧
    ∃ Q : Fin r → Finset (ZMod m),
      (∀ i, ∃ l', b.reg (Q i) l' ∧ l' ≤ l + (r:ℝ)^12) ∧
      (∀ i, 1/K^10 ≤ den (Q i) A ∧ den (Q i) E ≤ K^20*(den P E+ε)/den P A) ∧
      ∀ i j, i < j → ∀ v ∈ Q j, hits (Q i) F v ≤ K^20*den P F := by
  obtain ⟨a,B,hB,hP'⟩ := hP
  have hr := bg.hr
  have h0 := cap_room hr (Nat.zero_le _) l
  have hpow : 0 ≤ (r:ℝ)^4 := by positivity
  have hub := (room hr hl).1.trans (room hr hl).2
  have hbase : l + 2*(r:ℝ)^4 ≤ l + (r:ℝ)^12 := by
    simpa [cap] using (le_trans (le_add_of_nonneg_right hpow) h0)
  have hinit : l ≤ (r:ℝ)^20 := by linarith only [hub,hbase,hpow]
  obtain ⟨C,lC,hC,hC',hsh⟩ := b.shrink hB hinit
  have hlC : lC ≤ (r:ℝ)^20 := by linarith only [hC',hub,hbase,hpow]
  obtain ⟨D,lD,hd,hd',hsmall⟩ := b.shrink hC hlC
  have hcap : lD ≤ cap r l 0 := by simp [cap];linarith only [hd',hC']
  have hscale : Scale b l C D := ⟨hsmall,lD,hd,by linarith only [hd',hC',hbase]⟩
  have hp : P.Nonempty := hP'.symm ▸ (b.nonempty hB).image _
  obtain ⟨o,hbase'⟩ := choose_origin a hP' hp (b.nonempty hC) hsh bg.ep ho hs bg.ap F E ⟨D,hscale⟩
  have hall (i : ℕ) (hi : i ≤ r) :
      ∃ Q W l', Prefix b l P A F E C o i Q W l' := by
    induction i with
    | zero =>
      exact ⟨fun _ => ∅,D,lD,hd,hcap,hsmall,by omega,by simp,by simp,by simp,by simp,by simp⟩
    | succ i ih =>
      obtain ⟨Q,W,l',pre⟩ := ih (by omega)
      exact extend_prefix bg ho (b.nonempty hC) (b.large hC hlC) hbase' hl ht hdense pre hi
  obtain ⟨Q,_,_,pre⟩ := hall r le_rfl
  refine ⟨pre.lower (by omega),fun i => Q i.val,fun i => pre.reg _ i.isLt,
    fun i => pre.val _ i.isLt,?_⟩
  exact fun i j hij => pre.cross _ _ hij j.isLt

end
end AV787.Split

namespace AV787
open Filter

/-- Lemma 3.2 of Samuel Korsky, Hexagon Math 2612.09193v1, §6,
using only the finite-frame assumptions. -/
theorem splitter : CanSplit := by
  filter_upwards [eventually_ge_atTop (20:ℕ)] with r hr
  intro m hm ho K ε b P l A F hP hl hs ha ht hdense
  have bg : Split.Budget r K ε (den P A) := Split.mk_budget hr rfl rfl ha
  have h := Split.at_region bg ho hP hl hs ht hdense
  exact ⟨(h ∅).1,fun E => (h E).2⟩

end AV787

-- Transfer
/-
The ordered midpoint reduction follows §2 of Samuel Korsky,
Hexagon Math 2612.09193v1 (https://hexagonmath.org/abs/2612.09193v1). This file deals with largest elements in each
2-adic class. It is convenient to use integers for the odd parts.
-/
namespace AV787.Reduction
open Finset
noncomputable section

def Avoid {α : Type} [Add α] (A B : Finset α) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x+y ∉ A

def Cap (Y : Finset ℤ) (x : ℝ) : Prop :=
  ∀ S ⊆ Y, Avoid Y S → (S.card:ℝ) ≤ x

private theorem decomp :
    ∃ tag : ℤ → ℕ, ∃ part : ℤ → ℤ,
      ∀ y : ℤ, 0 < y → Odd (part y) ∧ y = 2^tag y * part y := by
  -- Choose total functions on ℤ, with no constraint at nonpositive arguments.
  have ex : ∀ y : ℤ, ∃ e : ℕ, ∃ u : ℤ, 0 < y → Odd u ∧ y = 2^e * u := by
    intro y
    by_cases h : 0 < y
    · obtain ⟨e,m,hodd,he⟩ :=
        Nat.exists_eq_two_pow_mul_odd (show y.toNat ≠ 0 by omega)
      refine ⟨e,m,fun _ => ⟨?_,?_⟩⟩
      · obtain ⟨b,hb⟩ := hodd
        refine ⟨b,?_⟩
        exact_mod_cast hb
      · have hy : (y.toNat:ℤ) = (2:ℤ)^e * m := by exact_mod_cast he
        exact (Int.toNat_of_nonneg h.le).symm.trans hy
    · exact ⟨0,0,fun h' => (h h').elim⟩
  choose tag part h using ex
  exact ⟨tag,part,h⟩

def tag : ℤ → ℕ := decomp.choose
def part : ℤ → ℤ := decomp.choose_spec.choose

theorem parts {y : ℤ} (h : 0 < y) : Odd (part y) ∧ y = 2^tag y * part y :=
  decomp.choose_spec.choose_spec y h

theorem split_higher {i j : ℕ} (h : i < j) (u : ℤ) :
    ∃ v : ℤ, 2^j * u = 2^i * (2*v) := by
  obtain ⟨r,hr⟩ : ∃ r : ℕ, j = i+1+r := ⟨j-(i+1),by omega⟩
  refine ⟨2^r*u,?_⟩
  rw [hr,pow_add,pow_succ]
  ring

theorem odd_scale {i j : ℕ} {u v : ℤ} (hu : Odd u) (hv : Odd v)
    (h : 2^i * u = 2^j * v) : i = j ∧ u = v := by
  have no {i j : ℕ} {u v : ℤ} (hij : i < j) (ho : Odd u)
      (he : 2^i * u = 2^j * v) : False := by
    obtain ⟨w,hw⟩ := split_higher hij v
    have hh := mul_left_cancel₀ (by positivity : (2:ℤ)^i ≠ 0) (he.trans hw)
    obtain ⟨z,hz⟩ := ho
    omega
  have he : i = j := le_antisymm
    (le_of_not_gt (fun hj => no hj hv h.symm))
    (le_of_not_gt (fun hi => no hi hu h))
  subst j
  exact ⟨rfl,mul_left_cancel₀ (by positivity : (2:ℤ)^i ≠ 0) h⟩

theorem tag_sum {x y : ℤ} (hx : 0 < x) (hy : 0 < y) (h : tag x < tag y) :
    tag (x+y) = tag x := by
  obtain ⟨v,hv⟩ := split_higher h (part y)
  have odd : Odd (part x + 2*v) := by
    obtain ⟨z,hz⟩ := (parts hx).1
    exact ⟨z+v,by omega⟩
  refine (odd_scale (parts (add_pos hx hy)).1 odd ?_).1
  rw [← (parts (add_pos hx hy)).2, mul_add, ← hv, ← (parts hx).2, ← (parts hy).2]

theorem cap_tags {Y : Finset ℤ} {x : ℝ}
    (hpos : ∀ y ∈ Y, 0 < y) (hc : Cap Y x) : ((Y.image tag).card:ℝ) ≤ x := by
  classical
  let M := Y.filter (fun y => ∀ z ∈ Y, tag z = tag y → z ≤ y)
  have hM : M ⊆ Y := filter_subset _ _
  have tags : Y.image tag ⊆ M.image tag := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    obtain ⟨w,hw,hmax⟩ := exists_max_image (Y.filter (fun u => tag u = tag y)) id
      ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
    obtain ⟨hwY,hwtag⟩ := mem_filter.mp hw
    exact mem_image.mpr ⟨w,mem_filter.mpr ⟨hwY,
      fun z hz he => hmax z (mem_filter.mpr ⟨hz,he.trans hwtag⟩)⟩,hwtag⟩
  refine le_trans (Nat.cast_le.mpr ((card_le_card tags).trans card_image_le)) (hc M hM ?_)
  intro a ha b hb hab hsum
  have pa := hpos a (hM ha)
  have pb := hpos b (hM hb)
  have ma := (mem_filter.mp ha).2
  have mb := (mem_filter.mp hb).2
  rcases lt_trichotomy (tag a) (tag b) with h|h|h
  · exact (not_le_of_gt (by omega : a < a+b)) (ma _ hsum (tag_sum pa pb h))
  · exact hab (le_antisymm (mb _ (hM ha) h) (ma _ (hM hb) h.symm))
  · have ht : tag (a+b) = tag b := by rw [add_comm]; exact tag_sum pb pa h
    exact (not_le_of_gt (by omega : b < a+b)) (mb _ hsum ht)

theorem split_size {Y : Finset ℤ} (hpos : ∀ y ∈ Y, 0 < y) :
    Y.card ≤ (Y.image tag).card * (Y.image part).card := by
  classical
  rw [← card_product]
  apply card_le_card_of_injOn (fun y => (tag y,part y))
  · exact fun y hy => mem_product.mpr ⟨mem_image_of_mem tag hy,mem_image_of_mem part hy⟩
  · intro a ha b hb hab
    have he := congrArg (fun p : ℕ × ℤ => (2:ℤ)^p.1*p.2) hab
    exact (parts (hpos a ha)).2.trans (he.trans (parts (hpos b hb)).2.symm)

end
end AV787.Reduction


/-
Ordered midpoint reduction, after Samuel Korsky, Hexagon Math 2612.09193v1 (https://hexagonmath.org/abs/2612.09193v1), §2.
The four residue classes mod 4 and the two projection colours give a factor
of eight. The representatives are selected directly in Y, before taking odd
parts, so that the two maximizations in the paper require one choice only.
-/

namespace AV787.Reduction
open Finset
noncomputable section

def rem4 (y : ℤ) : Fin 4 := ⟨(y % 4).toNat, by omega⟩

def label (c : ℤ → Fin 2) (y : ℤ) : ℕ × Fin 2 × Fin 4 :=
  (tag y,c (part y),rem4 (part y))

theorem tag_mid {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (ht : tag a = tag b)
    (hr : rem4 (part a) = rem4 (part b)) :
    part a + part b = part (a+b) + part (a+b) ∧ tag (a+b) = tag a + 1 := by
  let w := (part a + part b)/2
  have hh := congrArg Fin.val hr
  change (part a % 4).toNat = (part b % 4).toNat at hh
  obtain ⟨x,hx⟩ := (parts ha).1
  obtain ⟨y,hy⟩ := (parts hb).1
  have odd : Odd w := ⟨w/2,by unfold w;omega⟩
  have hw : part a + part b = w+w := by unfold w; omega
  have he : (2:ℤ)^tag (a+b) * part (a+b) = (2:ℤ)^(tag a+1)*w :=
    calc
      _ = a+b := (parts (add_pos ha hb)).2.symm
      _ = (2:ℤ)^tag a * part a + (2:ℤ)^tag b * part b :=
        congrArg₂ (·+·) (parts ha).2 (parts hb).2
      _ = _ := by rw [← ht, ← mul_add, hw,pow_succ]; ring
  obtain ⟨h₁,h₂⟩ := odd_scale (parts (add_pos ha hb)).1 odd he
  exact ⟨by rw [h₂,hw],h₁⟩

variable {m : ℕ} {Y : Finset ℤ} {π : ℤ → ZMod m} {c : ℤ → Fin 2}

def residues (Y : Finset ℤ) (π : ℤ → ZMod m) : Finset (ZMod m) :=
  (Y.image part).image π

def Represents (Y : Finset ℤ) (π : ℤ → ZMod m) (r : ZMod m → ℤ) : Prop :=
  ∀ t ∈ residues Y π, r t ∈ Y ∧ π (part (r t)) = t ∧
    ∀ y ∈ Y, π (part y) = t → tag y ≤ tag (r t)

theorem select_reps (Y : Finset ℤ) (π : ℤ → ZMod m) : ∃ r, Represents Y π r := by
  classical
  -- The choice function is total. Only residues in the image require a witness.
  have aux : ∀ t, ∃ w : ℤ, t ∈ residues Y π → w ∈ Y ∧ π (part w) = t ∧
      ∀ y ∈ Y, π (part y) = t → tag y ≤ tag w := by
    intro t
    by_cases ht : t ∈ residues Y π
    · obtain ⟨u,hu,he⟩ := mem_image.mp ht
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
      obtain ⟨w,hw,hmax⟩ := exists_max_image (Y.filter fun y => π (part y) = t) tag
        ⟨a,mem_filter.mpr ⟨ha,he⟩⟩
      exact ⟨w,fun _ => ⟨(mem_filter.mp hw).1,(mem_filter.mp hw).2,
        fun y hy ht' => hmax y (mem_filter.mpr ⟨hy,ht'⟩)⟩⟩
    · exact ⟨0,fun h => (ht h).elim⟩
  choose r hr using aux
  exact ⟨r,hr⟩

def Preserves (T : Finset ℤ) (π : ℤ → ZMod m) (c : ℤ → Fin 2) : Prop :=
  ∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T, c u = c v →
    u+v = w+w → π u + π v = π w + π w

theorem same_label {r : ZMod m → ℤ} {B : Finset (ZMod m)}
    (hpos : ∀ y ∈ Y, 0 < y) (hr : Represents Y π r)
    (hp : Preserves (Y.image part) π c)
    (hB : Free (residues Y π) ∅ (fun t => tag (r t)) B)
    {u v : ZMod m} (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v)
    (he : label c (r u) = label c (r v)) :
    r u + r v ∉ Y := by
  intro hsum
  obtain ⟨huY,pu,_⟩ := hr u (hB.1 hu)
  obtain ⟨hvY,pv,_⟩ := hr v (hB.1 hv)
  simp only [label,Prod.mk.injEq] at he
  obtain ⟨hw,ht⟩ := tag_mid (hpos _ huY) (hpos _ hvY) he.1 he.2.2
  have pe := hp _ (mem_image_of_mem part huY) _ (mem_image_of_mem part hvY)
    _ (mem_image_of_mem part hsum) he.2.1 hw
  rw [pu,pv] at pe
  have hwH : π (part (r u + r v)) ∈ residues Y π :=
    mem_image_of_mem π (mem_image_of_mem part hsum)
  have h₁ := (hB.2 u hu v hv hne he.1 _ pe).2 hwH
  have h₂ := (hr _ hwH).2.2 _ hsum rfl
  rw [ht] at h₂
  exact Nat.not_succ_le_self _ (h₂.trans h₁)

theorem price {x : ℝ} {r : ZMod m → ℤ} {B : Finset (ZMod m)}
    (hpos : ∀ y ∈ Y, 0 < y) (hr : Represents Y π r)
    (hp : Preserves (Y.image part) π c)
    (hB : Free (residues Y π) ∅ (fun t => tag (r t)) B)
    (hc : Cap Y x) (hx : 0 ≤ x) : (B.card:ℝ) ≤ 8*x^2 := by
  classical
  let s := (Y.image tag) ×ˢ (univ : Finset (Fin 2 × Fin 4))
  let p := fun t => label c (r t)
  have hmaps : (B:Set (ZMod m)).MapsTo p s := fun t ht =>
    mem_product.mpr ⟨mem_image_of_mem tag (hr t (hB.1 ht)).1,mem_univ _⟩
  have hi : ∀ z ∈ s, ((B.filter (fun t => p t = z)).card:ℝ) ≤ x := by
    intro z _
    let C := B.filter (fun t => p t = z)
    have hC : C ⊆ B := filter_subset _ _
    have hCY : C.image r ⊆ Y := by
      intro y hy
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
      exact (hr _ (hB.1 (hC ht))).1
    have hi : Set.InjOn r (C:Set (ZMod m)) := by
      intro a ha b hb he
      exact (hr a (hB.1 (hC ha))).2.1.symm.trans
        ((congrArg (fun v => π (part v)) he).trans (hr b (hB.1 (hC hb))).2.1)
    change (C.card:ℝ) ≤ x
    rw [← card_image_of_injOn hi]
    apply hc _ hCY
    intro a ha b hb hne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    exact same_label hpos hr hp hB (hC hu) (hC hv)
      (fun h => hne (congrArg r h)) ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
  calc
    _ = ∑ z ∈ s, ((B.filter (fun t => p t = z)).card:ℝ) := by
      exact_mod_cast card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _z ∈ s, x := sum_le_sum hi
    _ = (Y.image tag).card * 8 * x := by
      simp [s,card_product,Fintype.card_prod]
    _ ≤ x * 8 * x := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (cap_tags hpos hc) (by norm_num)) hx
    _ = _ := by ring

end
end AV787.Reduction


/-
Final reduction of Erdős 787 from the two midpoint lemmas.
Samuel Korsky, Hexagon Math 2612.09193v1 (https://hexagonmath.org/abs/2612.09193v1), §2, uses a stronger quantitative
conclusion. We prove the bound for any fixed natural exponent k.
-/
namespace AV787
open Filter Finset

namespace Reduction
noncomputable section

set_option maxRecDepth 4096 in
private theorem log_small (k : ℕ) (n : ℕ) (hn : 0 < n)
    (hL : 16*(Nat.factorial (k*2+1) : ℝ) ≤ Real.log n) :
    16 * (Real.log n ^ k)^2 ≤ (n:ℝ) := by
  have hp : (0:ℝ) < n := by positivity
  have hf : (0:ℝ) < Nat.factorial (k*2+1) := by exact_mod_cast Nat.factorial_pos (k*2+1)
  have hl : 0 ≤ Real.log n := le_trans (by positivity) hL
  have h := Real.pow_div_factorial_le_exp _ hl (k*2+1)
  rw [Real.exp_log hp] at h
  apply le_of_mul_le_mul_right _ hf
  calc
    _ = Real.log n ^ (k*2) * (16 * (Nat.factorial (k*2+1) : ℝ)) := by
      rw [←pow_mul]; ring
    _ ≤ Real.log n ^ (k*2) * Real.log n :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    _ = Real.log n ^ (k*2+1) := (pow_succ _ (k*2)).symm
    _ ≤ _ := (div_le_iff₀ hf).mp h

set_option maxRecDepth 4096 in
private theorem log_gap (k : ℕ) {a b : ℝ} (ha : (8:ℝ)*2^(k*2+1) < a) (hb : a ≤ 2*b) :
    8*(a^k)^2 < b^(k*2+1) := by
  have h0 : 0 < a := lt_trans (by positivity) ha
  apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ 2^(k*2+1))
  calc
    _ = ((8:ℝ)*2^(k*2+1))*a^(k*2) := by rw [←pow_mul]; ring
    _ < a*a^(k*2) := mul_lt_mul_of_pos_right ha (by positivity)
    _ = a^(k*2+1) := (pow_succ' a (k*2)).symm
    _ ≤ (2*b)^(k*2+1) := pow_le_pow_left₀ h0.le hb _
    _ = b^(k*2+1)*2^(k*2+1) := by rw [mul_pow,mul_comm]

theorem modulus_large {n m : ℕ} {Y : Finset ℤ} {x : ℝ}
    (hn : 2 ≤ n) (hcard : n ≤ 2*Y.card + 1)
    (hpos : ∀ y ∈ Y, 0 < y) (hc : Cap Y x)
    (hx : 0 ≤ x) (hs : 16*x^2 ≤ n) (hm : (Y.image part).card ≤ m) :
    n ≤ m^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h4 : (n:ℝ) ≤ 4 * Y.card := by exact_mod_cast (show n ≤ 4 * Y.card by omega)
  have hy : (Y.card:ℝ) ≤ (Y.image tag).card * ((Y.image part).card:ℝ) :=
    by exact_mod_cast split_size hpos
  have hu : (n:ℝ) ≤ 4*(x*m) := h4.trans <| mul_le_mul_of_nonneg_left
    (hy.trans (mul_le_mul (cap_tags hpos hc) (by exact_mod_cast hm) (by positivity) hx)) (by norm_num)
  have ht : (n:ℝ) ≤ (m:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ hn'
    calc
      _ = (n:ℝ)^2 := by rw [sq]
      _ ≤ (4*(x*m))^2 := pow_le_pow_left₀ hn'.le hu _
      _ = 16*x^2*(m:ℝ)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity)
  exact_mod_cast ht

set_option maxRecDepth 4096 in
theorem positive (k : ℕ) (project : Projection) (ordered : OrderedBound (k*2+1)) :
    ∀ᶠ n : ℕ in atTop, ∀ Y : Finset ℤ, (∀ y ∈ Y, 0 < y) → n ≤ 2*Y.card+1 →
      ∃ S ⊆ Y, Real.log n ^ k ≤ (S.card:ℝ) ∧ Avoid Y S := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp ordered
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),eventually_ge_atTop (M^2),
    ht.eventually_ge_atTop (16*(Nat.factorial (k*2+1):ℝ)),
    ht.eventually_gt_atTop ((8:ℝ)*(2:ℝ)^(k*2+1))] with n hn hnM hl hg
  intro Y hpos hsize
  by_contra hbad
  have hc : Cap Y (Real.log n^k) :=
    fun S hS hf => le_of_not_gt (fun h => hbad ⟨S,hS,h.le,hf⟩)
  have hY : Y.Nonempty := card_pos.mp (by omega)
  obtain ⟨m,hm,ho,hmT,π,c,hH,hπ⟩ := project (Y.image part) (hY.image part)
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hsq := modulus_large hn hsize hpos hc (pow_nonneg hlog _)
    (log_small k n (by omega) hl) hmT
  have hmM : M ≤ m := by nlinarith only [hnM.trans hsq]
  obtain ⟨r,hr⟩ := select_reps Y π
  obtain ⟨B,hB,hBl⟩ :=
    hM m hmM hm ho (residues Y π) (fun t => tag (r t)) hH
  have hu := price hpos hr hπ hB hc (pow_nonneg hlog _)
  have hh := Real.log_le_log (by exact_mod_cast (show 0 < n by omega) : (0:ℝ) < n)
    (by exact_mod_cast hsq : (n:ℝ) ≤ (m:ℝ)^2)
  rw [Real.log_pow,Nat.cast_ofNat] at hh
  exact (log_gap k hg hh).not_ge (hBl.trans hu)

end
end Reduction

end AV787

namespace AV787.Reduction
open Finset Filter

/-- Apply the positive model to the larger sign class. The sum of
two elements of that class can only re-enter A within that class. -/
theorem signed_bound {n : ℕ} {x : ℝ}
    (h : ∀ Y : Finset ℤ, (∀ y ∈ Y, 0 < y) → n ≤ 2*Y.card+1 →
      ∃ C ⊆ Y, x ≤ (C.card:ℝ) ∧ Avoid Y C)
    (A : Finset ℤ) (hAcard : A.card = n) :
    ∃ C ⊆ A, x ≤ (C.card:ℝ) ∧ Avoid A C := by
  let P:=A.filter (fun x:ℤ => 0<x)
  let N:=A.filter (fun x:ℤ => x<0)
  let Z:=A.filter (fun x:ℤ => x=0)
  have hpart:A.card≤P.card+N.card+1:=by
    have hu:P∪N∪Z=A:=by
      ext x
      simp only [P,N,Z,Finset.mem_union,Finset.mem_filter]
      constructor
      · rintro ((hx | hx) | hx) <;> exact hx.1
      · intro hx
        rcases lt_trichotomy x 0 with hlt | heq | hgt
        · exact Or.inl (Or.inr ⟨hx,hlt⟩)
        · exact Or.inr ⟨hx,heq⟩
        · exact Or.inl (Or.inl ⟨hx,hgt⟩)
    have hZ:Z.card≤1:=by
      have:Z ⊆ {0}:=fun x hx => Finset.mem_singleton.mpr (Finset.mem_filter.mp hx).2
      simpa using Finset.card_le_card this
    rw [← hu]
    have h1:=Finset.card_union_le P N
    have h2:=Finset.card_union_le (P∪N) Z
    omega
  have hC_exists:∃ C⊆A,x≤(C.card:ℝ)∧Avoid A C:=by
    by_cases hPN:N.card≤P.card
    · have hPcard:n≤2*P.card+1:=by omega
      obtain ⟨C,hCP,hmC,hCfree⟩:=h P (fun _ hx => (Finset.mem_filter.mp hx).2) hPcard
      refine ⟨C,hCP.trans (Finset.filter_subset _ _),hmC,?_⟩
      intro a ha b hb hne hsum
      have hap:0<a:=(Finset.mem_filter.mp (hCP ha)).2
      have hbp:0<b:=(Finset.mem_filter.mp (hCP hb)).2
      exact hCfree a ha b hb hne
        (Finset.mem_filter.mpr ⟨hsum,by omega⟩)
    · let neg:ℤ ↪ ℤ:=⟨fun x => -x,neg_injective⟩
      let M:=N.map neg
      have hMcard:n≤2*M.card+1:=by rw [Finset.card_map]; omega
      have hMpos:∀ x∈M,0<x:=by
        intro x hx
        obtain ⟨y,hy,rfl⟩:=Finset.mem_map.mp hx
        have:=(Finset.mem_filter.mp hy).2
        change 0 < -y; omega
      obtain ⟨C0,hC0M,hmC0,hC0free⟩:=h M hMpos hMcard
      let C:=C0.map neg
      refine ⟨C,?_,?_,?_⟩
      · intro x hx
        obtain ⟨y,hy,rfl⟩:=Finset.mem_map.mp hx
        obtain ⟨z,hz,hzy⟩:=Finset.mem_map.mp (hC0M hy)
        change -z=y at hzy
        have hxz:neg y=z:=by change -y=z; omega
        rw [hxz]
        exact (Finset.mem_filter.mp hz).1
      · rw [Finset.card_map]
        exact hmC0
      · intro a ha b hb hne hsum
        obtain ⟨u,hu,rfl⟩:=Finset.mem_map.mp ha
        obtain ⟨v,hv,rfl⟩:=Finset.mem_map.mp hb
        have huv:u ≠ v:=fun he => hne (congrArg neg he)
        have hu_pos:0<u:=hMpos u (hC0M hu)
        have hv_pos:0<v:=hMpos v (hC0M hv)
        change -u + -v∈A at hsum
        have hmemN:-(u+v)∈N:=by
          refine Finset.mem_filter.mpr ⟨?_,by omega⟩
          rwa [neg_add]
        have hmemM:u+v∈M:=Finset.mem_map.mpr ⟨-(u+v),hmemN,by change -(-(u+v))=u+v; omega⟩
        exact hC0free u hu v hv huv hmemM
  exact hC_exists

/-- The diagonal must be removed before taking the image of addition. -/
theorem avoids_iff (A S : Finset ℤ) :
    Avoid A S ↔ Disjoint S.restrictedSumset A := by
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro z hz hA
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ha,hb,hne⟩ := Finset.mem_offDiag.mp hab
    exact h a ha b hb hne hA
  · intro h a ha b hb hne hA
    apply Finset.disjoint_left.mp h _ hA
    exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_offDiag.mpr ⟨ha,hb,hne⟩,rfl⟩

theorem to_maximum {A S : Finset ℤ} (h : S ⊆ A) (hs : Avoid A S) :
    S.card ≤ Green2.maxRestrictedSumAvoidingSubsetSize A := by
  unfold Green2.maxRestrictedSumAvoidingSubsetSize
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h, (avoids_iff A S).mp hs⟩)

end AV787.Reduction

/-- Uniform in A, for each fixed exponent. Both the induction depth
and the threshold on n may depend on k. -/
theorem Green2.all_log_powers (k : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℤ, A.card = n →
      Real.log (n : ℝ) ^ k ≤ (Green2.maxRestrictedSumAvoidingSubsetSize A : ℝ) := by
  have models := AV787.assemble AV787.splitter AV787.stabilizer
    (AV787.build_frames AV787.balls AV787.scales)
  filter_upwards [AV787.Reduction.positive k AV787.project
    (AV787.ordered models (k*2+1))] with n hn
  intro A hA
  obtain ⟨S,hS,hsize,havoid⟩ := AV787.Reduction.signed_bound hn A hA
  exact hsize.trans (Nat.cast_le.mpr (AV787.Reduction.to_maximum hS havoid))

theorem OMA.solution : type_of% @Green2.green_2 := by
  exact Green2.all_log_powers 100
