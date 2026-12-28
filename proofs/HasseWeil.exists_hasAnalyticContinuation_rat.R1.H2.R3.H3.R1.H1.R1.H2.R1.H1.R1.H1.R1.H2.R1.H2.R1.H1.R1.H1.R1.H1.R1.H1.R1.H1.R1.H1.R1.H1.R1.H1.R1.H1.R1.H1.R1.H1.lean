import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge
-- Apache-2.0. Quotient compatibility changes, scopes isolated, unused declarations trimmed.
/-
Alpöge–Anonymous–Claude Lean proofs: readable edition

Original source (the archives in original/, the Lean code derived from them in projects/, and the published
statements in statements/):
Copyright 2026 Levent Alpöge

Readable edition (renaming, edits, directory layout, tools), the explorer (explorer/), and the standalone statements
and bridges in further/ (whose definitions are copied from the original source; the bridges in
further/formal-conjectures/ also contain statements copied from Formal Conjectures,
https://github.com/google-deepmind/formal-conjectures, Apache License 2.0):
Copyright 2026 Andrew V. Sutherland

Licensed under the Apache License, Version 2.0 (see LICENSE). You may not use these files except in compliance
with the License. Unless required by applicable law or agreed to in writing, software distributed under the
License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
implied. See the License for the specific language governing permissions and limitations under the License.

The projects depend on Mathlib (https://github.com/leanprover-community/mathlib4), which is not included and is
licensed separately under the Apache License 2.0.
-/
private theorem nonzeroWithZeroLift {α : Type*} {x : WithZero α} (hx : x ≠ 0) :
    ∃ a : α, (a : WithZero α) = x := by
  induction x using WithZero.recZeroCoe with
  | zero => exact (hx rfl).elim
  | coe a => exact ⟨a, rfl⟩

-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/NumberFieldIsGaloisCondition.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
open NumberField NumberField.InfinitePlace
noncomputable section
open scoped Classical
variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
def IdealIsMaximalCondition (p : Ideal (𝓞 K)) : Prop :=
  ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.under (𝓞 K) = p ∧ Q.inertia Gal(M/K) ≠ ⊥
def infinitePlaceIsReal_2 : Finset {v : InfinitePlace K // v.IsReal} :=
  Finset.univ.filter fun v => ∃ w : InfinitePlace M, w.comap (algebraMap K M) = v.1 ∧ w.IsComplex
def EmbeddingOfIsRealCondition (m : Ideal (𝓞 K)) (a : 𝓞 K) : Prop :=
  a ≠ 0 ∧ a - 1 ∈ m ∧ ∀ v ∈ infinitePlaceIsReal_2 K M, 0 < embedding_of_isReal v.2 (a : K)
def IdealIsCoprimeCondition (m I J : Ideal (𝓞 K)) : Prop :=
  ∃ (a b : 𝓞 K) (A B : Ideal (𝓞 M)), EmbeddingOfIsRealCondition K M m a ∧ EmbeddingOfIsRealCondition K M m b ∧ A ≠ ⊥ ∧ B ≠ ⊥ ∧
    IsCoprime A (m.map (algebraMap (𝓞 K) (𝓞 M))) ∧ IsCoprime B (m.map (algebraMap (𝓞 K) (𝓞 M))) ∧
    Ideal.span {a} * Ideal.relNorm (𝓞 K) A * I = Ideal.span {b} * Ideal.relNorm (𝓞 K) B * J
def IsCommMonObjPointConditionCondition (m : Ideal (𝓞 K)) : Type _ := {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I m}
def cardQuotInProof (m : Ideal (𝓞 K)) : ℕ :=
  Nat.card (Quot fun I J : IsCommMonObjPointConditionCondition K m => IdealIsCoprimeCondition K M m I.1 J.1)
def NumberFieldIsGaloisCondition_5 : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M],
    IsCyclic Gal(M/K) → ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧
      (∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔ IdealIsMaximalCondition K M p)) ∧
      ∀ m : Ideal (𝓞 K), m ≠ ⊥ → m ≤ m₀ → Module.finrank K M ≤ cardQuotInProof K M m
end
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/KummerIndexBounds/LocalIndex.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
noncomputable section
open scoped Classical
variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
def hqGrp_20 (p : Ideal (𝓞 K)) (k : ℕ) : Subgroup Kˣ :=
  Subgroup.closure {a | ∃ x y : 𝓞 K, x ∉ p ∧ y ∉ p ∧ (a : K) * (y : K) = (x : K) ∧ x - y ∈ p ^ k}
def hqGrp_48 : Subgroup Kˣ := (Units.map (Algebra.norm K : M →* K)).range
def localIndexImpl (p : Ideal (𝓞 K)) (k : ℕ) : ℕ := (hqGrp_20 K p k ⊔ hqGrp_48 K M).index
def hqGrp_57 : Subgroup Kˣ :=
  Subgroup.closure {a | ∀ v ∈ infinitePlaceIsReal_2 K M, 0 < embedding_of_isReal v.2 (a : K)}
def subgroupInProof_31 (S : Finset (Ideal (𝓞 K))) : Subgroup Kˣ :=
  ⨅ (q : Ideal (𝓞 K)) (_ : q.IsMaximal ∧ q ∉ S), hqGrp_20 K q 0
def subgroupInProof_39 (S : Finset (Ideal (𝓞 K))) (k : Ideal (𝓞 K) → ℕ) : Subgroup Kˣ :=
  hqGrp_57 K M ⊓ ⨅ p ∈ S, (hqGrp_20 K p (k p) ⊔ hqGrp_48 K M)
def cardIdeal (p : Ideal (𝓞 K)) : ℕ :=
  Nat.card {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p}
def IdealSpanCondition_4 (F : Type) [Field F] [NumberField F] (P : Ideal (𝓞 F) → Prop) : Prop :=
  ∀ I : Ideal (𝓞 F), I ≠ ⊥ → ∃ (J : Ideal (𝓞 F)) (a b : 𝓞 F), a ≠ 0 ∧ b ≠ 0 ∧ J ≠ ⊥ ∧
    Ideal.span {a} * I = Ideal.span {b} * J ∧ ∀ Q : Ideal (𝓞 F), Q.IsMaximal → J ≤ Q → P Q
def finInf (m p : Ideal (𝓞 K)) : ℕ :=
  Multiset.count p (UniqueFactorizationMonoid.normalizedFactors m)
def valueEqZero_7 (m : Ideal (𝓞 K)) : Finset (Ideal (𝓞 K)) :=
  (UniqueFactorizationMonoid.normalizedFactors m).toFinset
end
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/KummerIndexBounds/IndexIdentity.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
theorem indexIdentity_3 {G ι : Type*} [CommGroup G] (s : Finset ι) (H : ι → Subgroup G)
    (hsurj : ∀ g : ι → G, ∃ x : G, ∀ i ∈ s, x * (g i)⁻¹ ∈ H i) :
    (⨅ i ∈ s, H i).index = ∏ i ∈ s, (H i).index := by
  classical
  let φ : G →* ((i : s) → G ⧸ H i) := MonoidHom.pi (fun i => QuotientGroup.mk' (H i))
  have hkerImpl : φ.ker = ⨅ i ∈ s, H i := by
    ext x
    simp only [MonoidHom.mem_ker, φ, funext_iff, MonoidHom.pi_apply, Pi.one_apply,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_iInf, Subtype.forall]
  have hs : Function.Surjective φ := by
    intro y
    obtain ⟨x, hx⟩ := hsurj (fun i => if h : i ∈ s then (y ⟨i, h⟩).out else 1)
    refine ⟨x, funext fun i => ?_⟩
    have h1 := hx i.1 i.2
    rw [dite_cond_eq_true (eq_true i.2)] at h1
    have e : (QuotientGroup.mk x : G ⧸ H i) =
        QuotientGroup.mk (x * ((y ⟨i.1, i.2⟩).out)⁻¹) * QuotientGroup.mk ((y ⟨i.1, i.2⟩).out) := by
      rw [← QuotientGroup.mk_mul, inv_mul_cancel_right]
    show (QuotientGroup.mk x : G ⧸ H i) = y i
    rw [e, (QuotientGroup.eq_one_iff _).2 h1, one_mul]
    exact Quotient.out_eq _
  rw [← hkerImpl, Subgroup.index,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hs).toEquiv, Nat.card_pi]
  exact Finset.prod_coe_sort s (fun i => Nat.card (G ⧸ H i))
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/KummerIndexBounds/EmbeddingOfIsRealIff.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
theorem powIff (p : Ideal (𝓞 K)) [p.IsPrime] (k : ℕ) (a : Kˣ) :
    a ∈ hqGrp_20 K p k ↔
      ∃ x y : 𝓞 K, x ∉ p ∧ y ∉ p ∧ (a : K) * (y : K) = (x : K) ∧ x - y ∈ p ^ k := by
  unfold hqGrp_20
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one =>
      refine ⟨1, 1, ?_, ?_, by simp, by simp⟩ <;>
        exact (Ideal.ne_top_iff_one p).1 (Ideal.IsPrime.ne_top ‹_›)
    | mul a b _ _ iha ihb =>
      obtain ⟨x, y, hx, hy, he, hm⟩ := iha
      obtain ⟨x', y', hx', hy', heImpl, hm'⟩ := ihb
      refine ⟨x * x', y * y', fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hx hx',
        fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hy hy', ?_, ?_⟩
      · calc ((a * b : Kˣ) : K) * ((y * y' : 𝓞 K) : K) = ((a : K) * (y : K)) * ((b : K) * (y' : K)) := by
              push_cast; ring
          _ = ((x * x' : 𝓞 K) : K) := by rw [he, heImpl]; push_cast; ring
      · have e : x * x' - y * y' = x * (x' - y') + y' * (x - y) := by ring
        rw [e]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hm') (Ideal.mul_mem_left _ _ hm)
    | inv a _ iha =>
      obtain ⟨x, y, hx, hy, he, hm⟩ := iha
      refine ⟨y, x, hy, hx, ?_, ?_⟩
      · rw [← he, Units.val_inv_eq_inv_val, ← mul_assoc, inv_mul_cancel₀ a.ne_zero, one_mul]
      · have := neg_mem hm
        rwa [neg_sub] at this
  · intro h
    exact Subgroup.subset_closure h
theorem unfoldSubgroupLe (p : Ideal (𝓞 K)) [p.IsPrime] {k k' : ℕ} (h : k ≤ k') :
    hqGrp_20 K p k' ≤ hqGrp_20 K p k := by
  unfold hqGrp_20
  apply Subgroup.closure_mono
  rintro a ⟨x, y, hx, hy, he, hm⟩
  exact ⟨x, y, hx, hy, he, Ideal.pow_le_pow_right h hm⟩
theorem embeddingOfIsRealIff (a : Kˣ) :
    a ∈ hqGrp_57 K M ↔ ∀ v ∈ infinitePlaceIsReal_2 K M, 0 < embedding_of_isReal v.2 (a : K) := by
  unfold hqGrp_57
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => intro v _; simp
    | mul a b _ _ iha ihb =>
      intro v hvImpl
      rw [Units.val_mul, map_mul]
      exact mul_pos (iha v hvImpl) (ihb v hvImpl)
    | inv a _ iha =>
      intro v hvImpl
      rw [Units.val_inv_eq_inv_val, map_inv₀]
      exact inv_pos.mpr (iha v hvImpl)
  · intro h
    exact Subgroup.subset_closure h
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/KummerIndexBounds/TendstoIdentity.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private lemma mulPos_16 {a b c : ℝ} (h1 : 0 < a * b) (h2 : 0 < b * c) : 0 < a * c := by
  by_contra h
  push Not at h
  nlinarith [mul_pos h1 h2, mul_self_nonneg b]
private lemma mulPos_19 {x y : ℝ} (h : |y - x| < |y|) : 0 < x * y := by
  rcases lt_trichotomy y 0 with hy | hy | hy
  · rw [abs_of_neg hy] at h
    have h' := abs_lt.1 h
    nlinarith [h'.1, h'.2]
  · subst hy
    simp at h
    exact absurd h (not_lt.2 (abs_nonneg _))
  · rw [abs_of_pos hy] at h
    have h' := abs_lt.1 h
    nlinarith [h'.1, h'.2]
private lemma infinitePlaceLtEmbeddingOfIsReal_2 (z : InfinitePlace K → K) (hz : ∀ v, z v ≠ 0) :
    ∃ t : K, ∀ v : {v : InfinitePlace K // v.IsReal},
      0 < embedding_of_isReal v.2 t * embedding_of_isReal v.2 (z v) := by
  obtain ⟨v₀, hv₀⟩ := Finite.exists_min (fun v : InfinitePlace K => v (z v))
  have hr : 0 < v₀ (z v₀) := v₀.pos_iff.2 (hz v₀)
  obtain ⟨t, ht⟩ := Metric.denseRange_iff.1 (denseRange_algebraMap_pi K)
    (fun v => WithAbs.toAbs v.1 (z v)) _ hr
  refine ⟨t, fun v => ?_⟩
  have h1 := (dist_le_pi_dist _ _ v.1).trans_lt ht
  have h2 : v.1 (z v.1 - t) < v.1 (z v.1) := by
    have e : dist (WithAbs.toAbs v.1.1 (z v.1))
        ((algebraMap K ((w : InfinitePlace K) → WithAbs w.1) t) v.1) = v.1 (z v.1 - t) := by
      rw [dist_eq_norm]
      exact WithAbs.norm_toAbs_eq _ _
    rw [e] at h1
    exact h1.trans_le (hv₀ v.1)
  rw [← norm_embedding_of_isReal v.2, ← norm_embedding_of_isReal v.2, map_sub,
    Real.norm_eq_abs, Real.norm_eq_abs] at h2
  exact mulPos_19 h2
private lemma infinitePlaceLtEmbeddingOfIsReal (z : InfinitePlace K → K) (hz : ∀ v, z v ≠ 0) :
    ∃ t : 𝓞 K, ∀ v : {v : InfinitePlace K // v.IsReal},
      0 < embedding_of_isReal v.2 (algebraMap (𝓞 K) K t) * embedding_of_isReal v.2 (z v) := by
  obtain ⟨t, ht⟩ := infinitePlaceLtEmbeddingOfIsReal_2 z hz
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) t
  have hy0 : algebraMap (𝓞 K) K y ≠ 0 := fun h =>
    nonZeroDivisors.ne_zero hy ((IsFractionRing.injective (𝓞 K) K) (by rw [h, map_zero]))
  refine ⟨x * y, fun v => ?_⟩
  have hNeInProof : embedding_of_isReal v.2 (algebraMap (𝓞 K) K y) ≠ 0 := (map_ne_zero _).2 hy0
  have hsq : 0 < embedding_of_isReal v.2 (algebraMap (𝓞 K) K y) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hNeInProof))
  have e : algebraMap (𝓞 K) K (x * y) =
      (algebraMap (𝓞 K) K x / algebraMap (𝓞 K) K y) * (algebraMap (𝓞 K) K y) ^ 2 := by
    rw [map_mul]
    field_simp
  rw [e, map_mul, map_pow, mul_right_comm]
  exact mul_pos (ht v) hsq
private lemma powIdentity_564 (p : Ideal (𝓞 K)) [hp : p.IsMaximal] (k : ℕ) (c : 𝓞 K)
    (hc : c ≠ 0) :
    ∃ n : ℕ, ∀ X : 𝓞 K, X - c ∈ p ^ n →
      ∃ x y : 𝓞 K, x ∉ p ∧ y ∉ p ∧ X * y = c * x ∧ x - y ∈ p ^ k := by
  have hspanImpl : Ideal.span {c} ≠ 0 := by
    rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  have hpu : ¬ IsUnit p := by
    rw [Ideal.isUnit_iff]
    exact hp.ne_top
  obtain ⟨v, J, hJImpl, hcJ⟩ := WfDvdMonoid.max_power_factor' hspanImpl hpu
  rw [Ideal.dvd_iff_le, SetLike.not_le_iff_exists] at hJImpl
  obtain ⟨z, hzJ, hPowEqPolynomial_2⟩ := hJImpl
  refine ⟨v + (k + 1), fun X hX => ?_⟩
  rw [pow_add] at hX
  have hmem : z * (X - c) ∈ Ideal.span {c} * p ^ (k + 1) := by
    have e : Ideal.span {c} * p ^ (k + 1) = J * (p ^ v * p ^ (k + 1)) := by
      rw [hcJ]
      ring
    rw [e]
    exact Ideal.mul_mem_mul hzJ hX
  obtain ⟨f, hf, hfe⟩ := Ideal.mem_span_singleton_mul.1 hmem
  have hfp : f ∈ p := Ideal.pow_le_self (Nat.succ_ne_zero k) hf
  refine ⟨z + f, z, fun h => hPowEqPolynomial_2 ((Ideal.add_mem_iff_left p hfp).1 h), hPowEqPolynomial_2, ?_, ?_⟩
  · linear_combination -hfe
  · rw [add_sub_cancel_left]
    exact Ideal.pow_le_pow_right (Nat.le_succ k) hf
private lemma mulMembership_48 (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (k : Ideal (𝓞 K) → ℕ) (a : Ideal (𝓞 K) → Kˣ) :
    ∃ b : Kˣ, ∀ p ∈ S, b * (a p)⁻¹ ∈ hqGrp_20 K p (k p) := by
  have hp0 : ∀ p ∈ S, p ≠ ⊥ := fun p hp =>
    haveI := hS p hp
    (Ideal.bot_lt_of_maximal p (RingOfIntegers.not_isField K)).ne'
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 K)) S
    (fun p => (a p : K))
  choose! c hc using fun p (hp : p ∈ S) => RingHom.mem_rangeS.1 (hD p hp)
  have algebraMapInProof_152 : algebraMap (𝓞 K) K D ≠ 0 := fun h =>
    nonZeroDivisors.ne_zero D.2 ((IsFractionRing.injective (𝓞 K) K) (by rw [h, map_zero]))
  have hcKImpl : ∀ p ∈ S, algebraMap (𝓞 K) K (c p) = algebraMap (𝓞 K) K D * (a p : K) :=
    fun p hp => by rw [hc p hp, Algebra.smul_def]
  have hc0 : ∀ p ∈ S, c p ≠ 0 := fun p hp h => by
    have := hcKImpl p hp
    rw [h, map_zero] at this
    exact mul_ne_zero algebraMapInProof_152 (a p).ne_zero this.symm
  have hloc : ∀ p ∈ S, ∃ n : ℕ, ∀ X : 𝓞 K, X - c p ∈ p ^ n →
      ∃ x y : 𝓞 K, x ∉ p ∧ y ∉ p ∧ X * y = c p * x ∧ x - y ∈ p ^ k p := fun p hp =>
    haveI := hS p hp
    powIdentity_564 p (k p) (c p) (hc0 p hp)
  choose! n hn using hloc
  obtain ⟨X, hX⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) id n
    (fun p hp => Ideal.prime_of_isPrime (hp0 p hp) (hS p hp).isPrime)
    (fun i _ j _ hij => hij) (fun p => c p.1)
  by_cases hClosedBallMembership : X = 0
  · refine ⟨1, fun p hp => ?_⟩
    exfalso
    obtain ⟨x, y, hx, hy, hxy, -⟩ := hn p hp X (hX p hp)
    rw [hClosedBallMembership, zero_mul, eq_comm, mul_eq_zero] at hxy
    rcases hxy with h | h
    · exact hc0 p hp h
    · exact hx (h ▸ p.zero_mem)
  · have uniformPoints_20 : algebraMap (𝓞 K) K X ≠ 0 := fun h =>
      hClosedBallMembership ((IsFractionRing.injective (𝓞 K) K) (by rw [h, map_zero]))
    refine ⟨Units.mk0 _ (div_ne_zero uniformPoints_20 algebraMapInProof_152), fun p hp => ?_⟩
    obtain ⟨x, y, hx, hy, hxy, hk⟩ := hn p hp X (hX p hp)
    apply Subgroup.subset_closure
    refine ⟨x, y, hx, hy, ?_, hk⟩
    have e := congrArg (algebraMap (𝓞 K) K) hxy
    rw [map_mul, map_mul, hcKImpl p hp] at e
    have hap := (a p).ne_zero
    show algebraMap (𝓞 K) K X / algebraMap (𝓞 K) K D * ((a p)⁻¹ : Kˣ) * algebraMap (𝓞 K) K y =
      algebraMap (𝓞 K) K x
    rw [Units.val_inv_eq_inv_val]
    field_simp
    linear_combination e
theorem tendstoIdentity (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (k : Ideal (𝓞 K) → ℕ) (a : Ideal (𝓞 K) → Kˣ) (s : {v : InfinitePlace K // v.IsReal} → Kˣ) :
    ∃ b : Kˣ, (∀ p ∈ S, b * (a p)⁻¹ ∈ hqGrp_20 K p (k p)) ∧
      ∀ v : {v : InfinitePlace K // v.IsReal},
        (0 < embedding_of_isReal v.2 (b : K) ↔ 0 < embedding_of_isReal v.2 (s v : K)) := by
  classical
  have hp0 : ∀ p ∈ S, p ≠ ⊥ := fun p hp =>
    haveI := hS p hp
    (Ideal.bot_lt_of_maximal p (RingOfIntegers.not_isField K)).ne'
  obtain ⟨B, hB⟩ := mulMembership_48 S hS k a
  let z : InfinitePlace K → K := fun v => if h : v.IsReal then (s ⟨v, h⟩ : K) / (B : K) else 1
  have hz : ∀ v, z v ≠ 0 := by
    intro v
    simp only [z]
    split_ifs
    · exact div_ne_zero (s _).ne_zero B.ne_zero
    · exact one_ne_zero
  obtain ⟨t, ht⟩ := infinitePlaceLtEmbeddingOfIsReal z hz
  set N : ℕ := ∏ q ∈ S, Ideal.absNorm (q ^ (k q + 1)) with hXIdentity_2
  have inlInr : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun q hq => by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact pow_ne_zero _ (hp0 q hq)
  have hIdealIdentity_22 : ∀ p ∈ S, (N : 𝓞 K) ∈ p ^ (k p + 1) := fun p hp => by
    rw [hXIdentity_2, Nat.cast_prod]
    exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ hp) (Ideal.absNorm_mem _)
  have hσ : ∀ v : {v : InfinitePlace K // v.IsReal},
      embedding_of_isReal v.2 (algebraMap (𝓞 K) K t) ≠ 0 := fun v h => by
    have := ht v
    rw [h, zero_mul] at this
    exact lt_irrefl _ this
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero inlInr
  have logHeightLeFinrank : ∀ᶠ m : ℕ in Filter.atTop, ∀ v : {v : InfinitePlace K // v.IsReal},
      1 < (m : ℝ) * N * |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)| := by
    rw [Filter.eventually_all]
    intro v
    have hpos : 0 < (N : ℝ) * |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)| :=
      mul_pos hNpos (abs_pos.2 (hσ v))
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((N : ℝ) * |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)|)⁻¹
    refine Filter.eventually_atTop.2 ⟨m₀, fun m hm => ?_⟩
    have hlt : ((N : ℝ) * |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)|)⁻¹ < m :=
      hm₀.trans_le (by exact_mod_cast hm)
    calc (1 : ℝ) = ((N : ℝ) * |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)|)⁻¹ *
          ((N : ℝ) * |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)|) :=
          (inv_mul_cancel₀ hpos.ne').symm
      _ < m * ((N : ℝ) * |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)|) :=
          mul_lt_mul_of_pos_right hlt hpos
      _ = m * N * |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)| := by ring
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 logHeightLeFinrank
  have key : ∃ m : ℕ, (∀ v : {v : InfinitePlace K // v.IsReal},
      1 < (m : ℝ) * N * |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)|) ∧
      (1 + (N : 𝓞 K) * m * t) ≠ 0 := by
    by_cases h : (1 + (N : 𝓞 K) * m₀ * t) = 0
    · refine ⟨2 * m₀, hm₀ _ (by omega), fun h2 => ?_⟩
      have e : (1 : 𝓞 K) + N * ((2 * m₀ : ℕ) : 𝓞 K) * t = 2 * (1 + N * m₀ * t) - 1 := by
        push_cast
        ring
      rw [e, h] at h2
      simp at h2
    · exact ⟨m₀, hm₀ _ le_rfl, h⟩
  obtain ⟨m, hm, hw0⟩ := key
  set w : 𝓞 K := 1 + (N : 𝓞 K) * m * t with hw
  have hwK : algebraMap (𝓞 K) K w ≠ 0 := fun h =>
    hw0 ((IsFractionRing.injective (𝓞 K) K) (by rw [h, map_zero]))
  refine ⟨B * Units.mk0 _ hwK, fun p hp => ?_, fun v => ?_⟩
  · have hw1 : w - 1 ∈ p ^ (k p + 1) := by
      have e : w - 1 = (N : 𝓞 K) * (m * t) := by
        rw [hw]
        ring
      rw [e]
      exact Ideal.mul_mem_right _ _ (hIdealIdentity_22 p hp)
    have hSubEqIdeal : w - 1 ∈ p := Ideal.pow_le_self (Nat.succ_ne_zero _) hw1
    have hIcoEqLeRfl : (1 : 𝓞 K) ∉ p := fun h => (hS p hp).ne_top ((Ideal.eq_top_iff_one _).2 h)
    have hwc : Units.mk0 _ hwK ∈ hqGrp_20 K p (k p) := by
      apply Subgroup.subset_closure
      refine ⟨w, 1, fun h => hIcoEqLeRfl ?_, hIcoEqLeRfl, ?_, Ideal.pow_le_pow_right (Nat.le_succ _) hw1⟩
      · have := p.sub_mem h hSubEqIdeal
        rwa [sub_sub_cancel] at this
      · show algebraMap (𝓞 K) K w * algebraMap (𝓞 K) K 1 = algebraMap (𝓞 K) K w
        rw [map_one, mul_one]
    rw [mul_comm B, mul_assoc]
    exact mul_mem hwc (hB p hp)
  · have algebraMapInProof_169 : embedding_of_isReal v.2 (algebraMap (𝓞 K) K w) =
        1 + N * m * embedding_of_isReal v.2 (algebraMap (𝓞 K) K t) := by
      rw [hw]
      simp
    have h1 : 0 < embedding_of_isReal v.2 (algebraMap (𝓞 K) K w) *
        embedding_of_isReal v.2 (algebraMap (𝓞 K) K t) := by
      rw [algebraMapInProof_169]
      have habs := abs_pos.2 (hσ v)
      have hq : (m : ℝ) * N * |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)| *
          |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)| =
          (m : ℝ) * N * (embedding_of_isReal v.2 (algebraMap (𝓞 K) K t) *
            embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)) := by
        rw [mul_assoc _ |_|, abs_mul_abs_self]
      nlinarith [mul_lt_mul_of_pos_right (hm v) habs,
        neg_abs_le (embedding_of_isReal v.2 (algebraMap (𝓞 K) K t))]
    have h2 := ht v
    have hzvImpl : z v.1 = (s v : K) / (B : K) := by
      simp [z, v.2]
    rw [hzvImpl, map_div₀] at h2
    have h3 := mulPos_16 h1 h2
    have hB0 : embedding_of_isReal v.2 (B : K) ≠ 0 := (map_ne_zero _).2 B.ne_zero
    apply pos_iff_pos_of_mul_pos
    have e : embedding_of_isReal v.2 ((B * Units.mk0 _ hwK : Kˣ) : K) *
        embedding_of_isReal v.2 (s v : K) =
        embedding_of_isReal v.2 (B : K) ^ 2 * (embedding_of_isReal v.2 (algebraMap (𝓞 K) K w) *
          (embedding_of_isReal v.2 (s v : K) / embedding_of_isReal v.2 (B : K))) := by
      rw [Units.val_mul, Units.val_mk0, map_mul]
      field_simp
    rw [e]
    exact mul_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hB0))) h3
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/KummerIndexBounds/SubgroupEqCard.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private lemma mulIdentity_1013 (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (if 0 < x * y then (1 : ℤˣ) else -1) =
      (if 0 < x then (1 : ℤˣ) else -1) * (if 0 < y then (1 : ℤˣ) else -1) := by
  rcases hx.lt_or_gt with hx | hx <;> rcases hy.lt_or_gt with hy | hy
  · rw [if_pos (mul_pos_of_neg_of_neg hx hy), if_neg (not_lt.mpr hx.le), if_neg (not_lt.mpr hy.le)]
    decide
  · rw [if_neg (not_lt.mpr (mul_neg_of_neg_of_pos hx hy).le), if_neg (not_lt.mpr hx.le),
      if_pos hy]
    decide
  · rw [if_neg (not_lt.mpr (mul_neg_of_pos_of_neg hx hy).le), if_pos hx,
      if_neg (not_lt.mpr hy.le)]
    decide
  · rw [if_pos (mul_pos hx hy), if_pos hx, if_pos hy]
    decide
private noncomputable def toFunEmbeddingOfIsReal (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] : Kˣ →* (↥(infinitePlaceIsReal_2 K M) → ℤˣ) where
  toFun a v := if 0 < embedding_of_isReal v.1.2 (a : K) then 1 else -1
  map_one' := by
    funext v
    simp
  map_mul' a b := by
    funext v
    simp only [Units.val_mul, map_mul, Pi.mul_apply]
    exact mulIdentity_1013 _ _ (by simp) (by simp)
omit [IsGalois K M] in
private lemma embeddingOfIsRealIdentity_2 (a : Kˣ) (v : ↥(infinitePlaceIsReal_2 K M)) :
    toFunEmbeddingOfIsReal K M a v = if 0 < embedding_of_isReal v.1.2 (a : K) then 1 else -1 := rfl
private lemma kerEqSubgroup_2 : (toFunEmbeddingOfIsReal K M).ker = hqGrp_57 K M := by
  ext a
  rw [MonoidHom.mem_ker, embeddingOfIsRealIff, funext_iff]
  constructor
  · intro h v hvImpl
    have := h ⟨v, hvImpl⟩
    rw [embeddingOfIsRealIdentity_2, Pi.one_apply] at this
    by_contra hc
    rw [if_neg hc] at this
    exact absurd this (by decide : (-1 : ℤˣ) ≠ 1)
  · intro h v
    rw [embeddingOfIsRealIdentity_2, Pi.one_apply, if_pos (h v.1 v.2)]
private lemma surjectiveInProof_56 : Function.Surjective (toFunEmbeddingOfIsReal K M) := by
  classical
  intro f
  let s : {v : InfinitePlace K // v.IsReal} → Kˣ := fun v =>
    if h : v ∈ infinitePlaceIsReal_2 K M then (if f ⟨v, h⟩ = 1 then 1 else -1) else 1
  obtain ⟨b, -, hb⟩ := tendstoIdentity (K := K) ∅ (by simp) (fun _ => 0) (fun _ => 1) s
  refine ⟨b, ?_⟩
  funext v
  rw [embeddingOfIsRealIdentity_2]
  have hsvImpl : s v.1 = if f v = 1 then 1 else -1 := by
    simp only [s, dif_pos v.2]
  have hb' := hb v.1
  rw [hsvImpl] at hb'
  rcases Int.units_eq_one_or (f v) with h1 | h1
  · rw [if_pos h1] at hb'
    rw [h1, if_pos (hb'.mpr (by simp))]
  · have hNeInProof : f v ≠ 1 := by rw [h1]; decide
    rw [if_neg hNeInProof] at hb'
    rw [h1, if_neg]
    rw [hb']
    simp
theorem subgroupEqCard : (hqGrp_57 K M).index = 2 ^ (infinitePlaceIsReal_2 K M).card := by
  rw [← kerEqSubgroup_2, Subgroup.index_ker,
    (MonoidHom.range_eq_top (f := toFunEmbeddingOfIsReal K M)).mpr surjectiveInProof_56, Subgroup.card_top,
    Nat.card_fun, Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int,
    Nat.card_eq_fintype_card, Fintype.card_coe]
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/KummerIndexBounds/LocalIndexLeIndex.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
theorem localIndexLeIndex (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (k : Ideal (𝓞 K) → ℕ) :
    (∏ p ∈ S, localIndexImpl K M p (k p)) * 2 ^ (infinitePlaceIsReal_2 K M).card ≤ (subgroupInProof_39 K M S k).index := by
  classical
  set H : Option (Ideal (𝓞 K)) → Subgroup Kˣ :=
    fun i => Option.elim i (hqGrp_57 K M) (fun p => hqGrp_20 K p (k p) ⊔ hqGrp_48 K M) with hH
  set e : Ideal (𝓞 K) ↪ Option (Ideal (𝓞 K)) := ⟨some, Option.some_injective _⟩ with he
  set s : Finset (Option (Ideal (𝓞 K))) := insert none (S.map e) with hs
  have hnone : none ∉ S.map e := by simp [he]
  have hinf : (⨅ i ∈ s, H i) = subgroupInProof_39 K M S k := by
    ext x
    simp [hs, he, hH, subgroupInProof_39, Subgroup.mem_iInf, Subgroup.mem_inf]
  have hsurj : ∀ g : Option (Ideal (𝓞 K)) → Kˣ, ∃ x : Kˣ, ∀ i ∈ s, x * (g i)⁻¹ ∈ H i := by
    intro g
    obtain ⟨b, hb1, hb2⟩ := tendstoIdentity S hS k (fun p => g (some p)) (fun _ => g none)
    refine ⟨b, ?_⟩
    intro i hi
    rcases i with _ | p
    · show b * (g none)⁻¹ ∈ hqGrp_57 K M
      rw [embeddingOfIsRealIff]
      intro v _
      have hvImpl := hb2 v
      have hbx : embedding_of_isReal v.2 (b : K) ≠ 0 :=
        (map_ne_zero _).mpr (Units.ne_zero b)
      have hgx : embedding_of_isReal v.2 ((g none : Kˣ) : K) ≠ 0 :=
        (map_ne_zero _).mpr (Units.ne_zero _)
      rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, ← div_eq_mul_inv, div_pos_iff]
      rcases lt_or_gt_of_ne hgx with hg | hg
      · right
        refine ⟨?_, hg⟩
        rcases lt_or_gt_of_ne hbx with h | h
        · exact h
        · exact absurd (hvImpl.mp h) (not_lt.mpr hg.le)
      · left
        exact ⟨hvImpl.mpr hg, hg⟩
    · have hp : p ∈ S := by simpa [hs, he] using hi
      exact Subgroup.mem_sup_left (hb1 p hp)
  have hidx := indexIdentity_3 s H hsurj
  rw [hinf, hs, Finset.prod_insert hnone, Finset.prod_map] at hidx
  rw [hidx]
  have h0 : (H none).index = 2 ^ (infinitePlaceIsReal_2 K M).card := subgroupEqCard
  rw [h0, mul_comm]
  apply le_of_eq
  congr 1
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/RelNormSpanSingletonMulSpanSingleton.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace AlgebraMapCondition_5
open NumberField NumberField.InfinitePlace Filter Topology
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}
theorem oneNeZeroInProof_4 (m : Ideal (𝓞 K)) : EmbeddingOfIsRealCondition K M m 1 := by
  refine ⟨one_ne_zero, by simp, fun v _ => ?_⟩
  simp
theorem EmbeddingOfIsRealCondition.mul {a b : 𝓞 K} (ha : EmbeddingOfIsRealCondition K M m a) (hb : EmbeddingOfIsRealCondition K M m b) :
    EmbeddingOfIsRealCondition K M m (a * b) := by
  obtain ⟨ha0, ha1Impl, hBMembershipEqLtOfLtOfLe⟩ := ha
  obtain ⟨hb0Impl, hb1, hNormEqLtOfLeOfLt_2⟩ := hb
  refine ⟨mul_ne_zero ha0 hb0Impl, ?_, fun v hvImpl => ?_⟩
  · have e : a * b - 1 = (a - 1) * b + (b - 1) := by ring
    rw [e]
    exact add_mem (Ideal.mul_mem_right _ _ ha1Impl) hb1
  · have := mul_pos (hBMembershipEqLtOfLtOfLe v hvImpl) (hNormEqLtOfLeOfLt_2 v hvImpl)
    simpa [map_mul] using this
theorem topNeBotIdeal (I : Ideal (𝓞 K)) : IdealIsCoprimeCondition K M m I I := by
  refine ⟨1, 1, ⊤, ⊤, oneNeZeroInProof_4 m, oneNeZeroInProof_4 m, top_ne_bot, top_ne_bot, ?_, ?_, rfl⟩ <;>
  · rw [← Ideal.one_eq_top]; exact isCoprime_one_left
theorem relNormInProof {I J : Ideal (𝓞 K)} (h : IdealIsCoprimeCondition K M m I J) : IdealIsCoprimeCondition K M m J I := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, hCNotMemAdjoin, hCBound_2, he⟩ := h
  exact ⟨b, a, B, A, hb, ha, hB, hA, hCBound_2, hCNotMemAdjoin, he.symm⟩
theorem heMulNeZero {I J L : Ideal (𝓞 K)} (h₁ : IdealIsCoprimeCondition K M m I J)
    (h₂ : IdealIsCoprimeCondition K M m J L) : IdealIsCoprimeCondition K M m I L := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, hCNotMemAdjoin, hCBound_2, he⟩ := h₁
  obtain ⟨c, d, C, D, hc, hd, hC, hD, hcCImpl, hComputableGt, heImpl⟩ := h₂
  refine ⟨a * c, b * d, A * C, B * D, EmbeddingOfIsRealCondition.mul ha hc, EmbeddingOfIsRealCondition.mul hb hd, mul_ne_zero hA hC, mul_ne_zero hB hD,
    hCNotMemAdjoin.mul_left hcCImpl, hCBound_2.mul_left hComputableGt, ?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
    map_mul, map_mul]
  calc Ideal.span {a} * Ideal.span {c} * (Ideal.relNorm (𝓞 K) A * Ideal.relNorm (𝓞 K) C) * I
      = (Ideal.span {a} * Ideal.relNorm (𝓞 K) A * I) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C) := by
        ring
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B * J) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C) := by
        rw [he]
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C * J) := by
        ring
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B) * (Ideal.span {d} * Ideal.relNorm (𝓞 K) D * L) := by
        rw [heImpl]
    _ = Ideal.span {b} * Ideal.span {d} * (Ideal.relNorm (𝓞 K) B * Ideal.relNorm (𝓞 K) D) * L := by
        ring
theorem heMulNeZero_2 {I J I' J' : Ideal (𝓞 K)} (h : IdealIsCoprimeCondition K M m I J)
    (h' : IdealIsCoprimeCondition K M m I' J') : IdealIsCoprimeCondition K M m (I * I') (J * J') := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, hCNotMemAdjoin, hCBound_2, he⟩ := h
  obtain ⟨c, d, C, D, hc, hd, hC, hD, hcCImpl, hComputableGt, heImpl⟩ := h'
  refine ⟨a * c, b * d, A * C, B * D, EmbeddingOfIsRealCondition.mul ha hc, EmbeddingOfIsRealCondition.mul hb hd, mul_ne_zero hA hC, mul_ne_zero hB hD,
    hCNotMemAdjoin.mul_left hcCImpl, hCBound_2.mul_left hComputableGt, ?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
    map_mul, map_mul]
  calc Ideal.span {a} * Ideal.span {c} * (Ideal.relNorm (𝓞 K) A * Ideal.relNorm (𝓞 K) C) * (I * I')
      = (Ideal.span {a} * Ideal.relNorm (𝓞 K) A * I) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C * I') := by
        ring
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B * J) * (Ideal.span {d} * Ideal.relNorm (𝓞 K) D * J') := by
        rw [he, heImpl]
    _ = Ideal.span {b} * Ideal.span {d} * (Ideal.relNorm (𝓞 K) B * Ideal.relNorm (𝓞 K) D) * (J * J') := by
        ring
theorem mulAssocMulRightCancel {I J L : Ideal (𝓞 K)} (hL : L ≠ ⊥)
    (h : IdealIsCoprimeCondition K M m (I * L) (J * L)) : IdealIsCoprimeCondition K M m I J := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, hCNotMemAdjoin, hCBound_2, he⟩ := h
  refine ⟨a, b, A, B, ha, hb, hA, hB, hCNotMemAdjoin, hCBound_2, ?_⟩
  rw [← mul_assoc, ← mul_assoc] at he
  exact mul_right_cancel₀ hL he
theorem mulNeIsCoprime {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) (hJImpl : J ≠ ⊥ ∧ IsCoprime J m) :
    I * J ≠ ⊥ ∧ IsCoprime (I * J) m :=
  ⟨mul_ne_zero hI.1 hJImpl.1, hI.2.mul_left hJImpl.2⟩
theorem idealNeIsCoprime (m : Ideal (𝓞 K)) : (⊤ : Ideal (𝓞 K)) ≠ ⊥ ∧ IsCoprime (⊤ : Ideal (𝓞 K)) m := by
  refine ⟨top_ne_bot, ?_⟩
  rw [← Ideal.one_eq_top]
  exact isCoprime_one_left
theorem idealNeIsCoprime_2 {a : 𝓞 K} (ha : a ≠ 0) (h1 : a - 1 ∈ m) :
    Ideal.span {a} ≠ ⊥ ∧ IsCoprime (Ideal.span {a}) m := by
  refine ⟨by simpa [Ideal.span_singleton_eq_bot] using ha, ?_⟩
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
  have e : (1 : 𝓞 K) = a + -(a - 1) := by ring
  rw [e]
  exact Submodule.mem_sup.mpr ⟨a, Ideal.mem_span_singleton_self a, -(a - 1), m.neg_mem h1, rfl⟩
end AlgebraMapCondition_5
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/QuotientCarrier.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace AlgebraMapCondition_5
open NumberField NumberField.InfinitePlace Filter Topology
variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] (m : Ideal (𝓞 K))
def submonoidIdeal : Submonoid (Ideal (𝓞 K)) where
  carrier := {I | I ≠ ⊥ ∧ IsCoprime I m}
  mul_mem' := fun ha hb => mulNeIsCoprime ha hb
  one_mem' := by
    rw [Ideal.one_eq_top]
    exact idealNeIsCoprime m
def conSubmonoidIdeal : Con (submonoidIdeal K m) where
  r I J := IdealIsCoprimeCondition K M m I.1 J.1
  iseqv := ⟨fun I => topNeBotIdeal I.1, fun h => relNormInProof h,
    fun h₁ h₂ => heMulNeZero h₁ h₂⟩
  mul' := fun h h' => heMulNeZero_2 h h'
abbrev QuotientCarrier : Type := (conSubmonoidIdeal K M m).Quotient
variable {K M m}
def quotientCarrier_3 {I : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) : QuotientCarrier K M m :=
  (conSubmonoidIdeal K M m).mk' ⟨I, hI⟩
variable (K M m) in
theorem cardIdentity_23 : Nat.card (QuotientCarrier K M m) = cardQuotInProof K M m := by
  unfold cardQuotInProof
  symm
  apply Nat.card_congr
  exact Quot.congr
    { toFun := fun I => ⟨I.1, I.2⟩
      invFun := fun I => ⟨I.1, I.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } (fun _ _ => Iff.rfl)
variable (K M m) in
theorem isCancelMulQuotientCarrier : IsCancelMul (QuotientCarrier K M m) := by
  have hl : ∀ a b c : QuotientCarrier K M m, a * b = a * c → b = c := by
    intro a b c
    induction a using Con.induction_on with
    | H x =>
    induction b using Con.induction_on with
    | H y =>
    induction c using Con.induction_on with
    | H z =>
    intro h
    rw [← Con.coe_mul, ← Con.coe_mul, Con.eq] at h
    rw [Con.eq]
    have h' : IdealIsCoprimeCondition K M m (y.1 * x.1) (z.1 * x.1) := by
      rw [mul_comm y.1, mul_comm z.1]
      exact h
    exact mulAssocMulRightCancel x.2.1 h'
  exact
    { mul_left_cancel := fun a b c h => hl a b c h
      mul_right_cancel := fun a b c h => by
        have h' : a * b = a * c := by
          rw [mul_comm a b, mul_comm a c]
          exact h
        exact hl a b c h' }
theorem quotientCarrier_5 {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) (hJImpl : J ≠ ⊥ ∧ IsCoprime J m) :
    quotientCarrier_3 (M := M) hI = quotientCarrier_3 hJImpl ↔ IdealIsCoprimeCondition K M m I J := by
  exact (conSubmonoidIdeal K M m).eq
theorem quotientCarrier_4 {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) (hJImpl : J ≠ ⊥ ∧ IsCoprime J m) :
    quotientCarrier_3 (M := M) (mulNeIsCoprime hI hJImpl) = quotientCarrier_3 hI * quotientCarrier_3 hJImpl := by
  unfold quotientCarrier_3
  rw [← map_mul]
  rfl
theorem quotientCarrier_2 : quotientCarrier_3 (M := M) (idealNeIsCoprime m) = 1 := by
  unfold quotientCarrier_3
  rw [← map_one ((conSubmonoidIdeal K M m).mk')]
  congr 1
  exact Subtype.ext Ideal.one_eq_top.symm
theorem quotientCarrierEqX (x : QuotientCarrier K M m) :
    ∃ (I : Ideal (𝓞 K)) (hI : I ≠ ⊥ ∧ IsCoprime I m), quotientCarrier_3 hI = x := by
  obtain ⟨y, hy⟩ := Con.mk'_surjective x
  exact ⟨y.1, y.2, hy⟩
end AlgebraMapCondition_5
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/ValuePos.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private lemma quotInProof_3 {α β : Type} [Finite β] (r : α → α → Prop) (f : α → β)
    (h : ∀ a b, f a = f b → r a b) : Finite (Quot r) := by
  classical
  let g : Set.range f → Quot r := fun y => Quot.mk r y.2.choose
  refine Finite.of_surjective g ?_
  intro q
  induction q using Quot.ind with
  | mk a =>
    refine ⟨⟨f a, a, rfl⟩, ?_⟩
    have hs : f (⟨f a, a, rfl⟩ : Set.range f).2.choose = f a :=
      (⟨f a, a, rfl⟩ : Set.range f).2.choose_spec
    exact Quot.sound (h _ _ hs)
private lemma jNeIsCoprime (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (c : ClassGroup (𝓞 K)) :
    ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧ IsCoprime J m ∧
      ∀ (I : Ideal (𝓞 K)) (hI : I ∈ (Ideal (𝓞 K))⁰), ClassGroup.mk0 ⟨I, hI⟩ = c →
        (I * J).IsPrincipal := by
  obtain ⟨R, rfl⟩ := ClassGroup.mk0_surjective c
  have hR : (R : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero R
  have key : ∃ y : 𝓞 K, y ≠ 0 ∧ y ∈ (R : Ideal (𝓞 K)) ∧
      (m = ⊤ ∨ (R : Ideal (𝓞 K)) * m ⊔ Ideal.span {y} = R) := by
    by_cases hmt : m = ⊤
    · obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hR
      exact ⟨y, hy0, hy, Or.inl hmt⟩
    · obtain ⟨y, hy⟩ := IsDedekindDomain.exists_sup_span_eq
        (Ideal.mul_le_left : (R : Ideal (𝓞 K)) * m ≤ R) (mul_ne_zero hR hm)
      have hyR : y ∈ (R : Ideal (𝓞 K)) :=
        hy ▸ (le_sup_right : Ideal.span {y} ≤ _) (Ideal.mem_span_singleton_self y)
      refine ⟨y, ?_, hyR, Or.inr hy⟩
      rintro rfl
      apply hmt
      rw [Ideal.span_singleton_eq_bot.mpr rfl, sup_bot_eq] at hy
      apply mul_left_cancel₀ hR
      rw [Ideal.mul_top, hy]
  obtain ⟨y, hy0, hyR, hcop⟩ := key
  obtain ⟨J, hJImpl⟩ := Ideal.dvd_span_singleton.mpr hyR
  have hJ0Impl : J ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hJImpl
    exact hy0 hJImpl
  have hJ' : J ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero hJ0Impl
  refine ⟨J, hJ0Impl, ?_, ?_⟩
  · rcases hcop with h | h
    · rw [h, Ideal.isCoprime_iff_sup_eq, sup_top_eq]
    · rw [Ideal.isCoprime_iff_sup_eq, sup_comm]
      apply mul_left_cancel₀ hR
      rw [Ideal.mul_sup, Ideal.mul_top, ← hJImpl, h]
  · intro I hI hc
    have hIJ : I * J ∈ (Ideal (𝓞 K))⁰ := Submonoid.mul_mem _ hI hJ'
    rw [← ClassGroup.mk0_eq_one_iff hIJ]
    have e : (⟨I * J, hIJ⟩ : (Ideal (𝓞 K))⁰) = ⟨I, hI⟩ * ⟨J, hJ'⟩ := rfl
    rw [e, map_mul, hc, ← map_mul]
    have hIdealEqSubmonoid : (R : Ideal (𝓞 K)) * J ∈ (Ideal (𝓞 K))⁰ := Submonoid.mul_mem _ R.2 hJ'
    refine (ClassGroup.mk0_eq_one_iff hIdealEqSubmonoid).mpr ?_
    rw [← hJImpl]
    exact ⟨⟨y, rfl⟩⟩
private lemma toNatEqPow (m : Ideal (𝓞 K)) (a : 𝓞 K) (h : IsCoprime (Ideal.span {a}) m) :
    ∃ g : 𝓞 K, g ≠ 0 ∧ a * g - 1 ∈ m := by
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, Submodule.mem_sup] at h
  obtain ⟨y, hy, z, hz, hyz⟩ := h
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  by_cases hg : g = 0
  · refine ⟨1, one_ne_zero, ?_⟩
    have hz1Impl : z = 1 := by simpa [hg] using hyz
    rw [(Ideal.eq_top_iff_one m).mpr (hz1Impl ▸ hz)]
    exact Submodule.mem_top
  · refine ⟨g, hg, ?_⟩
    have e : a * g - 1 = -z := by linear_combination hyz
    rw [e]
    exact m.neg_mem hz
omit [IsGalois K M] in
private lemma subMemAddMem (m : Ideal (𝓞 K)) (x y g : 𝓞 K) (hx : x ≠ 0) (hy : y ≠ 0) (hg : g ≠ 0)
    (hxg : x * g - 1 ∈ m) (hxy : x - y ∈ m)
    (hs : ∀ v : {v : InfinitePlace K // v.IsReal},
      (0 < embedding_of_isReal v.2 (x : K) ↔ 0 < embedding_of_isReal v.2 (y : K))) :
    EmbeddingOfIsRealCondition K M m (x * y * g ^ 2) := by
  refine ⟨by simp [hx, hy, hg], ?_, ?_⟩
  · have e : x * y * g ^ 2 - 1 = (x * g - 1) * (y * g) + (x * g - 1) - (x - y) * g := by ring
    rw [e]
    exact m.sub_mem (m.add_mem (m.mul_mem_right _ hxg) hxg) (m.mul_mem_right _ hxy)
  · intro v _
    have hx' : embedding_of_isReal v.2 (x : K) ≠ 0 :=
      (map_ne_zero _).mpr (by simpa using hx)
    have hy' : embedding_of_isReal v.2 (y : K) ≠ 0 :=
      (map_ne_zero _).mpr (by simpa using hy)
    have hg' : embedding_of_isReal v.2 (g : K) ≠ 0 :=
      (map_ne_zero _).mpr (by simpa using hg)
    have polynomialEqMvPolynomial : ((x * y * g ^ 2 : 𝓞 K) : K) = (x : K) * (y : K) * (g : K) ^ 2 := by push_cast; ring
    rw [polynomialEqMvPolynomial, map_mul, map_mul, map_pow]
    have hxy' : 0 < embedding_of_isReal v.2 (x : K) * embedding_of_isReal v.2 (y : K) := by
      rcases lt_or_gt_of_ne hx' with h | h
      · have hynImpl : embedding_of_isReal v.2 (y : K) < 0 := by
          rcases lt_or_gt_of_ne hy' with h' | h'
          · exact h'
          · exact absurd ((hs v).mpr h') (not_lt.mpr h.le)
        exact mul_pos_of_neg_of_neg h hynImpl
      · exact mul_pos h ((hs v).mp h)
    exact mul_pos hxy' (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hg')))
theorem valuePos_75 (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) : 0 < cardQuotInProof K M m := by
  classical
  have : Finite (𝓞 K ⧸ m) := Ideal.finiteQuotientOfFreeOfNeBot m hm
  choose J hJ0Impl hJLeIsLocalRing hJpImpl using fun c : ClassGroup (𝓞 K) => jNeIsCoprime m hm c
  have hP : ∀ I : IsCommMonObjPointConditionCondition K m, ∃ a : 𝓞 K,
      I.1 * J (ClassGroup.mk0 ⟨I.1, mem_nonZeroDivisors_of_ne_zero I.2.1⟩) = Ideal.span {a} :=
    fun I => (hJpImpl _ I.1 _ rfl).principal
  choose α hα using hP
  let f : IsCommMonObjPointConditionCondition K m → ClassGroup (𝓞 K) × (𝓞 K ⧸ m) × ({v : InfinitePlace K // v.IsReal} → Bool) :=
    fun I => (ClassGroup.mk0 ⟨I.1, mem_nonZeroDivisors_of_ne_zero I.2.1⟩, Ideal.Quotient.mk m (α I),
      fun v => decide (0 < embedding_of_isReal v.2 ((α I : 𝓞 K) : K)))
  have hNeInProof : ∀ I : IsCommMonObjPointConditionCondition K m, α I ≠ 0 := by
    intro I h0
    have h1 := hα I
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at h1
    rcases Ideal.mul_eq_bot.mp h1 with h | h
    · exact I.2.1 h
    · exact hJ0Impl _ h
  have : Finite (Quot fun I J : IsCommMonObjPointConditionCondition K m => IdealIsCoprimeCondition K M m I.1 J.1) := by
    refine quotInProof_3 _ f ?_
    intro I I' hf
    simp only [f, Prod.mk.injEq] at hf
    obtain ⟨hc, hq, hs⟩ := hf
    have h1 := hα I
    have h2 := hα I'
    rw [← hc] at h2
    have hcop : IsCoprime (Ideal.span {α I}) m := by
      rw [← h1]
      exact I.2.2.mul_left (hJLeIsLocalRing _)
    obtain ⟨γ, hValueNonneg_24, hγ⟩ := toNatEqPow m (α I) hcop
    have hmodImpl : α I - α I' ∈ m := Ideal.Quotient.eq.mp hq
    have hsvImpl : ∀ v : {v : InfinitePlace K // v.IsReal},
        (0 < embedding_of_isReal v.2 ((α I : 𝓞 K) : K) ↔
          0 < embedding_of_isReal v.2 ((α I' : 𝓞 K) : K)) :=
      fun v => decide_eq_decide.mp (congrFun hs v)
    have htop : IsCoprime (⊤ : Ideal (𝓞 M)) (m.map (algebraMap (𝓞 K) (𝓞 M))) :=
      Ideal.isCoprime_iff_sup_eq.mpr (top_sup_eq _)
    refine ⟨α I * α I' * γ ^ 2, α I * α I * γ ^ 2, ⊤, ⊤,
      subMemAddMem m (α I) (α I') γ (hNeInProof I) (hNeInProof I') hValueNonneg_24 hγ hmodImpl hsvImpl,
      subMemAddMem m (α I) (α I) γ (hNeInProof I) (hNeInProof I) hValueNonneg_24 hγ (by simp) (fun v => Iff.rfl),
      top_ne_bot, top_ne_bot, htop, htop, ?_⟩
    rw [Ideal.relNorm_top, Ideal.mul_top, Ideal.mul_top]
    have e1 : Ideal.span {α I * α I' * γ ^ 2} =
        Ideal.span {α I} * Ideal.span {α I'} * Ideal.span {γ ^ 2} := by
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton]
    have e2 : Ideal.span {α I * α I * γ ^ 2} =
        Ideal.span {α I} * Ideal.span {α I} * Ideal.span {γ ^ 2} := by
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton]
    rw [e1, e2, ← h2]
    nth_rewrite 2 [← h1]
    ring
  have : Nonempty (Quot fun I J : IsCommMonObjPointConditionCondition K m => IdealIsCoprimeCondition K M m I.1 J.1) :=
    ⟨Quot.mk _ (⟨⊤, AlgebraMapCondition_5.idealNeIsCoprime m⟩ : {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I m})⟩
  exact Nat.card_pos
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/Ideal.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
noncomputable def idealInProof_38 (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
  (Multiset.filter (· ∉ S) (UniqueFactorizationMonoid.normalizedFactors I)).prod
theorem idealNeIsCoprime_3 (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (S : Finset (Ideal (𝓞 K))) (hS : valueEqZero_7 K m ⊆ S)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) : idealInProof_38 S I ≠ ⊥ ∧ IsCoprime (idealInProof_38 S I) m := by
  constructor
  · intro h
    have hd : idealInProof_38 S I ∣ I := by
      have h1 : idealInProof_38 S I ∣ (UniqueFactorizationMonoid.normalizedFactors I).prod :=
        Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)
      exact h1.trans (UniqueFactorizationMonoid.prod_normalizedFactors hI).dvd
    rw [h, ← Ideal.zero_eq_bot, zero_dvd_iff] at hd
    exact hI (by rw [hd, Ideal.zero_eq_bot])
  · refine Multiset.prod_induction (fun x => IsCoprime x m) _ (fun a b ha hb => ha.mul_left hb)
      isCoprime_one_left ?_
    intro q hq
    rw [Multiset.mem_filter] at hq
    obtain ⟨hqf, hqS⟩ := hq
    have hqp : Prime q := UniqueFactorizationMonoid.prime_of_normalized_factor q hqf
    have hq0Impl : q ≠ ⊥ := by
      intro h0
      apply UniqueFactorizationMonoid.zero_notMem_normalizedFactors I
      rw [Ideal.zero_eq_bot, ← h0]
      exact hqf
    have hqPImpl : q.IsPrime := (Ideal.prime_iff_isPrime hq0Impl).mp hqp
    have hMStrictBound : q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hq0Impl hqPImpl
    have hnot : ¬ m ≤ q := by
      intro hle
      have hdvd : q ∣ m := Ideal.dvd_iff_le.mpr hle
      have hm0 : m ≠ 0 := by rw [Ideal.zero_eq_bot]; exact hm
      obtain ⟨q', hPolynomialIdentity_10, hMulEqLinearCombination⟩ :=
        UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hm0 hqp.irreducible hdvd
      rw [associated_iff_eq] at hMulEqLinearCombination
      apply hqS
      apply hS
      unfold valueEqZero_7
      rw [Multiset.mem_toFinset, hMulEqLinearCombination]
      exact hPolynomialIdentity_10
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hNeInProof
    exact hnot ((hMStrictBound.eq_of_le hNeInProof le_sup_left).symm ▸ le_sup_right)
private theorem idealIdentity_129 (S : Finset (Ideal (𝓞 K))) (I J : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (hJImpl : J ≠ ⊥) : idealInProof_38 S (I * J) = idealInProof_38 S I * idealInProof_38 S J := by
  unfold idealInProof_38
  rw [UniqueFactorizationMonoid.normalizedFactors_mul (by rwa [Ideal.zero_eq_bot])
    (by rwa [Ideal.zero_eq_bot]), Multiset.filter_add, Multiset.prod_add]
private theorem idealEqTop_9 (S : Finset (Ideal (𝓞 K))) : idealInProof_38 S (⊤ : Ideal (𝓞 K)) = ⊤ := by
  unfold idealInProof_38
  rw [← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one]
  simp
private theorem quotientCarrier_12 (m : Ideal (𝓞 K)) (I J : Ideal (𝓞 K)) (hI : I ≠ ⊥ ∧ IsCoprime I m)
    (hJImpl : J ≠ ⊥ ∧ IsCoprime J m) (h : I = J) : AlgebraMapCondition_5.quotientCarrier_3 (M := M) hI = AlgebraMapCondition_5.quotientCarrier_3 hJImpl := by
  subst h
  rfl
private theorem isUnitInProof_77 (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (x : AlgebraMapCondition_5.QuotientCarrier K M m) :
    IsUnit x := by
  have : IsCancelMul (AlgebraMapCondition_5.QuotientCarrier K M m) := AlgebraMapCondition_5.isCancelMulQuotientCarrier K M m
  have : Finite (AlgebraMapCondition_5.QuotientCarrier K M m) := by
    apply Nat.finite_of_card_ne_zero
    rw [AlgebraMapCondition_5.cardIdentity_23]
    exact (valuePos_75 (K := K) (M := M) m hm).ne'
  have hinj : Function.Injective (fun y : AlgebraMapCondition_5.QuotientCarrier K M m => x * y) :=
    fun a b h => mul_left_cancel h
  obtain ⟨y, hy⟩ := Finite.injective_iff_surjective.mp hinj 1
  exact isUnit_iff_exists_inv.mpr ⟨y, hy⟩
theorem quotientCarrierIdentity (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (S : Finset (Ideal (𝓞 K)))
    (hS : valueEqZero_7 K m ⊆ S) :
    ∃ Φ : Kˣ →* (AlgebraMapCondition_5.QuotientCarrier K M m)ˣ, ∀ (a : Kˣ) (x : 𝓞 K) (hx : x ≠ 0), (a : K) = x →
      (Φ a : AlgebraMapCondition_5.QuotientCarrier K M m) =
        AlgebraMapCondition_5.quotientCarrier_3 (idealNeIsCoprime_3 m hm S hS _ (Ideal.span_singleton_eq_bot.not.mpr hx)) := by
  classical
  let U : AlgebraMapCondition_5.QuotientCarrier K M m →* (AlgebraMapCondition_5.QuotientCarrier K M m)ˣ :=
    IsUnit.liftRight (MonoidHom.id _) (fun x => isUnitInProof_77 m hm x)
  let c : 𝓞 K → (AlgebraMapCondition_5.QuotientCarrier K M m)ˣ := fun x => if hx : x = 0 then 1 else
    U (AlgebraMapCondition_5.quotientCarrier_3 (idealNeIsCoprime_3 m hm S hS _ (Ideal.span_singleton_eq_bot.not.mpr hx)))
  have hc1 : c 1 = 1 := by
    simp only [c, dif_neg (one_ne_zero (α := 𝓞 K))]
    rw [← map_one U]
    congr 1
    rw [← AlgebraMapCondition_5.quotientCarrier_2 (K := K) (M := M) (m := m)]
    apply quotientCarrier_12
    rw [Ideal.span_singleton_one, idealEqTop_9]
  have hMulLeMulOfNonnegLeftIdentity_15 : ∀ x y : 𝓞 K, x ≠ 0 → y ≠ 0 → c (x * y) = c x * c y := by
    intro x y hx hy
    simp only [c, dif_neg hx, dif_neg hy, dif_neg (mul_ne_zero hx hy)]
    rw [← map_mul]
    congr 1
    rw [← AlgebraMapCondition_5.quotientCarrier_4]
    apply quotientCarrier_12
    rw [← Ideal.span_singleton_mul_span_singleton]
    exact idealIdentity_129 S _ _ (Ideal.span_singleton_eq_bot.not.mpr hx)
      (Ideal.span_singleton_eq_bot.not.mpr hy)
  have key : ∀ x y x' y' : 𝓞 K, x ≠ 0 → y ≠ 0 → x' ≠ 0 → y' ≠ 0 → x * y' = x' * y →
      c x / c y = c x' / c y' := by
    intro x y x' y' hx hy hx' hy' h
    refine (@div_eq_div_iff_mul_eq_mul (AlgebraMapCondition_5.QuotientCarrier K M m)ˣ _
      (c x) (c y) (c x') (c y')).mpr ?_
    rw [← hMulLeMulOfNonnegLeftIdentity_15 x y' hx hy', ← hMulLeMulOfNonnegLeftIdentity_15 x' y hx' hy, h]
  have hInjectiveEqIsLocalization : Function.Injective (algebraMap (𝓞 K) K) := IsFractionRing.injective (𝓞 K) K
  have hrep : ∀ a : Kˣ, ∃ x y : 𝓞 K, x ≠ 0 ∧ y ≠ 0 ∧
      algebraMap (𝓞 K) K x / algebraMap (𝓞 K) K y = a := by
    intro a
    obtain ⟨x, y, hy, h⟩ := IsFractionRing.div_surjective (𝓞 K) (a : K)
    refine ⟨x, y, ?_, nonZeroDivisors.ne_zero hy, h⟩
    rintro rfl
    rw [map_zero, zero_div] at h
    exact a.ne_zero h.symm
  choose num den hnum hden hrep using hrep
  have hWLeD : ∀ (a : Kˣ) (x y : 𝓞 K), x ≠ 0 → y ≠ 0 →
      algebraMap (𝓞 K) K x / algebraMap (𝓞 K) K y = a → c (num a) / c (den a) = c x / c y := by
    intro a x y hx hy h
    apply key _ _ _ _ (hnum a) (hden a) hx hy
    apply hInjectiveEqIsLocalization
    have hd' : algebraMap (𝓞 K) K (den a) ≠ 0 := (map_ne_zero_iff _ hInjectiveEqIsLocalization).mpr (hden a)
    have hy' : algebraMap (𝓞 K) K y ≠ 0 := (map_ne_zero_iff _ hInjectiveEqIsLocalization).mpr hy
    have e := (hrep a).trans h.symm
    rw [div_eq_div_iff hd' hy'] at e
    rw [map_mul, map_mul]
    exact e
  let Φ : Kˣ →* (AlgebraMapCondition_5.QuotientCarrier K M m)ˣ :=
    { toFun := fun a => c (num a) / c (den a)
      map_one' := by
        rw [hWLeD 1 1 1 one_ne_zero one_ne_zero (by simp), div_self']
      map_mul' := by
        intro a b
        rw [hWLeD (a * b) (num a * num b) (den a * den b) (mul_ne_zero (hnum a) (hnum b))
          (mul_ne_zero (hden a) (hden b))
          (by rw [map_mul, map_mul, mul_div_mul_comm, hrep a, hrep b, Units.val_mul]),
          hMulLeMulOfNonnegLeftIdentity_15 _ _ (hnum a) (hnum b), hMulLeMulOfNonnegLeftIdentity_15 _ _ (hden a) (hden b)]
        exact @mul_div_mul_comm (AlgebraMapCondition_5.QuotientCarrier K M m)ˣ _
          (c (num a)) (c (num b)) (c (den a)) (c (den b)) }
  refine ⟨Φ, fun a x hx hax => ?_⟩
  change ((c (num a) / c (den a) : (AlgebraMapCondition_5.QuotientCarrier K M m)ˣ) : AlgebraMapCondition_5.QuotientCarrier K M m) = _
  rw [hWLeD a x 1 hx one_ne_zero (by rw [map_one, div_one, hax]), hc1, div_one]
  simp only [c, dif_neg hx]
  rfl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/SubgroupIffAsIdeal.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private noncomputable def logLeFinrank (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (x : K) : ℤ :=
  FractionalIdeal.count K v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) x)
private theorem hqFracId (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0)
    (hy : y ≠ 0) : logLeFinrank v (x * y) = logLeFinrank v x + logLeFinrank v y := by
  unfold logLeFinrank
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.count_mul K v (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])
      (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])]
private theorem algebraMapEqAssociates (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {r : 𝓞 K}
    (hr : r ≠ 0) : logLeFinrank v (algebraMap (𝓞 K) K r) =
      ((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {r})).factors : ℤ) := by
  unfold logLeFinrank
  rw [← FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.count_coe K v (by simpa using hr)]
private theorem algebraMapEqZero_37 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {r : 𝓞 K}
    (hr : r ∉ v.asIdeal) : logLeFinrank v (algebraMap (𝓞 K) K r) = 0 := by
  have hr0 : r ≠ 0 := fun h => hr (h ▸ v.asIdeal.zero_mem)
  rw [algebraMapEqAssociates v hr0, Nat.cast_eq_zero]
  by_contra h
  have hs : Ideal.span {r} ≠ 0 := by simpa using hr0
  have := (Associates.count_ne_zero_iff_dvd hs v.irreducible).1 h
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at this
  exact hr this
private theorem isMaximalBound_2 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (J : Ideal (𝓞 M))
    (hJImpl : J ≠ ⊥) : ∃ m : ℕ, FractionalIdeal.count K v
      ((Ideal.relNorm (𝓞 K) J : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) * m ∧
      (m ≠ 0 → ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.LiesOver v.asIdeal ∧ J ≤ Q) := by
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hJImpl
  | h₂ x hx =>
    rw [Ideal.isUnit_iff] at hx
    subst hx
    refine ⟨0, ?_, fun h => absurd rfl h⟩
    rw [Ideal.relNorm_top, FractionalIdeal.coeIdeal_top, FractionalIdeal.count_one]
    simp
  | h₃ a p ha hp ih =>
    obtain ⟨m, hm, hMLeIntermediateField⟩ := ih ha
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have hpr : p.IsPrime := (Ideal.prime_iff_isPrime hp0).1 hp
    have hpmImpl : p.IsMaximal := hpr.isMaximal hp0
    have : p.LiesOver (p.under (𝓞 K)) := ⟨rfl⟩
    have hu0 : p.under (𝓞 K) ≠ ⊥ := by
      intro h
      have : p.LiesOver (⊥ : Ideal (𝓞 K)) := ⟨h.symm⟩
      exact hp0 (Ideal.eq_bot_of_liesOver_bot (𝓞 K) p)
    let w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨p.under (𝓞 K), inferInstance, hu0⟩
    have hrel : Ideal.relNorm (𝓞 K) p = w.asIdeal ^ p.inertiaDeg (𝓞 K) :=
      Ideal.relNorm_eq_pow_of_isMaximal p (p.under (𝓞 K))
    have hne1 : ((Ideal.relNorm (𝓞 K) p : Ideal (𝓞 K)) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
      rw [FractionalIdeal.coeIdeal_ne_zero, Ne, Ideal.relNorm_eq_bot_iff]; exact hp0
    have hne2 : ((Ideal.relNorm (𝓞 K) a : Ideal (𝓞 K)) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
      rw [FractionalIdeal.coeIdeal_ne_zero, Ne, Ideal.relNorm_eq_bot_iff]; exact ha
    rw [map_mul, FractionalIdeal.coeIdeal_mul, FractionalIdeal.count_mul K v hne1 hne2, hm,
      hrel, FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow]
    classical
    rw [FractionalIdeal.count_maximal K v w]
    by_cases hw : w = v
    · have : p.LiesOver v.asIdeal := ⟨by rw [← hw]⟩
      have hf : v.asIdeal.inertiaDegIn (𝓞 M) = p.inertiaDeg (𝓞 K) :=
        Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal p Gal(M/K)
      refine ⟨m + 1, ?_, fun _ => ⟨p, hpmImpl, inferInstance, Ideal.mul_le_left⟩⟩
      simp only [hw, ↓reduceIte]
      rw [hf]
      push_cast
      ring
    · refine ⟨m, ?_, fun h => ?_⟩
      · simp [hw]
      · obtain ⟨Q, hQ, comapAlgebraMap_11, fixInProof_2⟩ := hMLeIntermediateField h
        exact ⟨Q, hQ, comapAlgebraMap_11, le_trans Ideal.mul_le_right fixInProof_2⟩
private theorem powEqMul_35 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (x : Kˣ) (n : ℤ) :
    logLeFinrank v ((x ^ n : Kˣ) : K) = n * logLeFinrank v (x : K) := by
  unfold logLeFinrank
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val,
      ← FractionalIdeal.spanSingleton_pow, FractionalIdeal.count_pow]
  | negSucc n =>
    rw [zpow_negSucc, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      ← FractionalIdeal.spanSingleton_inv, ← FractionalIdeal.spanSingleton_pow,
      FractionalIdeal.count_inv, FractionalIdeal.count_pow, Int.negSucc_eq]
    push_cast
    ring
private theorem isMaximalMembership_2 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {r : 𝓞 M}
    (hr : r ≠ 0) : ∃ m : ℕ,
      logLeFinrank v (algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) r)) =
        ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) * m ∧
      (m ≠ 0 → ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.LiesOver v.asIdeal ∧ r ∈ Q) := by
  unfold logLeFinrank
  rw [← FractionalIdeal.coeIdeal_span_singleton, ← Ideal.relNorm_singleton]
  obtain ⟨m, hm, hQ⟩ := isMaximalBound_2 (M := M) v (Ideal.span {r}) (by simpa using hr)
  refine ⟨m, hm, fun h => ?_⟩
  obtain ⟨Q, h1, h2, h3⟩ := hQ h
  exact ⟨Q, h1, h2, (Ideal.span_singleton_le_iff_mem Q).1 h3⟩
omit [IsGalois K M] in
private theorem normEqAlgebraMap (r : 𝓞 M) :
    Algebra.norm K (algebraMap (𝓞 M) M r) =
      algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) r) :=
  (Algebra.algebraMap_intNorm (L := M) r).symm
private theorem asIdealDvdNorm (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (y : Mˣ) :
    ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) ∣ logLeFinrank v (Algebra.norm K (y : M)) := by
  obtain ⟨x, z, hz, hxz⟩ := IsFractionRing.div_surjective (𝓞 M) (y : M)
  have hz0Impl : z ≠ 0 := nonZeroDivisors.ne_zero hz
  have hzMImpl : algebraMap (𝓞 M) M z ≠ 0 := by simpa using hz0Impl
  have hAlgebraMapIdentity_242 : (y : M) * algebraMap (𝓞 M) M z = algebraMap (𝓞 M) M x := by
    rw [← hxz]; field_simp
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hAlgebraMapIdentity_242
    exact mul_ne_zero y.ne_zero hzMImpl hAlgebraMapIdentity_242
  have hN := congrArg (Algebra.norm K) hAlgebraMapIdentity_242
  rw [map_mul, normEqAlgebraMap, normEqAlgebraMap] at hN
  have hc := hqFracId v (x := Algebra.norm K (y : M))
    (y := algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) z))
    (Algebra.norm_ne_zero_iff.2 y.ne_zero)
    (by rw [← normEqAlgebraMap]; exact Algebra.norm_ne_zero_iff.2 hzMImpl)
  rw [hN] at hc
  obtain ⟨m1, hm1, -⟩ := isMaximalMembership_2 (M := M) v hx0
  obtain ⟨prodEqMul, hm2Impl, -⟩ := isMaximalMembership_2 (M := M) v hz0Impl
  rw [hm1, hm2Impl] at hc
  exact ⟨m1 - prodEqMul, by linarith⟩
private theorem bMemSubgroup_2 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (b : Kˣ)
    (hb : logLeFinrank v (b : K) = 0) : b ∈ hqGrp_20 K v.asIdeal 0 := by
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (𝓞 K) (b : K)
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hIsIntegralIdentity : algebraMap (𝓞 K) K y ≠ 0 := by simpa using hy0
  have hAlgebraMapIdentity_191 : (b : K) * algebraMap (𝓞 K) K y = algebraMap (𝓞 K) K x := by
    rw [← hxy]; field_simp
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hAlgebraMapIdentity_191
    exact mul_ne_zero b.ne_zero hIsIntegralIdentity hAlgebraMapIdentity_191
  have hc := hqFracId v b.ne_zero hIsIntegralIdentity
  rw [hAlgebraMapIdentity_191, hb, zero_add, algebraMapEqAssociates v hx0, algebraMapEqAssociates v hy0, Nat.cast_inj] at hc
  have hvalImpl : v.valuation K (b : K) = 1 := by
    have h1 := congrArg (v.valuation K) hAlgebraMapIdentity_191
    rw [map_mul, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_if_neg hx0,
      v.intValuation_if_neg hy0, hc] at h1
    exact (mul_eq_right₀ (by simp)).1 h1
  obtain ⟨n, d, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer (b : K) hvalImpl.le
  have hd : (d : 𝓞 K) ∉ v.asIdeal := d.2
  have hn : n ∉ v.asIdeal := by
    rw [← IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K), ← hnd, map_mul,
      hvalImpl, one_mul, IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
    exact hd
  exact (powIff v.asIdeal 0 b).2 ⟨n, d, hn, hd, hnd, by simp⟩
theorem subgroupIffAsIdeal (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    a ∈ hqGrp_20 K v.asIdeal 0 ⊔ hqGrp_48 K M ↔
      ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) ∣
        FractionalIdeal.count K v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (a : K)) := by
  classical
  have hvm : v.asIdeal.IsMaximal := v.isMaximal
  constructor
  · intro h
    obtain ⟨x, hx, z, hz, rfl⟩ := Subgroup.mem_sup.1 h
    obtain ⟨y, rfl⟩ := hz
    obtain ⟨r, s, hr, hs, hrs, -⟩ := (powIff v.asIdeal 0 x).1 hx
    have hs0 : s ≠ 0 := fun h0 => hs (h0 ▸ v.asIdeal.zero_mem)
    have hsK : algebraMap (𝓞 K) K s ≠ 0 := by simpa using hs0
    have hx0 : logLeFinrank v (x : K) = 0 := by
      have := hqFracId v x.ne_zero hsK
      rw [hrs, algebraMapEqZero_37 v hr, algebraMapEqZero_37 v hs] at this
      linarith
    have hN : (Units.map (Algebra.norm K : M →* K) y : K) = Algebra.norm K (y : M) := rfl
    change _ ∣ logLeFinrank v ((x * Units.map (Algebra.norm K : M →* K) y : Kˣ) : K)
    rw [Units.val_mul, hqFracId v x.ne_zero (Units.ne_zero _), hx0, zero_add, hN]
    exact asIdealDvdNorm v y
  · rintro ⟨j, hj⟩
    change logLeFinrank v (a : K) = _ at hj
    obtain ⟨Q, isMaximalInProof_12, comapAlgebraMap_11⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) v.asIdeal
    have hAevalGtElim : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
    have hQ1Impl : Q ≠ ⊤ := isMaximalInProof_12.ne_top
    obtain ⟨π, primrecSuccPolynomial, hAsIdealNotMem⟩ := Ideal.exists_mem_pow_notMem_pow_succ Q hAevalGtElim hQ1Impl 1
    rw [pow_one] at primrecSuccPolynomial
    let S : Finset (Ideal (𝓞 M)) := (v.asIdeal.primesOver (𝓞 M)).toFinset
    have hSp : ∀ P ∈ S, P.IsPrime ∧ P.LiesOver v.asIdeal := fun P hP =>
      (Set.mem_toFinset (s := v.asIdeal.primesOver (𝓞 M))).1 hP
    have hAddLeS : Q ∈ S := by
      simp only [S, Set.mem_toFinset]
      exact ⟨isMaximalInProof_12.isPrime, comapAlgebraMap_11⟩
    obtain ⟨α, hα⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) id
      (fun P => if P = Q then 2 else 1)
      (fun P hP => by
        obtain ⟨h1, h2⟩ := hSp P hP
        exact (Ideal.prime_iff_isPrime (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P)).2 h1)
      (fun i _ j _ h => h) (fun P => if P.1 = Q then π else 1)
    have hPowIdentity_656 : α - π ∈ Q ^ 2 := by simpa using hα Q hAddLeS
    have hFinsuppIdentity_3 : α ∈ Q := by
      have := Ideal.pow_le_self two_ne_zero hPowIdentity_656
      simpa using Q.add_mem this primrecSuccPolynomial
    have hPowEqBy_757 : α ∉ Q ^ 2 := by
      intro h
      apply hAsIdealNotMem
      simpa using (Q ^ 2).sub_mem h hPowIdentity_656
    have hIdealIdentity_33 : ∀ P ∈ S, P ≠ Q → α ∉ P := by
      intro P hP hPQ h
      have h1 : α - 1 ∈ P := by simpa [hPQ] using hα P hP
      have : (1 : 𝓞 M) ∈ P := by simpa using P.sub_mem h h1
      exact (hSp P hP).1.ne_top ((Ideal.eq_top_iff_one P).2 this)
    have hα0 : α ≠ 0 := by
      rintro rfl
      exact hPowEqBy_757 (Q ^ 2).zero_mem
    obtain ⟨J, hJImpl⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem Q).2 hFinsuppIdentity_3)
    have hJ0Impl : J ≠ ⊥ := by
      rintro rfl
      rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hJImpl
      exact hα0 hJImpl
    obtain ⟨m, hm, hMLeIntermediateField⟩ := isMaximalBound_2 (M := M) v J hJ0Impl
    have hm0 : m = 0 := by
      by_contra hNeInProof
      obtain ⟨Q', hMvPolynomialIdentity_31, hQInProof_4, hPowIdentity_390⟩ := hMLeIntermediateField hNeInProof
      have hByIdentity_134 : Q' ∈ S := by
        simp only [S, Set.mem_toFinset]
        exact ⟨hMvPolynomialIdentity_31.isPrime, hQInProof_4⟩
      by_cases hAddBound_19 : Q' = Q
      · subst hAddBound_19
        apply hPowEqBy_757
        have : Ideal.span {α} ≤ Q' ^ 2 := by
          rw [hJImpl, pow_two]; exact Ideal.mul_mono_right hPowIdentity_390
        exact (Ideal.span_singleton_le_iff_mem _).1 this
      · apply hIdealIdentity_33 Q' hByIdentity_134 hAddBound_19
        have : Ideal.span {α} ≤ Q' := by
          rw [hJImpl]; exact le_trans Ideal.mul_le_right hPowIdentity_390
        exact (Ideal.span_singleton_le_iff_mem _).1 this
    have hf : v.asIdeal.inertiaDegIn (𝓞 M) = Q.inertiaDeg (𝓞 K) :=
      Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal Q Gal(M/K)
    have hrel : Ideal.relNorm (𝓞 K) Q = v.asIdeal ^ Q.inertiaDeg (𝓞 K) :=
      Ideal.relNorm_eq_pow_of_isMaximal Q v.asIdeal
    have hValueEqZero_28 : logLeFinrank v (algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) α)) =
        ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) := by
      unfold logLeFinrank
      have hne1 : ((Ideal.relNorm (𝓞 K) Q : Ideal (𝓞 K)) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
        rw [FractionalIdeal.coeIdeal_ne_zero, Ne, Ideal.relNorm_eq_bot_iff]; exact hAevalGtElim
      have hne2 : ((Ideal.relNorm (𝓞 K) J : Ideal (𝓞 K)) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
        rw [FractionalIdeal.coeIdeal_ne_zero, Ne, Ideal.relNorm_eq_bot_iff]; exact hJ0Impl
      rw [← FractionalIdeal.coeIdeal_span_singleton, ← Ideal.relNorm_singleton, hJImpl, map_mul,
        FractionalIdeal.coeIdeal_mul, FractionalIdeal.count_mul K v hne1 hne2, hm, hm0, hrel,
        FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow, FractionalIdeal.count_self, hf]
      simp
    have hMMembership : algebraMap (𝓞 M) M α ≠ 0 := by simpa using hα0
    let u : Mˣ := Units.mk0 (algebraMap (𝓞 M) M α) hMMembership
    let nu : Kˣ := Units.map (Algebra.norm K : M →* K) u
    have hnuImpl : (nu : K) = algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) α) :=
      normEqAlgebraMap α
    have hSubgroupIdentity_21 : nu ∈ hqGrp_48 K M := ⟨u, rfl⟩
    let b : Kˣ := a * (nu ^ j)⁻¹
    have hab : a = b * nu ^ j := by simp [b]
    have hb : logLeFinrank v (b : K) = 0 := by
      have h1 := hqFracId v b.ne_zero (nu ^ j).ne_zero
      rw [← Units.val_mul, ← hab, hj, powEqMul_35, hnuImpl, hValueEqZero_28] at h1
      linarith
    rw [hab]
    exact Subgroup.mul_mem_sup (bMemSubgroup_2 v b hb) (Subgroup.zpow_mem _ hSubgroupIdentity_21 j)
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/IdealLSeries/NotMemEmptyIffFalse.lean
section
namespace DeductionImpl
namespace IicPrimeCardCondition
open NumberField NumberField.InfinitePlace IsDedekindDomain Complex
noncomputable section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
theorem algebraMapEqEmbedding (v : {v : InfinitePlace K // v.IsReal}) :
    ∃ (φ : L →+* ℂ) (τ : Gal(L/K)),
      φ.comp (algebraMap K L) = v.1.embedding ∧ ComplexEmbedding.IsConj φ τ := by
  let castAddEqEval : K →+* ℂ := v.1.embedding
  have h1 : (ComplexEmbedding.lift L castAddEqEval).comp (algebraMap K L) = castAddEqEval :=
    ComplexEmbedding.lift_comp_algebraMap L castAddEqEval
  have hRealEqTrue : ComplexEmbedding.conjugate castAddEqEval = castAddEqEval :=
    ComplexEmbedding.isReal_iff.mp (isReal_iff.mp v.2)
  have h2 : (ComplexEmbedding.conjugate (ComplexEmbedding.lift L castAddEqEval)).comp (algebraMap K L) =
      (ComplexEmbedding.lift L castAddEqEval).comp (algebraMap K L) := by
    rw [ComplexEmbedding.conjugate_comp, h1, hRealEqTrue]
  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := K)
    (ComplexEmbedding.lift L castAddEqEval) (ComplexEmbedding.conjugate (ComplexEmbedding.lift L castAddEqEval)) h2.symm
  exact ⟨ComplexEmbedding.lift L castAddEqEval, σ.symm, h1, hσ.symm⟩
end
end IicPrimeCardCondition
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/IffInfinitePlaceComap.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NumberFieldFinrankCondition_12
open NumberField NumberField.InfinitePlace
noncomputable section
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
theorem iffInfinitePlaceComap (v : {v : InfinitePlace K // v.IsReal}) (φ : M →+* ℂ) (τ : Gal(M/K))
    (hφ : φ.comp (algebraMap K M) = v.1.embedding) (hτ : ComplexEmbedding.IsConj φ τ) :
    v ∈ infinitePlaceIsReal_2 K M ↔ τ ≠ 1 := by
  classical
  have hw0 : (InfinitePlace.mk φ).comap (algebraMap K M) = v.1 := by
    rw [InfinitePlace.comap_mk, hφ, InfinitePlace.mk_embedding]
  rw [ComplexEmbedding.isConj_ne_one_iff hτ, ← InfinitePlace.isReal_mk_iff,
    InfinitePlace.not_isReal_iff_isComplex]
  simp only [infinitePlaceIsReal_2, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, hc⟩
    obtain ⟨σ, hσ⟩ := InfinitePlace.exists_smul_eq_of_comap_eq (k := K) (hw.trans hw0.symm)
    rw [← hσ]
    exact (InfinitePlace.isComplex_smul_iff).2 hc
  · intro hc
    exact ⟨_, hw0, hc⟩
end
end NumberFieldFinrankCondition_12
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/EmbeddingOfIsRealPos2.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
theorem embeddingOfIsRealPos_5 (v : {v : InfinitePlace K // v.IsReal}) (hvImpl : v ∈ infinitePlaceIsReal_2 K M) (z : M)
    (hz : z ≠ 0) : 0 < embedding_of_isReal v.2 (Algebra.norm K z) := by
  obtain ⟨φ, τ, hφ, hτ⟩ := DeductionImpl.IicPrimeCardCondition.algebraMapEqEmbedding (L := M) v
  have hτ1 : τ ≠ 1 := (DeductionImpl.ArtinReciprocity.NumberFieldFinrankCondition_12.iffInfinitePlaceComap v φ τ hφ hτ).mp hvImpl
  have hdiagInProof : τ * τ = 1 := AlgEquiv.ext fun x => by
    rw [AlgEquiv.mul_apply, ComplexEmbedding.isConj_apply_apply hτ]; rfl
  have hu : ∀ σ : Gal(M/K), φ (σ z) ≠ 0 := fun σ => by simp [hz]
  have hcoe : ((embedding_of_isReal v.2 (Algebra.norm K z) : ℝ) : ℂ) =
      ∏ σ : Gal(M/K), φ (σ z) := by
    rw [embedding_of_isReal_apply, ← hφ, RingHom.comp_apply,
      Algebra.norm_eq_prod_automorphisms, map_prod]
  have hf : ∏ σ : Gal(M/K), (φ (σ z) / (‖φ (σ z)‖ : ℂ)) = 1 := by
    refine Finset.prod_involution (fun σ _ => τ * σ) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
    · intro σ _
      have h0 := hu σ
      simp only [AlgEquiv.mul_apply, hτ.eq]
      generalize φ (σ z) = u at h0 ⊢
      have hn : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      rw [norm_star, div_mul_div_comm, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, div_eq_one_iff_eq (mul_ne_zero hn hn)]
      push_cast
      ring
    · intro σ _ _ h
      exact hτ1 (mul_right_cancel (h.trans (one_mul σ).symm))
    · intro σ _
      rw [← mul_assoc, hdiagInProof, one_mul]
  have hprodImpl : ∏ σ : Gal(M/K), φ (σ z) = ((∏ σ : Gal(M/K), ‖φ (σ z)‖ : ℝ) : ℂ) := by
    have hs : ∀ σ : Gal(M/K), φ (σ z) = φ (σ z) / (‖φ (σ z)‖ : ℂ) * (‖φ (σ z)‖ : ℂ) :=
      fun σ => (div_mul_cancel₀ _
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hu σ)))).symm
    rw [Finset.prod_congr rfl (fun σ _ => hs σ), Finset.prod_mul_distrib, hf, one_mul,
      Complex.ofReal_prod]
  have hRealEqTrue : embedding_of_isReal v.2 (Algebra.norm K z) = ∏ σ : Gal(M/K), ‖φ (σ z)‖ :=
    Complex.ofReal_injective (hcoe.trans hprodImpl)
  rw [hRealEqTrue]
  exact Finset.prod_pos fun σ _ => norm_pos_iff.mpr (hu σ)
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/IsMaximalEqQ.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
theorem isMaximalEqQ (J : Ideal (𝓞 M)) (hJImpl : J ≠ ⊥) (q : Ideal (𝓞 K)) (hq : q.IsPrime)
    (h : Ideal.relNorm (𝓞 K) J ≤ q) :
    ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ J ≤ Q ∧ Q.under (𝓞 K) = q := by
  have := hq
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hJImpl
  | h₂ x hx =>
    exfalso
    rw [Ideal.isUnit_iff.mp hx, Ideal.relNorm_top] at h
    exact hq.ne_top (top_le_iff.mp h)
  | h₃ a P ha hP ih =>
    rw [map_mul] at h
    rcases hq.mul_le.mp h with h1 | h2
    · have hPb : P ≠ ⊥ := hP.ne_zero
      have hPp : P.IsPrime := (Ideal.prime_iff_isPrime hPb).mp hP
      have hSubringGtMvPolynomial : P.IsMaximal := hPp.isMaximal hPb
      have : P.IsMaximal := hSubringGtMvPolynomial
      have : (P.under (𝓞 K)).IsMaximal := inferInstance
      have : P.LiesOver (P.under (𝓞 K)) := inferInstance
      obtain ⟨s, hs⟩ := Ideal.exists_relNorm_eq_pow_of_isPrime P (P.under (𝓞 K))
      rw [hs] at h1
      have hle : P.under (𝓞 K) ≤ q := Ideal.IsPrime.le_of_pow_le h1
      refine ⟨P, hSubringGtMvPolynomial, Ideal.mul_le_left, ?_⟩
      exact Ideal.IsMaximal.eq_of_le inferInstance hq.ne_top hle
    · obtain ⟨Q, isMaximalInProof_12, hQ, hQq⟩ := ih ha h2
      exact ⟨Q, isMaximalInProof_12, le_trans Ideal.mul_le_right hQ, hQq⟩
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/AsIdealDvdFractionalIdeal.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
theorem asIdealDvdFractionalIdeal (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (C : Ideal (𝓞 M)) (hC : C ≠ ⊥) :
    ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) ∣
      FractionalIdeal.count K v ((Ideal.relNorm (𝓞 K) C : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
  classical
  induction C using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hC
  | h₂ x hx =>
    rw [Ideal.isUnit_iff.mp hx, Ideal.relNorm_top, FractionalIdeal.coeIdeal_top,
      FractionalIdeal.count_one]
    exact dvd_zero _
  | h₃ a P ha hP ih =>
    have hP0 : P ≠ ⊥ := hP.ne_zero
    rw [map_mul, FractionalIdeal.coeIdeal_mul, FractionalIdeal.count_mul K v
      (FractionalIdeal.coeIdeal_ne_zero.mpr ((Ideal.relNorm_eq_bot_iff).not.mpr hP0))
      (FractionalIdeal.coeIdeal_ne_zero.mpr ((Ideal.relNorm_eq_bot_iff).not.mpr ha))]
    refine dvd_add ?_ (ih ha)
    have hPp : P.IsPrime := (Ideal.prime_iff_isPrime hP0).mp hP
    have hSubringGtMvPolynomial : P.IsMaximal := hPp.isMaximal hP0
    have hp0 : P.under (𝓞 K) ≠ ⊥ := Ideal.under_ne_bot (𝓞 K) hP0
    obtain ⟨w, hw⟩ : ∃ w : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        w.asIdeal = P.under (𝓞 K) := ⟨⟨P.under (𝓞 K), inferInstance, hp0⟩, rfl⟩
    have hrel : Ideal.relNorm (𝓞 K) P = w.asIdeal ^ P.inertiaDeg (𝓞 K) := by
      rw [hw]
      exact Ideal.relNorm_eq_pow_of_isMaximal P (P.under (𝓞 K))
    rw [hrel, FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow]
    by_cases hwv : w = v
    · subst hwv
      rw [FractionalIdeal.count_self, mul_one]
      have : P.LiesOver w.asIdeal := by rw [hw]; infer_instance
      rw [Ideal.inertiaDegIn_eq_inertiaDeg w.asIdeal P Gal(M/K)]
    · rw [FractionalIdeal.count_maximal_coprime K v hwv, mul_zero]
      exact dvd_zero _
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/SubgroupBound.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private lemma aMemSubgroup_2 (q : Ideal (𝓞 K)) (hq : q.IsPrime) (a : Kˣ) (X Y : 𝓞 K)
    (hY : Y ≠ 0) (intNormInProof_2 : (a : K) * (Y : K) = (X : K)) (A₁ B₁ : Ideal (𝓞 K))
    (hAB : Ideal.span {X} * A₁ = Ideal.span {Y} * B₁) (hA : ¬ A₁ ≤ q) (hB : ¬ B₁ ≤ q) :
    a ∈ hqGrp_20 K q 0 := by
  obtain ⟨t, htA, cardLeOfAddLeRight⟩ := Set.not_subset.mp hA
  have algebraicClosureInProof_18 : X * t ∈ Ideal.span {Y} := by
    have : X * t ∈ Ideal.span {X} * A₁ := Ideal.mul_mem_mul (Ideal.mem_span_singleton_self X) htA
    rw [hAB] at this
    exact Ideal.mul_le_left this
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp algebraicClosureInProof_18
  have hspanImpl : Ideal.span {Y} * (Ideal.span {u} * A₁) = Ideal.span {Y} * (Ideal.span {t} * B₁) := by
    calc Ideal.span {Y} * (Ideal.span {u} * A₁) = Ideal.span {u * Y} * A₁ := by
          rw [← Ideal.span_singleton_mul_span_singleton, ← mul_assoc, mul_comm (Ideal.span {Y})]
      _ = Ideal.span {X * t} * A₁ := by rw [hu]
      _ = Ideal.span {t} * (Ideal.span {X} * A₁) := by
          rw [← Ideal.span_singleton_mul_span_singleton, mul_comm (Ideal.span {X}), mul_assoc]
      _ = Ideal.span {Y} * (Ideal.span {t} * B₁) := by rw [hAB, mul_left_comm]
  have hY' : Ideal.span {Y} ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]; exact hY
  have hcan := mul_left_cancel₀ hY' hspanImpl
  have huqImpl : u ∉ q := by
    intro huqImpl
    have h1 : Ideal.span {t} * B₁ ≤ q := by
      rw [← hcan]
      exact Ideal.mul_le_left.trans ((Ideal.span_singleton_le_iff_mem q).mpr huqImpl)
    rcases (hq.mul_le).mp h1 with h | h
    · exact cardLeOfAddLeRight ((Ideal.span_singleton_le_iff_mem q).mp h)
    · exact hB h
  rw [powIff q 0 a]
  refine ⟨u, t, huqImpl, cardLeOfAddLeRight, ?_, by simp⟩
  have hAddIdentity_21 : (Y : K) ≠ 0 := by exact_mod_cast hY
  have hu' : (u : K) * (Y : K) = (X : K) * (t : K) := by
    exact_mod_cast congrArg (fun z : 𝓞 K => (z : K)) hu
  apply mul_right_cancel₀ hAddIdentity_21
  rw [hu', ← intNormInProof_2]
  ring
private lemma fractionalIdealEqZero_3 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (s : Multiset (Ideal (𝓞 K))) (hs : ∀ P ∈ s, Prime P ∧ P ≠ v.asIdeal) :
    FractionalIdeal.count K v ((s.prod : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [FractionalIdeal.coeIdeal_top, FractionalIdeal.count_one]
  | cons P s ih =>
    have hP := hs P (Multiset.mem_cons_self P s)
    have ih' := ih (fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ))
    have hs0 : s.prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun h0 => ?_
      exact (hs 0 (Multiset.mem_cons_of_mem h0)).1.ne_zero rfl
    rw [Multiset.prod_cons, FractionalIdeal.coeIdeal_mul,
      FractionalIdeal.count_mul K v (FractionalIdeal.coeIdeal_ne_zero.mpr hP.1.ne_zero)
        (FractionalIdeal.coeIdeal_ne_zero.mpr hs0), ih', add_zero]
    let w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
      ⟨P, Ideal.isPrime_of_prime hP.1, hP.1.ne_zero⟩
    have hw : w ≠ v := fun h => hP.2 (by rw [← h])
    exact FractionalIdeal.count_maximal_coprime K v hw
private lemma iEqIdeal (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    I = idealInProof_38 S I *
      (Multiset.filter (fun J => ¬ J ∉ S) (UniqueFactorizationMonoid.normalizedFactors I)).prod := by
  classical
  unfold idealInProof_38
  rw [← Multiset.prod_add]
  conv_rhs => rw [Multiset.filter_add_not]
  exact (associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI)).symm
private lemma qMemS_2 (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) (q : Ideal (𝓞 K))
    (hq : q.IsPrime)
    (h : (Multiset.filter (fun J => ¬ J ∉ S) (UniqueFactorizationMonoid.normalizedFactors I)).prod ≤ q) :
    q ∈ S := by
  classical
  obtain ⟨J, hJImpl, hJq⟩ := (hq.multiset_prod_le).mp h
  rw [Multiset.mem_filter] at hJImpl
  have hJpImpl : Prime J := UniqueFactorizationMonoid.prime_of_normalized_factor J hJImpl.1
  have hJmaxImpl : J.IsMaximal := (Ideal.isPrime_of_prime hJpImpl).isMaximal hJpImpl.ne_zero
  rw [← hJmaxImpl.eq_of_le hq.ne_top hJq]
  exact not_not.mp hJImpl.2
private lemma mLeFinInf (m p : Ideal (𝓞 K)) (hm : m ≠ ⊥) : m ≤ p ^ finInf K m p := by
  classical
  apply Ideal.le_of_dvd
  have h1 : Multiset.replicate (finInf K m p) p ≤ UniqueFactorizationMonoid.normalizedFactors m := by
    rw [← Multiset.le_count_iff_replicate_le]
    unfold finInf
    exact le_of_eq (by congr)
  have h2 := Multiset.prod_dvd_prod_of_le h1
  rw [Multiset.prod_replicate] at h2
  exact h2.trans (associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hm)).dvd
omit [NumberField K] in
private lemma mulIdentity_1326 (mvPolynomialBound_2 subIsSymm Rx SingleSubAddCancelCondition sα sβ n1 m1 n2Impl prodEqMul MulIdentityElimBoundCondition mulIdentityEqMatrix mulIdentityIdeal mulIdentityIdeal_2 : Ideal (𝓞 K))
    (hrel : sα * MulIdentityElimBoundCondition * mvPolynomialBound_2 = sβ * mulIdentityEqMatrix * subIsSymm) (h1 : n1 * MulIdentityElimBoundCondition = m1 * mulIdentityIdeal) (h2 : n2Impl * mulIdentityEqMatrix = prodEqMul * mulIdentityIdeal_2) :
    mvPolynomialBound_2 * Rx * sα * m1 * n2Impl * (SingleSubAddCancelCondition * mulIdentityIdeal) * (MulIdentityElimBoundCondition * mulIdentityEqMatrix) =
      subIsSymm * SingleSubAddCancelCondition * sβ * n1 * prodEqMul * (Rx * mulIdentityIdeal_2) * (MulIdentityElimBoundCondition * mulIdentityEqMatrix) := by
  calc mvPolynomialBound_2 * Rx * sα * m1 * n2Impl * (SingleSubAddCancelCondition * mulIdentityIdeal) * (MulIdentityElimBoundCondition * mulIdentityEqMatrix)
        = (sα * MulIdentityElimBoundCondition * mvPolynomialBound_2) * (n2Impl * mulIdentityEqMatrix) * (Rx * SingleSubAddCancelCondition * m1 * mulIdentityIdeal) := by ring
    _ = (sβ * mulIdentityEqMatrix * subIsSymm) * (prodEqMul * mulIdentityIdeal_2) * (Rx * SingleSubAddCancelCondition * m1 * mulIdentityIdeal) := by rw [hrel, h2]
    _ = (m1 * mulIdentityIdeal) * (sβ * mulIdentityEqMatrix * subIsSymm * prodEqMul * mulIdentityIdeal_2 * Rx * SingleSubAddCancelCondition) := by ring
    _ = (n1 * MulIdentityElimBoundCondition) * (sβ * mulIdentityEqMatrix * subIsSymm * prodEqMul * mulIdentityIdeal_2 * Rx * SingleSubAddCancelCondition) := by rw [h1]
    _ = subIsSymm * SingleSubAddCancelCondition * sβ * n1 * prodEqMul * (Rx * mulIdentityIdeal_2) * (MulIdentityElimBoundCondition * mulIdentityEqMatrix) := by ring
theorem subgroupBound_4 (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ p ∈ T, p.IsMaximal ∧ ¬ m ≤ p) (hM : IdealSpanCondition_4 M fun Q => Q.under (𝓞 K) ∈ T) :
    (subgroupInProof_39 K M (T ∪ valueEqZero_7 K m) (finInf K m) ⊔ subgroupInProof_31 K (T ∪ valueEqZero_7 K m)).index ≤
      cardQuotInProof K M m := by
  classical
  have hS : valueEqZero_7 K m ⊆ T ∪ valueEqZero_7 K m := Finset.subset_union_right
  obtain ⟨Φ, hΦ⟩ := quotientCarrierIdentity (M := M) m hm (T ∪ valueEqZero_7 K m) hS
  have hpos := valuePos_75 (M := M) m hm
  have hfin : Finite (AlgebraMapCondition_5.QuotientCarrier K M m) := by
    apply Nat.finite_of_card_ne_zero
    rw [AlgebraMapCondition_5.cardIdentity_23]
    exact hpos.ne'
  have hkerImpl : Φ.ker.index ≤ cardQuotInProof K M m := by
    rw [Subgroup.index_ker, ← AlgebraMapCondition_5.cardIdentity_23]
    calc Nat.card Φ.range ≤ Nat.card (AlgebraMapCondition_5.QuotientCarrier K M m)ˣ := Subgroup.card_le_card_group _
      _ ≤ Nat.card (AlgebraMapCondition_5.QuotientCarrier K M m) :=
        Nat.card_le_card_of_injective _ Units.val_injective
  have hKerEqBy_2 : 0 < Φ.ker.index := by
    rw [Subgroup.index_ker]
    exact Nat.card_pos
  suffices lenInProof_12 : Φ.ker ≤ subgroupInProof_39 K M (T ∪ valueEqZero_7 K m) (finInf K m) ⊔ subgroupInProof_31 K (T ∪ valueEqZero_7 K m) from
    (Nat.le_of_dvd hKerEqBy_2 (Subgroup.index_dvd_of_le lenInProof_12)).trans hkerImpl
  intro a ha
  rw [MonoidHom.mem_ker] at ha
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (𝓞 K) (a : K)
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hIsIntegralIdentity : (y : K) ≠ 0 := by exact_mod_cast hy0
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hxy
    exact a.ne_zero hxy.symm
  have hxK : (x : K) ≠ 0 := by exact_mod_cast hx0
  have haK : (a : K) = (x : K) / (y : K) := hxy.symm
  have hAEqUnits : a = Units.mk0 (x : K) hxK * (Units.mk0 (y : K) hIsIntegralIdentity)⁻¹ := by
    ext
    simp [haK, div_eq_mul_inv]
  have hUnitsIdentity_10 : Φ (Units.mk0 (x : K) hxK) = Φ (Units.mk0 (y : K) hIsIntegralIdentity) := by
    rw [hAEqUnits, map_mul, map_inv, mul_inv_eq_one] at ha
    exact ha
  have hAevalIdentity_7 := congrArg Units.val hUnitsIdentity_10
  rw [hΦ _ x hx0 rfl, hΦ _ y hy0 rfl, AlgebraMapCondition_5.quotientCarrier_5] at hAevalIdentity_7
  obtain ⟨α, β, A, B, hα, hβ, hA, hB, -, -, hrel⟩ := hAevalIdentity_7
  obtain ⟨adjoinMembership_3, a₁, b₁, ha₁, hb₁, hJA, hMvPolynomialIdentity_6, hAdjoinMembership_9⟩ := hM A hA
  obtain ⟨JB, a₂, b₂, ha₂, hb₂, hJB, hBeq, hIntNorm_4⟩ := hM B hB
  have extInProof_15 : ∀ b : 𝓞 M, Algebra.norm K (b : M) = ((Algebra.intNorm (𝓞 K) (𝓞 M) b : 𝓞 K) : K) :=
    fun b => (Algebra.algebraMap_intNorm (L := M) b).symm
  have inlInr : ∀ b : 𝓞 M, b ≠ 0 → Algebra.intNorm (𝓞 K) (𝓞 M) b ≠ 0 :=
    fun b hb => Algebra.intNorm_ne_zero.mpr hb
  have hIdealIdentity_41 : ∀ (c d : 𝓞 M) (I J : Ideal (𝓞 M)), Ideal.span {c} * I = Ideal.span {d} * J →
      Ideal.span {Algebra.intNorm (𝓞 K) (𝓞 M) c} * Ideal.relNorm (𝓞 K) I =
        Ideal.span {Algebra.intNorm (𝓞 K) (𝓞 M) d} * Ideal.relNorm (𝓞 K) J := by
    intro c d I J h
    rw [← Ideal.relNorm_singleton, ← Ideal.relNorm_singleton, ← map_mul, ← map_mul, h]
  have hN1 := hIdealIdentity_41 a₁ b₁ A adjoinMembership_3 hMvPolynomialIdentity_6
  have hN2 := hIdealIdentity_41 a₂ b₂ B JB hBeq
  have hx' : Ideal.span {x} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hy' : Ideal.span {y} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hxs := iEqIdeal (T ∪ valueEqZero_7 K m) _ hx'
  have hysImpl := iEqIdeal (T ∪ valueEqZero_7 K m) _ hy'
  obtain ⟨Rx, castAddInProof_7⟩ : ∃ R, R = (Multiset.filter (fun J => ¬ J ∉ T ∪ valueEqZero_7 K m)
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x}))).prod := ⟨_, rfl⟩
  obtain ⟨SingleSubAddCancelCondition, natAddInProof_5⟩ : ∃ R, R = (Multiset.filter (fun J => ¬ J ∉ T ∪ valueEqZero_7 K m)
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {y}))).prod := ⟨_, rfl⟩
  rw [← castAddInProof_7] at hxs
  rw [← natAddInProof_5] at hysImpl
  have hUnionIdentity_17 : ∀ q : Ideal (𝓞 K), q.IsPrime → Rx ≤ q → q ∈ T ∪ valueEqZero_7 K m :=
    fun q hq h => qMemS_2 _ _ q hq (castAddInProof_7 ▸ h)
  have hUnionIdentity_10 : ∀ q : Ideal (𝓞 K), q.IsPrime → SingleSubAddCancelCondition ≤ q → q ∈ T ∪ valueEqZero_7 K m :=
    fun q hq h => qMemS_2 _ _ q hq (natAddInProof_5 ▸ h)
  have hIdealDistinct_17 : Ideal.relNorm (𝓞 K) A * Ideal.relNorm (𝓞 K) B ≠ 0 :=
    mul_ne_zero ((Ideal.relNorm_eq_bot_iff).not.mpr hA) ((Ideal.relNorm_eq_bot_iff).not.mpr hB)
  have hXY : Ideal.span {x * α * Algebra.intNorm (𝓞 K) (𝓞 M) b₁ * Algebra.intNorm (𝓞 K) (𝓞 M) a₂} *
      (SingleSubAddCancelCondition * Ideal.relNorm (𝓞 K) adjoinMembership_3) =
      Ideal.span {y * β * Algebra.intNorm (𝓞 K) (𝓞 M) a₁ * Algebra.intNorm (𝓞 K) (𝓞 M) b₂} *
      (Rx * Ideal.relNorm (𝓞 K) JB) := by
    apply mul_right_cancel₀ hIdealDistinct_17
    simp only [← Ideal.span_singleton_mul_span_singleton]
    rw [hxs, hysImpl]
    exact mulIdentity_1326 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrel hN1 hN2
  have hDegreeEqLeTrans : (α : K) ≠ 0 := by exact_mod_cast hα.1
  have realInProof_93 : (β : K) ≠ 0 := by exact_mod_cast hβ.1
  have hNeIdentity : ∀ c : 𝓞 M, c ≠ 0 → (c : M) ≠ 0 := fun c hc => by exact_mod_cast hc
  let y₀ : Mˣ := Units.mk0 (((b₁ : M) * (a₂ : M)) / ((a₁ : M) * (b₂ : M)))
    (div_ne_zero (mul_ne_zero (hNeIdentity _ hb₁) (hNeIdentity _ ha₂)) (mul_ne_zero (hNeIdentity _ ha₁) (hNeIdentity _ hb₂)))
  let n : Kˣ := Units.map (Algebra.norm K : M →* K) y₀
  have hy₀ : ((y₀ : Mˣ) : M) * ((a₁ : M) * (b₂ : M)) = (b₁ : M) * (a₂ : M) := by
    simp only [y₀, Units.val_mk0]
    field_simp [hNeIdentity _ ha₁, hNeIdentity _ hb₂]
  have hn : (n : K) * (((Algebra.intNorm (𝓞 K) (𝓞 M) a₁ : 𝓞 K) : K) *
      ((Algebra.intNorm (𝓞 K) (𝓞 M) b₂ : 𝓞 K) : K)) =
      ((Algebra.intNorm (𝓞 K) (𝓞 M) b₁ : 𝓞 K) : K) * ((Algebra.intNorm (𝓞 K) (𝓞 M) a₂ : 𝓞 K) : K) := by
    rw [← extInProof_15, ← extInProof_15, ← extInProof_15, ← extInProof_15]
    calc (n : K) * (Algebra.norm K (a₁ : M) * Algebra.norm K (b₂ : M))
        = Algebra.norm K (((y₀ : Mˣ) : M) * ((a₁ : M) * (b₂ : M))) := by
          rw [map_mul, map_mul]; rfl
      _ = Algebra.norm K ((b₁ : M) * (a₂ : M)) := by rw [hy₀]
      _ = Algebra.norm K (b₁ : M) * Algebra.norm K (a₂ : M) := map_mul _ _ _
  have hn_mem : n ∈ hqGrp_48 K M := ⟨y₀, rfl⟩
  let w : Kˣ := Units.mk0 (β : K) realInProof_93 * (Units.mk0 (α : K) hDegreeEqLeTrans)⁻¹ * n⁻¹
  have computableGtIdentity : a = w * (a * w⁻¹) := by rw [mul_comm a w⁻¹, mul_inv_cancel_left]
  rw [computableGtIdentity]
  refine Subgroup.mul_mem_sup ?_ ?_
  · rw [subgroupInProof_39, Subgroup.mem_inf]
    constructor
    · rw [embeddingOfIsRealIff]
      intro v hvImpl
      have h1 := hα.2.2 v hvImpl
      have h2 := hβ.2.2 v hvImpl
      have h3 : 0 < embedding_of_isReal v.2 (n : K) := embeddingOfIsRealPos_5 v hvImpl _ y₀.ne_zero
      simp only [w, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, map_mul, map_inv₀]
      exact mul_pos (mul_pos h2 (inv_pos.mpr h1)) (inv_pos.mpr h3)
    · rw [Subgroup.mem_iInf]
      intro p
      rw [Subgroup.mem_iInf]
      intro hpS
      refine Subgroup.mul_mem _ ?_ (le_sup_right (a := hqGrp_20 K p (finInf K m p))
        (Subgroup.inv_mem _ hn_mem))
      by_cases hpmImpl : p ∈ valueEqZero_7 K m
      · refine le_sup_left (b := hqGrp_48 K M) ?_
        have hUniqueFactorizationMonoidEq : p ∈ UniqueFactorizationMonoid.normalizedFactors m := Multiset.mem_toFinset.mp hpmImpl
        have hpP : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hUniqueFactorizationMonoidEq
        have hpI : p.IsPrime := Ideal.isPrime_of_prime hpP
        have hmp : m ≤ p := Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hUniqueFactorizationMonoidEq)
        have hmkImpl := mLeFinInf m p hm
        have hnot : ∀ c : 𝓞 K, c - 1 ∈ m → c ∉ p := by
          intro c hc hcp
          apply hpI.ne_top
          rw [Ideal.eq_top_iff_one]
          have := p.sub_mem hcp (hmp hc)
          rwa [sub_sub_cancel] at this
        rw [powIff p (finInf K m p)]
        refine ⟨β, α, hnot β hβ.2.1, hnot α hα.2.1, ?_, ?_⟩
        · simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
          field_simp
        · apply hmkImpl
          have := m.sub_mem hβ.2.1 hα.2.1
          rwa [sub_sub_sub_cancel_right] at this
      · have hpT : p ∈ T := by
          rcases Finset.mem_union.mp hpS with h | h
          · exact h
          · exact absurd h hpmImpl
        have hmult : finInf K m p = 0 :=
          Multiset.count_eq_zero.mpr (fun h => hpmImpl (Multiset.mem_toFinset.mpr h))
        rw [hmult]
        have hIsMaximalEqIdeal := (hT p hpT).1
        let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
          ⟨p, hIsMaximalEqIdeal.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hIsMaximalEqIdeal (RingOfIntegers.not_isField K)⟩
        refine (subgroupIffAsIdeal (M := M) v _).mpr ?_
        have hspImpl : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K))
            ((Units.mk0 (β : K) realInProof_93 * (Units.mk0 (α : K) hDegreeEqLeTrans)⁻¹ : Kˣ) : K) =
            FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β) *
              (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K α))⁻¹ := by
          rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.spanSingleton_mul_spanSingleton]
          simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
        have hsα : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K α) ≠ 0 :=
          FractionalIdeal.spanSingleton_ne_zero_iff.mpr hDegreeEqLeTrans
        have hSDistinct : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β) ≠ 0 :=
          FractionalIdeal.spanSingleton_ne_zero_iff.mpr realInProof_93
        rw [hspImpl, FractionalIdeal.count_mul K v hSDistinct (inv_ne_zero hsα), FractionalIdeal.count_inv]
        have hf := congrArg (fun I : Ideal (𝓞 K) => (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) hrel
        simp only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton] at hf
        have hCNotMemAdjoin : ((Ideal.relNorm (𝓞 K) A : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr ((Ideal.relNorm_eq_bot_iff).not.mpr hA)
        have hCBound_2 : ((Ideal.relNorm (𝓞 K) B : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr ((Ideal.relNorm_eq_bot_iff).not.mpr hB)
        have hcx : ((idealInProof_38 (T ∪ valueEqZero_7 K m) (Ideal.span {x}) : Ideal (𝓞 K)) :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr (idealNeIsCoprime_3 m hm _ hS _ hx').1
        have hcyImpl : ((idealInProof_38 (T ∪ valueEqZero_7 K m) (Ideal.span {y}) : Ideal (𝓞 K)) :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr (idealNeIsCoprime_3 m hm _ hS _ hy').1
        have hc := congrArg (FractionalIdeal.count K v) hf
        rw [FractionalIdeal.count_mul K v (mul_ne_zero hsα hCNotMemAdjoin) hcx,
          FractionalIdeal.count_mul K v hsα hCNotMemAdjoin,
          FractionalIdeal.count_mul K v (mul_ne_zero hSDistinct hCBound_2) hcyImpl,
          FractionalIdeal.count_mul K v hSDistinct hCBound_2] at hc
        have hzeroImpl : ∀ I : Ideal (𝓞 K), FractionalIdeal.count K v
            ((idealInProof_38 (T ∪ valueEqZero_7 K m) I : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0 := by
          intro I
          apply fractionalIdealEqZero_3
          intro P hP
          rw [Multiset.mem_filter] at hP
          refine ⟨UniqueFactorizationMonoid.prime_of_normalized_factor P hP.1, ?_⟩
          rintro rfl
          exact hP.2 hpS
        rw [hzeroImpl, hzeroImpl] at hc
        have hdA := asIdealDvdFractionalIdeal (M := M) v A hA
        have hdB := asIdealDvdFractionalIdeal (M := M) v B hB
        have heq : FractionalIdeal.count K v
              (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β)) +
            -FractionalIdeal.count K v
              (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K α)) =
            FractionalIdeal.count K v
              ((Ideal.relNorm (𝓞 K) A : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) -
            FractionalIdeal.count K v
              ((Ideal.relNorm (𝓞 K) B : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
          linarith
        rw [heq]
        exact dvd_sub hdA hdB
  · rw [subgroupInProof_31, Subgroup.mem_iInf]
    intro q
    rw [Subgroup.mem_iInf]
    rintro ⟨hIsMaximalIdentity, hqS⟩
    refine aMemSubgroup_2 q hIsMaximalIdentity.isPrime _ _ _ ?_ ?_ _ _ hXY ?_ ?_
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hy0 hβ.1) (inlInr _ ha₁)) (inlInr _ hb₂)
    · have hwK : ((a * w⁻¹ : Kˣ) : K) = (x : K) * (α : K) * (n : K) / ((y : K) * (β : K)) := by
        simp only [w, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, haK]
        field_simp
      rw [hwK, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hIsIntegralIdentity realInProof_93)]
      push_cast
      linear_combination ((x : K) * (α : K) * (y : K) * (β : K)) * hn
    · intro h
      rcases (hIsMaximalIdentity.isPrime.mul_le).mp h with h | h
      · exact hqS (hUnionIdentity_10 q hIsMaximalIdentity.isPrime h)
      · obtain ⟨Q, hQ, isCoprimeIdeal_4, hQq⟩ := isMaximalEqQ adjoinMembership_3 hJA q hIsMaximalIdentity.isPrime h
        exact hqS (Finset.mem_union_left _ (hQq ▸ hAdjoinMembership_9 Q hQ isCoprimeIdeal_4))
    · intro h
      rcases (hIsMaximalIdentity.isPrime.mul_le).mp h with h | h
      · exact hqS (hUnionIdentity_17 q hIsMaximalIdentity.isPrime h)
      · obtain ⟨Q, hQ, isCoprimeIdeal_4, hQq⟩ := isMaximalEqQ JB hJB q hIsMaximalIdentity.isPrime h
        exact hqS (Finset.mem_union_left _ (hQq ▸ hIntNorm_4 Q hQ isCoprimeIdeal_4))
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/LocalIndexLeSubgroup.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
theorem localIndexLeSubgroup (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ p ∈ T, p.IsMaximal ∧ ¬ m ≤ p)
    (isDedekindDomainHeightOneSpectrum_8 : ∀ p : Ideal (𝓞 K), p.IsMaximal → IdealIsMaximalCondition K M p → m ≤ p)
    (hM : IdealSpanCondition_4 M fun Q => Q.under (𝓞 K) ∈ T) :
    (∏ p ∈ T ∪ valueEqZero_7 K m, localIndexImpl K M p (finInf K m p)) * 2 ^ (infinitePlaceIsReal_2 K M).card ≤
      cardQuotInProof K M m *
        (subgroupInProof_39 K M (T ∪ valueEqZero_7 K m) (finInf K m)).relIndex (subgroupInProof_31 K (T ∪ valueEqZero_7 K m)) := by
  classical
  set S := T ∪ valueEqZero_7 K m with hSdef
  set W := subgroupInProof_39 K M S (finInf K m) with hW
  set E := subgroupInProof_31 K S with hE
  have hS : ∀ p ∈ S, p.IsMaximal := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (hT p h).1
    · have hp' : p ∈ UniqueFactorizationMonoid.normalizedFactors m := Multiset.mem_toFinset.mp h
      have hpr : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hp'
      have hpi : p.IsPrime := (Ideal.prime_iff_isPrime hpr.ne_zero).mp hpr
      exact hpi.isMaximal hpr.ne_zero
  have h1 := localIndexLeIndex (M := M) S hS (finInf K m)
  have h2 := subgroupBound_4 (M := M) m hm T (fun p h => ⟨(hT p h).1, (hT p h).2⟩) hM
  have h3 : W.relIndex (W ⊔ E) * (W ⊔ E).index = W.index :=
    Subgroup.relIndex_mul_index le_sup_left
  have h4 : W.relIndex (W ⊔ E) = W.relIndex E := Subgroup.relIndex_sup_left E W
  rw [h4] at h3
  calc (∏ p ∈ S, localIndexImpl K M p (finInf K m p)) * 2 ^ (infinitePlaceIsReal_2 K M).card ≤ W.index := h1
    _ = W.relIndex E * (W ⊔ E).index := h3.symm
    _ ≤ W.relIndex E * cardQuotInProof K M m := Nat.mul_le_mul_left _ h2
    _ = cardQuotInProof K M m * W.relIndex E := Nat.mul_comm _ _
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/SubmoduleFieldCondition.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace HQEnd
noncomputable section
variable {A : Type*} [AddCommGroup A]
def hqEnd (σ : AddMonoid.End A) (n : ℕ) : AddMonoid.End A := ∑ i ∈ Finset.range n, σ ^ i
def submoduleField (σ : AddMonoid.End A) (n : ℕ) : Type _ :=
  (1 - σ).ker ⧸ (hqEnd σ n).range.addSubgroupOf (1 - σ).ker
def kerObj (σ : AddMonoid.End A) (n : ℕ) : Type _ :=
  (hqEnd σ n).ker ⧸ (1 - σ).range.addSubgroupOf (hqEnd σ n).ker
def hqCardSub (σ : AddMonoid.End A) (n : ℕ) : ℚ := (Nat.card (submoduleField σ n) : ℚ) / Nat.card (kerObj σ n)
instance (σ : AddMonoid.End A) (n : ℕ) : AddCommGroup (submoduleField σ n) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))
instance (σ : AddMonoid.End A) (n : ℕ) : AddCommGroup (kerObj σ n) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))
def hqEnd_6 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ) :
    AddMonoid.End (Fin d → B) where
  toFun f i := if h : i.val + 1 < d then f ⟨i.val + 1, h⟩ else τ (f ⟨0, Fin.pos i⟩)
  map_zero' := by
    funext i
    by_cases h : i.val + 1 < d <;> simp [h]
  map_add' f g := by
    funext i
    by_cases h : i.val + 1 < d <;> simp [h]
def hqEnd_5 {G : Type*} [CommGroup G] (φ : G →* G) : AddMonoid.End (Additive G) :=
  MonoidHom.toAdditive φ
def hqField (σ : AddMonoid.End A) (n : ℕ) : Prop := Finite (submoduleField σ n) ∧ Finite (kerObj σ n)
end
end HQEnd
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/RangeLeKer.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace HQEnd
variable {A : Type*} [AddCommGroup A]
theorem mulIdentity_1437 (σ : AddMonoid.End A) (n : ℕ) : hqEnd σ n * σ = σ * hqEnd σ n := by
  unfold hqEnd
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (pow_mul_comm' σ i)
theorem mulEqPow_61 (σ : AddMonoid.End A) (n : ℕ) : (1 - σ) * hqEnd σ n = 1 - σ ^ n := by
  unfold hqEnd
  exact mul_neg_geom_sum σ n
theorem rangeLeKer (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    (hqEnd σ n).range ≤ (1 - σ).ker := by
  rintro _ ⟨a, rfl⟩
  change ((1 - σ) * hqEnd σ n) a = 0
  rw [mulEqPow_61, hσ, sub_self]
  rfl
theorem rangeLeKer_2 (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    (1 - σ).range ≤ (hqEnd σ n).ker := by
  rintro _ ⟨a, rfl⟩
  change (hqEnd σ n * (1 - σ)) a = 0
  have h : hqEnd σ n * (1 - σ) = (1 - σ) * hqEnd σ n := by
    rw [mul_sub, sub_mul, mul_one, one_mul, mulIdentity_1437]
  rw [h, mulEqPow_61, hσ, sub_self]
  rfl
end HQEnd
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/ExistsSubmoduleFieldExact.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace HQEnd
variable {A : Type*} [AddCommGroup A]
private structure RealDepData (X Y Z : Type*) [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] where
  f : X →+ Y
  g : Y →+ Z
  hf : Function.Injective f
  hg : Function.Surjective g
  hfg : Function.Exact f g
  InrGtCondition : X →+ X
  FixMemMvPolynomialSymplecticGroup : X →+ X
  PB : Y →+ Y
  valuationSubringOver : Y →+ Y
  submoduleInProof_14 : Z →+ Z
  IntermediateFieldCondition_2 : Z →+ Z
  mvPolynomialPowerSeries : ∀ a, f (InrGtCondition a) = PB (f a)
  mvPolynomialEval_2 : ∀ a, f (FixMemMvPolynomialSymplecticGroup a) = valuationSubringOver (f a)
  constInProof_2 : ∀ b, g (PB b) = submoduleInProof_14 (g b)
  matrixGeneralLinearGroup_3 : ∀ b, g (valuationSubringOver b) = IntermediateFieldCondition_2 (g b)
  hValueEqZero_13 : ∀ b, PB (valuationSubringOver b) = 0
  hValueEqZero_14 : ∀ b, valuationSubringOver (PB b) = 0
namespace RealDepData
private def swap {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) : RealDepData X Y Z where
  f := K.f
  g := K.g
  hf := K.hf
  hg := K.hg
  hfg := K.hfg
  InrGtCondition := K.FixMemMvPolynomialSymplecticGroup
  FixMemMvPolynomialSymplecticGroup := K.InrGtCondition
  PB := K.valuationSubringOver
  valuationSubringOver := K.PB
  submoduleInProof_14 := K.IntermediateFieldCondition_2
  IntermediateFieldCondition_2 := K.submoduleInProof_14
  mvPolynomialPowerSeries := K.mvPolynomialEval_2
  mvPolynomialEval_2 := K.mvPolynomialPowerSeries
  constInProof_2 := K.matrixGeneralLinearGroup_3
  matrixGeneralLinearGroup_3 := K.constInProof_2
  hValueEqZero_13 := K.hValueEqZero_14
  hValueEqZero_14 := K.hValueEqZero_13
private def kerInProof_3 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) : K.InrGtCondition.ker →+ K.PB.ker :=
  AddMonoidHom.mk' (fun x => ⟨K.f (x : X), by
    rw [AddMonoidHom.mem_ker, ← K.mvPolynomialPowerSeries, AddMonoidHom.mem_ker.mp x.2, map_zero]⟩)
    (fun x y => Subtype.ext (map_add K.f (x : X) y))
private def kerSubmodule {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) : K.PB.ker →+ K.submoduleInProof_14.ker :=
  AddMonoidHom.mk' (fun x => ⟨K.g (x : Y), by
    rw [AddMonoidHom.mem_ker, ← K.constInProof_2, AddMonoidHom.mem_ker.mp x.2, map_zero]⟩)
    (fun x y => Subtype.ext (map_add K.g (x : Y) y))
private def kerRange {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) :
    (K.InrGtCondition.ker ⧸ K.FixMemMvPolynomialSymplecticGroup.range.addSubgroupOf K.InrGtCondition.ker) →+
      (K.PB.ker ⧸ K.valuationSubringOver.range.addSubgroupOf K.PB.ker) :=
  QuotientAddGroup.map _ _ K.kerInProof_3 (by
    intro x hx
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    rw [AddSubgroup.mem_addSubgroupOf] at hx
    obtain ⟨a, ha⟩ := hx
    exact ⟨K.f a, by rw [← K.mvPolynomialEval_2, ha]; rfl⟩)
private def kerRange_2 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) :
    (K.PB.ker ⧸ K.valuationSubringOver.range.addSubgroupOf K.PB.ker) →+
      (K.submoduleInProof_14.ker ⧸ K.IntermediateFieldCondition_2.range.addSubgroupOf K.submoduleInProof_14.ker) :=
  QuotientAddGroup.map _ _ K.kerSubmodule (by
    intro x hx
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    rw [AddSubgroup.mem_addSubgroupOf] at hx
    obtain ⟨a, ha⟩ := hx
    exact ⟨K.g a, by rw [← K.matrixGeneralLinearGroup_3, ha]; rfl⟩)
private theorem exists_liftImpl {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) (c : K.submoduleInProof_14.ker) :
    ∃ p : X × Y, K.g p.2 = c ∧ K.f p.1 = K.PB p.2 := by
  obtain ⟨b, hb⟩ := K.hg c
  have h0 : K.g (K.PB b) = 0 := by rw [K.constInProof_2, hb, AddMonoidHom.mem_ker.mp c.2]
  obtain ⟨a, ha⟩ := (K.hfg (K.PB b)).mp h0
  exact ⟨(a, b), hb, ha⟩
private theorem aMemKer_2 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) (a : X) (b : Y) (h : K.f a = K.PB b) :
    a ∈ K.FixMemMvPolynomialSymplecticGroup.ker := by
  rw [AddMonoidHom.mem_ker]
  apply K.hf
  rw [K.mvPolynomialEval_2, h, K.hValueEqZero_14, map_zero]
private theorem subMemRange {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) (a a' : X) (b b' : Y) (hb : K.g b = K.g b')
    (ha : K.f a = K.PB b) (ha' : K.f a' = K.PB b') : a - a' ∈ K.InrGtCondition.range := by
  have h0 : K.g (b - b') = 0 := by rw [map_sub, hb, sub_self]
  obtain ⟨x, hx⟩ := (K.hfg (b - b')).mp h0
  refine ⟨x, K.hf ?_⟩
  rw [K.mvPolynomialPowerSeries, hx, map_sub, map_sub, ha, ha']
private noncomputable def kerRange_3 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) (c : K.submoduleInProof_14.ker) :
    K.FixMemMvPolynomialSymplecticGroup.ker ⧸ K.InrGtCondition.range.addSubgroupOf K.FixMemMvPolynomialSymplecticGroup.ker :=
  QuotientAddGroup.mk ⟨(Classical.choose (K.exists_liftImpl c)).1,
    K.aMemKer_2 _ _ (Classical.choose_spec (K.exists_liftImpl c)).2⟩
private theorem kerRangeEqQuotientAddGroup {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) (c : K.submoduleInProof_14.ker) (a : X) (b : Y) (hb : K.g b = c)
    (ha : K.f a = K.PB b) :
    K.kerRange_3 c = QuotientAddGroup.mk ⟨a, K.aMemKer_2 a b ha⟩ := by
  have hs := Classical.choose_spec (K.exists_liftImpl c)
  unfold kerRange_3
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  have := K.subMemRange a _ b _ (hb.trans hs.1.symm) ha hs.2
  have e : (↑(-(⟨(Classical.choose (K.exists_liftImpl c)).1,
      K.aMemKer_2 _ _ hs.2⟩ : K.FixMemMvPolynomialSymplecticGroup.ker) + ⟨a, K.aMemKer_2 a b ha⟩) : X) =
      a - (Classical.choose (K.exists_liftImpl c)).1 := by
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
    abel
  rw [e]
  exact this
private noncomputable def submoduleKer {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) :
    K.submoduleInProof_14.ker →+ (K.FixMemMvPolynomialSymplecticGroup.ker ⧸ K.InrGtCondition.range.addSubgroupOf K.FixMemMvPolynomialSymplecticGroup.ker) :=
  AddMonoidHom.mk' K.kerRange_3 (fun c c' => by
    have h1 := Classical.choose_spec (K.exists_liftImpl c)
    have h2 := Classical.choose_spec (K.exists_liftImpl c')
    rw [K.kerRangeEqQuotientAddGroup (c + c') ((Classical.choose (K.exists_liftImpl c)).1 +
      (Classical.choose (K.exists_liftImpl c')).1)
      ((Classical.choose (K.exists_liftImpl c)).2 + (Classical.choose (K.exists_liftImpl c')).2)
      (by rw [map_add, h1.1, h2.1]; rfl) (by rw [map_add, map_add, h1.2, h2.2])]
    rfl)
private theorem submoduleKerEqKerRange {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) (c : K.submoduleInProof_14.ker) : K.submoduleKer c = K.kerRange_3 c := rfl
private noncomputable def delta {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) :
    (K.submoduleInProof_14.ker ⧸ K.IntermediateFieldCondition_2.range.addSubgroupOf K.submoduleInProof_14.ker) →+
      (K.FixMemMvPolynomialSymplecticGroup.ker ⧸ K.InrGtCondition.range.addSubgroupOf K.FixMemMvPolynomialSymplecticGroup.ker) :=
  QuotientAddGroup.lift _ K.submoduleKer (by
    intro c hc
    rw [AddSubgroup.mem_addSubgroupOf] at hc
    obtain ⟨c', hc'⟩ := hc
    obtain ⟨b', hb'⟩ := K.hg c'
    rw [AddMonoidHom.mem_ker, submoduleKerEqKerRange,
      K.kerRangeEqQuotientAddGroup c 0 (K.valuationSubringOver b') (by rw [K.matrixGeneralLinearGroup_3, hb', hc']) (by rw [map_zero, K.hValueEqZero_13])]
    rfl)
private theorem kerRangeEqQuotientAddGroup_3 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) (x : K.InrGtCondition.ker) :
    K.kerRange (QuotientAddGroup.mk x) = QuotientAddGroup.mk (K.kerInProof_3 x) := rfl
private theorem kerRangeEqQuotientAddGroup_2 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) (x : K.PB.ker) :
    K.kerRange_2 (QuotientAddGroup.mk x) = QuotientAddGroup.mk (K.kerSubmodule x) := rfl
private theorem deltaEqKerRange {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) (c : K.submoduleInProof_14.ker) :
    K.delta (QuotientAddGroup.mk c) = K.kerRange_3 c := rfl
private theorem exactKerRange {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) : Function.Exact K.kerRange K.kerRange_2 := by
  intro y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  constructor
  · intro h
    rw [kerRangeEqQuotientAddGroup_2, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h
    obtain ⟨c', hc'⟩ := h
    have hc2Impl : K.IntermediateFieldCondition_2 c' = K.g (x : Y) := hc'
    obtain ⟨b', hb'⟩ := K.hg c'
    have h0 : K.g ((x : Y) - K.valuationSubringOver b') = 0 := by rw [map_sub, K.matrixGeneralLinearGroup_3, hb', hc2Impl, sub_self]
    obtain ⟨a, ha⟩ := (K.hfg _).mp h0
    have hPa : K.InrGtCondition a = 0 := K.hf (by
      rw [K.mvPolynomialPowerSeries, ha, map_sub, K.hValueEqZero_13, AddMonoidHom.mem_ker.mp x.2, sub_zero, map_zero])
    refine ⟨QuotientAddGroup.mk ⟨a, hPa⟩, ?_⟩
    rw [kerRangeEqQuotientAddGroup_3, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    refine ⟨b', ?_⟩
    show K.valuationSubringOver b' = -(K.f a) + (x : Y)
    rw [ha]
    abel
  · rintro ⟨z, hz⟩
    rw [← hz]
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [kerRangeEqQuotientAddGroup_3, kerRangeEqQuotientAddGroup_2, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    refine ⟨0, ?_⟩
    show K.IntermediateFieldCondition_2 0 = K.g (K.f (a : X))
    rw [map_zero, (K.hfg (K.f (a : X))).mpr ⟨a, rfl⟩]
private theorem exactKerRange_2 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) : Function.Exact K.kerRange_2 K.delta := by
  intro y
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hs := Classical.choose_spec (K.exists_liftImpl c)
  constructor
  · intro h
    rw [deltaEqKerRange, K.kerRangeEqQuotientAddGroup c _ _ hs.1 hs.2, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf] at h
    obtain ⟨a'', ha''⟩ := h
    have ha2Impl : K.InrGtCondition a'' = (Classical.choose (K.exists_liftImpl c)).1 := ha''
    have hkerImpl : (Classical.choose (K.exists_liftImpl c)).2 - K.f a'' ∈ K.PB.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, ← K.mvPolynomialPowerSeries, ha2Impl, hs.2, sub_self]
    refine ⟨QuotientAddGroup.mk ⟨_, hkerImpl⟩, ?_⟩
    rw [kerRangeEqQuotientAddGroup_2]
    congr 1
    apply Subtype.ext
    show K.g ((Classical.choose (K.exists_liftImpl c)).2 - K.f a'') = c
    rw [map_sub, hs.1, (K.hfg _).mpr ⟨a'', rfl⟩, sub_zero]
  · rintro ⟨z, hz⟩
    rw [← hz]
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [kerRangeEqQuotientAddGroup_2, deltaEqKerRange,
      K.kerRangeEqQuotientAddGroup _ 0 (b : Y) rfl (by rw [map_zero, AddMonoidHom.mem_ker.mp b.2])]
    rfl
private theorem exactDelta {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) : Function.Exact K.delta K.swap.kerRange := by
  intro y
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  constructor
  · intro h
    have h2 := (kerRangeEqQuotientAddGroup_3 K.swap a).symm.trans h
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h2
    obtain ⟨b, hb⟩ := h2
    have hb' : K.f (a : X) = K.PB b := hb.symm
    have hc : K.g b ∈ K.submoduleInProof_14.ker := by
      rw [AddMonoidHom.mem_ker, ← K.constInProof_2, ← hb', (K.hfg _).mpr ⟨_, rfl⟩]
    refine ⟨QuotientAddGroup.mk ⟨K.g b, hc⟩, ?_⟩
    rw [deltaEqKerRange, K.kerRangeEqQuotientAddGroup _ (a : X) b rfl hb']
  · rintro ⟨z, hz⟩
    rw [← hz]
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective z
    have hs := Classical.choose_spec (K.exists_liftImpl c)
    rw [deltaEqKerRange, K.kerRangeEqQuotientAddGroup c _ _ hs.1 hs.2]
    refine (kerRangeEqQuotientAddGroup_3 K.swap ⟨(Classical.choose (K.exists_liftImpl c)).1,
      K.aMemKer_2 _ _ hs.2⟩).trans ?_
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact ⟨(Classical.choose (K.exists_liftImpl c)).2, hs.2.symm⟩
end RealDepData
theorem existsSubmoduleFieldExact {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (σA : AddMonoid.End A) (hqEnd_9 : AddMonoid.End B) (hqEnd_11 : AddMonoid.End C) (n : ℕ)
    (f : A →+ B) (g : B →+ C) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (hfσ : ∀ a, f (σA a) = hqEnd_9 (f a)) (finiteIndexInProof_21 : ∀ b, g (hqEnd_9 b) = hqEnd_11 (g b))
    (hA : σA ^ n = 1) (hB : hqEnd_9 ^ n = 1) (hC : hqEnd_11 ^ n = 1) :
    ∃ (f₀ : submoduleField σA n →+ submoduleField hqEnd_9 n) (f₁ : submoduleField hqEnd_9 n →+ submoduleField hqEnd_11 n) (f₂ : submoduleField hqEnd_11 n →+ kerObj σA n)
      (f₃ : kerObj σA n →+ kerObj hqEnd_9 n) (f₄ : kerObj hqEnd_9 n →+ kerObj hqEnd_11 n) (f₅ : kerObj hqEnd_11 n →+ submoduleField σA n),
      Function.Exact f₀ f₁ ∧ Function.Exact f₁ f₂ ∧ Function.Exact f₂ f₃ ∧
      Function.Exact f₃ f₄ ∧ Function.Exact f₄ f₅ ∧ Function.Exact f₅ f₀ := by
  have hpf : ∀ (i : ℕ) (a : A), f ((σA ^ i) a) = (hqEnd_9 ^ i) (f a) := by
    intro i
    induction i with
    | zero => intro a; rfl
    | succ i ih =>
      intro a
      rw [pow_succ', pow_succ']
      exact (hfσ _).trans (congrArg hqEnd_9 (ih a))
  have hpg : ∀ (i : ℕ) (b : B), g ((hqEnd_9 ^ i) b) = (hqEnd_11 ^ i) (g b) := by
    intro i
    induction i with
    | zero => intro b; rfl
    | succ i ih =>
      intro b
      rw [pow_succ', pow_succ']
      exact (finiteIndexInProof_21 _).trans (congrArg hqEnd_11 (ih b))
  have hsfImpl : ∀ (m : ℕ) (x : _), f ((∑ i ∈ Finset.range m, σA ^ i) x) =
      (∑ i ∈ Finset.range m, hqEnd_9 ^ i) (f x) := by
    intro m
    induction m with
    | zero =>
      intro x
      rw [Finset.sum_range_zero, Finset.sum_range_zero]
      exact map_zero f
    | succ m ih =>
      intro x
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      show f ((∑ i ∈ Finset.range m, σA ^ i) x + (σA ^ m) x) =
        (∑ i ∈ Finset.range m, hqEnd_9 ^ i) (f x) + (hqEnd_9 ^ m) (f x)
      rw [map_add, ih, hpf]
  have hsg : ∀ (m : ℕ) (x : _), g ((∑ i ∈ Finset.range m, hqEnd_9 ^ i) x) =
      (∑ i ∈ Finset.range m, hqEnd_11 ^ i) (g x) := by
    intro m
    induction m with
    | zero =>
      intro x
      rw [Finset.sum_range_zero, Finset.sum_range_zero]
      exact map_zero g
    | succ m ih =>
      intro x
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      show g ((∑ i ∈ Finset.range m, hqEnd_9 ^ i) x + (hqEnd_9 ^ m) x) =
        (∑ i ∈ Finset.range m, hqEnd_11 ^ i) (g x) + (hqEnd_11 ^ m) (g x)
      rw [map_add, ih, hpg]
  let K : RealDepData A B C :=
    { f := f, g := g, hf := hf, hg := hg, hfg := hfg
      InrGtCondition := ((1 - σA : AddMonoid.End A) : A →+ A)
      FixMemMvPolynomialSymplecticGroup := (hqEnd σA n : A →+ A)
      PB := ((1 - hqEnd_9 : AddMonoid.End B) : B →+ B)
      valuationSubringOver := (hqEnd hqEnd_9 n : B →+ B)
      submoduleInProof_14 := ((1 - hqEnd_11 : AddMonoid.End C) : C →+ C)
      IntermediateFieldCondition_2 := (hqEnd hqEnd_11 n : C →+ C)
      mvPolynomialPowerSeries := fun a => by
        show f (a - σA a) = f a - hqEnd_9 (f a)
        rw [map_sub, hfσ]
      mvPolynomialEval_2 := fun a => hsfImpl n a
      constInProof_2 := fun b => by
        show g (b - hqEnd_9 b) = g b - hqEnd_11 (g b)
        rw [map_sub, finiteIndexInProof_21]
      matrixGeneralLinearGroup_3 := fun b => hsg n b
      hValueEqZero_13 := fun b => rangeLeKer hqEnd_9 n hB ⟨b, rfl⟩
      hValueEqZero_14 := fun b => rangeLeKer_2 hqEnd_9 n hB ⟨b, rfl⟩ }
  exact ⟨K.kerRange, K.kerRange_2, K.delta, K.swap.kerRange, K.swap.kerRange_2, K.swap.delta, K.exactKerRange,
    K.exactKerRange_2, K.exactDelta, K.swap.exactKerRange, K.swap.exactKerRange_2, K.swap.exactDelta⟩
end HQEnd
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/RangeOfSurjective.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace HQEnd
variable {A : Type*} [AddCommGroup A]
private lemma cardIdentity_163 {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) : Nat.card G = Nat.card f.ker * Nat.card f.range := by
  rw [← AddSubgroup.index_ker, AddSubgroup.card_mul_index]
private lemma kerEqRange {G₀ G₁ G₂ : Type*} [AddCommGroup G₀] [AddCommGroup G₁]
    [AddCommGroup G₂] (f : G₀ →+ G₁) (g : G₁ →+ G₂) (h : Function.Exact f g) :
    g.ker = f.range := by
  ext y
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, h y, Set.mem_range]
theorem cardIdentity_94 {G₀ G₁ G₂ G₃ computableInProof_173 cardIdentity_212 : Type*} [AddCommGroup G₀] [AddCommGroup G₁]
    [AddCommGroup G₂] [AddCommGroup G₃] [AddCommGroup computableInProof_173] [AddCommGroup cardIdentity_212]
    [Finite G₀] [Finite G₁] [Finite G₂] [Finite G₃] [Finite computableInProof_173] [Finite cardIdentity_212]
    (f₀ : G₀ →+ G₁) (f₁ : G₁ →+ G₂) (f₂ : G₂ →+ G₃) (f₃ : G₃ →+ computableInProof_173) (f₄ : computableInProof_173 →+ cardIdentity_212)
    (f₅ : cardIdentity_212 →+ G₀) (h₀ : Function.Exact f₀ f₁) (h₁ : Function.Exact f₁ f₂)
    (h₂ : Function.Exact f₂ f₃) (h₃ : Function.Exact f₃ f₄) (h₄ : Function.Exact f₄ f₅)
    (h₅ : Function.Exact f₅ f₀) :
    Nat.card G₀ * Nat.card G₂ * Nat.card computableInProof_173 = Nat.card G₁ * Nat.card G₃ * Nat.card cardIdentity_212 := by
  rw [cardIdentity_163 f₀, cardIdentity_163 f₁,
    cardIdentity_163 f₂, cardIdentity_163 f₃,
    cardIdentity_163 f₄, cardIdentity_163 f₅,
    kerEqRange f₅ f₀ h₅, kerEqRange f₀ f₁ h₀,
    kerEqRange f₁ f₂ h₁, kerEqRange f₂ f₃ h₂,
    kerEqRange f₃ f₄ h₃, kerEqRange f₄ f₅ h₄]
  ring
theorem rangeOfSurjective {G₀ G₁ G₂ : Type*} [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup G₂]
    [Finite G₀] [Finite G₂] (f : G₀ →+ G₁) (g : G₁ →+ G₂) (h : Function.Exact f g) :
    Finite G₁ := by
  have : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have h1 : Nat.card g.ker ≠ 0 := by
    rw [kerEqRange f g h]
    exact Nat.card_pos.ne'
  have h2 : Nat.card g.range ≠ 0 := Nat.card_pos.ne'
  apply Nat.finite_of_card_ne_zero
  rw [cardIdentity_163 g]
  exact mul_ne_zero h1 h2
end HQEnd
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/MulIdentity.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace HQEnd
variable {A : Type*} [AddCommGroup A]
private lemma mulIdentity_1068 {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (σA : AddMonoid.End A) (hqEnd_9 : AddMonoid.End B) (hqEnd_11 : AddMonoid.End C) (n : ℕ)
    (hA : hqField σA n) (hB : hqField hqEnd_9 n) (hC : hqField hqEnd_11 n)
    (f₀ : submoduleField σA n →+ submoduleField hqEnd_9 n) (f₁ : submoduleField hqEnd_9 n →+ submoduleField hqEnd_11 n) (f₂ : submoduleField hqEnd_11 n →+ kerObj σA n)
    (f₃ : kerObj σA n →+ kerObj hqEnd_9 n) (f₄ : kerObj hqEnd_9 n →+ kerObj hqEnd_11 n) (f₅ : kerObj hqEnd_11 n →+ submoduleField σA n)
    (e₀ : Function.Exact f₀ f₁) (e₁ : Function.Exact f₁ f₂) (e₂ : Function.Exact f₂ f₃)
    (e₃ : Function.Exact f₃ f₄) (e₄ : Function.Exact f₄ f₅) (e₅ : Function.Exact f₅ f₀) :
    hqCardSub hqEnd_9 n = hqCardSub σA n * hqCardSub hqEnd_11 n := by
  have := hA.1; have := hA.2; have := hB.1; have := hB.2; have := hC.1; have := hC.2
  have key := cardIdentity_94 f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅
  have p1 : (0 : ℚ) < Nat.card (kerObj σA n) := by exact_mod_cast Nat.card_pos
  have p2 : (0 : ℚ) < Nat.card (kerObj hqEnd_9 n) := by exact_mod_cast Nat.card_pos
  have p3Impl : (0 : ℚ) < Nat.card (kerObj hqEnd_11 n) := by exact_mod_cast Nat.card_pos
  have hCardIdentity_121 : (Nat.card (submoduleField σA n) : ℚ) * Nat.card (submoduleField hqEnd_11 n) * Nat.card (kerObj hqEnd_9 n) =
      (Nat.card (submoduleField hqEnd_9 n) : ℚ) * Nat.card (kerObj σA n) * Nat.card (kerObj hqEnd_11 n) := by
    exact_mod_cast key
  unfold hqCardSub
  rw [div_mul_div_comm, div_eq_div_iff p2.ne' (mul_pos p1 p3Impl).ne']
  linear_combination -hCardIdentity_121
theorem mulIdentity_185 {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (σA : AddMonoid.End A) (hqEnd_9 : AddMonoid.End B) (hqEnd_11 : AddMonoid.End C) (n : ℕ)
    (f : A →+ B) (g : B →+ C) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (hfσ : ∀ a, f (σA a) = hqEnd_9 (f a)) (finiteIndexInProof_21 : ∀ b, g (hqEnd_9 b) = hqEnd_11 (g b))
    (hA : σA ^ n = 1) (hB : hqEnd_9 ^ n = 1) (hC : hqEnd_11 ^ n = 1) :
    (hqField σA n → hqField hqEnd_11 n → hqField hqEnd_9 n ∧ hqCardSub hqEnd_9 n = hqCardSub σA n * hqCardSub hqEnd_11 n) ∧
    (hqField σA n → hqField hqEnd_9 n → hqField hqEnd_11 n ∧ hqCardSub hqEnd_9 n = hqCardSub σA n * hqCardSub hqEnd_11 n) ∧
    (hqField hqEnd_9 n → hqField hqEnd_11 n → hqField σA n ∧ hqCardSub hqEnd_9 n = hqCardSub σA n * hqCardSub hqEnd_11 n) := by
  obtain ⟨f₀, f₁, f₂, f₃, f₄, f₅, e₀, e₁, e₂, e₃, e₄, e₅⟩ :=
    existsSubmoduleFieldExact σA hqEnd_9 hqEnd_11 n f g hf hg hfg hfσ finiteIndexInProof_21 hA hB hC
  refine ⟨fun a c => ?_, fun a b => ?_, fun b c => ?_⟩
  · have := a.1; have := a.2; have := c.1; have := c.2
    have hb : hqField hqEnd_9 n := ⟨rangeOfSurjective f₀ f₁ e₀, rangeOfSurjective f₃ f₄ e₃⟩
    exact ⟨hb, mulIdentity_1068 σA hqEnd_9 hqEnd_11 n a hb c f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅⟩
  · have := a.1; have := a.2; have := b.1; have := b.2
    have hc : hqField hqEnd_11 n := ⟨rangeOfSurjective f₁ f₂ e₁, rangeOfSurjective f₄ f₅ e₄⟩
    exact ⟨hc, mulIdentity_1068 σA hqEnd_9 hqEnd_11 n a b hc f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅⟩
  · have := b.1; have := b.2; have := c.1; have := c.2
    have ha : hqField σA n := ⟨rangeOfSurjective f₅ f₀ e₅, rangeOfSurjective f₂ f₃ e₂⟩
    exact ⟨ha, mulIdentity_1068 σA hqEnd_9 hqEnd_11 n ha b c f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅⟩
end HQEnd
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/AddMonoidEnd.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField NumberField.InfinitePlace HQEnd
noncomputable section
open scoped Classical
variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
def hqGrp_45 (S : Finset (Ideal (𝓞 K))) : Subgroup Mˣ :=
  ⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) ∉ S), hqGrp_20 M Q 0
def hqGrp_41 : Subgroup Mˣ := (Units.map (algebraMap (𝓞 M) M : 𝓞 M →* M)).range
def equivPerm_15 (σ : Gal(M/K)) : Equiv.Perm (InfinitePlace M) := MulAction.toPerm σ⁻¹
def unitsInProof (σ : Gal(M/K)) : Mˣ →* Mˣ := Units.map (σ : M →* M)
end
noncomputable def hqEnd_3 {G : Type*} [CommGroup G] (φ : G →* G) (H : Subgroup G)
    (h : ∀ x ∈ H, φ x ∈ H) : AddMonoid.End (Additive H) :=
  hqEnd_5 ((φ.comp H.subtype).codRestrict H fun x => h x x.2)
noncomputable def hqEnd_7 {G : Type*} [CommGroup G] (φ : G →* G) (H N : Subgroup G)
    (hH : ∀ x ∈ H, φ x ∈ H) (hN : ∀ x ∈ N, φ x ∈ N) :
    AddMonoid.End (Additive (H ⧸ N.subgroupOf H)) :=
  hqEnd_5 (QuotientGroup.map (N.subgroupOf H) (N.subgroupOf H)
    ((φ.comp H.subtype).codRestrict H fun x => hH x x.2) (by
      intro x hx
      rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf]
      exact hN _ hx))
def hqEnd_4 {A : Type*} [AddCommGroup A] (φ : AddMonoid.End A) (H : AddSubgroup A)
    (h : ∀ x ∈ H, φ x ∈ H) : AddMonoid.End H :=
  (φ.comp H.subtype).codRestrict H fun x => h x x.2
def hqAdd_24 (X : Type*) [Fintype X] : AddSubgroup (X → ℤ) :=
  (AddMonoidHom.mk' (fun f : X → ℤ => ∑ x, f x) fun f g => by
    simp [Finset.sum_add_distrib]).ker
def hqEnd_2 {X : Type*} (π : Equiv.Perm X) : AddMonoid.End (X → ℤ) where
  toFun f := f ∘ π
  map_zero' := rfl
  map_add' _ _ := rfl
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/EmbeddingOfIsRealPos3.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField NumberField.InfinitePlace
open scoped ComplexOrder
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private theorem prodPos_2 {α : Type} [DecidableEq α] (g : α → α) (f : α → ℂ)
    (hg : ∀ a, g (g a) = a) (hfix : ∀ a, g a ≠ a) (hf : ∀ a, f (g a) = star (f a))
    (hNeInProof : ∀ a, f a ≠ 0) :
    ∀ (n : ℕ) (s : Finset α), s.card = n → (∀ a ∈ s, g a ∈ s) → 0 < ∏ a ∈ s, f a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs hclImpl
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  have hga : g a ∈ s.erase a := Finset.mem_erase.2 ⟨hfix a, hclImpl a ha⟩
  have hc1 := Finset.card_erase_of_mem ha
  have hc2Impl := Finset.card_erase_of_mem hga
  have hpos : 0 < s.card := Finset.card_pos.2 ⟨a, ha⟩
  have htcl : ∀ b ∈ (s.erase a).erase (g a), g b ∈ (s.erase a).erase (g a) := by
    intro b hb
    simp only [Finset.mem_erase] at hb ⊢
    obtain ⟨hb1, hb2, coeffInProof_53⟩ := hb
    refine ⟨?_, ?_, hclImpl b coeffInProof_53⟩
    · intro h
      apply hb2
      have := congrArg g h
      rwa [hg, hg] at this
    · intro h
      apply hb1
      rw [← h, hg]
  rw [← Finset.mul_prod_erase s f ha, ← Finset.mul_prod_erase _ f hga, ← mul_assoc]
  apply mul_pos
  · rw [hf a, ← starRingEnd_apply, Complex.mul_conj]
    exact Complex.zero_lt_real.2 (Complex.normSq_pos.2 (hNeInProof a))
  · exact ih _ (by omega) _ rfl htcl
theorem embeddingOfIsRealPos_4 (x : M) (hx : x ≠ 0) (v : {v : InfinitePlace K // v.IsReal})
    (hvImpl : v ∈ infinitePlaceIsReal_2 K M) : 0 < embedding_of_isReal v.2 (Algebra.norm K x) := by
  classical
  obtain ⟨φ, τ, hφ, hτ⟩ := DeductionImpl.IicPrimeCardCondition.algebraMapEqEmbedding (L := M) v
  have hτ1 : τ ≠ 1 := (DeductionImpl.ArtinReciprocity.NumberFieldFinrankCondition_12.iffInfinitePlaceComap v φ τ hφ hτ).1 hvImpl
  have hinv : ∀ σ : Gal(M/K), τ * (τ * σ) = σ := by
    intro σ
    ext y
    apply φ.injective
    simp only [AlgEquiv.mul_apply, hτ.eq, star_star]
  have hfix : ∀ σ : Gal(M/K), τ * σ ≠ σ := fun σ h => hτ1 (mul_eq_right.1 h)
  have hf : ∀ σ : Gal(M/K), φ ((τ * σ) x) = star (φ (σ x)) := fun σ => by
    rw [AlgEquiv.mul_apply, hτ.eq]
  have hNeInProof : ∀ σ : Gal(M/K), φ (σ x) ≠ 0 := fun σ =>
    (map_ne_zero φ).2 ((map_ne_zero σ).2 hx)
  have hP := prodPos_2 (fun σ : Gal(M/K) => τ * σ) (fun σ => φ (σ x)) hinv hfix hf
    hNeInProof _ Finset.univ rfl (fun a _ => Finset.mem_univ _)
  have heq : ((embedding_of_isReal v.2 (Algebra.norm K x) : ℝ) : ℂ) = ∏ σ : Gal(M/K), φ (σ x) := by
    rw [embedding_of_isReal_apply, ← hφ, RingHom.comp_apply, Algebra.norm_eq_prod_automorphisms,
      map_prod]
  rw [← heq] at hP
  exact Complex.zero_lt_real.1 hP
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/UnitsMemSubgroup.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField NumberField.InfinitePlace HQEnd
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private theorem subgroupIffMul_2 (F : Type) [Field F] [NumberField F] (p : Ideal (𝓞 F))
    [p.IsPrime] (a : Fˣ) :
    a ∈ hqGrp_20 F p 0 ↔ ∃ x y : 𝓞 F, x ∉ p ∧ y ∉ p ∧ (a : F) * (y : F) = (x : F) := by
  rw [powIff]
  simp
private theorem galRestrictIdentity (σ : Gal(M/K)) (y : 𝓞 M) :
    ((galRestrict (𝓞 K) K M (𝓞 M) σ y : 𝓞 M) : M) = σ (y : M) :=
  algebraMap_galRestrict_apply (𝓞 K) σ y
private theorem comapEqUnder (σ : Gal(M/K)) (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) :
    (Q.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)).IsMaximal ∧
      (Q.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)).under (𝓞 K) = Q.under (𝓞 K) := by
  refine ⟨Ideal.comap_isMaximal_of_surjective _ (galRestrict (𝓞 K) K M (𝓞 M) σ).surjective, ?_⟩
  ext c
  simp [Ideal.under, Ideal.mem_comap]
theorem unitsGalRestrictMem (σ : Gal(M/K)) : ∀ x ∈ hqGrp_41 M, unitsInProof K M σ x ∈ hqGrp_41 M := by
  rintro x ⟨u, rfl⟩
  refine ⟨Units.map ((galRestrict (𝓞 K) K M (𝓞 M) σ : 𝓞 M ≃ₐ[𝓞 K] 𝓞 M) : 𝓞 M →* 𝓞 M) u, ?_⟩
  ext
  simp [unitsInProof, galRestrictIdentity]
theorem subgroupMemIInfMem (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K)) :
    ∀ x ∈ hqGrp_45 K M S, unitsInProof K M σ x ∈ hqGrp_45 K M S := by
  intro x hx
  simp only [hqGrp_45, Subgroup.mem_iInf] at hx ⊢
  rintro Q ⟨isMaximalInProof_12, hAddLeS⟩
  obtain ⟨h1, h2⟩ := comapEqUnder σ Q isMaximalInProof_12
  have hx' := hx _ ⟨h1, h2 ▸ hAddLeS⟩
  have := isMaximalInProof_12.isPrime
  have := h1.isPrime
  rw [subgroupIffMul_2] at hx' ⊢
  obtain ⟨a, b, ha, hb, hab⟩ := hx'
  refine ⟨galRestrict (𝓞 K) K M (𝓞 M) σ a, galRestrict (𝓞 K) K M (𝓞 M) σ b, ha, hb, ?_⟩
  rw [galRestrictIdentity, galRestrictIdentity, ← hab]
  simp [unitsInProof]
theorem subgroupMemIInfLe (S : Finset (Ideal (𝓞 K))) : hqGrp_41 M ≤ hqGrp_45 K M S := by
  rintro x ⟨u, rfl⟩
  simp only [hqGrp_45, Subgroup.mem_iInf]
  rintro Q ⟨isMaximalInProof_12, -⟩
  have := isMaximalInProof_12.isPrime
  rw [subgroupIffMul_2]
  refine ⟨u, 1, fun h => isMaximalInProof_12.ne_top (Ideal.eq_top_of_isUnit_mem _ h u.isUnit),
    fun h => isMaximalInProof_12.ne_top ((Ideal.eq_top_iff_one _).2 h), ?_⟩
  simp
private theorem ringOfIntegersNotMemQ (q : Ideal (𝓞 K)) (Q₀ : Ideal (𝓞 M)) (inrInProof_38 : Q₀.IsMaximal)
    (underInProof : Q₀.under (𝓞 K) = q) (c : 𝓞 M)
    (hc : ∀ σ : Gal(M/K), c ∉ Q₀.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)) :
    RingOfIntegers.norm K c ∉ q := by
  intro hn
  have := inrInProof_38.isPrime
  have hmem : algebraMap (𝓞 K) (𝓞 M) (RingOfIntegers.norm K c) ∈ Q₀ := by
    rw [← underInProof] at hn
    exact hn
  have heq : algebraMap (𝓞 K) (𝓞 M) (RingOfIntegers.norm K c) =
      ∏ σ : Gal(M/K), galRestrict (𝓞 K) K M (𝓞 M) σ c := by
    apply RingOfIntegers.coe_injective
    refine (RingOfIntegers.coe_algebraMap_norm K c).trans ?_
    rw [Algebra.norm_eq_prod_automorphisms]
    change _ = algebraMap (𝓞 M) M (∏ σ : Gal(M/K), galRestrict (𝓞 K) K M (𝓞 M) σ c)
    rw [map_prod]
    exact Finset.prod_congr rfl fun σ _ => (galRestrictIdentity σ c).symm
  rw [heq] at hmem
  obtain ⟨σ, -, hσ⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
  exact hc σ hσ
theorem unitsMemSubgroup_2 (S : Finset (Ideal (𝓞 K))) (x : Mˣ) (hx : x ∈ hqGrp_45 K M S) :
    Units.map (Algebra.norm K : M →* K) x ∈ subgroupInProof_31 K S := by
  simp only [hqGrp_45, Subgroup.mem_iInf] at hx
  simp only [subgroupInProof_31, Subgroup.mem_iInf]
  rintro q ⟨hqm, hqS⟩
  have := hqm.isPrime
  rw [subgroupIffMul_2]
  have hkerImpl : RingHom.ker (algebraMap (𝓞 K) (𝓞 M)) ≤ q := by
    rw [(RingHom.injective_iff_ker_eq_bot (algebraMap (𝓞 K) (𝓞 M))).mp
      (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M))]
    exact bot_le
  obtain ⟨Q₀, hIdealExistsMaximalIdealLiesOverOf, underInProof⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral q hkerImpl
  change Q₀.under (𝓞 K) = q at underInProof
  set f : Gal(M/K) → Ideal (𝓞 M) := fun σ => Q₀.comap (galRestrict (𝓞 K) K M (𝓞 M) σ) with hf
  have hfm : ∀ σ, (f σ).IsMaximal := fun σ => (comapEqUnder σ Q₀ hIdealExistsMaximalIdealLiesOverOf).1
  have hxf : ∀ σ, ∃ u v : 𝓞 M, u ∉ f σ ∧ v ∉ f σ ∧ (x : M) * (v : M) = (u : M) := by
    intro σ
    have := (hfm σ).isPrime
    have h := hx (f σ) ⟨hfm σ, by rw [(comapEqUnder σ Q₀ hIdealExistsMaximalIdealLiesOverOf).2, underInProof]; exact hqS⟩
    rwa [subgroupIffMul_2] at h
  let I : Ideal (𝓞 M) :=
    { carrier := {b | ∃ c : 𝓞 M, (b : M) * (x : M) = (c : M)}
      add_mem' := by
        rintro b₁ b₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
        exact ⟨c₁ + c₂, by push_cast; rw [add_mul, h₁, h₂]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c b ⟨c₁, h₁⟩
        exact ⟨c * c₁, by simp only [smul_eq_mul]; push_cast; rw [mul_assoc, h₁]⟩ }
  have hnot : ¬ ((I : Set (𝓞 M)) ⊆ ⋃ σ ∈ (↑(Finset.univ : Finset Gal(M/K)) : Set Gal(M/K)), f σ) := by
    rw [Ideal.subset_union_prime 1 1 (fun σ _ _ _ => (hfm σ).isPrime)]
    rintro ⟨σ, -, hσ⟩
    obtain ⟨u, v, -, hvImpl, huv⟩ := hxf σ
    exact hvImpl (hσ ⟨u, by rw [mul_comm]; exact huv⟩)
  rw [Set.not_subset] at hnot
  obtain ⟨b, ⟨a, hab⟩, hb⟩ := hnot
  simp only [Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion, SetLike.mem_coe,
    not_exists] at hb
  have ha : ∀ σ, a ∉ f σ := by
    intro σ hIndexEqResolveLeft
    have := (hfm σ).isPrime
    obtain ⟨u, v, hu, hvImpl, huv⟩ := hxf σ
    have hbu : b * u = a * v := by
      have e : ((b * u : 𝓞 M) : M) = ((a * v : 𝓞 M) : M) := by
        change algebraMap (𝓞 M) M (b * u) = algebraMap (𝓞 M) M (a * v)
        rw [map_mul, map_mul]
        linear_combination (-(b : M)) * huv + (v : M) * hab
      exact RingOfIntegers.coe_injective e
    have : b * u ∈ f σ := hbu ▸ Ideal.mul_mem_right _ _ hIndexEqResolveLeft
    rcases (hfm σ).isPrime.mem_or_mem this with h | h
    · exact hb σ h
    · exact hu h
  refine ⟨RingOfIntegers.norm K a, RingOfIntegers.norm K b, ringOfIntegersNotMemQ q Q₀ hIdealExistsMaximalIdealLiesOverOf underInProof a ha,
    ringOfIntegersNotMemQ q Q₀ hIdealExistsMaximalIdealLiesOverOf underInProof b hb, ?_⟩
  simp only [Units.coe_map, MonoidHom.coe_coe, RingOfIntegers.coe_norm]
  rw [← map_mul, mul_comm, hab]
theorem unitsMemSubgroup (S : Finset (Ideal (𝓞 K))) (k : Ideal (𝓞 K) → ℕ) (x : Mˣ) :
    Units.map (Algebra.norm K : M →* K) x ∈ subgroupInProof_39 K M S k := by
  refine Subgroup.mem_inf.2 ⟨Subgroup.subset_closure fun v hvImpl => ?_, ?_⟩
  · simpa using embeddingOfIsRealPos_4 (x : M) x.ne_zero v hvImpl
  · simp only [Subgroup.mem_iInf]
    intro p _
    exact Subgroup.mem_sup_right ⟨x, rfl⟩
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/OneIdentity.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace HQEnd
variable {A : Type*} [AddCommGroup A]
private theorem cardIdentity_204 {B : Type*} [AddCommGroup B] [Finite B] (K R : AddSubgroup B)
    (h : R ≤ K) : Nat.card (K ⧸ R.addSubgroupOf K) * Nat.card R = Nat.card K := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (R.addSubgroupOf K)]
  rw [Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe h).toEquiv]
private theorem cardIdentity_172 {B : Type*} [AddCommGroup B] [Finite B] (f : AddMonoid.End B) :
    Nat.card f.ker * Nat.card f.range = Nat.card B := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv, mul_comm]
theorem cardIdentity_192 [Finite A] (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    Nat.card (submoduleField σ n) = Nat.card (kerObj σ n) := by
  have h1 := cardIdentity_204 (1 - σ).ker (hqEnd σ n).range (rangeLeKer σ n hσ)
  have h2 := cardIdentity_204 (hqEnd σ n).ker (1 - σ).range (rangeLeKer_2 σ n hσ)
  have h3 := cardIdentity_172 (1 - σ)
  have h4 := cardIdentity_172 (hqEnd σ n)
  have p1 : 0 < Nat.card (1 - σ).range := Nat.card_pos
  have p2 : 0 < Nat.card (hqEnd σ n).range := Nat.card_pos
  change Nat.card ((1 - σ).ker ⧸ (hqEnd σ n).range.addSubgroupOf (1 - σ).ker) =
    Nat.card ((hqEnd σ n).ker ⧸ (1 - σ).range.addSubgroupOf (hqEnd σ n).ker)
  have key : Nat.card ((1 - σ).ker ⧸ (hqEnd σ n).range.addSubgroupOf (1 - σ).ker) *
      (Nat.card (hqEnd σ n).range * Nat.card (1 - σ).range) =
      Nat.card ((hqEnd σ n).ker ⧸ (1 - σ).range.addSubgroupOf (hqEnd σ n).ker) *
      (Nat.card (hqEnd σ n).range * Nat.card (1 - σ).range) := by
    calc _ = Nat.card A := by rw [← mul_assoc, h1, h3]
      _ = _ := by rw [← h4, ← h2]; ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos p2 p1) key
theorem oneIdentity_73 [Finite A] (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    hqField σ n ∧ hqCardSub σ n = 1 := by
  have pairIdentity : Finite (submoduleField σ n) :=
    inferInstanceAs (Finite ((1 - σ).ker ⧸ (hqEnd σ n).range.addSubgroupOf (1 - σ).ker))
  have f1 : Finite (kerObj σ n) :=
    inferInstanceAs (Finite ((hqEnd σ n).ker ⧸ (1 - σ).range.addSubgroupOf (hqEnd σ n).ker))
  refine ⟨⟨pairIdentity, f1⟩, ?_⟩
  have p : 0 < Nat.card (submoduleField σ n) :=
    haveI : Nonempty (submoduleField σ n) := ⟨0⟩
    Nat.card_pos
  unfold hqCardSub
  rw [← cardIdentity_192 σ n hσ]
  have : (Nat.card (submoduleField σ n) : ℚ) ≠ 0 := by exact_mod_cast p.ne'
  exact div_self this
end HQEnd
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/IffComapAddMonoid.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace HQEnd
variable {A : Type*} [AddCommGroup A]
private lemma cardIff_8 (G : Type*) [AddCommGroup G] :
    Nat.card G = 0 ↔ ¬ Finite G := by
  constructor
  · intro h hG
    have := Nat.card_pos (α := G)
    omega
  · intro h
    have := not_finite_iff_infinite.mp h
    exact Nat.card_eq_zero_of_infinite
theorem iffComapAddMonoid (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) (H : AddSubgroup A)
    [H.FiniteIndex] (hqEnd_10 : AddMonoid.End H) (quotientAddGroup : ∀ h : H, (hqEnd_10 h : A) = σ h) :
    (hqField hqEnd_10 n ↔ hqField σ n) ∧ hqCardSub hqEnd_10 n = hqCardSub σ n := by
  have hle : H ≤ H.comap σ := by
    intro x hx
    have := (hqEnd_10 ⟨x, hx⟩).2
    rw [quotientAddGroup] at this
    exact this
  let hqEnd_12 : AddMonoid.End (A ⧸ H) := QuotientAddGroup.map H H σ hle
  have hQuotientAddGroupIdentity : ∀ a : A, hqEnd_12 (QuotientAddGroup.mk a) = QuotientAddGroup.mk (σ a) := fun a => rfl
  have hSemiconjQuotientAddGroup : Function.Semiconj (QuotientAddGroup.mk : A → A ⧸ H) σ hqEnd_12 :=
    fun a => (hQuotientAddGroupIdentity a).symm
  have hSemiconjSubtype : Function.Semiconj (Subtype.val : H → A) hqEnd_10 σ := fun h => quotientAddGroup h
  have hQ : hqEnd_12 ^ n = 1 := by
    ext x
    induction x using QuotientAddGroup.induction_on with
    | H a =>
      show (⇑(hqEnd_12 ^ n)) (QuotientAddGroup.mk a) = QuotientAddGroup.mk a
      rw [AddMonoid.End.coe_pow, ← (hSemiconjQuotientAddGroup.iterate_right n) a, ← AddMonoid.End.coe_pow, hσ]
      rfl
  have hHn : hqEnd_10 ^ n = 1 := by
    ext h
    show ((⇑(hqEnd_10 ^ n)) h : A) = h
    rw [AddMonoid.End.coe_pow, (hSemiconjSubtype.iterate_right n) h, ← AddMonoid.End.coe_pow, hσ]
    rfl
  have hexact : Function.Exact H.subtype (QuotientAddGroup.mk' H) := by
    intro y
    simp [QuotientAddGroup.eq_zero_iff]
  have hinj : Function.Injective H.subtype := Subtype.val_injective
  have hsurj : Function.Surjective (QuotientAddGroup.mk' H) := QuotientAddGroup.mk'_surjective H
  have hfσ : ∀ a : H, H.subtype (hqEnd_10 a) = σ (H.subtype a) := fun a => quotientAddGroup a
  have finiteIndexInProof_21 : ∀ b : A, QuotientAddGroup.mk' H (σ b) = hqEnd_12 (QuotientAddGroup.mk' H b) := fun b => rfl
  obtain ⟨hFiniteOfEncardLeCoeIdentity, hQq⟩ := oneIdentity_73 hqEnd_12 n hQ
  obtain ⟨hAevalGtElim, hQ1Impl⟩ := hFiniteOfEncardLeCoeIdentity
  obtain ⟨f₀, f₁, f₂, f₃, f₄, f₅, e₀, e₁, e₂, e₃, e₄, e₅⟩ :=
    existsSubmoduleFieldExact hqEnd_10 σ hqEnd_12 n H.subtype (QuotientAddGroup.mk' H) hinj hsurj hexact hfσ finiteIndexInProof_21 hHn hσ hQ
  have ex := mulIdentity_185 hqEnd_10 σ hqEnd_12 n H.subtype (QuotientAddGroup.mk' H) hinj hsurj hexact hfσ finiteIndexInProof_21
    hHn hσ hQ
  have i0 : Finite (submoduleField hqEnd_10 n) ↔ Finite (submoduleField σ n) := by
    constructor
    · intro h
      exact rangeOfSurjective f₀ f₁ e₀
    · intro h
      exact rangeOfSurjective f₅ f₀ e₅
  have i1Impl : Finite (kerObj hqEnd_10 n) ↔ Finite (kerObj σ n) := by
    constructor
    · intro h
      exact rangeOfSurjective f₃ f₄ e₃
    · intro h
      exact rangeOfSurjective f₂ f₃ e₂
  have iff : hqField hqEnd_10 n ↔ hqField σ n := by
    unfold hqField
    rw [i0, i1Impl]
  refine ⟨iff, ?_⟩
  by_cases hfin : hqField hqEnd_10 n
  · obtain ⟨_, heq⟩ := ex.1 hfin ⟨hAevalGtElim, hQ1Impl⟩
    rw [heq, hQq, mul_one]
  · have hfin' : ¬ hqField σ n := fun h => hfin (iff.mpr h)
    unfold hqField at hfin hfin'
    unfold hqCardSub
    by_cases h0 : Finite (submoduleField hqEnd_10 n)
    · have h1 : ¬ Finite (kerObj hqEnd_10 n) := fun h => hfin ⟨h0, h⟩
      have h1Impl : ¬ Finite (kerObj σ n) := fun h => h1 (i1Impl.mpr h)
      rw [(cardIff_8 _).mpr h1, (cardIff_8 _).mpr h1Impl]
      simp
    · have h0Impl : ¬ Finite (submoduleField σ n) := fun h => h0 (i0.mpr h)
      rw [(cardIff_8 _).mpr h0, (cardIff_8 _).mpr h0Impl]
      simp
end HQEnd
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/SubmoduleFieldEquiv.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace HQEnd
variable {A : Type*} [AddCommGroup A]
private theorem addSubgroupOfEquiv {Q : Type*} [AddCommGroup Q] (K R : AddSubgroup A)
    (φ : K →+ Q) (hs : Function.Surjective φ) (hk : ∀ x : K, φ x = 0 ↔ (x : A) ∈ R) :
    Nonempty ((K ⧸ R.addSubgroupOf K) ≃+ Q) := by
  have h : R.addSubgroupOf K = φ.ker := by
    ext x
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker, hk]
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq h).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hs)⟩
private theorem powIdentity_446 {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A)
    (hqEnd_9 : AddMonoid.End B) (e : A →+ B) (he : ∀ a, e (σA a) = hqEnd_9 (e a)) (i : ℕ) (a : A) :
    e ((σA ^ i) a) = (hqEnd_9 ^ i) (e a) := by
  induction i generalizing a with
  | zero => simp only [pow_zero, AddMonoid.End.one_apply]
  | succ i ih =>
    rw [pow_succ, pow_succ]
    change e ((σA ^ i) (σA a)) = (hqEnd_9 ^ i) (hqEnd_9 (e a))
    rw [ih, he]
private theorem rangeIdentity_192 {C : Type*} [AddCommGroup C] (τ : AddMonoid.End C) (n : ℕ) (c : C) :
    hqEnd τ n c = ∑ i ∈ Finset.range n, (τ ^ i) c :=
  AddMonoidHom.finsetSum_apply _ _ _
private theorem rangeIdentityMapSumEq {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A)
    (hqEnd_9 : AddMonoid.End B) (e : A →+ B) (he : ∀ a, e (σA a) = hqEnd_9 (e a)) (n : ℕ) (a : A) :
    e (hqEnd σA n a) = hqEnd hqEnd_9 n (e a) := by
  rw [rangeIdentity_192, rangeIdentity_192, map_sum]
  exact Finset.sum_congr rfl fun i _ => powIdentity_446 σA hqEnd_9 e he i a
private theorem subIdentity_272 {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A)
    (hqEnd_9 : AddMonoid.End B) (e : A →+ B) (he : ∀ a, e (σA a) = hqEnd_9 (e a)) (a : A) :
    e ((1 - σA) a) = (1 - hqEnd_9) (e a) := by
  change e (a - σA a) = e a - hqEnd_9 (e a)
  rw [map_sub, he]
private theorem kerEquiv {B : Type*} [AddCommGroup B] (f g : AddMonoid.End A)
    (f' g' : AddMonoid.End B) (e : A ≃+ B) (hf : ∀ a, e (f a) = f' (e a))
    (hg : ∀ a, e (g a) = g' (e a)) :
    Nonempty ((f.ker ⧸ g.range.addSubgroupOf f.ker) ≃+
      (f'.ker ⧸ g'.range.addSubgroupOf f'.ker)) := by
  have hmem : ∀ x : f.ker, e x ∈ f'.ker := fun x => by
    show f' (e x) = 0
    rw [← hf, show f x = 0 from x.2, map_zero]
  let ψ : f.ker →+ f'.ker :=
    AddMonoidHom.codRestrict ((e : A →+ B).comp f.ker.subtype) f'.ker hmem
  refine addSubgroupOfEquiv f.ker g.range ((QuotientAddGroup.mk' _).comp ψ) ?_ ?_
  · intro q
    induction q using QuotientAddGroup.induction_on with
    | H y =>
      have hy : e.symm y ∈ f.ker := by
        show f (e.symm y) = 0
        apply e.injective
        rw [hf, e.apply_symm_apply, map_zero]
        exact y.2
      exact ⟨⟨e.symm y, hy⟩,
        congrArg (QuotientAddGroup.mk' _) (Subtype.ext (e.apply_symm_apply (y : B)))⟩
  · intro x
    change (QuotientAddGroup.mk (ψ x) : f'.ker ⧸ g'.range.addSubgroupOf f'.ker) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    change (∃ b, g' b = e x) ↔ ∃ a, g a = (x : A)
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨e.symm b, e.injective (by rw [hg, e.apply_symm_apply, hb])⟩
    · rintro ⟨a, ha⟩
      exact ⟨e a, by rw [← hg, ha]⟩
private theorem kerEquiv_3 {B : Type*} [AddCommGroup B] (f1 g1 : AddMonoid.End A)
    (f2 g2 : AddMonoid.End B) (f g : AddMonoid.End (A × B)) (hf : ∀ x, f x = (f1 x.1, f2 x.2))
    (hg : ∀ x, g x = (g1 x.1, g2 x.2)) :
    Nonempty ((f.ker ⧸ g.range.addSubgroupOf f.ker) ≃+
      (f1.ker ⧸ g1.range.addSubgroupOf f1.ker) × (f2.ker ⧸ g2.range.addSubgroupOf f2.ker)) := by
  have h1 : ∀ x : f.ker, (x : A × B).1 ∈ f1.ker := fun x => by
    show f1 (x : A × B).1 = 0
    exact congrArg Prod.fst ((hf x).symm.trans (show f x = 0 from x.2))
  have h2 : ∀ x : f.ker, (x : A × B).2 ∈ f2.ker := fun x => by
    show f2 (x : A × B).2 = 0
    exact congrArg Prod.snd ((hf x).symm.trans (show f x = 0 from x.2))
  let natAddIdentity : f.ker →+ f1.ker :=
    AddMonoidHom.codRestrict ((AddMonoidHom.fst A B).comp f.ker.subtype) f1.ker h1
  let natAddIdentity_2 : f.ker →+ f2.ker :=
    AddMonoidHom.codRestrict ((AddMonoidHom.snd A B).comp f.ker.subtype) f2.ker h2
  refine addSubgroupOfEquiv f.ker g.range
    (((QuotientAddGroup.mk' _).comp natAddIdentity).prod ((QuotientAddGroup.mk' _).comp natAddIdentity_2)) ?_ ?_
  · rintro ⟨q1Impl, q2Impl⟩
    induction q1Impl using QuotientAddGroup.induction_on with
    | H y1Impl =>
      induction q2Impl using QuotientAddGroup.induction_on with
      | H y2 =>
        have hy : ((y1Impl : A), (y2 : B)) ∈ f.ker := by
          show f ((y1Impl : A), (y2 : B)) = 0
          rw [hf]
          exact Prod.ext (show f1 y1Impl = 0 from y1Impl.2) (show f2 y2 = 0 from y2.2)
        exact ⟨⟨_, hy⟩, rfl⟩
  · intro x
    change ((QuotientAddGroup.mk (natAddIdentity x) : f1.ker ⧸ g1.range.addSubgroupOf f1.ker),
      (QuotientAddGroup.mk (natAddIdentity_2 x) : f2.ker ⧸ g2.range.addSubgroupOf f2.ker)) = 0 ↔ _
    rw [Prod.mk_eq_zero, QuotientAddGroup.eq_zero_iff, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_addSubgroupOf]
    change ((∃ a, g1 a = (x : A × B).1) ∧ ∃ b, g2 b = (x : A × B).2) ↔
      ∃ c, g c = (x : A × B)
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨(a, b), by rw [hg]; exact Prod.ext ha hb⟩
    · rintro ⟨⟨a, b⟩, h⟩
      rw [hg] at h
      exact ⟨⟨a, congrArg Prod.fst h⟩, ⟨b, congrArg Prod.snd h⟩⟩
theorem submoduleFieldEquiv_2 {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A) (hqEnd_9 : AddMonoid.End B)
    (σ : AddMonoid.End (A × B)) (hσ : ∀ x, σ x = (σA x.1, hqEnd_9 x.2)) (n : ℕ) :
    Nonempty (submoduleField σ n ≃+ submoduleField σA n × submoduleField hqEnd_9 n) ∧ Nonempty (kerObj σ n ≃+ kerObj σA n × kerObj hqEnd_9 n) := by
  have h1 : ∀ x, (AddMonoidHom.fst A B) (σ x) = σA ((AddMonoidHom.fst A B) x) :=
    fun x => congrArg Prod.fst (hσ x)
  have h2 : ∀ x, (AddMonoidHom.snd A B) (σ x) = hqEnd_9 ((AddMonoidHom.snd A B) x) :=
    fun x => congrArg Prod.snd (hσ x)
  have hN : ∀ x, hqEnd σ n x = (hqEnd σA n x.1, hqEnd hqEnd_9 n x.2) := fun x =>
    Prod.ext (rangeIdentityMapSumEq σ σA (AddMonoidHom.fst A B) h1 n x)
      (rangeIdentityMapSumEq σ hqEnd_9 (AddMonoidHom.snd A B) h2 n x)
  have hS : ∀ x, (1 - σ) x = ((1 - σA) x.1, (1 - hqEnd_9) x.2) := fun x =>
    Prod.ext (subIdentity_272 σ σA (AddMonoidHom.fst A B) h1 x)
      (subIdentity_272 σ hqEnd_9 (AddMonoidHom.snd A B) h2 x)
  exact ⟨kerEquiv_3 (1 - σA) (hqEnd σA n) (1 - hqEnd_9) (hqEnd hqEnd_9 n) (1 - σ) (hqEnd σ n) hS hN,
    kerEquiv_3 (hqEnd σA n) (1 - σA) (hqEnd hqEnd_9 n) (1 - hqEnd_9) (hqEnd σ n) (1 - σ) hN hS⟩
theorem submoduleFieldEquiv {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A) (hqEnd_9 : AddMonoid.End B)
    (n : ℕ) (e : A ≃+ B) (he : ∀ a, e (σA a) = hqEnd_9 (e a)) :
    Nonempty (submoduleField σA n ≃+ submoduleField hqEnd_9 n) ∧ Nonempty (kerObj σA n ≃+ kerObj hqEnd_9 n) := by
  have hN : ∀ a, e (hqEnd σA n a) = hqEnd hqEnd_9 n (e a) :=
    rangeIdentityMapSumEq σA hqEnd_9 e.toAddMonoidHom he n
  have hS : ∀ a, e ((1 - σA) a) = (1 - hqEnd_9) (e a) :=
    subIdentity_272 σA hqEnd_9 e.toAddMonoidHom he
  exact ⟨kerEquiv (1 - σA) (hqEnd σA n) (1 - hqEnd_9) (hqEnd hqEnd_9 n) e hS hN,
    kerEquiv (hqEnd σA n) (1 - σA) (hqEnd hqEnd_9 n) (1 - hqEnd_9) e hN hS⟩
end HQEnd
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/ProdIdentity.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField NumberField.InfinitePlace HQEnd
private theorem kerEquiv_2 {ι : Type*} {A : ι → Type*} [∀ i, AddCommGroup (A i)]
    (α β : ∀ i, A i →+ A i) (α' β' : (∀ i, A i) →+ (∀ i, A i))
    (hα : ∀ f i, α' f i = α i (f i)) (hβ : ∀ f i, β' f i = β i (f i)) :
    Nonempty ((α'.ker ⧸ β'.range.addSubgroupOf α'.ker) ≃+
      ∀ i, ((α i).ker ⧸ (β i).range.addSubgroupOf (α i).ker)) := by
  classical
  let r : ∀ i, α'.ker →+ (α i).ker := fun i =>
    AddMonoidHom.mk' (fun x => ⟨x.1 i, by
      rw [AddMonoidHom.mem_ker, ← hα]; exact congrFun (AddMonoidHom.mem_ker.mp x.2) i⟩)
      (fun x y => rfl)
  let φ : α'.ker →+ ∀ i, ((α i).ker ⧸ (β i).range.addSubgroupOf (α i).ker) :=
    AddMonoidHom.pi (fun i => (QuotientAddGroup.mk' _).comp (r i))
  have hsurj : Function.Surjective φ := by
    intro q
    choose y hy using fun i => QuotientAddGroup.mk_surjective (q i)
    refine ⟨⟨fun i => (y i).1, ?_⟩, ?_⟩
    · rw [AddMonoidHom.mem_ker]
      funext i
      rw [hα]
      exact AddMonoidHom.mem_ker.mp (y i).2
    · funext i
      exact hy i
  have hkerImpl : φ.ker = β'.range.addSubgroupOf α'.ker := by
    ext x
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range]
    constructor
    · intro h
      have hx : ∀ i, ∃ g, β i g = x.1 i := by
        intro i
        have h1 := congrFun h i
        change (QuotientAddGroup.mk (r i x) : (α i).ker ⧸ (β i).range.addSubgroupOf (α i).ker) = 0
          at h1
        rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
          AddMonoidHom.mem_range] at h1
        exact h1
      choose g hg using hx
      exact ⟨g, funext fun i => by rw [hβ, hg]⟩
    · rintro ⟨g, hg⟩
      funext i
      change (QuotientAddGroup.mk (r i x) : (α i).ker ⧸ (β i).range.addSubgroupOf (α i).ker) = 0
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range]
      exact ⟨g i, by rw [← hβ, hg]; rfl⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hkerImpl.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)⟩
theorem prodIdentity_75 {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, AddCommGroup (A i)]
    (σ : ∀ i, AddMonoid.End (A i)) (τ : AddMonoid.End (∀ i, A i)) (hτ : ∀ f i, τ f i = σ i (f i))
    (n : ℕ) (hfin : ∀ i, hqField (σ i) n) : hqField τ n ∧ hqCardSub τ n = ∏ i, hqCardSub (σ i) n := by
  classical
  have hpowImpl : ∀ (k : ℕ) (f : ∀ i, A i) (i : ι), (τ ^ k) f i = (σ i ^ k) (f i) := by
    intro k
    induction k with
    | zero => intro f i; rfl
    | succ k ih =>
      intro f i
      rw [pow_succ, pow_succ]
      show (τ ^ k) (τ f) i = (σ i ^ k) (σ i (f i))
      rw [ih, hτ]
  have hsum : ∀ (m : ℕ) (f : ∀ i, A i) (i : ι),
      (∑ k ∈ Finset.range m, τ ^ k) f i = (∑ k ∈ Finset.range m, σ i ^ k) (f i) := by
    intro m
    induction m with
    | zero => intro f i; rfl
    | succ m ih =>
      intro f i
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      change (∑ k ∈ Finset.range m, τ ^ k) f i + (τ ^ m) f i =
        (∑ k ∈ Finset.range m, σ i ^ k) (f i) + (σ i ^ m) (f i)
      rw [ih, hpowImpl]
  have hnorm : ∀ (f : ∀ i, A i) (i : ι), hqEnd τ n f i = hqEnd (σ i) n (f i) :=
    hsum n
  have hsub : ∀ (f : ∀ i, A i) (i : ι), (1 - τ) f i = (1 - σ i) (f i) := by
    intro f i
    change f i - τ f i = f i - σ i (f i)
    rw [hτ]
  obtain ⟨e0⟩ := kerEquiv_2 (fun i => (1 - σ i : AddMonoid.End (A i)))
    (fun i => hqEnd (σ i) n) (1 - τ : AddMonoid.End (∀ i, A i)) (hqEnd τ n) hsub hnorm
  obtain ⟨e1⟩ := kerEquiv_2 (fun i => hqEnd (σ i) n)
    (fun i => (1 - σ i : AddMonoid.End (A i))) (hqEnd τ n) (1 - τ : AddMonoid.End (∀ i, A i))
    hnorm hsub
  have e0Impl : submoduleField τ n ≃+ ∀ i, submoduleField (σ i) n := e0
  have e1' : kerObj τ n ≃+ ∀ i, kerObj (σ i) n := e1
  have : ∀ i, Finite (submoduleField (σ i) n) := fun i => (hfin i).1
  have : ∀ i, Finite (kerObj (σ i) n) := fun i => (hfin i).2
  refine ⟨⟨Finite.of_equiv _ e0Impl.symm.toEquiv, Finite.of_equiv _ e1'.symm.toEquiv⟩, ?_⟩
  unfold hqCardSub
  rw [Nat.card_congr e0Impl.toEquiv, Nat.card_congr e1'.toEquiv, Nat.card_pi, Nat.card_pi]
  push_cast
  rw [Finset.prod_div_distrib]
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/PowEqSubmoduleField.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace HQEnd
variable {A : Type*} [AddCommGroup A]
private theorem mulIdentity_887 {M : Type*} [AddCommGroup M] (f g : AddMonoid.End M) (x : M) :
    (f * g) x = f (g x) := rfl
private theorem subIdentity_268 {M : Type*} [AddCommGroup M] (f g : AddMonoid.End M) (x : M) :
    (f - g) x = f x - g x := rfl
private theorem sumIdentity_638 {M : Type*} [AddCommGroup M] {ι : Type*} (s : Finset ι)
    (f : ι → AddMonoid.End M) (x : M) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  AddMonoidHom.finsetSum_apply f s x
private theorem shiftEqMonomial {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ)
    (f : Fin d → B) (i : Fin d) :
    hqEnd_6 τ d f i = if h : i.val + 1 < d then f ⟨i.val + 1, h⟩ else τ (f ⟨0, Fin.pos i⟩) := rfl
private theorem powEqAdd_26 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ) :
    ∀ (r : ℕ) (g : Fin d → B) (i : Fin d) (h : i.val + r < d),
      ((hqEnd_6 τ d) ^ r) g i = g ⟨i.val + r, h⟩ := by
  intro r
  induction r with
  | zero =>
    intro g i h
    rw [pow_zero, AddMonoid.End.one_apply]
    rfl
  | succ r ih =>
    intro g i h
    rw [pow_succ, mulIdentity_887, ih _ i (by omega), shiftEqMonomial,
      dif_pos (by (try simp only [Fin.val_mk]); omega)]
    exact congrArg g (Fin.ext (by (try simp only [Fin.val_mk]); omega))
private theorem powEqF_3 {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (f : M)
    (hf : σ f = f) : ∀ j : ℕ, (σ ^ j) f = f := by
  intro j
  induction j with
  | zero => rw [pow_zero, AddMonoid.End.one_apply]
  | succ j ih => rw [pow_succ, mulIdentity_887, hf, ih]
private theorem powIdentity_1118 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ)
    (g : Fin d → B) (i : Fin d) : ((hqEnd_6 τ d) ^ d) g i = τ (g i) := by
  have hi := i.isLt
  rw [show (hqEnd_6 τ d) ^ d = hqEnd_6 τ d ^ (d - 1 - i.val) * hqEnd_6 τ d * hqEnd_6 τ d ^ i.val by
    rw [← pow_succ, ← pow_add]; congr 1; omega]
  rw [mulIdentity_887, mulIdentity_887, powEqAdd_26 τ d _ _ i (by omega), shiftEqMonomial,
    dif_neg (by (try simp only [Fin.val_mk]); omega),
    powEqAdd_26 τ d _ g ⟨0, by omega⟩ (by (try simp only [Fin.val_mk]); omega)]
  exact congrArg (fun x => τ (g x)) (Fin.ext (by simp))
private theorem powIdentityEq {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ)
    (hd : 0 < d) (f : Fin d → B) (hf : hqEnd_6 τ d f = f) :
    (∀ i, f i = f ⟨0, hd⟩) ∧ τ (f ⟨0, hd⟩) = f ⟨0, hd⟩ := by
  have hp := powEqF_3 (hqEnd_6 τ d) f hf
  refine ⟨fun i => ?_, ?_⟩
  · have h1 := powEqAdd_26 τ d i.val f ⟨0, hd⟩ (by simp)
    rw [hp] at h1
    rw [h1]
    exact congrArg f (Fin.ext (by simp))
  · have h2 := powIdentity_1118 τ d f ⟨0, hd⟩
    rw [hp] at h2
    exact h2.symm
private theorem powIdentity_1145 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ) :
    ∀ (q : ℕ) (g : Fin d → B) (i : Fin d),
      (((hqEnd_6 τ d) ^ d) ^ q) g i = (τ ^ q) (g i) := by
  intro q
  induction q with
  | zero =>
    intro g i
    rw [pow_zero, pow_zero]
    rfl
  | succ q ih =>
    intro g i
    rw [pow_succ, pow_succ, mulIdentity_887, mulIdentity_887, ih, powIdentity_1118]
private theorem powEqOne_42 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d e : ℕ)
    (hτ : τ ^ e = 1) : hqEnd_6 τ d ^ (d * e) = 1 := by
  refine DFunLike.ext _ _ fun f => funext fun i => ?_
  rw [pow_mul, powIdentity_1145, hτ]
  rfl
private theorem mulEqRange_3 {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (d : ℕ) :
    ∀ e : ℕ, hqEnd σ (d * e) =
      (∑ q ∈ Finset.range e, (σ ^ d) ^ q) * ∑ r ∈ Finset.range d, σ ^ r := by
  intro e
  induction e with
  | zero => simp [hqEnd]
  | succ e ih =>
    rw [Finset.sum_range_succ, add_mul, ← ih]
    unfold hqEnd
    rw [show d * (e + 1) = d * e + d by ring, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [pow_add, pow_mul]
private theorem mulGeomSumSubSelfEq {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (n : ℕ)
    (h : σ ^ n = 1) (f : M) : σ (hqEnd σ n f) = hqEnd σ n f := by
  have h1 := mul_geom_sum σ n
  rw [h, sub_self] at h1
  have h2 : ((σ - 1) * hqEnd σ n) f = 0 := by
    rw [hqEnd, h1]
    rfl
  rw [mulIdentity_887, subIdentity_268, AddMonoid.End.one_apply, sub_eq_zero] at h2
  exact h2
private theorem mulEqSum_27 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d e : ℕ)
    (hd : 0 < d) (hτ : τ ^ e = 1) (f : Fin d → B) :
    hqEnd (hqEnd_6 τ d) (d * e) f = fun _ => hqEnd τ e (∑ j, f j) := by
  have hfix := (powIdentityEq τ d hd _ (mulGeomSumSubSelfEq _ _ (powEqOne_42 τ d e hτ) f)).1
  funext i
  rw [hfix i, mulEqRange_3]
  simp only [hqEnd, mulIdentity_887, sumIdentity_638, Finset.sum_apply, powIdentity_1145]
  refine Finset.sum_congr rfl fun q _ => congrArg (fun x => (τ ^ q) x) ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [powEqAdd_26 τ d j.val f ⟨0, hd⟩ (by simp)]
  exact congrArg f (Fin.ext (by simp))
private theorem kerIff {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (x : M) :
    x ∈ σ.ker ↔ σ x = 0 := AddMonoidHom.mem_ker
private theorem rangeIff_26 {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (x : M) :
    x ∈ σ.range ↔ ∃ y, σ y = x := AddMonoidHom.mem_range
private theorem kerIff_2 {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (x : M) :
    x ∈ (1 - σ).ker ↔ σ x = x := by
  rw [kerIff, subIdentity_268, AddMonoid.End.one_apply, sub_eq_zero, eq_comm]
private theorem rangeIff_25 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d e : ℕ)
    (hd : 0 < d) (hτ : τ ^ e = 1) (b : B) :
    (fun _ => b) ∈ (hqEnd (hqEnd_6 τ d) (d * e)).range ↔ b ∈ (hqEnd τ e).range := by
  rw [rangeIff_26, rangeIff_26]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨∑ j, f j, ?_⟩
    have h := congrFun ((mulEqSum_27 τ d e hd hτ f).symm.trans hf) ⟨0, hd⟩
    exact h
  · rintro ⟨c, hc⟩
    refine ⟨Pi.single ⟨0, hd⟩ c, ?_⟩
    rw [mulEqSum_27 τ d e hd hτ]
    funext i
    simp [hc]
private noncomputable def kerInProof_2 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ)
    (hd : 0 < d) : (1 - hqEnd_6 τ d).ker ≃+ (1 - τ).ker where
  toFun f := ⟨f.1 ⟨0, hd⟩, (kerIff_2 τ _).2
    (powIdentityEq τ d hd f.1 ((kerIff_2 _ _).1 f.2)).2⟩
  invFun b := ⟨fun _ => b.1, (kerIff_2 _ _).2 (by
    funext i
    rw [shiftEqMonomial]
    split_ifs
    · rfl
    · exact (kerIff_2 τ b.1).1 b.2)⟩
  left_inv f := Subtype.ext (funext fun i =>
    ((powIdentityEq τ d hd f.1 ((kerIff_2 _ _).1 f.2)).1 i).symm)
  right_inv b := rfl
  map_add' f g := rfl
private theorem infinitePlaceIdentity {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m : ℕ)
    (g : Fin (m + 1) → B) :
    ∑ j, hqEnd_6 τ (m + 1) g j = ∑ j, g j - g 0 + τ (g 0) := by
  have h1 : ∀ i : Fin m, hqEnd_6 τ (m + 1) g i.castSucc = g i.succ := by
    intro i
    have hi := i.isLt
    rw [shiftEqMonomial, dif_pos (by simp only [Fin.val_castSucc]; omega)]
    exact congrArg g (Fin.ext (by simp))
  have h2 : hqEnd_6 τ (m + 1) g (Fin.last m) = τ (g 0) := by
    rw [shiftEqMonomial, dif_neg (by simp)]
    exact congrArg (fun x => τ (g x)) (Fin.ext (by simp))
  rw [Fin.sum_univ_castSucc, Finset.sum_congr rfl (fun i _ => h1 i), h2, Fin.sum_univ_succ g]
  abel
private theorem sumEqSub_7 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m : ℕ)
    (g : Fin (m + 1) → B) :
    ∑ j, ((1 - hqEnd_6 τ (m + 1)) g) j = (1 - τ) (g 0) := by
  simp only [subIdentity_268, AddMonoid.End.one_apply, Pi.sub_apply, Finset.sum_sub_distrib,
    infinitePlaceIdentity]
  abel
private theorem addLeMultiplicative {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m : ℕ)
    (f : Fin (m + 1) → B) (hf : ∑ j, f j = 0) : ∃ g, (1 - hqEnd_6 τ (m + 1)) g = f := by
  let F : ℕ → B := fun k => if h : k < m + 1 then f ⟨k, h⟩ else 0
  refine ⟨fun i => -∑ k ∈ Finset.range i.val, F k, ?_⟩
  funext i
  rw [subIdentity_268, AddMonoid.End.one_apply, Pi.sub_apply, shiftEqMonomial]
  split_ifs with h
  · show -∑ k ∈ Finset.range i.val, F k - -∑ k ∈ Finset.range (i.val + 1), F k = f i
    rw [Finset.sum_range_succ]
    have hF : F i.val = f i := dif_pos i.isLt
    rw [hF]
    abel
  · have hi : i.val = m := by omega
    show -∑ k ∈ Finset.range i.val, F k - τ (-∑ k ∈ Finset.range 0, F k) = f i
    rw [Finset.sum_range_zero, neg_zero, map_zero, sub_zero]
    have hsum : ∑ k ∈ Finset.range (m + 1), F k = ∑ j, f j := by
      rw [Finset.sum_range]
      exact Finset.sum_congr rfl fun j _ => dif_pos j.isLt
    rw [hf, Finset.sum_range_succ] at hsum
    have monicInProof_34 : F m = f i := by
      show (if h : m < m + 1 then f ⟨m, h⟩ else 0) = f i
      rw [dif_pos (Nat.lt_succ_self m)]
      exact congrArg f (Fin.ext hi.symm)
    rw [hi, ← monicInProof_34, neg_eq_iff_add_eq_zero]
    exact hsum
private theorem rangeIff_29 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m : ℕ)
    (f : Fin (m + 1) → B) :
    f ∈ (1 - hqEnd_6 τ (m + 1)).range ↔ ∑ j, f j ∈ (1 - τ).range := by
  rw [rangeIff_26, rangeIff_26]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g 0, (sumEqSub_7 τ m g).symm⟩
  · rintro ⟨b, hb⟩
    have hs0 : ∑ j, (f - (1 - hqEnd_6 τ (m + 1)) (Pi.single 0 b)) j = 0 := by
      simp only [Pi.sub_apply]
      rw [Finset.sum_sub_distrib, sumEqSub_7, ← hb, Pi.single_eq_same, sub_self]
    obtain ⟨g, hg⟩ := addLeMultiplicative τ m _ hs0
    refine ⟨g + Pi.single 0 b, ?_⟩
    rw [map_add, hg, sub_add_cancel]
private def kerInProof_6 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m e : ℕ)
    (hτ : τ ^ e = 1) :
    (hqEnd (hqEnd_6 τ (m + 1)) ((m + 1) * e)).ker →+ (hqEnd τ e).ker where
  toFun f := ⟨∑ j, f.1 j, by
    have h := congrFun ((mulEqSum_27 τ (m + 1) e (Nat.succ_pos m) hτ f.1).symm.trans
      (AddMonoidHom.mem_ker.1 f.2)) 0
    exact AddMonoidHom.mem_ker.2 h⟩
  map_zero' := Subtype.ext (by simp)
  map_add' f g := Subtype.ext (by simp [Finset.sum_add_distrib])
theorem powEqSubmoduleField {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d e : ℕ)
    (hd : 0 < d) (hτ : τ ^ e = 1) :
    (hqEnd_6 τ d) ^ (d * e) = 1 ∧ Nonempty (submoduleField (hqEnd_6 τ d) (d * e) ≃+ submoduleField τ e) ∧
      Nonempty (kerObj (hqEnd_6 τ d) (d * e) ≃+ kerObj τ e) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  refine ⟨powEqOne_42 τ (m + 1) e hτ, ⟨?_⟩, ⟨?_⟩⟩
  · refine QuotientAddGroup.congr
      ((hqEnd (hqEnd_6 τ (m + 1)) ((m + 1) * e)).range.addSubgroupOf (1 - hqEnd_6 τ (m + 1)).ker)
      ((hqEnd τ e).range.addSubgroupOf (1 - τ).ker) (kerInProof_2 τ (m + 1) hd) ?_
    rw [AddSubgroup.map_equiv_eq_comap_symm]
    ext y
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_addSubgroupOf]
    exact rangeIff_25 τ (m + 1) e hd hτ y.1
  · let φ := (QuotientAddGroup.mk' ((1 - τ).range.addSubgroupOf (hqEnd τ e).ker)).comp
      (kerInProof_6 τ m e hτ)
    have hsurj : Function.Surjective φ := by
      intro y
      obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
      have hb := AddMonoidHom.mem_ker.1 b.2
      have hmem : (Pi.single 0 b.1 : Fin (m + 1) → B) ∈
          (hqEnd (hqEnd_6 τ (m + 1)) ((m + 1) * e)).ker := by
        rw [kerIff, mulEqSum_27 τ (m + 1) e hd hτ]
        funext i
        simp only [Finset.sum_pi_single', Finset.mem_univ, ite_true, Pi.zero_apply]
        exact hb
      refine ⟨⟨Pi.single 0 b.1, hmem⟩, ?_⟩
      simp only [φ, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply]
      congr 1
      exact Subtype.ext (by show ∑ j, (Pi.single 0 b.1 : Fin (m + 1) → B) j = b.1; simp)
    have hkerImpl : (1 - hqEnd_6 τ (m + 1)).range.addSubgroupOf
        (hqEnd (hqEnd_6 τ (m + 1)) ((m + 1) * e)).ker = φ.ker := by
      ext f
      rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker]
      simp only [φ, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      exact rangeIff_29 τ m f.1
    exact (QuotientAddGroup.quotientAddEquivOfEq hkerImpl).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)
end HQEnd
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/AddMonoidEqN.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace HQEnd
variable {A : Type*} [AddCommGroup A]
theorem addMonoidEqN (n : ℕ) (hn : 0 < n) :
    hqField (1 : AddMonoid.End ℤ) n ∧ hqCardSub (1 : AddMonoid.End ℤ) n = n := by
  have hkerImpl : (1 - (1 : AddMonoid.End ℤ)).ker = ⊤ := by
    rw [sub_self]
    ext x
    simp only [AddSubgroup.mem_top, iff_true]
    exact AddMonoidHom.mem_ker.mpr rfl
  have hN : ∀ x : ℤ, hqEnd (1 : AddMonoid.End ℤ) n x = (n : ℤ) * x := by
    intro x
    simp [hqEnd, Finset.sum_apply]
  have hrange : (hqEnd (1 : AddMonoid.End ℤ) n).range = AddSubgroup.zmultiples (n : ℤ) := by
    ext x
    simp only [AddMonoidHom.mem_range, hN, Int.mem_zmultiples_iff]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, hN y⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, hN y⟩
  have hAddMonoidEqBot : (hqEnd (1 : AddMonoid.End ℤ) n).ker = ⊥ := by
    ext x
    rw [AddSubgroup.mem_bot]
    show hqEnd (1 : AddMonoid.End ℤ) n x = 0 ↔ x = 0
    rw [hN]
    have : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [this]
    intro h
    omega
  have c0 : Nat.card (submoduleField (1 : AddMonoid.End ℤ) n) = n := by
    show AddSubgroup.relIndex _ _ = n
    rw [hkerImpl, AddSubgroup.relIndex_top_right, hrange, Int.index_zmultiples, Int.natAbs_natCast]
  have c1 : Nat.card (kerObj (1 : AddMonoid.End ℤ) n) = 1 := by
    show AddSubgroup.relIndex _ _ = 1
    rw [hAddMonoidEqBot, AddSubgroup.relIndex_bot_right]
  refine ⟨⟨Nat.finite_of_card_ne_zero (by rw [c0]; omega),
    Nat.finite_of_card_ne_zero (by rw [c1]; omega)⟩, ?_⟩
  unfold hqCardSub
  rw [c0, c1]
  simp
end HQEnd
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/AddMonoidHomMemKerMem.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField NumberField.InfinitePlace HQEnd
private lemma powIdentity_1044 {X : Type*} (π : Equiv.Perm X) (k : ℕ) (f : X → ℤ) :
    (hqEnd_2 π ^ k) f = f ∘ ⇑(π ^ k) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ]
    show (hqEnd_2 π ^ k) (hqEnd_2 π f) = _
    rw [ih]
    funext x
    simp only [Function.comp_apply, pow_succ', Equiv.Perm.mul_apply]
    rfl
private lemma powIdentity_458 {X ι : Type*} (π : Equiv.Perm X) (c : X → ι) (hc : ∀ x, c (π x) = c x)
    (k : ℕ) (x : X) : c ((π ^ k) x) = c x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hc, ih]
private lemma deductionOfEquivEq {A B : Type*} [AddCommGroup A] [AddCommGroup B] (σA : AddMonoid.End A)
    (hqEnd_9 : AddMonoid.End B) (n : ℕ) (e : A ≃+ B) (he : ∀ a, e (σA a) = hqEnd_9 (e a)) :
    (hqField hqEnd_9 n → hqField σA n) ∧ hqCardSub σA n = hqCardSub hqEnd_9 n := by
  obtain ⟨⟨subalgebraInProof_4⟩, ⟨E1Impl⟩⟩ := DeductionImpl.ArtinReciprocity.HQEnd.submoduleFieldEquiv σA hqEnd_9 n e he
  refine ⟨fun h => ?_, ?_⟩
  · have := h.1
    have := h.2
    exact ⟨Finite.of_equiv _ subalgebraInProof_4.toEquiv.symm, Finite.of_equiv _ E1Impl.toEquiv.symm⟩
  · unfold hqCardSub
    rw [Nat.card_congr subalgebraInProof_4.toEquiv, Nat.card_congr E1Impl.toEquiv]
private lemma addMonoidIdentity (d n : ℕ) (hd : 0 < d) (hn : 0 < n) (hdn : d ∣ n) :
    hqField (hqEnd_6 (1 : AddMonoid.End ℤ) d) n ∧
      hqCardSub (hqEnd_6 (1 : AddMonoid.End ℤ) d) n = (n : ℚ) / d := by
  obtain ⟨e, rfl⟩ := hdn
  have he : 0 < e := Nat.pos_of_mul_pos_left hn
  obtain ⟨_, ⟨subalgebraInProof_4⟩, ⟨E1Impl⟩⟩ :=
    DeductionImpl.ArtinReciprocity.HQEnd.powEqSubmoduleField (1 : AddMonoid.End ℤ) d e hd (one_pow e)
  obtain ⟨⟨pairIdentity, f1⟩, hq⟩ := DeductionImpl.ArtinReciprocity.HQEnd.addMonoidEqN e he
  refine ⟨⟨Finite.of_equiv _ subalgebraInProof_4.toEquiv.symm, Finite.of_equiv _ E1Impl.toEquiv.symm⟩, ?_⟩
  unfold hqCardSub
  rw [Nat.card_congr subalgebraInProof_4.toEquiv, Nat.card_congr E1Impl.toEquiv]
  rw [show ((Nat.card (submoduleField (1 : AddMonoid.End ℤ) e) : ℚ) / Nat.card (kerObj (1 : AddMonoid.End ℤ) e))
    = hqCardSub (1 : AddMonoid.End ℤ) e from rfl, hq]
  have : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp
theorem powEqCard_4 {X ι : Type*} [Finite X] [Fintype ι] (π : Equiv.Perm X) (n : ℕ)
    (hn : 0 < n) (hπ : π ^ n = 1) (c : X → ι) (hc : ∀ x, c (π x) = c x)
    (hsurj : Function.Surjective c) (htrans : ∀ x y, c x = c y → ∃ i : ℕ, (π ^ i) x = y) :
    hqEnd_2 π ^ n = 1 ∧ hqField (hqEnd_2 π) n ∧
      hqCardSub (hqEnd_2 π) n = ∏ i : ι, ((n : ℚ) / Nat.card {x // c x = i}) := by
  have hpowImpl : hqEnd_2 π ^ n = 1 := by
    ext f x
    rw [powIdentity_1044, hπ]
    rfl
  refine ⟨hpowImpl, ?_⟩
  set x₀ : ι → X := Function.surjInv hsurj with surjInvHsurj
  have hx₀ : ∀ i, c (x₀ i) = i := Function.surjInv_eq hsurj
  set p : ι → ℕ := fun i => Function.minimalPeriod (⇑π) (x₀ i) with hSpanIdentity
  have hper : ∀ i, Function.IsPeriodicPt (⇑π) n (x₀ i) := by
    intro i
    show (⇑π)^[n] (x₀ i) = x₀ i
    rw [Equiv.Perm.iterate_eq_pow, hπ]
    rfl
  have hp_pos : ∀ i, 0 < p i := fun i => (hper i).minimalPeriod_pos hn
  have hMinimalPeriodDvdIdentity : ∀ i, p i ∣ n := fun i => (hper i).minimalPeriod_dvd
  have hPowEqIterateMinimalPeriod : ∀ i, (π ^ p i) (x₀ i) = x₀ i := fun i => Function.iterate_minimalPeriod
  have hmodImpl : ∀ i k, (π ^ (k % p i)) (x₀ i) = (π ^ k) (x₀ i) := fun i k =>
    Function.iterate_mod_minimalPeriod_eq
  have hinj : ∀ i (j j' : ℕ), j < p i → j' < p i → (π ^ j) (x₀ i) = (π ^ j') (x₀ i) → j = j' :=
    fun i j j' hj hj' h => Function.iterate_injOn_Iio_minimalPeriod hj hj' h
  have hSLeUniv : ∀ i, Nat.card {x // c x = i} = p i := by
    intro i
    let g : Fin (p i) → {x // c x = i} := fun j =>
      ⟨(π ^ (j : ℕ)) (x₀ i), by rw [powIdentity_458 π c hc, hx₀]⟩
    have hg : Function.Bijective g := by
      constructor
      · intro j j' h
        exact Fin.ext (hinj i j j' j.2 j'.2 (congrArg Subtype.val h))
      · rintro ⟨x, hx⟩
        obtain ⟨k, hk⟩ := htrans (x₀ i) x (by rw [hx₀, hx])
        refine ⟨⟨k % p i, Nat.mod_lt _ (hp_pos i)⟩, ?_⟩
        apply Subtype.ext
        show (π ^ (k % p i)) (x₀ i) = x
        rw [hmodImpl, hk]
    rw [← Nat.card_eq_of_bijective g hg, Nat.card_eq_fintype_card, Fintype.card_fin]
  let ψ : (Σ i, Fin (p i)) → X := fun s => (π ^ (s.2 : ℕ)) (x₀ s.1)
  have hψ : Function.Bijective ψ := by
    constructor
    · rintro ⟨i, j⟩ ⟨i', j'⟩ h
      have hii : i = i' := by
        have := congrArg c h
        simp only [ψ, powIdentity_458 π c hc, hx₀] at this
        exact this
      subst hii
      have := Fin.ext (hinj i j j' j.2 j'.2 h)
      subst this
      rfl
    · intro x
      obtain ⟨k, hk⟩ := htrans (x₀ (c x)) x (by rw [hx₀])
      exact ⟨⟨c x, ⟨k % p (c x), Nat.mod_lt _ (hp_pos _)⟩⟩, by
        show (π ^ (k % p (c x))) (x₀ (c x)) = x
        rw [hmodImpl, hk]⟩
  let Ψ := Equiv.ofBijective ψ hψ
  let E : (X → ℤ) ≃+ (∀ i, Fin (p i) → ℤ) :=
    { toFun := fun f i j => f (ψ ⟨i, j⟩)
      invFun := fun g x => g (Ψ.symm x).1 (Ψ.symm x).2
      left_inv := fun f => by
        funext x
        show f (Ψ (Ψ.symm x)) = f x
        rw [Ψ.apply_symm_apply]
      right_inv := fun g => by
        funext i j
        show g (Ψ.symm (Ψ ⟨i, j⟩)).1 (Ψ.symm (Ψ ⟨i, j⟩)).2 = g i j
        rw [Ψ.symm_apply_apply]
      map_add' := fun f g => rfl }
  let τ : AddMonoid.End (∀ i, Fin (p i) → ℤ) :=
    { toFun := fun f i => hqEnd_6 (1 : AddMonoid.End ℤ) (p i) (f i)
      map_zero' := by funext i; simp
      map_add' := fun f g => by funext i; simp }
  have hE : ∀ f, E (hqEnd_2 π f) = τ (E f) := by
    intro f
    funext i j
    show f (π ((π ^ (j : ℕ)) (x₀ i))) =
      hqEnd_6 (1 : AddMonoid.End ℤ) (p i) (fun j => f ((π ^ (j : ℕ)) (x₀ i))) j
    show _ = if h : (j : ℕ) + 1 < p i then f ((π ^ ((j : ℕ) + 1)) (x₀ i))
      else (1 : AddMonoid.End ℤ) (f ((π ^ (0 : ℕ)) (x₀ i)))
    split_ifs with h
    · rw [← Equiv.Perm.mul_apply, ← pow_succ']
    · have hj : (j : ℕ) + 1 = p i := by have := j.2; omega
      rw [← Equiv.Perm.mul_apply, ← pow_succ', hj, hPowEqIterateMinimalPeriod]
      rfl
  obtain ⟨hProdIdentityAddMonoid, hτ⟩ := prodIdentity_75 (fun i => hqEnd_6 (1 : AddMonoid.End ℤ) (p i)) τ
    (fun f i => rfl) n (fun i => (addMonoidIdentity (p i) n (hp_pos i) hn (hMinimalPeriodDvdIdentity i)).1)
  obtain ⟨hback, heq⟩ := deductionOfEquivEq (hqEnd_2 π) τ n E hE
  refine ⟨hback hProdIdentityAddMonoid, ?_⟩
  rw [heq, hτ]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [(addMonoidIdentity (p i) n (hp_pos i) hn (hMinimalPeriodDvdIdentity i)).2, hSLeUniv]
theorem addMonoidHomMemKerMem {X : Type*} [Fintype X] (π : Equiv.Perm X) :
    ∀ f ∈ hqAdd_24 X, hqEnd_2 π f ∈ hqAdd_24 X := by
  intro f hf
  rw [hqAdd_24, AddMonoidHom.mem_ker] at hf ⊢
  simp only [AddMonoidHom.mk'_apply] at hf ⊢
  show ∑ x, f (π x) = 0
  rw [Equiv.sum_comp π f]
  exact hf
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/InfinitePlaceEqCard.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField NumberField.InfinitePlace HQEnd
private theorem powIdentity_211_infinitePlace {A : Type*} [AddCommGroup A] (φ : AddMonoid.End A)
    (H : AddSubgroup A) (h : ∀ x ∈ H, φ x ∈ H) (k : ℕ) (x : H) :
    (((hqEnd_4 φ H h) ^ k) x : A) = (φ ^ k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ih (hqEnd_4 φ H h x)
private theorem powIdentity_742 (K M : Type) [Field K] [NumberField K] [Field M]
    [NumberField M] [Algebra K M] [IsGalois K M] (σ : Gal(M/K)) (k : ℕ) (w : InfinitePlace M) :
    ((equivPerm_15 K M σ) ^ k) w = (σ⁻¹ ^ k) • w := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ, mul_smul]
    rfl
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
theorem infinitePlaceEqCard (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    hqField (hqEnd_4 (hqEnd_2 (equivPerm_15 K M σ)) (hqAdd_24 (InfinitePlace M))
        (addMonoidHomMemKerMem _)) (Module.finrank K M) ∧
      hqCardSub (hqEnd_4 (hqEnd_2 (equivPerm_15 K M σ)) (hqAdd_24 (InfinitePlace M))
        (addMonoidHomMemKerMem _)) (Module.finrank K M) =
        (2 ^ (infinitePlaceIsReal_2 K M).card : ℚ) / Module.finrank K M := by
  classical
  have hn : 0 < Module.finrank K M := Module.finrank_pos
  have hcard : Nat.card Gal(M/K) = Module.finrank K M := IsGalois.card_aut_eq_finrank K M
  have hRingHomIdentity_6 : equivPerm_15 K M σ ^ Module.finrank K M = 1 := by
    ext w
    rw [powIdentity_742, ← hcard, pow_card_eq_one', one_smul]
    rfl
  have hc : ∀ w : InfinitePlace M, (equivPerm_15 K M σ w).comap (algebraMap K M) =
      w.comap (algebraMap K M) := fun w =>
    ((mem_orbit_iff (k := K)).mp (MulAction.mem_orbit w σ⁻¹)).symm
  have hsurj : Function.Surjective fun w : InfinitePlace M => w.comap (algebraMap K M) :=
    comap_surjective
  have htrans : ∀ x y : InfinitePlace M, x.comap (algebraMap K M) = y.comap (algebraMap K M) →
      ∃ i : ℕ, (equivPerm_15 K M σ ^ i) x = y := by
    intro x y hxy
    obtain ⟨g, hg⟩ := exists_smul_eq_of_comap_eq (k := K) hxy
    have hg' : g ∈ Submonoid.powers σ⁻¹ := by
      rw [mem_powers_iff_mem_zpowers, Subgroup.zpowers_inv]
      exact hσ g
    obtain ⟨i, hi⟩ := hg'
    subst hi
    exact ⟨i, by rw [powIdentity_742]; exact hg⟩
  obtain ⟨hPowEqPowLePowRight_83, hCardinalIdentity, hQExpansionIdentity⟩ := powEqCard_4 (equivPerm_15 K M σ) (Module.finrank K M) hn hRingHomIdentity_6
    (fun w => w.comap (algebraMap K M)) hc hsurj htrans
  have hFinrankIdentity_72 : hqCardSub (hqEnd_2 (equivPerm_15 K M σ)) (Module.finrank K M) =
      ∏ v : InfinitePlace K, ((Module.finrank K M : ℕ) : ℚ) /
        Nat.card {w : InfinitePlace M // w.comap (algebraMap K M) = v} := hQExpansionIdentity
  have hmem : ∀ b : InfinitePlace M → ℤ, b ∈ hqAdd_24 (InfinitePlace M) ↔ ∑ x, b x = 0 :=
    fun b => Iff.rfl
  let fEqRange : (InfinitePlace M → ℤ) →+ ℤ :=
    AddMonoidHom.mk' (fun f => ∑ x, f x) fun a b => by simp [Finset.sum_add_distrib]
  have hLogEqBy_10 : ∀ b, fEqRange b = ∑ x, b x := fun b => rfl
  have hex := mulIdentity_185
    (hqEnd_4 (hqEnd_2 (equivPerm_15 K M σ)) (hqAdd_24 (InfinitePlace M))
      (addMonoidHomMemKerMem _)) (hqEnd_2 (equivPerm_15 K M σ)) (1 : AddMonoid.End ℤ)
    (Module.finrank K M) (hqAdd_24 (InfinitePlace M)).subtype fEqRange Subtype.val_injective
    (by
      intro k
      obtain ⟨w₀⟩ : Nonempty (InfinitePlace M) := inferInstance
      exact ⟨Pi.single w₀ k, by simp [hLogEqBy_10]⟩)
    (by
      intro b
      rw [hLogEqBy_10]
      constructor
      · intro hb
        exact ⟨⟨b, (hmem b).mpr hb⟩, rfl⟩
      · rintro ⟨a, rfl⟩
        exact (hmem a).mp a.2)
    (fun a => rfl)
    (fun b => by
      show ∑ x, b (equivPerm_15 K M σ x) = ∑ x, b x
      exact Equiv.sum_comp _ b)
    (by
      refine AddMonoidHom.ext fun a => Subtype.ext ?_
      have h := powIdentity_211_infinitePlace (hqEnd_2 (equivPerm_15 K M σ)) (hqAdd_24 (InfinitePlace M))
        (addMonoidHomMemKerMem _) (Module.finrank K M) a
      rw [hPowEqPowLePowRight_83] at h
      exact h)
    hPowEqPowLePowRight_83 (one_pow _)
  obtain ⟨hFinrankIdentity_6, hq⟩ := hex.2.2 hCardinalIdentity (addMonoidEqN _ hn).1
  refine ⟨hFinrankIdentity_6, ?_⟩
  rw [(addMonoidEqN _ hn).2, hFinrankIdentity_72] at hq
  have key : ∀ v : InfinitePlace K, ((Module.finrank K M : ℕ) : ℚ) /
      Nat.card {w : InfinitePlace M // w.comap (algebraMap K M) = v} =
      if (v.IsReal ∧ ∃ w : InfinitePlace M, w.comap (algebraMap K M) = v ∧ w.IsComplex)
      then 2 else 1 := by
    intro v
    obtain ⟨w, hw⟩ := hsurj v
    subst hw
    have hSLeUniv : Nat.card {w' : InfinitePlace M //
        w'.comap (algebraMap K M) = w.comap (algebraMap K M)} =
        Nat.card (MulAction.orbit Gal(M/K) w) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun w' => by rw [mem_orbit_iff (k := K), eq_comm])
    have heightOneSpectrum_6 : Nat.card (MulAction.stabilizer Gal(M/K) w) *
        Nat.card (MulAction.orbit Gal(M/K) w) = Module.finrank K M := by
      rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer, Subgroup.card_mul_index, hcard]
    have hst := card_stabilizer (k := K) (w := w)
    have hiff : (IsReal (w.comap (algebraMap K M)) ∧ ∃ w' : InfinitePlace M,
        w'.comap (algebraMap K M) = w.comap (algebraMap K M) ∧ w'.IsComplex) ↔
        IsRamified K w := by
      rw [isRamified_iff]
      constructor
      · rintro ⟨hr, w', hw', hc'⟩
        obtain ⟨g, rfl⟩ := exists_smul_eq_of_comap_eq (k := K) hw'.symm
        exact ⟨isComplex_smul_iff.mp hc', hr⟩
      · rintro ⟨hc', hr⟩
        exact ⟨hr, w, rfl, hc'⟩
    show ((Module.finrank K M : ℕ) : ℚ) / Nat.card {w' : InfinitePlace M //
        w'.comap (algebraMap K M) = w.comap (algebraMap K M)} = _
    rw [hSLeUniv]
    by_cases hu : IsUnramified K w
    · have h1 : ¬ (IsReal (w.comap (algebraMap K M)) ∧ ∃ w' : InfinitePlace M,
          w'.comap (algebraMap K M) = w.comap (algebraMap K M) ∧ w'.IsComplex) :=
        fun h => (hiff.mp h) hu
      simp only [h1, reduceIte]
      simp only [hst, hu, reduceIte, one_mul] at heightOneSpectrum_6
      rw [heightOneSpectrum_6, div_self (Nat.cast_ne_zero.mpr hn.ne')]
    · simp only [hiff.mpr hu, and_self, reduceIte]
      simp only [hst, hu, reduceIte] at heightOneSpectrum_6
      have h0 : (Nat.card (MulAction.orbit Gal(M/K) w) : ℚ) ≠ 0 := by
        rw [Nat.cast_ne_zero]
        intro h0
        rw [h0] at heightOneSpectrum_6
        omega
      have h2 : ((Module.finrank K M : ℕ) : ℚ) = 2 * (Nat.card (MulAction.orbit Gal(M/K) w) : ℚ) := by
        exact_mod_cast heightOneSpectrum_6.symm
      rw [h2, mul_div_assoc, div_self h0, mul_one]
  have hprodImpl : ∏ v : InfinitePlace K, ((Module.finrank K M : ℕ) : ℚ) /
      Nat.card {w : InfinitePlace M // w.comap (algebraMap K M) = v} =
      2 ^ (infinitePlaceIsReal_2 K M).card := by
    rw [Finset.prod_congr rfl fun v _ => key v, Finset.prod_ite, Finset.prod_const,
      Finset.prod_const_one, mul_one]
    congr 1
    rw [← Finset.card_map (Function.Embedding.subtype fun v : InfinitePlace K => v.IsReal)]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨hr, hw⟩
      refine ⟨⟨v, hr⟩, ?_, rfl⟩
      simp only [infinitePlaceIsReal_2, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hw
    · rintro ⟨v', hv', rfl⟩
      simp only [infinitePlaceIsReal_2, Finset.mem_filter, Finset.mem_univ, true_and] at hv'
      exact ⟨v'.2, hv'⟩
  rw [hprodImpl] at hq
  rw [eq_div_iff (Nat.cast_ne_zero.mpr hn.ne'), hq]
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/ExistsInfinitePlaceLog.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField NumberField.InfinitePlace HQEnd
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
theorem existsInfinitePlaceLog (w₀ : InfinitePlace M) :
    ∃ u : (𝓞 M)ˣ, (∀ w : InfinitePlace M, w ≠ w₀ → Real.log (w ((u : 𝓞 M) : M)) < 0) ∧
      ∀ g : Gal(M/K), g • w₀ = w₀ → g ((u : 𝓞 M) : M) = ((u : 𝓞 M) : M) := by
  classical
  have hfin : Module.Finite K M := Module.Finite.of_restrictScalars_finite ℚ K M
  obtain ⟨u₁, hu₁⟩ := NumberField.Units.dirichletUnitTheorem.exists_unit M w₀
  let φ : Gal(M/K) → (𝓞 M)ˣ := fun g =>
    Units.map (RingOfIntegers.mapRingEquiv (g : M ≃+* M)).toMonoidHom u₁
  have hφ : ∀ g : Gal(M/K), (((φ g : 𝓞 M)) : M) = g ((u₁ : 𝓞 M) : M) := fun g => rfl
  let D : Finset Gal(M/K) := Finset.univ.filter (fun g => g • w₀ = w₀)
  have hD : ∀ g : Gal(M/K), g ∈ D ↔ g • w₀ = w₀ := fun g => by simp [D]
  have hcoe : (((∏ g ∈ D, φ g : (𝓞 M)ˣ) : 𝓞 M) : M) = ∏ g ∈ D, g ((u₁ : 𝓞 M) : M) := by
    rw [Units.coe_prod]
    exact (map_prod (algebraMap (𝓞 M) M) _ _).trans (Finset.prod_congr rfl fun g _ => hφ g)
  refine ⟨∏ g ∈ D, φ g, ?_, ?_⟩
  · intro w hw
    rw [hcoe, map_prod, Real.log_prod]
    · have hNeInProof : D.Nonempty := ⟨1, (hD 1).2 (one_smul _ _)⟩
      have hlt := Finset.sum_lt_sum_of_nonempty hNeInProof (g := fun _ => (0 : ℝ))
        (f := fun g => Real.log (w (g ((u₁ : 𝓞 M) : M)))) (fun g hg => by
          have hg' := (hD g).1 hg
          have hne' : g⁻¹ • w ≠ w₀ := by
            intro h
            apply hw
            calc w = g • (g⁻¹ • w) := (smul_inv_smul g w).symm
              _ = g • w₀ := by rw [h]
              _ = w₀ := hg'
          have := hu₁ (g⁻¹ • w) hne'
          simpa [InfinitePlace.smul_apply, AlgEquiv.aut_inv] using this)
      simpa using hlt
    · intro g _
      exact (map_ne_zero w).2 ((map_ne_zero g).2 (NumberField.Units.coe_ne_zero u₁))
  · intro g hg
    rw [hcoe, map_prod]
    refine Finset.prod_nbij' (fun d => g * d) (fun d => g⁻¹ * d) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_coe, hD] at hd ⊢
      rw [mul_smul, hd, hg]
    · intro d hd
      simp only [Finset.mem_coe, hD] at hd ⊢
      rw [mul_smul, hd]
      calc g⁻¹ • w₀ = g⁻¹ • (g • w₀) := by rw [hg]
        _ = w₀ := inv_smul_smul g w₀
    · intro d _
      simp
    · intro d _
      simp
    · intro d _
      rfl
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/XEqZero.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField NumberField.InfinitePlace HQEnd
theorem xEqZero_38 {X : Type*} [Fintype X] (A : X → X → ℝ)
    (hA : ∀ i j, i ≠ j → A i j < 0) (hcol : ∀ j, ∑ i, A i j = 0) (x : X → ℝ)
    (hx : ∑ j, x j = 0) (hAx : ∀ i, ∑ j, A i j * x j = 0) : x = 0 := by
  classical
  by_contra hNeInProof
  have hex : ∃ j, x j ≠ 0 := by
    by_contra h
    push Not at h
    exact hNeInProof (funext h)
  have hPNeBot : ∃ p, 0 < x p := by
    by_contra h
    push Not at h
    have h0 := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => h j)).1 hx
    obtain ⟨j, hj⟩ := hex
    exact hj (h0 j (Finset.mem_univ j))
  obtain ⟨p, hp⟩ := hPNeBot
  have hQne : ∃ q, x q ≤ 0 := by
    by_contra h
    push Not at h
    have h0 : 0 < ∑ j, x j := Finset.sum_pos (fun j _ => h j) ⟨p, Finset.mem_univ p⟩
    linarith
  obtain ⟨q, hq⟩ := hQne
  have hsum : ∑ j, x j * ∑ i ∈ Finset.univ.filter (fun i => 0 < x i), A i j = 0 := by
    have h0 : ∑ i ∈ Finset.univ.filter (fun i => 0 < x i), ∑ j, A i j * x j = 0 :=
      Finset.sum_eq_zero (fun i _ => hAx i)
    rw [Finset.sum_comm] at h0
    refine Eq.trans ?_ h0
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hcpos : ∀ j, 0 < x j → 0 < ∑ i ∈ Finset.univ.filter (fun i => 0 < x i), A i j := by
    intro j hj
    have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < x i) (fun i => A i j)
    rw [hcol j] at h1
    have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 < x i), A i j < 0 := by
      apply Finset.sum_neg
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hA i j (fun h => hi (by rw [h]; exact hj))
      · exact ⟨q, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact not_lt.2 hq⟩
    linarith
  have hUnivEqBy_5 : ∀ j, ¬ 0 < x j → ∑ i ∈ Finset.univ.filter (fun i => 0 < x i), A i j < 0 := by
    intro j hj
    apply Finset.sum_neg
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hA i j (fun h => hj (by rw [← h]; exact hi))
    · exact ⟨p, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hp⟩
  have htermImpl : ∀ j, 0 ≤ x j * ∑ i ∈ Finset.univ.filter (fun i => 0 < x i), A i j := by
    intro j
    by_cases hj : 0 < x j
    · exact le_of_lt (mul_pos hj (hcpos j hj))
    · exact mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hj) (le_of_lt (hUnivEqBy_5 j hj))
  have hpos : 0 < ∑ j, x j * ∑ i ∈ Finset.univ.filter (fun i => 0 < x i), A i j :=
    Finset.sum_pos' (fun j _ => htermImpl j) ⟨p, Finset.mem_univ p, mul_pos hp (hcpos p hp)⟩
  linarith
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/FEqZero.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField NumberField.InfinitePlace HQEnd
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private theorem unitsIdentity_10 (σ : Gal(M/K)) (x : Mˣ) :
    ((unitsInProof K M σ x : Mˣ) : M) = σ (x : M) := rfl
private noncomputable def infinitePlaceInProof_12 (w : InfinitePlace M) : InfinitePlace M :=
  (Quotient.mk (MulAction.orbitRel Gal(M/K) (InfinitePlace M)) w).out
private theorem existsGalInfinitePlace (w : InfinitePlace M) :
    ∃ g : Gal(M/K), g • infinitePlaceInProof_12 (K := K) w = w := by
  have h := Quotient.mk_out (s := MulAction.orbitRel Gal(M/K) (InfinitePlace M)) w
  rw [MulAction.orbitRel_apply] at h
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp h
  refine ⟨g⁻¹, ?_⟩
  simp only [infinitePlaceInProof_12, ← hg, inv_smul_smul]
private theorem infinitePlaceInProof_36 (σ : Gal(M/K)) (w : InfinitePlace M) :
    infinitePlaceInProof_12 (K := K) (σ • w) = infinitePlaceInProof_12 (K := K) w := by
  unfold infinitePlaceInProof_12
  congr 1
  exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit w σ))
private noncomputable def galInProof_2 (w : InfinitePlace M) : Gal(M/K) :=
  (existsGalInfinitePlace (K := K) w).choose
private theorem galInProof_7 (w : InfinitePlace M) : galInProof_2 (K := K) w • infinitePlaceInProof_12 (K := K) w = w :=
  (existsGalInfinitePlace (K := K) w).choose_spec
private noncomputable def unitsAlgebraMap_2 (v : InfinitePlace M) : Mˣ :=
  Units.map (algebraMap (𝓞 M) M : 𝓞 M →* M) (existsInfinitePlaceLog (K := K) v).choose
private theorem logInProof_128 (v w : InfinitePlace M) (h : w ≠ v) :
    Real.log (w ((unitsAlgebraMap_2 (K := K) v : Mˣ) : M)) < 0 :=
  (existsInfinitePlaceLog (K := K) v).choose_spec.1 w h
private theorem galInProof_8 (v : InfinitePlace M) (g : Gal(M/K)) (h : g • v = v) :
    g ((unitsAlgebraMap_2 (K := K) v : Mˣ) : M) = (unitsAlgebraMap_2 (K := K) v : Mˣ) :=
  (existsInfinitePlaceLog (K := K) v).choose_spec.2 g h
private noncomputable def inlEqOne (w : InfinitePlace M) : Mˣ :=
  unitsInProof K M (galInProof_2 (K := K) w) (unitsAlgebraMap_2 (K := K) (infinitePlaceInProof_12 (K := K) w))
private theorem hqGrp_91 (w : InfinitePlace M) : inlEqOne (K := K) w ∈ hqGrp_41 M :=
  unitsGalRestrictMem _ _ ⟨_, rfl⟩
private theorem infinitePlaceUnits (w : InfinitePlace M) (g : Gal(M/K)) (hg : g • infinitePlaceInProof_12 (K := K) w = w) :
    inlEqOne (K := K) w = unitsInProof K M g (unitsAlgebraMap_2 (K := K) (infinitePlaceInProof_12 (K := K) w)) := by
  apply Units.ext
  rw [inlEqOne, unitsIdentity_10, unitsIdentity_10]
  have hfix : (g⁻¹ * galInProof_2 (K := K) w) • infinitePlaceInProof_12 (K := K) w = infinitePlaceInProof_12 (K := K) w := by
    rw [mul_smul, galInProof_7, inv_smul_eq_iff]
    exact hg.symm
  have h1 := congrArg g (galInProof_8 (K := K) _ _ hfix)
  rw [AlgEquiv.mul_apply] at h1
  simpa [AlgEquiv.aut_inv] using h1
private theorem galInfinitePlace (σ : Gal(M/K)) (w : InfinitePlace M) :
    unitsInProof K M σ (inlEqOne (K := K) w) = inlEqOne (K := K) (σ • w) := by
  rw [infinitePlaceUnits (σ • w) (σ * galInProof_2 (K := K) w) (by rw [infinitePlaceInProof_36, mul_smul, galInProof_7]), infinitePlaceInProof_36]
  apply Units.ext
  rw [inlEqOne, unitsIdentity_10, unitsIdentity_10, unitsIdentity_10, AlgEquiv.mul_apply]
private theorem logInProof_136 (w w' : InfinitePlace M) (h : w' ≠ w) :
    Real.log (w' ((inlEqOne (K := K) w : Mˣ) : M)) < 0 := by
  have hNeInProof : (galInProof_2 (K := K) w)⁻¹ • w' ≠ infinitePlaceInProof_12 (K := K) w := by
    intro h'
    apply h
    rw [← galInProof_7 (K := K) w, ← h', smul_inv_smul]
  have := logInProof_128 (K := K) (infinitePlaceInProof_12 (K := K) w) _ hNeInProof
  rw [InfinitePlace.smul_apply] at this
  simpa [inlEqOne, unitsIdentity_10, AlgEquiv.aut_inv] using this
private noncomputable def galInProof_10 (f : InfinitePlace M → ℤ) : Mˣ := ∏ w, inlEqOne (K := K) w ^ f w
private theorem subgroupProdMem (f : InfinitePlace M → ℤ) : galInProof_10 (K := K) f ∈ hqGrp_41 M :=
  Subgroup.prod_mem _ fun w _ => zpow_mem (hqGrp_91 w) _
private noncomputable def toAffinePoint_21 : hqAdd_24 (InfinitePlace M) →+ Additive (hqGrp_41 M) :=
  AddMonoidHom.mk' (fun f => Additive.ofMul ⟨galInProof_10 (K := K) (f : InfinitePlace M → ℤ), subgroupProdMem (K := K) _⟩) (by
    intro f g
    apply Additive.toMul.injective
    apply Subtype.ext
    change galInProof_10 (K := K) ((f : InfinitePlace M → ℤ) + (g : InfinitePlace M → ℤ)) =
      galInProof_10 (K := K) (f : InfinitePlace M → ℤ) * galInProof_10 (K := K) (g : InfinitePlace M → ℤ)
    simp only [galInProof_10, Pi.add_apply, zpow_add, Finset.prod_mul_distrib])
private theorem additiveToMul_2 (f : hqAdd_24 (InfinitePlace M)) :
    ((Additive.toMul (toAffinePoint_21 (K := K) f) : hqGrp_41 M) : Mˣ) = galInProof_10 (K := K) (f : InfinitePlace M → ℤ) := rfl
private theorem logInProof_133 (f : InfinitePlace M → ℤ) (w' : InfinitePlace M) :
    Real.log (w' ((galInProof_10 (K := K) (f : InfinitePlace M → ℤ) : Mˣ) : M)) =
      ∑ w, (f w : ℝ) * Real.log (w' ((inlEqOne (K := K) w : Mˣ) : M)) := by
  rw [galInProof_10, Units.coe_prod, map_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, Real.log_zpow]
  · intro w _
    exact (InfinitePlace.pos_iff.mpr (Units.ne_zero _)).ne'
theorem fEqZero_24 (σ : Gal(M/K)) :
    ∃ ψ : hqAdd_24 (InfinitePlace M) →+ Additive (hqGrp_41 M),
      (∀ f, ψ (hqEnd_4 (hqEnd_2 (equivPerm_15 K M σ)) (hqAdd_24 (InfinitePlace M))
          (addMonoidHomMemKerMem _) f) =
        hqEnd_3 (unitsInProof K M σ) (hqGrp_41 M) (unitsGalRestrictMem σ) (ψ f)) ∧
      ∀ f, IsOfFinAddOrder (ψ f) → f = 0 := by
  refine ⟨toAffinePoint_21 (K := K), ?_, ?_⟩
  · intro f
    apply Additive.toMul.injective
    apply Subtype.ext
    change galInProof_10 (K := K) (fun w => (f : InfinitePlace M → ℤ) (equivPerm_15 K M σ w)) =
      unitsInProof K M σ (galInProof_10 (K := K) (f : InfinitePlace M → ℤ))
    rw [galInProof_10, galInProof_10, map_prod]
    simp only [map_zpow, galInfinitePlace]
    symm
    refine Fintype.prod_equiv (MulAction.toPerm σ) _ _ fun w => ?_
    simp [equivPerm_15, MulAction.toPerm_apply]
  · intro f hfin
    have h1 : IsOfFinOrder (galInProof_10 (K := K) (f : InfinitePlace M → ℤ)) := by
      have h0 : IsOfFinOrder (Additive.toMul (toAffinePoint_21 (K := K) f)) :=
        (isOfFinAddOrder_ofMul_iff (x := Additive.toMul (toAffinePoint_21 (K := K) f))).mp hfin
      exact (hqGrp_41 M).subtype.isOfFinOrder h0
    obtain ⟨n, hn, hxn⟩ := h1.exists_pow_eq_one
    have hw : ∀ w' : InfinitePlace M, Real.log (w' ((galInProof_10 (K := K) (f : InfinitePlace M → ℤ) : Mˣ) : M)) = 0 := by
      intro w'
      have hp : w' ((galInProof_10 (K := K) (f : InfinitePlace M → ℤ) : Mˣ) : M) ^ n = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, hxn, Units.val_one, map_one]
      rw [(pow_eq_one_iff_of_nonneg (apply_nonneg w' _) hn.ne').mp hp, Real.log_one]
    have hsum : ∑ w, (f : InfinitePlace M → ℤ) w = 0 := f.2
    have hx := xEqZero_38
      (fun w' w => (w'.mult : ℝ) * Real.log (w' ((inlEqOne (K := K) w : Mˣ) : M)))
      (fun w' w h => mul_neg_of_pos_of_neg (by exact_mod_cast InfinitePlace.mult_pos)
        (logInProof_136 w w' h))
      (fun w => by
        obtain ⟨v, hvImpl⟩ := hqGrp_91 (K := K) w
        rw [← hvImpl]
        exact NumberField.Units.sum_mult_mul_log v)
      (fun w => ((f : InfinitePlace M → ℤ) w : ℝ))
      (by exact_mod_cast hsum)
      (fun w' => by
        have h2 := logInProof_133 (K := K) (f : InfinitePlace M → ℤ) w'
        rw [hw w'] at h2
        calc ∑ w, (w'.mult : ℝ) * Real.log (w' ((inlEqOne (K := K) w : Mˣ) : M)) *
              ((f : InfinitePlace M → ℤ) w : ℝ)
            = (w'.mult : ℝ) * ∑ w, ((f : InfinitePlace M → ℤ) w : ℝ) *
              Real.log (w' ((inlEqOne (K := K) w : Mˣ) : M)) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun w _ => by ring
          _ = 0 := by rw [← h2, mul_zero])
    apply Subtype.ext
    funext w
    have := congrFun hx w
    simpa using this
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/RangeTorsion.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField NumberField.InfinitePlace HQEnd
variable {M : Type} [Field M] [NumberField M]
private noncomputable def additiveInProof : Additive (𝓞 M)ˣ ≃+ Additive (hqGrp_41 M) :=
  MulEquiv.toAdditive (MonoidHom.ofInjective (f := Units.map (algebraMap (𝓞 M) M : 𝓞 M →* M))
    (Units.map_injective (FaithfulSMul.algebraMap_injective (𝓞 M) M)))
private instance instAdditive : Module.Finite ℤ (Additive (hqGrp_41 M)) :=
  Module.Finite.equiv (additiveInProof (M := M)).toIntLinearEquiv
private theorem finrankEqCard_11 :
    Module.finrank ℤ (Additive (hqGrp_41 M)) = Fintype.card (InfinitePlace M) - 1 := by
  rw [← (additiveInProof (M := M)).toIntLinearEquiv.finrank_eq, NumberField.Units.finrank_eq]
  rfl
theorem torsionAdditive : Finite (AddCommGroup.torsion (Additive (hqGrp_41 M))) := by
  refine Finite.of_injective (β := NumberField.Units.torsion M)
    (fun x => ⟨Additive.toMul ((additiveInProof (M := M)).symm x.1), ?_⟩) ?_
  · have h0 : IsOfFinAddOrder x.1 := x.2
    have h : IsOfFinAddOrder ((additiveInProof (M := M)).symm x.1) :=
      (additiveInProof (M := M)).symm.toAddMonoidHom.isOfFinAddOrder h0
    exact isOfFinAddOrder_ofMul_iff.mp h
  · intro x y hxy
    have h := congrArg (fun z : NumberField.Units.torsion M => Additive.ofMul z.1) hxy
    simp only [ofMul_toMul] at h
    exact Subtype.ext ((additiveInProof (M := M)).symm.injective h)
private theorem finrankEqCard_12 (W : Type) [Fintype W] [Nonempty W] :
    Module.finrank ℤ (hqAdd_24 W) = Fintype.card W - 1 := by
  classical
  let s : (W → ℤ) →ₗ[ℤ] ℤ := (AddMonoidHom.mk' (fun f : W → ℤ => ∑ x, f x) fun f g => by
    simp [Finset.sum_add_distrib]).toIntLinearMap
  have hs : Function.Surjective s := by
    intro n
    obtain ⟨w⟩ := ‹Nonempty W›
    refine ⟨Pi.single w n, ?_⟩
    simp [s]
  have h1 := (LinearMap.ker s).finrank_quotient_add_finrank
  rw [(s.quotKerEquivOfSurjective hs).finrank_eq, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card] at h1
  have hk : (LinearMap.ker s).toAddSubgroup = hqAdd_24 W := by
    ext f
    simp [s, hqAdd_24]
  have e : hqAdd_24 W ≃+ LinearMap.ker s := AddEquiv.addSubgroupCongr hk.symm
  rw [e.toIntLinearEquiv.finrank_eq]
  omega
theorem rangeTorsion (ψ : hqAdd_24 (InfinitePlace M) →+ Additive (hqGrp_41 M))
    (hψ : ∀ f, IsOfFinAddOrder (ψ f) → f = 0) :
    (ψ.range ⊔ AddCommGroup.torsion (Additive (hqGrp_41 M))).FiniteIndex := by
  have hinj : Function.Injective ψ.toIntLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    exact hψ f (by simp only [AddMonoidHom.coe_toIntLinearMap] at hf; rw [hf]; exact IsOfFinAddOrder.zero)
  let N := LinearMap.range ψ.toIntLinearMap
  have hN : Module.finrank ℤ N = Module.finrank ℤ (Additive (hqGrp_41 M)) := by
    rw [← (LinearEquiv.ofInjective _ hinj).finrank_eq, finrankEqCard_12, finrankEqCard_11]
  have hq := N.finrank_quotient_add_finrank
  rw [hN] at hq
  have hq0Impl : Module.finrank ℤ (Additive (hqGrp_41 M) ⧸ N) = 0 := by omega
  have hfin : Finite (Additive (hqGrp_41 M) ⧸ N) :=
    Module.finite_of_fg_torsion _ (Module.finrank_eq_zero_iff_isTorsion.mp hq0Impl)
  have hR : N.toAddSubgroup = ψ.range := by
    ext x
    simp [N]
  have hfin' : Finite (Additive (hqGrp_41 M) ⧸ N.toAddSubgroup) := hfin
  rw [hR] at hfin'
  have : ψ.range.FiniteIndex := (AddSubgroup.finiteIndex_iff_finite_quotient).mpr hfin'
  exact AddSubgroup.finiteIndex_of_le le_sup_left
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/FinrankEqCard.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField NumberField.InfinitePlace HQEnd
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private lemma powIdentity_211 {A : Type*} [AddCommGroup A] (φ : AddMonoid.End A)
    (H : AddSubgroup A) (h : ∀ x ∈ H, φ x ∈ H) (k : ℕ) (x : H) :
    (((hqEnd_4 φ H h) ^ k) x : A) = (φ ^ k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    calc (((hqEnd_4 φ H h) ^ (k + 1)) x : A)
        = (((hqEnd_4 φ H h) ^ k) (hqEnd_4 φ H h x) : A) := by rw [pow_succ]; rfl
      _ = (φ ^ k) (φ x) := ih _
      _ = (φ ^ (k + 1)) x := by rw [pow_succ]; rfl
private lemma toMulIdentity_2 (σ : Gal(M/K)) (k : ℕ) (x : Additive (hqGrp_41 M)) :
    ((((((hqEnd_3 (unitsInProof K M σ) (hqGrp_41 M) (unitsGalRestrictMem σ)) ^ k) x).toMul :
      hqGrp_41 M) : Mˣ) : M) = (σ ^ k) (((x.toMul : hqGrp_41 M) : Mˣ) : M) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    calc ((((((hqEnd_3 (unitsInProof K M σ) (hqGrp_41 M) (unitsGalRestrictMem σ)) ^ (k + 1)) x).toMul :
          hqGrp_41 M) : Mˣ) : M)
        = ((((((hqEnd_3 (unitsInProof K M σ) (hqGrp_41 M) (unitsGalRestrictMem σ)) ^ k)
            (hqEnd_3 (unitsInProof K M σ) (hqGrp_41 M) (unitsGalRestrictMem σ) x)).toMul :
            hqGrp_41 M) : Mˣ) : M) := by rw [pow_succ]; rfl
      _ = (σ ^ k) (σ (((x.toMul : hqGrp_41 M) : Mˣ) : M)) := ih _
      _ = (σ ^ (k + 1)) (((x.toMul : hqGrp_41 M) : Mˣ) : M) := by rw [pow_succ]; rfl
theorem finrankEqCard_7 (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    hqField (hqEnd_3 (unitsInProof K M σ) (hqGrp_41 M) (unitsGalRestrictMem σ)) (Module.finrank K M) ∧
      hqCardSub (hqEnd_3 (unitsInProof K M σ) (hqGrp_41 M) (unitsGalRestrictMem σ))
        (Module.finrank K M) = (2 ^ (infinitePlaceIsReal_2 K M).card : ℚ) / Module.finrank K M := by
  classical
  set n := Module.finrank K M with denInProof_13
  set σA := hqEnd_3 (unitsInProof K M σ) (hqGrp_41 M) (unitsGalRestrictMem σ) with hMulEqSubMem
  set σS := hqEnd_4 (hqEnd_2 (equivPerm_15 K M σ)) (hqAdd_24 (InfinitePlace M))
    (addMonoidHomMemKerMem _) with ballInProof_13
  have hn : σ ^ n = 1 := by
    rw [denInProof_13, ← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  have hA : σA ^ n = 1 := by
    refine AddMonoidHom.ext fun x => ?_
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    exact (toMulIdentity_2 σ n x).trans (by rw [hn]; rfl)
  obtain ⟨ψ, hContinuousOnGt_3, hψ⟩ := fEqZero_24 σ
  set T := AddCommGroup.torsion (Additive (hqGrp_41 M)) with hSubmatrixSucc
  have hT : ∀ x ∈ T, σA x ∈ T := fun x hx => by
    exact AddMonoidHom.isOfFinAddOrder σA hx
  set isOpenBallConvexBall := hqEnd_4 σA T hT with cardInProof_130
  have : Finite T := torsionAdditive
  have hMaxIdentity : isOpenBallConvexBall ^ n = 1 := by
    refine AddMonoidHom.ext fun t => Subtype.ext ?_
    exact (powIdentity_211 σA T hT n t).trans (by rw [hA]; rfl)
  set hqEnd_13 : AddMonoid.End (hqAdd_24 (InfinitePlace M) × T) := AddMonoidHom.prodMap σS isOpenBallConvexBall with hCardIdentity_12
  set Φ : hqAdd_24 (InfinitePlace M) × T →+ Additive (hqGrp_41 M) := ψ.coprod T.subtype with cellsInProof_29
  have hΦ : ∀ p, Φ (hqEnd_13 p) = σA (Φ p) := by
    rintro ⟨f, t⟩
    show ψ (σS f) + ((isOpenBallConvexBall t : T) : Additive (hqGrp_41 M)) = σA (ψ f + (t : Additive (hqGrp_41 M)))
    rw [map_add, hContinuousOnGt_3 f]
    rfl
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨f, t⟩ h
    have h' : ψ f + (t : Additive (hqGrp_41 M)) = 0 := h
    have h1 : ψ f = -(t : Additive (hqGrp_41 M)) := eq_neg_of_add_eq_zero_left h'
    have hf : f = 0 := hψ f (by
      rw [h1]
      have ht : IsOfFinAddOrder (t : Additive (hqGrp_41 M)) := t.2
      exact ht.neg)
    subst hf
    rw [map_zero, zero_add] at h'
    exact Prod.ext rfl (Subtype.ext h')
  set H := Φ.range with idxInProof_2
  have hH : ∀ x ∈ H, σA x ∈ H := by
    rintro _ ⟨p, rfl⟩
    exact ⟨hqEnd_13 p, hΦ p⟩
  set hqEnd_10 := hqEnd_4 σA H hH with quotientAddGroup
  have : H.FiniteIndex := by
    have := rangeTorsion ψ hψ
    refine AddSubgroup.finiteIndex_of_le (H := ψ.range ⊔ T) (sup_le ?_ ?_)
    · rintro _ ⟨f, rfl⟩
      exact ⟨(f, 0), by simp [cellsInProof_29]⟩
    · intro t ht
      exact ⟨(0, ⟨t, ht⟩), by simp [cellsInProof_29]⟩
  obtain ⟨hLogHeightEqBy_16, hMvPolynomialDivisibility⟩ := iffComapAddMonoid σA n hA H hqEnd_10 (fun _ => rfl)
  let e : (hqAdd_24 (InfinitePlace M) × T) ≃+ H := AddMonoidHom.ofInjective hinj
  have he : ∀ a, e (hqEnd_13 a) = hqEnd_10 (e a) := fun a => Subtype.ext (hΦ a)
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := submoduleFieldEquiv hqEnd_13 hqEnd_10 n e he
  obtain ⟨⟨p0⟩, ⟨p1⟩⟩ := submoduleFieldEquiv_2 σS isOpenBallConvexBall hqEnd_13 (fun _ => rfl) n
  obtain ⟨⟨hT0Impl, coefficientNormInProof⟩, hLogLePow_13⟩ := oneIdentity_73 isOpenBallConvexBall n hMaxIdentity
  obtain ⟨⟨hS0, hS1⟩, hqS⟩ := infinitePlaceEqCard σ hσ
  let pairIdentity : submoduleField hqEnd_10 n ≃ submoduleField σS n × submoduleField isOpenBallConvexBall n := (e0.symm.trans p0).toEquiv
  let f1 : kerObj hqEnd_10 n ≃ kerObj σS n × kerObj isOpenBallConvexBall n := (e1.symm.trans p1).toEquiv
  have hfH : hqField hqEnd_10 n := ⟨Finite.of_equiv _ pairIdentity.symm, Finite.of_equiv _ f1.symm⟩
  refine ⟨hLogHeightEqBy_16.mp hfH, ?_⟩
  rw [← hMvPolynomialDivisibility, ← hqS]
  have c0 : Nat.card (submoduleField hqEnd_10 n) = Nat.card (submoduleField σS n) * Nat.card (submoduleField isOpenBallConvexBall n) := by
    rw [Nat.card_congr pairIdentity, Nat.card_prod]
  have c1 : Nat.card (kerObj hqEnd_10 n) = Nat.card (kerObj σS n) * Nat.card (kerObj isOpenBallConvexBall n) := by
    rw [Nat.card_congr f1, Nat.card_prod]
  have hd : (Nat.card (kerObj isOpenBallConvexBall n) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := kerObj isOpenBallConvexBall n)).ne'
  have hb : (Nat.card (submoduleField isOpenBallConvexBall n) : ℚ) = Nat.card (kerObj isOpenBallConvexBall n) := (div_eq_one_iff_eq hd).mp hLogLePow_13
  unfold hqCardSub
  rw [c0, c1]
  push_cast
  rw [hb]
  exact mul_div_mul_right _ _ hd
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/OneLeCardIdeal.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private lemma qDvdDifferentIdeal (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal)
    (hI : Q.inertia Gal(M/K) ≠ ⊥) : Q ∣ differentIdeal (𝓞 K) (𝓞 M) := by
  by_contra h
  have : Algebra.IsUnramifiedAt (𝓞 K) Q := (not_dvd_differentIdeal_iff (A := 𝓞 K)).1 h
  have he : Q.ramificationIdx (𝓞 K) = 1 := Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  apply hI
  rw [← Subgroup.card_eq_one,
    Ideal.card_inertia_eq_ramificationIdxIn (Q.under (𝓞 K)) Q,
    Ideal.ramificationIdxIn_eq_ramificationIdx (Q.under (𝓞 K)) Q Gal(M/K), he]
theorem finitePlaceIsUnramifiedIn :
    ∃ R : Finset (Ideal (𝓞 K)), ∀ p, p ∈ R ↔ p.IsMaximal ∧ IdealIsMaximalCondition K M p := by
  classical
  have hD : differentIdeal (𝓞 K) (𝓞 M) ≠ 0 := by
    rw [Ideal.zero_eq_bot]; exact differentIdeal_ne_bot
  have hfin : {p : Ideal (𝓞 K) | p.IsMaximal ∧ IdealIsMaximalCondition K M p}.Finite := by
    refine ((Ideal.finite_factors hD).image
      (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 M) => v.asIdeal.under (𝓞 K))).subset ?_
    rintro p ⟨_, Q, hQ, hQp, hI⟩
    refine ⟨⟨Q, hQ.isPrime,
      Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField M)⟩, ?_, hQp⟩
    exact qDvdDifferentIdeal Q hQ hI
  exact ⟨hfin.toFinset, fun p => by simp⟩
theorem oneLeCardIdeal (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    1 ≤ cardIdeal K M p ∧ cardIdeal K M p ≤ Module.finrank K M := by
  classical
  have hsetImpl : {Q : Ideal (𝓞 M) | Q.IsMaximal ∧ Q.under (𝓞 K) = p} = p.primesOver (𝓞 M) := by
    ext Q
    constructor
    · rintro ⟨hQ, hQp⟩
      exact ⟨hQ.isPrime, ⟨hQp.symm⟩⟩
    · rintro ⟨hQ, hl⟩
      exact ⟨Ideal.IsMaximal.of_liesOver_isMaximal Q p, hl.over.symm⟩
  have hnum : cardIdeal K M p = (p.primesOver (𝓞 M)).ncard := by
    rw [cardIdeal, ← hsetImpl, ← Nat.card_coe_set_eq]
    rfl
  rw [hnum]
  refine ⟨IsDedekindDomain.one_le_primesOver_ncard p (𝓞 M), ?_⟩
  obtain ⟨P, hSubringGtMvPolynomial, hPl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) p
  have H := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := Gal(M/K)) p P
  rw [IsGalois.card_aut_eq_finrank] at H
  rw [← H, mul_assoc]
  refine Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h0 => ?_)
  rw [mul_assoc, h0, mul_zero] at H
  exact Module.finrank_pos.ne' H.symm
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/FinrankIdentity.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField NumberField.InfinitePlace HQEnd IsDedekindDomain
open scoped Pointwise
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private lemma qNeBot (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) : Q ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField M)
private noncomputable def htsImpl (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) : HeightOneSpectrum (𝓞 M) :=
  ⟨Q, hQ.isPrime, qNeBot Q hQ⟩
private lemma valuationOfNeZeroEqOne_2 (v : HeightOneSpectrum (𝓞 M)) (x : Mˣ)
    (hx : x ∈ hqGrp_20 M v.asIdeal 0) : v.valuationOfNeZero x = 1 := by
  have := v.isPrime
  rw [powIff] at hx
  obtain ⟨a, b, ha, hb, he, -⟩ := hx
  rw [← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq, WithZero.coe_one]
  have h1 : v.valuation M (algebraMap (𝓞 M) M a) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem _).2 ha
  have h2 : v.valuation M (algebraMap (𝓞 M) M b) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem _).2 hb
  have h3 := congrArg (v.valuation M) he
  rw [map_mul] at h3
  change _ * v.valuation M (algebraMap (𝓞 M) M b) = v.valuation M (algebraMap (𝓞 M) M a) at h3
  rw [h1, h2, mul_one] at h3
  exact h3
private lemma xMembership_46 (x : Mˣ)
    (h : ∀ v : HeightOneSpectrum (𝓞 M), v.valuationOfNeZero x = 1) : x ∈ hqGrp_41 M := by
  have hvImpl : ∀ v : HeightOneSpectrum (𝓞 M), v.valuation M (x : M) = 1 := fun v => by
    rw [← HeightOneSpectrum.valuationOfNeZero_eq, h v, WithZero.coe_one]
  have hv' : ∀ v : HeightOneSpectrum (𝓞 M), v.valuation M ((x⁻¹ : Mˣ) : M) = 1 := fun v => by
    rw [← HeightOneSpectrum.valuationOfNeZero_eq, map_inv, h v, inv_one, WithZero.coe_one]
  obtain ⟨a, ha⟩ :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one M (x : M) fun v => (hvImpl v).le
  obtain ⟨b, hb⟩ :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one M ((x⁻¹ : Mˣ) : M) fun v => (hv' v).le
  have hab : a * b = 1 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 M) M
    rw [map_mul, ha, hb, map_one, Units.mul_inv]
  refine ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ?_⟩
  ext
  exact ha
private lemma valuationOfNeZeroEqOne (v : HeightOneSpectrum (𝓞 M)) (x : Mˣ) (hx : x ∈ hqGrp_41 M) :
    v.valuationOfNeZero x = 1 := by
  obtain ⟨u, rfl⟩ := hx
  exact HeightOneSpectrum.valuation_of_unit_eq v u
omit [NumberField K] [IsGalois K M] in
private lemma intValuationIdentity_3 (σ : Gal(M/K)) (v w : HeightOneSpectrum (𝓞 M))
    (hw : w.asIdeal = σ • v.asIdeal) (r : 𝓞 M) :
    w.intValuation (σ • r) = v.intValuation r := by
  by_cases hr : r = 0
  · subst hr; simp
  have hr' : σ • r ≠ 0 := (smul_eq_zero_iff_eq σ).not.mpr hr
  have key : ∀ n : ℕ, w.intValuation (σ • r) ≤ WithZero.exp (-(n : ℤ)) ↔
      v.intValuation r ≤ WithZero.exp (-(n : ℤ)) := by
    intro n
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem, HeightOneSpectrum.intValuation_le_pow_iff_mem,
      hw, ← smul_pow', Ideal.smul_mem_pointwise_smul_iff]
  rw [w.intValuation_eq_exp_neg_multiplicity hr', v.intValuation_eq_exp_neg_multiplicity hr] at key ⊢
  have h1 := (key (multiplicity v.asIdeal (Ideal.span {r}))).2 le_rfl
  have h2 := (key (multiplicity w.asIdeal (Ideal.span {σ • r}))).1 le_rfl
  rw [WithZero.exp_le_exp] at h1 h2
  rw [le_antisymm h1 h2]
omit [NumberField K] [IsGalois K M] in
private lemma algebraMapIdentity_12 (σ : Gal(M/K)) (v w : HeightOneSpectrum (𝓞 M))
    (hw : w.asIdeal = σ • v.asIdeal) (x : Mˣ) :
    w.valuationOfNeZero (unitsInProof K M σ x) = v.valuationOfNeZero x := by
  rw [← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq,
    HeightOneSpectrum.valuationOfNeZero_eq]
  obtain ⟨a, b, -, he⟩ := IsFractionRing.div_surjective (𝓞 M) (x : M)
  have hσ : ((unitsInProof K M σ x : Mˣ) : M) =
      algebraMap (𝓞 M) M (σ • a) / algebraMap (𝓞 M) M (σ • b) := by
    change σ (x : M) = _
    rw [← he, map_div₀]
    rfl
  rw [hσ, ← he, map_div₀, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, intValuationIdentity_3 σ v w hw a, intValuationIdentity_3 σ v w hw b]
private lemma finiteIndexInProof_12 {X : Type*} [Fintype X] [DecidableEq X]
    (R : AddSubgroup (X → ℤ)) (c : X → ℤ) (hc : ∀ x, c x ≠ 0)
    (hR : ∀ x, (Pi.single x (c x) : X → ℤ) ∈ R) : R.FiniteIndex := by
  set N : ℤ := ∏ x, c x with hN
  have inlInr : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => hc x
  have hmem : ∀ f : X → ℤ, (fun x => N * f x) ∈ R := by
    intro f
    have he : (fun x => N * f x) = ∑ x, (Pi.single x (N * f x) : X → ℤ) := by
      ext y
      simp [Finset.sum_apply, Pi.single_apply]
    rw [he]
    refine AddSubgroup.sum_mem _ fun x _ => ?_
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem c (Finset.mem_univ x)
    have hs : (Pi.single x (N * f x) : X → ℤ) = (k * f x) • (Pi.single x (c x) : X → ℤ) := by
      rw [hN, hk]
      ext y
      by_cases hy : y = x
      · subst hy; simp; ring
      · simp [Pi.single_apply, hy]
    rw [hs]
    exact AddSubgroup.zsmul_mem _ (hR x) _
  have hsurj : Function.Surjective
      (fun g : X → Fin N.natAbs => (QuotientAddGroup.mk (fun x => ((g x : ℕ) : ℤ)) :
        (X → ℤ) ⧸ R)) := by
    intro q
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine ⟨fun x => ⟨(f x % N).toNat, ?_⟩, ?_⟩
    · have h1 := Int.emod_nonneg (f x) inlInr
      have h2 := Int.emod_lt (f x) inlInr
      omega
    · rw [QuotientAddGroup.eq]
      have he : -(fun x => (((f x % N).toNat : ℕ) : ℤ)) + f = fun x => N * (f x / N) := by
        ext x
        have h1 := Int.emod_nonneg (f x) inlInr
        have h2 := Int.emod_def (f x) N
        simp only [Pi.add_apply, Pi.neg_apply, Int.toNat_of_nonneg h1]
        linarith
      rw [he]
      exact hmem _
  have : Finite ((X → ℤ) ⧸ R) := Finite.of_surjective _ hsurj
  exact AddSubgroup.finiteIndex_of_finite_quotient
private lemma iffOfEquivToEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (σA : AddMonoid.End A) (hqEnd_9 : AddMonoid.End B) (n : ℕ) (e : A ≃+ B)
    (he : ∀ a, e (σA a) = hqEnd_9 (e a)) :
    (hqField σA n ↔ hqField hqEnd_9 n) ∧ hqCardSub σA n = hqCardSub hqEnd_9 n := by
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := submoduleFieldEquiv σA hqEnd_9 n e he
  refine ⟨⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩, ?_⟩
  · have := h.1; exact Finite.of_equiv _ e0.toEquiv
  · have := h.2; exact Finite.of_equiv _ e1.toEquiv
  · have := h.1; exact Finite.of_equiv _ e0.toEquiv.symm
  · have := h.2; exact Finite.of_equiv _ e1.toEquiv.symm
  · unfold hqCardSub
    rw [Nat.card_congr e0.toEquiv, Nat.card_congr e1.toEquiv]
private lemma appIdentity_2 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) :
    ∃ a : 𝓞 M, a ≠ 0 ∧ a ∈ Q ∧ ∀ Q' : Ideal (𝓞 M), Q'.IsPrime → Q' ≠ Q → a ∉ Q' := by
  have hAevalGtElim : Q ∈ nonZeroDivisors (Ideal (𝓞 M)) := mem_nonZeroDivisors_of_ne_zero (qNeBot Q hQ)
  obtain ⟨k, hk, hpowImpl⟩ := (isOfFinOrder_of_finite (ClassGroup.mk0 ⟨Q, hAevalGtElim⟩)).exists_pow_eq_one
  have realInProof_53 : Q ^ k ≠ ⊥ := pow_ne_zero k (qNeBot Q hQ)
  have hNonZeroDivisorsEqMemNonZero : Q ^ k ∈ nonZeroDivisors (Ideal (𝓞 M)) := mem_nonZeroDivisors_of_ne_zero realInProof_53
  have hJImpl : (⟨Q ^ k, hNonZeroDivisorsEqMemNonZero⟩ : nonZeroDivisors (Ideal (𝓞 M))) = ⟨Q, hAevalGtElim⟩ ^ k :=
    Subtype.ext (by simp)
  have hmkImpl : ClassGroup.mk0 (⟨Q ^ k, hNonZeroDivisorsEqMemNonZero⟩ : nonZeroDivisors (Ideal (𝓞 M))) = 1 := by
    rw [hJImpl, map_pow, hpowImpl]
  obtain ⟨a, ha⟩ := ((ClassGroup.mk0_eq_one_iff hNonZeroDivisorsEqMemNonZero).1 hmkImpl).principal
  have ha' : Q ^ k = Ideal.span {a} := ha
  refine ⟨a, ?_, ?_, ?_⟩
  · rintro rfl
    apply realInProof_53
    rw [ha', Ideal.span_singleton_eq_bot]
  · have : a ∈ Q ^ k := by rw [ha']; exact Ideal.mem_span_singleton_self a
    exact Ideal.pow_le_self hk.ne' this
  · intro Q' hQ' hNeInProof hmem
    have hle : Q ^ k ≤ Q' := by rw [ha', Ideal.span_le, Set.singleton_subset_iff]; exact hmem
    exact hNeInProof (hQ.eq_of_le hQ'.ne_top (hQ'.le_of_pow_le hle)).symm
private abbrev IdealIsMaximalCarrier (K M : Type) [Field K] [Field M] [NumberField M] [Algebra K M]
    (S : Finset (Ideal (𝓞 K))) : Type :=
  {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) ∈ S}
omit [NumberField K] [NumberField M] [IsGalois K M] in
private lemma isMaximalInProof_3 (σ : Gal(M/K)) (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) :
    (σ • Q).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_surjective _ (RingEquiv.surjective _)
private lemma underIdentity (σ : Gal(M/K)) (Q : Ideal (𝓞 M)) :
    (σ • Q).under (𝓞 K) = Q.under (𝓞 K) := by
  ext r
  rw [Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap,
    Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_algebraMap]
omit [NumberField K] [IsGalois K M] in
private lemma idealIsMaximal_3 (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    Finite (IdealIsMaximalCarrier K M S) := by
  have hsub : {Q : Ideal (𝓞 M) | Q.IsMaximal ∧ Q.under (𝓞 K) ∈ S} ⊆
      ⋃ p ∈ (S : Set (Ideal (𝓞 K))), p.primesOver (𝓞 M) := by
    rintro Q ⟨hQ, hAddLeS⟩
    exact Set.mem_biUnion (x := Q.under (𝓞 K)) hAddLeS ⟨hQ.isPrime, ⟨rfl⟩⟩
  have hfin : (⋃ p ∈ (S : Set (Ideal (𝓞 K))), p.primesOver (𝓞 M)).Finite :=
    S.finite_toSet.biUnion fun p hp => by
      have := hS p hp
      exact IsDedekindDomain.primesOver_finite p (𝓞 M)
  exact (hfin.subset hsub).to_subtype
private lemma finrankDivisibility (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    cardIdeal K M p ∣ Module.finrank K M := by
  have hsetImpl : {Q : Ideal (𝓞 M) | Q.IsMaximal ∧ Q.under (𝓞 K) = p} = p.primesOver (𝓞 M) := by
    ext Q
    constructor
    · rintro ⟨hQ, hQp⟩
      exact ⟨hQ.isPrime, ⟨hQp.symm⟩⟩
    · rintro ⟨hQ, hl⟩
      exact ⟨Ideal.IsMaximal.of_liesOver_isMaximal Q p, hl.over.symm⟩
  have hnum : cardIdeal K M p = (p.primesOver (𝓞 M)).ncard := by
    rw [cardIdeal, ← hsetImpl, ← Nat.card_coe_set_eq]
    rfl
  rw [hnum, ← IsGalois.card_aut_eq_finrank,
    ← Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p (𝓞 M) Gal(M/K)]
  exact Dvd.intro _ rfl
private noncomputable def equivPerm_52 (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K)) :
    Equiv.Perm (IdealIsMaximalCarrier K M S) where
  toFun Q := ⟨σ⁻¹ • Q.1, isMaximalInProof_3 σ⁻¹ Q.1 Q.2.1, by rw [underIdentity]; exact Q.2.2⟩
  invFun Q := ⟨σ • Q.1, isMaximalInProof_3 σ Q.1 Q.2.1, by rw [underIdentity]; exact Q.2.2⟩
  left_inv Q := Subtype.ext (smul_inv_smul σ Q.1)
  right_inv Q := Subtype.ext (inv_smul_smul σ Q.1)
private lemma equivPermEqPow_12 (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K)) (i : ℕ) (Q : IdealIsMaximalCarrier K M S) :
    ((equivPerm_52 S σ ^ i) Q).1 = (σ⁻¹ ^ i) • Q.1 := by
  induction i generalizing Q with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ, mul_smul]
    rfl
theorem finrankIdentity_53 (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (S : Finset (Ideal (𝓞 K)))
    (hS : ∀ p ∈ S, p.IsMaximal) :
    hqField (A := Additive (hqGrp_45 K M S ⧸ (hqGrp_41 M).subgroupOf (hqGrp_45 K M S))) (hqEnd_7 (unitsInProof K M σ) (hqGrp_45 K M S) (hqGrp_41 M) (subgroupMemIInfMem S σ)
        (unitsGalRestrictMem σ)) (Module.finrank K M) ∧
      hqCardSub (A := Additive (hqGrp_45 K M S ⧸ (hqGrp_41 M).subgroupOf (hqGrp_45 K M S))) (hqEnd_7 (unitsInProof K M σ) (hqGrp_45 K M S) (hqGrp_41 M) (subgroupMemIInfMem S σ)
        (unitsGalRestrictMem σ)) (Module.finrank K M) =
        ((∏ p ∈ S, Module.finrank K M / cardIdeal K M p : ℕ) : ℚ) := by
  classical
  have hn : 0 < Module.finrank K M := Module.finrank_pos
  have : Finite (IdealIsMaximalCarrier K M S) := idealIsMaximal_3 S hS
  have : Fintype (IdealIsMaximalCarrier K M S) := Fintype.ofFinite _
  have hkerImpl : ∀ Q : IdealIsMaximalCarrier K M S, (hqGrp_41 M).subgroupOf (hqGrp_45 K M S) ≤
      ((htsImpl Q.1 Q.2.1).valuationOfNeZero.comp (hqGrp_45 K M S).subtype).ker := by
    intro Q x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
    exact valuationOfNeZeroEqOne _ _ (Subgroup.mem_subgroupOf.1 hx)
  let L : IdealIsMaximalCarrier K M S → (hqGrp_45 K M S ⧸ (hqGrp_41 M).subgroupOf (hqGrp_45 K M S) →*
      Multiplicative ℤ) := fun Q => QuotientGroup.lift _ _ (hkerImpl Q)
  let F : Additive (hqGrp_45 K M S ⧸ (hqGrp_41 M).subgroupOf (hqGrp_45 K M S)) →+
      (IdealIsMaximalCarrier K M S → ℤ) :=
    { toFun := fun q Q => Multiplicative.toAdd (L Q (Additive.toMul q))
      map_zero' := by funext Q; simp
      map_add' := by intro a b; funext Q; simp [toMul_add] }
  have hInjOnGtElimInr : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (Additive.toMul q)
    have hq' : q = Additive.ofMul (QuotientGroup.mk y) := by rw [hy]; rfl
    subst hq'
    rw [← ofMul_one]
    congr 1
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    apply xMembership_46
    intro v
    by_cases hvSImpl : v.asIdeal.under (𝓞 K) ∈ S
    · have h0 := congrFun hq ⟨v.asIdeal, v.isMaximal, hvSImpl⟩
      exact toAdd_eq_zero.1 h0
    · have hy2 := y.2
      simp only [hqGrp_45, Subgroup.mem_iInf] at hy2
      exact valuationOfNeZeroEqOne_2 v _ (hy2 v.asIdeal ⟨v.isMaximal, hvSImpl⟩)
  have hequiv : ∀ q, F (hqEnd_7 (unitsInProof K M σ) (hqGrp_45 K M S) (hqGrp_41 M)
      (subgroupMemIInfMem S σ) (unitsGalRestrictMem σ) q) = hqEnd_2 (equivPerm_52 S σ) (F q) := by
    intro q
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (Additive.toMul q)
    have hq' : q = Additive.ofMul (QuotientGroup.mk y) := by rw [hy]; rfl
    subst hq'
    funext Q
    exact congrArg Multiplicative.toAdd (algebraMapIdentity_12 σ (htsImpl (σ⁻¹ • Q.1) (isMaximalInProof_3 σ⁻¹ Q.1 Q.2.1))
      (htsImpl Q.1 Q.2.1) (smul_inv_smul σ Q.1).symm (y : Mˣ))
  let rangeF := AddMonoidHom.range (G := Additive (hqGrp_45 K M S ⧸ (hqGrp_41 M).subgroupOf (hqGrp_45 K M S))) (N := IdealIsMaximalCarrier K M S → ℤ) F
  have hR : ∀ f ∈ rangeF, hqEnd_2 (equivPerm_52 S σ) f ∈ rangeF := by
    rintro _ ⟨q, rfl⟩
    exact ⟨_, hequiv q⟩
  let e := AddMonoidHom.ofInjective (G := Additive (hqGrp_45 K M S ⧸ (hqGrp_41 M).subgroupOf (hqGrp_45 K M S))) (N := IdealIsMaximalCarrier K M S → ℤ) (f := F) hInjOnGtElimInr
  have he : ∀ a, e (hqEnd_7 (unitsInProof K M σ) (hqGrp_45 K M S) (hqGrp_41 M)
      (subgroupMemIInfMem S σ) (unitsGalRestrictMem σ) a) =
        hqEnd_4 (hqEnd_2 (equivPerm_52 S σ)) rangeF hR (e a) := fun a =>
    Subtype.ext (hequiv a)
  have hfi : rangeF.FiniteIndex := by
    choose a ha0 fixInProof_2 appIdentity_66 using fun Q : IdealIsMaximalCarrier K M S => appIdentity_2 Q.1 Q.2.1
    have hNeInProof : ∀ Q, algebraMap (𝓞 M) M (a Q) ≠ 0 := fun Q =>
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 M) M)).2 (ha0 Q)
    let u : IdealIsMaximalCarrier K M S → Mˣ := fun Q => Units.mk0 _ (hNeInProof Q)
    have hValuationBound : ∀ (Q : IdealIsMaximalCarrier K M S) (v : HeightOneSpectrum (𝓞 M)), v.asIdeal ≠ Q.1 →
        v.valuationOfNeZero (u Q) = 1 := by
      intro Q v hvImpl
      rw [← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq, Units.val_mk0,
        WithZero.coe_one]
      exact (HeightOneSpectrum.valuation_eq_one_iff_notMem _).2 (appIdentity_66 Q v.asIdeal v.isPrime hvImpl)
    have hval2 : ∀ Q : IdealIsMaximalCarrier K M S, (htsImpl Q.1 Q.2.1).valuationOfNeZero (u Q) ≠ 1 := by
      intro Q h
      have h' := congrArg (fun t : Multiplicative ℤ => (t : WithZero (Multiplicative ℤ))) h
      simp only [HeightOneSpectrum.valuationOfNeZero_eq, Units.val_mk0, WithZero.coe_one, u] at h'
      have hlt : (htsImpl Q.1 Q.2.1).valuation M (algebraMap (𝓞 M) M (a Q)) < 1 :=
        (HeightOneSpectrum.valuation_lt_one_iff_mem _ _).2 (fixInProof_2 Q)
      rw [h'] at hlt
      exact lt_irrefl _ hlt
    have humem : ∀ Q, u Q ∈ hqGrp_45 K M S := by
      intro Q
      simp only [hqGrp_45, Subgroup.mem_iInf]
      rintro Q' ⟨hMvPolynomialIdentity_31, hByIdentity_134⟩
      have hne' : Q' ≠ Q.1 := fun h => hByIdentity_134 (h ▸ Q.2.2)
      exact Subgroup.subset_closure ⟨a Q, 1, appIdentity_66 Q Q' hMvPolynomialIdentity_31.isPrime hne',
        (Ideal.ne_top_iff_one _).1 hMvPolynomialIdentity_31.ne_top, by simp [u], by simp⟩
    let c : IdealIsMaximalCarrier K M S → ℤ := fun Q =>
      Multiplicative.toAdd ((htsImpl Q.1 Q.2.1).valuationOfNeZero (u Q))
    refine finiteIndexInProof_12 rangeF c (fun Q h => hval2 Q (toAdd_eq_zero.1 h)) fun Q => ?_
    refine ⟨Additive.ofMul (QuotientGroup.mk ⟨u Q, humem Q⟩), ?_⟩
    funext Q'
    by_cases h : Q' = Q
    · subst h
      rw [Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne h]
      exact toAdd_eq_zero.2 (hValuationBound Q (htsImpl Q'.1 Q'.2.1) fun e => h (Subtype.ext e))
  let c' : IdealIsMaximalCarrier K M S → S := fun Q => ⟨Q.1.under (𝓞 K), Q.2.2⟩
  have hc' : ∀ Q, c' (equivPerm_52 S σ Q) = c' Q := fun Q => Subtype.ext (underIdentity σ⁻¹ Q.1)
  have hRingHomIdentity_6 : equivPerm_52 S σ ^ Module.finrank K M = 1 := by
    have hOrderOfIdentity : σ ^ Module.finrank K M = 1 := by
      rw [← IsGalois.card_aut_eq_finrank]
      exact pow_card_eq_one'
    ext Q
    rw [equivPermEqPow_12, inv_pow, hOrderOfIdentity, inv_one, one_smul]
    rfl
  have hsurj : Function.Surjective c' := by
    intro p
    have := hS p.1 p.2
    obtain ⟨P, hSubringGtMvPolynomial, hPl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) p.1
    exact ⟨⟨P, hSubringGtMvPolynomial, by rw [← hPl.over]; exact p.2⟩, Subtype.ext hPl.over.symm⟩
  have htrans : ∀ Q Q', c' Q = c' Q' → ∃ i : ℕ, (equivPerm_52 S σ ^ i) Q = Q' := by
    intro Q Q' hQQ'
    have hu : Q.1.under (𝓞 K) = Q'.1.under (𝓞 K) := congrArg Subtype.val hQQ'
    have := Q.2.1.isPrime
    have := Q'.2.1.isPrime
    have : Q.1.LiesOver (Q.1.under (𝓞 K)) := ⟨rfl⟩
    have : Q'.1.LiesOver (Q.1.under (𝓞 K)) := ⟨hu⟩
    obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Q.1.under (𝓞 K)) Q.1 Q'.1 Gal(M/K)
    have hSubgroupIdentity : τ ∈ Subgroup.zpowers σ⁻¹ := by rw [Subgroup.zpowers_inv]; exact hσ τ
    obtain ⟨i, hi⟩ := (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 hSubgroupIdentity)
    exact ⟨i, Subtype.ext (by rw [equivPermEqPow_12, hi, hτ])⟩
  have hSLeUniv : ∀ p : S, Nat.card {Q : IdealIsMaximalCarrier K M S // c' Q = p} = cardIdeal K M p.1 := by
    intro p
    rw [cardIdeal]
    exact Nat.card_congr
      { toFun := fun Q => ⟨Q.1.1, Q.1.2.1, congrArg Subtype.val Q.2⟩
        invFun := fun Q => ⟨⟨Q.1, Q.2.1, by rw [Q.2.2]; exact p.2⟩, Subtype.ext Q.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  obtain ⟨hEquivPermFinrank, hFiniteDimensionalIdentity_7, hKaehlerDifferential⟩ := powEqCard_4 (equivPerm_52 S σ) (Module.finrank K M) hn hRingHomIdentity_6 c' hc'
    hsurj htrans
  have hEquivPermIdentity_10 := iffComapAddMonoid (hqEnd_2 (equivPerm_52 S σ)) (Module.finrank K M) hEquivPermFinrank rangeF
    (hqEnd_4 (hqEnd_2 (equivPerm_52 S σ)) rangeF hR) (fun _ => rfl)
  have hcong := iffOfEquivToEquiv
    (A := Additive (hqGrp_45 K M S ⧸ (hqGrp_41 M).subgroupOf (hqGrp_45 K M S))) (B := ↥rangeF)
    (hqEnd_7 (unitsInProof K M σ) (hqGrp_45 K M S) (hqGrp_41 M)
      (subgroupMemIInfMem S σ) (unitsGalRestrictMem σ))
    (hqEnd_4 (hqEnd_2 (equivPerm_52 S σ)) rangeF hR) (Module.finrank K M) e he
  refine ⟨hcong.1.2 (hEquivPermIdentity_10.1.2 hFiniteDimensionalIdentity_7), ?_⟩
  rw [hcong.2, hEquivPermIdentity_10.2, hKaehlerDifferential, Nat.cast_prod, ← Finset.prod_coe_sort S]
  refine Finset.prod_congr rfl fun p _ => ?_
  have hp := hS p.1 p.2
  rw [hSLeUniv p, Nat.cast_div (finrankDivisibility p.1 hp)]
  exact_mod_cast (Nat.pos_of_ne_zero (by have := (oneLeCardIdeal (M := M) p.1 hp).1; omega)).ne'
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/FinrankIdentity2.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField NumberField.InfinitePlace HQEnd
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private theorem exactMiddle {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (σA : AddMonoid.End A) (hqEnd_9 : AddMonoid.End B) (hqEnd_11 : AddMonoid.End C)
    (n : ℕ) (f : A →+ B) (g : B →+ C) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (hfσ : ∀ a, f (σA a) = hqEnd_9 (f a))
    (finiteIndexInProof_21 : ∀ b, g (hqEnd_9 b) = hqEnd_11 (g b)) (hB : hqEnd_9 ^ n = 1)
    (u v : ℚ) (ha : hqField σA n ∧ hqCardSub σA n = u / n)
    (hc : hqField hqEnd_11 n ∧ hqCardSub hqEnd_11 n = v) :
    hqField hqEnd_9 n ∧ hqCardSub hqEnd_9 n = v * u / n := by
  have hA : σA ^ n = 1 := by
    refine AddMonoidHom.ext fun a => hf ?_
    change f ((⇑σA)^[n] a) = f a
    rw [(Function.Semiconj.iterate_right (f := f) hfσ (n)) a]
    change (hqEnd_9 ^ n) (f a) = f a
    rw [hB]
    rfl
  have hC : hqEnd_11 ^ n = 1 := by
    refine AddMonoidHom.ext fun c => ?_
    obtain ⟨b, rfl⟩ := hg c
    change (⇑hqEnd_11)^[n] (g b) = g b
    rw [← (Function.Semiconj.iterate_right (f := g) finiteIndexInProof_21 (n)) b]
    change g ((hqEnd_9 ^ n) b) = g b
    rw [hB]
    rfl
  obtain ⟨h, he⟩ := (mulIdentity_185 σA hqEnd_9 hqEnd_11 n f g hf hg hfg hfσ
    finiteIndexInProof_21 hA hB hC).1 ha.1 hc.1
  exact ⟨h, he.trans (by rw [ha.2, hc.2]; ring)⟩

private theorem nestedExact {G : Type*} [CommGroup G]
    (N H : Subgroup G) (hle : N ≤ H) :
    Function.Exact (MonoidHom.toAdditive (Subgroup.inclusion hle))
      (MonoidHom.toAdditive (QuotientGroup.mk' (N.subgroupOf H))) := by
  intro y
  change QuotientGroup.mk' (N.subgroupOf H) (Additive.toMul y) = 1 ↔ _
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  constructor
  · intro h
    exact ⟨Additive.ofMul ⟨_, h⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    exact (Additive.toMul a).2

private theorem ratioOnSubgroup {G : Type*} [CommGroup G]
    (φ : G →* G) (N H : Subgroup G) (hle : N ≤ H)
    (hN : ∀ x ∈ N, φ x ∈ N) (hH : ∀ x ∈ H, φ x ∈ H)
    (n : ℕ) (u v : ℚ) (hB : hqEnd_3 φ H hH ^ n = 1)
    (ha : hqField (hqEnd_3 φ N hN) n ∧ hqCardSub (hqEnd_3 φ N hN) n = u / n)
    (hc : hqField (A := Additive (H ⧸ N.subgroupOf H)) (hqEnd_7 φ H N hH hN) n ∧
      hqCardSub (A := Additive (H ⧸ N.subgroupOf H)) (hqEnd_7 φ H N hH hN) n = v) :
    hqField (hqEnd_3 φ H hH) n ∧ hqCardSub (hqEnd_3 φ H hH) n = v * u / n := by
  let f : Additive N →+ Additive H := MonoidHom.toAdditive (Subgroup.inclusion hle)
  let g : Additive H →+ Additive (H ⧸ N.subgroupOf H) :=
    MonoidHom.toAdditive (QuotientGroup.mk' (N.subgroupOf H))
  have hf : Function.Injective f := fun a b h => Subgroup.inclusion_injective hle h
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨b, hb⟩ := QuotientGroup.mk'_surjective (N.subgroupOf H) (Additive.toMul y)
    exact ⟨Additive.ofMul b, hb⟩
  exact exactMiddle (A := Additive N) (B := Additive H) (C := Additive (H ⧸ N.subgroupOf H))
    (hqEnd_3 φ N hN) (hqEnd_3 φ H hH) (hqEnd_7 φ H N hH hN)
    n f g hf hg (nestedExact N H hle) (fun _ => rfl) (fun _ => rfl) hB u v ha hc

private theorem unitsRestrictedPower (σ : Gal(M/K)) (H : Subgroup Mˣ)
    (hH : ∀ x ∈ H, unitsInProof K M σ x ∈ H) :
    hqEnd_3 (unitsInProof K M σ) H hH ^ Module.finrank K M = 1 := by
  classical
  have hOrderOfIdentity : σ ^ Module.finrank K M = 1 := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  let hqEnd_9 := hqEnd_3 (unitsInProof K M σ) H hH
  have hiterImpl : ∀ (k : ℕ) (b : Additive (H)),
      ((Additive.toMul ((⇑hqEnd_9)^[k] b) : H) : Mˣ) =
        unitsInProof K M (σ ^ k) (Additive.toMul b : H) := by
    intro k b
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      change unitsInProof K M σ ((Additive.toMul ((⇑hqEnd_9)^[k] b) : H) : Mˣ) = _
      rw [ih]
      rfl
  have hB : hqEnd_9 ^ Module.finrank K M = 1 := by
    refine AddMonoidHom.ext fun b => ?_
    change (⇑hqEnd_9)^[Module.finrank K M] b = b
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [hiterImpl, hOrderOfIdentity]
    rfl
  exact hB

set_option maxHeartbeats 800000 in
theorem finrankIdentity_42 (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    hqField (hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S) (subgroupMemIInfMem S σ)) (Module.finrank K M) ∧
      hqCardSub (hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S) (subgroupMemIInfMem S σ)) (Module.finrank K M) =
        ((∏ p ∈ S, Module.finrank K M / cardIdeal K M p : ℕ) : ℚ) * 2 ^ (infinitePlaceIsReal_2 K M).card /
          Module.finrank K M := by
  exact ratioOnSubgroup (G := Mˣ) (unitsInProof K M σ) (hqGrp_41 M) (hqGrp_45 K M S)
    (subgroupMemIInfLe S) (unitsGalRestrictMem σ) (subgroupMemIInfMem S σ)
    (Module.finrank K M) (2 ^ (infinitePlaceIsReal_2 K M).card)
    ((∏ p ∈ S, Module.finrank K M / cardIdeal K M p : ℕ) : ℚ)
    (unitsRestrictedPower σ (hqGrp_45 K M S) (subgroupMemIInfMem S σ))
    (finrankEqCard_7 σ hσ) (finrankIdentity_53 σ hσ S hS)
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/KummerIndexBounds/SubgroupIffFractionalIdeal.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField IsDedekindDomain
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private lemma hqFracId_11 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) =
      FractionalIdeal.count F v ((Ideal.span {x} : Ideal (𝓞 F)) :
        FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
  rw [FractionalIdeal.coeIdeal_span_singleton]
private lemma fractionalIdealNonneg {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) :
    0 ≤ FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) := by
  rw [hqFracId_11]
  exact FractionalIdeal.count_coe_nonneg F v _
private lemma asIdealIffFractionalIdeal {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) (x : 𝓞 F) (hx : x ≠ 0) :
    x ∈ v.asIdeal ^ k ↔
      (k : ℤ) ≤ FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) := by
  classical
  have hspanImpl : (Ideal.span {x} : Ideal (𝓞 F)) ≠ 0 := by simp [hx]
  rw [hqFracId_11, FractionalIdeal.count_coe F v hspanImpl, Nat.cast_le,
    ← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hspanImpl) v.associates_irreducible,
    ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd, Ideal.dvd_span_singleton]
private lemma hqFracId_10 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (b c : F) (hb : b ≠ 0) (hc : c ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (b * c)) =
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) b) +
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) c) := by
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.count_mul F v (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])
      (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])]
private lemma fractionalIdealIffAsIdeal {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) (hx : x ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) = 0 ↔
      x ∉ v.asIdeal := by
  have h1 := asIdealIffFractionalIdeal v 1 x hx
  rw [pow_one] at h1
  have h0 := fractionalIdealNonneg v x
  rw [h1]
  push_cast
  omega
theorem subgroupIffFractionalIdeal {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (a : Fˣ) :
    a ∈ hqGrp_20 F v.asIdeal 0 ↔
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a : F)) = 0 := by
  classical
  have hNeInProof : ∀ x : 𝓞 F, x ∉ v.asIdeal → x ≠ 0 := fun x hx h => hx (h ▸ v.asIdeal.zero_mem)
  have hAddDistinct_9 : ∀ x : 𝓞 F, x ≠ 0 → (x : F) ≠ 0 := fun x hx h =>
    hx (FaithfulSMul.algebraMap_injective (𝓞 F) F (by simpa using h))
  constructor
  · intro h
    change a ∈ Subgroup.closure _ at h
    induction h using Subgroup.closure_induction with
    | mem b hb =>
      obtain ⟨x, y, hx, hy, hxy, -⟩ := hb
      have h1 := hqFracId_10 v (b : F) (y : F) b.ne_zero (hAddDistinct_9 y (hNeInProof y hy))
      rw [hxy, (fractionalIdealIffAsIdeal v x (hNeInProof x hx)).mpr hx,
        (fractionalIdealIffAsIdeal v y (hNeInProof y hy)).mpr hy] at h1
      omega
    | one => simp [FractionalIdeal.spanSingleton_one, FractionalIdeal.count_one]
    | mul b c _ _ hb hc =>
      rw [Units.val_mul, hqFracId_10 v _ _ b.ne_zero c.ne_zero, hb, hc, add_zero]
    | inv b _ hb =>
      rw [Units.val_inv_eq_inv_val, ← FractionalIdeal.spanSingleton_inv, FractionalIdeal.count_inv,
        hb, neg_zero]
  · intro h
    obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := 𝓞 F) (a : F)
    have hd0Impl : d ≠ 0 := nonZeroDivisors.ne_zero hd
    have hHcoordEachIdentity : (d : F) ≠ 0 := hAddDistinct_9 d hd0Impl
    have hna : (n : F) = (a : F) * (d : F) := by
      rw [← hnd]
      field_simp
    have hn0Impl : n ≠ 0 := by
      rintro rfl
      have : (a : F) * (d : F) = 0 := by rw [← hna]; simp
      exact mul_ne_zero a.ne_zero hHcoordEachIdentity this
    obtain ⟨e, he⟩ : ∃ e : ℕ, FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (d : F)) = e :=
      ⟨_, (Int.toNat_of_nonneg (fractionalIdealNonneg v d)).symm⟩
    have hcnImpl : FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (n : F)) = e := by
      rw [hna, hqFracId_10 v _ _ a.ne_zero hHcoordEachIdentity, h, he, zero_add]
    have hdP : d ∈ v.asIdeal ^ e := (asIdealIffFractionalIdeal v e d hd0Impl).mpr he.ge
    have hNatDegreeIdentity_27 : d ∉ v.asIdeal ^ (e + 1) := by
      intro h'
      have := (asIdealIffFractionalIdeal v (e + 1) d hd0Impl).mp h'
      rw [he] at this
      push_cast at this
      omega
    have hnPImpl : n ∈ v.asIdeal ^ e := (asIdealIffFractionalIdeal v e n hn0Impl).mpr hcnImpl.ge
    obtain ⟨J, hJImpl⟩ := Ideal.dvd_span_singleton.mpr hdP
    have hJP : ¬ J ≤ v.asIdeal := by
      intro hle
      apply hNatDegreeIdentity_27
      rw [← Ideal.dvd_span_singleton, hJImpl, pow_succ]
      exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr hle)
    obtain ⟨y, hyJImpl, hyP⟩ := SetLike.not_le_iff_exists.mp hJP
    have hny : n * y ∈ Ideal.span {d} := hJImpl ▸ Ideal.mul_mem_mul hnPImpl hyJImpl
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp hny
    have hxF : (x : F) * (d : F) = (n : F) * (y : F) := by
      have := congrArg (fun t : 𝓞 F => (t : F)) hx
      simpa using this
    have hay : (a : F) * (y : F) = (x : F) := by
      apply mul_right_cancel₀ hHcoordEachIdentity
      rw [hxF, hna]
      ring
    have hy0 : y ≠ 0 := hNeInProof y hyP
    have hx0 : x ≠ 0 := by
      rintro rfl
      have : (a : F) * (y : F) = 0 := by rw [hay]; simp
      exact mul_ne_zero a.ne_zero (hAddDistinct_9 y hy0) this
    have hxP : x ∉ v.asIdeal := by
      rw [← fractionalIdealIffAsIdeal v x hx0, ← hay, hqFracId_10 v _ _ a.ne_zero (hAddDistinct_9 y hy0), h,
        (fractionalIdealIffAsIdeal v y hy0).mpr hyP, add_zero]
    refine Subgroup.subset_closure ⟨x, y, hxP, hyP, hay, ?_⟩
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/ComapIdentity.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField IsDedekindDomain
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
omit [NumberField K] [IsGalois K M] in
private lemma multiplicityIdentity_2 (σ : Gal(M/K)) (v w : HeightOneSpectrum (𝓞 M))
    (hvw : w.asIdeal = v.asIdeal.comap (MulSemiringAction.toRingHom Gal(M/K) (𝓞 M) σ))
    (x : 𝓞 M) (hx : x ≠ 0) :
    multiplicity w.asIdeal (Ideal.span {x}) =
      multiplicity v.asIdeal (Ideal.span {σ • x}) := by
  have hsx : σ • x ≠ 0 := by
    intro h
    apply hx
    simpa using congrArg (fun y => σ⁻¹ • y) h
  have h1 : Ideal.span {x} ≠ ⊥ := by simpa using hx
  have h2 : Ideal.span {σ • x} ≠ ⊥ := by simpa using hsx
  have hf1 : FiniteMultiplicity w.asIdeal (Ideal.span {x}) :=
    FiniteMultiplicity.of_prime_left w.prime h1
  have hf2 : FiniteMultiplicity v.asIdeal (Ideal.span {σ • x}) :=
    FiniteMultiplicity.of_prime_left v.prime h2
  have key : emultiplicity w.asIdeal (Ideal.span {x}) =
      emultiplicity v.asIdeal (Ideal.span {σ • x}) := by
    rw [emultiplicity_eq_emultiplicity_iff]
    intro n
    rw [Ideal.dvd_span_singleton, Ideal.dvd_span_singleton, hvw]
    let e : 𝓞 M ≃+* 𝓞 M := MulSemiringAction.toRingEquiv Gal(M/K) (𝓞 M) σ
    have hc : v.asIdeal.comap (MulSemiringAction.toRingHom Gal(M/K) (𝓞 M) σ) =
        v.asIdeal.comap e := rfl
    rw [hc, ← Ideal.map_symm, ← Ideal.map_pow, Ideal.map_symm]
    rfl
  rw [hf1.emultiplicity_eq_multiplicity, hf2.emultiplicity_eq_multiplicity] at key
  exact_mod_cast key
omit [NumberField K] [IsGalois K M] in
private lemma associatesEqMultiplicity (u : HeightOneSpectrum (𝓞 M)) (r : 𝓞 M) (hr : r ≠ 0) :
    ((Associates.mk u.asIdeal).count (Associates.mk (Ideal.span {r} : Ideal (𝓞 M))).factors : ℤ) =
      (multiplicity u.asIdeal (Ideal.span {r}) : ℤ) := by
  have h := u.intValuation_if_neg hr
  rw [u.intValuation_eq_exp_neg_multiplicity hr, WithZero.exp_inj, neg_inj] at h
  exact h.symm
omit [NumberField K] [IsGalois K M] in
private lemma hqFracId_9 (p q : 𝓞 M) :
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M))
        (algebraMap (𝓞 M) M p / algebraMap (𝓞 M) M q) =
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) ((algebraMap (𝓞 M) M q)⁻¹) *
        ((Ideal.span {p} : Ideal (𝓞 M)) : FractionalIdeal (nonZeroDivisors (𝓞 M)) M) := by
  rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton,
    div_eq_inv_mul]
theorem hqFracId_6 (σ : Gal(M/K)) (v w : HeightOneSpectrum (𝓞 M))
    (hvw : w.asIdeal = v.asIdeal.comap (MulSemiringAction.toRingHom Gal(M/K) (𝓞 M) σ)) (a : M) :
    FractionalIdeal.count M w (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) a) =
      FractionalIdeal.count M v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (σ a)) := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · simp [FractionalIdeal.spanSingleton_zero, FractionalIdeal.count_zero]
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 M) a
  have hd0Impl : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hn0Impl : n ≠ 0 := by
    rintro rfl
    simp at ha
  have hσ : ∀ y : 𝓞 M, σ (algebraMap (𝓞 M) M y) = algebraMap (𝓞 M) M (σ • y) := fun y => rfl
  have hNeInProof : ∀ y : 𝓞 M, y ≠ 0 → σ • y ≠ 0 := by
    intro y hy h
    apply hy
    simpa using congrArg (fun z => σ⁻¹ • z) h
  have hsdImpl := hNeInProof d hd0Impl
  have hsn := hNeInProof n hn0Impl
  have hI1 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M))
      (algebraMap (𝓞 M) M n / algebraMap (𝓞 M) M d) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]
    exact ha
  have hI2 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M))
      (algebraMap (𝓞 M) M (σ • n) / algebraMap (𝓞 M) M (σ • d)) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]
    refine div_ne_zero ?_ ?_
    · exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 M) M)).mpr hsn
    · exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 M) M)).mpr hsdImpl
  rw [map_div₀, hσ, hσ]
  rw [FractionalIdeal.count_well_defined (K := M) (v := w) hI1 (hqFracId_9 n d),
    FractionalIdeal.count_well_defined (K := M) (v := v) hI2
      (hqFracId_9 (σ • n) (σ • d)),
    associatesEqMultiplicity w n hn0Impl, associatesEqMultiplicity w d hd0Impl,
    associatesEqMultiplicity v _ hsn, associatesEqMultiplicity v _ hsdImpl,
    multiplicityIdentity_2 σ v w hvw n hn0Impl, multiplicityIdentity_2 σ v w hvw d hd0Impl]
theorem comapIdentity_19 (Q Q' : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (hQ' : Q'.IsMaximal)
    (h : Q.under (𝓞 K) = Q'.under (𝓞 K)) :
    ∃ τ : Gal(M/K), Q' = Q.comap (MulSemiringAction.toRingHom Gal(M/K) (𝓞 M) τ) := by
  classical
  have : IsGaloisGroup Gal(M/K) (𝓞 K) (𝓞 M) := IsGaloisGroup.of_isFractionRing _ _ _ K M
  have hQp : Q.IsPrime := hQ.isPrime
  have hIsPrimeEqHQ : Q'.IsPrime := hQ'.isPrime
  have h1 : Q.LiesOver (Q.under (𝓞 K)) := ⟨rfl⟩
  have h2 : Q'.LiesOver (Q.under (𝓞 K)) := ⟨h⟩
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Q.under (𝓞 K)) Q Q' Gal(M/K)
  refine ⟨τ⁻¹, ?_⟩
  open scoped Pointwise in
  rw [← hτ, Ideal.pointwise_smul_eq_comap]
  rfl
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/FractionalIdealIdentity.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField IsDedekindDomain
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private theorem fractionalIdealEqMultiplicity {R F : Type} [CommRing R] [IsDedekindDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] (v : HeightOneSpectrum R) {x : R} (hx : x ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors R) (algebraMap R F x)) =
      (multiplicity v.asIdeal (Ideal.span {x}) : ℤ) := by
  have hJImpl : Ideal.span {x} ≠ 0 := by simpa [Ideal.zero_eq_bot] using hx
  rw [← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.count_coe F v hJImpl,
    Ideal.count_associates_factors_eq hJImpl v.isPrime v.ne_bot,
    HeightOneSpectrum.count_normalizedFactors_eq_multiplicity hJImpl v]
private theorem fractionalIdealEqMultiplicity_2 {R F : Type} [CommRing R] [IsDedekindDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] (v : HeightOneSpectrum R) {n d : R} (hn : n ≠ 0)
    (hd : d ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors R)
      (algebraMap R F n / algebraMap R F d)) =
      (multiplicity v.asIdeal (Ideal.span {n}) : ℤ) - (multiplicity v.asIdeal (Ideal.span {d}) : ℤ) := by
  have hn' : algebraMap R F n ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).2 hn
  have hd' : algebraMap R F d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).2 hd
  rw [div_eq_mul_inv, ← FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.count_mul F v (FractionalIdeal.spanSingleton_ne_zero_iff.2 hn')
      (FractionalIdeal.spanSingleton_ne_zero_iff.2 (inv_ne_zero hd')),
    ← FractionalIdeal.spanSingleton_inv, FractionalIdeal.count_inv,
    fractionalIdealEqMultiplicity v hn, fractionalIdealEqMultiplicity v hd, sub_eq_add_neg]
theorem hqFracId_8 (p : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 M))
    (hw : w.asIdeal.under (𝓞 K) = p.asIdeal) (hp : ¬ IdealIsMaximalCondition K M p.asIdeal) (t : K) :
    FractionalIdeal.count M w (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (algebraMap K M t)) =
      FractionalIdeal.count K p (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) t) := by
  have hlo : w.asIdeal.LiesOver p.asIdeal := ⟨hw.symm⟩
  have hI : w.asIdeal.inertia Gal(M/K) = ⊥ := by
    by_contra h
    exact hp ⟨w.asIdeal, w.isMaximal, hw, h⟩
  have he : p.asIdeal.ramificationIdx' w.asIdeal = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx p.asIdeal w.asIdeal p.ne_bot,
      ← Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal w.asIdeal Gal(M/K),
      ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(M/K)) p.asIdeal w.asIdeal, hI]
    exact Subgroup.card_bot
  have hmul : ∀ x : 𝓞 K, x ≠ 0 →
      multiplicity w.asIdeal (Ideal.span {algebraMap (𝓞 K) (𝓞 M) x}) =
        multiplicity p.asIdeal (Ideal.span {x}) := by
    intro x hx
    have hx' : Ideal.span {x} ≠ ⊥ := by simpa using hx
    refine multiplicity_eq_of_emultiplicity_eq_some ?_
    rw [← Set.image_singleton, ← Ideal.map_span,
      Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul hx' p.irreducible w.irreducible w.ne_bot, he,
      Nat.cast_one, one_mul, (FiniteMultiplicity.of_prime_left p.prime hx').emultiplicity_eq_multiplicity]
  rcases eq_or_ne t 0 with rfl | ht
  · simp [FractionalIdeal.count_zero]
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) t
  have hd0Impl : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hn0Impl : n ≠ 0 := by
    rintro rfl
    simp at ht
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 M)) :=
    FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M)
  rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 M) M n, IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 M) M d,
    fractionalIdealEqMultiplicity_2 w ((map_ne_zero_iff _ hinj).2 hn0Impl) ((map_ne_zero_iff _ hinj).2 hd0Impl),
    fractionalIdealEqMultiplicity_2 p hn0Impl hd0Impl, hmul n hn0Impl, hmul d hd0Impl]
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/HeightOneSpectrumEqFractionalIdeal.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField IsDedekindDomain
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
theorem heightOneSpectrumEqFractionalIdeal (S : Finset (Ideal (𝓞 K))) (hK : IdealSpanCondition_4 K (· ∈ S))
    (b : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (hb : b ≠ 0) :
    ∃ t : Kˣ, ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∉ S →
      FractionalIdeal.count K p (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (t : K)) =
        FractionalIdeal.count K p b := by
  classical
  obtain ⟨c, I, hc, hbIImpl⟩ := FractionalIdeal.exists_eq_spanSingleton_mul b
  have hI : I ≠ ⊥ := FractionalIdeal.ideal_factor_ne_zero hb hbIImpl
  obtain ⟨J, α, β, hα, hβ, hJImpl, heq, hsupp⟩ := hK I hI
  have hα' : algebraMap (𝓞 K) K α ≠ 0 := by
    simpa using (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hα
  have hβ' : algebraMap (𝓞 K) K β ≠ 0 := by
    simpa using (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hβ
  have hc' : algebraMap (𝓞 K) K c ≠ 0 := by
    simpa using (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hc
  set a : K := algebraMap (𝓞 K) K α * algebraMap (𝓞 K) K c with mvPowerSeriesSlice
  have ha : a ≠ 0 := mul_ne_zero hα' hc'
  refine ⟨Units.mk0 (algebraMap (𝓞 K) K β / a) (div_ne_zero hβ' ha), ?_⟩
  intro p hp
  set A := FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) a with toFinsetInProof_2
  have hA : A ≠ 0 := by
    rw [toFinsetInProof_2, ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]; exact ha
  have hJ0Impl : (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]; exact hJImpl
  have hB0 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hβ'
  have hT0Impl : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K))
      ((Units.mk0 (algebraMap (𝓞 K) K β / a) (div_ne_zero hβ' ha) : Kˣ) : K) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]; exact div_ne_zero hβ' ha
  have h1 : A * b = FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β) *
      (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
    have heq' := congrArg (fun X : Ideal (𝓞 K) => (X : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) heq
    simp only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton] at heq'
    rw [← heq', hbIImpl, toFinsetInProof_2, ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton, mvPowerSeriesSlice,
      mul_assoc, mul_inv_cancel₀ hc', mul_one]
  have h2 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K))
      ((Units.mk0 (algebraMap (𝓞 K) K β / a) (div_ne_zero hβ' ha) : Kˣ) : K) * A =
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β) := by
    rw [toFinsetInProof_2, FractionalIdeal.spanSingleton_mul_spanSingleton, Units.val_mk0, div_mul_cancel₀ _ ha]
  have hJpImpl : FractionalIdeal.count K p (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0 := by
    rw [FractionalIdeal.count_coe K p hJImpl, Nat.cast_eq_zero]
    by_contra hNeInProof
    have hdvd := (Associates.count_ne_zero_iff_dvd hJImpl p.irreducible).mp hNeInProof
    rw [Ideal.dvd_iff_le] at hdvd
    exact hp (hsupp p.asIdeal p.isMaximal hdvd)
  have e1 := congrArg (FractionalIdeal.count K p) h1
  have e2 := congrArg (FractionalIdeal.count K p) h2
  rw [FractionalIdeal.count_mul K p hA hb, FractionalIdeal.count_mul K p hB0 hJ0Impl, hJpImpl] at e1
  rw [FractionalIdeal.count_mul K p hT0Impl hA] at e2
  linarith
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/CardEqOne.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField NumberField.InfinitePlace HQEnd
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
open IsDedekindDomain
private def heightOneSpectrum_6 {F : Type} [Field F] [NumberField F] (Q : Ideal (𝓞 F)) (hQ : Q.IsMaximal) :
    HeightOneSpectrum (𝓞 F) :=
  ⟨Q, hQ.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField F)⟩
private lemma hqFracId {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (a b : F)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a * b)) =
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) a) +
        FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) b) := by
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton, FractionalIdeal.count_mul]
  · simpa [FractionalIdeal.spanSingleton_eq_zero_iff] using ha
  · simpa [FractionalIdeal.spanSingleton_eq_zero_iff] using hb
private lemma toMulIdentity (σ : Gal(M/K)) (S : Finset (Ideal (𝓞 K))) (i : ℕ)
    (z : Additive (hqGrp_45 K M S)) :
    (((((hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S) (subgroupMemIInfMem S σ)) ^ i) z).toMul :
      hqGrp_45 K M S) : Mˣ) = unitsInProof K M (σ ^ i) ((z.toMul : hqGrp_45 K M S) : Mˣ) := by
  induction i with
  | zero => ext; simp [unitsInProof]
  | succ i ih =>
    rw [pow_succ']
    change unitsInProof K M σ ((((hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S)
      (subgroupMemIInfMem S σ)) ^ i) z).toMul : Mˣ) = _
    rw [ih]
    ext
    simp [unitsInProof, pow_succ', AlgEquiv.mul_apply]
private lemma toMulEqRange (σ : Gal(M/K)) (S : Finset (Ideal (𝓞 K))) (n : ℕ)
    (z : Additive (hqGrp_45 K M S)) :
    ((((hqEnd (hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S) (subgroupMemIInfMem S σ)) n)
      z).toMul : hqGrp_45 K M S) : Mˣ) =
      ∏ i ∈ Finset.range n, unitsInProof K M (σ ^ i) ((z.toMul : hqGrp_45 K M S) : Mˣ) := by
  have hsum : ∀ s : Finset ℕ, (∑ i ∈ s, (hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S)
      (subgroupMemIInfMem S σ)) ^ i) z = ∑ i ∈ s, ((hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S)
      (subgroupMemIInfMem S σ)) ^ i) z := fun s => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  rw [hqEnd, hsum, toMul_sum, Subgroup.val_finsetProd]
  simp only [toMulIdentity]
private lemma rangeEqAlgebraMap_2 (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (m : M) :
    ∏ i ∈ Finset.range (Module.finrank K M), (σ ^ i) m = algebraMap K M (Algebra.norm K m) := by
  rw [Algebra.norm_eq_prod_automorphisms]
  have hordImpl : orderOf σ = Module.finrank K M := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ]
    simpa [Nat.card_eq_fintype_card] using IsGalois.card_aut_eq_finrank K M
  rw [← hordImpl, ← Fin.prod_univ_eq_prod_range (fun i => (σ ^ i) m)]
  refine Fintype.prod_bijective (fun i : Fin (orderOf σ) => σ ^ (i : ℕ)) ?_ _ _ (fun _ => rfl)
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b hab => Fin.ext (pow_injOn_Iio_orderOf (Set.mem_Iio.2 a.2) (Set.mem_Iio.2 b.2) hab), ?_⟩
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hσ]
private lemma fractionalIdealEqZero_2 (S : Finset (Ideal (𝓞 K))) (Q : HeightOneSpectrum (𝓞 M))
    (hQ : Q.asIdeal.under (𝓞 K) ∉ S) (u : Mˣ) (hu : u ∈ hqGrp_45 K M S) :
    FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (u : M)) = 0 := by
  have h : u ∈ hqGrp_20 M Q.asIdeal 0 := by
    simp only [hqGrp_45, Subgroup.mem_iInf] at hu
    exact hu Q.asIdeal ⟨Q.isMaximal, hQ⟩
  exact (subgroupIffFractionalIdeal Q u).1 h
private lemma xIdentity_169 (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) (hK : IdealSpanCondition_4 K (· ∈ S))
    (isDedekindDomainHeightOneSpectrum_8 : ∀ p : Ideal (𝓞 K), p.IsMaximal → IdealIsMaximalCondition K M p → p ∈ S)
    (x : Mˣ) (hx : x ∈ hqGrp_45 K M S)
    (hN : ∏ i ∈ Finset.range (Module.finrank K M), unitsInProof K M (σ ^ i) x = 1) :
    ∃ y ∈ hqGrp_45 K M S, y / unitsInProof K M σ y = x := by
  classical
  have hnorm : Algebra.norm K (x : M) = 1 := by
    have h1 := congrArg (fun u : Mˣ => (u : M)) hN
    simp only [Units.coe_prod, unitsInProof, Units.coe_map, MonoidHom.coe_coe, Units.val_one] at h1
    rw [rangeEqAlgebraMap_2 σ hσ] at h1
    exact (algebraMap K M).injective (by rw [h1, map_one])
  have : IsCyclic Gal(M/K) := ⟨⟨σ, fun g => Subgroup.mem_zpowers_iff.1 (hσ g)⟩⟩
  obtain ⟨y, hy⟩ := groupCohomology.exists_div_of_norm_eq_one hσ hnorm
  have hyx : (y : M) = (x : M) * σ (y : M) := by
    rw [← hy]; field_simp
  have hinv : ∀ (k : ℕ) (Q : HeightOneSpectrum (𝓞 M)), Q.asIdeal.under (𝓞 K) ∉ S →
      FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M))
        ((σ ^ k) (y : M))) =
      FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) := by
    intro k Q hQ
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih]
      have e : (σ ^ k) (y : M) = (σ ^ k) (x : M) * (σ ^ (k + 1)) (y : M) := by
        rw [pow_succ, AlgEquiv.mul_apply, ← map_mul, ← hyx]
      have hxk : unitsInProof K M (σ ^ k) x ∈ hqGrp_45 K M S := subgroupMemIInfMem S (σ ^ k) x hx
      have h0 := fractionalIdealEqZero_2 S Q hQ _ hxk
      simp only [unitsInProof, Units.coe_map, MonoidHom.coe_coe] at h0
      rw [e, hqFracId Q _ _ ((map_ne_zero (σ ^ k)).2 x.ne_zero) ((map_ne_zero (σ ^ (k + 1))).2 y.ne_zero), h0, zero_add]
  have htrans : ∀ Q Q' : HeightOneSpectrum (𝓞 M), Q.asIdeal.under (𝓞 K) = Q'.asIdeal.under (𝓞 K) →
      Q.asIdeal.under (𝓞 K) ∉ S →
      FractionalIdeal.count M Q' (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) =
      FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) := by
    intro Q Q' h hQ
    obtain ⟨τ, hτ⟩ := comapIdentity_19 Q.asIdeal Q'.asIdeal Q.isMaximal Q'.isMaximal h
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, σ ^ k = τ := mem_powers_iff_mem_zpowers.2 (hσ τ)
    rw [hqFracId_6 (σ ^ k) Q Q' hτ, hinv k Q hQ]
  let c : HeightOneSpectrum (𝓞 K) → ℤ := fun p =>
    if h : ∃ Q : HeightOneSpectrum (𝓞 M), Q.asIdeal.under (𝓞 K) = p.asIdeal then
      (if p.asIdeal ∈ S then 0 else
        FractionalIdeal.count M h.choose
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)))
    else 0
  have hValuedStrictBound : ∀ᶠ p : HeightOneSpectrum (𝓞 K) in Filter.cofinite, c p = 0 := by
    have hfin := FractionalIdeal.finite_factors (K := M)
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M))
    rw [Filter.eventually_cofinite] at hfin ⊢
    refine (hfin.biUnion fun Q _ =>
      (show ({p : HeightOneSpectrum (𝓞 K) | p.asIdeal = Q.asIdeal.under (𝓞 K)}).Subsingleton from
        fun p1 h1 p2 h2 => HeightOneSpectrum.ext (h1.trans h2.symm)).finite).subset ?_
    intro p hp
    have hp : ¬ c p = 0 := hp
    by_cases h : ∃ Q : HeightOneSpectrum (𝓞 M), Q.asIdeal.under (𝓞 K) = p.asIdeal
    · by_cases hS' : p.asIdeal ∈ S
      · exact absurd (by simp only [c, dif_pos h, if_pos hS']) hp
      · have hp' : ¬ FractionalIdeal.count M h.choose
            (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) = 0 := by
          simpa only [c, dif_pos h, if_neg hS'] using hp
        exact Set.mem_iUnion₂.2 ⟨h.choose, hp', h.choose_spec.symm⟩
    · exact absurd (by simp only [c, dif_neg h]) hp
  let b : FractionalIdeal (nonZeroDivisors (𝓞 K)) K :=
    ∏ᶠ p : HeightOneSpectrum (𝓞 K), (p.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ c p
  have hcb : ∀ p, FractionalIdeal.count K p b = c p := fun p =>
    FractionalIdeal.count_finprod K p c hValuedStrictBound
  obtain ⟨t, ht⟩ : ∃ t : Kˣ, ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∉ S →
      FractionalIdeal.count K p (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (t : K)) =
        c p := by
    by_cases hb0Impl : b = 0
    · refine ⟨1, fun p _ => ?_⟩
      rw [← hcb p, hb0Impl, FractionalIdeal.count_zero, Units.val_one,
        FractionalIdeal.spanSingleton_one, FractionalIdeal.count_one]
    · obtain ⟨t, ht⟩ := heightOneSpectrumEqFractionalIdeal S hK b hb0Impl
      exact ⟨t, fun p hp => (ht p hp).trans (hcb p)⟩
  have htne : algebraMap K M (t : K) ≠ 0 := (map_ne_zero _).2 t.ne_zero
  let lamGt_4 : Mˣ := Units.mk0 (algebraMap K M (t : K)) htne
  have onePoint_32 : σ (algebraMap K M (t : K)) = algebraMap K M (t : K) := σ.commutes _
  refine ⟨y / lamGt_4, ?_, ?_⟩
  · simp only [hqGrp_45, Subgroup.mem_iInf]
    rintro Q ⟨isMaximalInProof_12, hAddLeS⟩
    have hpmImpl : (Q.under (𝓞 K)).IsMaximal := by
      haveI := isMaximalInProof_12
      first | infer_instance | exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal | exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q
    let v := heightOneSpectrum_6 Q isMaximalInProof_12
    let p := heightOneSpectrum_6 (Q.under (𝓞 K)) hpmImpl
    refine (subgroupIffFractionalIdeal v (y / lamGt_4)).2 ?_
    have e1 : (y : M) = ((y / lamGt_4 : Mˣ) : M) * algebraMap K M (t : K) := by
      simp [lamGt_4, Units.val_div_eq_div_val, htne]
    have h1 := hqFracId v ((y / lamGt_4 : Mˣ) : M) (algebraMap K M (t : K)) (Units.ne_zero _) htne
    rw [← e1] at h1
    have h2 := hqFracId_8 p v rfl (fun h => hAddLeS (isDedekindDomainHeightOneSpectrum_8 _ hpmImpl h)) (t : K)
    have h3 := ht p hAddLeS
    have hex : ∃ Q' : HeightOneSpectrum (𝓞 M), Q'.asIdeal.under (𝓞 K) = p.asIdeal := ⟨v, rfl⟩
    have h4 : c p = FractionalIdeal.count M v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) := by
      simp only [c, dif_pos hex]
      rw [if_neg (show p.asIdeal ∉ S from hAddLeS)]
      exact htrans v hex.choose hex.choose_spec.symm hAddLeS
    linarith
  · apply Units.ext
    simp only [Units.val_div_eq_div_val, unitsInProof, Units.coe_map, MonoidHom.coe_coe, map_div₀,
      lamGt_4, Units.val_mk0, onePoint_32]
    rw [← hy]
    have : σ (y : M) ≠ 0 := (map_ne_zero σ).2 y.ne_zero
    field_simp
theorem cardEqOne_4 (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) (hK : IdealSpanCondition_4 K (· ∈ S))
    (isDedekindDomainHeightOneSpectrum_8 : ∀ p : Ideal (𝓞 K), p.IsMaximal → IdealIsMaximalCondition K M p → p ∈ S) :
    Nat.card (kerObj (hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S) (subgroupMemIInfMem S σ)) (Module.finrank K M)) = 1 := by
  classical
  have key : (hqEnd (hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S) (subgroupMemIInfMem S σ))
      (Module.finrank K M)).ker ≤
      (1 - hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S) (subgroupMemIInfMem S σ)).range := by
    intro z hz
    have hN : ∏ i ∈ Finset.range (Module.finrank K M),
        unitsInProof K M (σ ^ i) ((z.toMul : hqGrp_45 K M S) : Mˣ) = 1 := by
      have h0 : (hqEnd (hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S) (subgroupMemIInfMem S σ))
          (Module.finrank K M)) z = 0 := hz
      rw [← toMulEqRange, h0]
      rfl
    obtain ⟨y, hy, hyx⟩ := xIdentity_169 σ hσ S hK isDedekindDomainHeightOneSpectrum_8 _ (z.toMul).2 hN
    refine ⟨Additive.ofMul ⟨y, hy⟩, ?_⟩
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [← hyx]
    rfl
  have hsub : Subsingleton (kerObj (hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S)
      (subgroupMemIInfMem S σ)) (Module.finrank K M)) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
    exact QuotientAddGroup.eq.2 (by rw [AddSubgroup.mem_addSubgroupOf]; exact key (-a + b).2)
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨hsub, ⟨0⟩⟩
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/SubgroupLeCard.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField NumberField.InfinitePlace HQEnd
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private theorem dNotMemAlgebraMap (q : Ideal (𝓞 K)) (hq : q.IsPrime) (hq0Impl : q ≠ ⊥) (a : K)
    (ha : a ≠ 0) : ∃ D N : 𝓞 K, D ∉ q ∧
      (a * algebraMap (𝓞 K) K D = algebraMap (𝓞 K) K N ∨
        a⁻¹ * algebraMap (𝓞 K) K D = algebraMap (𝓞 K) K N) := by
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := 𝓞 K) a
  have hy0 : algebraMap (𝓞 K) K y ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
  have hx0 : algebraMap (𝓞 K) K x ≠ 0 := by
    intro h; rw [h, zero_div] at hxy; exact ha hxy.symm
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) hq0Impl
    (Localization.AtPrime q)
  have hnot : ∀ (t w : q.primeCompl), (t : 𝓞 K) * w ∉ q := fun t w h =>
    (hq.mem_or_mem h).elim t.2 w.2
  rcases (ValuationRing.iff_dvd_total.mp inferInstance).total
      (algebraMap (𝓞 K) (Localization.AtPrime q) x)
      (algebraMap (𝓞 K) (Localization.AtPrime q) y) with ⟨c, hc⟩ | ⟨c, hc⟩
  · obtain ⟨⟨s, t⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl c
    have h1 : algebraMap (𝓞 K) (Localization.AtPrime q) (y * t) =
        algebraMap (𝓞 K) (Localization.AtPrime q) (x * s) := by
      simp only at hc
      rw [map_mul, map_mul, hc, mul_assoc, IsLocalization.mk'_spec]
    obtain ⟨w, hw⟩ := (IsLocalization.eq_iff_exists q.primeCompl _).mp h1
    have hw' := congrArg (algebraMap (𝓞 K) K) hw
    simp only [map_mul] at hw'
    refine ⟨t * w, s * w, hnot t w, Or.inr ?_⟩
    rw [← hxy, map_mul, map_mul, inv_div, div_mul_eq_mul_div, div_eq_iff hx0]
    linear_combination hw'
  · obtain ⟨⟨s, t⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl c
    have h1 : algebraMap (𝓞 K) (Localization.AtPrime q) (x * t) =
        algebraMap (𝓞 K) (Localization.AtPrime q) (y * s) := by
      simp only at hc
      rw [map_mul, map_mul, hc, mul_assoc, IsLocalization.mk'_spec]
    obtain ⟨w, hw⟩ := (IsLocalization.eq_iff_exists q.primeCompl _).mp h1
    have hw' := congrArg (algebraMap (𝓞 K) K) hw
    simp only [map_mul] at hw'
    refine ⟨t * w, s * w, hnot t w, Or.inl ?_⟩
    rw [← hxy, map_mul, map_mul, div_mul_eq_mul_div, div_eq_iff hy0]
    linear_combination hw'
omit [NumberField K] [NumberField M] [IsGalois K M] in
private theorem nNotMemQ (q : Ideal (𝓞 K)) (Q : Ideal (𝓞 M)) (hQ : Q.IsPrime)
    (hQq : Q.under (𝓞 K) = q) (b : K) (D N : 𝓞 K) (hD : D ∉ q)
    (algebraMapInProof_157 : b * algebraMap (𝓞 K) K D = algebraMap (𝓞 K) K N) (X Y : 𝓞 M) (hX : X ∉ Q)
    (hXY : algebraMap K M b * (Y : M) = (X : M)) : N ∉ q := by
  intro hN
  rw [← hQq] at hN hD
  have h1 : algebraMap (𝓞 K) (𝓞 M) N ∈ Q := hN
  have h2 : algebraMap (𝓞 K) (𝓞 M) D ∉ Q := hD
  have h3 : X * algebraMap (𝓞 K) (𝓞 M) D = Y * algebraMap (𝓞 K) (𝓞 M) N := by
    apply RingOfIntegers.ext
    push_cast
    change (X : M) * algebraMap K M (algebraMap (𝓞 K) K D) =
      (Y : M) * algebraMap K M (algebraMap (𝓞 K) K N)
    rw [← algebraMapInProof_157, map_mul, ← hXY]
    ring
  have h4 : X * algebraMap (𝓞 K) (𝓞 M) D ∈ Q := h3 ▸ Q.mul_mem_left Y h1
  rcases hQ.mem_or_mem h4 with h | h
  · exact hX h
  · exact h2 h
omit [IsGalois K M] in
private theorem aMemSubgroup (q : Ideal (𝓞 K)) (hq : q.IsMaximal) (Q : Ideal (𝓞 M))
    (hQ : Q.IsMaximal) (hQq : Q.under (𝓞 K) = q) (a : Kˣ)
    (ha : Units.map (algebraMap K M : K →* M) a ∈ hqGrp_20 M Q 0) : a ∈ hqGrp_20 K q 0 := by
  have hqPImpl : q.IsPrime := hq.isPrime
  have hQP : Q.IsPrime := hQ.isPrime
  rw [powIff] at ha ⊢
  obtain ⟨X, Y, hX, hY, hXY, -⟩ := ha
  have hIndepEqIndepIff : algebraMap K M (a : K) * (Y : M) = (X : M) := hXY
  have hq0Impl : q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hq (RingOfIntegers.not_isField K)
  obtain ⟨D, N, hD, h | h⟩ := dNotMemAlgebraMap q hqPImpl hq0Impl (a : K) a.ne_zero
  · have hN := nNotMemQ q Q hQP hQq (a : K) D N hD h X Y hX hIndepEqIndepIff
    exact ⟨N, D, hN, hD, h.symm ▸ rfl, by simp⟩
  · have hYX : algebraMap K M ((a : K)⁻¹) * (X : M) = (Y : M) := by
      rw [← hIndepEqIndepIff, map_inv₀, ← mul_assoc, inv_mul_cancel₀ (by simp), one_mul]
    have hN := nNotMemQ q Q hQP hQq _ D N hD h Y X hY hYX
    refine ⟨D, N, hD, hN, ?_, by simp⟩
    change (a : K) * algebraMap (𝓞 K) K N = algebraMap (𝓞 K) K D
    rw [← h, ← mul_assoc, mul_inv_cancel₀ a.ne_zero, one_mul]
omit [IsGalois K M] in
private theorem unitsMembership_2 (S : Finset (Ideal (𝓞 K))) (a : Kˣ) (ha : a ∈ subgroupInProof_31 K S) :
    Units.map (algebraMap K M : K →* M) a ∈ hqGrp_45 K M S := by
  simp only [hqGrp_45, Subgroup.mem_iInf]
  rintro Q ⟨hQ, hAddLeS⟩
  have hq : (Q.under (𝓞 K)).IsMaximal := by have := hQ; infer_instance
  simp only [subgroupInProof_31, Subgroup.mem_iInf] at ha
  have h := ha (Q.under (𝓞 K)) ⟨hq, hAddLeS⟩
  have hqPImpl := hq.isPrime
  have hQP := hQ.isPrime
  rw [powIff] at h ⊢
  obtain ⟨x, y, hx, hy, hxy, -⟩ := h
  refine ⟨algebraMap (𝓞 K) (𝓞 M) x, algebraMap (𝓞 K) (𝓞 M) y, hx, hy, ?_, by simp⟩
  change algebraMap K M (a : K) * algebraMap K M (y : K) = algebraMap K M (x : K)
  rw [← map_mul, hxy]
private theorem unitsEqU (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K))
    (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (u : Mˣ) (hu : u ∈ hqGrp_45 K M S)
    (hfix : σ (u : M) = u) : ∃ a ∈ subgroupInProof_31 K S, Units.map (algebraMap K M : K →* M) a = u := by
  have hallImpl : ∀ g : Gal(M/K), g (u : M) = u := by
    have hs : σ ∈ MulAction.stabilizer Gal(M/K) (u : M) := hfix
    intro g
    exact (Subgroup.zpowers_le.mpr hs) (hσ g)
  obtain ⟨a0, ha0⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (u : M)).mpr hallImpl
  have h0 : a0 ≠ 0 := by
    rintro rfl
    simp only [map_zero] at ha0
    exact u.ne_zero ha0.symm
  have hmapImpl : Units.map (algebraMap K M : K →* M) (Units.mk0 a0 h0) = u :=
    Units.ext (by simpa using ha0)
  refine ⟨Units.mk0 a0 h0, ?_, hmapImpl⟩
  simp only [subgroupInProof_31, Subgroup.mem_iInf]
  rintro q ⟨hq, hqS⟩
  have := hq
  obtain ⟨Q, hQ, hQq⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 M) q (by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M))]
    exact bot_le)
  apply aMemSubgroup q hq Q hQ hQq
  rw [hmapImpl]
  simp only [hqGrp_45, Subgroup.mem_iInf] at hu
  change Q.under (𝓞 K) = q at hQq
  exact hu Q ⟨hQ, by rw [hQq]; exact hqS⟩
private theorem rangeEqAlgebraMap_2_subgroup (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (y : M) :
    ∏ i ∈ Finset.range (Module.finrank K M), (σ ^ i) y = algebraMap K M (Algebra.norm K y) := by
  classical
  rw [Algebra.norm_eq_prod_automorphisms, ← IsGalois.card_aut_eq_finrank,
    ← IsCyclic.image_range_card hσ, Finset.prod_image]
  intro i hi j hj hij
  have ho := orderOf_eq_card_of_forall_mem_zpowers hσ
  exact pow_injOn_Iio_orderOf (by simpa [ho] using hi) (by simpa [ho] using hj) hij
private theorem additiveEqToMul (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K))
    (z : Additive (hqGrp_45 K M S)) (i : ℕ) :
    (((Additive.toMul ((hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S)
      (subgroupMemIInfMem S σ) ^ i) z) : hqGrp_45 K M S) : Mˣ) : M) =
      (σ ^ i) (((z.toMul : hqGrp_45 K M S) : Mˣ) : M) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', pow_succ', AlgEquiv.mul_apply, ← ih]
    rfl
private theorem additiveEqAlgebraMap (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K))
    (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (z : Additive (hqGrp_45 K M S)) :
    (((Additive.toMul (hqEnd (hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S)
      (subgroupMemIInfMem S σ)) (Module.finrank K M) z) : hqGrp_45 K M S) : Mˣ) : M) =
      algebraMap K M (Algebra.norm K (((z.toMul : hqGrp_45 K M S) : Mˣ) : M)) := by
  rw [← rangeEqAlgebraMap_2_subgroup σ hσ]
  unfold hqEnd
  induction Module.finrank K M with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ, ← ih, ← additiveEqToMul S σ z n]
    rfl
private theorem fixedUnitsEquiv (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) :
    let φ := hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S) (subgroupMemIInfMem S σ)
    ∃ e : Additive (subgroupInProof_31 K S) ≃+ (1 - φ).ker, ∀ a : subgroupInProof_31 K S,
      (((Additive.toMul ((e (Additive.ofMul a)).val) : hqGrp_45 K M S) : Mˣ) : M) =
        algebraMap K M ((a : Kˣ) : K) := by
  classical
  intro φ
  have hkerImpl : ∀ x : Additive (hqGrp_45 K M S), x ∈ (1 - φ).ker ↔ φ x = x := by
    intro x
    change x - φ x = 0 ↔ _
    rw [sub_eq_zero, eq_comm]
  have fIdentity : ∀ z w : Additive (hqGrp_45 K M S),
      (((Additive.toMul z : hqGrp_45 K M S) : Mˣ) : M) =
        (((Additive.toMul w : hqGrp_45 K M S) : Mˣ) : M) → z = w := by
    intro z w h
    exact Additive.toMul.injective (Subtype.ext (Units.ext h))
  let ι : subgroupInProof_31 K S →* hqGrp_45 K M S :=
    ((Units.map (algebraMap K M : K →* M)).comp (subgroupInProof_31 K S).subtype).codRestrict _
      (fun a => unitsMembership_2 S a a.2)
  have hMonoidHomEqBy : ∀ x : Additive (subgroupInProof_31 K S), MonoidHom.toAdditive ι x ∈ (1 - φ).ker := by
    intro x
    rw [hkerImpl]
    apply fIdentity
    change σ (algebraMap K M ((Additive.toMul x : subgroupInProof_31 K S) : Kˣ)) =
      algebraMap K M ((Additive.toMul x : subgroupInProof_31 K S) : Kˣ)
    exact AlgEquiv.commutes σ _
  let ψ : Additive (subgroupInProof_31 K S) →+ (1 - φ).ker := (MonoidHom.toAdditive ι).codRestrict _ hMonoidHomEqBy
  have hψ : Function.Bijective ψ := by
    constructor
    · intro a b h
      have h' := congrArg (fun y : (1 - φ).ker =>
        (((Additive.toMul (y : Additive (hqGrp_45 K M S)) : hqGrp_45 K M S) : Mˣ) : M)) h
      apply Additive.toMul.injective
      apply Subtype.ext
      apply Units.ext
      exact (algebraMap K M).injective h'
    · rintro ⟨y, hy⟩
      rw [hkerImpl] at hy
      obtain ⟨a, ha, hay⟩ := unitsEqU S σ hσ ((Additive.toMul y : hqGrp_45 K M S) : Mˣ)
        (Additive.toMul y).2 (congrArg (fun w : Additive (hqGrp_45 K M S) =>
          (((Additive.toMul w : hqGrp_45 K M S) : Mˣ) : M)) hy)
      refine ⟨Additive.ofMul ⟨a, ha⟩, ?_⟩
      apply Subtype.ext
      apply fIdentity
      exact congrArg (fun v : Mˣ => (v : M)) hay
  exact ⟨AddEquiv.ofBijective ψ hψ, fun _ => rfl⟩

private theorem cardBoundOfSurj {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (H : AddSubgroup A) (F : A →+ B) (hFs : Function.Surjective F) (hN : H ≤ F.ker)
    (hf : Finite (A ⧸ H)) : Nat.card B ≤ Nat.card (A ⧸ H) := by
  let G := QuotientAddGroup.lift H F hN
  apply Nat.card_le_card_of_surjective G
  intro t
  obtain ⟨y, rfl⟩ := hFs t
  exact ⟨QuotientAddGroup.mk y, rfl⟩

set_option maxHeartbeats 800000 in
theorem subgroupLeCard_2 (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) (k : Ideal (𝓞 K) → ℕ)
    (hfin : Finite (submoduleField (hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S) (subgroupMemIInfMem S σ)) (Module.finrank K M))) :
    (subgroupInProof_39 K M S k).relIndex (subgroupInProof_31 K S) ≤
      Nat.card (submoduleField (hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S) (subgroupMemIInfMem S σ)) (Module.finrank K M)) := by
  classical
  set φ := hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S) (subgroupMemIInfMem S σ) with hφ
  have fIdentity : ∀ z w : Additive (hqGrp_45 K M S),
      (((Additive.toMul z : hqGrp_45 K M S) : Mˣ) : M) =
        (((Additive.toMul w : hqGrp_45 K M S) : Mˣ) : M) → z = w := by
    intro z w h
    exact Additive.toMul.injective (Subtype.ext (Units.ext h))
  obtain ⟨e, he⟩ := fixedUnitsEquiv σ hσ S
  let L := (subgroupInProof_39 K M S k).subgroupOf (subgroupInProof_31 K S)
  let F : (1 - φ).ker →+ Additive (subgroupInProof_31 K S ⧸ L) :=
    (MonoidHom.toAdditive (QuotientGroup.mk' L)).comp e.symm.toAddMonoidHom
  have hFs : Function.Surjective F := by
    intro t
    obtain ⟨s, hs⟩ := QuotientGroup.mk'_surjective L (Additive.toMul t)
    refine ⟨e (Additive.ofMul s), ?_⟩
    change Additive.ofMul (QuotientGroup.mk' L (Additive.toMul (e.symm (e (Additive.ofMul s))))) = t
    rw [AddEquiv.symm_apply_apply, toMul_ofMul, hs, ofMul_toMul]
  have hN : (hqEnd φ (Module.finrank K M)).range.addSubgroupOf (1 - φ).ker ≤ F.ker := by
    intro y hy
    rw [AddSubgroup.mem_addSubgroupOf] at hy
    obtain ⟨z, hz⟩ := AddMonoidHom.mem_range.mp hy
    let nz : subgroupInProof_31 K S := ⟨Units.map (Algebra.norm K : M →* K)
      ((Additive.toMul z : hqGrp_45 K M S) : Mˣ), unitsMemSubgroup_2 S _ (Additive.toMul z).2⟩
    have hValueEqZero_24 : e (Additive.ofMul nz) = y := by
      apply Subtype.ext
      apply fIdentity
      rw [he nz, ← hz]
      exact (additiveEqAlgebraMap S σ hσ z).symm
    have hsy : e.symm y = Additive.ofMul nz := by rw [← hValueEqZero_24, AddEquiv.symm_apply_apply]
    rw [AddMonoidHom.mem_ker]
    change Additive.ofMul (QuotientGroup.mk' L (Additive.toMul (e.symm y))) = 0
    rw [hsy, toMul_ofMul, ← ofMul_one]
    congr 1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact unitsMemSubgroup S k _
  exact cardBoundOfSurj (A := ↥((1 - φ).ker)) (B := Additive (subgroupInProof_31 K S ⧸ L))
    ((hqEnd φ (Module.finrank K M)).range.addSubgroupOf (1 - φ).ker) F hFs hN hfin
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/FinrankBound.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
theorem finrankBound_56 (hcyc : IsCyclic Gal(M/K)) (S : Finset (Ideal (𝓞 K)))
    (hS : ∀ p ∈ S, p.IsMaximal) (hK : IdealSpanCondition_4 K (· ∈ S))
    (isDedekindDomainHeightOneSpectrum_8 : ∀ p : Ideal (𝓞 K), p.IsMaximal → IdealIsMaximalCondition K M p → p ∈ S) (k : Ideal (𝓞 K) → ℕ) :
    Module.finrank K M * (subgroupInProof_39 K M S k).relIndex (subgroupInProof_31 K S) ≤
      (∏ p ∈ S, Module.finrank K M / cardIdeal K M p) * 2 ^ (infinitePlaceIsReal_2 K M).card := by
  obtain ⟨σ, hσ⟩ := hcyc.exists_generator
  have hn : 0 < Module.finrank K M := Module.finrank_pos
  obtain ⟨hfin, hq⟩ := HQField.finrankIdentity_42 σ hσ S hS
  have h2 := HQField.cardEqOne_4 σ hσ S hS hK isDedekindDomainHeightOneSpectrum_8
  have h3 := HQField.subgroupLeCard_2 σ hσ S hS k hfin.1
  unfold HQEnd.hqCardSub at hq
  rw [h2, Nat.cast_one, div_one] at hq
  have hn' : (Module.finrank K M : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have key : Module.finrank K M * Nat.card (HQEnd.submoduleField (HQField.hqEnd_3 (HQField.unitsInProof K M σ)
      (HQField.hqGrp_45 K M S) (HQField.subgroupMemIInfMem S σ)) (Module.finrank K M)) =
      (∏ p ∈ S, Module.finrank K M / cardIdeal K M p) * 2 ^ (infinitePlaceIsReal_2 K M).card := by
    have : ((Module.finrank K M : ℕ) : ℚ) * (Nat.card (HQEnd.submoduleField (HQField.hqEnd_3 (HQField.unitsInProof K M σ)
      (HQField.hqGrp_45 K M S) (HQField.subgroupMemIInfMem S σ)) (Module.finrank K M)) : ℚ) =
      ((∏ p ∈ S, Module.finrank K M / cardIdeal K M p : ℕ) : ℚ) * 2 ^ (infinitePlaceIsReal_2 K M).card := by
      rw [hq]; field_simp
    exact_mod_cast this
  rw [← key]
  exact Nat.mul_le_mul_left _ h3
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/InertiaIffRamificationIdx.lean
section
namespace DeductionImpl
namespace IicPrimeCardCondition
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
theorem mulInvMemInertiaSubgroupEq {σ τ : Gal(L/K)} {Q : Ideal (𝓞 L)}
    (hI : Q.inertia Gal(L/K) = ⊥) (h1 : IsArithFrobAt (𝓞 K) σ Q)
    (h2 : IsArithFrobAt (𝓞 K) τ Q) : σ = τ := by
  have h := h1.mul_inv_mem_inertia h2
  rw [hI, Subgroup.mem_bot] at h
  exact mul_inv_eq_one.mp h
private theorem orderOfEqInertiaDeg_2 {σ : Gal(L/K)} {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    orderOf σ = Q.inertiaDeg (𝓞 K) := by
  classical
  have : (Q.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under (𝓞 K) Q
  let : Field ((𝓞 K) ⧸ Q.under (𝓞 K)) := Ideal.Quotient.field _
  let : Field ((𝓞 L) ⧸ Q) := Ideal.Quotient.field Q
  have : Finite ((𝓞 K) ⧸ Q.under (𝓞 K)) :=
    Finite.of_injective _ Ideal.algebraMap_quotient_injective
  let : Fintype ((𝓞 K) ⧸ Q.under (𝓞 K)) := Fintype.ofFinite _
  let φ := Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 K)) Gal(L/K)
  have hinj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, Ideal.Quotient.ker_stabilizerHom]
    ext g
    constructor
    · intro hg
      have hg' : (g : Gal(L/K)) ∈ Q.inertia Gal(L/K) := fun x => hg x
      rw [hI, Subgroup.mem_bot] at hg'
      exact (Subgroup.mem_bot).mpr (Subtype.ext hg')
    · intro hg
      rw [Subgroup.mem_bot] at hg
      rw [hg]
      exact Subgroup.one_mem _
  have hφ : φ ⟨σ, hσ.mem_stabilizer⟩ =
      FiniteField.frobeniusAlgEquivOfAlgebraic ((𝓞 K) ⧸ Q.under (𝓞 K)) ((𝓞 L) ⧸ Q) := by
    ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
    have h := hσ.mk_apply x
    rw [Nat.card_eq_fintype_card] at h
    exact h
  have hc : orderOf σ =
      orderOf (⟨σ, hσ.mem_stabilizer⟩ : MulAction.stabilizer Gal(L/K) Q) :=
    Subgroup.orderOf_coe (⟨σ, hσ.mem_stabilizer⟩ : MulAction.stabilizer Gal(L/K) Q)
  rw [hc, ← orderOf_injective φ hinj, hφ, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
    Ideal.inertiaDeg_eq_of_isMaximal (Q.under (𝓞 K)) Q]
theorem mulActionEqSubgroup {σ : Gal(L/K)} {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    MulAction.stabilizer Gal(L/K) Q = Subgroup.zpowers σ := by
  have hcard := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := Gal(L/K))
    (Q.under (𝓞 K)) Q
  rw [hI, Subgroup.card_bot, one_mul] at hcard
  symm
  apply Subgroup.eq_of_le_of_card_ge
  · exact (Subgroup.zpowers_le (G := Gal(L/K))).mpr hσ.mem_stabilizer
  · rw [hcard, Nat.card_zpowers, orderOfEqInertiaDeg_2 hI hσ]
theorem orderOfEqInertiaDeg {σ : Gal(L/K)} {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    orderOf σ = Q.inertiaDeg (𝓞 K) :=
  orderOfEqInertiaDeg_2 hI hσ
theorem inertiaIffRamificationIdx {Q : Ideal (𝓞 L)} [Q.IsMaximal] :
    Q.inertia Gal(L/K) = ⊥ ↔ Q.ramificationIdx (𝓞 K) = 1 := by
  rw [← Subgroup.card_eq_one,
    Ideal.card_inertia_eq_ramificationIdxIn (Q.under (𝓞 K)) Q,
    Ideal.ramificationIdxIn_eq_ramificationIdx (Q.under (𝓞 K)) Q Gal(L/K)]
end
end IicPrimeCardCondition
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/SubgroupAdicCompletion.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField
variable (K : Type) [Field K] [NumberField K]
noncomputable def hqAdicSub_3 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (k : ℕ) : Subgroup (v.adicCompletion K)ˣ :=
  Subgroup.closure {u | Valued.v (u : v.adicCompletion K) = 1 ∧
    Valued.v ((u : v.adicCompletion K) - 1) ≤
      ((Multiplicative.ofAdd (-(k : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))}
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/IndexNeZero.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
private lemma valuedEqValuation (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (c : K) :
    Valued.v (algebraMap K (v.adicCompletion K) c) = v.valuation K c :=
  valuedAdicCompletion_eq_valuation' v c
private lemma valuationEqIntValuation_3 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    v.valuation K (x : K) = v.intValuation x :=
  valuation_of_algebraMap v x
private lemma multiplicativeEqWithZero (k : ℕ) :
    ((Multiplicative.ofAdd (-(k : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
      WithZero.exp (-(k : ℤ)) := rfl
private lemma subgroupLeComap_2 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (k : ℕ) :
    hqGrp_20 K v.asIdeal k ≤ (hqAdicSub_3 K v k).comap
      (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K)) := by
  unfold hqGrp_20
  rw [Subgroup.closure_le]
  rintro a ⟨x, y, hx, hy, he, hm⟩
  rw [SetLike.mem_coe, Subgroup.mem_comap]
  apply Subgroup.subset_closure
  have hy0 : (y : K) ≠ 0 := by
    intro h
    apply hy
    have : y = 0 := by exact_mod_cast h
    rw [this]
    exact zero_mem _
  have hxv : v.valuation K (x : K) = 1 := by
    rw [valuationEqIntValuation_3]
    exact intValuation_eq_one_iff.mpr hx
  have hyv : v.valuation K (y : K) = 1 := by
    rw [valuationEqIntValuation_3]
    exact intValuation_eq_one_iff.mpr hy
  have hxy : v.valuation K ((x : K) - (y : K)) ≤ WithZero.exp (-(k : ℤ)) := by
    have : ((x : K) - (y : K)) = ((x - y : 𝓞 K) : K) := by push_cast; ring
    rw [this, valuationEqIntValuation_3]
    exact (intValuation_le_pow_iff_mem v _ k).mpr hm
  have haK : (a : K) = (x : K) / (y : K) := by
    rw [eq_div_iff hy0]
    exact he
  refine ⟨?_, ?_⟩
  · rw [Units.coe_map, MonoidHom.coe_coe, valuedEqValuation, haK, map_div₀, hxv, hyv, div_one]
  · rw [Units.coe_map, MonoidHom.coe_coe, multiplicativeEqWithZero]
    have h1 : algebraMap K (v.adicCompletion K) (a : K) - 1 =
        algebraMap K (v.adicCompletion K) ((a : K) - 1) := by
      rw [map_sub, map_one]
    have h2 : (a : K) - 1 = ((x : K) - (y : K)) / (y : K) := by
      rw [haK]
      field_simp
    rw [h1, valuedEqValuation, h2, map_div₀, hyv, div_one]
    exact hxy
private lemma unitsMembership (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (k : ℕ)
    (x : (v.adicCompletion K)ˣ) :
    ∃ a : Kˣ, (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) a)⁻¹ * x ∈
      hqAdicSub_3 K v k := by
  obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  have hx0 : (x : v.adicCompletion K) ≠ 0 := x.ne_zero
  have hValuedDistinct : Valued.v (x : v.adicCompletion K) ≠ 0 := by
    rwa [ne_eq, Valuation.zero_iff]
  set z : v.adicCompletion K := (x : v.adicCompletion K) * algebraMap K (v.adicCompletion K) ((π : K) ^ k)
    with hz
  have hzvImpl : Valued.v z = Valued.v (x : v.adicCompletion K) * WithZero.exp (-(k : ℤ)) := by
    rw [hz, Valuation.map_mul, valuedEqValuation, map_pow, valuationEqIntValuation_3, hπ, ← WithZero.exp_nsmul]
    congr 2
    simp
  have hz0Impl : Valued.v z ≠ 0 := by
    rw [hzvImpl]
    exact mul_ne_zero hValuedDistinct (by simp)
  have hs : {y : v.adicCompletion K | Valued.v (y - x) < Valued.v z} ∈ nhds (x : v.adicCompletion K) := by
    rw [Valued.mem_nhds]
    refine ⟨Units.mk0 (Valued.v.restrict z) (by simpa using hz0Impl), fun y hy => ?_⟩
    exact (Valuation.restrict_lt_iff _).mp hy
  obtain ⟨_, hy, a, rfl⟩ := mem_closure_iff_nhds.mp (denseRange_algebraMap K v (x : v.adicCompletion K)) _ hs
  have hy' : Valued.v (algebraMap K (v.adicCompletion K) a - x) <
      Valued.v (x : v.adicCompletion K) * WithZero.exp (-(k : ℤ)) := by
    rw [← hzvImpl]
    exact hy
  have hexpImpl : WithZero.exp (-(k : ℤ)) ≤ (1 : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  have hlt : Valued.v (algebraMap K (v.adicCompletion K) a - x) < Valued.v (x : v.adicCompletion K) :=
    lt_of_lt_of_le hy' (mul_le_of_le_one_right' hexpImpl)
  have hav : Valued.v (algebraMap K (v.adicCompletion K) a) = Valued.v (x : v.adicCompletion K) :=
    Valuation.map_eq_of_sub_lt _ hlt
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, Valuation.map_zero] at hav
    exact hValuedDistinct hav.symm
  have hA0Impl : algebraMap K (v.adicCompletion K) a ≠ 0 := by
    rw [ne_eq, map_eq_zero]
    exact ha0
  refine ⟨Units.mk0 a ha0, Subgroup.subset_closure ⟨?_, ?_⟩⟩
  · rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_coe, Units.val_mk0,
      Valuation.map_mul, map_inv₀, hav, inv_mul_cancel₀ hValuedDistinct]
  · rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_coe, Units.val_mk0,
      multiplicativeEqWithZero]
    have h1 : (algebraMap K (v.adicCompletion K) a)⁻¹ * (x : v.adicCompletion K) - 1 =
        (algebraMap K (v.adicCompletion K) a)⁻¹ * ((x : v.adicCompletion K) - algebraMap K (v.adicCompletion K) a) := by
      field_simp
    rw [h1, Valuation.map_mul, map_inv₀, hav, Valuation.map_sub_swap]
    rw [inv_mul_le_iff₀ (zero_lt_iff.mpr hValuedDistinct)]
    exact hy'.le
private lemma finrankMemSubgroup (u : Kˣ) : u ^ Module.finrank K M ∈ hqGrp_48 K M :=
  ⟨Units.map (algebraMap K M : K →* M) u, Units.ext (by simp [Algebra.norm_algebraMap])⟩
private lemma localIndexNeZero (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (k : ℕ) :
    localIndexImpl K M v.asIdeal k ≠ 0 := by
  classical
  obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  have hValueNeZero : (π : K) ≠ 0 := by
    intro h
    have h' : π = 0 := by exact_mod_cast h
    rw [h', map_zero] at hπ
    exact WithZero.zero_ne_coe hπ
  set adicCompletionInProof_2 : Kˣ := Units.mk0 (π : K) hValueNeZero with hVMembership_2
  set n := Module.finrank K M with hn
  have hnpos : 0 < n := Module.finrank_pos
  set I : Ideal (𝓞 K) := v.asIdeal ^ (k + 1) with hI
  have hI0 : I ≠ ⊥ := pow_ne_zero _ v.ne_bot
  have : Finite (𝓞 K ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI0
  have hSurjectiveEqIdeal_2 : Function.Surjective (Ideal.Quotient.mk I) := Ideal.Quotient.mk_surjective
  set rep := Function.surjInv hSurjectiveEqIdeal_2 with repSurjInv
  have hrep : ∀ q, Ideal.Quotient.mk I (rep q) = q := Function.surjInv_eq hSurjectiveEqIdeal_2
  let g : Fin n × (𝓞 K ⧸ I) × (𝓞 K ⧸ I) → Kˣ ⧸ (hqGrp_20 K v.asIdeal k ⊔ hqGrp_48 K M) := fun t =>
    if h : ((rep t.2.1 : 𝓞 K) : K) ≠ 0 ∧ ((rep t.2.2 : 𝓞 K) : K) ≠ 0 then
      ((adicCompletionInProof_2 ^ (t.1 : ℕ) * Units.mk0 (((rep t.2.1 : 𝓞 K) : K) / ((rep t.2.2 : 𝓞 K) : K))
        (div_ne_zero h.1 h.2) : Kˣ) : Kˣ ⧸ (hqGrp_20 K v.asIdeal k ⊔ hqGrp_48 K M))
    else 1
  have hIp : I ≤ v.asIdeal := Ideal.pow_le_self (Nat.succ_ne_zero k)
  have hIk : I ≤ v.asIdeal ^ k := Ideal.pow_le_pow_right (Nat.le_succ k)
  have hne0 : ∀ r : 𝓞 K, r ∉ v.asIdeal → (r : K) ≠ 0 := by
    intro r hr h
    apply hr
    have : r = 0 := by exact_mod_cast h
    rw [this]
    exact zero_mem _
  have hg : Function.Surjective g := by
    intro c
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
    have hav : v.valuation K (a : K) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]
      exact a.ne_zero
    set z := WithZero.log (v.valuation K (a : K)) with hz
    set b : Kˣ := a * adicCompletionInProof_2 ^ z with hb
    have hValuationLtOne : v.valuation K (adicCompletionInProof_2 : K) = WithZero.exp (-1 : ℤ) := by
      rw [hVMembership_2, Units.val_mk0, valuationEqIntValuation_3, hπ]
    have hbv : v.valuation K (b : K) = 1 := by
      rw [hb, Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hValuationLtOne,
        ← WithZero.exp_log hav, ← hz, ← WithZero.exp_zsmul, ← WithZero.exp_add]
      simp
    obtain ⟨m, d, hmdImpl⟩ := exists_primeCompl_mul_eq_of_integer v (b : K) hbv.le
    have hd : (d : 𝓞 K) ∉ v.asIdeal := d.2
    have hFinrankEqBy_4 : (b : K) * ((d : 𝓞 K) : K) = ((m : 𝓞 K) : K) := hmdImpl
    have hm : m ∉ v.asIdeal := by
      rw [← intValuation_eq_one_iff, ← valuationEqIntValuation_3, ← hFinrankEqBy_4, map_mul, hbv, one_mul,
        valuationEqIntValuation_3, intValuation_eq_one_iff]
      exact hd
    have h1 : rep (Ideal.Quotient.mk I m) - m ∈ I := Ideal.Quotient.eq.mp (hrep _)
    have h2 : rep (Ideal.Quotient.mk I (d : 𝓞 K)) - (d : 𝓞 K) ∈ I := Ideal.Quotient.eq.mp (hrep _)
    have hr1 : rep (Ideal.Quotient.mk I m) ∉ v.asIdeal := by
      intro h
      apply hm
      have := sub_mem h (hIp h1)
      simpa using this
    have hr2Impl : rep (Ideal.Quotient.mk I (d : 𝓞 K)) ∉ v.asIdeal := by
      intro h
      apply hd
      have := sub_mem h (hIp h2)
      simpa using this
    set i : ℤ := (-z) % (n : ℤ) with hi
    set q : ℤ := (-z) / (n : ℤ) with hq
    have hi0Impl : 0 ≤ i := Int.emod_nonneg _ (by exact_mod_cast hnpos.ne')
    have hinImpl : i < n := Int.emod_lt_of_pos _ (by exact_mod_cast hnpos)
    refine ⟨(⟨i.toNat, by omega⟩, Ideal.Quotient.mk I m, Ideal.Quotient.mk I (d : 𝓞 K)), ?_⟩
    dsimp only [g]
    split_ifs with hc
    swap
    · exact absurd ⟨hne0 _ hr1, hne0 _ hr2Impl⟩ hc
    rw [QuotientGroup.eq]
    set r1 := rep (Ideal.Quotient.mk I m) with repIdeal_2
    set r2 := rep (Ideal.Quotient.mk I (d : 𝓞 K)) with repIdeal_3
    set w : Kˣ := Units.mk0 ((r1 : K) / (r2 : K)) (div_ne_zero hc.1 hc.2) with hw
    have ha : a = adicCompletionInProof_2 ^ (i.toNat : ℕ) * b * (adicCompletionInProof_2 ^ q) ^ n := by
      have e1 : a = b * adicCompletionInProof_2 ^ (-z) := by
        rw [hb, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
      have e2 : (adicCompletionInProof_2 ^ (i.toNat : ℕ) : Kˣ) = adicCompletionInProof_2 ^ i := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hi0Impl]
      have e3Impl : adicCompletionInProof_2 ^ (-z) = adicCompletionInProof_2 ^ i * (adicCompletionInProof_2 ^ q) ^ n := by
        rw [← zpow_natCast (adicCompletionInProof_2 ^ q), ← zpow_mul, ← zpow_add]
        congr 1
        have := Int.emod_add_mul_ediv (-z) (n : ℤ)
        rw [← hi, ← hq] at this
        linarith
      rw [e2, e1, e3Impl, ← mul_assoc, mul_comm b]
    have hwb : w⁻¹ * b ∈ hqGrp_20 K v.asIdeal k := by
      apply Subgroup.subset_closure
      refine ⟨m * r2, (d : 𝓞 K) * r1, ?_, ?_, ?_, ?_⟩
      · exact fun h => (Ideal.IsPrime.mem_or_mem v.isPrime h).elim hm hr2Impl
      · exact fun h => (Ideal.IsPrime.mem_or_mem v.isPrime h).elim hd hr1
      · rw [Units.val_mul, Units.val_inv_eq_inv_val, hw, Units.val_mk0]
        push_cast
        have hAdicCompletion := hc.1
        have hAdicCompletion_2 := hc.2
        field_simp
        linear_combination hFinrankEqBy_4
      · have e : m * r2 - (d : 𝓞 K) * r1 = m * (r2 - (d : 𝓞 K)) - (d : 𝓞 K) * (r1 - m) := by ring
        rw [e]
        exact hIk (sub_mem (Ideal.mul_mem_left _ _ h2) (Ideal.mul_mem_left _ _ h1))
    have hgoal : (adicCompletionInProof_2 ^ (i.toNat : ℕ) * w)⁻¹ * a = (w⁻¹ * b) * (adicCompletionInProof_2 ^ q) ^ n := by
      rw [ha]
      group
    rw [hgoal]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hwb)
      (Subgroup.mem_sup_right (finrankMemSubgroup (adicCompletionInProof_2 ^ q)))
  have : Finite (Kˣ ⧸ (hqGrp_20 K v.asIdeal k ⊔ hqGrp_48 K M)) := Finite.of_surjective g hg
  exact Subgroup.index_ne_zero_of_finite
theorem indexNeZero (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (k : ℕ)
    (H : Subgroup (v.adicCompletion K)ˣ)
    (hH : ∀ y : Mˣ, Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K)
      (Units.map (Algebra.norm K : M →* K) y) ∈ H) :
    (hqAdicSub_3 K v k ⊔ H).index ≤ localIndexImpl K M v.asIdeal k ∧ localIndexImpl K M v.asIdeal k ≠ 0 := by
  classical
  have hφ : Function.Surjective ((QuotientGroup.mk' (hqAdicSub_3 K v k ⊔ H)).comp
      (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K))) := by
    intro c
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨a, ha⟩ := unitsMembership v k x
    refine ⟨a, ?_⟩
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    exact Subgroup.mem_sup_left ha
  have hle : hqGrp_20 K v.asIdeal k ⊔ hqGrp_48 K M ≤ ((QuotientGroup.mk' (hqAdicSub_3 K v k ⊔ H)).comp
      (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K))).ker := by
    rw [sup_le_iff]
    constructor
    · intro a ha
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact Subgroup.mem_sup_left (subgroupLeComap_2 v k ha)
    · rintro _ ⟨y, rfl⟩
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact Subgroup.mem_sup_right (hH y)
  have hkerImpl : ((QuotientGroup.mk' (hqAdicSub_3 K v k ⊔ H)).comp
      (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K))).ker.index =
      (hqAdicSub_3 K v k ⊔ H).index := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hφ, Subgroup.card_top]
    rfl
  have hNeInProof := localIndexNeZero (M := M) v k
  refine ⟨?_, hNeInProof⟩
  rw [← hkerImpl]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hNeInProof) (Subgroup.index_dvd_of_le hle)
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/FinrankLeLocalIndex.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private theorem idealEqInertiaDegIn (p : Ideal (𝓞 K)) [hp : p.IsMaximal] (I : Ideal (𝓞 M))
    (hI : I ≠ ⊥) : ∃ (m : ℕ) (J : Ideal (𝓞 K)),
      Ideal.relNorm (𝓞 K) I = p ^ (p.inertiaDegIn (𝓞 M) * m) * J ∧ ¬ J ≤ p := by
  rw [← Ideal.prod_normalizedFactors_eq_self hI]
  refine Multiset.prod_induction (fun I => ∃ (m : ℕ) (J : Ideal (𝓞 K)),
      Ideal.relNorm (𝓞 K) I = p ^ (p.inertiaDegIn (𝓞 M) * m) * J ∧ ¬ J ≤ p) _ ?_ ?_ ?_
  · rintro a b ⟨m₁, J₁, h₁, n₁⟩ ⟨m₂, J₂, h₂, n₂⟩
    refine ⟨m₁ + m₂, J₁ * J₂, ?_, ?_⟩
    · rw [map_mul, h₁, h₂, mul_add, pow_add]
      ring
    · intro h
      rcases hp.isPrime.mul_le.mp h with h | h
      · exact n₁ h
      · exact n₂ h
  · refine ⟨0, 1, ?_, ?_⟩
    · simp
    · rw [Ideal.one_eq_top, top_le_iff]
      exact hp.ne_top
  · intro Q hQ
    have hQ' : Q ≠ ⊥ := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hQ
    rw [Ideal.mem_normalizedFactors_iff hI] at hQ
    have : Q.IsPrime := hQ.1
    have : Q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hQ' hQ.1
    have hSubringGtMvPolynomial : (Q.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under (𝓞 K) Q
    rw [Ideal.relNorm_eq_pow_of_isMaximal Q (Q.under (𝓞 K))]
    by_cases hP : Q.under (𝓞 K) = p
    · have : Q.LiesOver p := ⟨hP.symm⟩
      refine ⟨1, 1, ?_, ?_⟩
      · rw [Ideal.inertiaDegIn_eq_inertiaDeg p Q Gal(M/K), hP]
        simp
      · rw [Ideal.one_eq_top, top_le_iff]
        exact hp.ne_top
    · refine ⟨0, Q.under (𝓞 K) ^ Q.inertiaDeg (𝓞 K), by simp, ?_⟩
      intro h
      exact hP (hSubringGtMvPolynomial.eq_of_le hp.ne_top (hp.isPrime.le_of_pow_le h))
private theorem intValuationEqWithZero (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (c : 𝓞 K)
    (k : ℕ) (J : Ideal (𝓞 K)) (hc : Ideal.span {c} = v.asIdeal ^ k * J) (hJImpl : ¬ J ≤ v.asIdeal) :
    v.intValuation c = WithZero.exp (-(k : ℤ)) := by
  apply le_antisymm
  · rw [IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_dvd, hc]
    exact dvd_mul_right _ _
  · rw [IsDedekindDomain.HeightOneSpectrum.exp_le_intValuation_iff_emultiplicity_le, hc,
      emultiplicity_mul (Ideal.prime_of_isPrime v.ne_bot v.isPrime),
      emultiplicity_pow_self_of_prime (Ideal.prime_of_isPrime v.ne_bot v.isPrime),
      emultiplicity_eq_zero.mpr (fun h => hJImpl (Ideal.le_of_dvd h))]
    simp
private noncomputable def multiplicativeZMod (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (f : ℕ) :
    Kˣ →* Multiplicative (ZMod f) :=
  MonoidHom.mk' (fun x => Multiplicative.ofAdd (((v.valuation K (x : K)).log : ℤ) : ZMod f))
    (by
      intro x y
      have hx : v.valuation K (x : K) ≠ 0 := (Valuation.ne_zero_iff _).2 x.ne_zero
      have hy : v.valuation K (y : K) ≠ 0 := (Valuation.ne_zero_iff _).2 y.ne_zero
      simp only [Units.val_mul, map_mul, WithZero.log_mul hx hy, Int.cast_add, ofAdd_add])
private theorem surjectiveMultiplicativeZMod (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (f : ℕ) :
    Function.Surjective (multiplicativeZMod v f) := by
  intro z
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective (Multiplicative.toAdd z)
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  have hValueNeZero : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.zero_ne_coe hπ
  refine ⟨(Units.mk0 π hValueNeZero) ^ (-m), ?_⟩
  rw [map_zpow]
  have h1 : multiplicativeZMod v f (Units.mk0 π hValueNeZero) = Multiplicative.ofAdd ((-1 : ℤ) : ZMod f) := by
    simp [multiplicativeZMod, hπ, WithZero.log_exp]
  rw [h1, ← ofAdd_zsmul]
  apply Multiplicative.toAdd.injective
  simp [← hm]
private theorem multiplicativeZModEqF (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (f : ℕ)
    (hf : f ≠ 0) : (multiplicativeZMod v f).ker.index = f := by
  have : NeZero f := ⟨hf⟩
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (surjectiveMultiplicativeZMod v f), Subgroup.card_top,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
private theorem inertiaDegInNeZero (p : Ideal (𝓞 K)) [hp : p.IsMaximal] (hNeInProof : p ≠ ⊥)
    (c : 𝓞 M) (hc : c ≠ 0) :
    ((p.inertiaDegIn (𝓞 M) : ℕ) : ℤ) ∣ ((⟨p, hp.isPrime, hNeInProof⟩ : IsDedekindDomain.HeightOneSpectrum
      (𝓞 K)).valuation K (Algebra.norm K (algebraMap (𝓞 M) M c))).log ∧
      ((⟨p, hp.isPrime, hNeInProof⟩ : IsDedekindDomain.HeightOneSpectrum
      (𝓞 K)).valuation K (Algebra.norm K (algebraMap (𝓞 M) M c))) ≠ 0 := by
  set v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨p, hp.isPrime, hNeInProof⟩
  have hspanImpl : Ideal.span {c} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hc
  obtain ⟨m, J, hJImpl, hJpImpl⟩ := idealEqInertiaDegIn (M := M) p (Ideal.span {c}) hspanImpl
  rw [Ideal.relNorm_singleton] at hJImpl
  have hvalImpl := intValuationEqWithZero v _ _ J hJImpl hJpImpl
  rw [← Algebra.algebraMap_intNorm (A := 𝓞 K) (B := 𝓞 M),
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, hvalImpl, WithZero.log_exp]
  refine ⟨⟨-(m : ℤ), by push_cast; ring⟩, WithZero.coe_ne_zero⟩
theorem finrankLeLocalIndex (p : Ideal (𝓞 K)) (hp : p.IsMaximal)
    (hunr : ¬ IdealIsMaximalCondition K M p) (k : ℕ) :
    Module.finrank K M / cardIdeal K M p ≤ localIndexImpl K M p k := by
  have hNeInProof : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
  set v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨p, hp.isPrime, hNeInProof⟩ with hvImpl
  set f := p.inertiaDegIn (𝓞 M) with hfdefImpl
  have hf : f ≠ 0 := Ideal.inertiaDegIn_ne_zero Gal(M/K) (p := p)
  have hnum : cardIdeal K M p = (p.primesOver (𝓞 M)).ncard := by
    rw [cardIdeal, ← Nat.card_coe_set_eq]
    refine Nat.card_congr (Equiv.subtypeEquivRight (fun Q => ?_))
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1.isPrime, ⟨h2.symm⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Ideal.IsMaximal.of_liesOver_isMaximal Q p, h2.over.symm⟩
  have he : p.ramificationIdxIn (𝓞 M) = 1 := by
    obtain ⟨Q⟩ : Nonempty (p.primesOver (𝓞 M)) := inferInstance
    have := Q.2.1
    have := Q.2.2
    have : Q.1.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q.1 p
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx p Q.1 Gal(M/K)]
    apply (DeductionImpl.IicPrimeCardCondition.inertiaIffRamificationIdx (K := K)).mp
    by_contra h
    exact hunr ⟨Q.1, inferInstance, Q.2.2.over.symm, h⟩
  have hIdealIdentity_16 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p (𝓞 M) Gal(M/K)
  rw [he, one_mul, IsGalois.card_aut_eq_finrank] at hIdealIdentity_16
  have hg := IsDedekindDomain.primesOver_ncard_ne_zero p (𝓞 M)
  have hdivImpl : Module.finrank K M / cardIdeal K M p = f := by
    rw [hnum, ← hIdealIdentity_16, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hg)]
  rw [hdivImpl]
  have h0 : localIndexImpl K M p k ≠ 0 :=
    (indexNeZero (M := M) v k ⊤ (fun _ => Subgroup.mem_top _)).2
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero h0)
  have hle : hqGrp_20 K p k ⊔ hqGrp_48 K M ≤ (multiplicativeZMod v f).ker := by
    refine sup_le ?_ ?_
    · rw [hqGrp_20, Subgroup.closure_le]
      rintro a ⟨x, y, hx, hy, hxy, -⟩
      have hvx : v.valuation K (algebraMap (𝓞 K) K x) = 1 :=
        by
        rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
        exact IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr hx
      have hvy : v.valuation K (algebraMap (𝓞 K) K y) = 1 :=
        by
        rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
        exact IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr hy
      have ha : v.valuation K (a : K) = 1 := by
        have := congrArg (v.valuation K) hxy
        rw [map_mul] at this
        have e1 : v.valuation K (x : K) = 1 := hvx
        have e2 : v.valuation K (y : K) = 1 := hvy
        rw [e1, e2, mul_one] at this
        exact this
      show multiplicativeZMod v f a = 1
      simp [multiplicativeZMod, ha]
    · rintro _ ⟨y, rfl⟩
      show multiplicativeZMod v f _ = 1
      obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (𝓞 M) (y : M)
      have hb0Impl : b ≠ 0 := nonZeroDivisors.ne_zero hb
      have hbMImpl : algebraMap (𝓞 M) M b ≠ 0 := by
        simpa using hb0Impl
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [map_zero, zero_div] at hab
        exact y.ne_zero hab.symm
      have hyb : (y : M) * algebraMap (𝓞 M) M b = algebraMap (𝓞 M) M a := by
        rw [← hab, div_mul_cancel₀ _ hbMImpl]
      have hN := congrArg (fun t => v.valuation K (Algebra.norm K t)) hyb
      simp only [map_mul] at hN
      obtain ⟨uniformPointsSucc, sumLeMul⟩ := inertiaDegInNeZero (M := M) p hNeInProof a ha0
      obtain ⟨dbImpl, nb⟩ := inertiaDegInNeZero (M := M) p hNeInProof b hb0Impl
      have hny : v.valuation K (Algebra.norm K (y : M)) ≠ 0 := by
        intro h
        rw [h, zero_mul] at hN
        exact sumLeMul hN.symm
      have differentiableOnEqExp := congrArg WithZero.log hN
      rw [WithZero.log_mul hny nb] at differentiableOnEqExp
      have hd : (f : ℤ) ∣ (v.valuation K (Algebra.norm K (y : M))).log := by
        have : (v.valuation K (Algebra.norm K (y : M))).log =
            (v.valuation K (Algebra.norm K (algebraMap (𝓞 M) M a))).log -
            (v.valuation K (Algebra.norm K (algebraMap (𝓞 M) M b))).log := by
          rw [← differentiableOnEqExp]
          ring
        rw [this]
        exact dvd_sub uniformPointsSucc dbImpl
      simp only [multiplicativeZMod, MonoidHom.mk'_apply, Units.coe_map, MonoidHom.coe_coe]
      rw [← ofAdd_zero]
      congr 1
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ f).mpr hd
  have := Subgroup.index_dvd_of_le hle
  rw [multiplicativeZModEqF v f hf] at this
  exact this
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/ArithmeticAction.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
variable (K M F : Type*) [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]
noncomputable def adicAct (τ : M ≃ₐ[K] M) : F ⊗[K] M →ₐ[F] F ⊗[K] M :=
  Algebra.TensorProduct.map (AlgHom.id F F) τ.toAlgHom
noncomputable def unitAct (τ : M ≃ₐ[K] M) : (F ⊗[K] M)ˣ →* (F ⊗[K] M)ˣ :=
  Units.map (adicAct K M F τ).toMonoidHom
noncomputable def idealEqLog [FiniteDimensional K M] (x : F ⊗[K] M) : F ⊗[K] M :=
  ∏ τ : M ≃ₐ[K] M, adicAct K M F τ x
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/SubgroupAdicCompletion2.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
def zwPow (j : ℤ) : WithZero (Multiplicative ℤ) :=
  ((Multiplicative.ofAdd (-j) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))
noncomputable def wpInv (α : M) (j : ℤ) : AddSubgroup (v.adicCompletion K ⊗[K] M) :=
  AddSubgroup.closure {x | ∃ (c : v.adicCompletion K) (τ : Gal(M/K)), Valued.v c ≤ zwPow j ∧
    x = c ⊗ₜ[K] τ α}
noncomputable def hqAdicSub (α : M) (j : ℤ) : Subgroup (v.adicCompletion K ⊗[K] M)ˣ :=
  Subgroup.closure {u | (u : v.adicCompletion K ⊗[K] M) - 1 ∈ wpInv K M v α j}
noncomputable def hqAdicSub_2 [FiniteDimensional K M] : Subgroup (v.adicCompletion K)ˣ :=
  Subgroup.closure {x | ∃ u : (v.adicCompletion K ⊗[K] M)ˣ,
    algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) x =
      idealEqLog K M (v.adicCompletion K) u}
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/ArithmeticActionIdentity.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
variable {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]
theorem arithmeticActionIdentity_27 (τ : M ≃ₐ[K] M) (c : F) (m : M) :
    adicAct K M F τ (c ⊗ₜ[K] m) = c ⊗ₜ[K] τ m := by
  simp [adicAct, Algebra.TensorProduct.map_tmul]
theorem arithmeticActionEqEval (x : F ⊗[K] M) : adicAct K M F 1 x = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul c m => rw [arithmeticActionIdentity_27]; rfl
  | add x y hx hy => rw [map_add, hx, hy]
theorem arithmeticActionIdentity (τ τ' : M ≃ₐ[K] M) (x : F ⊗[K] M) :
    adicAct K M F (τ * τ') x = adicAct K M F τ (adicAct K M F τ' x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c m => rw [arithmeticActionIdentity_27, arithmeticActionIdentity_27, arithmeticActionIdentity_27, AlgEquiv.mul_apply]
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]
theorem arithmeticActionEqAlgebraMap (τ : M ≃ₐ[K] M) (c : F) :
    adicAct K M F τ (algebraMap F (F ⊗[K] M) c) = algebraMap F (F ⊗[K] M) c :=
  (adicAct K M F τ).commutes c
theorem mulIdentity_646 (τ τ' : M ≃ₐ[K] M) (x : (F ⊗[K] M)ˣ) :
    unitAct K M F (τ * τ') x = unitAct K M F τ (unitAct K M F τ' x) := by
  exact Units.ext (arithmeticActionIdentity τ τ' (x : F ⊗[K] M))
theorem arithmeticActionIdentity_30 (τ : M ≃ₐ[K] M) (i : ℕ) (x : F ⊗[K] M) :
    adicAct K M F (τ ^ i) x = (adicAct K M F τ)^[i] x := by
  induction i generalizing x with
  | zero => rw [pow_zero, arithmeticActionEqEval, Function.iterate_zero, id]
  | succ i ih => rw [pow_succ, arithmeticActionIdentity, ih, Function.iterate_succ_apply]
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/XEqZero.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
private lemma adicCompletionIdentity_3 (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (c : v.adicCompletion K) (m : M) :
    c ⊗ₜ[K] m = c • ((1 : v.adicCompletion K) ⊗ₜ[K] m) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
private lemma unfoldWithZeroLe_6 (i j : ℤ) (h : i ≤ j) : zwPow j ≤ zwPow i := by
  unfold zwPow
  exact WithZero.coe_le_coe.2 (Multiplicative.ofAdd_le.2 (neg_le_neg h))
private lemma addEqMul_80 (i j : ℤ) : zwPow (i + j) = zwPow i * zwPow j := by
  unfold zwPow
  rw [← WithZero.coe_mul, ← ofAdd_add, neg_add]
private lemma aEqZero_52 (a : WithZero (Multiplicative ℤ)) (h : ∀ j : ℤ, a ≤ zwPow j) :
    a = 0 := by
  by_contra ha
  obtain ⟨b, rfl⟩ := nonzeroWithZeroLift ha
  have hb := h (-(Multiplicative.toAdd b) + 1)
  unfold zwPow at hb
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, toAdd_ofAdd] at hb
  omega
theorem adicCompletionIffValued (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) :
    ∃ B : Module.Basis Gal(M/K) (v.adicCompletion K) (v.adicCompletion K ⊗[K] M),
      (∀ τ, B τ = 1 ⊗ₜ[K] τ α) ∧ ∀ (j : ℤ) (x : (v.adicCompletion K ⊗[K] M)),
        x ∈ wpInv K M v α j ↔ ∀ τ, Valued.v (B.repr x τ) ≤ zwPow j := by
  classical
  have hcard : Fintype.card Gal(M/K) = Module.finrank K M := by
    rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank K M
  let b := basisOfLinearIndependentOfCardEqFinrank hα hcard
  let B := Algebra.TensorProduct.basis (v.adicCompletion K) b
  have hB : ∀ τ, B τ = 1 ⊗ₜ[K] τ α := fun τ => by
    simp [B, b, Algebra.TensorProduct.basis_apply, coe_basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨B, hB, fun j x => ?_⟩
  have hrepr : ∀ (c : v.adicCompletion K) τ, B.repr (c ⊗ₜ[K] τ α) = Finsupp.single τ c := by
    intro c τ
    rw [adicCompletionIdentity_3 K M v, ← hB, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one]
  constructor
  · intro hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨c, τ, hc, rfl⟩ := hy
      intro σ
      rw [hrepr, Finsupp.single_apply]
      split_ifs
      · exact hc
      · simp
    | zero => intro σ; simp
    | add y z _ _ hy hz =>
      intro σ
      rw [map_add, Finsupp.add_apply]
      exact (Valuation.map_add _ _ _).trans (max_le (hy σ) (hz σ))
    | neg y _ hy =>
      intro σ
      rw [map_neg, Finsupp.neg_apply, Valuation.map_neg]
      exact hy σ
  · intro hx
    rw [← B.sum_repr x]
    refine AddSubgroup.sum_mem _ fun τ _ => ?_
    apply AddSubgroup.subset_closure
    refine ⟨B.repr x τ, τ, hx τ, ?_⟩
    rw [hB, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
theorem arithmeticActionMembership_5 (α : M) (σ : Gal(M/K)) (j : ℤ) (x : (v.adicCompletion K ⊗[K] M))
    (hx : x ∈ wpInv K M v α j) : adicAct K M (v.adicCompletion K) σ x ∈ wpInv K M v α j := by
  unfold wpInv at hx ⊢
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨c, τ, hc, rfl⟩ := hy
    rw [arithmeticActionIdentity_27]
    exact AddSubgroup.subset_closure ⟨c, σ * τ, hc, by rw [AlgEquiv.mul_apply]⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | neg y _ hy => rw [map_neg]; exact neg_mem hy
theorem unfoldAddSubgroupLe (α : M) {i j : ℤ} (h : i ≤ j) : wpInv K M v α j ≤ wpInv K M v α i := by
  unfold wpInv
  refine AddSubgroup.closure_mono ?_
  rintro y ⟨c, τ, hc, rfl⟩
  exact ⟨c, τ, hc.trans (unfoldWithZeroLe_6 i j h), rfl⟩
theorem imageMembership (α : M) (i j : ℤ) (c : v.adicCompletion K) (hc : Valued.v c ≤ zwPow i)
    (x : (v.adicCompletion K ⊗[K] M)) (hx : x ∈ wpInv K M v α j) : c • x ∈ wpInv K M v α (i + j) := by
  unfold wpInv at hx ⊢
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨d, τ, hd, rfl⟩ := hy
    refine AddSubgroup.subset_closure ⟨c * d, τ, ?_, ?_⟩
    · rw [Valuation.map_mul, addEqMul_80]
      exact mul_le_mul' hc hd
    · rw [TensorProduct.smul_tmul', smul_eq_mul]
  | zero => rw [smul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
  | neg y _ hy => rw [smul_neg]; exact neg_mem hy
theorem xEqZero_26 (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α)
    (x : (v.adicCompletion K ⊗[K] M)) (hx : ∀ j, x ∈ wpInv K M v α j) : x = 0 := by
  obtain ⟨B, -, hB⟩ := adicCompletionIffValued (v := v) α hα
  have h : ∀ τ, B.repr x τ = 0 := fun τ =>
    (Valuation.zero_iff _).1 (aEqZero_52 _ fun j => (hB j x).1 (hx j) τ)
  rw [← B.sum_repr x]
  simp [h]
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/ValuedLeMultiplicative.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable {K : Type} [Field K] [NumberField K]
private theorem multiplicativeBound (r k : ℕ) (hrk : r ≤ k) :
    ((Multiplicative.ofAdd (-(k : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) ≤
      ((Multiplicative.ofAdd (-(r : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  omega
private theorem addLeMultiplicative {R : Type*} [Field R] (w : Valuation R (WithZero (Multiplicative ℤ)))
    (c : ℕ → R)
    (hc : ∀ r : ℕ, w (c (r + 1) - c r) ≤ ((Multiplicative.ofAdd (-(r : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)))
    (r k : ℕ) :
    w (c (r + k) - c r) ≤ ((Multiplicative.ofAdd (-(r : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : c (r + (k + 1)) - c r = (c (r + k + 1) - c (r + k)) + (c (r + k) - c r) := by
      rw [← add_assoc]; ring
    rw [e]
    refine (w.map_add _ _).trans (max_le ((hc (r + k)).trans ?_) ih)
    exact multiplicativeBound r (r + k) (by omega)
private theorem isClosedBound_2 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (a : v.adicCompletion K)
    (g : WithZero (Multiplicative ℤ)) :
    IsClosed {x : v.adicCompletion K | Valued.v (x - a) ≤ g} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
  have hNeInProof : Valued.v (x - a) ≠ 0 := (lt_of_le_of_lt (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ g) hx).ne'
  have hn := Valued.locally_const hNeInProof
  have hpre : (fun y => y - a) ⁻¹' {y | Valued.v y = Valued.v (x - a)} ∈ nhds x :=
    (continuous_sub_right a).continuousAt.preimage_mem_nhds hn
  refine Filter.mem_of_superset hpre ?_
  intro y hy
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hy
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  rw [hy]; exact hx
theorem valuedLeMultiplicative (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (c : ℕ → v.adicCompletion K)
    (hc : ∀ r : ℕ, Valued.v (c (r + 1) - c r) ≤ ((Multiplicative.ofAdd (-(r : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))) :
    ∃ s : v.adicCompletion K, ∀ r : ℕ, Valued.v (s - c r) ≤ ((Multiplicative.ofAdd (-(r : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  have rangeEqSub := addLeMultiplicative (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ))) c hc
  have hcs : CauchySeq c := by
    rw [(Valued.hasBasis_uniformity (v.adicCompletion K) (WithZero (Multiplicative ℤ))).cauchySeq_iff]
    intro γ _
    have hγ : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 := by
      intro h
      apply γ.ne_zero
      apply MonoidWithZeroHom.ValueGroup₀.embedding_injective
      rw [h, map_zero]
    obtain ⟨a, ha⟩ := nonzeroWithZeroLift hγ
    refine ⟨(-(Multiplicative.toAdd a)).toNat + 1, fun m hm n hn => ?_⟩
    simp only [Set.mem_ofPred_eq]
    rw [Valuation.restrict_lt_iff_lt_embedding, ← ha]
    set r := (-(Multiplicative.toAdd a)).toNat + 1 with hr
    have h1 : Valued.v (c n - c m) ≤ ((Multiplicative.ofAdd (-(r : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
      have e : c n - c m = (c n - c r) - (c m - c r) := by ring
      rw [e]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; exact rangeEqSub r k
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm; exact rangeEqSub r k
    refine lt_of_le_of_lt h1 ?_
    rw [WithZero.coe_lt_coe, ← ofAdd_toAdd a, Multiplicative.ofAdd_lt]
    omega
  obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨s, fun r => ?_⟩
  have hclImpl := isClosedBound_2 v (c r) ((Multiplicative.ofAdd (-(r : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))
  refine hclImpl.mem_of_tendsto hs ?_
  rw [Filter.eventually_atTop]
  refine ⟨r, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact rangeEqSub r k
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/SubMemAdd.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
private theorem valuedLeAdd (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (j : ℤ)
    (c : ℕ → v.adicCompletion K)
    (hc : ∀ r : ℕ, Valued.v (c (r + 1) - c r) ≤ zwPow (j + r)) :
    ∃ s : v.adicCompletion K, ∀ r : ℕ, Valued.v (s - c r) ≤ zwPow (j + r) := by
  obtain ⟨π₀, hπ₀⟩ := IsDedekindDomain.HeightOneSpectrum.valuation_exists_uniformizer K v
  set π : v.adicCompletion K := (π₀ : v.adicCompletion K) with mvPolynomialSubalgebraOpens
  have hπ : Valued.v π = WithZero.exp (-1 : ℤ) := by
    rw [← hπ₀]
    exact IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v π₀
  have hValueNeZero : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hValuationEqOne_3 : ∀ n : ℤ, Valued.v (π ^ n) = WithZero.exp (-n) := by
    intro n
    rw [map_zpow₀, hπ, ← WithZero.exp_zsmul]
    congr 1
    simp
  obtain ⟨s', hs'⟩ := valuedLeMultiplicative v (fun r => π ^ (-j) * c r) (by
    intro r
    rw [← mul_sub, map_mul, hValuationEqOne_3]
    calc WithZero.exp (-(-j)) * Valued.v (c (r + 1) - c r)
        ≤ WithZero.exp (-(-j)) * zwPow (j + r) := by have h := hc r; gcongr
      _ = WithZero.exp (-(r : ℤ)) := by
        rw [zwPow, ← WithZero.exp_eq_coe_ofAdd, ← WithZero.exp_add]
        congr 1
        ring)
  refine ⟨π ^ j * s', fun r => ?_⟩
  have hsplit : π ^ j * s' - c r = π ^ j * (s' - π ^ (-j) * c r) := by
    rw [mul_sub, ← mul_assoc, ← zpow_add₀ hValueNeZero]
    simp
  rw [hsplit, map_mul, hValuationEqOne_3]
  calc WithZero.exp (-j) * Valued.v (s' - π ^ (-j) * c r)
      ≤ WithZero.exp (-j) * WithZero.exp (-(r : ℤ)) := by have h := hs' r; gcongr; exact h
    _ = zwPow (j + r) := by
      rw [zwPow, ← WithZero.exp_eq_coe_ofAdd, ← WithZero.exp_add]
      congr 1
      ring
theorem subMemAdd_2 (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (j : ℤ)
    (a : ℕ → (v.adicCompletion K ⊗[K] M)) (ha : ∀ r : ℕ, a (r + 1) - a r ∈ wpInv K M v α (j + r)) :
    ∃ s : (v.adicCompletion K ⊗[K] M), ∀ r : ℕ, s - a r ∈ wpInv K M v α (j + r) := by
  obtain ⟨B, -, submoduleSpanInProof_52⟩ := adicCompletionIffValued (v := v) α hα
  have hd : ∀ τ : Gal(M/K), ∀ r : ℕ,
      Valued.v (B.repr (a (r + 1)) τ - B.repr (a r) τ) ≤ zwPow (j + r) := by
    intro τ r
    have h := (submoduleSpanInProof_52 _ _).1 (ha r) τ
    rwa [map_sub, Finsupp.sub_apply] at h
  choose s hs using fun τ : Gal(M/K) =>
    valuedLeAdd v j (fun r => B.repr (a r) τ) (hd τ)
  refine ⟨B.equivFun.symm s, fun r => (submoduleSpanInProof_52 _ _).2 fun τ => ?_⟩
  rw [map_sub, Finsupp.sub_apply, ← B.equivFun_apply, LinearEquiv.apply_symm_apply]
  exact hs τ r
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/IsUnit.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
private lemma powMemAdd_7 (α : M) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ wpInv K M v α i → y ∈ wpInv K M v α j →
      x * y ∈ wpInv K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (x : (v.adicCompletion K ⊗[K] M)) (hx : x ∈ wpInv K M v α j) :
    ∀ n : ℕ, (-x) ^ (n + 1) ∈ wpInv K M v α (j + n) := by
  intro n
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have h1 := hmul _ _ _ _ ih ((wpInv K M v α j).neg_mem hx)
    rw [pow_succ]
    refine unfoldAddSubgroupLe (K := K) (M := M) (v := v) α ?_ h1
    push_cast
    omega
private lemma addEqSub_13 (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ wpInv K M v α i → y ∈ wpInv K M v α j →
      x * y ∈ wpInv K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (x : (v.adicCompletion K ⊗[K] M)) (hx : x ∈ wpInv K M v α j) :
    ∃ s : (v.adicCompletion K ⊗[K] M), (1 + x) * s = 1 ∧ s - 1 ∈ wpInv K M v α j := by
  have hp := powMemAdd_7 α c hmul j hj x hx
  have hdiff : ∀ r : ℕ, (∑ i ∈ Finset.range (r + 1 + 1), (-x) ^ i) -
      (∑ i ∈ Finset.range (r + 1), (-x) ^ i) ∈ wpInv K M v α (j + r) := by
    intro r
    rw [Finset.sum_range_succ _ (r + 1)]
    simpa using hp r
  obtain ⟨s, hs⟩ := subMemAdd_2 α hα j (fun r => ∑ i ∈ Finset.range (r + 1), (-x) ^ i) hdiff
  refine ⟨s, ?_, ?_⟩
  · have key : ∀ r : ℕ, (1 + x) * s - 1 ∈ wpInv K M v α (j + r) := by
      intro r
      have hsr := hs r
      have hgeom := mul_neg_geom_sum (-x) (r + 1)
      rw [sub_neg_eq_add] at hgeom
      have hsplit : (1 + x) * s - 1 =
          ((s - ∑ i ∈ Finset.range (r + 1), (-x) ^ i) +
            x * (s - ∑ i ∈ Finset.range (r + 1), (-x) ^ i)) + -((-x) ^ (r + 1)) := by
        have e : (1 + x) * s - 1 = (1 + x) * (s - ∑ i ∈ Finset.range (r + 1), (-x) ^ i) +
            ((1 + x) * ∑ i ∈ Finset.range (r + 1), (-x) ^ i - 1) := by ring
        rw [e, hgeom]
        ring
      rw [hsplit]
      refine add_mem (add_mem hsr ?_) ((wpInv K M v α (j + r)).neg_mem (hp r))
      have h2 := hmul _ _ _ _ hx hsr
      refine unfoldAddSubgroupLe (K := K) (M := M) (v := v) α ?_ h2
      omega
    have h0 : (1 + x) * s - 1 = 0 := by
      refine xEqZero_26 α hα _ ?_
      intro k
      refine unfoldAddSubgroupLe (K := K) (M := M) (v := v) α ?_ (key (k - j).toNat)
      omega
    exact sub_eq_zero.mp h0
  · simpa using hs 0
theorem adicCompletionIff (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ wpInv K M v α i → y ∈ wpInv K M v α j →
      x * y ∈ wpInv K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (u : (v.adicCompletion K ⊗[K] M)ˣ) :
    u ∈ hqAdicSub K M v α j ↔ (u : (v.adicCompletion K ⊗[K] M)) - 1 ∈ wpInv K M v α j := by
  let H : Subgroup (v.adicCompletion K ⊗[K] M)ˣ :=
    { carrier := {u | (u : (v.adicCompletion K ⊗[K] M)) - 1 ∈ wpInv K M v α j}
      mul_mem' := by
        intro a b ha hb
        change ((a : (v.adicCompletion K ⊗[K] M)) - 1) ∈ wpInv K M v α j at ha
        change ((b : (v.adicCompletion K ⊗[K] M)) - 1) ∈ wpInv K M v α j at hb
        change (((a * b : (v.adicCompletion K ⊗[K] M)ˣ) : (v.adicCompletion K ⊗[K] M)) - 1) ∈
          wpInv K M v α j
        have h := hmul _ _ _ _ ha hb
        have e : (((a * b : (v.adicCompletion K ⊗[K] M)ˣ) : (v.adicCompletion K ⊗[K] M)) - 1) =
            ((a : (v.adicCompletion K ⊗[K] M)) - 1) * ((b : (v.adicCompletion K ⊗[K] M)) - 1) +
              ((a : (v.adicCompletion K ⊗[K] M)) - 1) + ((b : (v.adicCompletion K ⊗[K] M)) - 1) := by
          rw [Units.val_mul]
          ring
        rw [e]
        refine add_mem (add_mem (unfoldAddSubgroupLe (K := K) (M := M) (v := v) α ?_ h) ha) hb
        omega
      one_mem' := by
        change (((1 : (v.adicCompletion K ⊗[K] M)ˣ) : (v.adicCompletion K ⊗[K] M)) - 1) ∈
          wpInv K M v α j
        simp
      inv_mem' := by
        intro w hw
        change ((w : (v.adicCompletion K ⊗[K] M)) - 1) ∈ wpInv K M v α j at hw
        change (((w⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : (v.adicCompletion K ⊗[K] M)) - 1) ∈
          wpInv K M v α j
        obtain ⟨s, hs, hs1⟩ := addEqSub_13 α hα c hmul j hj _ hw
        have hsuImpl : (w : (v.adicCompletion K ⊗[K] M)) * s = 1 := by simpa using hs
        rw [Units.inv_eq_of_mul_eq_one_right hsuImpl]
        exact hs1 }
  constructor
  · intro h
    have hle : hqAdicSub K M v α j ≤ H := (Subgroup.closure_le H).mpr (fun w hw => hw)
    exact hle h
  · intro h
    exact Subgroup.subset_closure h
theorem isUnitInProof_28 (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ wpInv K M v α i → y ∈ wpInv K M v α j →
      x * y ∈ wpInv K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (x : (v.adicCompletion K ⊗[K] M)) (hx : x ∈ wpInv K M v α j) : IsUnit (1 + x) := by
  obtain ⟨s, hs, -⟩ := addEqSub_13 α hα c hmul j hj x hx
  exact ⟨⟨1 + x, s, hs, by rw [mul_comm]; exact hs⟩, rfl⟩
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/CardIdentity.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
open DeductionImpl.ArtinReciprocity.HQEnd
private theorem powMemR_2 {X : Type*} [AddCommGroup X] (σ : AddMonoid.End X)
    (expSub : ℕ → AddSubgroup X) (hMem_33 : ∀ r x, x ∈ expSub r → σ x ∈ expSub r) (r i : ℕ) (y : X)
    (hy : y ∈ expSub r) : (σ ^ i) y ∈ expSub r := by
  induction i generalizing y with
  | zero => rw [pow_zero]; exact hy
  | succ i ih => rw [pow_succ]; exact ih (σ y) (hMem_33 r y hy)
private theorem rangeUnfoldMem {X : Type*} [AddCommGroup X] (σ : AddMonoid.End X) (n : ℕ)
    (expSub : ℕ → AddSubgroup X) (hMem_33 : ∀ r x, x ∈ expSub r → σ x ∈ expSub r) (r : ℕ) (y : X)
    (hy : y ∈ expSub r) : hqEnd σ n y ∈ expSub r := by
  have e : hqEnd σ n y = ∑ i ∈ Finset.range n, (σ ^ i) y := by
    unfold hqEnd; exact AddMonoidHom.finsetSum_apply _ _ _
  rw [e]
  exact AddSubgroup.sum_mem _ (fun i _ => powMemR_2 σ expSub hMem_33 r i y hy)
private theorem xIdentity_131 {X : Type*} [AddCommGroup X] (expSub : ℕ → AddSubgroup X)
    (T : AddMonoid.End X) (K : AddSubgroup X) (supportInProof_11 : ∀ r y, y ∈ expSub r → T y ∈ expSub r) (hTK : ∀ y, T y ∈ K)
    (hsep : ∀ x, (∀ r, x ∈ expSub r) → x = 0)
    (hcomp : ∀ y : ℕ → X, (∀ r, y r ∈ expSub r) →
      ∃ s, ∀ r, s - ∑ i ∈ Finset.range r, y i ∈ expSub r)
    (step : ∀ r x, x ∈ expSub r → x ∈ K → ∃ y ∈ expSub r, x - T y ∈ expSub (r + 1))
    (htop : expSub 0 = ⊤) (x : X) (hx : x ∈ K) : ∃ s, T s = x := by
  classical
  let f : ℕ → X → X := fun r z =>
    if h : z ∈ expSub r ∧ z ∈ K then Classical.choose (step r z h.1 h.2) else 0
  let xs : ℕ → X := fun r => Nat.rec (motive := fun _ => X) x (fun r z => z - T (f r z)) r
  let spanUniv_3 : ℕ → X := fun r => f r (xs r)
  have hAevalNeMapMul : xs 0 = x := rfl
  have hAddEqSpanUniv : ∀ r, xs (r + 1) = xs r - T (spanUniv_3 r) := fun r => rfl
  have hf : ∀ r (h : xs r ∈ expSub r ∧ xs r ∈ K),
      spanUniv_3 r = Classical.choose (step r (xs r) h.1 h.2) := fun r h => dif_pos h
  have hmem : ∀ r, xs r ∈ expSub r ∧ xs r ∈ K := by
    intro r
    induction r with
    | zero => exact ⟨by rw [htop]; exact AddSubgroup.mem_top _, hx⟩
    | succ r ih =>
      have hspec := Classical.choose_spec (step r (xs r) ih.1 ih.2)
      rw [hAddEqSpanUniv, hf r ih]
      exact ⟨hspec.2, K.sub_mem ih.2 (hTK _)⟩
  have hy : ∀ r, spanUniv_3 r ∈ expSub r := by
    intro r
    rw [hf r (hmem r)]
    exact (Classical.choose_spec (step r (xs r) (hmem r).1 (hmem r).2)).1
  have hsum : ∀ r, xs r = x - T (∑ i ∈ Finset.range r, spanUniv_3 i) := by
    intro r
    induction r with
    | zero => rw [hAevalNeMapMul, Finset.sum_range_zero, map_zero, sub_zero]
    | succ r ih => rw [hAddEqSpanUniv, ih, Finset.sum_range_succ, map_add]; abel
  obtain ⟨s, hs⟩ := hcomp spanUniv_3 hy
  refine ⟨s, ?_⟩
  have h0 : x - T s = 0 := by
    apply hsep
    intro r
    have e : x - T s = xs r - T (s - ∑ i ∈ Finset.range r, spanUniv_3 i) := by
      rw [hsum r, map_sub]; abel
    rw [e]
    exact (expSub r).sub_mem (hmem r).1 (supportInProof_11 r _ (hs r))
  exact (sub_eq_zero.mp h0).symm
theorem cardIdentity_77 {X : Type*} [AddCommGroup X] (σ : AddMonoid.End X)
    (n : ℕ) (hσ : σ ^ n = 1) (expSub : ℕ → AddSubgroup X) (hanti : ∀ r, expSub (r + 1) ≤ expSub r)
    (htop : expSub 0 = ⊤) (hMem_33 : ∀ r x, x ∈ expSub r → σ x ∈ expSub r)
    (hsep : ∀ x, (∀ r, x ∈ expSub r) → x = 0)
    (hcomp : ∀ y : ℕ → X, (∀ r, y r ∈ expSub r) →
      ∃ s, ∀ r, s - ∑ i ∈ Finset.range r, y i ∈ expSub r)
    (g0Impl : ∀ r x, x ∈ expSub r → σ x - x ∈ expSub (r + 1) → ∃ y ∈ expSub r, x - hqEnd σ n y ∈ expSub (r + 1))
    (g1 : ∀ r x, x ∈ expSub r → hqEnd σ n x ∈ expSub (r + 1) →
      ∃ y ∈ expSub r, x - (y - σ y) ∈ expSub (r + 1)) :
    Nat.card (submoduleField σ n) = 1 ∧ Nat.card (kerObj σ n) = 1 := by
  have hEvalEqNorm : ∀ r y, y ∈ expSub r → hqEnd σ n y ∈ expSub r := rangeUnfoldMem σ n expSub hMem_33
  constructor
  · have key : ∀ z : (1 - σ).ker, (z : X) ∈ (hqEnd σ n).range := by
      intro z
      obtain ⟨s, hs⟩ := xIdentity_131 expSub (hqEnd σ n) (1 - σ).ker hEvalEqNorm
        (fun y => rangeLeKer σ n hσ (AddMonoidHom.mem_range.mpr ⟨y, rfl⟩)) hsep hcomp
        (fun r w hw hwK => g0Impl r w hw (by
          have h1 : w - σ w = 0 := AddMonoidHom.mem_ker.mp hwK
          have h2 : σ w - w = 0 := by rw [← neg_sub, h1, neg_zero]
          rw [h2]; exact zero_mem _)) htop z z.2
      exact AddMonoidHom.mem_range.mpr ⟨s, hs⟩
    have hz : ∀ q : submoduleField σ n, q = 0 := by
      intro q
      refine QuotientAddGroup.induction_on (C := fun q => q = (0 : submoduleField σ n)) q ?_
      intro z
      exact (QuotientAddGroup.eq_zero_iff z).mpr (AddSubgroup.mem_addSubgroupOf.mpr (key z))
    have : Subsingleton (submoduleField σ n) := ⟨fun a b => (hz a).trans (hz b).symm⟩
    exact Nat.card_of_subsingleton (0 : submoduleField σ n)
  · have hDf : ∀ r y, y ∈ expSub r → (1 - σ) y ∈ expSub r := by
      intro r y hy
      show y - σ y ∈ expSub r
      exact (expSub r).sub_mem hy (hMem_33 r y hy)
    have key : ∀ z : (hqEnd σ n).ker, (z : X) ∈ (1 - σ).range := by
      intro z
      obtain ⟨s, hs⟩ := xIdentity_131 expSub (1 - σ) (hqEnd σ n).ker hDf
        (fun y => rangeLeKer_2 σ n hσ (AddMonoidHom.mem_range.mpr ⟨y, rfl⟩)) hsep hcomp
        (fun r w hw hwK => g1 r w hw (by
          have h1 : hqEnd σ n w = 0 := AddMonoidHom.mem_ker.mp hwK
          rw [h1]; exact zero_mem _))
        htop z z.2
      exact AddMonoidHom.mem_range.mpr ⟨s, hs⟩
    have hz : ∀ q : kerObj σ n, q = 0 := by
      intro q
      refine QuotientAddGroup.induction_on (C := fun q => q = (0 : kerObj σ n)) q ?_
      intro z
      exact (QuotientAddGroup.eq_zero_iff z).mpr (AddSubgroup.mem_addSubgroupOf.mpr (key z))
    have : Subsingleton (kerObj σ n) := ⟨fun a b => (hz a).trans (hz b).symm⟩
    exact Nat.card_of_subsingleton (0 : kerObj σ n)
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/GalMemAdd.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
theorem galMemAdd (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α)
    (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) (i : ℤ) (x : (v.adicCompletion K ⊗[K] M))
    (hx : x ∈ wpInv K M v α i) (hOneLeAlgebraMap : adicAct K M (v.adicCompletion K) σ x - x ∈ wpInv K M v α (i + 1)) :
    ∃ y ∈ wpInv K M v α i, x - ∑ τ : Gal(M/K), adicAct K M (v.adicCompletion K) τ y ∈ wpInv K M v α (i + 1) := by
  classical
  obtain ⟨B, hB, submoduleSpanInProof_52⟩ := adicCompletionIffValued (v := v) α hα
  set c := B.repr x with hc
  have hArithmeticActionEqMul : ∀ ρ τ : Gal(M/K), adicAct K M (v.adicCompletion K) ρ (B τ) = B (ρ * τ) := by
    intro ρ τ
    rw [hB, hB, arithmeticActionIdentity_27, AlgEquiv.mul_apply]
  have hact : adicAct K M (v.adicCompletion K) σ x = ∑ ρ : Gal(M/K), c (σ⁻¹ * ρ) • B ρ := by
    conv_lhs => rw [← B.sum_repr x]
    rw [map_sum]
    rw [← Equiv.sum_comp (Equiv.mulLeft σ) (fun ρ => c (σ⁻¹ * ρ) • B ρ)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_smul, hArithmeticActionEqMul]
    simp [Equiv.coe_mulLeft, inv_mul_cancel_left, hc]
  have hrepr : ∀ ρ : Gal(M/K), B.repr (adicAct K M (v.adicCompletion K) σ x) (σ * ρ) = c ρ := by
    intro ρ
    rw [hact, B.repr_sum_self]
    simp
  have h1 : ∀ ρ : Gal(M/K), Valued.v (c ρ - c (σ * ρ)) ≤ zwPow (i + 1) := by
    intro ρ
    have := (submoduleSpanInProof_52 (i + 1) _).1 hOneLeAlgebraMap (σ * ρ)
    rw [map_sub, Finsupp.sub_apply, hrepr] at this
    exact this
  have hpowImpl : ∀ k : ℕ, Valued.v (c (σ ^ k) - c 1) ≤ zwPow (i + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e1 : c (σ ^ (k + 1)) - c 1 = -(c (σ ^ k) - c (σ * σ ^ k)) + (c (σ ^ k) - c 1) := by
        rw [pow_succ']; ring
      rw [e1]
      refine Valuation.map_add_le _ ?_ ih
      rw [Valuation.map_neg]
      exact h1 _
  have hallImpl : ∀ τ : Gal(M/K), Valued.v (c τ - c 1) ≤ zwPow (i + 1) := by
    intro τ
    have hτ : τ ∈ Submonoid.powers σ := (mem_powers_iff_mem_zpowers).2 (hσ τ)
    obtain ⟨k, rfl⟩ := hτ
    exact hpowImpl k
  have hsum : ∑ τ : Gal(M/K), adicAct K M (v.adicCompletion K) τ (c 1 • B 1) =
      ∑ τ : Gal(M/K), (fun _ => c 1) τ • B τ := by
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_smul, hArithmeticActionEqMul, mul_one]
  refine ⟨c 1 • B 1, ?_, ?_⟩
  · rw [submoduleSpanInProof_52]
    intro τ
    rw [map_smul, B.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
    split_ifs with h
    · subst h
      exact (submoduleSpanInProof_52 i x).1 hx 1
    · simp
  · rw [hsum, submoduleSpanInProof_52]
    intro τ
    rw [map_sub, Finsupp.sub_apply, B.repr_sum_self]
    exact hallImpl τ
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/ArithmeticActionMemAdd.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
theorem arithmeticActionMemAdd (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α)
    (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) (i : ℤ) (x : (v.adicCompletion K ⊗[K] M))
    (hx : x ∈ wpInv K M v α i)
    (htrImpl : ∑ τ : Gal(M/K), adicAct K M (v.adicCompletion K) τ x ∈ wpInv K M v α (i + 1)) :
    ∃ y ∈ wpInv K M v α i, x - (y - adicAct K M (v.adicCompletion K) σ y) ∈ wpInv K M v α (i + 1) := by
  classical
  obtain ⟨B, hB, submoduleSpanInProof_52⟩ := adicCompletionIffValued (v := v) α hα
  have hact : ∀ ρ τ : Gal(M/K), adicAct K M (v.adicCompletion K) ρ (B τ) = B (ρ * τ) := by
    intro ρ τ
    rw [hB, hB, arithmeticActionIdentity_27, AlgEquiv.mul_apply]
  have hxi : ∀ τ, Valued.v (B.repr x τ) ≤ zwPow i := (submoduleSpanInProof_52 i x).1 hx
  set S : v.adicCompletion K := ∑ τ, B.repr x τ with hS
  have hsum : ∑ ρ : Gal(M/K), adicAct K M (v.adicCompletion K) ρ x = S • ∑ μ, B μ := by
    conv_lhs => rw [← B.sum_repr x]
    simp only [map_sum, map_smul, hact]
    rw [Finset.sum_comm, hS, Finset.sum_smul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Finset.smul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun _ => rfl)
  have hCNeAdd : Valued.v S ≤ zwPow (i + 1) := by
    have h1 := (submoduleSpanInProof_52 (i + 1) _).1 htrImpl 1
    rw [hsum] at h1
    simpa [Finsupp.single_apply] using h1
  have hk : ∀ τ : Gal(M/K), ∃ k : ℕ, σ ^ k = τ := fun τ =>
    (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr (hσ τ))
  choose k hk using hk
  set Y := ∑ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ j) with hAlgebraMapEqAeval
  have hY : adicAct K M (v.adicCompletion K) σ Y =
      ∑ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ (j + 1)) := by
    simp only [hAlgebraMapEqAeval, map_sum, map_smul, hact, pow_succ']
  have hstepImpl : ∀ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ j) -
      ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ (j + 1)) =
      B.repr x τ • B 1 - B.repr x τ • B τ := by
    intro τ
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun j => B.repr x τ • B (σ ^ j)),
      pow_zero, hk τ]
  have key : x - (-Y - adicAct K M (v.adicCompletion K) σ (-Y)) = S • B 1 := by
    rw [map_neg, hY]
    calc x - (-Y - -∑ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ (j + 1)))
        = x + (Y - ∑ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ (j + 1))) := by abel
      _ = x + ∑ τ, (B.repr x τ • B 1 - B.repr x τ • B τ) := by
        rw [hAlgebraMapEqAeval, ← Finset.sum_sub_distrib]
        simp only [hstepImpl]
      _ = S • B 1 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← hS, B.sum_repr]
        abel
  refine ⟨-Y, ?_, ?_⟩
  · refine neg_mem (sum_mem fun τ _ => sum_mem fun j _ => ?_)
    apply AddSubgroup.subset_closure
    refine ⟨B.repr x τ, σ ^ j, hxi τ, ?_⟩
    rw [hB, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  · rw [key]
    apply AddSubgroup.subset_closure
    refine ⟨S, 1, hCNeAdd, ?_⟩
    rw [hB, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/AdicCompletionMemAdd.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
private theorem sumMemMul_5 (α : M) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ wpInv K M v α i → y ∈ wpInv K M v α j →
      x * y ∈ wpInv K M v α (i + j - c))
    (i : ℤ) (hi : (c : ℤ) < i) (a : Gal(M/K) → (v.adicCompletion K ⊗[K] M))
    (ha : ∀ τ, a τ ∈ wpInv K M v α i) (s : Finset Gal(M/K)) :
    (∏ τ ∈ s, (1 + a τ)) - (1 + ∑ τ ∈ s, a τ) ∈ wpInv K M v α (2 * i - c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert τ s hτ ih =>
    rw [Finset.prod_insert hτ, Finset.sum_insert hτ]
    have hS : (∑ σ ∈ s, a σ) ∈ wpInv K M v α i := AddSubgroup.sum_mem _ (fun σ _ => ha σ)
    have key : (1 + a τ) * (∏ σ ∈ s, (1 + a σ)) - (1 + (a τ + ∑ σ ∈ s, a σ)) =
        ((∏ σ ∈ s, (1 + a σ)) - (1 + ∑ σ ∈ s, a σ)) + a τ * (∑ σ ∈ s, a σ) +
          a τ * ((∏ σ ∈ s, (1 + a σ)) - (1 + ∑ σ ∈ s, a σ)) := by ring
    rw [key]
    refine add_mem (add_mem ih ?_) ?_
    · have h1 := hmul i i _ _ (ha τ) hS
      rw [show (2 : ℤ) * i - c = i + i - c by ring]
      exact h1
    · have h2 := hmul i (2 * i - c) _ _ (ha τ) ih
      exact unfoldAddSubgroupLe α (by omega) h2
theorem adicCompletionMemAdd (α : M) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ wpInv K M v α i → y ∈ wpInv K M v α j →
      x * y ∈ wpInv K M v α (i + j - c))
    (i : ℤ) (hi : (c : ℤ) < i) (x : (v.adicCompletion K ⊗[K] M)) (hx : x ∈ wpInv K M v α i) :
    idealEqLog K M (v.adicCompletion K) (1 + x) - (1 + ∑ τ : Gal(M/K), adicAct K M (v.adicCompletion K) τ x) ∈
      wpInv K M v α (i + 1) := by
  have h := sumMemMul_5 α c hmul i hi (fun τ => adicAct K M (v.adicCompletion K) τ x)
    (fun τ => arithmeticActionMembership_5 α τ i x hx) Finset.univ
  have hn : idealEqLog K M (v.adicCompletion K) (1 + x) =
      ∏ τ : Gal(M/K), (1 + adicAct K M (v.adicCompletion K) τ x) := by
    simp only [idealEqLog, map_add, map_one]
  rw [hn]
  exact unfoldAddSubgroupLe α (by omega) h
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/RangeIdentity.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
variable {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]
theorem rangeIdentity_151 [FiniteDimensional K M] (σ : M ≃ₐ[K] M)
    (hσ : ∀ τ : M ≃ₐ[K] M, τ ∈ Subgroup.zpowers σ) (x : F ⊗[K] M) :
    idealEqLog K M F x = ∏ i ∈ Finset.range (orderOf σ), adicAct K M F (σ ^ i) x := by
  unfold idealEqLog
  symm
  refine Finset.prod_nbij (fun i => σ ^ i) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a ha b hb hab
    have ha' : a < orderOf σ := Finset.mem_range.mp ha
    have hb' : b < orderOf σ := Finset.mem_range.mp hb
    exact pow_injOn_Iio_orderOf ha' hb' hab
  · intro τ _
    obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers).mpr (hσ τ)
    refine ⟨k % orderOf σ, ?_, ?_⟩
    · exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (orderOf_pos σ)))
    · simp only
      rw [pow_mod_orderOf]
      exact hk
  · intro _ _
    rfl
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/AdicCompletionIdentity2.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
theorem adicCompletionIdentity (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ wpInv K M v α i → y ∈ wpInv K M v α j →
      x * y ∈ wpInv K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) :
    (∀ u : (v.adicCompletion K ⊗[K] M)ˣ, (u : (v.adicCompletion K ⊗[K] M)) - 1 ∈ wpInv K M v α j →
      adicAct K M (v.adicCompletion K) σ u = u →
        ∃ w : (v.adicCompletion K ⊗[K] M)ˣ, (w : (v.adicCompletion K ⊗[K] M)) - 1 ∈ wpInv K M v α j ∧
          idealEqLog K M (v.adicCompletion K) w = u) ∧
    (∀ u : (v.adicCompletion K ⊗[K] M)ˣ, (u : (v.adicCompletion K ⊗[K] M)) - 1 ∈ wpInv K M v α j →
      idealEqLog K M (v.adicCompletion K) u = 1 →
        ∃ w : (v.adicCompletion K ⊗[K] M)ˣ, (w : (v.adicCompletion K ⊗[K] M)) - 1 ∈ wpInv K M v α j ∧
          (u : (v.adicCompletion K ⊗[K] M)) * adicAct K M (v.adicCompletion K) σ w = w) := by
  classical
  have hM : ∀ (k : ℤ) (z w : (v.adicCompletion K ⊗[K] M)), z ∈ wpInv K M v α k → w - 1 ∈ wpInv K M v α j →
      z * w ∈ wpInv K M v α k := by
    intro k z w hz hw
    have h1 : z * w = z + z * (w - 1) := by ring
    rw [h1]
    exact add_mem hz (unfoldAddSubgroupLe α (show k ≤ k + j - c by omega) (hmul k j z (w - 1) hz hw))
  obtain ⟨val, hvalImpl⟩ : ∃ f : Additive (hqAdicSub K M v α j) → (v.adicCompletion K ⊗[K] M),
      ∀ x, f x = (((Additive.toMul x : hqAdicSub K M v α j) : (v.adicCompletion K ⊗[K] M)ˣ) : (v.adicCompletion K ⊗[K] M)) := ⟨_, fun _ => rfl⟩
  have hinj : Function.Injective val := by
    intro x y h
    rw [hvalImpl, hvalImpl] at h
    exact Additive.toMul.injective (Subtype.ext (Units.ext h))
  have haddImpl : ∀ x y, val (x + y) = val x * val y := by
    intro x y; rw [hvalImpl, hvalImpl, hvalImpl]; rfl
  have hzeroImpl : val 0 = 1 := by rw [hvalImpl]; rfl
  have hneg : ∀ x, val (-x) * val x = 1 := by
    intro x; rw [← haddImpl, neg_add_cancel, hzeroImpl]
  have hSubEqBy_9 : ∀ x, val x - 1 ∈ wpInv K M v α j := by
    intro x; rw [hvalImpl]; exact (adicCompletionIff α hα c hmul j hj _).1 (Additive.toMul x).2
  have hmkImpl : ∀ z : (v.adicCompletion K ⊗[K] M), z - 1 ∈ wpInv K M v α j → ∃ x, val x = z := by
    intro z hz
    have hu : IsUnit z := by simpa using isUnitInProof_28 α hα c hmul j hj (z - 1) hz
    refine ⟨Additive.ofMul ⟨hu.unit, (adicCompletionIff α hα c hmul j hj _).2 ?_⟩, ?_⟩
    · rw [IsUnit.unit_spec]; exact hz
    · rw [hvalImpl]; exact IsUnit.unit_spec hu
  choose T hT using fun x => hmkImpl (adicAct K M (v.adicCompletion K) σ (val x)) (by
    rw [show adicAct K M (v.adicCompletion K) σ (val x) - 1 = adicAct K M (v.adicCompletion K) σ (val x - 1) by rw [map_sub, map_one]]
    exact arithmeticActionMembership_5 α σ j _ (hSubEqBy_9 x))
  let S : AddMonoid.End (Additive (hqAdicSub K M v α j)) :=
    { toFun := T
      map_zero' := hinj (by rw [hT, hzeroImpl, map_one])
      map_add' := fun x y => hinj (by rw [hT, haddImpl, haddImpl, hT, hT, map_mul]) }
  have hS : ∀ x, val (S x) = adicAct K M (v.adicCompletion K) σ (val x) := fun x => hT x
  have hSp : ∀ (k : ℕ) x, val ((S ^ k) x) = adicAct K M (v.adicCompletion K) (σ ^ k) (val x) := by
    intro k
    induction k with
    | zero => intro x; rw [pow_zero, pow_zero, arithmeticActionEqEval]; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ', arithmeticActionIdentity, ← ih, ← hS]
      rfl
  have hMatrixBound_9 : ∀ (m : ℕ) x, val ((∑ i ∈ Finset.range m, S ^ i) x) =
      ∏ i ∈ Finset.range m, adicAct K M (v.adicCompletion K) (σ ^ i) (val x) := by
    intro m
    induction m with
    | zero => intro x; rw [Finset.sum_range_zero, Finset.prod_range_zero]; exact hzeroImpl
    | succ m ih =>
      intro x
      rw [Finset.sum_range_succ, Finset.prod_range_succ, ← ih, ← hSp, ← haddImpl]
      rfl
  have hN : ∀ x, val (HQEnd.hqEnd S (orderOf σ) x) = idealEqLog K M (v.adicCompletion K) (val x) := by
    intro x
    rw [rangeIdentity_151 σ hσ, ← hMatrixBound_9]
    rfl
  have hS1 : ∀ x, val (S x) - 1 = adicAct K M (v.adicCompletion K) σ (val x - 1) := by
    intro x; rw [hS, map_sub, map_one]
  obtain ⟨expSub, hFDivisibility⟩ : ∃ expSub : ℕ → AddSubgroup (Additive (hqAdicSub K M v α j)),
      ∀ r x, x ∈ expSub r ↔ val x - 1 ∈ wpInv K M v α (j + r) := by
    refine ⟨fun r =>
      { carrier := {x | val x - 1 ∈ wpInv K M v α (j + r)}
        add_mem' := fun {a b} ha hb => by
          have ha' : val a - 1 ∈ wpInv K M v α (j + r) := ha
          have hb' : val b - 1 ∈ wpInv K M v α (j + r) := hb
          show val (a + b) - 1 ∈ wpInv K M v α (j + r)
          have h1 : val (a + b) - 1 = (val a - 1) * val b + (val b - 1) := by rw [haddImpl]; ring
          rw [h1]
          exact add_mem (hM _ _ _ ha' (hSubEqBy_9 b)) hb'
        zero_mem' := by
          show val 0 - 1 ∈ wpInv K M v α (j + r)
          rw [hzeroImpl, sub_self]; exact zero_mem _
        neg_mem' := fun {a} ha => by
          have ha' : val a - 1 ∈ wpInv K M v α (j + r) := ha
          show val (-a) - 1 ∈ wpInv K M v α (j + r)
          have h1 : val (-a) - 1 = (-(val a - 1)) * val (-a) := by
            have := hneg a
            linear_combination this
          rw [h1]
          exact hM _ _ _ (neg_mem ha') (hSubEqBy_9 (-a)) }, fun r x => Iff.rfl⟩
  have hcast : ∀ r : ℕ, j + ((r + 1 : ℕ) : ℤ) = j + r + 1 := by intro r; push_cast; ring
  have hpowImpl : S ^ orderOf σ = 1 := by
    refine DFunLike.ext _ _ (fun x => hinj ?_)
    rw [hSp, pow_orderOf_eq_one, arithmeticActionEqEval]
    rfl
  have hanti : ∀ r, expSub (r + 1) ≤ expSub r := by
    intro r x hx
    rw [hFDivisibility] at hx ⊢
    exact unfoldAddSubgroupLe α (by push_cast; omega) hx
  have htop : expSub 0 = ⊤ := by
    refine eq_top_iff.2 (fun x _ => ?_)
    rw [hFDivisibility]; simpa using hSubEqBy_9 x
  have hMem_33 : ∀ r x, x ∈ expSub r → S x ∈ expSub r := by
    intro r x hx
    rw [hFDivisibility] at hx ⊢
    rw [hS1]; exact arithmeticActionMembership_5 α σ _ _ hx
  have hsep : ∀ x, (∀ r, x ∈ expSub r) → x = 0 := by
    intro x hx
    apply hinj
    rw [hzeroImpl]
    refine sub_eq_zero.1 (xEqZero_26 α hα _ (fun k => ?_))
    rcases le_or_gt k j with hk | hk
    · have := (hFDivisibility 0 x).1 (hx 0)
      simp only [Nat.cast_zero, add_zero] at this
      exact unfoldAddSubgroupLe α hk this
    · have := (hFDivisibility (k - j).toNat x).1 (hx _)
      rwa [show j + ((k - j).toNat : ℤ) = k by omega] at this
  have hcomp : ∀ y : ℕ → Additive (hqAdicSub K M v α j), (∀ r, y r ∈ expSub r) →
      ∃ s, ∀ r, s - ∑ i ∈ Finset.range r, y i ∈ expSub r := by
    intro y hy
    obtain ⟨s, hs⟩ := subMemAdd_2 α hα j (fun r => val (∑ i ∈ Finset.range r, y i)) (fun r => by
      show val (∑ i ∈ Finset.range (r + 1), y i) - val (∑ i ∈ Finset.range r, y i) ∈ _
      rw [Finset.sum_range_succ, haddImpl]
      have h1 : val (∑ i ∈ Finset.range r, y i) * val (y r) - val (∑ i ∈ Finset.range r, y i) =
          (val (y r) - 1) * val (∑ i ∈ Finset.range r, y i) := by ring
      rw [h1]
      exact hM _ _ _ ((hFDivisibility r _).1 (hy r)) (hSubEqBy_9 _))
    have hs0 : s - 1 ∈ wpInv K M v α j := by
      have := hs 0
      simpa [Finset.sum_range_zero, hzeroImpl] using this
    obtain ⟨mvPolynomialBound_2, hsx⟩ := hmkImpl s hs0
    refine ⟨mvPolynomialBound_2, fun r => ?_⟩
    rw [hFDivisibility, sub_eq_add_neg mvPolynomialBound_2, haddImpl, hsx]
    have hq := hneg (∑ i ∈ Finset.range r, y i)
    have h1 : s * val (-∑ i ∈ Finset.range r, y i) - 1 =
        (s - val (∑ i ∈ Finset.range r, y i)) * val (-∑ i ∈ Finset.range r, y i) := by
      linear_combination hq
    rw [h1]
    exact hM _ _ _ (hs r) (hSubEqBy_9 _)
  have hSubIdentity_65 : ∀ y, (1 - S) y = y - S y := fun y => rfl
  have g0Impl : ∀ r x, x ∈ expSub r → S x - x ∈ expSub (r + 1) →
      ∃ y ∈ expSub r, x - HQEnd.hqEnd S (orderOf σ) y ∈ expSub (r + 1) := by
    intro r x hx hOneLeAlgebraMap
    rw [hFDivisibility] at hx hOneLeAlgebraMap
    rw [hcast] at hOneLeAlgebraMap
    have hi : (c : ℤ) < j + r := by omega
    have hq := hneg x
    have h2 : adicAct K M (v.adicCompletion K) σ (val x - 1) - (val x - 1) ∈ wpInv K M v α (j + r + 1) := by
      rw [sub_eq_add_neg (S x), haddImpl, hS] at hOneLeAlgebraMap
      have h1 : adicAct K M (v.adicCompletion K) σ (val x - 1) - (val x - 1) =
          (adicAct K M (v.adicCompletion K) σ (val x) * val (-x) - 1) * val x := by
        rw [map_sub, map_one]; linear_combination (-(adicAct K M (v.adicCompletion K) σ (val x))) * hq
      rw [h1]; exact hM _ _ _ hOneLeAlgebraMap (hSubEqBy_9 x)
    obtain ⟨b, hb, hab⟩ := galMemAdd α hα σ hσ (j + r) (val x - 1) hx h2
    have hbj : b ∈ wpInv K M v α j := unfoldAddSubgroupLe α (by omega) hb
    obtain ⟨y, hy⟩ := hmkImpl (1 + b) (by simpa using hbj)
    refine ⟨y, ?_, ?_⟩
    · rw [hFDivisibility, hy]; simpa using hb
    · rw [hFDivisibility, hcast, sub_eq_add_neg x, haddImpl]
      have hq' := hneg (HQEnd.hqEnd S (orderOf σ) y)
      rw [hN, hy] at hq'
      have hc := adicCompletionMemAdd α c hmul (j + r) hi b hb
      have h1 : val x * val (-HQEnd.hqEnd S (orderOf σ) y) - 1 =
          ((val x - 1 - ∑ τ : Gal(M/K), adicAct K M (v.adicCompletion K) τ b) -
            (idealEqLog K M (v.adicCompletion K) (1 + b) - (1 + ∑ τ : Gal(M/K), adicAct K M (v.adicCompletion K) τ b))) *
            val (-HQEnd.hqEnd S (orderOf σ) y) := by
        linear_combination hq'
      rw [h1]
      exact hM _ _ _ (sub_mem hab hc) (hSubEqBy_9 _)
  have g1 : ∀ r x, x ∈ expSub r → HQEnd.hqEnd S (orderOf σ) x ∈ expSub (r + 1) →
      ∃ y ∈ expSub r, x - (y - S y) ∈ expSub (r + 1) := by
    intro r x hx isIntegralInProof_183
    rw [hFDivisibility] at hx isIntegralInProof_183
    rw [hcast, hN] at isIntegralInProof_183
    have hi : (c : ℤ) < j + r := by omega
    have hc := adicCompletionMemAdd α c hmul (j + r) hi (val x - 1) hx
    rw [add_sub_cancel] at hc
    have htrImpl : ∑ τ : Gal(M/K), adicAct K M (v.adicCompletion K) τ (val x - 1) ∈ wpInv K M v α (j + r + 1) := by
      have h1 : ∑ τ : Gal(M/K), adicAct K M (v.adicCompletion K) τ (val x - 1) = (idealEqLog K M (v.adicCompletion K) (val x) - 1) -
          (idealEqLog K M (v.adicCompletion K) (val x) - (1 + ∑ τ : Gal(M/K), adicAct K M (v.adicCompletion K) τ (val x - 1))) := by ring
      rw [h1]; exact sub_mem isIntegralInProof_183 hc
    obtain ⟨b, hb, hab⟩ := arithmeticActionMemAdd α hα σ hσ (j + r) (val x - 1) hx htrImpl
    have hbj : b ∈ wpInv K M v α j := unfoldAddSubgroupLe α (by omega) hb
    obtain ⟨y, hy⟩ := hmkImpl (1 + b) (by simpa using hbj)
    refine ⟨y, ?_, ?_⟩
    · rw [hFDivisibility, hy]; simpa using hb
    · rw [hFDivisibility, hcast, show x - (y - S y) = x + S y + -y by abel, haddImpl, haddImpl, hS, hy]
      have hq := hneg y
      rw [hy] at hq
      have hMapZeroDistinct : adicAct K M (v.adicCompletion K) σ b ∈ wpInv K M v α (j + r) := arithmeticActionMembership_5 α σ _ _ hb
      have hprodImpl : (val x - 1) * adicAct K M (v.adicCompletion K) σ b ∈ wpInv K M v α (j + r + 1) :=
        unfoldAddSubgroupLe α (by omega) (hmul _ _ _ _ hx hMapZeroDistinct)
      have h1 : val x * adicAct K M (v.adicCompletion K) σ (1 + b) * val (-y) - 1 =
          ((val x - 1 - (b - adicAct K M (v.adicCompletion K) σ b)) + (val x - 1) * adicAct K M (v.adicCompletion K) σ b) * val (-y) := by
        rw [map_add, map_one]; linear_combination hq
      rw [h1]
      exact hM _ _ _ (add_mem hab hprodImpl) (hSubEqBy_9 _)
  have hH := cardIdentity_77 S (orderOf σ) hpowImpl expSub hanti htop hMem_33 hsep hcomp g0Impl g1
  have key0Impl : ∀ x, S x = x → ∃ y, HQEnd.hqEnd S (orderOf σ) y = x := by
    intro x hx
    have hx' : x ∈ (1 - S).ker := by
      show (1 - S) x = 0
      rw [hSubIdentity_65, hx, sub_self]
    have hsub : Subsingleton (HQEnd.submoduleField S (orderOf σ)) := (Nat.card_eq_one_iff_unique.mp hH.1).1
    have h0 : ((⟨x, hx'⟩ : (1 - S).ker) :
        (1 - S).ker ⧸ (HQEnd.hqEnd S (orderOf σ)).range.addSubgroupOf (1 - S).ker) = 0 :=
      @Subsingleton.elim _ hsub _ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    exact AddMonoidHom.mem_range.1 h0
  have key1Impl : ∀ x, HQEnd.hqEnd S (orderOf σ) x = 0 → ∃ y, y - S y = x := by
    intro x hx
    have hx' : x ∈ (HQEnd.hqEnd S (orderOf σ)).ker := by
      show HQEnd.hqEnd S (orderOf σ) x = 0
      exact hx
    have hsub : Subsingleton (HQEnd.kerObj S (orderOf σ)) := (Nat.card_eq_one_iff_unique.mp hH.2).1
    have h0 : ((⟨x, hx'⟩ : (HQEnd.hqEnd S (orderOf σ)).ker) :
        (HQEnd.hqEnd S (orderOf σ)).ker ⧸ (1 - S).range.addSubgroupOf (HQEnd.hqEnd S (orderOf σ)).ker) = 0 :=
      @Subsingleton.elim _ hsub _ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    obtain ⟨y, hy⟩ := AddMonoidHom.mem_range.1 h0
    exact ⟨y, by rw [← hSubIdentity_65]; exact hy⟩
  refine ⟨fun u hu hfix => ?_, fun u hu sqrtLog_7 => ?_⟩
  · obtain ⟨x, hx⟩ := hmkImpl u hu
    obtain ⟨y, hy⟩ := key0Impl x (hinj (by rw [hS, hx]; exact hfix))
    refine ⟨((Additive.toMul y : hqAdicSub K M v α j) : (v.adicCompletion K ⊗[K] M)ˣ), by rw [← hvalImpl]; exact hSubEqBy_9 y, ?_⟩
    rw [← hvalImpl, ← hN, hy, hx]
  · obtain ⟨x, hx⟩ := hmkImpl u hu
    obtain ⟨y, hy⟩ := key1Impl x (hinj (by rw [hN, hx, hzeroImpl]; exact sqrtLog_7))
    refine ⟨((Additive.toMul y : hqAdicSub K M v α j) : (v.adicCompletion K ⊗[K] M)ˣ), by rw [← hvalImpl]; exact hSubEqBy_9 y, ?_⟩
    rw [← hvalImpl, ← hx, ← hS, ← haddImpl, ← hy, sub_add_cancel]
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/YMemAdd.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
private theorem mulEqAdd_91 (a b : ℤ) : zwPow a * zwPow b = zwPow (a + b) := by
  unfold zwPow
  rw [← WithZero.coe_mul, ← ofAdd_add, neg_add]
private theorem wBound_5 (w : WithZero (Multiplicative ℤ)) :
    ∃ n : ℕ, w ≤ zwPow (-(n : ℤ)) := by
  induction w using WithZero.recZeroCoe with
  | zero => exact ⟨0, zero_le⟩
  | coe x =>
    refine ⟨(Multiplicative.toAdd x).toNat, ?_⟩
    unfold zwPow
    rw [WithZero.coe_le_coe, neg_neg]
    exact Multiplicative.toAdd_le.mp (by simp)
private theorem unfoldWithZeroLe {a b : ℕ} (h : a ≤ b) :
    zwPow (-(a : ℤ)) ≤ zwPow (-(b : ℤ)) := by
  unfold zwPow
  rw [WithZero.coe_le_coe, neg_neg, neg_neg]
  exact Multiplicative.toAdd_le.mp (by simpa using h)
private theorem existsWBoundUniv {ι : Type} [Fintype ι] (f : ι → WithZero (Multiplicative ℤ)) :
    ∃ n : ℕ, ∀ i, f i ≤ zwPow (-(n : ℤ)) := by
  choose g hg using fun i => wBound_5 (f i)
  exact ⟨Finset.univ.sup g, fun i =>
    (hg i).trans (unfoldWithZeroLe (Finset.le_sup (Finset.mem_univ i)))⟩
omit [IsGalois K M] in
private theorem addMembership_60 (α : M) (b : Module.Basis Gal(M/K) K M)
    (hb : ∀ σ, b σ = σ α) (m : M) (e k : ℤ)
    (hm : ∀ σ, Valued.v (algebraMap K (v.adicCompletion K) (b.repr m σ)) ≤ zwPow e)
    (x : v.adicCompletion K) (hx : Valued.v x ≤ zwPow k) :
    x ⊗ₜ[K] m ∈ wpInv K M v α (e + k) := by
  rw [← b.sum_repr m, TensorProduct.tmul_sum]
  refine AddSubgroup.sum_mem _ fun σ _ => ?_
  rw [← TensorProduct.smul_tmul, hb σ]
  refine AddSubgroup.subset_closure ⟨b.repr m σ • x, σ, ?_, rfl⟩
  rw [Algebra.smul_def, map_mul, ← mulEqAdd_91]
  exact mul_le_mul' (hm σ) hx
theorem yMemAdd (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α)
    (hint : IsIntegral ℤ α) :
    ∃ c : ℕ, (1 : (v.adicCompletion K ⊗[K] M)) ∈ wpInv K M v α (-(c : ℤ)) ∧
      ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ wpInv K M v α i → y ∈ wpInv K M v α j →
        x * y ∈ wpInv K M v α (i + j - c) := by
  have hcard : Fintype.card Gal(M/K) = Module.finrank K M := by
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank K M
  let b := basisOfLinearIndependentOfCardEqFinrank hα hcard
  have hb : ∀ σ, b σ = σ α := fun σ => by
    simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  obtain ⟨c₁, hc₁⟩ := existsWBoundUniv
    (fun σ : Gal(M/K) => Valued.v (algebraMap K (v.adicCompletion K) (b.repr 1 σ)))
  obtain ⟨c₂, hc₂⟩ := existsWBoundUniv
    (fun p : Gal(M/K) × Gal(M/K) × Gal(M/K) =>
      Valued.v (algebraMap K (v.adicCompletion K) (b.repr (p.1 α * p.2.1 α) p.2.2)))
  refine ⟨max c₁ c₂, ?_, ?_⟩
  · rw [Algebra.TensorProduct.one_def]
    have h := addMembership_60 (v := v) α b hb 1 (-(max c₁ c₂ : ℕ) : ℤ) 0
      (fun σ => (hc₁ σ).trans (unfoldWithZeroLe (le_max_left _ _))) 1
      (by simp [zwPow])
    simpa using h
  · intro i j x y hx hy
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, τ, ha, rfl⟩ := hx
      induction hy using AddSubgroup.closure_induction with
      | mem y hy =>
        obtain ⟨a', ρ, ha', rfl⟩ := hy
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        have h := addMembership_60 (v := v) α b hb (τ α * ρ α) (-(max c₁ c₂ : ℕ) : ℤ) (i + j)
          (fun σ => (hc₂ (τ, ρ, σ)).trans (unfoldWithZeroLe (le_max_right _ _))) (a * a')
          (by rw [map_mul, ← mulEqAdd_91]; exact mul_le_mul' ha ha')
        have he : (-(max c₁ c₂ : ℕ) : ℤ) + (i + j) = i + j - (max c₁ c₂ : ℕ) := by ring
        rwa [he] at h
      | zero => simp
      | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
      | neg y _ hy => rw [mul_neg]; exact neg_mem hy
    | zero => simp
    | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
    | neg x _ hx => rw [neg_mul]; exact neg_mem hx
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/ExistsIsAlgebraicExistsIntegral.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
theorem existsIsAlgebraicExistsIntegral (hcyc : IsCyclic Gal(M/K)) :
    ∃ κ : ℕ, ∀ k, κ ≤ k → hqAdicSub_3 K v k ≤ hqAdicSub_2 K M v := by
  classical
  obtain ⟨d, hd0Impl, hIsIntegralIdentity_8⟩ := IsAlgebraic.exists_integral_multiple
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ M).mpr
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (IsGalois.normalBasis K M 1)))
  set α₀ : M := IsGalois.normalBasis K M 1 with hα₀
  have hFinrankLeFactorial : (d : K) ≠ 0 := Int.cast_ne_zero.mpr hd0Impl
  have hlinImpl : LinearIndependent K fun τ : Gal(M/K) => τ (d • α₀) := by
    have h0 := (IsGalois.normalBasis K M).linearIndependent.units_smul
      (fun _ : Gal(M/K) => Units.mk0 (d : K) hFinrankLeFactorial)
    convert h0 using 1
    funext τ
    show τ (d • α₀) = Units.mk0 (d : K) hFinrankLeFactorial • (IsGalois.normalBasis K M τ)
    rw [IsGalois.normalBasis_apply, map_zsmul, Units.smul_mk0, Int.cast_smul_eq_zsmul]
  obtain ⟨c, h1, hmul⟩ := yMemAdd (v := v) (d • α₀) hlinImpl hIsIntegralIdentity_8
  obtain ⟨σ, hσ⟩ := hcyc.exists_generator
  refine ⟨2 * c + 1, fun k hk => ?_⟩
  rw [hqAdicSub_3, Subgroup.closure_le]
  rintro u ⟨-, hu1⟩
  set F := v.adicCompletion K
  set U : (F ⊗[K] M)ˣ := Units.map (algebraMap F (F ⊗[K] M)).toMonoidHom u with hU
  have hUc : (U : F ⊗[K] M) = algebraMap F (F ⊗[K] M) (u : F) := rfl
  have submoduleSpanInProof_52 : (U : F ⊗[K] M) - 1 ∈ wpInv K M v (d • α₀) ((c : ℤ) + 1) := by
    have hs := imageMembership (v := v) (d • α₀) (k : ℤ) (-(c : ℤ)) ((u : F) - 1) hu1 1 h1
    have heq : ((u : F) - 1) • (1 : F ⊗[K] M) = (U : F ⊗[K] M) - 1 := by
      rw [hUc, sub_smul, one_smul, Algebra.algebraMap_eq_smul_one]
    rw [heq] at hs
    exact unfoldAddSubgroupLe (d • α₀) (by omega) hs
  have hfix : adicAct K M F σ U = U := by
    rw [hUc]; exact arithmeticActionEqAlgebraMap σ _
  obtain ⟨w, -, hw⟩ := (adicCompletionIdentity (d • α₀) hlinImpl c hmul ((c : ℤ) + 1) (by omega) σ hσ).1
    U submoduleSpanInProof_52 hfix
  exact Subgroup.subset_closure ⟨w, by rw [hw, hUc]⟩
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/AlgebraMapIdentity.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
namespace PrimesOverFinitePrimesOverTheory
open NumberField IsDedekindDomain
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
theorem algebraMapIdentity_274 [IsGalois K M] {p : Ideal (𝓞 K)} (hp : p.IsMaximal) (k : ℕ)
    (m : M) (h : ∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = p →
      ∃ y z : 𝓞 M, y ∉ Q ∧ z ∈ Q ^ k ∧ m * (y : M) = (z : M)) :
    ∃ (t : 𝓞 K) (w : 𝓞 M), t ∉ p ∧
      (∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = p → w ∈ Q ^ k) ∧
      algebraMap K M (t : K) * m = (w : M) := by
  classical
  have : p.IsMaximal := hp
  have : FiniteDimensional K M := Module.Finite.of_restrictScalars_finite ℚ K M
  have hPrimesOverIffIsMaximal : ∀ Q : Ideal (𝓞 M), Q ∈ p.primesOver (𝓞 M) ↔ Q.IsMaximal ∧ Q.under (𝓞 K) = p := by
    intro Q
    constructor
    · rintro ⟨hQp, hQl⟩
      exact ⟨Ideal.IsMaximal.of_liesOver_isMaximal Q p, hQl.over.symm⟩
    · rintro ⟨isMaximalInProof_12, hAevalEqZero_3⟩
      exact ⟨isMaximalInProof_12.isPrime, ⟨hAevalEqZero_3.symm⟩⟩
  set S : Finset (Ideal (𝓞 M)) := (IsDedekindDomain.primesOver_finite p (𝓞 M)).toFinset with hSdef
  have hToSubringIff : ∀ Q, Q ∈ S ↔ Q.IsMaximal ∧ Q.under (𝓞 K) = p := fun Q => by
    rw [hSdef, Set.Finite.mem_toFinset]
    exact hPrimesOverIffIsMaximal Q
  have h' : ∀ Q : Ideal (𝓞 M), ∃ y z : 𝓞 M,
      Q ∈ S → y ∉ Q ∧ z ∈ Q ^ k ∧ m * (y : M) = (z : M) := by
    intro Q
    by_cases hQ : Q ∈ S
    · obtain ⟨y, z, h1, h2, h3⟩ := h Q ((hToSubringIff Q).1 hQ).1 ((hToSubringIff Q).1 hQ).2
      exact ⟨y, z, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, 0, fun h => absurd h hQ⟩
  choose y z hyz using h'
  have he : ∀ Q ∈ S, ∃ e : 𝓞 M, e ∈ ∏ Q' ∈ S.erase Q, Q' ^ (k + 1) ∧ e ∉ Q := by
    intro Q hQ
    have isMaximalInProof_12 := ((hToSubringIff Q).1 hQ).1
    have hnle : ¬ (∏ Q' ∈ S.erase Q, Q' ^ (k + 1)) ≤ Q := by
      rw [Ideal.IsPrime.prod_le isMaximalInProof_12.isPrime]
      rintro ⟨Q', hQ', hle⟩
      have h1 : Q' ≤ Q := Ideal.IsPrime.le_of_pow_le (hP := isMaximalInProof_12.isPrime) hle
      exact (Finset.ne_of_mem_erase hQ')
        ((((hToSubringIff Q').1 (Finset.mem_of_mem_erase hQ')).1).eq_of_le isMaximalInProof_12.ne_top h1)
    obtain ⟨e, he1, he2Impl⟩ := SetLike.not_le_iff_exists.1 hnle
    exact ⟨e, he1, he2Impl⟩
  choose! e he using he
  have hJImpl : ∀ Q ∈ S, ∀ Q' ∈ S, Q' ≠ Q → e Q' ∈ Q ^ (k + 1) := by
    intro Q hQ Q' hQ' hNeInProof
    exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun Q'' => Q'' ^ (k + 1))
      (Finset.mem_erase.2 ⟨hNeInProof.symm, hQ⟩)) (he Q' hQ').1
  set Y : 𝓞 M := ∑ Q ∈ S, e Q * y Q with hY
  set W : 𝓞 M := ∑ Q ∈ S, e Q * z Q with hW
  have hWY : (W : M) = m * (Y : M) := by
    rw [hW, hY]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    have h3 := (hyz Q hQ).2.2
    linear_combination (-((e Q : 𝓞 M) : M)) * h3
  have hMulLeAlgebraicNumbers : ∀ Q ∈ S, Y ∉ Q := by
    intro Q hQ hByIdentity_17
    have isMaximalInProof_12 := ((hToSubringIff Q).1 hQ).1
    have hrestImpl : ∑ Q' ∈ S.erase Q, e Q' * y Q' ∈ Q :=
      Ideal.sum_mem _ fun Q' hQ' => Ideal.mul_mem_right _ _
        (Ideal.pow_le_self (Nat.succ_ne_zero k)
          (hJImpl Q hQ Q' (Finset.mem_of_mem_erase hQ') (Finset.ne_of_mem_erase hQ')))
    rw [hY, ← Finset.add_sum_erase _ _ hQ] at hByIdentity_17
    have h2 : e Q * y Q ∈ Q := by
      have h3 := Q.sub_mem hByIdentity_17 hrestImpl
      simpa using h3
    rcases isMaximalInProof_12.isPrime.mem_or_mem h2 with h3 | h3
    · exact (he Q hQ).2 h3
    · exact (hyz Q hQ).1 h3
  have hWLePow : ∀ Q ∈ S, W ∈ Q ^ k := by
    intro Q hQ
    rw [hW, ← Finset.add_sum_erase _ _ hQ]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hyz Q hQ).2.1) ?_
    exact Ideal.sum_mem _ fun Q' hQ' => Ideal.mul_mem_right _ _
      (Ideal.pow_le_pow_right (Nat.le_succ k)
        (hJImpl Q hQ Q' (Finset.mem_of_mem_erase hQ') (Finset.ne_of_mem_erase hQ')))
  obtain ⟨t, ht⟩ : ∃ t : 𝓞 K, ∏ σ : Gal(M/K), galRestrict (𝓞 K) K M (𝓞 M) σ Y =
      algebraMap (𝓞 K) (𝓞 M) t := ⟨_, prod_galRestrict_eq_norm (𝓞 K) K M (𝓞 M) Y⟩
  have hdvd : Y ∣ algebraMap (𝓞 K) (𝓞 M) t := by
    rw [← ht]
    have h1 := Finset.dvd_prod_of_mem (fun σ : Gal(M/K) => galRestrict (𝓞 K) K M (𝓞 M) σ Y)
      (Finset.mem_univ 1)
    simpa using h1
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨t, W * c, ?_, fun Q isMaximalInProof_12 hAevalEqZero_3 => Ideal.mul_mem_right _ _ (hWLePow Q ((hToSubringIff Q).2 ⟨isMaximalInProof_12, hAevalEqZero_3⟩)), ?_⟩
  · intro htp
    obtain ⟨LatticeSubmoduleCondition, hIdealExistsMaximalIdealLiesOverOf_2, hIdealExistsMaximalIdealLiesOverOf_6⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) p
    have hUnderEqOver : LatticeSubmoduleCondition.under (𝓞 K) = p := hIdealExistsMaximalIdealLiesOverOf_6.over.symm
    have hmem : algebraMap (𝓞 K) (𝓞 M) t ∈ LatticeSubmoduleCondition := by
      rw [← hUnderEqOver] at htp
      exact Ideal.mem_comap.1 htp
    rw [← ht] at hmem
    obtain ⟨σ, -, hσ⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hIdealExistsMaximalIdealLiesOverOf_2.isPrime)).1 hmem
    set IsNoetherianRingIsAlgebraicCondition : Ideal (𝓞 M) := LatticeSubmoduleCondition.comap (galRestrict (𝓞 K) K M (𝓞 M) σ) with hQ1Impl
    have hIsMaximalIdentity_3 : IsNoetherianRingIsAlgebraicCondition.IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ (EquivLike.surjective _)
    have hUnderIdentity_2 : IsNoetherianRingIsAlgebraicCondition.under (𝓞 K) = p := by
      rw [← hUnderEqOver]
      ext x
      change algebraMap (𝓞 K) (𝓞 M) x ∈ IsNoetherianRingIsAlgebraicCondition ↔ algebraMap (𝓞 K) (𝓞 M) x ∈ LatticeSubmoduleCondition
      rw [hQ1Impl, Ideal.mem_comap, AlgEquiv.commutes]
    exact hMulLeAlgebraicNumbers IsNoetherianRingIsAlgebraicCondition ((hToSubringIff IsNoetherianRingIsAlgebraicCondition).2 ⟨hIsMaximalIdentity_3, hUnderIdentity_2⟩) (Ideal.mem_comap.2 hσ)
  · have h1 : algebraMap K M (t : K) = ((algebraMap (𝓞 K) (𝓞 M) t : 𝓞 M) : M) := rfl
    rw [h1, hc, show ((Y * c : 𝓞 M) : M) = (Y : M) * (c : M) from rfl,
      show ((W * c : 𝓞 M) : M) = (W : M) * (c : M) from rfl, hWY]
    ring
end PrimesOverFinitePrimesOverTheory
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/WMemIdeal.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
namespace PrimesOverFinitePrimesOverTheory
open NumberField IsDedekindDomain
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
theorem wMemIdeal {p : Ideal (𝓞 K)} (hp : p.IsMaximal) (hp0 : p ≠ ⊥) :
    ∃ N : ℕ, ∀ (n : ℕ) (w : 𝓞 M),
      (∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = p → w ∈ Q ^ (N * n)) →
        w ∈ Ideal.map (algebraMap (𝓞 K) (𝓞 M)) (p ^ n) := by
  classical
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 M)) :=
    FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M)
  have hJ0Impl : Ideal.map (algebraMap (𝓞 K) (𝓞 M)) p ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective hinj).not.mpr hp0
  have hfin : (p.primesOver (𝓞 M)).Finite := IsDedekindDomain.primesOver_finite p (𝓞 M)
  have hmem : ∀ Q : Ideal (𝓞 M), Q ∈ hfin.toFinset ↔ Q.IsPrime ∧ Q.LiesOver p := by
    intro Q
    simp [Ideal.primesOver]
  have hmax : ∀ Q ∈ hfin.toFinset, Q.IsMaximal := by
    intro Q hQ
    have hQ' : Q ∈ p.primesOver (𝓞 M) := (Set.Finite.mem_toFinset hfin).mp hQ
    exact hQ'.1.isMaximal (Ideal.ne_bot_of_mem_primesOver hp0 hQ')
  have hIJ : (∏ Q ∈ hfin.toFinset, Q) ≤ (Ideal.map (algebraMap (𝓞 K) (𝓞 M)) p).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro P ⟨hJP, hP⟩
    have hP0 : P ≠ ⊥ := fun h => hJ0Impl (le_bot_iff.mp (h ▸ hJP))
    have hpP : p ≤ P.under (𝓞 K) := Ideal.map_le_iff_le_comap.mp hJP
    have hupImpl : p = P.under (𝓞 K) :=
      hp.eq_of_le (Ideal.IsPrime.ne_top (Ideal.IsPrime.under (𝓞 K) P)) hpP
    have hPs : P ∈ hfin.toFinset := (hmem P).mpr ⟨hP, ⟨hupImpl⟩⟩
    exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hPs)
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hIJ
    (IsNoetherian.noetherian (∏ Q ∈ hfin.toFinset, Q))
  refine ⟨N, fun n w hw => ?_⟩
  have hcop : (hfin.toFinset : Set (Ideal (𝓞 M))).Pairwise
      (Function.onFun IsCoprime fun Q : Ideal (𝓞 M) => Q ^ (N * n)) := by
    intro Q hQ Q' hQ' hNeInProof
    have h1 : IsCoprime Q Q' := Ideal.isCoprime_iff_sup_eq.mpr
      ((hmax Q hQ).coprime_of_ne (hmax Q' hQ') hNeInProof)
    exact h1.pow
  have hw' : w ∈ ∏ Q ∈ hfin.toFinset, Q ^ (N * n) := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime hcop]
    simp only [Submodule.mem_iInf]
    intro Q hQ
    obtain ⟨-, hQl⟩ := (hmem Q).mp hQ
    exact hw Q (hmax Q hQ) hQl.over.symm
  rw [Finset.prod_pow, pow_mul] at hw'
  rw [Ideal.map_pow]
  exact Ideal.pow_right_mono hN n hw'
end PrimesOverFinitePrimesOverTheory
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/IdealLeSub.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
namespace PrimesOverFinitePrimesOverTheory
open NumberField IsDedekindDomain
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
private lemma mulEqAdd_88 (a b : ℤ) : zwPow a * zwPow b = zwPow (a + b) := by
  unfold zwPow
  rw [← WithZero.coe_mul, ← ofAdd_add, neg_add]
private lemma unfoldWithZeroLe_3 {a b : ℤ} (h : b ≤ a) : zwPow a ≤ zwPow b := by
  unfold zwPow
  exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (neg_le_neg h))
private lemma xBound_31 (x : WithZero (Multiplicative ℤ)) :
    ∃ e : ℕ, x ≤ zwPow (-(e : ℤ)) := by
  induction x using WithZero.recZeroCoe with
  | zero => exact ⟨0, zero_le⟩
  | coe g =>
    refine ⟨(Multiplicative.toAdd g).toNat, ?_⟩
    unfold zwPow
    rw [neg_neg]
    refine WithZero.coe_le_coe.mpr ?_
    rw [← Multiplicative.toAdd_le, toAdd_ofAdd]
    exact Int.self_le_toNat _
private lemma existsXBoundSingleLeSum {J : Type} [Fintype J]
    (f : J → WithZero (Multiplicative ℤ)) : ∃ e : ℕ, ∀ j, f j ≤ zwPow (-(e : ℤ)) := by
  choose g hg using fun j => xBound_31 (f j)
  refine ⟨∑ j, g j, fun j => (hg j).trans (unfoldWithZeroLe_3 ?_)⟩
  have h := Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact neg_le_neg (by exact_mod_cast h)
private lemma valuationBound_100 {ι : Type} [Fintype ι] (b : Module.Basis ι K M)
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ e : ℕ, ∀ (y : 𝓞 M) (i : ι), v.valuation K (b.repr (y : M) i) ≤ zwPow (-(e : ℤ)) := by
  obtain ⟨e, he⟩ := existsXBoundSingleLeSum
    (fun p : Module.Free.ChooseBasisIndex ℤ (𝓞 M) × ι =>
      v.valuation K (b.repr ((RingOfIntegers.basis M p.1 : 𝓞 M) : M) p.2))
  refine ⟨e, fun y i => ?_⟩
  have hy : (y : M) = ∑ l, (RingOfIntegers.basis M).repr y l •
      ((RingOfIntegers.basis M l : 𝓞 M) : M) := by
    conv_lhs => rw [← (RingOfIntegers.basis M).sum_repr y]
    push_cast
    rfl
  rw [hy, map_sum, Finsupp.finsetSum_apply]
  refine Valuation.map_sum_le _ (fun l _ => ?_)
  rw [map_zsmul, Finsupp.smul_apply, zsmul_eq_mul, Valuation.map_mul]
  have hc : v.valuation K (((RingOfIntegers.basis M).repr y l : ℤ) : K) ≤ 1 := by
    have h := v.valuation_le_one (K := K) (((RingOfIntegers.basis M).repr y l : ℤ) : 𝓞 K)
    exact_mod_cast h
  calc _ ≤ 1 * zwPow (-(e : ℤ)) := mul_le_mul' hc (he (l, i))
    _ = _ := one_mul _
theorem idealLeSub {ι : Type} [Fintype ι] (b : Module.Basis ι K M)
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ e : ℕ, ∀ (n : ℕ) (w : 𝓞 M), w ∈ Ideal.map (algebraMap (𝓞 K) (𝓞 M)) (v.asIdeal ^ n) →
      ∀ i, v.valuation K (b.repr (w : M) i) ≤ zwPow ((n : ℤ) - e) := by
  obtain ⟨e, he⟩ := valuationBound_100 b v
  refine ⟨e, fun n w hw i => ?_⟩
  have hw' : w ∈ (v.asIdeal ^ n) • (⊤ : Submodule (𝓞 K) (𝓞 M)) := by
    rw [Ideal.smul_top_eq_map]
    exact hw
  refine Submodule.smul_induction_on
    (p := fun x : 𝓞 M => v.valuation K (b.repr (x : M) i) ≤ zwPow ((n : ℤ) - e)) hw' ?_ ?_
  · intro r hr x _
    have hcoe : ((r • x : 𝓞 M) : M) = (algebraMap (𝓞 K) K r) • (x : M) := by
      rw [Algebra.smul_def, Algebra.smul_def]
      rfl
    show v.valuation K (b.repr ((r • x : 𝓞 M) : M) i) ≤ zwPow ((n : ℤ) - e)
    rw [hcoe, map_smul, Finsupp.smul_apply, smul_eq_mul, Valuation.map_mul,
      v.valuation_of_algebraMap]
    have hr' : v.intValuation r ≤ zwPow (n : ℤ) :=
      (v.intValuation_le_pow_iff_mem r n).mpr hr
    calc _ ≤ zwPow (n : ℤ) * zwPow (-(e : ℤ)) := mul_le_mul' hr' (he x i)
      _ = _ := by rw [mulEqAdd_88, sub_eq_add_neg]
  · intro x y hx hy
    show v.valuation K (b.repr ((x + y : 𝓞 M) : M) i) ≤ zwPow ((n : ℤ) - e)
    push_cast
    rw [map_add, Finsupp.add_apply]
    exact Valuation.map_add_le _ hx hy
end PrimesOverFinitePrimesOverTheory
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/Subgroup.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
theorem hqGrp_77 (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α)
    (hint : IsIntegral ℤ α) (c : ℕ) (h1 : (1 : (v.adicCompletion K ⊗[K] M)) ∈ wpInv K M v α (-(c : ℤ)))
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ wpInv K M v α i → y ∈ wpInv K M v α j →
      x * y ∈ wpInv K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) :
    let W : Subgroup Mˣ := (hqAdicSub K M v α j).comap
      (Units.map (Algebra.TensorProduct.includeRight : M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom)
    (∀ σ : Gal(M/K), ∀ w ∈ W, Units.map (σ : M →* M) w ∈ W) ∧
    (∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = v.asIdeal → W ≤ hqGrp_20 M Q 0) ∧
    ∃ k : ℕ, (⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = v.asIdeal), hqGrp_20 M Q k) ≤ W := by
  intro W
  classical
  obtain ⟨B, hB, hAdicCompletion_3⟩ := adicCompletionIffValued (v := v) α hα
  have hcard : Fintype.card Gal(M/K) = Module.finrank K M := by
    rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank K M
  let b : Module.Basis Gal(M/K) K M := basisOfLinearIndependentOfCardEqFinrank hα hcard
  have hb : ∀ τ, b τ = τ α := fun τ => by
    simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hcoord : ∀ (m : M) τ, B.repr ((1 : v.adicCompletion K) ⊗ₜ[K] m) τ =
      algebraMap K (v.adicCompletion K) (b.repr m τ) := by
    intro m τ
    have hsum : (1 : v.adicCompletion K) ⊗ₜ[K] m =
        ∑ σ, algebraMap K (v.adicCompletion K) (b.repr m σ) • B σ := by
      conv_lhs => rw [← b.sum_repr m]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hB σ, TensorProduct.tmul_smul, algebraMap_smul, hb σ]
    rw [hsum, B.repr_sum_self]
  have hvalImpl : ∀ a : K, Valued.v (algebraMap K (v.adicCompletion K) a) = v.valuation K a := fun a =>
    IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v a
  have hmem : ∀ (m : M) (i : ℤ), (1 : v.adicCompletion K) ⊗ₜ[K] m ∈ wpInv K M v α i ↔
      ∀ τ, v.valuation K (b.repr m τ) ≤ zwPow i := by
    intro m i
    rw [hAdicCompletion_3]
    simp only [hcoord, hvalImpl]
  have hWl : ∀ y : Mˣ, y ∈ W ↔ (1 : v.adicCompletion K) ⊗ₜ[K] ((y : M) - 1) ∈ wpInv K M v α j := by
    intro y
    change Units.map _ y ∈ hqAdicSub K M v α j ↔ _
    rw [adicCompletionIff α hα c hmul j hj]
    simp only [Units.coe_map, MonoidHom.coe_coe, AlgHom.coe_toMonoidHom,
      Algebra.TensorProduct.includeRight_apply]
    rw [TensorProduct.tmul_sub, ← Algebra.TensorProduct.one_def]
    rfl
  have hW : ∀ y : Mˣ, y ∈ W ↔ ∀ τ, v.valuation K (b.repr ((y : M) - 1) τ) ≤ zwPow j := by
    intro y
    rw [hWl, hmem]
  have hcoe : ∀ r : 𝓞 K, algebraMap (𝓞 M) M (algebraMap (𝓞 K) (𝓞 M) r) =
      algebraMap K M (algebraMap (𝓞 K) K r) := fun r => rfl
  have hexpImpl : zwPow j < 1 := by
    unfold zwPow
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt]
    omega
  refine ⟨fun σ w hw => ?_, fun Q hQ hQp => ?_, ?_⟩
  · rw [hWl] at hw ⊢
    have hact : (1 : v.adicCompletion K) ⊗ₜ[K] ((Units.map (σ : M →* M) w : M) - 1) =
        adicAct K M (v.adicCompletion K) σ ((1 : v.adicCompletion K) ⊗ₜ[K] ((w : M) - 1)) := by
      simp [adicAct, map_sub]
    rw [hact]
    exact arithmeticActionMembership_5 α σ j _ hw
  · intro y hy
    rw [hW] at hy
    have hQc : ∀ r : 𝓞 K, r ∈ v.asIdeal → algebraMap (𝓞 K) (𝓞 M) r ∈ Q := by
      intro r hr
      rw [← hQp] at hr
      exact hr
    have key : ∀ s : Finset Gal(M/K), ∃ (t : 𝓞 K) (z : 𝓞 M), t ∉ v.asIdeal ∧ z ∈ Q ∧
        algebraMap K M (t : K) * (∑ τ ∈ s, b.repr ((y : M) - 1) τ • τ α) = (z : M) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨1, 0, v.isPrime.ne_top ∘ (Ideal.eq_top_iff_one _).mpr, Q.zero_mem, by simp⟩
      | insert τ s hτ ih =>
        obtain ⟨t, z, ht, hz, htzImpl⟩ := ih
        have hle : v.valuation K (b.repr ((y : M) - 1) τ) ≤ 1 := (hy τ).trans hexpImpl.le
        obtain ⟨n, d, hnd⟩ :=
          IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer v _ hle
        have hd1Impl : v.valuation K (algebraMap (𝓞 K) K (d : 𝓞 K)) = 1 := by
          rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
          exact (v.intValuation_eq_one_iff_mem_primeCompl _).mpr d.2
        have hn : n ∈ v.asIdeal := by
          rw [← IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := K)]
          have := congrArg (v.valuation K) hnd
          rw [map_mul, hd1Impl, mul_one] at this
          change v.valuation K (algebraMap (𝓞 K) K n) < 1
          rw [← this]
          exact (hy τ).trans_lt hexpImpl
        have hIsIntegralIdentity_41 : IsIntegral ℤ (τ α) := hint.map (τ : M →ₐ[K] M)
        refine ⟨t * d, z * algebraMap (𝓞 K) (𝓞 M) d + algebraMap (𝓞 K) (𝓞 M) (t * n) * ⟨τ α, hIsIntegralIdentity_41⟩,
          ?_, ?_, ?_⟩
        · intro hmem
          rcases v.isPrime.mem_or_mem hmem with h | h
          · exact ht h
          · exact d.2 h
        · exact Q.add_mem (Q.mul_mem_right _ hz) (Q.mul_mem_right _ (hQc _ (v.asIdeal.mul_mem_left _ hn)))
        · have hToListEqSublist := congrArg (algebraMap K M) hnd
          rw [map_mul] at hToListEqSublist
          rw [Finset.sum_insert hτ]
          simp only [RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, hcoe, RingOfIntegers.map_mk,
            Algebra.smul_def] at htzImpl hToListEqSublist ⊢
          have hp : (algebraMap (𝓞 M) M) ((algebraMap (𝓞 K) (𝓞 M)) t * (algebraMap (𝓞 K) (𝓞 M)) n *
              ⟨τ α, hIsIntegralIdentity_41⟩) = algebraMap K M (algebraMap (𝓞 K) K t) *
              algebraMap K M (algebraMap (𝓞 K) K n) * τ α := rfl
          linear_combination (algebraMap K M (algebraMap (𝓞 K) K d)) * htzImpl +
            (algebraMap K M (algebraMap (𝓞 K) K t) * τ α) * hToListEqSublist - hp
    obtain ⟨t, z, ht, hz, htzImpl⟩ := key Finset.univ
    have hsum : (∑ τ ∈ Finset.univ, b.repr ((y : M) - 1) τ • τ α) = (y : M) - 1 := by
      conv_rhs => rw [← b.sum_repr ((y : M) - 1)]
      simp only [hb]
    rw [hsum] at htzImpl
    have hQMembership : algebraMap (𝓞 K) (𝓞 M) t ∉ Q := by
      intro h
      apply ht
      rw [← hQp]
      exact h
    apply Subgroup.subset_closure
    refine ⟨z + algebraMap (𝓞 K) (𝓞 M) t, algebraMap (𝓞 K) (𝓞 M) t, ?_, hQMembership, ?_, by simp⟩
    · intro h
      exact hQMembership (by simpa using Q.sub_mem h hz)
    · simp only [RingOfIntegers.coe_eq_algebraMap, map_add, hcoe] at htzImpl ⊢
      rw [← htzImpl]
      ring
  · obtain ⟨N, hN⟩ := PrimesOverFinitePrimesOverTheory.wMemIdeal (M := M) v.isMaximal v.ne_bot
    obtain ⟨e, he⟩ := PrimesOverFinitePrimesOverTheory.idealLeSub b v
    refine ⟨N * (j + e).toNat, fun y hy => ?_⟩
    rw [hW]
    have hloc : ∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = v.asIdeal →
        ∃ y' z : 𝓞 M, y' ∉ Q ∧ z ∈ Q ^ (N * (j + e).toNat) ∧ ((y : M) - 1) * (y' : M) = (z : M) := by
      intro Q hQ hQp
      have hyQ := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hy Q) ⟨hQ, hQp⟩
      haveI := hQ.isPrime
      obtain ⟨x, y', hx, hy', hxy, hsub⟩ := (powIff Q _ y).mp hyQ
      refine ⟨y', x - y', hy', hsub, ?_⟩
      simp only [RingOfIntegers.coe_eq_algebraMap, map_sub] at hxy ⊢
      rw [sub_mul, one_mul, hxy]
    obtain ⟨t, w, ht, hw, htwImpl⟩ := PrimesOverFinitePrimesOverTheory.algebraMapIdentity_274 v.isMaximal _ _ hloc
    have hwmImpl := hN _ w hw
    intro τ
    have h2 := he _ w hwmImpl τ
    rw [← htwImpl, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul] at h2
    have ht1Impl : v.valuation K (t : K) = 1 := by
      rw [RingOfIntegers.coe_eq_algebraMap, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
      exact (v.intValuation_eq_one_iff_mem_primeCompl _).mpr ht
    rw [ht1Impl, one_mul] at h2
    refine h2.trans ?_
    unfold zwPow
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
    omega
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/AdicCompletionIdentity.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
private theorem wBoundLocalAdic (γ : WithZero (Multiplicative ℤ)) : ∃ n : ℤ, γ ≤ zwPow (-n) := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact ⟨0, zero_le⟩
  | coe g =>
    refine ⟨Multiplicative.toAdd g, le_of_eq ?_⟩
    simp [zwPow]
private theorem unfoldWithZeroLeLocalAdic (a b : ℤ) (h : a ≤ b) : zwPow (-a) ≤ zwPow (-b) := by
  unfold zwPow
  exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (by omega))
private theorem tendstoIdentity (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (y : v.adicCompletion K)
    (k : ℤ) : ∃ a : K, Valued.v (y - algebraMap K (v.adicCompletion K) a) ≤ zwPow k := by
  obtain ⟨b, hb⟩ := IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_surjective K v (zwPow k)
  have hb0Impl : Valued.v b ≠ 0 := by
    rw [hb]; exact WithZero.coe_ne_zero
  have hr : (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ))).restrict b ≠ 0 :=
    ((Valuation.restrict_pos_iff _ b).mpr (zero_lt_iff.mpr hb0Impl)).ne'
  have hS : {z : v.adicCompletion K | Valued.v (z - y) < Valued.v b} ∈ nhds y := by
    rw [Valued.mem_nhds]
    exact ⟨Units.mk0 _ hr, fun z hz => (Valuation.restrict_lt_iff _).mp hz⟩
  obtain ⟨a, ha⟩ := (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap (K := K) (v := v)).mem_nhds hS
  refine ⟨a, ?_⟩
  have ha' : Valued.v (algebraMap K (v.adicCompletion K) a - y) < Valued.v b := ha
  rw [Valuation.map_sub_swap, ← hb]
  exact ha'.le
theorem adicCompletionIdentity_2 (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ wpInv K M v α i → y ∈ wpInv K M v α j →
      x * y ∈ wpInv K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (x : (v.adicCompletion K ⊗[K] M)ˣ) :
    ∃ y : Mˣ, ∃ w ∈ hqAdicSub K M v α j,
      (x : (v.adicCompletion K ⊗[K] M)) = (1 ⊗ₜ[K] (y : M)) * (w : (v.adicCompletion K ⊗[K] M)) := by
  classical
  obtain ⟨B, hB, submoduleSpanInProof_52⟩ := adicCompletionIffValued (K := K) (M := M) (v := v) α hα
  choose n hn using fun τ => wBoundLocalAdic
    (Valued.v (B.repr ((x⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : v.adicCompletion K ⊗[K] M) τ))
  obtain ⟨N, hN⟩ := Finite.exists_le n
  have levelInProof_20 : ((x⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : v.adicCompletion K ⊗[K] M) ∈
      wpInv K M v α (-N) :=
    (submoduleSpanInProof_52 _ _).2 fun τ => (hn τ).trans (unfoldWithZeroLeLocalAdic _ _ (hN τ))
  choose a ha using fun τ => tendstoIdentity v (B.repr (x : v.adicCompletion K ⊗[K] M) τ) (j + N + c)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : M, y₀ = ∑ τ, a τ • τ α := ⟨_, rfl⟩
  have hx : (x : v.adicCompletion K ⊗[K] M) =
      ∑ τ, B.repr (x : v.adicCompletion K ⊗[K] M) τ ⊗ₜ[K] τ α := by
    conv_lhs => rw [← B.sum_repr (x : v.adicCompletion K ⊗[K] M)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hB, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hy : (1 : v.adicCompletion K) ⊗ₜ[K] y₀ =
      ∑ τ, algebraMap K (v.adicCompletion K) (a τ) ⊗ₜ[K] τ α := by
    rw [hy₀, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
  have hδ : (x : v.adicCompletion K ⊗[K] M) - 1 ⊗ₜ[K] y₀ ∈ wpInv K M v α (j + N + c) := by
    rw [hy]
    nth_rewrite 1 [hx]
    rw [← Finset.sum_sub_distrib]
    refine AddSubgroup.sum_mem _ fun τ _ => ?_
    rw [← TensorProduct.sub_tmul]
    exact AddSubgroup.subset_closure ⟨_, τ, ha τ, rfl⟩
  have hm := hmul _ _ _ _ levelInProof_20 hδ
  have hidx : -N + (j + N + c) - (c : ℤ) = j := by ring
  rw [hidx] at hm
  obtain ⟨w', hw'⟩ : ∃ w' : v.adicCompletion K ⊗[K] M, w' = 1 +
      -(((x⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : v.adicCompletion K ⊗[K] M) *
        ((x : v.adicCompletion K ⊗[K] M) - 1 ⊗ₜ[K] y₀)) := ⟨_, rfl⟩
  have hu : IsUnit w' := by
    rw [hw']
    exact isUnitInProof_28 α hα c hmul j hj _ (neg_mem hm)
  have hxw : (1 : v.adicCompletion K) ⊗ₜ[K] y₀ = (x : v.adicCompletion K ⊗[K] M) * w' := by
    rw [hw', mul_add, mul_one, mul_neg, ← mul_assoc, Units.mul_inv, one_mul]
    abel
  have hy0 : y₀ ≠ 0 := by
    intro h0
    rw [h0, TensorProduct.tmul_zero] at hxw
    have hIsUnitIdentity_6 : IsUnit (0 : v.adicCompletion K ⊗[K] M) := hxw ▸ (x.isUnit.mul hu)
    have h01Impl : (0 : v.adicCompletion K ⊗[K] M) = 1 := isUnit_zero_iff.mp hIsUnitIdentity_6
    apply B.ne_zero (1 : Gal(M/K))
    rw [← mul_one (B 1), ← h01Impl, mul_zero]
  refine ⟨Units.mk0 y₀ hy0, hu.unit⁻¹, ?_, ?_⟩
  · refine inv_mem (Subgroup.subset_closure ?_)
    show ((hu.unit : (v.adicCompletion K ⊗[K] M)ˣ) : v.adicCompletion K ⊗[K] M) - 1 ∈ wpInv K M v α j
    rw [IsUnit.unit_spec, hw', add_sub_cancel_left]
    exact neg_mem hm
  · rw [Units.val_mk0, hxw]
    exact (Units.mul_inv_cancel_right (x : v.adicCompletion K ⊗[K] M) hu.unit).symm
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/ComapEqIdeal.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
namespace GalRestrictUnderTheory
open NumberField
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
theorem comapEqIdeal_2 (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ)
    (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    ∃ π : Equiv.Perm {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p},
      (∀ Q, (π Q).1 = Q.1.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)) ∧ π ^ orderOf σ = 1 ∧
      (∀ Q Q', ∃ i : ℕ, (π ^ i) Q = Q') ∧
      Finite {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} ∧
      0 < cardIdeal K M p ∧ cardIdeal K M p ∣ orderOf σ := by
  classical
  have := hp
  set g := galRestrict (𝓞 K) K M (𝓞 M) with hg
  have hcomp : ∀ (τ₁ τ₂ : Gal(M/K)) (Q : Ideal (𝓞 M)),
      Q.comap (g (τ₁ * τ₂)) = (Q.comap (g τ₁)).comap (g τ₂) := by
    intro τ₁ τ₂ Q
    ext x
    simp [Ideal.mem_comap, map_mul, AlgEquiv.mul_apply]
  have honeImpl : ∀ Q : Ideal (𝓞 M), Q.comap (g 1) = Q := by
    intro Q
    ext x
    simp [Ideal.mem_comap, map_one, AlgEquiv.one_apply]
  have hmem : ∀ (τ : Gal(M/K)) (Q : {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p}),
      (Q.1.comap (g τ)).IsMaximal ∧ (Q.1.comap (g τ)).under (𝓞 K) = p := by
    rintro τ ⟨Q, isMaximalInProof_12, rfl⟩
    have := isMaximalInProof_12
    refine ⟨Ideal.comap_isMaximal_of_surjective _ (g τ).surjective, ?_⟩
    ext x
    simp [Ideal.under_def, Ideal.mem_comap, AlgEquiv.commutes]
  let φ : Gal(M/K) → {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} →
      {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} :=
    fun τ Q => ⟨Q.1.comap (g τ), hmem τ Q⟩
  have hValuationIdentityIdentity_13 : ∀ τ₁ τ₂ Q, φ (τ₁ * τ₂) Q = φ τ₂ (φ τ₁ Q) :=
    fun τ₁ τ₂ Q => Subtype.ext (hcomp τ₁ τ₂ Q.1)
  have hSubtypeIdentity_11 : ∀ Q, φ 1 Q = Q := fun Q => Subtype.ext (honeImpl Q.1)
  let π : Equiv.Perm {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} :=
    { toFun := φ σ
      invFun := φ σ⁻¹
      left_inv := fun Q => by rw [← hValuationIdentityIdentity_13, mul_inv_cancel, hSubtypeIdentity_11]
      right_inv := fun Q => by rw [← hValuationIdentityIdentity_13, inv_mul_cancel, hSubtypeIdentity_11] }
  have hpowImpl : ∀ (i : ℕ) Q, (π ^ i) Q = φ (σ ^ i) Q := by
    intro i
    induction i with
    | zero => intro Q; rw [pow_zero, pow_zero, hSubtypeIdentity_11]; rfl
    | succ i ih =>
      intro Q
      rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ', hValuationIdentityIdentity_13]
      rfl
  have hn : 0 < orderOf σ := orderOf_pos σ
  have hRingHomIdentity_6 : π ^ orderOf σ = 1 := by
    refine Equiv.ext fun Q => ?_
    rw [hpowImpl, pow_orderOf_eq_one, hSubtypeIdentity_11, Equiv.Perm.one_apply]
  have htrans : ∀ Q Q' : {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p},
      ∃ i : ℕ, (π ^ i) Q = Q' := by
    intro Q Q'
    have hQ : Q.1 ∈ Ideal.primesOver p (𝓞 M) := ⟨Q.2.1.isPrime, ⟨Q.2.2.symm⟩⟩
    have hQ' : Q'.1 ∈ Ideal.primesOver p (𝓞 M) := ⟨Q'.2.1.isPrime, ⟨Q'.2.2.symm⟩⟩
    obtain ⟨τ, hτ⟩ := Ideal.exists_comap_galRestrict_eq (𝓞 K) K M (𝓞 M) hQ hQ'
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hσ τ)
    refine ⟨(j % (orderOf σ : ℤ)).toNat, Subtype.ext ?_⟩
    rw [hpowImpl]
    show Q.1.comap (g (σ ^ (j % (orderOf σ : ℤ)).toNat)) = Q'.1
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hn.ne')),
      zpow_mod_orderOf, hτ]
  obtain ⟨Q₀, hIdealExistsMaximalIdealLiesOverOf, hIdealExistsIdealOverMaximalOfIs⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 M) p
    (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M))]
      exact bot_le)
  let q₀ : {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} := ⟨Q₀, hIdealExistsMaximalIdealLiesOverOf, hIdealExistsIdealOverMaximalOfIs⟩
  have hfin : Finite {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} := by
    refine Finite.of_surjective (fun i : Fin (orderOf σ) => (π ^ (i : ℕ)) q₀) ?_
    intro Q'
    obtain ⟨i, hi⟩ := htrans q₀ Q'
    refine ⟨⟨i % orderOf σ, Nat.mod_lt _ hn⟩, ?_⟩
    show (π ^ (i % orderOf σ)) q₀ = Q'
    rw [hpowImpl, pow_mod_orderOf, ← hpowImpl, hi]
  have hdvd : Nat.card {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} ∣ orderOf σ := by
    have hColMembership : MulAction.orbit (Subgroup.zpowers π) q₀ = Set.univ := by
      ext Q
      simp only [Set.mem_univ, iff_true]
      obtain ⟨i, hi⟩ := htrans q₀ Q
      exact ⟨⟨π ^ i, Subgroup.npow_mem_zpowers π i⟩, hi⟩
    have h1 := MulAction.index_stabilizer (Subgroup.zpowers π) q₀
    rw [hColMembership, Set.ncard_univ] at h1
    rw [← h1]
    refine (Subgroup.index_dvd_card _).trans ?_
    rw [Nat.card_zpowers]
    exact orderOf_dvd_of_pow_eq_one hRingHomIdentity_6
  refine ⟨π, fun Q => rfl, hRingHomIdentity_6, htrans, hfin, ?_, hdvd⟩
  have : Nonempty {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} := ⟨q₀⟩
  unfold cardIdeal
  exact Nat.card_pos (α := {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p})
end GalRestrictUnderTheory
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/KummerIndexBounds/SurjectiveEqMultiplicative.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
namespace GalRestrictUnderTheory
open NumberField
open IsDedekindDomain FractionalIdeal
private noncomputable def heightOneSpectrum_28 (M : Type) [Field M] [NumberField M] (Q : Ideal (𝓞 M))
    (hQ : Q.IsMaximal) : HeightOneSpectrum (𝓞 M) :=
  ⟨Q, hQ.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField M)⟩
private noncomputable def valuationIdentity (M : Type) [Field M] [NumberField M] (v : HeightOneSpectrum (𝓞 M))
    (z : M) : ℤ :=
  count M v (spanSingleton (nonZeroDivisors (𝓞 M)) z)
private theorem orderIdentity_2 (M : Type) [Field M] [NumberField M] (v : HeightOneSpectrum (𝓞 M))
    (z w : M) (hz : z ≠ 0) (hw : w ≠ 0) : valuationIdentity M v (z * w) = valuationIdentity M v z + valuationIdentity M v w := by
  unfold valuationIdentity
  rw [← spanSingleton_mul_spanSingleton, count_mul M v (spanSingleton_ne_zero_iff.mpr hz)
    (spanSingleton_ne_zero_iff.mpr hw)]
private theorem valuationIdentityIffExp (M : Type) [Field M] [NumberField M] (v : HeightOneSpectrum (𝓞 M)) :
    valuationIdentity M v 1 = 0 := by
  unfold valuationIdentity
  rw [spanSingleton_one, count_one]
private theorem valuationIdentityIdentity_2 (M : Type) [Field M] [NumberField M] (v : HeightOneSpectrum (𝓞 M))
    (z w : M) (hz : z ≠ 0) (hw : w ≠ 0) : valuationIdentity M v (z / w) = valuationIdentity M v z - valuationIdentity M v w := by
  have h := orderIdentity_2 M v (z / w) w (div_ne_zero hz hw) hw
  rw [div_mul_cancel₀ z hw] at h
  omega
private theorem valuationIdentityEqAsIdeal_2 (M : Type) [Field M] [NumberField M] (v : HeightOneSpectrum (𝓞 M))
    (r : 𝓞 M) (n : ℕ) (h1 : r ∈ v.asIdeal ^ n) (h2 : r ∉ v.asIdeal ^ (n + 1)) :
    valuationIdentity M v (algebraMap (𝓞 M) M r) = n := by
  have hr : r ≠ 0 := fun h => h2 (h ▸ Submodule.zero_mem _)
  have hs : Ideal.span {r} ≠ 0 := by
    rw [Ne, Submodule.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact hr
  unfold valuationIdentity
  rw [← coeIdeal_span_singleton, count_coe M v hs,
    Ideal.count_associates_factors_eq hs v.isPrime v.ne_bot,
    Ideal.count_normalizedFactors_eq (p := v.asIdeal)
      ((Ideal.span_singleton_le_iff_mem _).mpr h1)
      (by rwa [Ideal.span_singleton_le_iff_mem])]
private theorem cMemAsIdeal (M : Type) [Field M] [NumberField M] (v : HeightOneSpectrum (𝓞 M))
    (r : 𝓞 M) (hr : r ≠ 0) : ∃ n : ℕ, r ∈ v.asIdeal ^ n ∧ r ∉ v.asIdeal ^ (n + 1) := by
  classical
  have hex : ∃ n : ℕ, r ∉ v.asIdeal ^ n := by
    by_contra h
    push Not at h
    apply hr
    have hb := Ideal.iInf_pow_eq_bot_of_isDomain (I := v.asIdeal) v.isPrime.ne_top
    rw [← Ideal.mem_bot, ← hb, Ideal.mem_iInf]
    exact h
  have hn : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0, pow_zero, Ideal.one_eq_top] at this
    exact this Submodule.mem_top
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine ⟨m, ?_, ?_⟩
  · have := Nat.find_min hex (show m < Nat.find hex by omega)
    push Not at this
    exact this
  · rw [← Nat.succ_eq_add_one, ← hm]
    exact Nat.find_spec hex
private theorem galRestrictIffComap {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] (σ : Gal(M/K)) (I : Ideal (𝓞 M)) (r : 𝓞 M) (k : ℕ) :
    galRestrict (𝓞 K) K M (𝓞 M) σ r ∈ I ^ k ↔
      r ∈ (I.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)) ^ k := by
  set τ := galRestrict (𝓞 K) K M (𝓞 M) σ
  have e : ∀ J : Ideal (𝓞 M), J.comap τ = J.map (τ.symm : 𝓞 M →+* 𝓞 M) := by
    intro J
    exact (Ideal.map_comap_of_equiv (τ.symm : 𝓞 M ≃+* 𝓞 M)).symm
  rw [← Ideal.mem_comap, e, e, Ideal.map_pow]
private theorem valuationIdentityIdentity_138 {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] (σ : Gal(M/K)) (v w : HeightOneSpectrum (𝓞 M))
    (hw : w.asIdeal = v.asIdeal.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)) (r : 𝓞 M) (hr : r ≠ 0) :
    valuationIdentity M v (σ (algebraMap (𝓞 M) M r)) = valuationIdentity M w (algebraMap (𝓞 M) M r) := by
  obtain ⟨n, h1, h2⟩ := cMemAsIdeal M w r hr
  rw [← algebraMap_galRestrict_apply (𝓞 K) σ r, valuationIdentityEqAsIdeal_2 M w r n h1 h2]
  rw [hw, ← galRestrictIffComap] at h1 h2
  exact valuationIdentityEqAsIdeal_2 M v _ n h1 h2
private theorem yNeValuationIdentity_2 (M : Type) [Field M] [NumberField M] {ι : Type}
    [Fintype ι] [DecidableEq ι] (P : ι → HeightOneSpectrum (𝓞 M)) (hP : Function.Injective P) (i : ι) :
    ∃ y : 𝓞 M, y ≠ 0 ∧ ∀ j, valuationIdentity M (P j) (algebraMap (𝓞 M) M y) = if j = i then 1 else 0 := by
  classical
  obtain ⟨π, primrecSuccPolynomial, hAsIdealNotMem⟩ : ∃ π, π ∈ (P i).asIdeal ∧ π ∉ (P i).asIdeal ^ 2 := by
    have := Ideal.pow_lt_self (P i).asIdeal (P i).ne_bot (P i).isPrime.ne_top 2 le_rfl
    obtain ⟨π, h1, h2⟩ := SetLike.exists_of_lt this
    exact ⟨π, h1, h2⟩
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := Finset.univ)
    (fun j => (P j).asIdeal) (fun j => if j = i then 2 else 1)
    (fun j _ => Ideal.prime_of_isPrime (P j).ne_bot (P j).isPrime)
    (fun j _ k _ hjk h => hjk (hP (HeightOneSpectrum.ext h)))
    (fun j => if j.1 = i then π else 1)
  have hyi := hy i (Finset.mem_univ i)
  simp only [ite_true] at hyi
  have hy2 : y ∉ (P i).asIdeal ^ 2 := by
    intro h
    apply hAsIdealNotMem
    have := Ideal.sub_mem _ h hyi
    simpa using this
  have hy0 : y ≠ 0 := fun h => hy2 (h ▸ Submodule.zero_mem _)
  refine ⟨y, hy0, fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    simp only [ite_true]
    have hy1 : y ∈ (P j).asIdeal ^ 1 := by
      rw [pow_one]
      have h' := Ideal.pow_le_self (two_ne_zero) hyi
      have := Ideal.add_mem _ h' primrecSuccPolynomial
      simpa using this
    exact_mod_cast valuationIdentityEqAsIdeal_2 M (P j) y 1 hy1 hy2
  · have hyjImpl := hy j (Finset.mem_univ j)
    simp only [hj, ite_false, pow_one] at hyjImpl
    simp only [hj, ite_false]
    have hynImpl : y ∉ (P j).asIdeal ^ (0 + 1) := by
      intro h
      rw [zero_add, pow_one] at h
      have := Ideal.sub_mem _ h hyjImpl
      simp only [sub_sub_cancel] at this
      exact (P j).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr this)
    have := valuationIdentityEqAsIdeal_2 M (P j) y 0 (by simp) hynImpl
    exact_mod_cast this
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
theorem surjectiveEqMultiplicative (σ : Gal(M/K)) (p : Ideal (𝓞 K)) (hp : p.IsMaximal)
    (π : Equiv.Perm {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p})
    (hπ : ∀ Q, (π Q).1 = Q.1.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)) :
    ∃ φ : Mˣ →* Multiplicative ({Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → ℤ),
      Function.Surjective φ ∧
      (∀ x : Mˣ, φ x = 1 ↔ ∀ Q : {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p},
        x ∈ hqGrp_20 M Q.1 0) ∧
      ∀ x : Mˣ, φ (Units.map (σ : M →* M) x) =
        Multiplicative.ofAdd (Multiplicative.toAdd (φ x) ∘ π) := by
  classical
  let h : {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → HeightOneSpectrum (𝓞 M) :=
    fun Q => heightOneSpectrum_28 M Q.1 Q.2.1
  have hinj : Function.Injective h := fun Q Q' e =>
    Subtype.ext (congrArg HeightOneSpectrum.asIdeal e)
  have hInjectiveEqIsFractionRing_3 : Function.Injective (algebraMap (𝓞 M) M) := IsFractionRing.injective (𝓞 M) M
  let φ : Mˣ →* Multiplicative ({Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → ℤ) :=
    { toFun := fun x => Multiplicative.ofAdd (fun Q => valuationIdentity M (h Q) (x : M))
      map_one' := by
        apply Multiplicative.toAdd.injective
        funext Q
        simp only [toAdd_ofAdd, toAdd_one, Units.val_one, valuationIdentityIffExp, Pi.zero_apply]
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        funext Q
        simp only [toAdd_ofAdd, toAdd_mul, Pi.add_apply, Units.val_mul]
        exact orderIdentity_2 M _ _ _ x.ne_zero y.ne_zero }
  have hφ : ∀ x Q, Multiplicative.toAdd (φ x) Q = valuationIdentity M (h Q) (x : M) := fun _ _ => rfl
  have hp0 : Ideal.map (algebraMap (𝓞 K) (𝓞 M)) p ≠ 0 := by
    have hpb : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
    rw [Ne, Submodule.zero_eq_bot]
    exact Ideal.map_ne_bot_of_ne_bot hpb
  have hfin : Finite {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} := by
    have := (Ideal.finite_factors hp0).to_subtype
    refine Finite.of_injective
      (β := {v : HeightOneSpectrum (𝓞 M) | v.asIdeal ∣ Ideal.map (algebraMap (𝓞 K) (𝓞 M)) p})
      (fun Q => ⟨h Q, ?_⟩) ?_
    · show Q.1 ∣ _
      rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
      exact Q.2.2.ge
    · intro Q Q' e
      exact hinj (congrArg Subtype.val e)
  let _ := Fintype.ofFinite {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p}
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro f
    choose y hy0 hy using fun Q => yNeValuationIdentity_2 M h hinj Q
    let u : {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → Mˣ := fun Q =>
      Units.mk0 (algebraMap (𝓞 M) M (y Q)) ((map_ne_zero_iff _ hInjectiveEqIsFractionRing_3).mpr (hy0 Q))
    have hu : ∀ Q, φ (u Q) = Multiplicative.ofAdd (Pi.single Q 1) := by
      intro Q
      apply Multiplicative.toAdd.injective
      funext Q'
      rw [hφ, toAdd_ofAdd, Pi.single_apply]
      exact hy Q Q'
    refine ⟨∏ Q, u Q ^ (Multiplicative.toAdd f Q), ?_⟩
    rw [map_prod]
    simp only [map_zpow, hu, ← ofAdd_zsmul, ← ofAdd_sum]
    apply Multiplicative.toAdd.injective
    funext Q'
    simp [Finset.sum_apply, Pi.single_apply]
  · intro x
    have e1 : φ x = 1 ↔ ∀ Q, valuationIdentity M (h Q) (x : M) = 0 := by
      rw [← funext_iff (g := fun _ => (0 : ℤ))]
      constructor
      · intro e
        funext Q
        rw [← hφ, e]
        rfl
      · intro e
        apply Multiplicative.toAdd.injective
        funext Q
        rw [hφ]
        exact congrFun e Q
    rw [e1]
    exact forall_congr' fun Q => (HQField.subgroupIffFractionalIdeal (h Q) x).symm
  · intro x
    apply Multiplicative.toAdd.injective
    funext Q
    rw [toAdd_ofAdd, Function.comp_apply, hφ, hφ]
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 M) (x : M)
    have hb0Impl : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hb' : algebraMap (𝓞 M) M b ≠ 0 := (map_ne_zero_iff _ hInjectiveEqIsFractionRing_3).mpr hb0Impl
    have ha' : algebraMap (𝓞 M) M a ≠ 0 := by
      intro e
      rw [e, zero_div] at hab
      exact x.ne_zero hab.symm
    have ha0 : a ≠ 0 := fun e => ha' (by rw [e, map_zero])
    have hσ : ((Units.map (σ : M →* M) x : Mˣ) : M) = σ (algebraMap (𝓞 M) M a) / σ (algebraMap (𝓞 M) M b) := by
      change σ (x : M) = _
      rw [← hab, map_div₀]
    rw [hσ, ← hab, valuationIdentityIdentity_2 M _ _ _ ((map_ne_zero σ).mpr ha') ((map_ne_zero σ).mpr hb'),
      valuationIdentityIdentity_2 M _ _ _ ha' hb', valuationIdentityIdentity_138 σ (h Q) (h (π Q)) (hπ Q) a ha0,
      valuationIdentityIdentity_138 σ (h Q) (h (π Q)) (hπ Q) b hb0Impl]
end GalRestrictUnderTheory
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/KummerIndexBounds/IdealEqSubgroupOf.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
namespace GalRestrictUnderTheory
open NumberField
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private lemma isUnitIdeal_4 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (y : 𝓞 M) (hy : y ∉ Q) :
    IsUnit (Ideal.Quotient.mk (Q ^ k) y) := by
  have hlt : Q < Q ⊔ Ideal.span {y} :=
    lt_of_le_of_ne le_sup_left (fun h => hy (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self y)))
  have h1 : Q ⊔ Ideal.span {y} = ⊤ := hQ.out.2 _ hlt
  have h2 : IsCoprime Q (Ideal.span {y}) := Ideal.isCoprime_iff_sup_eq.mpr h1
  have h3 : Q ^ k ⊔ Ideal.span {y} = ⊤ := Ideal.isCoprime_iff_sup_eq.mp (h2.pow_left)
  have h4 : (1 : 𝓞 M) ∈ Q ^ k ⊔ Ideal.span {y} := h3 ▸ Submodule.mem_top
  obtain ⟨a, ha, z, hz, hHouseEqBy⟩ := Submodule.mem_sup.mp h4
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have h0 : Ideal.Quotient.mk (Q ^ k) a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have h5 : Ideal.Quotient.mk (Q ^ k) (a + c * y) = 1 := by rw [hHouseEqBy, map_one]
  rw [map_add, h0, zero_add, map_mul, mul_comm] at h5
  exact isUnit_iff_exists_inv.mpr ⟨_, h5⟩
private noncomputable def detNeAlgebraMap (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (y : 𝓞 M) (hy : y ∉ Q) :
    (𝓞 M ⧸ Q ^ k)ˣ :=
  (isUnitIdeal_4 Q hQ k y hy).unit
private lemma powEqIdeal_3 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (y : 𝓞 M) (hy : y ∉ Q) :
    ((detNeAlgebraMap Q hQ k y hy : (𝓞 M ⧸ Q ^ k)ˣ) : 𝓞 M ⧸ Q ^ k) = Ideal.Quotient.mk (Q ^ k) y :=
  IsUnit.unit_spec _
private lemma idealBound_2 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (a : Mˣ) (ha : a ∈ hqGrp_20 M Q 0) :
    ∃ idealQuotient : 𝓞 M × 𝓞 M, idealQuotient.1 ∉ Q ∧ idealQuotient.2 ∉ Q ∧ (a : M) * (idealQuotient.2 : M) = (idealQuotient.1 : M) := by
  have := hQ.isPrime
  obtain ⟨x, y, hx, hy, h, -⟩ := (powIff (K := M) Q 0 a).mp ha
  exact ⟨(x, y), hx, hy, h⟩
private noncomputable def injectiveGt (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (a : Mˣ)
    (ha : a ∈ hqGrp_20 M Q 0) : (𝓞 M ⧸ Q ^ k)ˣ :=
  detNeAlgebraMap Q hQ k (Classical.choose (idealBound_2 Q hQ a ha)).1
      (Classical.choose_spec (idealBound_2 Q hQ a ha)).1 /
    detNeAlgebraMap Q hQ k (Classical.choose (idealBound_2 Q hQ a ha)).2
      (Classical.choose_spec (idealBound_2 Q hQ a ha)).2.1
private lemma injectiveGtIdentity (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (a : Mˣ)
    (ha : a ∈ hqGrp_20 M Q 0) (x y : 𝓞 M) (hx : x ∉ Q) (hy : y ∉ Q) (h : (a : M) * (y : M) = x) :
    injectiveGt Q hQ k a ha = detNeAlgebraMap Q hQ k x hx / detNeAlgebraMap Q hQ k y hy := by
  unfold injectiveGt
  obtain ⟨hx0, hy0, h0⟩ := Classical.choose_spec (idealBound_2 Q hQ a ha)
  set x0 := (Classical.choose (idealBound_2 Q hQ a ha)).1
  set y0Impl := (Classical.choose (idealBound_2 Q hQ a ha)).2
  rw [div_eq_div_iff_mul_eq_mul]
  apply Units.ext
  simp only [Units.val_mul, powEqIdeal_3, ← map_mul]
  congr 1
  apply RingOfIntegers.coe_injective
  simp only [map_mul]
  change (x0 : M) * (y : M) = (x : M) * (y0Impl : M)
  rw [← h0, ← h]
  ring
private noncomputable def toFunInjectiveGt (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) :
    hqGrp_20 M Q 0 →* (𝓞 M ⧸ Q ^ k)ˣ where
  toFun a := injectiveGt Q hQ k a.1 a.2
  map_one' := by
    have h1 : (1 : 𝓞 M) ∉ Q := fun h => hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr h)
    rw [injectiveGtIdentity Q hQ k _ _ 1 1 h1 h1 (by simp), div_self']
  map_mul' a b := by
    obtain ⟨⟨x, y⟩, hx, hy, h⟩ := idealBound_2 Q hQ a.1 a.2
    obtain ⟨⟨x', y'⟩, hx', hy', h'⟩ := idealBound_2 Q hQ b.1 b.2
    have := hQ.isPrime
    have hxx : x * x' ∉ Q := fun hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim hx hx'
    have hyyImpl : y * y' ∉ Q := fun hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim hy hy'
    have hab : ((a * b : hqGrp_20 M Q 0) : Mˣ).1 * ((y * y' : 𝓞 M) : M) = ((x * x' : 𝓞 M) : M) := by
      simp only [Subgroup.coe_mul, Units.val_mul, map_mul]
      change (a : Mˣ).1 * (b : Mˣ).1 * ((y : M) * (y' : M)) = (x : M) * (x' : M)
      rw [← h, ← h']
      ring
    show injectiveGt Q hQ k (a * b).1 (a * b).2 = injectiveGt Q hQ k a.1 a.2 * injectiveGt Q hQ k b.1 b.2
    rw [injectiveGtIdentity Q hQ k _ _ (x * x') (y * y') hxx hyyImpl hab, injectiveGtIdentity Q hQ k _ _ x y hx hy h,
      injectiveGtIdentity Q hQ k _ _ x' y' hx' hy' h', div_mul_div_comm]
    congr 1 <;> apply Units.ext <;> simp [powEqIdeal_3]
private lemma kerEqSubgroupOf (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) :
    (toFunInjectiveGt Q hQ k).ker = (hqGrp_20 M Q k).subgroupOf (hqGrp_20 M Q 0) := by
  have := hQ.isPrime
  ext a
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  change injectiveGt Q hQ k a.1 a.2 = 1 ↔ _
  constructor
  · intro h1
    obtain ⟨⟨x, y⟩, hx, hy, h⟩ := idealBound_2 Q hQ a.1 a.2
    rw [injectiveGtIdentity Q hQ k _ _ x y hx hy h, div_eq_one] at h1
    have h2 := congrArg Units.val h1
    rw [powEqIdeal_3, powEqIdeal_3, Ideal.Quotient.eq] at h2
    exact (powIff (K := M) Q k a.1).mpr ⟨x, y, hx, hy, h, h2⟩
  · intro h1
    obtain ⟨x, y, hx, hy, h, hxy⟩ := (powIff (K := M) Q k a.1).mp h1
    rw [injectiveGtIdentity Q hQ k _ _ x y hx hy h, div_eq_one]
    apply Units.ext
    rw [powEqIdeal_3, powEqIdeal_3, Ideal.Quotient.eq]
    exact hxy
private lemma relIndexNeZero_3 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) :
    (hqGrp_20 M Q k).relIndex (hqGrp_20 M Q 0) ≠ 0 := by
  have hbot : Q ≠ ⊥ := (Ideal.bot_lt_of_maximal Q (RingOfIntegers.not_isField M)).ne'
  have : Finite (𝓞 M ⧸ Q ^ k) := Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero k hbot)
  rw [Subgroup.relIndex, ← kerEqSubgroupOf Q hQ k]
  exact Subgroup.FiniteIndex.index_ne_zero
theorem idealEqSubgroupOf (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ) :
    ((⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), hqGrp_20 M Q k).subgroupOf
      (⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), hqGrp_20 M Q 0)).FiniteIndex := by
  have := hp.isPrime
  have hfin : Finite {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} := by
    have hf := IsDedekindDomain.primesOver_finite p (𝓞 M)
    refine Finite.of_injective (β := p.primesOver (𝓞 M))
      (fun Q => ⟨Q.1, Q.2.1.isPrime, ⟨Q.2.2.symm⟩⟩) ?_
    · intro a b hab
      apply Subtype.ext
      have h := congrArg Subtype.val hab
      exact h
  constructor
  rw [← Subgroup.relIndex, iInf_subtype', iInf_subtype']
  refine Subgroup.relIndex_iInf_ne_zero (fun Q => ?_)
  exact mt (Subgroup.relIndex_eq_zero_of_le_right (iInf_le _ Q)) (relIndexNeZero_3 Q.1 Q.2.1 k)
end GalRestrictUnderTheory
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/QuotientGroupEqOrderOf.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
open DeductionImpl.ArtinReciprocity.HQEnd
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private lemma deductionEqPow {B : Type*} [AddCommGroup B] (ψ : AddMonoid.End B)
    (H : AddSubgroup B) (h : ∀ x ∈ H, ψ x ∈ H) (n : ℕ) (a : H) :
    (((DeductionImpl.ArtinReciprocity.NormIndex.HQField.hqEnd_4 ψ H h) ^ n) a : B) = (ψ ^ n) a := by
  induction n generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, pow_succ]
    show (((DeductionImpl.ArtinReciprocity.NormIndex.HQField.hqEnd_4 ψ H h) ^ m)
      (DeductionImpl.ArtinReciprocity.NormIndex.HQField.hqEnd_4 ψ H h a) : B) = (ψ ^ m) (ψ a)
    rw [ih]
    rfl
private theorem finiteKernelRatio {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (β : AddMonoid.End B) (γ : AddMonoid.End C) (n : ℕ) (g : B →+ C)
    (hg : Function.Surjective g) (hf : Finite g.ker) (h : ∀ b, g (β b) = γ (g b))
    (hb : β ^ n = 1) (hc : γ ^ n = 1) (hγ : hqField γ n) :
    hqField β n ∧ hqCardSub β n = hqCardSub γ n := by
  have stable : ∀ b ∈ g.ker, β b ∈ g.ker := by
    intro b ha
    rw [AddMonoidHom.mem_ker] at ha ⊢
    rw [h, ha, map_zero]
  let α := HQField.hqEnd_4 β g.ker stable
  have hα : α ^ n = 1 := by
    refine AddMonoidHom.ext fun a => Subtype.ext ?_
    have e := deductionEqPow β g.ker stable n a
    rw [hb] at e
    exact e
  have ex : Function.Exact g.ker.subtype g := by
    intro y
    constructor
    · intro hy
      exact ⟨⟨y, hy⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact a.2
  have t := oneIdentity_73 α n hα
  have u := (mulIdentity_185 α β γ n g.ker.subtype g Subtype.val_injective hg ex
    (fun _ => rfl) h hα hb hc).1 t.1 hγ
  exact ⟨u.1, u.2.trans (by rw [t.2, one_mul])⟩

theorem quotientGroupEqOrderOf (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ)
    (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (W : Subgroup Mˣ)
    (etaleCoordinatesAeval : ∀ w ∈ W, Units.map (σ : M →* M) w ∈ W)
    (hPolynomialGtAlgebraMap : ∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = p → W ≤ hqGrp_20 M Q 0)
    (hSubmoduleEqValuationSubring : ∃ k : ℕ,
      (⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), hqGrp_20 M Q k) ≤ W) :
    hqField (A := Additive (Mˣ ⧸ W)) (hqEnd_5 (QuotientGroup.map W W (Units.map (σ : M →* M)) fun w hw => etaleCoordinatesAeval w hw))
        (orderOf σ) ∧
      hqCardSub (A := Additive (Mˣ ⧸ W)) (hqEnd_5 (QuotientGroup.map W W (Units.map (σ : M →* M)) fun w hw => etaleCoordinatesAeval w hw))
        (orderOf σ) = ((orderOf σ / cardIdeal K M p : ℕ) : ℚ) := by
  obtain ⟨π, hπ, hRingHomIdentity_6, htrImpl, hfin, hGPos, hHrest_2⟩ := GalRestrictUnderTheory.comapEqIdeal_2 σ hσ p hp
  obtain ⟨φ, hasCompactSupportInProof_6, hCommRingCatIdentity, hContinuousOnGt_2⟩ := GalRestrictUnderTheory.surjectiveEqMultiplicative σ p hp π hπ
  obtain ⟨k, hk⟩ := hSubmoduleEqValuationSubring
  set n := orderOf σ with denInProof_13
  have hn : 0 < n := orderOf_pos σ
  set hMap_310 : Mˣ ⧸ W →* Mˣ ⧸ W := QuotientGroup.map W W (Units.map (σ : M →* M)) fun w hw => etaleCoordinatesAeval w hw
    with hIdealIdentity_15
  have hKerEqBy : W ≤ φ.ker := by
    intro w hw
    rw [MonoidHom.mem_ker, hCommRingCatIdentity]
    intro Q
    exact hPolynomialGtAlgebraMap Q.1 Q.2.1 Q.2.2 hw
  set L : Mˣ ⧸ W →* Multiplicative ({Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → ℤ) :=
    QuotientGroup.lift W φ hKerEqBy with hL
  let gBImpl : Additive (Mˣ ⧸ W) →+ ({Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → ℤ) :=
    { toFun := fun x => Multiplicative.toAdd (L (Additive.toMul x))
      map_zero' := by simp
      map_add' := fun x y => by simp }
  have hgB : ∀ x : Mˣ, gBImpl (Additive.ofMul (QuotientGroup.mk x : Mˣ ⧸ W)) = Multiplicative.toAdd (φ x) := by
    intro x
    rfl
  have hPowLeMul_2 : ∀ x : Mˣ, hqEnd_5 (G := Mˣ ⧸ W) hMap_310 (Additive.ofMul (QuotientGroup.mk x : Mˣ ⧸ W)) =
      Additive.ofMul (QuotientGroup.mk (Units.map (σ : M →* M) x) : Mˣ ⧸ W) := fun x => rfl
  have hiterImpl : ∀ (m : ℕ) (x : Mˣ), ((hqEnd_5 (G := Mˣ ⧸ W) hMap_310) ^ m) (Additive.ofMul (QuotientGroup.mk x : Mˣ ⧸ W)) =
      Additive.ofMul (QuotientGroup.mk (Units.map (((σ ^ m : Gal(M/K)) : M →* M)) x) : Mˣ ⧸ W) := by
    intro m
    induction m with
    | zero =>
      intro x
      have : Units.map (((σ ^ 0 : Gal(M/K)) : M →* M)) x = x := by
        ext
        simp
      rw [this]
      rfl
    | succ m ih =>
      intro x
      rw [pow_succ]
      show ((hqEnd_5 (G := Mˣ ⧸ W) hMap_310) ^ m) (hqEnd_5 (G := Mˣ ⧸ W) hMap_310 (Additive.ofMul (QuotientGroup.mk x : Mˣ ⧸ W))) = _
      rw [hPowLeMul_2, ih]
      congr 2
  have hB : (hqEnd_5 (G := Mˣ ⧸ W) hMap_310) ^ n = 1 := by
    ext b
    induction b using QuotientGroup.induction_on with
    | H x =>
      show ((hqEnd_5 (G := Mˣ ⧸ W) hMap_310) ^ n) (Additive.ofMul (QuotientGroup.mk x : Mˣ ⧸ W)) = Additive.ofMul (QuotientGroup.mk x : Mˣ ⧸ W)
      rw [hiterImpl]
      congr 2
      ext
      simp [denInProof_13, pow_orderOf_eq_one]
  have finiteIndexInProof_21 : ∀ b, gBImpl (hqEnd_5 (G := Mˣ ⧸ W) hMap_310 b) = DeductionImpl.ArtinReciprocity.NormIndex.HQField.hqEnd_2 π (gBImpl b) := by
    intro b
    induction b using QuotientGroup.induction_on with
    | H x =>
      show gBImpl (hqEnd_5 (G := Mˣ ⧸ W) hMap_310 (Additive.ofMul (QuotientGroup.mk x : Mˣ ⧸ W))) =
        DeductionImpl.ArtinReciprocity.NormIndex.HQField.hqEnd_2 π (gBImpl (Additive.ofMul (QuotientGroup.mk x : Mˣ ⧸ W)))
      rw [hPowLeMul_2, hgB, hgB, hContinuousOnGt_2]
      rfl
  set A : AddSubgroup (Additive (Mˣ ⧸ W)) := gBImpl.ker with toFinsetInProof_2
  have hSupportEqSubset : Finite A := by
    have := GalRestrictUnderTheory.idealEqSubgroupOf (K := K) (M := M) p hp k
    let U := ⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), hqGrp_20 M Q 0
    let V := ⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), hqGrp_20 M Q k
    let castAddEqEval : U →* Mˣ ⧸ W := (QuotientGroup.mk' W).comp U.subtype
    have hV : V.subgroupOf U ≤ castAddEqEval.ker := by
      intro u hu
      rw [Subgroup.mem_subgroupOf] at hu
      rw [MonoidHom.mem_ker]
      exact (QuotientGroup.eq_one_iff _).mpr (hk hu)
    let natAddIdentity := QuotientGroup.lift (V.subgroupOf U) castAddEqEval hV
    have hrange : (Additive.ofMul '' Set.range natAddIdentity).Finite := (Set.finite_range natAddIdentity).image _
    have hsub : (A : Set (Additive (Mˣ ⧸ W))) ⊆ Additive.ofMul '' Set.range natAddIdentity := by
      intro a ha
      induction a using QuotientGroup.induction_on with
      | H x =>
        have h0 : gBImpl (Additive.ofMul (QuotientGroup.mk x : Mˣ ⧸ W)) = 0 := AddMonoidHom.mem_ker.mp ha
        rw [hgB] at h0
        have h1 : φ x = 1 := h0
        have hx : x ∈ U := by
          rw [Subgroup.mem_iInf]
          intro Q
          rw [Subgroup.mem_iInf]
          intro hQ
          exact (hCommRingCatIdentity x).mp h1 ⟨Q, hQ⟩
        exact ⟨QuotientGroup.mk x, ⟨QuotientGroup.mk ⟨x, hx⟩, rfl⟩, rfl⟩
    exact (hrange.subset hsub).to_subtype
  have := hSupportEqSubset
  have := hfin
  have hNeInProof : Nonempty {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} :=
    (Nat.card_pos_iff.mp hGPos).1
  have permInProof_11 := DeductionImpl.ArtinReciprocity.NormIndex.HQField.powEqCard_4 π n hn hRingHomIdentity_6 (fun _ => ())
    (fun _ => rfl) (fun _ => ⟨hNeInProof.some, rfl⟩) (fun x y _ => htrImpl x y)
  have hgsurj : Function.Surjective gBImpl := by
    intro v
    obtain ⟨x, hx⟩ := hasCompactSupportInProof_6 (Multiplicative.ofAdd v)
    exact ⟨Additive.ofMul (QuotientGroup.mk x : Mˣ ⧸ W), by rw [hgB, hx]; rfl⟩
  have hex := finiteKernelRatio (B := Additive (Mˣ ⧸ W))
    (C := {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → ℤ)
    (hqEnd_5 (G := Mˣ ⧸ W) hMap_310) (HQField.hqEnd_2 π) n gBImpl
    hgsurj hSupportEqSubset finiteIndexInProof_21 hB permInProof_11.1 permInProof_11.2.1
  refine ⟨hex.1, hex.2.trans ?_⟩
  rw [permInProof_11.2.2, Fintype.prod_unique]
  have hc : Nat.card {x : {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} //
      (fun _ => ()) x = (default : Unit)} = cardIdeal K M p :=
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => rfl))
  rw [hc, Nat.cast_div hHrest_2 (by exact_mod_cast hGPos.ne')]
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/AdicCompletionEqOrderOf.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
open DeductionImpl.ArtinReciprocity.HQEnd
private theorem linearIndependentGtIsIntegral (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] :
    ∃ α : M, LinearIndependent K (fun τ : Gal(M/K) => τ α) ∧ IsIntegral ℤ α := by
  set α₀ := IsGalois.normalBasis K M 1 with hα₀
  have hli : LinearIndependent K (fun τ : Gal(M/K) => τ α₀) := by
    have := (IsGalois.normalBasis K M).linearIndependent
    convert this using 1
    funext τ
    exact (IsGalois.normalBasis_apply τ).symm
  obtain ⟨d, hd, hint⟩ := IsAlgebraic.exists_integral_multiple
    (IsFractionRing.isAlgebraic_iff ℤ ℚ M |>.mpr (.of_finite ℚ α₀))
  refine ⟨d • α₀, ?_, hint⟩
  have hFinrankLeFactorial : (d : K) ≠ 0 := by exact_mod_cast hd
  have := hli.units_smul (fun _ => Units.mk0 (d : K) hFinrankLeFactorial)
  convert this using 1
  funext τ
  rw [map_zsmul]
  show d • τ α₀ = (Units.mk0 (d : K) hFinrankLeFactorial) • τ α₀
  rw [Units.smul_def, Units.val_mk0, Int.cast_smul_eq_zsmul]
private theorem powEqAdditive {G : Type*} [CommGroup G] (φ : G →* G) (i : ℕ)
    (x : Additive G) : (hqEnd_5 φ ^ i) x = Additive.ofMul (φ^[i] x.toMul) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ]
    show (hqEnd_5 φ ^ i) (hqEnd_5 φ x) = _
    rw [ih, Function.iterate_succ_apply]
    rfl
private theorem additiveIdentity {G : Type*} [CommGroup G] (φ : G →* G) (n : ℕ)
    (x : Additive G) :
    hqEnd (hqEnd_5 φ) n x = Additive.ofMul (∏ i ∈ Finset.range n, φ^[i] x.toMul) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.prod_range_succ, ofMul_mul, ← ih, ← powEqAdditive]
    simp only [hqEnd, Finset.sum_range_succ]
    rfl
private theorem powEqOne_37 {G : Type*} [CommGroup G] (φ : G →* G) (n : ℕ)
    (h : ∀ x, φ^[n] x = x) : hqEnd_5 φ ^ n = 1 := by
  refine AddMonoidHom.ext fun x => ?_
  exact (powEqAdditive φ n x).trans (by rw [h]; rfl)
private noncomputable def mulIdentity_44 {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (h : ∀ u ∈ W, φ u ∈ W) : W →* W :=
  (φ.comp W.subtype).codRestrict W fun x => h x x.2
private theorem mulIdentityEqPow {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (h : ∀ u ∈ W, φ u ∈ W) (i : ℕ) (x : W) : ((mulIdentity_44 φ W h)^[i] x : G) = φ^[i] x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl
private theorem mulIdentityEqOne {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (h : ∀ u ∈ W, φ u ∈ W) (n : ℕ)
    (h0 : ∀ u ∈ W, φ u = u → ∃ w ∈ W, ∏ i ∈ Finset.range n, φ^[i] w = u)
    (h1 : ∀ u ∈ W, ∏ i ∈ Finset.range n, φ^[i] u = 1 → ∃ w ∈ W, u * φ w = w) :
    hqField (hqEnd_5 (mulIdentity_44 φ W h)) n ∧ hqCardSub (hqEnd_5 (mulIdentity_44 φ W h)) n = 1 := by
  have hs0 : Subsingleton (submoduleField (hqEnd_5 (mulIdentity_44 φ W h)) n) := by
    suffices hz : ∀ a : submoduleField (hqEnd_5 (mulIdentity_44 φ W h)) n, a = 0 from
      ⟨fun a b => by rw [hz a, hz b]⟩
    intro a
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      apply (QuotientAddGroup.eq_zero_iff x).mpr
      show (x : Additive W) ∈ AddMonoidHom.range (hqEnd (hqEnd_5 (mulIdentity_44 φ W h)) n)
      have hx : (1 - hqEnd_5 (mulIdentity_44 φ W h)) (x : Additive W) = 0 := x.2
      set u : W := Additive.toMul (x : Additive W) with hu
      have hxu : (x : Additive W) = Additive.ofMul u := rfl
      have hfix : mulIdentity_44 φ W h u = u := by
        have h2 : u / mulIdentity_44 φ W h u = 1 := congrArg Additive.toMul hx
        exact (div_eq_one.mp h2).symm
      have hCastToBlocks : φ (u : G) = u := congrArg Subtype.val hfix
      obtain ⟨w, hw, hwu⟩ := h0 u u.2 hCastToBlocks
      refine ⟨Additive.ofMul ⟨w, hw⟩, ?_⟩
      refine (additiveIdentity _ n _).trans ?_
      rw [hxu]
      congr 1
      apply Subtype.ext
      rw [SubmonoidClass.coe_finsetProd]
      simp_rw [mulIdentityEqPow]
      exact hwu
  have hs1 : Subsingleton (kerObj (hqEnd_5 (mulIdentity_44 φ W h)) n) := by
    suffices hz : ∀ a : kerObj (hqEnd_5 (mulIdentity_44 φ W h)) n, a = 0 from
      ⟨fun a b => by rw [hz a, hz b]⟩
    intro a
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      apply (QuotientAddGroup.eq_zero_iff x).mpr
      show (x : Additive W) ∈ AddMonoidHom.range (1 - hqEnd_5 (mulIdentity_44 φ W h))
      have hx : hqEnd (hqEnd_5 (mulIdentity_44 φ W h)) n (x : Additive W) = 0 := x.2
      set u : W := Additive.toMul (x : Additive W) with hu
      have hxu : (x : Additive W) = Additive.ofMul u := rfl
      rw [show hqEnd (hqEnd_5 (mulIdentity_44 φ W h)) n (x : Additive W) = _ from additiveIdentity _ n _] at hx
      have h2 : ∏ i ∈ Finset.range n, (mulIdentity_44 φ W h)^[i] u = 1 := congrArg Additive.toMul hx
      have h3 : ∏ i ∈ Finset.range n, φ^[i] (u : G) = 1 := by
        have := congrArg Subtype.val h2
        rw [SubmonoidClass.coe_finsetProd] at this
        simp_rw [mulIdentityEqPow] at this
        exact this
      obtain ⟨w, hw, hwu⟩ := h1 u u.2 h3
      refine ⟨Additive.ofMul ⟨w, hw⟩, ?_⟩
      rw [hxu]
      show Additive.ofMul (⟨w, hw⟩ / mulIdentity_44 φ W h ⟨w, hw⟩ : W) = Additive.ofMul u
      congr 1
      apply Subtype.ext
      show w / φ w = u
      rw [div_eq_iff_eq_mul]
      exact hwu.symm
  refine ⟨⟨inferInstance, inferInstance⟩, ?_⟩
  rw [hqCardSub, Nat.card_of_subsingleton (0 : submoduleField (hqEnd_5 (mulIdentity_44 φ W h)) n),
    Nat.card_of_subsingleton (0 : kerObj (hqEnd_5 (mulIdentity_44 φ W h)) n)]
  norm_num
private theorem mulIdentityIdentity_8 {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (hW : ∀ u ∈ W, φ u ∈ W) (n : ℕ) (hφ : ∀ u, φ^[n] u = u) :
    hqField (hqEnd_5 (mulIdentity_44 φ W hW)) n →
      hqField (hqEnd_5 (QuotientGroup.map W W φ fun u hu => hW u hu)) n →
        hqField (hqEnd_5 φ) n ∧ hqCardSub (hqEnd_5 φ) n =
          hqCardSub (hqEnd_5 (mulIdentity_44 φ W hW)) n *
            hqCardSub (hqEnd_5 (QuotientGroup.map W W φ fun u hu => hW u hu)) n := by
  have hA : hqEnd_5 (mulIdentity_44 φ W hW) ^ n = 1 :=
    powEqOne_37 _ n fun x => Subtype.ext ((mulIdentityEqPow φ W hW n x).trans (hφ x))
  have hB : hqEnd_5 φ ^ n = 1 := powEqOne_37 φ n hφ
  have hitImpl : ∀ (i : ℕ) (u : G), (QuotientGroup.map W W φ fun u hu => hW u hu)^[i]
      (QuotientGroup.mk u : G ⧸ W) = QuotientGroup.mk (φ^[i] u) := by
    intro i
    induction i with
    | zero => intro u; rfl
    | succ i ih =>
      intro u
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
      rfl
  have hC : hqEnd_5 (QuotientGroup.map W W φ fun u hu => hW u hu) ^ n = 1 := by
    refine powEqOne_37 _ n fun q => ?_
    induction q using QuotientGroup.induction_on with
    | H u => rw [hitImpl, hφ]
  have hf : Function.Injective (MonoidHom.toAdditive W.subtype) := by
    intro a b hab
    exact congrArg Additive.ofMul (Subtype.ext hab)
  have hg : Function.Surjective (MonoidHom.toAdditive (QuotientGroup.mk' W)) := by
    intro q
    obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective W (Additive.toMul q)
    exact ⟨Additive.ofMul u, congrArg Additive.ofMul hu⟩
  have hfg : Function.Exact (MonoidHom.toAdditive W.subtype)
      (MonoidHom.toAdditive (QuotientGroup.mk' W)) := by
    intro y
    constructor
    · intro hy
      have hy' : (QuotientGroup.mk' W (Additive.toMul y)) = 1 := congrArg Additive.toMul hy
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hy'
      exact ⟨Additive.ofMul ⟨_, hy'⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).mpr (Additive.toMul x).2)
  have hex := mulIdentity_185 (hqEnd_5 (mulIdentity_44 φ W hW)) (hqEnd_5 φ)
    (hqEnd_5 (QuotientGroup.map W W φ fun u hu => hW u hu)) n (MonoidHom.toAdditive W.subtype)
    (MonoidHom.toAdditive (QuotientGroup.mk' W)) hf hg hfg (fun _ => rfl) (fun _ => rfl) hA hB hC
  exact hex.1
private theorem quotientGroupIdentity {G H : Type*} [CommGroup G] [CommGroup H]
    (φ : G →* G) (W : Subgroup G) (hW : ∀ u ∈ W, φ u ∈ W)
    (ψ : H →* H) (ι : H →* G) (hι : ∀ y, φ (ι y) = ι (ψ y))
    (hsurj : ∀ x : G, ∃ y : H, ∃ w ∈ W, x = ι y * w) (n : ℕ)
    (hψ : ∀ w ∈ W.comap ι, ψ w ∈ W.comap ι) :
    (hqField (hqEnd_5 (QuotientGroup.map (W.comap ι) (W.comap ι) ψ fun w hw => hψ w hw)) n →
      hqField (hqEnd_5 (QuotientGroup.map W W φ fun u hu => hW u hu)) n) ∧
    hqCardSub (hqEnd_5 (QuotientGroup.map (W.comap ι) (W.comap ι) ψ fun w hw => hψ w hw)) n =
      hqCardSub (hqEnd_5 (QuotientGroup.map W W φ fun u hu => hW u hu)) n := by
  have hs : Function.Surjective ((QuotientGroup.mk' W).comp ι) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      obtain ⟨y, w, hw, rfl⟩ := hsurj x
      refine ⟨y, ?_⟩
      show (QuotientGroup.mk (ι y) : G ⧸ W) = QuotientGroup.mk (ι y * w)
      rw [QuotientGroup.eq, inv_mul_cancel_left]
      exact hw
  have hk : W.comap ι = ((QuotientGroup.mk' W).comp ι).ker := by
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  let e : H ⧸ W.comap ι ≃* G ⧸ W := (QuotientGroup.quotientMulEquivOfEq hk).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ hs)
  have he : ∀ a, MulEquiv.toAdditive e (hqEnd_5 (QuotientGroup.map (W.comap ι) (W.comap ι) ψ fun w hw => hψ w hw) a) =
      hqEnd_5 (QuotientGroup.map W W φ fun u hu => hW u hu) (MulEquiv.toAdditive e a) := by
    intro a
    show Additive.ofMul (e (QuotientGroup.map (W.comap ι) (W.comap ι) ψ (fun w hw => hψ w hw) (Additive.toMul a))) =
      Additive.ofMul (QuotientGroup.map W W φ (fun u hu => hW u hu) (e (Additive.toMul a)))
    congr 1
    generalize Additive.toMul a = q
    induction q using QuotientGroup.induction_on with
    | H y =>
      show (QuotientGroup.mk (ι (ψ y)) : G ⧸ W) = QuotientGroup.mk (φ (ι y))
      rw [hι]
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := submoduleFieldEquiv _ _ n (MulEquiv.toAdditive e) he
  refine ⟨fun hf => ?_, ?_⟩
  · have := hf.1
    have := hf.2
    exact ⟨Finite.of_equiv _ e0.toEquiv, Finite.of_equiv _ e1.toEquiv⟩
  · unfold hqCardSub
    rw [Nat.card_congr e0.toEquiv, Nat.card_congr e1.toEquiv]
private theorem rangeIdentity_213 (K M F : Type*) [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] (σ : M ≃ₐ[K] M)
    (hσ : ∀ τ : M ≃ₐ[K] M, τ ∈ Subgroup.zpowers σ) (x : F ⊗[K] M) :
    ∏ i ∈ Finset.range (orderOf σ), (adicAct K M F σ)^[i] x = idealEqLog K M F x := by
  classical
  unfold idealEqLog
  refine Finset.prod_nbij (fun i => σ ^ i) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · rw [Finset.coe_range]
    exact pow_injOn_Iio_orderOf
  · intro τ _
    obtain ⟨i, hi, hτ⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp (hσ τ))
    exact ⟨i, hi, hτ⟩
  · intro i _
    exact (arithmeticActionIdentity_30 σ i x).symm
private theorem powEqArithmeticAction (K M F : Type*) [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (σ : M ≃ₐ[K] M) (i : ℕ) (u : (F ⊗[K] M)ˣ) :
    (((unitAct K M F σ)^[i] u : (F ⊗[K] M)ˣ) : F ⊗[K] M) = (adicAct K M F σ)^[i] u := by
  induction i generalizing u with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl
theorem adicCompletionEqOrderOf (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) :
    hqField (hqEnd_5 (unitAct K M (v.adicCompletion K) σ)) (orderOf σ) ∧
      hqCardSub (hqEnd_5 (unitAct K M (v.adicCompletion K) σ)) (orderOf σ) =
        ((orderOf σ / cardIdeal K M v.asIdeal : ℕ) : ℚ) := by
  classical
  obtain ⟨α, hα, hint⟩ := linearIndependentGtIsIntegral K M
  obtain ⟨c, h1, hmul⟩ := yMemAdd (v := v) α hα hint
  have hj : (c : ℤ) < (c : ℤ) + 1 := by omega
  have hmemW := adicCompletionIff (v := v) α hα c hmul _ hj
  have etaleCoordinatesAeval : ∀ u ∈ hqAdicSub K M v α ((c : ℤ) + 1),
      unitAct K M (v.adicCompletion K) σ u ∈ hqAdicSub K M v α ((c : ℤ) + 1) := by
    intro u hu
    rw [hmemW] at hu ⊢
    have he : ((unitAct K M (v.adicCompletion K) σ u : (v.adicCompletion K ⊗[K] M)ˣ) :
        v.adicCompletion K ⊗[K] M) - 1 =
        adicAct K M (v.adicCompletion K) σ ((u : v.adicCompletion K ⊗[K] M) - 1) := by
      rw [map_sub, map_one]
      rfl
    rw [he]
    exact arithmeticActionMembership_5 α σ _ _ hu
  have hSSupIdentity : ∀ u, (unitAct K M (v.adicCompletion K) σ)^[orderOf σ] u = u := by
    intro u
    apply Units.ext
    rw [powEqArithmeticAction, ← arithmeticActionIdentity_30, pow_orderOf_eq_one, arithmeticActionEqEval]
  have hCoeffEqBy_4 := adicCompletionIdentity (v := v) α hα c hmul _ hj σ hσ
  have h0 : ∀ u ∈ hqAdicSub K M v α ((c : ℤ) + 1), unitAct K M (v.adicCompletion K) σ u = u →
      ∃ w ∈ hqAdicSub K M v α ((c : ℤ) + 1), ∏ i ∈ Finset.range (orderOf σ),
        (unitAct K M (v.adicCompletion K) σ)^[i] w = u := by
    intro u hu hfix
    have hact : adicAct K M (v.adicCompletion K) σ u = u := congrArg Units.val hfix
    obtain ⟨w, hw, hLe_49⟩ := hCoeffEqBy_4.1 u ((hmemW u).mp hu) hact
    refine ⟨w, (hmemW w).mpr hw, Units.ext ?_⟩
    rw [Units.coe_prod]
    simp_rw [powEqArithmeticAction]
    rw [rangeIdentity_213 K M _ σ hσ]
    exact hLe_49
  have h1Impl : ∀ u ∈ hqAdicSub K M v α ((c : ℤ) + 1), ∏ i ∈ Finset.range (orderOf σ),
      (unitAct K M (v.adicCompletion K) σ)^[i] u = 1 →
      ∃ w ∈ hqAdicSub K M v α ((c : ℤ) + 1), u * unitAct K M (v.adicCompletion K) σ w = w := by
    intro u hu hp
    have hn1 : idealEqLog K M (v.adicCompletion K) u = 1 := by
      rw [← rangeIdentity_213 K M _ σ hσ]
      have h2 := congrArg Units.val hp
      rw [Units.coe_prod] at h2
      simp_rw [powEqArithmeticAction] at h2
      simpa using h2
    obtain ⟨w, hw, huw⟩ := hCoeffEqBy_4.2 u ((hmemW u).mp hu) hn1
    exact ⟨w, (hmemW w).mpr hw, Units.ext (by rw [Units.val_mul]; exact huw)⟩
  have hb := hqGrp_77 (v := v) α hα hint c h1 hmul _ hj
  dsimp only at hb
  obtain ⟨hψ, hPolynomialGtAlgebraMap, hSubmoduleEqValuationSubring⟩ := hb
  have hι : ∀ y : Mˣ, unitAct K M (v.adicCompletion K) σ
      (Units.map (Algebra.TensorProduct.includeRight :
        M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom y) =
      Units.map (Algebra.TensorProduct.includeRight :
        M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom (Units.map (σ : M →* M) y) := by
    intro y
    apply Units.ext
    show adicAct K M (v.adicCompletion K) σ (Algebra.TensorProduct.includeRight (y : M)) =
      Algebra.TensorProduct.includeRight (σ (y : M))
    rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeRight_apply,
      arithmeticActionIdentity_27]
  have hsurj : ∀ x : (v.adicCompletion K ⊗[K] M)ˣ, ∃ y : Mˣ, ∃ w ∈ hqAdicSub K M v α ((c : ℤ) + 1),
      x = Units.map (Algebra.TensorProduct.includeRight :
        M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom y * w := by
    intro x
    obtain ⟨y, w, hw, hx⟩ := adicCompletionIdentity_2 (v := v) α hα c hmul _ hj x
    exact ⟨y, w, hw, Units.ext (by rw [Units.val_mul, hx]; rfl)⟩
  obtain ⟨hFiniteDimensionalIdentity, hPolynomialMonicIntegral⟩ := mulIdentityEqOne _ _ etaleCoordinatesAeval (orderOf σ) h0 h1Impl
  obtain ⟨hQ1Impl, hQ2Impl⟩ := quotientGroupEqOrderOf σ hσ v.asIdeal v.isMaximal _ (hψ σ) hPolynomialGtAlgebraMap hSubmoduleEqValuationSubring
  obtain ⟨coefficientNormInProof, hT2Impl⟩ := quotientGroupIdentity _ _ etaleCoordinatesAeval _ _ hι hsurj (orderOf σ) (hψ σ)
  obtain ⟨hfin, heq⟩ := mulIdentityIdentity_8 _ _ etaleCoordinatesAeval (orderOf σ) hSSupIdentity hFiniteDimensionalIdentity (coefficientNormInProof hQ1Impl)
  exact ⟨hfin, by rw [heq, hPolynomialMonicIntegral, ← hT2Impl, hQ2Impl, one_mul]⟩
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/AlgebraMapIdentity3.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
variable {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]
private theorem sumEquivArithmeticAction [FiniteDimensional K M] [IsGalois K M] (y : F ⊗[K] M) :
    ∑ τ : M ≃ₐ[K] M, adicAct K M F τ y ∈ Set.range (algebraMap F (F ⊗[K] M)) := by
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul c m =>
    refine ⟨algebraMap K F (Algebra.trace K M m) * c, ?_⟩
    simp only [arithmeticActionIdentity_27]
    rw [← TensorProduct.tmul_sum, ← _root_.trace_eq_sum_automorphisms,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
  | add a b ha hb =>
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    refine ⟨a' + b', ?_⟩
    simp only [map_add, Finset.sum_add_distrib, ha', hb']
theorem xEqAlgebraMap_4 [FiniteDimensional K M] [IsGalois K M] (x : F ⊗[K] M)
    (hx : ∀ τ : M ≃ₐ[K] M, adicAct K M F τ x = x) : ∃ c : F, x = algebraMap F (F ⊗[K] M) c := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : M, Algebra.trace K M n ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := (_root_.traceForm_nondegenerate K M).1 1 (fun n => by simpa using h n)
    exact one_ne_zero h1
  set m₀ : M := algebraMap K M (Algebra.trace K M n)⁻¹ * n with idealAbsNorm_19
  have hm₀ : Algebra.trace K M m₀ = 1 := by
    rw [idealAbsNorm_19, ← Algebra.smul_def, map_smul, smul_eq_mul, inv_mul_cancel₀ hn]
  have hsum : ∑ τ : M ≃ₐ[K] M, τ m₀ = 1 := by
    rw [← _root_.trace_eq_sum_automorphisms, hm₀, map_one]
  obtain ⟨c, hc⟩ := sumEquivArithmeticAction (K := K) (M := M) (F := F) (x * (1 ⊗ₜ[K] m₀))
  refine ⟨c, ?_⟩
  rw [hc]
  simp only [map_mul, hx, arithmeticActionIdentity_27]
  rw [← Finset.mul_sum, ← TensorProduct.tmul_sum, hsum, ← Algebra.TensorProduct.one_def, mul_one]
theorem algebraMapIdentity_462 [FiniteDimensional K M] [IsGalois K M] (x : F ⊗[K] M) :
    ∃ c : F, idealEqLog K M F x = algebraMap F (F ⊗[K] M) c := by
  classical
  apply xEqAlgebraMap_4
  intro ρ
  unfold idealEqLog
  rw [map_prod]
  simp only [← arithmeticActionIdentity]
  exact Fintype.prod_equiv (Equiv.mulLeft ρ) _ _ (fun _ => rfl)
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/ArithmeticActionEqT.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
variable {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]
theorem arithmeticActionEqT [FiniteDimensional K M] [IsGalois K M] [Infinite F]
    (σ : M ≃ₐ[K] M) (hσ : ∀ τ : M ≃ₐ[K] M, τ ∈ Subgroup.zpowers σ) (z : (F ⊗[K] M)ˣ)
    (hz : ∏ i ∈ Finset.range (orderOf σ), adicAct K M F (σ ^ i) z = 1) :
    ∃ t : (F ⊗[K] M)ˣ, (z : F ⊗[K] M) * adicAct K M F σ t = t := by
  classical
  set n := orderOf σ with hn
  have hnpos : 0 < n := (isOfFinOrder_of_finite σ).orderOf_pos
  have hOrderOfIdentity : σ ^ n = 1 := pow_orderOf_eq_one σ
  let c : ℕ → F ⊗[K] M := fun i => ∏ j ∈ Finset.range i, adicAct K M F (σ ^ j) (z : F ⊗[K] M)
  let T : (F ⊗[K] M) →ₗ[F] (F ⊗[K] M) :=
    ∑ i ∈ Finset.range n, LinearMap.mulLeft F (c i) ∘ₗ (adicAct K M F (σ ^ i)).toLinearMap
  have hT : ∀ a, T a = ∑ i ∈ Finset.range n, c i * adicAct K M F (σ ^ i) a := by
    intro a
    simp [T, LinearMap.sum_apply]
  have hscImpl : ∀ i, (z : F ⊗[K] M) * adicAct K M F σ (c i) = c (i + 1) := by
    intro i
    show (z : F ⊗[K] M) * adicAct K M F σ (∏ j ∈ Finset.range i, adicAct K M F (σ ^ j) (z : F ⊗[K] M)) =
      ∏ j ∈ Finset.range (i + 1), adicAct K M F (σ ^ j) (z : F ⊗[K] M)
    rw [map_prod, Finset.prod_range_succ', pow_zero, arithmeticActionEqEval, mul_comm (z : F ⊗[K] M)]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← arithmeticActionIdentity, ← pow_succ']
  have key : ∀ a, (z : F ⊗[K] M) * adicAct K M F σ (T a) = T a := by
    intro a
    let f : ℕ → F ⊗[K] M := fun i => c i * adicAct K M F (σ ^ i) a
    have h1 : (z : F ⊗[K] M) * adicAct K M F σ (T a) = ∑ i ∈ Finset.range n, f (i + 1) := by
      rw [hT, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, ← mul_assoc, hscImpl, ← arithmeticActionIdentity, ← pow_succ']
    have hcnImpl : c n = 1 := hz
    have h0 : f n = f 0 := by
      show c n * adicAct K M F (σ ^ n) a = c 0 * adicAct K M F (σ ^ 0) a
      rw [hcnImpl, hOrderOfIdentity, pow_zero, arithmeticActionEqEval]
      simp [c]
    have h2 := Finset.sum_range_succ' f n
    rw [Finset.sum_range_succ, h0] at h2
    rw [h1, hT]
    exact (add_right_cancel h2).symm
  have : IsArtinianRing (F ⊗[K] M) := IsArtinianRing.of_finite F (F ⊗[K] M)
  have hS := IsArtinianRing.setOfPred_isMaximal_finite (F ⊗[K] M)
  let V : Ideal (F ⊗[K] M) → Submodule F (F ⊗[K] M) := fun I => (I.restrictScalars F).comap T
  have hV : ∀ I : Ideal (F ⊗[K] M), I.IsMaximal → V I ≠ ⊤ := by
    intro I hI ratFunc_84
    have := hI
    let q := Ideal.Quotient.mk I
    let ψ : M →+* (F ⊗[K] M) ⧸ I :=
      q.comp (Algebra.TensorProduct.includeRight : M →ₐ[K] F ⊗[K] M).toRingHom
    have hψ : Function.Injective ψ := ψ.injective
    let φ : Fin n → (M →* (F ⊗[K] M) ⧸ I) := fun i =>
      (ψ.comp ((σ ^ (i : ℕ)).toAlgHom.toRingHom)).toMonoidHom
    have hInjectiveEqHahnSeries : Function.Injective φ := by
      intro i j hij
      have h1 : σ ^ (i : ℕ) = σ ^ (j : ℕ) := by
        ext m
        apply hψ
        exact DFunLike.congr_fun hij m
      rw [pow_eq_pow_iff_modEq, Nat.ModEq, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at h1
      exact Fin.ext h1
    have hli := (linearIndependent_monoidHom M ((F ⊗[K] M) ⧸ I)).comp φ hInjectiveEqHahnSeries
    have hsum : ∑ i : Fin n, q (c i) • ((φ i : M →* _) : M → (F ⊗[K] M) ⧸ I) = 0 := by
      funext m
      have hm : T (1 ⊗ₜ[K] m) ∈ I := by
        have hmem : (1 ⊗ₜ[K] m : F ⊗[K] M) ∈ V I := ratFunc_84 ▸ Submodule.mem_top
        exact hmem
      have hq : q (T (1 ⊗ₜ[K] m)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
      rw [hT, map_sum, Finset.sum_range] at hq
      simpa [φ, ψ, q, arithmeticActionIdentity_27, Finset.sum_apply] using hq
    have h0 := Fintype.linearIndependent_iff.mp hli (fun i => q (c i)) hsum ⟨0, hnpos⟩
    simp [c] at h0
  obtain ⟨a, ha⟩ : ∃ a, a ∉ ⋃ p ∈ hS.toFinset.image V, (p : Set (F ⊗[K] M)) := by
    have hNeInProof := Subspace.biUnion_ne_univ_of_top_notMem (s := hS.toFinset.image V) (by
      intro hmem
      obtain ⟨I, hI, hIV⟩ := Finset.mem_image.mp hmem
      exact hV I ((Set.Finite.mem_toFinset hS).mp hI) hIV)
    by_contra h
    push Not at h
    exact hNeInProof (Set.eq_univ_of_forall h)
  have hu : IsUnit (T a) := by
    by_contra hnuImpl
    obtain ⟨I, hI, adicAbvInProof⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr hnuImpl)
    apply ha
    simp only [Set.mem_iUnion]
    exact ⟨V I, Finset.mem_image.mpr ⟨I, (Set.Finite.mem_toFinset hS).mpr hI, rfl⟩, adicAbvInProof⟩
  refine ⟨hu.unit, ?_⟩
  rw [IsUnit.unit_spec]
  exact key a
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/IndexEqFinrank.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
open DeductionImpl.ArtinReciprocity.HQEnd
private lemma uIdentity_29 {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (u : (F ⊗[K] M)ˣ) : unitAct K M F 1 u = u :=
  Units.ext (by change adicAct K M F 1 (u : F ⊗[K] M) = u; exact arithmeticActionEqEval _)
private lemma powEqAdditive_2 {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (σ : M ≃ₐ[K] M) (i : ℕ) (x : Additive (F ⊗[K] M)ˣ) :
    ((hqEnd_5 (unitAct K M F σ)) ^ i) x = Additive.ofMul (unitAct K M F (σ ^ i) x.toMul) := by
  induction i generalizing x with
  | zero => rw [pow_zero, pow_zero, uIdentity_29]; rfl
  | succ i ih =>
    rw [pow_succ' (hqEnd_5 (unitAct K M F σ)) i, pow_succ' σ i, mulIdentity_646]
    change (hqEnd_5 (unitAct K M F σ)) (((hqEnd_5 (unitAct K M F σ)) ^ i) x) = _
    rw [ih]
    rfl
private lemma rangeIdentity_317 {A : Type*} [AddCommGroup A] (f : ℕ → AddMonoid.End A) (n : ℕ)
    (x : A) : (∑ i ∈ Finset.range n, f i) x = ∑ i ∈ Finset.range n, f i x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    rfl
private lemma additiveIdentity_3 {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (σ : M ≃ₐ[K] M) (n : ℕ) (u : (F ⊗[K] M)ˣ) :
    hqEnd (hqEnd_5 (unitAct K M F σ)) n (Additive.ofMul u) =
      Additive.ofMul (∏ i ∈ Finset.range n, unitAct K M F (σ ^ i) u) := by
  rw [hqEnd, rangeIdentity_317]
  apply Additive.toMul.injective
  rw [toMul_sum]
  simp only [powEqAdditive_2]
  rfl
private lemma rangeIdentity_190 {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] [IsGalois K M] (σ : M ≃ₐ[K] M)
    (hσ : ∀ τ : M ≃ₐ[K] M, τ ∈ Subgroup.zpowers σ) (x : F ⊗[K] M) :
    ∏ i ∈ Finset.range (orderOf σ), adicAct K M F (σ ^ i) x = idealEqLog K M F x := by
  classical
  rw [idealEqLog, ← IsCyclic.image_range_orderOf hσ, Finset.prod_image]
  intro i hi j hj hij
  exact pow_injOn_Iio_orderOf (by simpa using hi) (by simpa using hj) hij
private lemma oneIdentity_335 {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] : idealEqLog K M F 1 = 1 := by
  simp only [idealEqLog, map_one, Finset.prod_const_one]
private lemma mulIdentity_989 {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] (x y : F ⊗[K] M) :
    idealEqLog K M F (x * y) = idealEqLog K M F x * idealEqLog K M F y := by
  simp [idealEqLog, map_mul, Finset.prod_mul_distrib]
private lemma adicCompletionIff_2 {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (a : (v.adicCompletion K)ˣ) :
    a ∈ hqAdicSub_2 K M v ↔ ∃ u : (v.adicCompletion K ⊗[K] M)ˣ,
      algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) a =
        idealEqLog K M (v.adicCompletion K) u := by
  constructor
  · intro ha
    induction ha using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => exact ⟨1, by rw [Units.val_one, Units.val_one, map_one, oneIdentity_335]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨u', hu'⟩ := hy
      exact ⟨u * u', by rw [Units.val_mul, Units.val_mul, map_mul, mulIdentity_989, hu, hu']⟩
    | inv x _ hx =>
      obtain ⟨u, hu⟩ := hx
      refine ⟨u⁻¹, ?_⟩
      have h1 : idealEqLog K M (v.adicCompletion K) ((u⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : _) *
          algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) x = 1 := by
        rw [hu, ← mulIdentity_989, Units.inv_mul, oneIdentity_335]
      calc algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) ((x⁻¹ : _) : _)
          = idealEqLog K M (v.adicCompletion K) ((u⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : _) *
              algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) x *
              algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) ((x⁻¹ : _) : _) := by
            rw [h1, one_mul]
        _ = idealEqLog K M (v.adicCompletion K) ((u⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : _) := by
            rw [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  · intro ha
    exact Subgroup.subset_closure ha
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
theorem indexEqFinrank (hcyc : IsCyclic Gal(M/K)) :
    (hqAdicSub_2 K M v).index = Module.finrank K M / cardIdeal K M v.asIdeal := by
  obtain ⟨σ, hσ⟩ := hcyc.exists_generator
  have : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  have : Infinite (v.adicCompletion K) := inferInstance
  have hnfImpl : orderOf σ = Module.finrank K M := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank]
  obtain ⟨-, hH⟩ := adicCompletionEqOrderOf (v := v) σ hσ
  have hm1 : Nat.card (kerObj (hqEnd_5 (unitAct K M (v.adicCompletion K) σ)) (orderOf σ)) = 1 := by
    change ((1 - hqEnd_5 (unitAct K M (v.adicCompletion K) σ)).range.addSubgroupOf
      (hqEnd (hqEnd_5 (unitAct K M (v.adicCompletion K) σ)) (orderOf σ)).ker).index = 1
    rw [AddSubgroup.index_eq_one, AddSubgroup.addSubgroupOf_eq_top]
    intro x hx
    have hx' := hx
    change hqEnd (hqEnd_5 (unitAct K M (v.adicCompletion K) σ)) (orderOf σ)
      (Additive.ofMul x.toMul) = 0 at hx'
    rw [additiveIdentity_3] at hx'
    have hprodImpl : ∏ i ∈ Finset.range (orderOf σ), adicAct K M (v.adicCompletion K) (σ ^ i)
        (x.toMul : v.adicCompletion K ⊗[K] M) = 1 := by
      have := congrArg Units.val (ofMul_eq_zero.mp hx')
      rw [Units.coe_prod] at this
      exact this
    obtain ⟨t, ht⟩ := arithmeticActionEqT σ hσ x.toMul hprodImpl
    refine ⟨Additive.ofMul t, ?_⟩
    change Additive.ofMul t - Additive.ofMul (unitAct K M (v.adicCompletion K) σ t) = x
    rw [← ofMul_div]
    apply Additive.toMul.injective
    change t / unitAct K M (v.adicCompletion K) σ t = x.toMul
    symm
    rw [eq_div_iff_mul_eq']
    exact Units.ext ht
  have hfix : ∀ c : Additive (v.adicCompletion K)ˣ,
      MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
        (v.adicCompletion K ⊗[K] M)).toMonoidHom) c ∈
        (1 - hqEnd_5 (unitAct K M (v.adicCompletion K) σ)).ker := by
    intro c
    change MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
        (v.adicCompletion K ⊗[K] M)).toMonoidHom) c - hqEnd_5 (unitAct K M (v.adicCompletion K) σ)
        (MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
        (v.adicCompletion K ⊗[K] M)).toMonoidHom) c) = 0
    rw [sub_eq_zero]
    apply Additive.toMul.injective
    apply Units.ext
    exact (arithmeticActionEqAlgebraMap σ _).symm
  obtain ⟨π, hπ⟩ : ∃ π : Additive (v.adicCompletion K)ˣ →+
      (1 - hqEnd_5 (unitAct K M (v.adicCompletion K) σ)).ker, ∀ c,
      ((π c : Additive (v.adicCompletion K ⊗[K] M)ˣ).toMul : v.adicCompletion K ⊗[K] M) =
        algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) (c.toMul : _) :=
    ⟨AddMonoidHom.codRestrict (MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
      (v.adicCompletion K ⊗[K] M)).toMonoidHom)) _ hfix, fun c => rfl⟩
  have hsurj : Function.Surjective π := by
    rintro ⟨x, hx⟩
    have hx1 : unitAct K M (v.adicCompletion K) σ x.toMul = x.toMul := by
      have h : x - hqEnd_5 (unitAct K M (v.adicCompletion K) σ) x = 0 := hx
      rw [sub_eq_zero] at h
      exact congrArg Additive.toMul h.symm
    have hxa : adicAct K M (v.adicCompletion K) σ (x.toMul : v.adicCompletion K ⊗[K] M) = x.toMul :=
      congrArg Units.val hx1
    have hallImpl : ∀ τ : Gal(M/K),
        adicAct K M (v.adicCompletion K) τ (x.toMul : v.adicCompletion K ⊗[K] M) = x.toMul := by
      intro τ
      obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp
        (mem_powers_iff_mem_zpowers.mpr (hσ τ))
      rw [arithmeticActionIdentity_30]
      exact Function.iterate_fixed hxa k
    obtain ⟨c, hc⟩ := xEqAlgebraMap_4 _ hallImpl
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact (x.toMul).ne_zero hc
    refine ⟨Additive.ofMul (Units.mk0 c hc0), ?_⟩
    apply Subtype.ext
    apply Additive.toMul.injective
    apply Units.ext
    rw [hπ]
    exact hc.symm
  have hcomap : ((hqEnd (hqEnd_5 (unitAct K M (v.adicCompletion K) σ)) (orderOf σ)).range.addSubgroupOf
      (1 - hqEnd_5 (unitAct K M (v.adicCompletion K) σ)).ker).comap π =
        (hqAdicSub_2 K M v).toAddSubgroup := by
    ext c
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    change _ ↔ Additive.toMul c ∈ hqAdicSub_2 K M v
    rw [adicCompletionIff_2]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y.toMul, ?_⟩
      have hy' : hqEnd (hqEnd_5 (unitAct K M (v.adicCompletion K) σ)) (orderOf σ)
          (Additive.ofMul y.toMul) = (π c : Additive (v.adicCompletion K ⊗[K] M)ˣ) := hy
      rw [additiveIdentity_3] at hy'
      have h2 := congrArg Units.val (congrArg Additive.toMul hy')
      rw [hπ] at h2
      rw [← rangeIdentity_190 σ hσ, ← h2, toMul_ofMul, Units.coe_prod]
      rfl
    · rintro ⟨u, hu⟩
      refine ⟨Additive.ofMul u, (additiveIdentity_3 σ (orderOf σ) u).trans ?_⟩
      apply Additive.toMul.injective
      apply Units.ext
      rw [hπ, hu, ← rangeIdentity_190 σ hσ]
      change ((∏ i ∈ Finset.range (orderOf σ), unitAct K M (v.adicCompletion K) (σ ^ i) u :
        (v.adicCompletion K ⊗[K] M)ˣ) : v.adicCompletion K ⊗[K] M) = _
      rw [Units.coe_prod]
      rfl
  have hm0 : Nat.card (submoduleField (hqEnd_5 (unitAct K M (v.adicCompletion K) σ)) (orderOf σ)) =
      (hqAdicSub_2 K M v).index := by
    change ((hqEnd (hqEnd_5 (unitAct K M (v.adicCompletion K) σ)) (orderOf σ)).range.addSubgroupOf
      (1 - hqEnd_5 (unitAct K M (v.adicCompletion K) σ)).ker).index = _
    rw [← AddSubgroup.index_comap_of_surjective _ hsurj, hcomap, Subgroup.index_toAddSubgroup]
  rw [hqCardSub, hm1, Nat.cast_one, div_one] at hH
  have h0 : Nat.card (submoduleField (hqEnd_5 (unitAct K M (v.adicCompletion K) σ)) (orderOf σ)) =
      orderOf σ / cardIdeal K M v.asIdeal := by
    exact_mod_cast hH
  rw [← hm0, h0, hnfImpl]
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/AlgebraMapIdentity2.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
variable {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]
theorem algebraMapIdentity_266 [FiniteDimensional K M] [IsGalois K M] (y : M) :
    idealEqLog K M F (1 ⊗ₜ[K] y) = algebraMap F (F ⊗[K] M) (algebraMap K F (Algebra.norm K y)) := by
  classical
  have h1 : ∀ τ : M ≃ₐ[K] M, adicAct K M F τ (1 ⊗ₜ[K] y) =
      Algebra.TensorProduct.includeRight (R := K) (A := F) (τ y) := by
    intro τ
    simp [adicAct, Algebra.TensorProduct.includeRight_apply]
  unfold idealEqLog
  rw [Finset.prod_congr rfl (fun τ _ => h1 τ), ← map_prod,
    ← Algebra.norm_eq_prod_automorphisms, AlgHom.commutes,
    IsScalarTower.algebraMap_apply K F (F ⊗[K] M)]
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/FinrankLeLocalIndex2.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
theorem finrankLeLocalIndex_2 (hcyc : IsCyclic Gal(M/K)) (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    (∃ κ : ℕ, ∀ k, κ ≤ k → Module.finrank K M / cardIdeal K M p ≤ localIndexImpl K M p k) ∧
      (¬ IdealIsMaximalCondition K M p → ∀ k, Module.finrank K M / cardIdeal K M p ≤ localIndexImpl K M p k) := by
  refine ⟨?_, fun hunr k => LocalImpl.finrankLeLocalIndex p hp hunr k⟩
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
    ⟨p, hp.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hp
      (NumberField.RingOfIntegers.not_isField K)⟩
  obtain ⟨κ, hκ⟩ := LocalImpl.existsIsAlgebraicExistsIntegral (K := K) (M := M) (v := v) hcyc
  refine ⟨κ, fun k hk => ?_⟩
  have hH : ∀ y : Mˣ, Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K)
      (Units.map (Algebra.norm K : M →* K) y) ∈ LocalImpl.hqAdicSub_2 K M v := by
    intro y
    let f : M →* TensorProduct K (v.adicCompletion K) M :=
      (Algebra.TensorProduct.includeRight (R := K) (A := v.adicCompletion K) (B := M)).toMonoidHom
    apply Subgroup.subset_closure
    refine ⟨Units.map f y, ?_⟩
    have hf : ((Units.map f y : (TensorProduct K (v.adicCompletion K) M)ˣ) : TensorProduct K (v.adicCompletion K) M) =
        TensorProduct.tmul K (1 : v.adicCompletion K) (y : M) := rfl
    rw [hf, LocalImpl.algebraMapIdentity_266]
    rfl
  have h1 := (LocalImpl.indexNeZero (M := M) v k (LocalImpl.hqAdicSub_2 K M v) hH).1
  rw [sup_eq_right.mpr (hκ k hk), LocalImpl.indexEqFinrank hcyc] at h1
  exact h1
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/ExistsSubmoduleAlgebraMap.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private theorem aNeIdeal {R : Type*} [CommRing R] [IsDedekindDomain R] (N I : Ideal R)
    (hI : I ≠ ⊥) (inlInr : N ≠ ⊥) : ∃ (J : Ideal R) (a b : R), a ≠ 0 ∧ b ≠ 0 ∧ J ≠ ⊥ ∧
      Ideal.span {a} * I = Ideal.span {b} * J ∧ J ⊔ N = ⊤ := by
  by_cases hN : N = ⊤
  · exact ⟨I, 1, 1, one_ne_zero, one_ne_zero, hI, rfl, by rw [hN, sup_top_eq]⟩
  obtain ⟨b, hbIImpl, hb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨J', hJ'⟩ : I ∣ Ideal.span {b} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr hbIImpl)
  have hTripleAtLengthIdentity : J' ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hJ'
    exact hb hJ'
  have h1 : J' ≠ 0 := by rwa [Ideal.zero_eq_bot]
  have hN1 : N ≠ 0 := by rwa [Ideal.zero_eq_bot]
  have hL : J' * N ≠ 0 := mul_ne_zero h1 hN1
  obtain ⟨c, hc⟩ := IsDedekindDomain.exists_sup_span_eq (Ideal.mul_le_left : J' * N ≤ J') hL
  have hIdealIdentity_21 : c ∈ J' := hc ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self c)
  obtain ⟨J, hJImpl⟩ : J' ∣ Ideal.span {c} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hIdealIdentity_21)
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h2 : J' * N = J' * 1 := by
      rw [mul_one]
      simpa using hc
    exact hN (by simpa using mul_left_cancel₀ h1 h2)
  refine ⟨J, c, b, hc0, hb, ?_, ?_, ?_⟩
  · rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hJImpl
    exact hc0 hJImpl
  · rw [hJImpl, hJ']
    ring
  · by_contra H
    obtain ⟨P, hP, hJP⟩ := Ideal.exists_le_maximal _ H
    have h3 : J' ≤ J' * P := by
      calc J' = J' * N ⊔ Ideal.span {c} := hc.symm
        _ ≤ J' * P := by
          refine sup_le (Ideal.mul_mono_right (le_trans le_sup_right hJP)) ?_
          rw [hJImpl]
          exact Ideal.mul_mono_right (le_trans le_sup_left hJP)
    obtain ⟨K0, hK0⟩ := Ideal.dvd_iff_le.mpr h3
    have h4 : J' * 1 = J' * (P * K0) := by
      rw [mul_one, ← mul_assoc]
      exact hK0
    have h5 := mul_left_cancel₀ h1 h4
    apply hP.ne_top
    rw [eq_top_iff, ← Ideal.one_eq_top, h5]
    exact Ideal.mul_le_left
private theorem idealDistinct {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Fintype (ClassGroup R)] (N : Ideal R) (inlInr : N ≠ ⊥) :
    ∃ S : Finset (Ideal R), (∀ J ∈ S, J ≠ ⊥ ∧ J ⊔ N = ⊤) ∧ ∀ I : Ideal R, I ≠ ⊥ →
      ∃ J ∈ S, ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ Ideal.span {a} * I = Ideal.span {b} * J := by
  classical
  have hr : ∀ c : ClassGroup R, ∃ expSymElim : (Ideal R)⁰, ClassGroup.mk0 expSymElim = c :=
    fun c => ClassGroup.mk0_surjective c
  choose expSymElim hI0 using hr
  have hk : ∀ c : ClassGroup R, ∃ (J : Ideal R) (a b : R), a ≠ 0 ∧ b ≠ 0 ∧ J ≠ ⊥ ∧
      Ideal.span {a} * (expSymElim c : Ideal R) = Ideal.span {b} * J ∧ J ⊔ N = ⊤ := by
    intro c
    refine aNeIdeal N _ ?_ inlInr
    have := nonZeroDivisors.coe_ne_zero (expSymElim c)
    rwa [Ideal.zero_eq_bot] at this
  choose J a b ha hb hJImpl he hcop using hk
  refine ⟨Finset.univ.image J, ?_, ?_⟩
  · intro LamAlgebraicNumbersCondition h
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp h
    exact ⟨hJImpl c, hcop c⟩
  · intro I hI
    have hI' : I ∈ (Ideal R)⁰ := mem_nonZeroDivisors_of_ne_zero (by rwa [Ideal.zero_eq_bot])
    obtain ⟨x, y, hx, hy, hxy⟩ :=
      ClassGroup.mk0_eq_mk0_iff.mp (hI0 (ClassGroup.mk0 ⟨I, hI'⟩)).symm
    refine ⟨J (ClassGroup.mk0 ⟨I, hI'⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      a (ClassGroup.mk0 ⟨I, hI'⟩) * x, y * b (ClassGroup.mk0 ⟨I, hI'⟩),
      mul_ne_zero (ha _) hx, mul_ne_zero hy (hb _), ?_⟩
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
      mul_assoc, hxy, mul_assoc, ← he]
    ring
theorem existsSubmoduleAlgebraMap (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) : ∃ T : Finset (Ideal (𝓞 K)),
    (∀ p ∈ T, p.IsMaximal ∧ ¬ m ≤ p ∧ ¬ IdealIsMaximalCondition K M p) ∧
    IdealSpanCondition_4 M (fun Q => Q.under (𝓞 K) ∈ T) ∧ IdealSpanCondition_4 K (· ∈ T) := by
  classical
  obtain ⟨intermediateFieldFrame, hR0Impl⟩ := finitePlaceIsUnramifiedIn (K := K) (M := M)
  have hPNeBot_2 : ∀ p ∈ intermediateFieldFrame, p ≠ ⊥ := fun p hp =>
    Ring.ne_bot_of_isMaximal_of_not_isField ((hR0Impl p).mp hp).1 (NumberField.RingOfIntegers.not_isField K)
  set SubfieldAlgebraicIndependent_2 : Ideal (𝓞 K) := m * ∏ p ∈ intermediateFieldFrame, p with extInProof_15
  have hBotDistinct_9 : SubfieldAlgebraicIndependent_2 ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot, extInProof_15]
    refine mul_ne_zero (by rwa [Ideal.zero_eq_bot]) ?_
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    rw [Ideal.zero_eq_bot]
    exact hPNeBot_2 p hp
  set isLeftIsRight : Ideal (𝓞 M) := SubfieldAlgebraicIndependent_2.map (algebraMap (𝓞 K) (𝓞 M)) with hNM
  have hNM0 : isLeftIsRight ≠ ⊥ := by
    rw [hNM, Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M))]
    exact hBotDistinct_9
  obtain ⟨toFinsetInProof_3, hIdealDistinct_23, hIdealDistinct_22⟩ := idealDistinct SubfieldAlgebraicIndependent_2 hBotDistinct_9
  obtain ⟨MatrixCondition_3, hMatrixConditionIdealDistinct_2, hMatrixConditionIdealDistinct⟩ := idealDistinct isLeftIsRight hNM0
  have key : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ SubfieldAlgebraicIndependent_2 ≤ p → ¬ m ≤ p ∧ ¬ IdealIsMaximalCondition K M p :=
    fun p hp h => ⟨fun hm => h (le_trans Ideal.mul_le_left hm), fun hr => h (le_trans
      Ideal.mul_le_right (Ideal.dvd_iff_le.mp
        (Finset.dvd_prod_of_mem (fun q => q) ((hR0Impl p).mpr ⟨hp, hr⟩))))⟩
  refine ⟨toFinsetInProof_3.biUnion (fun J => (UniqueFactorizationMonoid.normalizedFactors J).toFinset) ∪
    MatrixCondition_3.biUnion (fun J => (UniqueFactorizationMonoid.normalizedFactors J).toFinset.image
      (fun Q => Q.under (𝓞 K))), ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨J, hJImpl, hPolynomialMemJ⟩ := Finset.mem_biUnion.mp h
      rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (hIdealDistinct_23 J hJImpl).1] at hPolynomialMemJ
      have hp0 : p ≠ ⊥ := fun h0 => (hIdealDistinct_23 J hJImpl).1 (eq_bot_iff.mpr (h0 ▸ hPolynomialMemJ.2))
      have hmax : p.IsMaximal := hPolynomialMemJ.1.isMaximal hp0
      refine ⟨hmax, key p hmax fun hN => hmax.ne_top ?_⟩
      rw [eq_top_iff, ← (hIdealDistinct_23 J hJImpl).2]
      exact sup_le hPolynomialMemJ.2 hN
    · obtain ⟨J, hJImpl, hPolynomialMemJ⟩ := Finset.mem_biUnion.mp h
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hPolynomialMemJ
      rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (hMatrixConditionIdealDistinct_2 J hJImpl).1] at hQ
      have hAevalGtElim : Q ≠ ⊥ := fun h0 => (hMatrixConditionIdealDistinct_2 J hJImpl).1 (eq_bot_iff.mpr (h0 ▸ hQ.2))
      have hQmax : Q.IsMaximal := hQ.1.isMaximal hAevalGtElim
      have hmax : (Q.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under (𝓞 K) Q
      refine ⟨hmax, key _ hmax fun hN => hQmax.ne_top ?_⟩
      rw [eq_top_iff, ← (hMatrixConditionIdealDistinct_2 J hJImpl).2]
      refine sup_le hQ.2 ?_
      rw [hNM, Ideal.map_le_iff_le_comap]
      exact hN
  · intro I hI
    obtain ⟨J, hJImpl, a, b, ha, hb, he⟩ := hMatrixConditionIdealDistinct I hI
    refine ⟨J, a, b, ha, hb, (hMatrixConditionIdealDistinct_2 J hJImpl).1, he, fun Q hQ isCoprimeIdeal_4 => ?_⟩
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨J, hJImpl, Finset.mem_image.mpr ⟨Q, ?_, rfl⟩⟩)
    rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (hMatrixConditionIdealDistinct_2 J hJImpl).1]
    exact ⟨hQ.isPrime, isCoprimeIdeal_4⟩
  · intro I hI
    obtain ⟨J, hJImpl, a, b, ha, hb, he⟩ := hIdealDistinct_22 I hI
    refine ⟨J, a, b, ha, hb, (hIdealDistinct_23 J hJImpl).1, he, fun Q hQ isCoprimeIdeal_4 => ?_⟩
    refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨J, hJImpl, ?_⟩)
    rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (hIdealDistinct_23 J hJImpl).1]
    exact ⟨hQ.isPrime, isCoprimeIdeal_4⟩
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/FinrankLocalIndex.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
open NumberField NumberField.InfinitePlace
private lemma pNeBot_2 (K : Type) [Field K] [NumberField K] (p : Ideal (𝓞 K))
    (hp : p.IsMaximal) : p ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField hp (NumberField.RingOfIntegers.not_isField K)
private lemma boxIdentity_5 (K : Type) [Field K] [NumberField K] (m p : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    (hp : p.IsMaximal) (k : ℕ) (hle : m ≤ p ^ k) : k ≤ NormIndex.finInf K m p := by
  have hp0 : p ≠ ⊥ := pNeBot_2 K p hp
  have hprime : Prime p := Ideal.prime_of_isPrime hp0 hp.isPrime
  have hdvd : p ^ k ∣ m := Ideal.dvd_iff_le.mpr hle
  have hle' : UniqueFactorizationMonoid.normalizedFactors (p ^ k) ≤
      UniqueFactorizationMonoid.normalizedFactors m :=
    (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero _ hp0) hm).mp hdvd
  have hcountImpl := Multiset.count_le_of_le p hle'
  rw [UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hprime.irreducible, normalize_eq,
    Multiset.count_nsmul, Multiset.count_singleton_self, mul_one] at hcountImpl
  exact hcountImpl
theorem finrankLocalIndex : NumberFieldIsGaloisCondition_5 := by
  intro K M _ _ _ _ _ _ hcyc
  classical
  obtain ⟨R, hR⟩ := NormIndex.finitePlaceIsUnramifiedIn (K := K) (M := M)
  have hValueNonneg_22 : ∀ p ∈ R, ∃ κ : ℕ, ∀ k, κ ≤ k →
      Module.finrank K M / NormIndex.cardIdeal K M p ≤ NormIndex.localIndexImpl K M p k :=
    fun p hp => (NormIndex.finrankLeLocalIndex_2 hcyc p ((hR p).1 hp).1).1
  choose! κ hκ using hValueNonneg_22
  set κ' : Ideal (𝓞 K) → ℕ := fun p => max (κ p) 1 with hκ'
  set m₀ : Ideal (𝓞 K) := ∏ p ∈ R, p ^ κ' p with hm₀
  have hBotDistinct_4 : m₀ ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot, hm₀, Finset.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact pNeBot_2 K p ((hR p).1 hp).1)
  have hByIdentity_567 : ∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔ IdealIsMaximalCondition K M p) := by
    intro p hp
    constructor
    · intro hle
      obtain ⟨q, hq, hqp⟩ := (Ideal.IsPrime.prod_le hp.isPrime).mp hle
      have hqp' : q ≤ p := Ideal.IsPrime.le_of_pow_le (hP := hp.isPrime) hqp
      have hIsMaximalIdentity : q.IsMaximal := ((hR q).1 hq).1
      have : q = p := hIsMaximalIdentity.eq_of_le hp.ne_top hqp'
      subst this
      exact ((hR q).1 hq).2
    · intro isDedekindDomainHeightOneSpectrum_8
      have hValueEqZero_17 : p ∈ R := (hR p).2 ⟨hp, isDedekindDomainHeightOneSpectrum_8⟩
      calc m₀ ≤ p ^ κ' p := Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hValueEqZero_17)
        _ ≤ p := Ideal.pow_le_self (by simp [hκ'])
  refine ⟨m₀, hBotDistinct_4, hByIdentity_567, fun m hm hle => ?_⟩
  obtain ⟨T, hT, hHqp_2, hHqp⟩ := NormIndex.existsSubmoduleAlgebraMap (M := M) m hm
  set S := T ∪ NormIndex.valueEqZero_7 K m with hSdef
  have isDedekindDomainHeightOneSpectrum_8 : ∀ p : Ideal (𝓞 K), p.IsMaximal → IdealIsMaximalCondition K M p → m ≤ p :=
    fun p hp hr => hle.trans ((hByIdentity_567 p hp).2 hr)
  have G := NormIndex.localIndexLeSubgroup m hm T (fun p hp => ⟨(hT p hp).1, (hT p hp).2.1⟩) isDedekindDomainHeightOneSpectrum_8 hHqp_2
  have hS : ∀ p ∈ S, p.IsMaximal := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (hT p h).1
    · have hmem : p ∈ UniqueFactorizationMonoid.normalizedFactors m := Multiset.mem_toFinset.mp h
      have hpr : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hmem
      have hp0 : p ≠ ⊥ := by rw [← Ideal.zero_eq_bot]; exact hpr.ne_zero
      exact Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hpr) hp0
  have derivationInProof_134 : NormIndex.IdealSpanCondition_4 K (· ∈ S) := by
    intro I hI
    obtain ⟨J, a, b, ha, hb, hJImpl, heq, hsupp⟩ := hHqp I hI
    exact ⟨J, a, b, ha, hb, hJImpl, heq, fun Q hQ isCoprimeIdeal_4 => Finset.mem_union_left _ (hsupp Q hQ isCoprimeIdeal_4)⟩
  have hByIdentity_430 : ∀ p : Ideal (𝓞 K), p.IsMaximal → IdealIsMaximalCondition K M p → p ∈ S := by
    intro p hp hr
    apply Finset.mem_union_right
    have h1 : 1 ≤ NormIndex.finInf K m p := boxIdentity_5 K m p hm hp 1 (by rw [pow_one]; exact isDedekindDomainHeightOneSpectrum_8 p hp hr)
    unfold NormIndex.valueEqZero_7
    rw [Multiset.mem_toFinset]
    exact Multiset.count_pos.mp h1
  have U := NormIndex.finrankBound_56 hcyc S hS derivationInProof_134 hByIdentity_430 (NormIndex.finInf K m)
  set n := Module.finrank K M with hn
  set Λ := ∏ p ∈ S, NormIndex.localIndexImpl K M p (NormIndex.finInf K m p) with hΛ
  set X := ∏ p ∈ S, n / NormIndex.cardIdeal K M p with hX
  set I := (NormIndex.subgroupInProof_39 K M S (NormIndex.finInf K m)).relIndex (NormIndex.subgroupInProof_31 K S) with hI
  set h := cardQuotInProof K M m with hh
  set r := (infinitePlaceIsReal_2 K M).card with hr
  have hCardEqMulLeMulLeft_2 : X ≤ Λ := by
    apply Finset.prod_le_prod
    · exact fun _ _ => Nat.zero_le _
    intro p hp
    by_cases hpr : IdealIsMaximalCondition K M p
    · have hValueEqZero_17 : p ∈ R := (hR p).2 ⟨hS p hp, hpr⟩
      apply hκ p hValueEqZero_17
      have h1 : κ p ≤ κ' p := le_max_left _ _
      have h2 : κ' p ≤ NormIndex.finInf K m p := by
        apply boxIdentity_5 K m p hm (hS p hp)
        exact hle.trans (Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hValueEqZero_17))
      exact h1.trans h2
    · exact (NormIndex.finrankLeLocalIndex_2 hcyc p (hS p hp)).2 hpr _
  have hXPos : 0 < X := by
    apply Finset.prod_pos
    intro p hp
    obtain ⟨h1, h2⟩ := NormIndex.oneLeCardIdeal (M := M) p (hS p hp)
    exact Nat.div_pos h2 h1
  have hAddNeZero : 0 < 2 ^ r := pow_pos (by norm_num) _
  have hIdealEqPosOfNeZero_3 : 0 < I := by
    rcases Nat.eq_zero_or_pos I with h0 | h0
    · exfalso
      rw [h0, mul_zero] at G
      have : 0 < Λ * 2 ^ r := Nat.mul_pos (lt_of_lt_of_le hXPos hCardEqMulLeMulLeft_2) hAddNeZero
      omega
    · exact h0
  have key : n * I ≤ h * I :=
    calc n * I ≤ X * 2 ^ r := U
      _ ≤ Λ * 2 ^ r := Nat.mul_le_mul_right _ hCardEqMulLeMulLeft_2
      _ ≤ h * I := G
  exact Nat.le_of_mul_le_mul_right key hIdealEqPosOfNeZero_3
end ArtinReciprocity
end DeductionImpl
end
noncomputable section

namespace SignedIdealBridge

open NumberField Ideal UniqueFactorizationMonoid
open DeductionImpl.ArtinReciprocity
open DeductionImpl.ArtinReciprocity.AlgebraMapCondition_5
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L] {m : Ideal (𝓞 K)}

abbrev groupOfFinite (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (m : Ideal (𝓞 K)) [Finite (QuotientCarrier K L m)] :
    CommGroup (QuotientCarrier K L m) := by
  letI := isCancelMulQuotientCarrier K L m
  apply commGroupOfIsUnit
  intro x
  apply isUnit_iff_exists_inv.mpr
  have hinj : Function.Injective (fun y : QuotientCarrier K L m => x * y) := fun _ _ h => mul_left_cancel h
  exact Finite.surjective_of_injective hinj 1

def primeLabel (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m I : Ideal (𝓞 K)) : QuotientCarrier K L m :=
  if h : I ≠ ⊥ ∧ IsCoprime I m then quotientCarrier_3 h else 1

def label (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m I : Ideal (𝓞 K)) : QuotientCarrier K L m :=
  ((normalizedFactors I).map (primeLabel L m)).prod

theorem label_prime {P : Ideal (𝓞 K)} (hp : Prime P) :
    label L m P = primeLabel L m P := by
  unfold label
  rw [normalizedFactors_irreducible hp.irreducible, normalize_eq,
    Multiset.map_singleton, Multiset.prod_singleton]

theorem label_mul {I J : Ideal (𝓞 K)} (hi : I ≠ 0) (hj : J ≠ 0) :
    label L m (I*J) = label L m I * label L m J := by
  unfold label
  rw [normalizedFactors_mul hi hj, Multiset.map_add, Multiset.prod_add]

theorem label_good (I : Ideal (𝓞 K)) (h : I ≠ ⊥ ∧ IsCoprime I m) :
    label L m I = quotientCarrier_3 h := by
  revert h
  refine induction_on_prime I ?_ ?_ ?_
  · intro h
    exact (h.1 rfl).elim
  · intro J hj
    have he : J = ⊤ := Ideal.isUnit_iff.mp hj
    subst J
    intro h
    rw [show quotientCarrier_3 (M := L) h = 1 from quotientCarrier_2,
      ← Ideal.one_eq_top]
    simp only [label, normalizedFactors_one, Multiset.map_zero, Multiset.prod_zero]
  intro J P hj hp ih h
  have hJ : J ≠ ⊥ ∧ IsCoprime J m :=
    ⟨hj, h.2.of_isCoprime_of_dvd_left (dvd_mul_left J P)⟩
  have hP : P ≠ ⊥ ∧ IsCoprime P m :=
    ⟨hp.ne_zero, h.2.of_isCoprime_of_dvd_left (dvd_mul_right P J)⟩
  rw [label_mul hp.ne_zero hj, label_prime hp, ih hJ]
  unfold primeLabel
  rw [dif_pos hP]
  exact (quotientCarrier_4 hP hJ).symm

theorem onto : Function.Surjective (label L m) := by
  intro x
  obtain ⟨I, hi, rfl⟩ := quotientCarrierEqX x
  exact ⟨I, label_good I hi⟩

theorem signed {x : 𝓞 K} (h : EmbeddingOfIsRealCondition K L m x) :
    label L m (Ideal.span {x}) = 1 := by
  have hi := idealNeIsCoprime_2 h.1 h.2.1
  rw [label_good _ hi, ← quotientCarrier_2 (K := K) (M := L) (m := m)]
  apply (quotientCarrier_5 _ _).mpr
  refine ⟨1, x, 1, 1, oneNeZeroInProof_4 m, h, one_ne_zero, one_ne_zero,
    isCoprime_one_left, isCoprime_one_left, ?_⟩
  simp

theorem norm_eq_one {I : Ideal (𝓞 K)} (hi : I ≠ ⊥ ∧ IsCoprime I m)
    {J : Ideal (𝓞 L)} (hj : J ≠ ⊥)
    (hc : IsCoprime J (m.map (algebraMap (𝓞 K) (𝓞 L))))
    (he : Ideal.relNorm (𝓞 K) J = I) : label L m I = 1 := by
  rw [label_good I hi, ← quotientCarrier_2 (K := K) (M := L) (m := m)]
  apply (quotientCarrier_5 _ _).mpr
  refine ⟨1, 1, 1, J, oneNeZeroInProof_4 m, oneNeZeroInProof_4 m, one_ne_zero, hj,
    isCoprime_one_left, hc, ?_⟩
  simp [he]

end SignedIdealBridge
end

open NumberField
open DeductionImpl.ArtinReciprocity
open DeductionImpl.ArtinReciprocity.AlgebraMapCondition_5
open SignedIdealBridge
open scoped Classical

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro K M _ _ _ _ _ _ hc
  obtain ⟨m₀,h0,hs,low⟩ := finrankLocalIndex K M hc
  refine ⟨m₀,h0,hs,?_⟩
  intro m hm he V s t
  have hl : Nat.card Gal(M/K) ≤ cardQuotInProof K M m := by
    rw [IsGalois.card_aut_eq_finrank]
    exact low m hm he
  letI : Finite (QuotientCarrier K M m) := by
    apply Nat.finite_of_card_ne_zero
    rw [cardIdentity_23]
    exact (Nat.card_pos.trans_le hl).ne'
  letI := groupOfFinite K M m
  refine ⟨QuotientCarrier K M m, inferInstance, inferInstance, label M m,
    ?_, onto, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cardIdentity_23]
    exact hl
  · rw [label, UniqueFactorizationMonoid.normalizedFactors_zero, Multiset.map_zero, Multiset.prod_zero]
  · rw [label, UniqueFactorizationMonoid.normalizedFactors_one, Multiset.map_zero, Multiset.prod_zero]
  · exact fun _ _ hi hj => label_mul hi hj
  · intro P hp hbad
    rw [label_prime hp]
    unfold primeLabel
    exact dif_neg fun h => hbad h.2
  · exact fun a ha => signed (K := K) (L := M) (m := m) (x := a) ha
  · intro J ht hn hc
    exact norm_eq_one ⟨hn, hc⟩ ht.1 ht.2 rfl
