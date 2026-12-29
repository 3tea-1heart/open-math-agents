import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

noncomputable section
namespace NormPullback
open NumberField
variable {F : Type} [Field F] [NumberField F]
def modulus (F : Type) [Field F] [NumberField F] (B : ℕ) : Ideal (𝓞 F) :=
  Ideal.span {(B : 𝓞 F)}

lemma modulus_mono {N B : ℕ} (h : N ∣ B) : modulus F B ≤ modulus F N := by
  unfold modulus
  rw [Ideal.span_singleton_le_span_singleton]
  obtain ⟨k, rfl⟩ := h
  exact ⟨(k : 𝓞 F), by rw [Nat.cast_mul]⟩
end NormPullback

namespace Sprint06
open NumberField NumberField.InfinitePlace NormPullback
open scoped Classical ComplexOrder

private theorem orbit_pos {ι : Type} (c : ι → ι) (f : ι → ℂ)
    (hc : Function.Involutive c) (hf : ∀ i, f (c i) = star (f i))
    (hn : ∀ i, f i ≠ 0) (hr : ∀ i, c i = i → 0 < f i)
    (s : Finset ι) (hs : ∀ i ∈ s, c i ∈ s) : 0 < ∏ i ∈ s, f i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | ⟨a, ha⟩
    · rw [h, Finset.prod_empty]
      exact one_pos
    rw [← Finset.mul_prod_erase s f ha]
    by_cases he : c a = a
    · refine mul_pos (hr a he) (ih _ (Finset.erase_ssubset ha) ?_)
      intro i hi
      obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
      exact Finset.mem_erase.mpr ⟨fun e => hne (hc.injective (e.trans he.symm)), hs i hi⟩
    have hb := Finset.mem_erase.mpr ⟨he, hs a ha⟩
    rw [← Finset.mul_prod_erase _ f hb, ← mul_assoc]
    refine mul_pos ?_ (ih _ (lt_trans (Finset.erase_ssubset hb)
      (Finset.erase_ssubset ha)) ?_)
    · rw [hf a, ← starRingEnd_apply, Complex.mul_conj]
      exact Complex.zero_lt_real.mpr (Complex.normSq_pos.mpr (hn a))
    · intro i hi
      obtain ⟨h₁, hi⟩ := Finset.mem_erase.mp hi
      obtain ⟨h₂, hi⟩ := Finset.mem_erase.mp hi
      exact Finset.mem_erase.mpr ⟨fun e => h₂ (hc.injective e),
        Finset.mem_erase.mpr ⟨fun e => h₁ ((hc i).symm.trans (congrArg c e)), hs i hi⟩⟩

variable {F : Type} [Field F] [NumberField F]

theorem positive_norm (K : Type) [Field K] [CharZero K] [Algebra K F]
    [FiniteDimensional K F] (e : K →+* ℝ) (x : F) (hx : x ≠ 0)
    (hp : ∀ w : F →+* ℝ, 0 < w x) : 0 < e (Algebra.norm K x) := by
  letI : Algebra K ℂ := (Complex.ofRealHom.comp e).toAlgebra
  let c : (F →ₐ[K] ℂ) → (F →ₐ[K] ℂ) := fun σ =>
    { toRingHom := ComplexEmbedding.conjugate σ.toRingHom
      commutes' := by
        intro r
        change star (σ (algebraMap K F r)) = _
        rw [σ.commutes]
        exact Complex.conj_ofReal (e r) }
  have hc : Function.Involutive c := by
    intro σ
    ext1 r
    exact star_star (σ r)
  apply Complex.zero_lt_real.mp
  change 0 < algebraMap K ℂ (Algebra.norm K x)
  rw [Algebra.norm_eq_prod_embeddings]
  refine orbit_pos c (fun σ => σ x) hc (fun σ => rfl)
    (fun σ => (map_ne_zero σ).mpr hx) ?_ _ (fun i _ => Finset.mem_univ _)
  intro σ h
  have hr : ComplexEmbedding.IsReal σ.toRingHom :=
    ComplexEmbedding.isReal_iff.mpr (congrArg AlgHom.toRingHom h)
  have hh := Complex.zero_lt_real.mpr (hp hr.embedding)
  rw [ComplexEmbedding.IsReal.coe_embedding_apply] at hh
  exact hh

private theorem integral_product {ι : Type} {C : Type} [Field C] [CharZero C]
    (f : ι → C) (n : ℕ)
    (h : ∀ i, ∃ y : C, IsIntegral ℤ y ∧ f i - 1 = n * y) (s : Finset ι) :
    ∃ z : C, IsIntegral ℤ z ∧ (∏ i ∈ s, f i) - 1 = n * z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, isIntegral_zero, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y, hy, he⟩ := h i
    obtain ⟨z, hz, ht⟩ := ih
    refine ⟨y + z + n * y * z,
      (hy.add hz).add (((isIntegral_natCast (R := ℤ) n).mul hy).mul hz), ?_⟩
    rw [Finset.prod_insert hi, sub_eq_iff_eq_add.mp he, sub_eq_iff_eq_add.mp ht]
    ring

theorem norm_congruence (K : Type) [Field K] [CharZero K] [Algebra K F]
    [FiniteDimensional K F] (x : 𝓞 F) (n : ℕ) (hd : (n : 𝓞 F) ∣ x - 1) :
    ∃ z : K, IsIntegral ℤ z ∧ Algebra.norm K (x : F) - 1 = n * z := by
  obtain ⟨y, hy⟩ := hd
  by_cases hn : n = 0
  · subst n
    have hx : x = 1 := sub_eq_zero.mp (by simpa using hy)
    subst x
    exact ⟨0, isIntegral_zero, by simp⟩
  let C := AlgebraicClosure K
  have he : (x : F) - 1 = (n : F) * (y : F) := by
    simpa only [map_sub, map_one, map_mul, map_natCast] using
      congrArg (algebraMap (𝓞 F) F) hy
  have h : ∀ σ : F →ₐ[K] C, ∃ z : C, IsIntegral ℤ z ∧ σ x - 1 = n * z := by
    intro σ
    refine ⟨σ y, (RingOfIntegers.isIntegral_coe y).map σ, ?_⟩
    simpa only [map_sub, map_one, map_mul, map_natCast] using congrArg σ he
  obtain ⟨z, hz, heq⟩ := integral_product (fun σ : F →ₐ[K] C => σ x) n h Finset.univ
  rw [← Algebra.norm_eq_prod_embeddings] at heq
  refine ⟨(Algebra.norm K (x : F) - 1) / n, ?_, (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)).symm⟩
  apply (isIntegral_algebraMap_iff (algebraMap K C).injective).mp
  rw [map_div₀, map_sub, map_one, map_natCast, heq, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn)]
  exact hz

end Sprint06

open Sprint06 NumberField NormPullback

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro K F _ _ _ _ _ N m x hx hd hp
  dsimp only
  have hxF := RingOfIntegers.coe_ne_zero_iff.mpr hx
  have he : (Algebra.intNorm (𝓞 K) (𝓞 F) x : K) = Algebra.norm K (x : F) :=
    Algebra.algebraMap_intNorm (K := K) (L := F) x
  have hN : (N : 𝓞 F) ∣ x - 1 :=
    Ideal.mem_span_singleton.mp (modulus_mono (dvd_mul_right N m) hd)
  have hm : (m : 𝓞 F) ∣ x - 1 :=
    Ideal.mem_span_singleton.mp (modulus_mono (dvd_mul_left m N) hd)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply RingOfIntegers.coe_ne_zero_iff.mp
    exact ne_of_eq_of_ne he (Algebra.norm_ne_zero_iff.mpr hxF)
  · obtain ⟨z, hz, heq⟩ := norm_congruence K x N hN
    apply Ideal.mem_span_singleton.mpr
    refine ⟨⟨z, hz⟩, ?_⟩
    apply RingOfIntegers.ext
    simp only [RingOfIntegers.coe_eq_algebraMap, map_sub, map_one, map_mul, map_natCast]
    change (Algebra.intNorm (𝓞 K) (𝓞 F) x : K) - 1 = N * z
    rw [he]
    exact heq
  · intro v
    rw [he]
    exact positive_norm K v (x : F) hxF hp
  · obtain ⟨z, hz, heq⟩ := norm_congruence ℚ x m hm
    obtain ⟨w, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz
    rw [← Algebra.coe_norm_int] at heq
    have heZ : Algebra.norm ℤ x - 1 = (m : ℤ) * w := by
      change (Algebra.norm ℤ x : ℚ) - 1 = (m : ℚ) * (w : ℚ) at heq
      exact_mod_cast heq
    have hpos := positive_norm ℚ (algebraMap ℚ ℝ) (x : F) hxF hp
    rw [← Algebra.coe_norm_int] at hpos
    change 0 < ((Algebra.norm ℤ x : ℚ) : ℝ) at hpos
    have hnn : 0 ≤ Algebra.norm ℤ x := le_of_lt (by exact_mod_cast hpos)
    rw [Ideal.absNorm_span_singleton, ← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg hnn]
    apply sub_eq_zero.mp
    rw [← Int.cast_one (R := ZMod m), ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨w, heZ⟩

end
