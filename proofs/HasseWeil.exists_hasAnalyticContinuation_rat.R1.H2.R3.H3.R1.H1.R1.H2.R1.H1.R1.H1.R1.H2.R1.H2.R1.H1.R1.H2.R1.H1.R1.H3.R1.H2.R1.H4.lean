import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
# Frobenius representatives and residual degree

Choose a prime and relative Frobenius above each nonzero prime of the
base. If one fibre contains no degree-one prime above a given bound,
its reciprocal mass is bounded by a finite sum and the convergent
sum of inverse squares times the rank of the base.
-/

namespace OctPrimeLift

open NumberField Ideal Filter
open scoped Classical Pointwise

variable (D : Type) [Field D] [NumberField D]

private theorem placeCount (p : Ideal ℤ) [p.IsMaximal] :
    Fintype.card (p.primesOver (𝓞 D)) ≤ Module.finrank ℤ (𝓞 D) := by
  rw [← Ideal.sum_ramification_inertia_eq_finrank p (𝓞 D)]
  calc
    _ = ∑ _ : p.primesOver (𝓞 D), (1 : ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun P _ =>
      Nat.mul_pos (P.val.ramificationIdx_pos ℤ) (P.val.inertiaDeg_pos ℤ))

private theorem high {p : ℕ} (hp : p.Prime)
    (P : Ideal (𝓞 D)) [P.IsPrime] [P.LiesOver (span {(p : ℤ)})]
    (h : P.absNorm ≠ p) : (P.absNorm : ℝ)⁻¹ ≤ ((p : ℝ) ^ 2)⁻¹ := by
  have hpow := Ideal.pow_inertiaDeg p P
  have hdeg : 2 ≤ P.inertiaDeg ℤ := by
    have hpos := P.inertiaDeg_pos ℤ
    by_contra! hsmall
    rw [show P.inertiaDeg ℤ = 1 by omega, pow_one] at hpow
    exact h hpow.symm
  have hbound : p ^ 2 ≤ P.absNorm := (Nat.pow_le_pow_right hp.pos hdeg).trans_eq hpow
  have hpos := hp.pos
  exact inv_anti₀ (by positivity) (by exact_mod_cast hbound)

private noncomputable def major (B p : ℕ) : ℝ :=
  if p ≤ B then 1 else ((p : ℝ) ^ 2)⁻¹

private theorem major_pos (B p : ℕ) : 0 ≤ major B p := by
  unfold major
  split <;> positivity

private theorem major_sum (B : ℕ) : Summable (major B) := by
  apply Summable.of_norm_bounded_eventually_nat
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))
  filter_upwards [eventually_gt_atTop B] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (major_pos B p), major, if_neg (not_le.mpr hp)] <;>
    exact le_rfl

private noncomputable def rational (P : Ideal (𝓞 D)) := (P.under ℤ).absNorm

private theorem rational_prime (P : Ideal (𝓞 D)) (hp : Prime P) :
    (rational D P).Prime := by
  haveI : P.IsPrime := Ideal.isPrime_of_prime hp
  haveI : NeZero P := ⟨hp.ne_zero⟩
  exact Nat.absNorm_under_prime P

private theorem finite_bound (B : ℕ) (s : Finset (Ideal (𝓞 D)))
    (hs : ∀ P ∈ s, Prime P)
    (hn : ∀ P ∈ s, B < rational D P → P.absNorm ≠ rational D P) :
    (∑ P ∈ s, (P.absNorm : ℝ)⁻¹) ≤
      ∑' p : ℕ, (Module.finrank ℤ (𝓞 D) : ℝ) * major B p := by
  have hsum := (major_sum B).mul_left (Module.finrank ℤ (𝓞 D) : ℝ)
  have him : ∀ P ∈ s, rational D P ∈ s.image (rational D) :=
    fun _ h => Finset.mem_image_of_mem _ h
  rw [← Finset.sum_fiberwise_of_maps_to him]
  refine le_trans ?_ (hsum.sum_le_tsum (s.image (rational D))
    (fun p _ => mul_nonneg (Nat.cast_nonneg _) (major_pos B p)))
  refine Finset.sum_le_sum ?_
  intro p hp
  have hprime : p.Prime := by
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hp
    exact rational_prime D P (hs P hP)
  letI : (span {(p : ℤ)}).IsMaximal :=
    (Nat.prime_iff_prime_int.mp hprime).isMaximal_span_singleton
  let U := s.filter (fun P => rational D P = p)
  have hoverPrime (P : Ideal (𝓞 D)) (hP : P ∈ U) :
      P.IsPrime ∧ P.LiesOver (span {(p : ℤ)}) := by
    obtain ⟨hsP, he⟩ := Finset.mem_filter.mp hP
    rw [← he]
    exact ⟨Ideal.isPrime_of_prime (hs P hsP), Int.liesOver_span_absNorm P⟩
  have hc : U.card ≤ Module.finrank ℤ (𝓞 D) := by
    let j : U → (span {(p : ℤ)}).primesOver (𝓞 D) := fun P => ⟨P.val, hoverPrime _ P.property⟩
    have hi : Function.Injective j := by
      intro a b h
      have hv := congrArg Subtype.val h
      exact Subtype.ext hv
    rw [← Fintype.card_coe]
    exact (Fintype.card_le_of_injective j hi).trans (placeCount D _)
  have hw (P : Ideal (𝓞 D)) (hP : P ∈ U) : (P.absNorm : ℝ)⁻¹ ≤ major B p := by
    obtain ⟨hpP, hov⟩ := hoverPrime P hP
    obtain ⟨hsP, he⟩ := Finset.mem_filter.mp hP
    unfold major
    split
    · have hn0 := Ideal.absNorm_eq_zero_iff.not.mpr (hs P hsP).ne_zero
      apply inv_le_one_of_one_le₀
      exact_mod_cast (show 1 ≤ P.absNorm from Nat.pos_of_ne_zero hn0)
    · rename_i h
      apply high D hprime P
      rw [← he] at h ⊢
      exact hn P hsP (lt_of_not_ge h)
  calc
    _ ≤ ∑ _ ∈ U, major B p := Finset.sum_le_sum hw
    _ = (U.card : ℝ) * major B p := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (major_pos B p)

variable (E : Type) [Field E] [NumberField E] [Algebra D E] [IsGalois D E]

private theorem chooseFrob :
    ∃ a : Ideal (𝓞 D) → Gal(E/D), ∀ P : Ideal (𝓞 D), Prime P →
      ∃ Q : Ideal (𝓞 E), Q.IsMaximal ∧ Q.LiesOver P ∧
        ∀ x : 𝓞 E, a P • x - x ^ P.absNorm ∈ Q := by
  haveI : SMulCommClass Gal(E/D) (𝓞 D) (𝓞 E) := by
    constructor
    intro g a b
    change g • (algebraMap (𝓞 D) (𝓞 E) a * b) =
      algebraMap (𝓞 D) (𝓞 E) a * (g • b)
    have h : g • algebraMap (𝓞 D) (𝓞 E) a = algebraMap (𝓞 D) (𝓞 E) a :=
      RingOfIntegers.ext (g.commutes (a : D))
    rw [smul_mul', h]
  haveI : Algebra.IsInvariant (𝓞 D) (𝓞 E) Gal(E/D) := by
    refine ⟨fun x hx => ?_⟩
    have fixed (g : Gal(E/D)) : g (x : E) = (x : E) :=
      congrArg (algebraMap (𝓞 E) E) (hx g)
    obtain ⟨d, hd⟩ :=
      (IsGalois.mem_range_algebraMap_iff_fixed (F := D) (x : E)).mpr fixed
    have hint : IsIntegral ℤ d := by
      apply (isIntegral_algebraMap_iff (R := ℤ) (algebraMap D E).injective).mp
      rw [hd]
      exact RingOfIntegers.isIntegral_coe x
    exact ⟨⟨d, hint⟩, RingOfIntegers.ext hd⟩
  haveI : FaithfulSMul (𝓞 D) (𝓞 E) := FaithfulSMul.tower_bot (𝓞 D) (𝓞 E) E
  have chooseOne (P : Ideal (𝓞 D)) :
      ∃ g : Gal(E/D), Prime P → ∃ Q : Ideal (𝓞 E),
        Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 E, g • x - x ^ P.absNorm ∈ Q := by
    by_cases hp : Prime P
    · haveI : P.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
      obtain ⟨Q, hQ, hover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) P
      letI : Finite (𝓞 E ⧸ Q) :=
        (Ideal.absNorm_ne_zero_iff Q).mp (Ideal.absNorm_eq_zero_iff.not.mpr (NeZero.ne Q))
      obtain ⟨g, hg⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 D) Gal(E/D) Q
      refine ⟨g, fun _ => ⟨Q, hQ, hover, ?_⟩⟩
      intro x
      have hx := hg x
      rw [← Q.over_def P] at hx
      exact hx
    · exact ⟨1, fun h => (hp h).elim⟩
  choose a ha using chooseOne
  exact ⟨a, ha⟩

end OctPrimeLift

open NumberField Ideal OctPrimeLift
open scoped Classical

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
  intro D E _ _ _ _ _ _
  obtain ⟨a, ha⟩ := chooseFrob D E
  refine ⟨a, ha, ?_⟩
  intro g hdiv B
  by_contra hn
  obtain ⟨n, hn'⟩ := hdiv (∑' p : ℕ, (Module.finrank ℤ (𝓞 D) : ℝ) * major B p)
  apply (not_le.mpr hn')
  apply finite_bound D B
  · intro P hP
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2
  intro P hP hlarge hnorm
  obtain ⟨hs, hg⟩ := Finset.mem_filter.mp hP
  have hp := (Finset.mem_filter.mp hs).2
  obtain ⟨Q, hQ, hover, hfrob⟩ := ha P hp
  haveI : P.LiesOver (span {(rational D P : ℤ)}) := Int.liesOver_span_absNorm P
  refine hn ⟨rational D P, rational_prime D P hp, hlarge, Q, hQ,
    Ideal.LiesOver.trans Q P _, ?_⟩
  intro x
  rw [← hg, ← hnorm]
  exact hfrob x
