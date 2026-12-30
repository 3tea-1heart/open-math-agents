import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f59eb6e6239809a8f55d53daa84d064452f3f50d/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H3.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FrobeniusDensity_BadPrimes.lean
-- Adapted from Fermat's Last Theorem in Lean 4. Copyright 2026 Anthropic, PBC. Apache-2.0.

/-!
# Recovering the infinite signs from totally positive reciprocity

In the real quadratic case choose a prime with Frobenius equal to complex
conjugation in a field also containing the roots of unity of the modulus.
The negative of that prime is a negative generator congruent to one.
Its symbol fixes the character on the diagonal of the two signs.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open NumberField Ideal UniqueFactorizationMonoid
open scoped Classical

def H1 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (χ : Gal(L/K) →* ℂ),
  ∀ B : ℕ, 0 < B →
  ∃ (N : ℕ) (f : Ideal (𝓞 K) → Gal(L/K)), 1 < N ∧ 3 ∣ N ∧ B ∣ N ∧
    (∀ p : ℕ, p.Prime → ¬ p ∣ N →
      ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})],
      let J := Q.under (𝓞 K)
      ∀ h : Gal(L/K), (∀ x : 𝓞 L, h • x - x ^ absNorm J ∈ Q) →
        χ (f J) = χ h) ∧
    ∀ a : 𝓞 K, a ≠ 0 → (N : 𝓞 K) ∣ a - 1 → (∀ e : K →+* ℝ, 0 < e (a : K)) →
      ((normalizedFactors (span {a})).map (fun J => χ (f J))).prod = 1

def H2 : Prop :=
  ∀ (L : Subfield ℂ) [NumberField L] [IsGalois ℚ L] (N : ℕ), 1 < N →
  ∃ (p : ℕ), p.Prime ∧ N ∣ p + 1 ∧
    ∃ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (span {(p : ℤ)}))
      (c : Gal(L/ℚ)), (∀ z : L, (c z : ℂ) = star (z : ℂ)) ∧ IsArithFrobAt ℤ c Q

def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
    ∀ (N : ℕ), 1 < N → ∀ ψ : Ideal (𝓞 K) →* ℂ,
    (∀ a : 𝓞 K, a ≠ 0 → (N : 𝓞 K) ∣ a - 1 → (∀ e : K →+* ℝ, 0 < e (a : K)) →
      ψ (span {a}) = 1) →
    ((Nonempty (K →+* ℝ)) → ∃ a : 𝓞 K, a ≠ 0 ∧ (N : 𝓞 K) ∣ a - 1 ∧
      (∀ e : K →+* ℝ, e (a : K) < 0) ∧ ψ (span {a}) = -1) →
    ∃ ν : (K →+* ℝ) → Bool, Function.Injective ν ∧
      ∀ a : 𝓞 K, a ≠ 0 → (N : 𝓞 K) ∣ a - 1 →
        ψ (span {a}) = if ∃ e : K →+* ℝ, ν e = true ∧ e (a : K) < 0 then -1 else 1

def H4 : Prop :=
  ∀ (L : Subfield ℂ) [NumberField L] [IsGalois ℚ L]
    (H : Subgroup (L ≃ₐ[ℚ] L)) [H.Normal] (r : L ≃ₐ[ℚ] L) (χ : H →* ℂ),
    H.index = 2 → r ∉ H →
    (∀ h : H, (∀ z : L, ((h : L ≃ₐ[ℚ] L) z : ℂ) = star (z : ℂ)) →
      χ h * χ (MulAut.conjNormal r h) = -1) →
    let K := IntermediateField.fixedField H
    ∀ (N : ℕ), 1 < N →
    ∀ (ψ : Ideal (𝓞 K) →* ℂ),
      (∀ p : ℕ, p.Prime → ¬ p ∣ N →
        ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})],
        let J := Q.under (𝓞 K)
        ∀ h : H, (∀ x : 𝓞 L, h.val • x - x ^ absNorm J ∈ Q) →
          ψ J = χ h) →
      Nonempty (K →+* ℝ) →
      ∀ p : ℕ, p.Prime → N ∣ p + 1 →
      ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})],
        Q.inertia Gal(L/ℚ) = ⊥ →
      ∀ c : Gal(L/ℚ), (∀ z : L, (c z : ℂ) = star (z : ℂ)) → IsArithFrobAt ℤ c Q →
      ψ (span {(p : 𝓞 K)}) = -1

namespace RayFixed

open NumberField Ideal

private lemma moved (L : Type) [Field L] [NumberField L]
    {g : L ≃ₐ[ℚ] L} (hg : g ≠ 1) : ∃ x : 𝓞 L, g • x ≠ x := by
  by_contra! h
  refine hg (AlgEquiv.ext fun z => ?_)
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := 𝓞 L) (K := L) z
  have hx : g (algebraMap (𝓞 L) L x) = algebraMap (𝓞 L) L x :=
    congrArg (algebraMap (𝓞 L) L) (h x)
  have hy' : g (algebraMap (𝓞 L) L y) = algebraMap (𝓞 L) L y :=
    congrArg (algebraMap (𝓞 L) L) (h y)
  rw [← hxy, map_div₀, hx, hy', AlgEquiv.one_apply]

end RayFixed

open NumberField Ideal RayFixed

set_option maxHeartbeats 500000 in
private theorem finiteBad : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro L _ _ _ H hi
  constructor
  · rw [IntermediateField.finrank_eq_fixingSubgroup_index,
      IntermediateField.fixingSubgroup_fixedField]
    exact hi
  classical
  let T := {g : L ≃ₐ[ℚ] L // g ≠ 1}
  letI : Fintype T := Fintype.ofFinite _
  choose x hx using fun g : T => moved L g.property
  let J := fun g : T => Ideal.span {g.val • x g - x g}
  let n := fun g : T => absNorm (J g)
  have hn (g : T) : 0 < n g := by
    apply Nat.pos_of_ne_zero
    dsimp only [n, J]
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot, sub_eq_zero]
    exact hx g
  refine ⟨∏ g : T, n g, Finset.prod_pos (fun g _ => hn g), ?_⟩
  intro p hp hpn Q hQ hq
  by_contra h
  obtain ⟨g, hg, hg1⟩ := (Q.inertia (L ≃ₐ[ℚ] L)).bot_or_exists_ne_one.resolve_left h
  let u : T := ⟨g, hg1⟩
  have hle : J u ≤ Q := by
    dsimp only [J]
    rw [Ideal.span_singleton_le_iff_mem]
    exact hg (x u)
  have hdiv : p ∣ absNorm Q := by
    rw [← Ideal.pow_inertiaDeg p Q]
    exact dvd_pow_self p (Q.inertiaDeg_pos ℤ).ne'
  exact hpn (hdiv.trans ((Ideal.absNorm_dvd_absNorm_of_le hle).trans
    (Finset.dvd_prod_of_mem n (Finset.mem_univ u))))

namespace RayExtension

open Ideal (absNorm span)
open UniqueFactorizationMonoid
open scoped Classical NumberField

private lemma coprime_span {K : Type} [Field K] [NumberField K] {a : 𝓞 K}
    {N : ℕ} (ha : (N : 𝓞 K) ∣ a - 1) : (absNorm (span {a})).Coprime N := by
  by_contra h
  obtain ⟨p, hp, hd, hpN⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  obtain ⟨Q, hQ, hu, hdQ⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp _ hd
  have hpQ : (p : ℤ) ∈ Q.under ℤ := by
    rw [hu]
    exact Ideal.mem_span_singleton_self _
  rw [Ideal.mem_under] at hpQ
  have hpQ' : (p : 𝓞 K) ∈ Q := by simpa only [map_natCast] using hpQ
  have hNQ := Q.mem_of_dvd (Nat.cast_dvd_cast hpN) hpQ'
  have haQ : a ∈ Q := Ideal.dvd_iff_le.mp hdQ (Ideal.mem_span_singleton_self a)
  have hone := Q.sub_mem haQ (Q.mem_of_dvd ha hNQ)
  rw [sub_sub_cancel] at hone
  exact hQ.isPrime.one_notMem hone

private lemma order_product {G : Type} [Group G] [Finite G] {X : Type}
    (f : X → G) (χ : G →* ℂ) (s : Multiset X) :
    ((s.map (fun J => χ (f J))).prod) ^ Nat.card G = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_pow, ih, mul_one,
      ← map_pow, pow_card_eq_one', map_one]

end RayExtension

open RayExtension UniqueFactorizationMonoid
open Ideal (absNorm span)
open scoped Classical NumberField

set_option maxHeartbeats 750000 in
private theorem extendSymbols : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro K _ _ G _ _ f χ N hN
  let v := fun I : Ideal (𝓞 K) =>
    ((normalizedFactors I).map (fun J => χ (f J))).prod
  let u := fun I : Ideal (𝓞 K) => if (absNorm I).Coprime N then v I else 0
  have hv (I : Ideal (𝓞 K)) : v I ^ Nat.card G = 1 := order_product f χ _
  have hg : 0 < Nat.card G := Nat.card_pos
  have hnz (I : Ideal (𝓞 K)) (h : (absNorm I).Coprime N) : I ≠ 0 := by
    intro he
    rw [he, map_zero, Nat.coprime_zero_left] at h
    omega
  have h1 : u 1 = 1 := by
    dsimp only [u, v]
    rw [if_pos (by rw [map_one]; exact Nat.coprime_one_left _), normalizedFactors_one,
      Multiset.map_zero, Multiset.prod_zero]
  have hm (I J : Ideal (𝓞 K)) : u (I*J) = u I * u J := by
    dsimp only [u]
    simp only [map_mul, Nat.coprime_mul_iff_left]
    by_cases hi : (absNorm I).Coprime N
    · by_cases hj : (absNorm J).Coprime N
      · rw [if_pos ⟨hi, hj⟩, if_pos hi, if_pos hj]
        dsimp only [v]
        rw [normalizedFactors_mul (hnz I hi) (hnz J hj), Multiset.map_add, Multiset.prod_add]
      · simp [hj]
    · simp [hi]
  let ψ : Ideal (𝓞 K) →* ℂ := { toFun := u, map_one' := h1, map_mul' := hm }
  refine ⟨ψ, ?_, ⟨Nat.card G, hg, ?_⟩, ?_, ?_⟩
  · intro I
    change u I = 0 ↔ _
    have hv0 : v I ≠ 0 := by
      intro he
      have h := hv I
      rw [he, zero_pow hg.ne'] at h
      exact zero_ne_one h
    by_cases hi : (absNorm I).Coprime N <;> simp [u, hv0, hi]
  · intro I
    change u I = 0 ∨ u I ^ Nat.card G = 1
    by_cases hi : (absNorm I).Coprime N <;> simp [u, hi, hv]
  · intro a _ ha
    change u (span {a}) = _
    dsimp only [u]
    rw [if_pos (coprime_span ha)]
  · intro p hp hpN J hJ hq
    have hc : (absNorm J).Coprime N := by
      rw [← Ideal.pow_inertiaDeg p J]
      exact (hp.coprime_iff_not_dvd.mpr hpN).pow_left _
    have hpr : Prime J := (Ideal.prime_iff_isPrime (hnz J hc)).mpr hJ
    change u J = _
    dsimp only [u, v]
    rw [if_pos hc, normalizedFactors_irreducible hpr.irreducible, normalize_eq,
      Multiset.map_singleton, Multiset.prod_singleton]

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro pos conjugation signature realprime L _ _ H _ r χ hi hr hsign K B hB
  obtain ⟨hK, b, hb, unram⟩ := finiteBad L H hi
  let e : H ≃* Gal(L/K) := IntermediateField.subgroupEquivAlgEquiv H
  let θ := χ.comp e.symm.toMonoidHom
  obtain ⟨N, F, hN, h3, hbn, hF, hpos⟩ :=
    pos K L θ (B * b) (Nat.mul_pos hB hb)
  let f : Ideal (𝓞 K) → H := fun J => e.symm (F J)
  have hsym (p : ℕ) (hp : p.Prime) (hpn : ¬ p ∣ N)
      (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})]
      (u : H) (hu : ∀ x : 𝓞 L, u.val • x - x ^ absNorm (Q.under (𝓞 K)) ∈ Q) :
      χ (f (Q.under (𝓞 K))) = χ u := by
    have hs := hF p hp hpn Q (e u) hu
    change χ (f (Q.under (𝓞 K))) = χ (e.symm (e u)) at hs
    simpa only [e.symm_apply_apply] using hs
  refine ⟨N, f, hN, h3, dvd_trans (dvd_mul_right B b) hbn, hsym, ?_⟩
  obtain ⟨ψ, _, _, prod, pr⟩ := extendSymbols K H f χ N hN
  have hpos' (a : 𝓞 K) (ha : a ≠ 0) (hd : (N : 𝓞 K) ∣ a - 1)
      (he : ∀ z : K →+* ℝ, 0 < z (a : K)) : ψ (span {a}) = 1 :=
    (prod a ha hd).trans (hpos a ha hd he)
  have hneg : Nonempty (K →+* ℝ) → ∃ a : 𝓞 K, a ≠ 0 ∧ (N : 𝓞 K) ∣ a - 1 ∧
      (∀ z : K →+* ℝ, z (a : K) < 0) ∧ ψ (span {a}) = -1 := by
    intro hre
    obtain ⟨p, hp, hnp, Q, hQ, hq, c, hc, hf⟩ := conjugation L N hN
    have hpn : ¬ p ∣ N := by
      intro hn
      have h := hn.trans hnp
      exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp h)
    have hpb : ¬ p ∣ b := fun h => hpn ((h.trans (dvd_mul_left b B)).trans hbn)
    have hvalue : ψ (span {(p : 𝓞 K)}) = -1 := by
      refine realprime L H r χ hi hr hsign N hN ψ ?_ hre p hp hnp Q (unram p hp hpb Q) c hc hf
      intro t ht htn T hT hto J g hg
      haveI : J.IsPrime := inferInstanceAs ((T.under (𝓞 K)).IsPrime)
      haveI : J.LiesOver (span {(t : ℤ)}) := Ideal.LiesOver.tower_bot T J _
      exact (pr t ht htn J).trans (hsym t ht htn T g hg)
    refine ⟨-(p : 𝓞 K), neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero), ?_, ?_, ?_⟩
    · obtain ⟨m, hm⟩ := hnp
      refine ⟨-(m : 𝓞 K), ?_⟩
      have ht : (p : 𝓞 K) + 1 = N * (m : 𝓞 K) := by exact_mod_cast hm
      rw [mul_neg, ← ht]
      ring
    · intro z
      have hpr : (0 : ℝ) < p := by exact_mod_cast hp.pos
      simpa using neg_lt_zero.mpr hpr
    · simpa only [Ideal.span_singleton_neg] using hvalue
  obtain ⟨ν, hinj, hν⟩ := signature K hK N hN ψ hpos' hneg
  exact ⟨ν, hinj, fun a ha hd => (prod a ha hd).symm.trans (hν a ha hd)⟩

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
