import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f59eb6e6239809a8f55d53daa84d064452f3f50d/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H3.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FrobeniusDensity_BadPrimes.lean
-- Adapted from Fermat's Last Theorem in Lean 4. Copyright 2026 Anthropic, PBC. Apache-2.0.

/-!
# A rational bound for primes with nontrivial inertia

For each nonidentity automorphism choose an integral element that it
moves. The product of the absolute norms of all those displacements
is positive and divisible by every prime with nontrivial inertia.
-/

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
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
