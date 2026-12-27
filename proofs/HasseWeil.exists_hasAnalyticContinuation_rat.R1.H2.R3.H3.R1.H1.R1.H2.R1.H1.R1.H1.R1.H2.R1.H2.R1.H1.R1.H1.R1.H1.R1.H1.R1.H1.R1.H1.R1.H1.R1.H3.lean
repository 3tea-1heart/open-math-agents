import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f59eb6e6239809a8f55d53daa84d064452f3f50d/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H3.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FrobeniusDensity_BadPrimes.lean
-- Adapted from Fermat's Last Theorem in Lean 4. Copyright 2026 Anthropic, PBC. Apache-2.0.

/-!
# Relative Frobenius symbols

Choose a relative arithmetic Frobenius above every nonzero prime ideal,
including ramified primes. A product of displacement norms bounds the
rational primes at which inertia can be nontrivial. Away from this
product the lifts at two primes over the same ideal are conjugate.
-/

namespace RelativeSymbols

open NumberField Ideal
open scoped Pointwise

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

private theorem inertia_bound :
    ∃ M : ℕ, 0 < M ∧ ∀ p : ℕ, ¬ p ∣ M →
      ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})],
        Q.inertia Gal(L/K) = ⊥ := by
  classical
  let T := {g : Gal(L/K) // g ≠ 1}
  letI : Fintype T := Fintype.ofFinite _
  have faithful : FaithfulSMul Gal(L/K) (𝓞 L) := IsGaloisGroup.faithful (𝓞 K)
  have moved (g : T) : ∃ x : 𝓞 L, g.val • x ≠ x := by
    by_contra! h
    exact g.property (faithful.eq_of_smul_eq_smul fun x => (h x).trans (one_smul Gal(L/K) x).symm)
  choose x hx using moved
  let J := fun g : T => Ideal.span {g.val • x g - x g}
  let n := fun g : T => absNorm (J g)
  have hn (g : T) : 0 < n g := by
    apply Nat.pos_of_ne_zero
    dsimp only [n, J]
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot, sub_eq_zero]
    exact hx g
  refine ⟨∏ g : T, n g, Finset.prod_pos (fun g _ => hn g), ?_⟩
  intro p hpn Q hQ hq
  by_contra h
  obtain ⟨g, hg, hg1⟩ := (Q.inertia Gal(L/K)).bot_or_exists_ne_one.resolve_left h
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

/-- The default value at a nonprime ideal has no arithmetic role. -/
private theorem choose_lift (P : Ideal (𝓞 K)) :
    ∃ s : Gal(L/K), Prime P → ∃ Q : Ideal (𝓞 L),
      Q.IsMaximal ∧ Q.LiesOver P ∧ IsArithFrobAt (𝓞 K) s Q := by
  by_cases hp : Prime P
  · haveI : P.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
    obtain ⟨Q, hQ, hQP⟩ :=
      Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
    haveI : Q.IsPrime := hQ.isPrime
    have hQ0 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot (p := P) hp.ne_zero Q
    haveI : Finite (𝓞 L ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQ0
    obtain ⟨s, hs⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
    exact ⟨s, fun _ => ⟨Q, hQ, hQP, hs⟩⟩
  · exact ⟨1, fun h => (hp h).elim⟩

end RelativeSymbols

open NumberField Ideal RelativeSymbols
open scoped Pointwise

set_option maxHeartbeats 500000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro K L _ _ _ _ _ _ χ
  classical
  obtain ⟨M, hM, good⟩ := inertia_bound K L
  choose a ha using choose_lift K L
  refine ⟨M, a, hM, ?_, ?_⟩
  · intro P hp
    obtain ⟨Q, hQ, hQP, hs⟩ := ha P hp
    refine ⟨Q, hQ, hQP, ?_⟩
    intro x
    have hx := hs x
    change a P • x - x ^ absNorm (Q.under (𝓞 K)) ∈ Q at hx
    rwa [← hQP.over] at hx
  · intro p hp hpm Q hQ hQp J h hh
    have hp0 : Ideal.span {(p : ℤ)} ≠ ⊥ :=
      mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hp.ne_zero)
    haveI : J.LiesOver (Ideal.span {(p : ℤ)}) := Ideal.LiesOver.tower_bot Q J _
    haveI : J.IsPrime := inferInstanceAs ((Q.under (𝓞 K)).IsPrime)
    have hJ : Prime J :=
      Ideal.prime_of_isPrime (Ideal.ne_bot_of_liesOver_of_ne_bot hp0 J) inferInstance
    obtain ⟨R, hR, hRJ, hs⟩ := ha J hJ
    haveI : R.IsPrime := hR.isPrime
    obtain ⟨τ, hτ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq
      (𝓞 K) (𝓞 L) Gal(L/K) R Q hRJ.over.symm
    have ht := hs.conj τ
    rw [← hτ] at ht
    have hh' : IsArithFrobAt (𝓞 K) h Q := hh
    have he := ht.mul_inv_mem_inertia hh'
    rw [good p hpm Q, Subgroup.mem_bot, mul_inv_eq_one] at he
    rw [← he, map_mul, map_mul, mul_comm (χ τ) (χ (a J)), mul_assoc,
      ← map_mul, mul_inv_cancel, map_one, mul_one]
