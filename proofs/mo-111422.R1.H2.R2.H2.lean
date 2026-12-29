import OMAReductions.R_mo_111422_R1_H2_R2
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization

-- Step mo-111422.R1.H2.R2.H2
-- Credit: @Zac0dev

/-
# Degree-p irreducible factors of binary cyclotomic polynomials

For a prime `p` and an odd integer `d > 1`, every irreducible factor of `Polynomial.cyclotomic d (ZMod 2)`
has degree equal to the multiplicative order of `2` modulo `d`, and the number of distinct monic
irreducible factors is `d.totient / orderOf (ZMod.unitOfCoprime 2 hc)`. Since `orderOf 2 = p` iff
`d ∣ 2 ^ p - 1` (by `order_two_iff`) and `orderOf 2 ∣ d.totient` (by Lagrange's theorem on `(ZMod d)ˣ`),
`p * B p d = if d ∣ 2 ^ p - 1 then d.totient else 0`.
-/

namespace OMA.Proof_mo_111422_R1_H2_R2_H2

open Finset UniqueFactorizationMonoid

theorem main : OMA.R_mo_111422_R1_H2_R2.H2 := by
  intro p d hp hd hodd
  dsimp only
  have hc : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr hodd
  have hK : Fintype.card (ZMod 2) = 2 ^ 1 := by decide
  have : NeZero d := ⟨by omega⟩
  have hu : ZMod.unitOfCoprime (2 ^ 1) (hc.pow_left 1) = ZMod.unitOfCoprime 2 hc := by
    ext
    simp
  have hdeg : ∀ g ∈ normalizedFactors (Polynomial.cyclotomic d (ZMod 2)),
      g.natDegree = orderOf (ZMod.unitOfCoprime 2 hc) := by
    intro g hg
    simpa only [hu] using Polynomial.natDegree_of_mem_normalizedFactors_cyclotomic hK hc hg
  have hcard : (normalizedFactors (Polynomial.cyclotomic d (ZMod 2))).toFinset.card =
      d.totient / orderOf (ZMod.unitOfCoprime 2 hc) := by
    simpa only [hu] using
      Polynomial.normalizedFactors_cyclotomic_card (K := ZMod 2) (p := 2) (f := 1) (n := d) hK hc
  have hdvd_tot : orderOf (ZMod.unitOfCoprime 2 hc) ∣ d.totient := by
    simpa only [ZMod.card_units_eq_totient] using orderOf_dvd_card (x := ZMod.unitOfCoprime 2 hc)
  by_cases hdiv : d ∣ 2 ^ p - 1
  · rw [if_pos hdiv]
    have hord : orderOf (ZMod.unitOfCoprime 2 hc) = p :=
      (OMA.R_mo_111422_R1_H2_R2.order_two_iff hp hd hc).mpr hdiv
    have hfilt : ((normalizedFactors (Polynomial.cyclotomic d (ZMod 2))).toFinset.filter
        (fun g => g.natDegree = p)) =
        (normalizedFactors (Polynomial.cyclotomic d (ZMod 2))).toFinset := by
      refine Finset.filter_true_of_mem fun g hg => ?_
      rw [hdeg g (Multiset.mem_toFinset.mp hg), hord]
    rw [hfilt, hcard, hord]
    exact Nat.mul_div_cancel' (hord ▸ hdvd_tot)
  · rw [if_neg hdiv]
    have hord : orderOf (ZMod.unitOfCoprime 2 hc) ≠ p :=
      mt (OMA.R_mo_111422_R1_H2_R2.order_two_iff hp hd hc).mp hdiv
    have hfilt : ((normalizedFactors (Polynomial.cyclotomic d (ZMod 2))).toFinset.filter
        (fun g => g.natDegree = p)) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun g hg => ?_
      rw [hdeg g (Multiset.mem_toFinset.mp hg)]
      exact hord
    rw [hfilt, Finset.card_empty, mul_zero]

end OMA.Proof_mo_111422_R1_H2_R2_H2

theorem OMA.solution : OMA.R_mo_111422_R1_H2_R2.H2 :=
  OMA.Proof_mo_111422_R1_H2_R2_H2.main
