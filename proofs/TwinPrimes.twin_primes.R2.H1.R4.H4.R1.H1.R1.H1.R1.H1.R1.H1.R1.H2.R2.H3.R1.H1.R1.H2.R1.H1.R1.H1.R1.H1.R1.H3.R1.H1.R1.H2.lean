import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib
/-!
Power bounds for the auxiliary divisor costs.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/

/- Derived from the exact old #233 divisor and growth proof, with no ancestor aliases. -/
namespace CoveredDivisorSupportA3
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Finset

/-- The ordered `k`-fold divisor function, with the usual value zero at zero. -/
def fouvryTau (k : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k

@[simp] theorem fouvryTau_zero (k : ℕ) : fouvryTau k 0 = 0 :=
  ArithmeticFunction.map_zero

theorem fouvryTau_multiplicative (k : ℕ) : (fouvryTau k).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.pow

@[simp] theorem fouvryTau_one (k : ℕ) : fouvryTau k 1 = 1 :=
  (fouvryTau_multiplicative k).map_one

theorem fouvryTau_order_one {n : ℕ} (hn : n ≠ 0) : fouvryTau 1 n = 1 := by
  simp [fouvryTau, ArithmeticFunction.zeta_apply, hn]

theorem fouvryTau_succ (k n : ℕ) :
    fouvryTau (k + 1) n = ∑ d ∈ n.divisors, fouvryTau k d := by
  exact ArithmeticFunction.coe_mul_zeta_apply (f := fouvryTau k)

theorem fouvryTau_two (n : ℕ) : fouvryTau 2 n = n.divisors.card := by
  rw [show 2 = 1 + 1 from rfl, fouvryTau_succ]
  trans ∑ _d ∈ n.divisors, 1
  · exact sum_congr rfl (fun d hd => fouvryTau_order_one (Nat.pos_of_mem_divisors hd).ne')
  · simp

theorem fouvryTau_prime_pow {p : ℕ} (hp : p.Prime) (k a : ℕ) :
    fouvryTau k (p ^ a) = k.multichoose a := by
  induction k generalizing a with
  | zero =>
    cases a with
    | zero => simp
    | succ a =>
      simp [fouvryTau, hp.ne_one]
  | succ k ih =>
    rw [fouvryTau_succ, Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    rw [Nat.sum_range_multichoose, Nat.multichoose_eq]
    rw [show k + 1 + a - 1 = a + k by omega]
    exact Nat.choose_symm_of_eq_add (by omega)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Filter Finset Real MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology BigOperators

private theorem valuation_succ_le_two_pow (e : ℕ) : e+1 ≤ (2 : ℕ)^e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [pow_succ]
    omega

private theorem divisor_small_prime_factor {δ : ℝ} (hδ : 0 < δ)
    {L : ℕ} (hL : 0 < L) (hLinv : δ⁻¹ ≤ (L : ℝ))
    {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (e : ℝ)+1 ≤ (L : ℝ)*((p^e : ℕ) : ℝ)^δ := by
  have hL₀ : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have he : ((e/L : ℕ) : ℝ) ≤ δ*(e : ℝ) := by
    have hq : δ⁻¹*((e/L : ℕ) : ℝ) ≤ (e : ℝ) := calc
      _ ≤ (L : ℝ)*((e/L : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hLinv (Nat.cast_nonneg _)
      _ ≤ _ := by exact_mod_cast
        (show L*(e/L) ≤ e by rw [Nat.mul_comm]; exact Nat.div_mul_le_self e L)
    calc
      _ = δ*(δ⁻¹*((e/L : ℕ) : ℝ)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hq hδ.le
  have hh : e+1 ≤ L*(e/L+1) := Nat.succ_le_iff.mpr (Nat.lt_mul_div_succ e hL)
  have h2 : ((e/L : ℕ) : ℝ)+1 ≤ (2 : ℝ)^(e/L) := by
    exact_mod_cast valuation_succ_le_two_pow (e/L)
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  calc
    _ ≤ (L : ℝ)*(((e/L : ℕ) : ℝ)+1) := by exact_mod_cast hh
    _ ≤ (L : ℝ)*(2 : ℝ)^(e/L) := mul_le_mul_of_nonneg_left h2 hL₀
    _ = (L : ℝ)*(2 : ℝ)^((e/L : ℕ) : ℝ) := by rw [Real.rpow_natCast]
    _ ≤ (L : ℝ)*(2 : ℝ)^((e : ℝ)*δ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simpa only [mul_comm δ] using he)) hL₀
    _ ≤ (L : ℝ)*(p : ℝ)^((e : ℝ)*δ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by norm_num) hp' (mul_nonneg (Nat.cast_nonneg _) hδ.le)) hL₀
    _ = _ := by rw [Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast, Nat.cast_pow]

private theorem divisor_large_prime_factor {δ : ℝ} {p : ℕ}
    (hp : (2 : ℝ) ≤ (p : ℝ)^δ) (e : ℕ) :
    (e : ℝ)+1 ≤ ((p^e : ℕ) : ℝ)^δ := by
  calc
    _ ≤ (2 : ℝ)^e := by exact_mod_cast valuation_succ_le_two_pow e
    _ ≤ ((p : ℝ)^δ)^e := pow_le_pow_left₀ (by norm_num) hp e
    _ = _ := by rw [Real.rpow_pow_comm (Nat.cast_nonneg p), Nat.cast_pow]

private theorem divisor_prod_rpow_natCast (S : Finset ℕ) (f : ℕ → ℕ) (δ : ℝ) :
    (∏ p ∈ S, (f p : ℝ)^δ) = ((∏ p ∈ S, f p : ℕ) : ℝ)^δ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp, prod_insert hp, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]

/-- The ordinary divisor count has an arbitrarily small positive-power
envelope. Only primes below the fixed cutoff contribute a constant. -/
theorem fouvryTau_two_subpower {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (fouvryTau 2 n : ℝ) ≤ C*(n : ℝ)^δ := by
  classical
  let L : ℕ := ⌈δ⁻¹⌉₊
  let T : ℕ := ⌈(2 : ℝ)^δ⁻¹⌉₊
  have hLinv : δ⁻¹ ≤ (L : ℝ) := Nat.le_ceil _
  have hL : 0 < L := Nat.cast_pos.mp ((inv_pos.mpr hδ).trans_le hLinv)
  have hL₁ : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L from hL)
  have hT : (2 : ℝ) ≤ (T : ℝ)^δ := by
    have hceil : (2 : ℝ)^δ⁻¹ ≤ (T : ℝ) := Nat.le_ceil _
    calc
      (2 : ℝ) = ((2 : ℝ)^δ⁻¹)^δ := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          inv_mul_cancel₀ hδ.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hceil hδ.le
  refine ⟨(L : ℝ)^T, pow_pos (Nat.cast_pos.mpr hL) _, ?_⟩
  intro n hn
  let e (p : ℕ) := n.factorization p
  let w (p : ℕ) : ℝ := if p < T then (L : ℝ) else 1
  have hTau : (fouvryTau 2 n : ℝ) = ∏ p ∈ n.primeFactors, ((e p : ℝ)+1) := by
    rw [(fouvryTau_multiplicative 2).multiplicative_factorization _ hn.ne']
    simp only [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
    refine prod_congr rfl ?_
    intro p hp
    rw [fouvryTau_prime_pow (Nat.prime_of_mem_primeFactors hp), Nat.multichoose_eq]
    rw [show 2+n.factorization p-1 = n.factorization p+1 by omega,
      Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one]
  have hsmallCard : (n.primeFactors.filter fun p => p < T).card ≤ T := by
    have hsub : (n.primeFactors.filter fun p => p < T) ⊆ range T :=
      fun p hp => mem_range.mpr (mem_filter.mp hp).2
    simpa only [card_range] using card_le_card hsub
  have hsmall : (∏ p ∈ n.primeFactors, w p) ≤ (L : ℝ)^T := by
    dsimp only [w]
    rw [← prod_filter, prod_const]
    exact pow_le_pow_right₀ hL₁ hsmallCard
  have hpoint (p : ℕ) (hp : p ∈ n.primeFactors) :
      (e p : ℝ)+1 ≤ w p*((p^e p : ℕ) : ℝ)^δ := by
    by_cases hpT : p < T
    · simp only [w, if_pos hpT]
      exact divisor_small_prime_factor hδ hL hLinv (Nat.prime_of_mem_primeFactors hp).two_le _
    · simp only [w, if_neg hpT, one_mul]
      have hTp : (T : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_of_not_gt hpT : T ≤ p)
      exact divisor_large_prime_factor
        (hT.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hTp hδ.le)) _
  have hprod : (∏ p ∈ n.primeFactors, p^e p) = n := by
    simpa only [e, Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne'
  calc
    _ = ∏ p ∈ n.primeFactors, ((e p : ℝ)+1) := hTau
    _ ≤ ∏ p ∈ n.primeFactors, w p*((p^e p : ℕ) : ℝ)^δ :=
      prod_le_prod (fun _ _ => by positivity) hpoint
    _ = (∏ p ∈ n.primeFactors, w p)*(∏ p ∈ n.primeFactors, ((p^e p : ℕ) : ℝ)^δ) := by
      rw [prod_mul_distrib]
    _ ≤ (L : ℝ)^T*(∏ p ∈ n.primeFactors, ((p^e p : ℕ) : ℝ)^δ) :=
      mul_le_mul_of_nonneg_right hsmall (prod_nonneg fun _ _ => by positivity)
    _ = _ := by rw [divisor_prod_rpow_natCast n.primeFactors (fun p => p^e p) δ, hprod]


/-- The actual divisor-card cap for the covered Fourier reduction; no spectral assumptions. -/
theorem multiplicityA3 :
  ∀ κ : ℝ, 0 < κ → ∃ B : ℝ, 0 < B ∧ ∀ x v r : ℝ, 1 < x → v+r ≤ 1 →
  ∃ m : ℕ, (m:ℝ) ≤ B*x^(κ/100) ∧ (∀ c ∈ Icc 1 ⌊2*x^v*x^r⌋₊, c.divisors.card ≤ m) := by
  intro κ hκ
  let δ : ℝ := κ/100
  have hδ : 0<δ := by unfold δ; positivity
  obtain ⟨C,hC,hCount⟩ := fouvryTau_two_subpower hδ
  let K : ℝ := C*(2:ℝ)^δ
  have hK : 0<K := by unfold K; positivity
  refine ⟨K+1,by positivity,?_⟩
  intro x v r hx hvr
  have hx₀ := zero_lt_one.trans hx
  let m : ℕ := ⌈K*x^δ⌉₊
  refine ⟨m,?_,?_⟩
  · have hm := Nat.ceil_lt_add_one (show 0≤K*x^δ by positivity)
    have hunit : 1≤x^δ := Real.one_le_rpow hx.le hδ.le
    change (m:ℝ) ≤ (K+1)*x^δ
    calc
      _ ≤ K*x^δ+1 := hm.le
      _ ≤ _ := by rw [add_mul,one_mul]; gcongr
  · intro c hc
    have hc' := Finset.mem_Icc.mp hc
    have hcx : (c:ℝ)≤2*x := calc
      _ ≤ ((⌊2*x^v*x^r⌋₊:ℕ):ℝ) := Nat.cast_le.mpr hc'.2
      _ ≤ 2*x^v*x^r := Nat.floor_le (by positivity)
      _ = 2*x^(v+r) := by rw [Real.rpow_add hx₀]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx.le hvr) (by norm_num)
    have hcPow := Real.rpow_le_rpow (Nat.cast_nonneg c) hcx hδ.le
    have h := hCount c hc'.1
    rw [fouvryTau_two] at h
    have hReal : (c.divisors.card:ℝ) ≤ K*x^δ := calc
      _ ≤ C*(c:ℝ)^δ := h
      _ ≤ C*(2*x)^δ := mul_le_mul_of_nonneg_left hcPow hC.le
      _ = _ := by rw [Real.mul_rpow (by norm_num) hx₀.le]; unfold K; ring
    exact_mod_cast hReal.trans (Nat.le_ceil (K*x^δ))

end
end CoveredDivisorSupportA3


/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

/-!
Sum the truncated Fourier estimate and the divisor costs.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/

noncomputable section
namespace TailBalancedBadLibrary
open Filter Finset Real
open scoped Classical Topology BigOperators FourierTransform ComplexConjugate
open scoped ContDiff

namespace TailBalancedBadFourier
private class Inputs : Prop where
  offDiagonal :
    let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
    ∃ L≥0,∀ᶠ x:ℝ in atTop,∀ C D c d r ℓ:ℝ,1≤C→1≤D→
    (c∈Set.Icc 0 2)→(d∈Set.Icc 0 2)→(r∈Set.Icc 0 2)→(ℓ∈Set.Icc 0 2)→
    C≤x^c→D≤x^d→∀ R N:ℕ,0<R→0<N→(R:ℝ)≤x^r→(N:ℝ)≤x^ℓ→
    ∀ (T:Finset (ℤ×ℕ))(a:ℤ×ℕ→ℂ),
    (∀ p∈T,p.1≠0∧p.1.natAbs≤N∧0<p.2∧p.2≤R)→
    let J:=⌈x^4⌉₊;
    let K:=⌈8388608*((J:ℝ)+N)^2*C*R⌉₊;
    let F(i j z:ℕ)(y:ℤ):ℂ:=(
    if hi:i=0 then 0 else (letI : NeZero i := ⟨hi⟩;
    if i.Coprime z then (if IsUnit ((j:ℤ):ZMod i) then
    ZMod.stdAddChar (((y*i.gcdB z:ℤ):ZMod i)*(((j:ℤ):ZMod i)⁻¹)) else 0)
    else 0));
    let ν:=max (max ((c+max r ℓ+max c (d+r))/2)
    ((2*c+d+(max r ℓ+r)/2+max 0 (d+r-c)/6)/2)) (max (d+(r+ℓ)/2) ((3*c+5*ℓ)/4));
    ‖∑ p∈T,a p*(∑ i∈Icc 1 K,∑ j∈Icc 0 ⌈3*D⌉₊,
    ((b ((i:ℝ)/C)*(b ((j:ℝ)/D):ℝ):ℝ):ℂ)*F i j p.2 p.1)‖≤
    L*x^(ν+1/5000)*sqrt (∑ p∈T,‖a p‖^2)
  divisors :
    ∀ κ : ℝ, 0 < κ → ∃ B : ℝ, 0 < B ∧ ∀ x v r : ℝ, 1 < x → v+r ≤ 1 →
     ∃ m : ℕ, (m:ℝ) ≤ B*x^(κ/100) ∧ (∀ c ∈ Icc 1 ⌊2*x^v*x^r⌋₊, c.divisors.card ≤ m)
end TailBalancedBadFourier
namespace BombieriVinogradov.LargeSieve
end BombieriVinogradov.LargeSieve
namespace H1.ShortC2
end H1.ShortC2
namespace H1Head.BFI
end H1Head.BFI
namespace H1Head.Pascadi
end H1Head.Pascadi
namespace H1LowTail
end H1LowTail
namespace H1ShellCounts
end H1ShellCounts
namespace H1Spectrum
end H1Spectrum
namespace H1Tail.Flow.PrimeBox
end H1Tail.Flow.PrimeBox
namespace H1Tail.TypeIII
end H1Tail.TypeIII
namespace H1Transfer
end H1Transfer
namespace H1WuSharp
end H1WuSharp
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
end MathlibNt.SieveTheory.LiLiuPrereqWF
namespace TwinH2
end TwinH2
namespace TwinH2.BFISection8
end TwinH2.BFISection8
namespace TwinH2.CommonModulusLS
end TwinH2.CommonModulusLS
namespace TwinH2.Dispersion
end TwinH2.Dispersion
namespace TwinH2.Iwaniec
end TwinH2.Iwaniec
namespace TwinH2.Linnik
end TwinH2.Linnik
namespace TwinH2.MaynardW4
end TwinH2.MaynardW4
namespace TwinH2.PrimeConditions
end TwinH2.PrimeConditions
namespace TwinH2.ReciprocalWeil
end TwinH2.ReciprocalWeil
/-!
Bound the finite Fourier sum  on the specified support.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCompletion -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {q : ℕ} [NeZero q]
private def reciprocalPhase (q : ℕ) [NeZero q] (d : ℤ) (u : ZMod q) : ℂ :=
  if IsUnit u then ZMod.stdAddChar ((d : ZMod q) * u⁻¹) else 0
private def completeKloosterman (q : ℕ) [NeZero q] (m : ZMod q) (d : ℤ) : ℂ :=
  ∑ u : ZMod q, ZMod.stdAddChar (m * u) * reciprocalPhase q d u
private def incompleteReciprocal (q : ℕ) [NeZero q] (d A : ℤ) (L : ℕ) : ℂ :=
  ∑ j ∈ range L, reciprocalPhase q d ((A : ZMod q) + (j : ZMod q))
private def intervalFourier (q : ℕ) [NeZero q] (A : ℤ) (L : ℕ) (m : ZMod q) : ℂ :=
  ∑ j ∈ range L, ZMod.stdAddChar (m * ((A : ZMod q) + (j : ZMod q)))
theorem completeKloosterman_eq (m : ZMod q) (d : ℤ) :
    completeKloosterman q m d =
      ∑ u : ZMod q, if IsUnit u then
        ZMod.stdAddChar (m * u + (d : ZMod q) * u⁻¹) else 0 := by
  classical
  simp only [completeKloosterman, reciprocalPhase, AddChar.map_add_eq_mul]
  apply sum_congr rfl
  intro u _
  split_ifs <;> simp
theorem dft_reciprocalPhase (d : ℤ) (m : ZMod q) :
    ZMod.dft (reciprocalPhase q d) m = completeKloosterman q (-m) d := by
  simp only [ZMod.dft_apply, completeKloosterman, smul_eq_mul, neg_mul]
  congr 1 with u
  rw [mul_comm u m]
theorem reciprocalPhase_fourier (d : ℤ) (u : ZMod q) :
    reciprocalPhase q d u = (q : ℂ)⁻¹ *
      ∑ m : ZMod q, ZMod.stdAddChar (m * u) * completeKloosterman q (-m) d := by
  have h := congrFun (ZMod.dft.symm_apply_apply (reciprocalPhase q d)) u
  simpa only [ZMod.invDFT_apply, smul_eq_mul, dft_reciprocalPhase] using h.symm
theorem incompleteReciprocal_completion (d A : ℤ) (L : ℕ) :
    incompleteReciprocal q d A L = (q : ℂ)⁻¹ *
      ∑ m : ZMod q, intervalFourier q A L m * completeKloosterman q (-m) d := by
  unfold incompleteReciprocal
  simp_rw [reciprocalPhase_fourier]
  rw [← mul_sum, sum_comm]
  simp_rw [← sum_mul]
  rfl
theorem stdAddChar_norm (u : ZMod q) : ‖ZMod.stdAddChar u‖ = 1 := by
  exact Circle.norm_coe (ZMod.toCircle u)
theorem intervalFourier_norm_le_length (A : ℤ) (L : ℕ) (m : ZMod q) :
    ‖intervalFourier q A L m‖ ≤ L := by
  unfold intervalFourier
  simpa only [stdAddChar_norm, sum_const, card_range, nsmul_eq_mul, mul_one] using
    norm_sum_le (range L) (fun j ↦ ZMod.stdAddChar
      (m * ((A : ZMod q) + (j : ZMod q))))
theorem intervalFourier_eq_geom (A : ℤ) (L : ℕ) (m : ZMod q) :
    intervalFourier q A L m =
      ZMod.stdAddChar (m * (A : ZMod q)) *
        ∑ j ∈ range L, (ZMod.stdAddChar m) ^ j := by
  simp only [intervalFourier, mul_add, AddChar.map_add_eq_mul, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_comm m (j : ZMod q), ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
theorem intervalFourier_norm_mul (A : ℤ) (L : ℕ) (m : ZMod q) :
    ‖intervalFourier q A L m‖ * ‖ZMod.stdAddChar m - 1‖ ≤ 2 := by
  rw [intervalFourier_eq_geom, norm_mul, stdAddChar_norm, one_mul, ← norm_mul,
    geom_sum_mul]
  calc
    ‖ZMod.stdAddChar m ^ L - 1‖ ≤ ‖ZMod.stdAddChar m ^ L‖ + ‖(1 : ℂ)‖ :=
      norm_sub_le _ _
    _ = 2 := by rw [norm_pow, stdAddChar_norm]; norm_num
theorem incompleteReciprocal_norm_le_completion (d A : ℤ) (L : ℕ) (B : ℝ)
    (hB : ∀ m : ZMod q, ‖completeKloosterman q m d‖ ≤ B) :
    ‖incompleteReciprocal q d A L‖ ≤
      (q : ℝ)⁻¹ * (∑ m : ZMod q, ‖intervalFourier q A L m‖) * B := by
  rw [incompleteReciprocal_completion, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (q : ℝ)⁻¹ * ‖∑ m : ZMod q,
        intervalFourier q A L m * completeKloosterman q (-m) d‖
      ≤ (q : ℝ)⁻¹ * ∑ m : ZMod q,
        ‖intervalFourier q A L m‖ * B := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine (norm_sum_le _ _).trans (sum_le_sum fun m _ ↦ ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hB (-m)) (norm_nonneg _)
    _ = _ := by rw [← sum_mul]; ring
private theorem sin_pi_mul_lower {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    2 * min t (1 - t) ≤ Real.sin (Real.pi * t) := by
  have half (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
      2 * s ≤ Real.sin (Real.pi * s) := by
    have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hs0)
      (show Real.pi * s ≤ Real.pi / 2 by nlinarith [Real.pi_pos])
    convert h using 1
    field_simp
  by_cases ht : t ≤ 1 / 2
  · rw [min_eq_left (by linarith)]
    exact half t h0 ht
  · rw [min_eq_right (by linarith)]
    have h := half (1 - t) (by linarith) (by linarith)
    simpa only [mul_sub, mul_one, Real.sin_pi_sub] using h
theorem stdAddChar_sub_one_lower (k : ℕ) (hk : k ≤ q) :
    4 * min (k : ℝ) ((q : ℝ) - k) ≤
      (q : ℝ) * ‖ZMod.stdAddChar (k : ZMod q) - 1‖ := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hkR : (k : ℝ) ≤ q := by exact_mod_cast hk
  have ht0 : 0 ≤ (k : ℝ) / q := by positivity
  have ht1 : (k : ℝ) / q ≤ 1 := (div_le_one hq).2 hkR
  have hs := sin_pi_mul_lower ht0 ht1
  have hs0 : 0 ≤ Real.sin (Real.pi * ((k : ℝ) / q)) :=
    (mul_nonneg (by norm_num) (le_min ht0 (by linarith))).trans hs
  have he : ZMod.stdAddChar (k : ZMod q) =
      Complex.exp (Complex.I * ((2 * Real.pi * ((k : ℝ) / q) : ℝ) : ℂ)) := by
    rw [← Int.cast_natCast k, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2 * Real.pi * ((k : ℝ) / q) / 2 =
    Real.pi * ((k : ℝ) / q) by ring]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) hs0)]
  have hmin : min ((k : ℝ) / q) (1 - (k : ℝ) / q) =
      min (k : ℝ) ((q : ℝ) - k) / q := by
    rw [← min_div_div_right hq.le, sub_div, div_self hq.ne']
  rw [hmin] at hs
  have hh := mul_le_mul_of_nonneg_left hs hq.le
  field_simp at hh
  rw [show Real.pi * ((k : ℝ) / q) = (k : ℝ) * Real.pi / q by ring]
  nlinarith
theorem intervalFourier_norm_le_reciprocals (A : ℤ) (L k : ℕ)
    (hk0 : 0 < k) (hkq : k < q) :
    ‖intervalFourier q A L (k : ZMod q)‖ ≤
      (q : ℝ) * ((k : ℝ)⁻¹ + ((q - k : ℕ) : ℝ)⁻¹) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hk : (0 : ℝ) < k := by exact_mod_cast hk0
  have hqk : (0 : ℝ) < (q : ℝ) - k := sub_pos.mpr (by exact_mod_cast hkq)
  have hlow := stdAddChar_sub_one_lower k hkq.le
  have hu := intervalFourier_norm_mul A L (k : ZMod q)
  have hm := mul_le_mul_of_nonneg_left hlow
    (norm_nonneg (intervalFourier q A L (k : ZMod q)))
  have huq := mul_le_mul_of_nonneg_left hu hq.le
  rw [Nat.cast_sub hkq.le]
  by_cases hhalf : (k : ℝ) ≤ (q : ℝ) - k
  · rw [min_eq_left hhalf] at hm
    have hb : ‖intervalFourier q A L (k : ZMod q)‖ ≤ (q : ℝ) / k := by
      apply (le_div_iff₀ hk).2
      nlinarith
    exact hb.trans (by
      rw [div_eq_mul_inv, mul_add]
      exact le_add_of_nonneg_right (by positivity))
  · rw [min_eq_right (le_of_not_ge hhalf)] at hm
    have hb : ‖intervalFourier q A L (k : ZMod q)‖ ≤ (q : ℝ) / ((q : ℝ) - k) := by
      apply (le_div_iff₀ hqk).2
      nlinarith
    exact hb.trans (by
      rw [div_eq_mul_inv, mul_add]
      exact le_add_of_nonneg_left (by positivity))
private theorem sum_zmod_eq_range (f : ZMod q → ℝ) :
    ∑ u : ZMod q, f u = ∑ k ∈ range q, f (k : ZMod q) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun i _ => congrArg f (ZMod.natCast_zmod_val i).symm)
theorem intervalFourier_lone (A : ℤ) (L : ℕ) (hL : L ≤ q) :
    ∑ m : ZMod q, ‖intervalFourier q A L m‖ ≤
      (q : ℝ) * (3 + 2 * Real.log q) := by
  have hq : 0 < q := NeZero.pos q
  rw [sum_zmod_eq_range, sum_range_eq_add_Ico _ hq]
  have hs : ∑ k ∈ Ico 1 q, ‖intervalFourier q A L (k : ZMod q)‖ ≤
      (q : ℝ) * (2 * (harmonic q : ℝ)) := by
    calc
      _ ≤ ∑ k ∈ Ico 1 q,
          (q : ℝ) * ((k : ℝ)⁻¹ + ((q - k : ℕ) : ℝ)⁻¹) :=
        sum_le_sum fun k hk ↦ intervalFourier_norm_le_reciprocals A L k
          (mem_Ico.mp hk).1 (mem_Ico.mp hk).2
      _ = (q : ℝ) * (2 * ∑ k ∈ Ico 1 q, (k : ℝ)⁻¹) := by
        rw [← mul_sum, sum_add_distrib,
          sum_Ico_reflect (fun n : ℕ ↦ (n : ℝ)⁻¹) 1 (m := q) (n := q) (by omega)]
        simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel_right]
        ring
      _ ≤ _ := by
        gcongr
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]
        simp only [Rat.cast_inv, Rat.cast_natCast]
        exact sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ mem_Icc.mpr ⟨(mem_Ico.mp hk).1, (mem_Ico.mp hk).2.le⟩)
          (fun _ _ _ ↦ by positivity)
  have hzero : ‖intervalFourier q A L (0 : ZMod q)‖ ≤ (q : ℝ) :=
    (intervalFourier_norm_le_length A L 0).trans (by exact_mod_cast hL)
  have hh := harmonic_le_one_add_log q
  have hp := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ q by positivity)
  simp only [Nat.cast_zero]
  nlinarith
theorem incompleteReciprocal_norm_le_log (d A : ℤ) (L : ℕ) (hL : L ≤ q)
    (B : ℝ) (hB : ∀ m : ZMod q, ‖completeKloosterman q m d‖ ≤ B) :
    ‖incompleteReciprocal q d A L‖ ≤ (3 + 2 * Real.log q) * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  refine (incompleteReciprocal_norm_le_completion d A L B hB).trans ?_
  calc
    _ ≤ (q : ℝ)⁻¹ * ((q : ℝ) * (3 + 2 * Real.log q)) * B := by
      gcongr
      exact intervalFourier_lone A L hL
    _ = _ := by field_simp
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- Local original fixed-order divisor means; no sibling aliases. -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Finset

/-- The ordered `k`-fold divisor function, with the usual value zero at zero. -/
def fouvryTau (k : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k

@[simp] theorem fouvryTau_zero (k : ℕ) : fouvryTau k 0 = 0 :=
  ArithmeticFunction.map_zero

theorem fouvryTau_multiplicative (k : ℕ) : (fouvryTau k).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.pow

@[simp] theorem fouvryTau_one (k : ℕ) : fouvryTau k 1 = 1 :=
  (fouvryTau_multiplicative k).map_one

theorem fouvryTau_order_one {n : ℕ} (hn : n ≠ 0) : fouvryTau 1 n = 1 := by
  simp [fouvryTau, ArithmeticFunction.zeta_apply, hn]

theorem fouvryTau_succ (k n : ℕ) :
    fouvryTau (k + 1) n = ∑ d ∈ n.divisors, fouvryTau k d := by
  exact ArithmeticFunction.coe_mul_zeta_apply (f := fouvryTau k)

theorem fouvryTau_two (n : ℕ) : fouvryTau 2 n = n.divisors.card := by
  rw [show 2 = 1 + 1 from rfl, fouvryTau_succ]
  trans ∑ _d ∈ n.divisors, 1
  · exact sum_congr rfl (fun d hd => fouvryTau_order_one (Nat.pos_of_mem_divisors hd).ne')
  · simp

theorem fouvryTau_prime_pow {p : ℕ} (hp : p.Prime) (k a : ℕ) :
    fouvryTau k (p ^ a) = k.multichoose a := by
  induction k generalizing a with
  | zero =>
    cases a with
    | zero => simp
    | succ a =>
      simp [fouvryTau, hp.ne_one]
  | succ k ih =>
    rw [fouvryTau_succ, Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    rw [Nat.sum_range_multichoose, Nat.multichoose_eq]
    rw [show k + 1 + a - 1 = a + k by omega]
    exact Nat.choose_symm_of_eq_add (by omega)

private theorem multichoose_step (k a : ℕ) :
    k.multichoose (a + 1) * (a + 1) = k.multichoose a * (k + a) := by
  cases k with
  | zero => cases a <;> simp
  | succ k =>
    simp only [Nat.multichoose_eq]
    rw [show k + 1 + (a + 1) - 1 = k + a + 1 by omega,
      show k + 1 + a - 1 = k + a by omega,
      show k + 1 + a = k + a + 1 by omega]
    exact (Nat.add_one_mul_choose_eq (k + a) a).symm.trans (Nat.mul_comm _ _)

private theorem multichoose_mul_le (k l a : ℕ) :
    k.multichoose a * l.multichoose a ≤ (k * l).multichoose a := by
  cases k with
  | zero => cases a <;> simp
  | succ k =>
    cases l with
    | zero => cases a <;> simp
    | succ l =>
    induction a with
    | zero => simp
    | succ a ih =>
      have hstep := multichoose_step (k + 1) a
      have hstep' := multichoose_step (l + 1) a
      have hstep'' := multichoose_step ((k + 1) * (l + 1)) a
      have hratio : (k + 1 + a) * (l + 1 + a) ≤
          ((k + 1) * (l + 1) + a) * (a + 1) := by
        nlinarith [Nat.zero_le (a * k * l)]
      apply le_of_mul_le_mul_right (a := (a + 1) ^ 2) _ (by positivity)
      calc
        (k + 1).multichoose (a + 1) * (l + 1).multichoose (a + 1) * (a + 1) ^ 2 =
            ((k + 1).multichoose a * (l + 1).multichoose a) *
              ((k + 1 + a) * (l + 1 + a)) := by
              calc
                _ = ((k + 1).multichoose (a + 1) * (a + 1)) *
                    ((l + 1).multichoose (a + 1) * (a + 1)) := by ring
                _ = _ := by rw [hstep, hstep']; ring
        _ ≤ ((k + 1) * (l + 1)).multichoose a *
            (((k + 1) * (l + 1) + a) * (a + 1)) := Nat.mul_le_mul ih hratio
        _ = ((k + 1) * (l + 1)).multichoose (a + 1) * (a + 1) ^ 2 := by
              rw [← mul_assoc, ← hstep'']
              ring
        _ ≤ _ := le_rfl

/-- Products of divisor coefficients are dominated with explicit multiplied
order. This holds without any squarefree restriction. -/
theorem fouvryTau_mul_le (k l n : ℕ) :
    fouvryTau k n * fouvryTau l n ≤ fouvryTau (k * l) n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  rw [(fouvryTau_multiplicative k).multiplicative_factorization _ hn,
    (fouvryTau_multiplicative l).multiplicative_factorization _ hn,
    (fouvryTau_multiplicative (k * l)).multiplicative_factorization _ hn]
  simp only [Finsupp.prod, Nat.support_factorization]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro p hp
  simp only [fouvryTau_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  exact multichoose_mul_le _ _ _

/-- The sharp fixed-order square majorant holds for every integer, not merely
for squarefree integers. -/
theorem fouvryTau_sq_le (k n : ℕ) : fouvryTau k n ^ 2 ≤ fouvryTau (k ^ 2) n := by
  simpa only [pow_two] using fouvryTau_mul_le k k n

/-- All integral moments have an explicit divisor-function majorant. The
nonzero hypothesis is needed only for the zeroth moment. -/
theorem fouvryTau_pow_le (k r : ℕ) {n : ℕ} (hn : n ≠ 0) :
    fouvryTau k n ^ r ≤ fouvryTau (k ^ r) n := by
  induction r with
  | zero => simp [fouvryTau_order_one hn]
  | succ r ih =>
    calc
      _ = fouvryTau k n ^ r * fouvryTau k n := pow_succ _ _
      _ ≤ fouvryTau (k ^ r) n * fouvryTau k n := Nat.mul_le_mul_right _ ih
      _ ≤ fouvryTau (k ^ r * k) n := fouvryTau_mul_le _ _ _
      _ = _ := by rw [pow_succ]

/-- A divisor-sum consequence of `∑ d ∣ n, φ(d) = n`. -/
theorem le_totient_mul_fouvryTau_two (n : ℕ) :
    n ≤ n.totient * fouvryTau 2 n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  calc
    n = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
    _ ≤ ∑ _d ∈ n.divisors, n.totient := by
      apply sum_le_sum
      intro d hd
      exact Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = n.totient * fouvryTau 2 n := by simp [fouvryTau_two, Nat.mul_comm]

/-- Replace a totient denominator by an ordinary reciprocal while doubling
the fixed divisor order. -/
theorem fouvryTau_div_totient_le (k n : ℕ) :
    (fouvryTau k n : ℝ) / n.totient ≤ (fouvryTau (2 * k) n : ℝ) / n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hφpos : (0 : ℝ) < n.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hbound : (n : ℝ) ≤ (n.totient : ℝ) * fouvryTau 2 n := by
    exact_mod_cast le_totient_mul_fouvryTau_two n
  have hprod : (fouvryTau 2 n : ℝ) * fouvryTau k n ≤ fouvryTau (2 * k) n := by
    exact_mod_cast fouvryTau_mul_le 2 k n
  apply (div_le_div_iff₀ hφpos hnpos).mpr
  calc
    (fouvryTau k n : ℝ) * n ≤
        (fouvryTau k n : ℝ) * (n.totient * (fouvryTau 2 n : ℝ)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ((fouvryTau 2 n : ℝ) * fouvryTau k n) * n.totient := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hprod hφpos.le

private noncomputable def reciprocalSum (N : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 N, (d : ℝ)⁻¹

private theorem reciprocalSum_nonneg (N : ℕ) : 0 ≤ reciprocalSum N :=
  Finset.sum_nonneg (fun _ _ => by positivity)

private theorem reciprocalSum_mono {M N : ℕ} (h : M ≤ N) :
    reciprocalSum M ≤ reciprocalSum N :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right h)
    (fun _ _ _ => by positivity)

private theorem reciprocalSum_le_log (N : ℕ) :
    reciprocalSum N ≤ 1 + Real.log N := by
  convert harmonic_le_one_add_log N using 1
  have heq : Ioc 0 N = Icc 1 N := by ext; simp only [mem_Ioc, mem_Icc]; omega
  simp [reciprocalSum, harmonic_eq_sum_Icc, heq]

private noncomputable def reciprocalTau (k : ℕ) : ArithmeticFunction ℝ where
  toFun n := (fouvryTau k n : ℝ) / n
  map_zero' := by simp

private theorem reciprocalTau_succ (k : ℕ) :
    reciprocalTau (k + 1) = reciprocalTau k * reciprocalTau 1 := by
  ext n
  change (fouvryTau (k + 1) n : ℝ) / n = _
  rw [show fouvryTau (k + 1) = fouvryTau k * fouvryTau 1 by
    change ArithmeticFunction.zeta ^ (k + 1) =
      ArithmeticFunction.zeta ^ k * ArithmeticFunction.zeta ^ 1
    rw [pow_one, pow_succ]]
  rw [ArithmeticFunction.mul_apply, Nat.cast_sum, sum_div, ArithmeticFunction.mul_apply]
  apply sum_congr rfl
  intro d hd
  have heq : (n : ℝ) = (d.1 : ℝ) * d.2 := by
    exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hd).1.symm
  change ((fouvryTau k d.1 * fouvryTau 1 d.2 : ℕ) : ℝ) / n =
    ((fouvryTau k d.1 : ℝ) / d.1) * ((fouvryTau 1 d.2 : ℝ) / d.2)
  rw [heq, Nat.cast_mul, div_mul_div_comm]

private theorem sum_reciprocalTau_le (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, reciprocalTau k n) ≤ reciprocalSum N ^ k := by
  induction k with
  | zero =>
    simp only [reciprocalTau, fouvryTau, pow_zero, ArithmeticFunction.one_apply]
    simp [ite_div]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [reciprocalTau_succ, ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
    calc
      _ ≤ ∑ d ∈ Ioc 0 N ×ˢ Ioc 0 N, reciprocalTau k d.1 * reciprocalTau 1 d.2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun d _ _ => by
            change 0 ≤ ((fouvryTau k d.1 : ℝ) / d.1) *
              ((fouvryTau 1 d.2 : ℝ) / d.2)
            positivity)
      _ = (∑ d ∈ Ioc 0 N, reciprocalTau k d) * reciprocalSum N := by
        rw [sum_product, reciprocalSum, sum_mul_sum]
        apply sum_congr rfl
        intro d _
        apply sum_congr rfl
        intro e he
        change _ * ((fouvryTau 1 e : ℝ) / e) = _ * (e : ℝ)⁻¹
        rw [fouvryTau_order_one (mem_Ioc.mp he).1.ne', Nat.cast_one, one_div]
      _ ≤ reciprocalSum N ^ (k + 1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right ih (reciprocalSum_nonneg _)


/-- Reciprocal divisor means at a real endpoint. -/
theorem sum_fouvryTau_div_le_real (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) / n) ≤ (1 + Real.log x) ^ k := by
  have heq : reciprocalSum ⌊x⌋₊ = (harmonic ⌊x⌋₊ : ℝ) := by
    have hI : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by
      ext; simp only [mem_Ioc, mem_Icc]; omega
    simp [reciprocalSum, harmonic_eq_sum_Icc, hI]
  exact (sum_reciprocalTau_le k ⌊x⌋₊).trans
    (pow_le_pow_left₀ (reciprocalSum_nonneg _)
      (heq ▸ harmonic_floor_le_one_add_log x hx) _)

/-- A global totient-weighted divisor mean, with no order-dependent
implicit constant. -/
theorem sum_fouvryTau_div_totient_le_real (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) / n.totient) ≤
      (1 + Real.log x) ^ (2 * k) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau (2 * k) n : ℝ) / n :=
      sum_le_sum (fun n _ => fouvryTau_div_totient_le k n)
    _ ≤ _ := sum_fouvryTau_div_le_real _ hx


private theorem sum_fouvryTau_le_harmonic (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, (fouvryTau (k + 1) n : ℝ)) ≤
      N * reciprocalSum N ^ k := by
  induction k generalizing N with
  | zero =>
    simp only [zero_add, pow_zero, mul_one]
    have : ∑ n ∈ Ioc 0 N, fouvryTau 1 n = N := by
      simpa [fouvryTau] using ArithmeticFunction.sum_Ioc_zeta N
    exact_mod_cast this.le
  | succ k ih =>
    have hrec : ∑ n ∈ Ioc 0 N, fouvryTau (k + 1 + 1) n =
        ∑ d ∈ Ioc 0 N, ∑ n ∈ Ioc 0 (N / d), fouvryTau (k + 1) n := by
      change (∑ n ∈ Ioc 0 N,
        (ArithmeticFunction.zeta ^ (k + 1 + 1)) n) = _
      rw [pow_succ', ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
      apply sum_congr rfl
      intro d hd
      rw [ArithmeticFunction.zeta_apply_ne (mem_Ioc.mp hd).1.ne', one_mul]
      rfl
    rw [show (∑ n ∈ Ioc 0 N, (fouvryTau (k + 1 + 1) n : ℝ)) =
        ∑ d ∈ Ioc 0 N, ∑ n ∈ Ioc 0 (N / d), (fouvryTau (k + 1) n : ℝ) by
          exact_mod_cast hrec]
    calc
      _ ≤ ∑ d ∈ Ioc 0 N, (N / d : ℕ) * reciprocalSum (N / d) ^ k :=
        sum_le_sum (fun d _ => ih (N / d))
      _ ≤ ∑ d ∈ Ioc 0 N, ((N : ℝ) / d) * reciprocalSum N ^ k := by
        apply sum_le_sum
        intro d hd
        apply mul_le_mul
        · exact Nat.cast_div_le
        · exact pow_le_pow_left₀ (reciprocalSum_nonneg _) (reciprocalSum_mono (Nat.div_le_self _ _)) _
        · exact pow_nonneg (reciprocalSum_nonneg _) _
        · positivity
      _ = N * reciprocalSum N ^ (k + 1) := by
        simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum, reciprocalSum, pow_succ]
        ring

/-- The global mean has logarithm exponent exactly one less than the order. -/
theorem sum_fouvryTau_le (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, (fouvryTau (k + 1) n : ℝ)) ≤
      N * (1 + Real.log N) ^ k := by
  refine (sum_fouvryTau_le_harmonic k N).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (reciprocalSum_nonneg _) (reciprocalSum_le_log _) _) (by positivity)

/-- Real-endpoint form, uniform in `x`, with the order kept explicit. -/
theorem sum_fouvryTau_le_real {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ)) ≤
      x * (1 + Real.log x) ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hfloor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hlog : 1 + Real.log (⌊x⌋₊ : ℝ) ≤ 1 + Real.log x := by
    have := Real.log_le_log (by exact_mod_cast (show 0 < ⌊x⌋₊ by omega))
      (Nat.floor_le (by linarith : 0 ≤ x))
    linarith
  have hnonneg : 0 ≤ 1 + Real.log (⌊x⌋₊ : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ ⌊x⌋₊ by exact_mod_cast hfloor)
    linarith
  simpa only [Nat.succ_sub_one] using
    (sum_fouvryTau_le j ⌊x⌋₊).trans
      (mul_le_mul (Nat.floor_le (by linarith)) (pow_le_pow_left₀ hnonneg hlog j)
        (pow_nonneg hnonneg j) (by linarith : 0 ≤ x))

/-- Every fixed integral moment has a global logarithmic bound. -/
theorem sum_fouvryTau_pow_le_real {k : ℕ} (hk : 1 ≤ k) (r : ℕ)
    {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) ^ r) ≤
      x * (1 + Real.log x) ^ (k ^ r - 1) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau (k ^ r) n : ℝ) := by
      apply sum_le_sum
      intro n hn
      exact_mod_cast fouvryTau_pow_le k r (mem_Ioc.mp hn).1.ne'
    _ ≤ _ := sum_fouvryTau_le_real (Nat.one_le_pow r k hk) hx
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWeilBridge -/
section
noncomputable section
open Finset Filter
open scoped Topology
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {q : ℕ} [NeZero q]
private def reciprocalInterval (q : ℕ) [NeZero q] (d : ℤ) (X Y : ℝ) : ℂ :=
  ∑ c ∈ Ioc ⌊X⌋ ⌊Y⌋, reciprocalPhase q d (c : ZMod q)
theorem reciprocalInterval_eq_incomplete (d : ℤ) {X Y : ℝ} (hXY : X ≤ Y) :
    reciprocalInterval q d X Y =
      incompleteReciprocal q d (⌊X⌋ + 1) (⌊Y⌋ - ⌊X⌋).toNat := by
  have hfloor : ⌊X⌋ ≤ ⌊Y⌋ := Int.floor_mono hXY
  unfold reciprocalInterval incompleteReciprocal
  symm
  refine sum_bij (fun j _ ↦ ⌊X⌋ + 1 + (j : ℤ)) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_range] at hj
    simp only [mem_Ioc]
    omega
  · intro a _ b _ hab
    omega
  · intro c hc
    simp only [mem_Ioc] at hc
    refine ⟨(c - (⌊X⌋ + 1)).toNat, ?_, ?_⟩
    · simp only [mem_range]
      omega
    · omega
  · intro j _
    congr 1
    push_cast
    rfl
omit [NeZero q] in
theorem reciprocalInterval_length_le {X Y : ℝ} (h : Y - X ≤ q) :
    (⌊Y⌋ - ⌊X⌋).toNat ≤ q := by
  have hf := Int.floor_mono (show Y ≤ X + (q : ℝ) by linarith)
  rw [Int.floor_add_natCast] at hf
  omega
theorem fouvryTau_pow_pointwise (k r : ℕ) (hk : 1 ≤ k) {n : ℕ} (hn : 0 < n) :
    (fouvryTau k n : ℝ) ^ r ≤
      (n : ℝ) * (1 + Real.log n) ^ (k ^ r - 1) := by
  calc
    _ ≤ ∑ m ∈ Ioc 0 n, (fouvryTau k m : ℝ) ^ r :=
      single_le_sum (fun _ _ ↦ by positivity) (mem_Ioc.mpr ⟨hn, le_rfl⟩)
    _ ≤ _ := by
      simpa only [Nat.floor_natCast] using
        sum_fouvryTau_pow_le_real (r := r) hk (show (1 : ℝ) ≤ n by exact_mod_cast hn)
theorem eventually_divisors_completion_loss {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (n.divisors.card : ℝ) * (3 + 2 * Real.log n) ≤ (n : ℝ) ^ ε := by
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / ε)
  have hr0 : r ≠ 0 := by
    intro h
    subst r
    simp only [Nat.cast_zero] at hr
    have := one_div_pos.mpr hε
    linarith
  have hgap : 0 < ε * r - 1 := by
    have := (div_lt_iff₀ hε).mp hr
    nlinarith
  let K := 2 ^ r - 1
  have hs : (fun x : ℝ ↦ Real.log x ^ (K + r)) =o[atTop]
      (fun x ↦ x ^ (ε * r - 1)) := by
    simpa only [Real.rpow_natCast] using
      isLittleO_log_rpow_rpow_atTop (K + r : ℕ) hgap
  have hb := (hs.const_mul_left ((2 : ℝ) ^ K * 5 ^ r)).bound
    (by norm_num : (0 : ℝ) < 1)
  have hevent : ∀ᶠ x : ℝ in atTop,
      1 ≤ Real.log x ∧ 1 ≤ x ∧
      2 ^ K * 5 ^ r * Real.log x ^ (K + r) ≤ x ^ (ε * r - 1) := by
    filter_upwards [hb, Real.tendsto_log_atTop.eventually_ge_atTop 1,
      eventually_ge_atTop (1 : ℝ)] with x hx hl hx1
    refine ⟨hl, hx1, ?_⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ (2 : ℝ) ^ K * 5 ^ r * Real.log x ^ (K + r)),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _), one_mul] using hx
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hevent,
    eventually_ge_atTop (1 : ℕ)] with n hn hn1
  rcases hn with ⟨hlog, hnR, hpay⟩
  have hn0 : (0 : ℝ) < n := by positivity
  have hm := fouvryTau_pow_pointwise 2 r (by norm_num) (by omega : 0 < n)
  rw [fouvryTau_two] at hm
  apply le_of_pow_le_pow_left₀ hr0 (Real.rpow_nonneg hn0.le ε)
  calc
    ((n.divisors.card : ℝ) * (3 + 2 * Real.log n)) ^ r
      ≤ ((n : ℝ) * (1 + Real.log n) ^ K) * (3 + 2 * Real.log n) ^ r := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hm (by positivity)
    _ ≤ ((n : ℝ) * (2 * Real.log n) ^ K) * (5 * Real.log n) ^ r := by
      gcongr <;> linarith
    _ = (n : ℝ) * (2 ^ K * 5 ^ r * Real.log n ^ (K + r)) := by
      rw [pow_add, mul_pow, mul_pow]
      ring
    _ ≤ (n : ℝ) * (n : ℝ) ^ (ε * r - 1) :=
      mul_le_mul_of_nonneg_left hpay hn0.le
    _ = ((n : ℝ) ^ ε) ^ r := by
      rw [← Real.rpow_mul_natCast hn0.le, mul_comm (n : ℝ),
        ← Real.rpow_add_one hn0.ne', sub_add_cancel]
theorem divisors_completion_loss {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (n.divisors.card : ℝ) * (3 + 2 * Real.log n) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨N, hN⟩ := (eventually_atTop.mp (eventually_divisors_completion_loss hε))
  let C : ℝ := 1 + (N : ℝ) * (3 + 2 * N)
  have hC : 1 ≤ C := by
    dsimp [C]
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨C, lt_of_lt_of_le zero_lt_one hC, ?_⟩
  intro n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 1 ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn1 hε.le
  by_cases hlarge : N ≤ n
  · exact (hN n hlarge).trans (le_mul_of_one_le_left (by positivity) hC)
  · have hnN : (n : ℝ) ≤ N := by exact_mod_cast (le_of_lt (lt_of_not_ge hlarge))
    have hdiv : (n.divisors.card : ℝ) ≤ N :=
      (by exact_mod_cast Nat.card_divisors_le_self n : (n.divisors.card : ℝ) ≤ n).trans hnN
    have hlog : Real.log n ≤ N := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)
      linarith
    calc
      _ ≤ (N : ℝ) * (3 + 2 * N) := by
        gcongr
      _ ≤ C := by dsimp [C]; linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hp
theorem completeKloosterman_gcd_envelope (d : ℤ)
    (hWeil : ∀ m : ZMod q, ‖completeKloosterman q m d‖ ≤
      (q.divisors.card : ℝ) *
        Real.sqrt (q.gcd (m.val.gcd d.natAbs)) * Real.sqrt q) :
    ∀ m : ZMod q, ‖completeKloosterman q m d‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (q.gcd d.natAbs) * Real.sqrt q := by
  intro m
  apply (hWeil m).trans
  gcongr
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (NeZero.pos q))
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)))
theorem reciprocalInterval_weil_to_fouvry
    (hWeil : ∀ (q : ℕ) (_ : NeZero q) (m : ZMod q) (d : ℤ),
      ‖completeKloosterman q m d‖ ≤ (q.divisors.card : ℝ) *
        Real.sqrt (q.gcd (m.val.gcd d.natAbs)) * Real.sqrt q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (_ : NeZero q) (d : ℤ) (X Y : ℝ),
      X ≤ Y → Y - X ≤ q →
      ‖reciprocalInterval q d X Y‖ ≤
        C * Real.sqrt (q.gcd d.natAbs) * (q : ℝ) ^ (1 / 2 + ε : ℝ) := by
  obtain ⟨C, hC, hpay⟩ := divisors_completion_loss hε
  refine ⟨C, hC, ?_⟩
  intro q hq d X Y hXY hlen
  have hqR : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [reciprocalInterval_eq_incomplete d hXY]
  calc
    _ ≤ (3 + 2 * Real.log q) *
        ((q.divisors.card : ℝ) * Real.sqrt (q.gcd d.natAbs) * Real.sqrt q) :=
      incompleteReciprocal_norm_le_log d (⌊X⌋ + 1) _ (reciprocalInterval_length_le hlen) _
        (completeKloosterman_gcd_envelope d (hWeil q hq · d))
    _ = ((q.divisors.card : ℝ) * (3 + 2 * Real.log q)) *
        Real.sqrt (q.gcd d.natAbs) * Real.sqrt q := by ring
    _ ≤ (C * (q : ℝ) ^ ε) * Real.sqrt (q.gcd d.natAbs) * Real.sqrt q :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hpay q (NeZero.pos q)) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)
    _ = _ := by
      simp only [Real.sqrt_eq_rpow]
      rw [Real.rpow_add hqR]
      ring
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCompleteWeil -/
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem localGlobal_bezout_coprime (m n : ℕ) (h : m.Coprime n) :
    m.Coprime (m.gcdB n).natAbs ∧ n.Coprime (m.gcdA n).natAbs := by
  have he : (m : ℤ) * m.gcdA n + (n : ℤ) * m.gcdB n = 1 := by
    simpa only [h.gcd_eq_one, Nat.cast_one] using (Nat.gcd_eq_gcd_ab m n).symm
  have hb : IsCoprime (m : ℤ) (m.gcdB n) :=
    ⟨m.gcdA n, (n : ℤ), by simpa only [mul_comm] using he⟩
  have ha : IsCoprime (n : ℤ) (m.gcdA n) :=
    ⟨m.gcdB n, (m : ℤ), by simpa only [mul_comm, add_comm] using he⟩
  constructor
  · simpa only [Nat.coprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast] using
      Int.isCoprime_iff_gcd_eq_one.mp hb
  · simpa only [Nat.coprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast] using
      Int.isCoprime_iff_gcd_eq_one.mp ha
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySmoothCutoff -/
section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private def dyadicBump : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
private def dyadicCutoff (x : ℝ) : ℝ := dyadicBump x
theorem dyadicCutoff_contDiff : ContDiff ℝ ∞ dyadicCutoff :=
  dyadicBump.contDiff
theorem dyadicCutoff_nonneg (x : ℝ) : 0 ≤ dyadicCutoff x :=
  dyadicBump.nonneg
theorem dyadicCutoff_le_one (x : ℝ) : dyadicCutoff x ≤ 1 :=
  dyadicBump.le_one
theorem dyadicCutoff_eq_one {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
    dyadicCutoff x = 1 := by
  apply dyadicBump.one_of_mem_closedBall
  change |x - 3 / 2| ≤ 1 / 2
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2]
theorem dyadicCutoff_tsupport_subset :
    tsupport dyadicCutoff ⊆ Icc (1 / 2 : ℝ) 3 := by
  change tsupport (dyadicBump : ℝ → ℝ) ⊆ _
  rw [dyadicBump.tsupport_eq]
  intro x hx
  change |x - 3 / 2| ≤ 1 at hx
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  constructor <;> linarith
theorem dyadicCutoff_hasCompactSupport : HasCompactSupport dyadicCutoff :=
  dyadicBump.hasCompactSupport
private def scaledDyadicCutoff (M x : ℝ) : ℝ := dyadicCutoff (x / M)
theorem scaledDyadicCutoff_nonneg (M x : ℝ) : 0 ≤ scaledDyadicCutoff M x :=
  dyadicCutoff_nonneg _
theorem scaledDyadicCutoff_le_one (M x : ℝ) : scaledDyadicCutoff M x ≤ 1 :=
  dyadicCutoff_le_one _
theorem scaledDyadicCutoff_eq_one {M x : ℝ} (hM : 0 < M)
    (hx : x ∈ Icc M (2 * M)) : scaledDyadicCutoff M x = 1 := by
  apply dyadicCutoff_eq_one
  exact ⟨(le_div_iff₀ hM).mpr (by simpa using hx.1),
    (div_le_iff₀ hM).mpr hx.2⟩
theorem scaledDyadicCutoff_tsupport_subset {M : ℝ} (hM : 0 < M) :
    tsupport (scaledDyadicCutoff M) ⊆ Icc (M / 2) (3 * M) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hx' : x / M ∈ tsupport dyadicCutoff :=
    subset_closure (show x / M ∈ Function.support dyadicCutoff from hx)
  obtain ⟨h₁, h₂⟩ := dyadicCutoff_tsupport_subset hx'
  constructor
  · have := (le_div_iff₀ hM).mp h₁
    linarith
  · exact (div_le_iff₀ hM).mp h₂
private def dyadicCutoffSchwartz : 𝓢(ℝ, ℂ) :=
  (dyadicCutoff_hasCompactSupport.comp_left
    (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (by exact Complex.ofRealCLM.contDiff.comp dyadicCutoff_contDiff)
theorem dyadicCutoffSchwartz_apply (x : ℝ) :
    dyadicCutoffSchwartz x = (dyadicCutoff x : ℂ) := rfl
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryPoisson -/
section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private def dyadicCutoffPoissonRemainder (t x : ℝ) (h : ℤ) : ℂ :=
  if h = 0 then 0 else
    t • (𝓕 dyadicCutoffSchwartz) (t * h) * fourier h (x : UnitAddCircle)
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryArithmeticPoisson -/
section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private def dyadicCutoffNatSupport (M : ℝ) : Finset ℕ :=
  Finset.Icc 0 (Nat.ceil (3 * M))
theorem scaledDyadicCutoff_mem_Icc_of_ne_zero {M x : ℝ} (hM : 0 < M)
    (hx : scaledDyadicCutoff M x ≠ 0) : x ∈ Set.Icc (M / 2) (3 * M) :=
  scaledDyadicCutoff_tsupport_subset hM (subset_closure hx)

theorem scaledDyadicCutoff_mem_natSupport {M : ℝ} (hM : 0 < M) (m : ℕ)
    (hm : scaledDyadicCutoff M m ≠ 0) : m ∈ dyadicCutoffNatSupport M := by
  apply Finset.mem_Icc.mpr
  refine ⟨Nat.zero_le _, ?_⟩
  have h := (scaledDyadicCutoff_mem_Icc_of_ne_zero hM hm).2
  exact_mod_cast h.trans (Nat.le_ceil (3 * M))
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryGcdMean -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
theorem gcd_le_divisor_sum {a : ℕ} (ha : a ≠ 0) (n : ℕ) :
    a.gcd n ≤ ∑ d ∈ a.divisors, if d ∣ n then d else 0 := by
  have hg : a.gcd n ∈ a.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left a n, ha⟩
  calc
    a.gcd n = (if a.gcd n ∣ n then a.gcd n else 0) := by
      rw [if_pos (Nat.gcd_dvd_right a n)]
    _ ≤ ∑ d ∈ a.divisors, if d ∣ n then d else 0 :=
      Finset.single_le_sum (f := fun d => if d ∣ n then d else 0)
        (fun _ _ => Nat.zero_le _) hg
theorem sum_divisor_majorant (a N : ℕ) :
    (∑ n ∈ Ioc 0 N, ∑ d ∈ a.divisors, if d ∣ n then d else 0) =
      ∑ d ∈ a.divisors, d * (N / d) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_filter]
  simp [Nat.Ioc_filter_dvd_card_eq_div, Nat.mul_comm]
theorem sum_gcd_le_divisor_floor {a : ℕ} (ha : a ≠ 0) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, a.gcd n) ≤ ∑ d ∈ a.divisors, d * (N / d) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, ∑ d ∈ a.divisors, if d ∣ n then d else 0 :=
      Finset.sum_le_sum (fun n _ => gcd_le_divisor_sum ha n)
    _ = _ := sum_divisor_majorant a N
theorem sum_gcd_le {a : ℕ} (ha : a ≠ 0) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, a.gcd n) ≤ N * a.divisors.card := by
  calc
    _ ≤ ∑ d ∈ a.divisors, d * (N / d) := sum_gcd_le_divisor_floor ha N
    _ ≤ ∑ _d ∈ a.divisors, N :=
      Finset.sum_le_sum (fun d _ => Nat.mul_div_le N d)
    _ = _ := by simp [Nat.mul_comm]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- H2QGcdMean -/
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.ReciprocalWeil
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem sqrt_nat_le_self (n : ℕ) : Real.sqrt (n:ℝ) ≤ (n:ℝ) := by
  apply Real.sqrt_le_self_iff.mpr
  by_cases hn : n = 0
  · exact Or.inl (by simp [hn])
  · right
    have hn1 : 1 ≤ n := by omega
    exact_mod_cast hn1
theorem gcd_mean_Ioc {v : ℕ} (hv : v ≠ 0) (N : ℕ) :
    (∑ c ∈ Ioc 0 N, (Nat.gcd c v:ℝ)) ≤ (N:ℝ)*(v.divisors.card:ℝ) := by
  have h : (∑ c ∈ Ioc 0 N, Nat.gcd c v) ≤ N*v.divisors.card := by
    simpa only [Nat.gcd_comm] using sum_gcd_le hv N
  exact_mod_cast h
end TwinH2.ReciprocalWeil
end
/- H2SplitReciprocalMean -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.ReciprocalWeil
theorem bezout_residue_inverse (c z : ℕ) (h : c.Coprime z) :
    (z : ZMod c)*(c.gcdB z : ZMod c) = 1 := by
  have he : (c : ℤ)*c.gcdA z + (z : ℤ)*c.gcdB z = 1 := by
    simpa only [h.gcd_eq_one, Nat.cast_one] using (Nat.gcd_eq_gcd_ab c z).symm
  have hm := congrArg (fun n : ℤ => (n : ZMod c)) he
  simpa using hm
private def shiftedReciprocalRow (c z : ℕ) (y : ℤ) (l u : ℝ) : ℂ :=
  if hc : c = 0 then 0 else
    letI : NeZero c := ⟨hc⟩
    if c.Coprime z then reciprocalInterval c (y*c.gcdB z) l u else 0
private theorem shiftedReciprocalRow_split (c z : ℕ) (y : ℤ) {l m u : ℝ}
    (hm : l ≤ m) (hu : m ≤ u) :
    shiftedReciprocalRow c z y l u = shiftedReciprocalRow c z y l m + shiftedReciprocalRow c z y m u := by
  by_cases hc : c=0
  · simp [shiftedReciprocalRow,hc]
  have : NeZero c := ⟨hc⟩
  by_cases hz : c.Coprime z
  · simp only [shiftedReciprocalRow, dif_neg hc, if_pos hz, reciprocalInterval]
    have hm' := Int.floor_mono hm
    have hu' := Int.floor_mono hu
    have he : Ioc ⌊l⌋ ⌊u⌋ = Ioc ⌊l⌋ ⌊m⌋ ∪ Ioc ⌊m⌋ ⌊u⌋ := by
      ext i
      simp only [mem_Ioc,mem_union]
      omega
    have hd : Disjoint (Ioc ⌊l⌋ ⌊m⌋) (Ioc ⌊m⌋ ⌊u⌋) := by
      apply disjoint_left.mpr
      intro i hi hi'
      exact (not_lt_of_ge (mem_Ioc.mp hi).2) (mem_Ioc.mp hi').1
    rw [he,sum_union hd]
  · simp [shiftedReciprocalRow,hc,hz]
end TwinH2.ReciprocalWeil
end
end
/- H2MaynardW4LongRow -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open TwinH2.ReciprocalWeil
namespace TwinH2.MaynardW4
private def phase (c z : ℕ) (y b : ℤ) : ℂ :=
  if hc : c = 0 then 0 else
    letI : NeZero c := ⟨hc⟩
    if c.Coprime z then reciprocalPhase c (y*c.gcdB z) (b : ZMod c) else 0
theorem row_eq_sum (c z : ℕ) (y : ℤ) (l u : ℝ) :
    shiftedReciprocalRow c z y l u = ∑ b ∈ Ioc ⌊l⌋ ⌊u⌋, phase c z y b := by
  by_cases hc : c=0
  · simp [shiftedReciprocalRow,phase,hc]
  have : NeZero c := ⟨hc⟩
  by_cases hz : c.Coprime z <;>
    simp [shiftedReciprocalRow,phase,reciprocalInterval,hc,hz]
theorem row_add (c z : ℕ) (y : ℤ) {l m u : ℝ} (hl : l ≤ m) (hu : m ≤ u) :
    shiftedReciprocalRow c z y l u =
      shiftedReciprocalRow c z y l m + shiftedReciprocalRow c z y m u := by
  simp only [row_eq_sum]
  have hl' := Int.floor_mono hl
  have hu' := Int.floor_mono hu
  have he : Ioc ⌊l⌋ ⌊u⌋ = Ioc ⌊l⌋ ⌊m⌋ ∪ Ioc ⌊m⌋ ⌊u⌋ := by
    ext i
    simp only [mem_Ioc,mem_union]
    omega
  rw [he,sum_union]
  exact disjoint_left.mpr (fun i hi hi' => (not_lt_of_ge (mem_Ioc.mp hi).2) (mem_Ioc.mp hi').1)
theorem row_eq_nat_prefix (c z : ℕ) (y : ℤ) (J : ℕ) :
    shiftedReciprocalRow c z y 0 (J : ℝ) =
      ∑ i ∈ range J, phase c z y ((i : ℤ)+1) := by
  rw [row_eq_sum,Int.floor_zero,Int.floor_natCast]
  symm
  refine sum_bij (fun i _ => (i : ℤ)+1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_range] at hi
    simp only [mem_Ioc]
    omega
  · intro i hi j hj h
    omega
  · intro v hv
    simp only [mem_Ioc] at hv
    refine ⟨(v-1).toNat,mem_range.mpr (by omega),by omega⟩
  · intro i hi
    rfl
end TwinH2.MaynardW4
end
end
/- H2MaynardW4Phase -/
section
noncomputable section
open Finset
open scoped BigOperators Classical ComplexConjugate
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open TwinH2.ReciprocalWeil
namespace TwinH2.MaynardW4
theorem phase_norm_le (c z : ℕ) (y b : ℤ) : ‖phase c z y b‖ ≤ 1 := by
  by_cases hc : c=0
  · simp [phase,hc]
  have : NeZero c := ⟨hc⟩
  by_cases hz : c.Coprime z
  · by_cases hb : IsUnit (b : ZMod c)
    · simp only [phase,dif_neg hc,if_pos hz,reciprocalPhase,if_pos hb,stdAddChar_norm,le_refl]
    · simp only [phase,dif_neg hc,if_pos hz,reciprocalPhase,if_neg hb,norm_zero,zero_le_one]
  · simp only [phase,dif_neg hc,if_neg hz,norm_zero,zero_le_one]
theorem phase_eq_inverse (c z : ℕ) [NeZero c] (y b : ℤ)
    (hz : c.Coprime z) (hb : IsUnit (b : ZMod c)) :
    phase c z y b = ZMod.stdAddChar ((y : ZMod c)*((b : ZMod c)*z)⁻¹) := by
  have hi : ((b : ZMod c)*z)⁻¹=(c.gcdB z : ZMod c)*(b : ZMod c)⁻¹ := by
    apply ZMod.inv_eq_of_mul_eq_one
    calc
      _ = ((z : ZMod c)*(c.gcdB z : ZMod c))*((b : ZMod c)*(b : ZMod c)⁻¹) := by ring
      _ = _ := by rw [bezout_residue_inverse c z hz,ZMod.mul_inv_of_unit _ hb,one_mul]
  simp only [phase,dif_neg (NeZero.ne c),if_pos hz,reciprocalPhase,if_pos hb,hi,Int.cast_mul,mul_assoc]
private theorem char_mul_conj {c : ℕ} [NeZero c] (x y : ZMod c) :
    ZMod.stdAddChar x*conj (ZMod.stdAddChar y)=ZMod.stdAddChar (x-y) := by
  have h : ZMod.stdAddChar y*conj (ZMod.stdAddChar y)=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,stdAddChar_norm]
    norm_num
  calc
    _ = (ZMod.stdAddChar (x-y)*ZMod.stdAddChar y)*conj (ZMod.stdAddChar y) := by
      rw [← AddChar.map_add_eq_mul,sub_add_cancel]
    _ = _ := by rw [mul_assoc,h,mul_one]
theorem phase_mul_conj (c s t : ℕ) (b d h k : ℤ) :
    phase c s (d*h) b*conj (phase c t (d*k) b) =
      phase c (s*t) (d*(h*t-k*s)) b := by
  by_cases hc : c=0
  · simp [phase,hc]
  have : NeZero c := ⟨hc⟩
  by_cases hs : c.Coprime s
  · by_cases ht : c.Coprime t
    · have hst := hs.mul_right ht
      by_cases hb : IsUnit (b : ZMod c)
      · have hprod := bezout_residue_inverse c (s*t) hst
        push_cast at hprod
        have factor (x v r w : ZMod c) (hx : x*v=1) (hr : x*r*w=1) : v=r*w := by
          calc
            v = v*((x*r)*w) := by rw [hr,mul_one]
            _ = (x*v)*(r*w) := by ring
            _ = _ := by rw [hx,one_mul]
        have hsi := factor _ _ _ _ (bezout_residue_inverse c s hs) hprod
        have hti := factor _ _ _ _ (bezout_residue_inverse c t ht) (by simpa only [mul_comm (s : ZMod c) t] using hprod)
        simp only [phase,dif_neg hc,if_pos hs,if_pos ht,if_pos hst,reciprocalPhase,if_pos hb,
          char_mul_conj,Int.cast_mul,Int.cast_sub,Int.cast_natCast,hsi,hti]
        congr 1
        ring
      · simp [phase,reciprocalPhase,hc,hb]
    · have hx : ¬ c.Coprime (s*t) := fun hh => ht (Nat.coprime_mul_iff_right.mp hh).2
      simp [phase,hc,ht,hx]
  · have hx : ¬ c.Coprime (s*t) := fun hh => hs (Nat.coprime_mul_iff_right.mp hh).1
    simp [phase,hc,hs,hx]
end TwinH2.MaynardW4
end
end
/- H2BFISection8Definitions -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical ComplexConjugate
namespace TwinH2.BFISection8
private abbrev Short := ℕ × ℕ
private abbrev Index := ℕ × (Short × Short)
private def carrier (K H J : ℕ) : Finset Index :=
  Icc 1 K ×ˢ ((Icc 1 H ×ˢ Icc 1 J) ×ˢ (Icc 1 H ×ˢ Icc 1 J))
private def indexZ (i : Index) : ℕ := i.2.1.2*i.2.2.2
private def indexY (a : ℤ) (i : Index) : ℤ :=
  a*(i.1 : ℤ)*((i.2.1.1 : ℤ)*i.2.2.2-(i.2.2.1 : ℤ)*i.2.1.2)
private def coefficient (α : ℕ → ℕ → ℂ) (i : Index) : ℂ :=
  α i.2.1.1 i.2.1.2 * conj (α i.2.2.1 i.2.2.2)
private def atom (a : ℤ) (c d k : ℕ) (x : Short) : ℂ :=
  TwinH2.MaynardW4.phase c x.2 (a*(k : ℤ)*x.1) d
private def energy (a : ℤ) (C D K H J : ℕ) (α : ℕ → ℕ → ℂ) : ℝ :=
  ∑ c ∈ Icc 1 C, ∑ d ∈ Icc 1 D, ∑ k ∈ Icc 1 K,
    ‖∑ x ∈ Icc 1 H ×ˢ Icc 1 J, α x.1 x.2 * atom a c d k x‖^2
private def rect (C D z : ℕ) (y : ℤ) : ℂ :=
  ∑ c ∈ Icc 1 C, ∑ d ∈ Icc 1 D, TwinH2.MaynardW4.phase c z y d
theorem carrier_spec {K H J : ℕ} {i : Index} (hi : i ∈ carrier K H J) :
    1 ≤ i.1 ∧ i.1 ≤ K ∧ (1 ≤ i.2.1.1 ∧ i.2.1.1 ≤ H) ∧
    (1 ≤ i.2.1.2 ∧ i.2.1.2 ≤ J) ∧ (1 ≤ i.2.2.1 ∧ i.2.2.1 ≤ H) ∧
    (1 ≤ i.2.2.2 ∧ i.2.2.2 ≤ J) := by
  simp only [carrier,mem_product,mem_Icc] at hi
  exact ⟨hi.1.1,hi.1.2,hi.2.1.1,hi.2.1.2,hi.2.2.1,hi.2.2.2⟩
theorem index_bounds {K H J : ℕ} (a : ℤ) {i : Index} (hi : i ∈ carrier K H J) :
    0 < indexZ i ∧ indexZ i ≤ J^2 ∧ (indexY a i).natAbs ≤ a.natAbs*K*(2*H*J) := by
  obtain ⟨hk,hk',hh,hj,hh',hj'⟩ := carrier_spec hi
  constructor
  · exact Nat.mul_pos hj.1 hj'.1
  refine ⟨(Nat.mul_le_mul hj.2 hj'.2).trans_eq (sq J).symm,?_⟩
  simp only [indexY,Int.natAbs_mul,Int.natAbs_natCast]
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hk')
  calc
    _ ≤ i.2.1.1*i.2.2.2+i.2.2.1*i.2.1.2 := by
      simpa only [sub_eq_add_neg,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] using
        Int.natAbs_add_le ((i.2.1.1 : ℤ)*i.2.2.2) (-((i.2.2.1 : ℤ)*i.2.1.2))
    _ ≤ H*J+H*J := Nat.add_le_add (Nat.mul_le_mul hh.2 hj'.2) (Nat.mul_le_mul hh'.2 hj.2)
    _ = _ := by ring
end TwinH2.BFISection8
end
end
/- H2BFISection8DMean -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.BFISection8
theorem harmonic_prefix (D : ℕ) :
    ∑ d ∈ Icc 1 D, (d : ℝ)⁻¹ ≤ 1+Real.log D := by
  have h := harmonic_le_one_add_log D
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at h
  simpa only [Rat.cast_inv,Rat.cast_natCast] using h
theorem d_axis_means (D t : ℕ) (hD : 0 < D) (ht : t ≠ 0) :
    (∑ d ∈ Icc 1 D, √(d.gcd t : ℝ)*√(d : ℝ)) ≤ D*√(D : ℝ)*t.divisors.card ∧
    (∑ d ∈ Icc 1 D, √(d.gcd t : ℝ)/√(d : ℝ)) ≤
      √(D : ℝ)*t.divisors.card*(1+Real.log D) := by
  let τ : ℝ := t.divisors.card
  let L := 1+Real.log D
  have hτ : 1 ≤ τ := by
    dsimp [τ]
    exact_mod_cast card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,ht⟩⟩
  have hL : 1 ≤ L := by
    dsimp [L]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ D by exact_mod_cast hD)]
  have hmean : (∑ d ∈ Icc 1 D, (d.gcd t : ℝ)) ≤ D*τ := by
    simpa only [show Icc 1 D = Ioc 0 D by ext u; simp only [mem_Icc,mem_Ioc]; omega]
      using TwinH2.ReciprocalWeil.gcd_mean_Ioc ht D
  constructor
  · calc
      _ ≤ ∑ d ∈ Icc 1 D, (d.gcd t : ℝ)*√(D : ℝ) := by
        apply sum_le_sum
        intro d hd
        exact mul_le_mul (TwinH2.ReciprocalWeil.sqrt_nat_le_self _)
          (Real.sqrt_le_sqrt (by exact_mod_cast (mem_Icc.mp hd).2))
          (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      _ = (∑ d ∈ Icc 1 D, (d.gcd t : ℝ))*√(D : ℝ) := (sum_mul _ _ _).symm
      _ ≤ _ := (mul_le_mul_of_nonneg_right hmean (Real.sqrt_nonneg _)).trans_eq (by dsimp [τ]; ring)
  · have hcs := sum_mul_sq_le_sq_mul_sq (Icc 1 D) (fun d => √(d.gcd t : ℝ))
        (fun d => (√(d : ℝ))⁻¹)
    simp only [Real.sq_sqrt (Nat.cast_nonneg _),inv_pow,← div_eq_mul_inv] at hcs
    apply le_of_sq_le_sq _ (by positivity)
    apply hcs.trans
    apply (mul_le_mul hmean (harmonic_prefix D) (sum_nonneg (fun _ _ => by positivity))
      (show 0 ≤ (D : ℝ)*τ by dsimp [τ]; positivity)).trans
    have hp := one_le_mul_of_one_le_of_one_le hτ hL
    have hmul := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity : 0 ≤ τ*L) hp)
      (Nat.cast_nonneg D : 0 ≤ (D : ℝ))
    calc
      _ = (D : ℝ)*(τ*L) := by dsimp [L]; ring
      _ ≤ (D : ℝ)*((τ*L)*(τ*L)) := hmul
      _ = _ := by rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]; dsimp [τ,L]; ring
end TwinH2.BFISection8
end
end
/- H2BFISection8Rows -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open TwinH2.MaynardW4 TwinH2.ReciprocalWeil
namespace TwinH2.BFISection8
theorem prefix_phase (m C : ℕ) (y : ℤ) :
    (∑ c ∈ Icc 1 C, phase m 1 y c) = shiftedReciprocalRow m 1 y 0 C := by
  rw [row_eq_nat_prefix]
  symm
  refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
  · intro i hi
    exact mem_Icc.mpr ⟨Nat.succ_pos _,mem_range.mp hi⟩
  · intro i hi j hj h
    omega
  · intro c hc
    have h := mem_Icc.mp hc
    exact ⟨c-1,mem_range.mpr (by omega),by omega⟩
  · intro i hi
    simp only [Nat.cast_add,Nat.cast_one]
private theorem split_length (C d z : ℝ) (hd : 0 < d) (hz : 0 < z) :
    (1+C/(d*z))*√(d*z)=√d*√z+(C/√z)/√d := by
  rw [Real.sqrt_mul hd.le,add_mul,one_mul]
  congr 1
  have hd' := (Real.sqrt_pos.mpr hd).ne'
  have hz' := (Real.sqrt_pos.mpr hz).ne'
  conv_lhs => arg 1; rw [← Real.sq_sqrt hd.le,← Real.sq_sqrt hz.le]
  field_simp
end TwinH2.BFISection8
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWZeroMode -/
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
theorem product_modEq_iff_of_coprime {q n : ℕ} (hn : n.Coprime q)
    {a b m : ℤ} (hb : Int.ModEq q (b * n) a) :
    Int.ModEq q (m * n) a ↔ Int.ModEq q m b := by
  obtain ⟨v, hv⟩ := Int.mod_coprime hn
  constructor
  · intro h
    have hm' : Int.ModEq q (m * n * v) m := by
      simpa only [mul_assoc, mul_one] using hv.mul_left m
    have hb' : Int.ModEq q (b * n * v) b := by
      simpa only [mul_assoc, mul_one] using hv.mul_left b
    exact hm'.symm.trans (((h.trans hb.symm).mul_right v).trans hb')
  · intro h
    exact (h.mul_right n).trans hb
theorem exists_product_crt_residue {q r n₁ n₂ : ℕ}
    (h₁ : n₁.Coprime q) (h₂ : n₂.Coprime r)
    (hc : Nat.ModEq (q.gcd r) n₁ n₂) (a : ℤ) :
    ∃ b : ℤ, Int.ModEq q (b * n₁) a ∧ Int.ModEq r (b * n₂) a ∧
      ∀ m : ℤ, (Int.ModEq q (m * n₁) a ∧ Int.ModEq r (m * n₂) a) ↔
        Int.ModEq (q.lcm r) m b := by
  let t := Nat.chineseRemainder' hc
  have htq : t.val.Coprime q := by
    change t.val.gcd q = 1
    rw [t.property.1.gcd_eq, h₁.gcd_eq_one]
  have htr : t.val.Coprime r := by
    change t.val.gcd r = 1
    rw [t.property.2.gcd_eq, h₂.gcd_eq_one]
  obtain ⟨v, hv⟩ := Int.mod_coprime
    ((htq.mul_right htr).of_dvd_right (Nat.lcm_dvd_mul q r))
  let b : ℤ := a * v
  have hb : Int.ModEq (q.lcm r) (b * t.val) a := by
    simpa only [b, mul_assoc, mul_comm, mul_left_comm, mul_one, one_mul]
      using hv.mul_left a
  have hbq : Int.ModEq q (b * n₁) a :=
    ((Int.natCast_modEq_iff.mpr t.property.1).symm.mul_left b).trans
      (hb.of_dvd (by exact_mod_cast Nat.dvd_lcm_left q r))
  have hbr : Int.ModEq r (b * n₂) a :=
    ((Int.natCast_modEq_iff.mpr t.property.2).symm.mul_left b).trans
      (hb.of_dvd (by exact_mod_cast Nat.dvd_lcm_right q r))
  refine ⟨b, hbq, hbr, fun m ↦ ?_⟩
  rw [product_modEq_iff_of_coprime h₁ hbq, product_modEq_iff_of_coprime h₂ hbr]
  simpa only [Int.lcm, Int.natAbs_natCast] using
    (Int.modEq_and_modEq_iff_modEq_lcm (a := m) (b := b) (m := q) (n := r))
private def WCompatible (q r n₁ n₂ : ℕ) : Prop :=
  n₁.Coprime q ∧ n₂.Coprime r ∧ Nat.ModEq (q.gcd r) n₁ n₂
private instance wCompatibleDecidable (q r n₁ n₂ : ℕ) : Decidable (WCompatible q r n₁ n₂) :=
  inferInstanceAs (Decidable (n₁.Coprime q ∧ n₂.Coprime r ∧ Nat.ModEq (q.gcd r) n₁ n₂))
private def productCRTResidue (q r n₁ n₂ : ℕ) (a : ℤ) : ℤ :=
  if h : WCompatible q r n₁ n₂ then
    Classical.choose (exists_product_crt_residue h.1 h.2.1 h.2.2 a)
  else 0
theorem productCRTResidue_spec {q r n₁ n₂ : ℕ} (a : ℤ)
    (hc : WCompatible q r n₁ n₂) :
    Int.ModEq q (productCRTResidue q r n₁ n₂ a * n₁) a ∧
      Int.ModEq r (productCRTResidue q r n₁ n₂ a * n₂) a ∧
      ∀ m : ℤ, (Int.ModEq q (m * n₁) a ∧ Int.ModEq r (m * n₂) a) ↔
        Int.ModEq (q.lcm r) m (productCRTResidue q r n₁ n₂ a) := by
  simpa only [productCRTResidue, dif_pos hc] using
    Classical.choose_spec (exists_product_crt_residue hc.1 hc.2.1 hc.2.2 a)
private def wPoissonFrequency (M : ℝ) (a : ℤ) (q r n₁ n₂ : ℕ) (h : ℤ) : ℂ :=
  dyadicCutoffPoissonRemainder (M / (q.lcm r))
    ((productCRTResidue q r n₁ n₂ a : ℝ) / (q.lcm r)) h
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- H2LinnikPhaseMoment -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
theorem fourier_linear_phase_sub_one (h : ℤ) (y : ℝ) :
    ‖fourier h (y : UnitAddCircle)-1‖ ≤ 2*π*|(h : ℝ)| * |y| := by
  rw [fourier_coe_apply]
  change ‖Complex.exp (2*(π : ℂ)*Complex.I*(h : ℂ)*(y : ℂ)/1)-1‖ ≤ _
  rw [show 2*(π : ℂ)*Complex.I*(h : ℂ)*(y : ℂ)/1 =
      Complex.I*((2*π*(h : ℝ)*y : ℝ) : ℂ) by push_cast; ring]
  simpa [Real.norm_eq_abs,abs_mul,abs_of_pos Real.pi_pos] using
    (show ‖Complex.exp (Complex.I*((2*π*(h : ℝ)*y : ℝ) : ℂ))-1‖ ≤
      ‖2*π*(h : ℝ)*y‖ from Real.norm_exp_I_mul_ofReal_sub_one_le)
end TwinH2.Linnik
end
end
/- H2BFISection8Reciprocity -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open TwinH2.MaynardW4
namespace TwinH2.BFISection8
private theorem char_ratio (c : ℕ) [NeZero c] (y b : ℤ) :
    ZMod.stdAddChar ((y : ZMod c)*(b : ZMod c)) =
      fourier y (((b : ℝ)/c : ℝ) : UnitAddCircle) := by
  rw [← Int.cast_mul,ZMod.stdAddChar_coe,fourier_coe_apply]
  congr 1
  push_cast
  ring
private theorem phase_invalid (c z d : ℕ) (y : ℤ) (hc : 0 < c) (hn : ¬c.Coprime (d*z)) :
    phase c z y d = 0 := by
  have : NeZero c := ⟨hc.ne'⟩
  by_cases hz : c.Coprime z
  · have hd : ¬IsUnit (d : ZMod c) :=
      fun h => hn (((ZMod.isUnit_iff_coprime d c).mp h).symm.mul_right hz)
    simp only [phase,dif_neg hc.ne',if_pos hz,reciprocalPhase,Int.cast_natCast,if_neg hd]
  · simp only [phase,dif_neg hc.ne',if_neg hz]
private def archPhase (c m : ℕ) (y : ℤ) : ℂ :=
  fourier y ((1/((c : ℝ)*m) : ℝ) : UnitAddCircle)
theorem phase_flip (c d z : ℕ) (y : ℤ) (hc : 0 < c) (hd : 0 < d) (hz : 0 < z) :
    phase c z y d = archPhase c (d*z) y * phase (d*z) 1 (-y) c := by
  let m := d*z
  have hm : 0 < m := Nat.mul_pos hd hz
  have : NeZero c := ⟨hc.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  change phase c z y d = archPhase c m y * phase m 1 (-y) c
  by_cases hu : c.Coprime m
  · have hu' : c.Coprime d ∧ c.Coprime z := Nat.coprime_mul_iff_right.mp hu
    have hdU : IsUnit ((d : ℤ) : ZMod c) := by
      simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime d c).mpr hu'.1.symm
    have hcU : IsUnit ((c : ℤ) : ZMod m) := by
      simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime c m).mpr hu
    have bez : (c : ℤ)*c.gcdA m+(m : ℤ)*c.gcdB m = 1 := by
      simpa only [hu.gcd_eq_one,Nat.cast_one] using (Nat.gcd_eq_gcd_ab c m).symm
    have ib : ((d : ZMod c)*z)⁻¹ = (c.gcdB m : ZMod c) := by
      apply ZMod.inv_eq_of_mul_eq_one
      simpa only [m,Nat.cast_mul] using TwinH2.ReciprocalWeil.bezout_residue_inverse c m hu
    have ia : (c : ZMod m)⁻¹ = (c.gcdA m : ZMod m) := by
      apply ZMod.inv_eq_of_mul_eq_one
      have h := congrArg (fun t : ℤ => (t : ZMod m)) bez
      simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,
        zero_mul,add_zero,Int.cast_one] using h
    rw [phase_eq_inverse c z y d hu'.2 hdU,phase_eq_inverse m 1 (-y) c (Nat.coprime_one_right m) hcU]
    simp only [Int.cast_natCast,Nat.cast_one,mul_one,ib,ia,char_ratio,archPhase,fourier_coe_apply]
    rw [← Complex.exp_add]
    congr 1
    have beC : (c : ℂ)*(c.gcdA m : ℂ)+(m : ℂ)*(c.gcdB m : ℂ)=1 := by exact_mod_cast bez
    push_cast
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp [hc',hm']
    linear_combination (y : ℂ)*beC
  · have hr : ¬m.Coprime (c*1) := by simpa only [mul_one,Nat.coprime_comm] using hu
    rw [phase_invalid c z d y hc hu,phase_invalid m 1 c (-y) hm hr,mul_zero]
theorem phase_flip_error (c d z : ℕ) (y : ℤ) (hc : 0 < c) (hd : 0 < d) (hz : 0 < z) :
    ‖phase c z y d - phase (d*z) 1 (-y) c‖ ≤
      2*π*(y.natAbs : ℝ)/((c : ℝ)*d*z) := by
  rw [phase_flip c d z y hc hd hz,← sub_one_mul,norm_mul]
  have hh := TwinH2.Linnik.fourier_linear_phase_sub_one y (1/((c : ℝ)*(d*z : ℕ)))
  have hA : ‖archPhase c (d*z) y-1‖ ≤ 2*π*(y.natAbs : ℝ)/((c : ℝ)*d*z) := by
    change ‖fourier y _-1‖ ≤ _
    rw [← Int.cast_abs,← Int.natCast_natAbs] at hh
    rw [abs_of_nonneg (show 0 ≤ 1/((c : ℝ)*(d*z : ℕ)) by positivity)] at hh
    apply hh.trans_eq
    simp only [Int.cast_natCast,Nat.cast_mul]
    ring
  simpa only [mul_one] using mul_le_mul hA (phase_norm_le ..) (norm_nonneg _) (by positivity)
end TwinH2.BFISection8
end
end
/- H2BFISection8RectFlip -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open TwinH2.MaynardW4
namespace TwinH2.BFISection8
private def flippedRect (C D z : ℕ) (y : ℤ) : ℂ :=
  ∑ d ∈ Icc 1 D, ∑ c ∈ Icc 1 C, phase (d*z) 1 (-y) c
theorem rect_flip_error (C D z : ℕ) (y : ℤ) (hz : 0 < z) :
    ‖rect C D z y - flippedRect C D z y‖ ≤
      2*π*(y.natAbs : ℝ)/z*(1+Real.log C)*(1+Real.log D) := by
  let E := 2*π*(y.natAbs : ℝ)/z
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hC : 0 ≤ (1+Real.log C) := (sum_nonneg (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))).trans
    (harmonic_prefix C)
  have hr : rect C D z y - flippedRect C D z y =
      ∑ c ∈ Icc 1 C, ∑ d ∈ Icc 1 D, (phase c z y d-phase (d*z) 1 (-y) c) := by
    rw [rect,flippedRect,sum_comm (s:=Icc 1 D),← sum_sub_distrib]
    simp only [sum_sub_distrib]
  rw [hr]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ c ∈ Icc 1 C, ∑ d ∈ Icc 1 D, E*(c : ℝ)⁻¹*(d : ℝ)⁻¹ := by
      apply sum_le_sum
      intro c hc
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro d hd
      apply (phase_flip_error c d z y (mem_Icc.mp hc).1 (mem_Icc.mp hd).1 hz).trans_eq
      dsimp [E]; ring
    _ = E*(∑ c ∈ Icc 1 C, (c : ℝ)⁻¹)*(∑ d ∈ Icc 1 D, (d : ℝ)⁻¹) := by
      simp_rw [← mul_sum]
      rw [← sum_mul,← mul_sum]
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (harmonic_prefix C) hE)
      (harmonic_prefix D) (sum_nonneg (fun _ _ => by positivity)) (mul_nonneg hE hC)
end TwinH2.BFISection8
end
end
/- H2BFISection8Square -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical ComplexConjugate
namespace TwinH2.BFISection8
theorem joint_square (a : ℤ) (T : Finset Short) (α : ℕ → ℕ → ℂ) (c d k : ℕ) :
    ((‖∑ x ∈ T, α x.1 x.2*atom a c d k x‖^2 : ℝ) : ℂ) =
    ∑ x ∈ T, ∑ w ∈ T, coefficient α (k,x,w)*
      TwinH2.MaynardW4.phase c (indexZ (k,x,w)) (indexY a (k,x,w)) d := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,sum_mul]
  apply sum_congr rfl
  intro u hu
  rw [mul_sum]
  apply sum_congr rfl
  intro w hw
  rw [map_mul]
  simp only [coefficient,atom,indexZ,indexY]
  rw [← TwinH2.MaynardW4.phase_mul_conj]
  ring
theorem energy_eq_expanded (a : ℤ) (C D K H J : ℕ) (α : ℕ → ℕ → ℂ) :
    (energy a C D K H J α : ℂ) =
      ∑ i ∈ carrier K H J, coefficient α i*rect C D (indexZ i) (indexY a i) := by
  let G : ℕ → ℕ → Index → ℂ := fun c d i => coefficient α i *
    TwinH2.MaynardW4.phase c (indexZ i) (indexY a i) d
  have he (c d : ℕ) :
      ∑ k ∈ Icc 1 K, ((‖∑ x ∈ Icc 1 H ×ˢ Icc 1 J, α x.1 x.2 * atom a c d k x‖^2 : ℝ) : ℂ) =
      ∑ i ∈ carrier K H J, G c d i := by
    simp_rw [joint_square a (Icc 1 H ×ˢ Icc 1 J) α c d]
    simp only [carrier,sum_product,G]
  simp only [energy,Complex.ofReal_sum,he]
  calc
    _ = ∑ c ∈ Icc 1 C, ∑ i ∈ carrier K H J, ∑ d ∈ Icc 1 D, G c d i :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i ∈ carrier K H J, ∑ c ∈ Icc 1 C, ∑ d ∈ Icc 1 D, G c d i := sum_comm
    _ = _ := by simp only [G,rect,mul_sum]
theorem rect_trivial (C D z : ℕ) (y : ℤ) : ‖rect C D z y‖ ≤ (C : ℝ)*D := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _c ∈ Icc 1 C, ∑ _d ∈ Icc 1 D, (1 : ℝ) := by
      apply sum_le_sum
      intro c hc
      exact (norm_sum_le _ _).trans (sum_le_sum (fun d hd => TwinH2.MaynardW4.phase_norm_le ..))
    _ = _ := by simp
theorem joint_coefficient_norm (α : ℕ → ℕ → ℂ) (ha : ∀ h j, ‖α h j‖ ≤ 1) (i : Index) :
    ‖coefficient α i‖ ≤ 1 := by
  simp only [coefficient,norm_mul,Complex.norm_conj]
  simpa only [one_mul] using mul_le_mul (ha _ _) (ha _ _) (norm_nonneg _) zero_le_one
end TwinH2.BFISection8
end
end
/- H2MaynardW4Offdiag -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.MaynardW4
theorem divisor_pointwise {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ K*(n : ℝ)^ε := by
  obtain ⟨K,hK,hbound⟩ := divisors_completion_loss hε
  refine ⟨K,hK,fun n hn => ?_⟩
  apply le_trans _ (hbound n hn)
  have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
end TwinH2.MaynardW4
end
end
/- H2MaynardW3Fibers -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.MaynardW4
private abbrev Pair := ℕ × ℕ
private def pairProd (u : Pair) : ℕ := u.1*u.2
theorem pair_product_fiber (U : Finset Pair) (b : ℕ) (hb : 0 < b) :
    (U.filter (fun u => pairProd u=b)).card ≤ b.divisors.card := by
  let D := U.filter (fun u => pairProd u=b)
  have inj : Set.InjOn Prod.fst (↑D : Set Pair) := by
    intro u hu v hv he
    have eu := (mem_filter.mp hu).2
    have ev := (mem_filter.mp hv).2
    change u.1=v.1 at he
    have hp : 0 < u.1 := by
      by_contra! hn
      have hz : u.1=0 := Nat.eq_zero_of_le_zero hn
      simp [pairProd,hz] at eu
      omega
    apply Prod.ext he
    apply Nat.eq_of_mul_eq_mul_left hp
    simpa only [pairProd,he] using eu.trans ev.symm
  have sub : D.image Prod.fst ⊆ b.divisors := by
    intro n hn
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hn
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hu).2 ▸ dvd_mul_right u.1 u.2,hb.ne'⟩
  exact (card_image_of_injOn inj).symm.le.trans (card_le_card sub)
end TwinH2.MaynardW4
end
end
/- H2BFISection8Diagonal -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.BFISection8
private def diagonal (a : ℤ) (K H J : ℕ) := (carrier K H J).filter (fun i => indexY a i = 0)
private def offDiagonal (a : ℤ) (K H J : ℕ) := (carrier K H J).filter (fun i => indexY a i ≠ 0)
private def swapJ (i : Index) : Index :=
  (i.1,((i.2.1.1,i.2.2.2),(i.2.2.1,i.2.1.2)))
private theorem card_filter_real {β : Type} (S : Finset β) (P : β → Prop) [DecidablePred P] :
    ((S.filter P).card : ℝ) = ∑ v ∈ S, (if P v then 1 else 0 : ℝ) := by
  rw [← sum_filter]; simp
theorem diagonal_mass {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (a : ℤ) (K H J : ℕ), a ≠ 0 →
      ((diagonal a K H J).card : ℝ) ≤ A*((H : ℝ)*J)^ε*K*H*J := by
  obtain ⟨A,hA,hdiv⟩ := TwinH2.MaynardW4.divisor_pointwise hε
  refine ⟨A,hA,fun a K H J ha => ?_⟩
  let T := Icc 1 H ×ˢ Icc 1 J
  let E := (carrier K H J).filter (fun i => TwinH2.MaynardW4.pairProd i.2.2 =
    TwinH2.MaynardW4.pairProd i.2.1)
  have hs : (diagonal a K H J).image swapJ ⊆ E := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    have hz := (mem_filter.mp hi).2
    have h := (mem_filter.mp hi).1
    have hk := (carrier_spec h).1
    have hk' : (i.1 : ℤ) ≠ 0 := by exact_mod_cast (show 0 < i.1 from hk).ne'
    simp only [indexY,mul_eq_zero,ha,hk',false_or,sub_eq_zero] at hz
    apply mem_filter.mpr
    constructor
    · simp only [carrier,mem_product,swapJ] at h ⊢
      exact ⟨h.1,⟨h.2.1.1,h.2.2.2⟩,⟨h.2.2.1,h.2.1.2⟩⟩
    · change i.2.2.1*i.2.1.2=i.2.1.1*i.2.2.2
      exact_mod_cast hz.symm
  have hinj : Set.InjOn swapJ (↑(diagonal a K H J) : Set Index) := by
    intro i hi w hw he
    exact congrArg swapJ he
  have hcard : ((diagonal a K H J).card : ℝ) ≤ (E.card : ℝ) := by
    exact_mod_cast (card_image_of_injOn hinj).symm.le.trans (card_le_card hs)
  have hbound (u : Short) (hu : u ∈ T) :
      ((T.filter (fun v => TwinH2.MaynardW4.pairProd v = TwinH2.MaynardW4.pairProd u)).card : ℝ)
        ≤ A*((H : ℝ)*J)^ε := by
    have h1 := mem_Icc.mp (mem_product.mp hu).1
    have h2 := mem_Icc.mp (mem_product.mp hu).2
    have hp : 0 < TwinH2.MaynardW4.pairProd u := Nat.mul_pos h1.1 h2.1
    apply (by exact_mod_cast TwinH2.MaynardW4.pair_product_fiber T _ hp :
       _ ≤ ((TwinH2.MaynardW4.pairProd u).divisors.card : ℝ)).trans
    apply (hdiv _ hp).trans
    apply mul_le_mul_of_nonneg_left _ hA.le
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.mul_le_mul h1.2 h2.2) hε.le
  apply hcard.trans
  calc
    _ = (K : ℝ)*∑ u ∈ T, ((T.filter (fun v =>
        TwinH2.MaynardW4.pairProd v = TwinH2.MaynardW4.pairProd u)).card : ℝ) := by
      simp only [E,card_filter_real,carrier,T,sum_product]
      simp
    _ ≤ (K : ℝ)*∑ _u ∈ T, A*((H : ℝ)*J)^ε :=
      mul_le_mul_of_nonneg_left (sum_le_sum hbound) (Nat.cast_nonneg _)
    _ = _ := by simp [T,card_product]; ring
theorem diagonal_sum {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (a : ℤ) (C D K H J : ℕ) (α : ℕ → ℕ → ℂ),
      a ≠ 0 → (∀ h j, ‖α h j‖ ≤ 1) →
      ‖∑ i ∈ diagonal a K H J, coefficient α i*rect C D (indexZ i) (indexY a i)‖ ≤
        A*((H : ℝ)*J)^ε*C*D*K*H*J := by
  obtain ⟨A,hA,hd⟩ := diagonal_mass hε
  refine ⟨A,hA,fun a C D K H J α ha hw => ?_⟩
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ diagonal a K H J, (C : ℝ)*D := by
      apply sum_le_sum
      intro i hi
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul (joint_coefficient_norm α hw i)
        (rect_trivial C D _ _) (norm_nonneg _) zero_le_one
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right (hd a K H J ha) (by positivity)).trans_eq
      ring
end TwinH2.BFISection8
end
end
/- H2BFISection8ArchSum -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.BFISection8
theorem numerator_over_product (a : ℤ) {K H J : ℕ} {i : Index} (hi : i ∈ carrier K H J) :
    ((indexY a i).natAbs : ℝ)/(indexZ i : ℝ) ≤
      ((a.natAbs : ℝ)*K*H)*((i.2.1.2 : ℝ)⁻¹+(i.2.2.2 : ℝ)⁻¹) := by
  obtain ⟨hk,hk',hh,hj,hh',hj'⟩ := carrier_spec hi
  have h1 : (i.2.1.2 : ℝ) ≠ 0 := by exact_mod_cast (show 0 < i.2.1.2 from hj.1).ne'
  have h2 : (i.2.2.2 : ℝ) ≠ 0 := by exact_mod_cast (show 0 < i.2.2.2 from hj'.1).ne'
  have hZ : 0 < (indexZ i : ℝ) := by exact_mod_cast (index_bounds a hi).1
  apply (div_le_iff₀ hZ).2
  have hn : (indexY a i).natAbs ≤ a.natAbs*K*(H*i.2.2.2+H*i.2.1.2) := by
    simp only [indexY,Int.natAbs_mul,Int.natAbs_natCast]
    apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hk')
    apply (Int.natAbs_add_le ((i.2.1.1 : ℤ)*i.2.2.2) (-((i.2.2.1 : ℤ)*i.2.1.2))).trans
    simp only [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hh.2) (Nat.mul_le_mul_right _ hh'.2)
  apply (by exact_mod_cast hn : ((indexY a i).natAbs : ℝ) ≤
    a.natAbs*K*((H : ℝ)*i.2.2.2+H*i.2.1.2)).trans_eq
  rw [indexZ,Nat.cast_mul]
  field_simp
theorem arch_mass (a : ℤ) (K H J : ℕ) :
    (∑ i ∈ carrier K H J, ((indexY a i).natAbs : ℝ)/(indexZ i : ℝ)) ≤
      2*a.natAbs*(K : ℝ)^2*(H : ℝ)^3*J*(1+Real.log J) := by
  let T := Icc 1 H ×ˢ Icc 1 J
  let w : Short → ℝ := fun u => (u.2 : ℝ)⁻¹
  let B := (a.natAbs : ℝ)*K*H
  let S := ∑ u ∈ T, w u
  have hs : S ≤ (H : ℝ)*(1+Real.log J) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic_prefix J) (Nat.cast_nonneg H))
    simp [S,T,w,sum_product]
  have ht : (T.card : ℝ) = H*(J : ℝ) := by simp [T]
  have h2 : (∑ u ∈ T, ∑ v ∈ T, (w u+w v)) = (T.card : ℝ)*S+(T.card : ℝ)*S := by
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,S]
    rw [← mul_sum]
  apply (sum_le_sum (fun i hi => numerator_over_product a hi)).trans
  calc
    _ = B*((K : ℝ)*((T.card : ℝ)*S+(T.card : ℝ)*S)) := by
      rw [← mul_sum]
      congr 1
      change (∑ i ∈ Icc 1 K ×ˢ (T ×ˢ T), (w i.2.1+w i.2.2)) = _
      simp only [sum_product,h2,sum_const,nsmul_eq_mul,Nat.card_Icc]
      simp
    _ ≤ B*((K : ℝ)*((T.card : ℝ)*((H : ℝ)*(1+Real.log J))+
        (T.card : ℝ)*((H : ℝ)*(1+Real.log J)))) := by dsimp only [B]; gcongr
    _ = _ := by rw [ht]; dsimp [B]; ring
end TwinH2.BFISection8
end
end
/- H2BFISection8Offdiag -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.BFISection8
private def plusMoment (a : ℤ) (K H J : ℕ) : ℝ :=
  ∑ i ∈ carrier K H J, √((indexZ i).gcd (indexY a i).natAbs : ℝ)*√(indexZ i : ℝ)
private def minusMoment (a : ℤ) (K H J : ℕ) : ℝ :=
  ∑ i ∈ carrier K H J, √((indexZ i).gcd (indexY a i).natAbs : ℝ)/√(indexZ i : ℝ)
end TwinH2.BFISection8
end
end
/- H2BFISection8Envelope -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.BFISection8
theorem common_loss (a : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ E : ℝ, 0 < E ∧ ∀ (U : ℝ), 2 ≤ U →
      ∀ (C D K H J : ℕ), 0 < C → 0 < D → 0 < J →
      (C : ℝ) ≤ U → (D : ℝ) ≤ U → (K : ℝ) ≤ U → (H : ℝ) ≤ U → (J : ℝ) ≤ U →
      ((H : ℝ)*J)^δ ≤ E*U^ε ∧
      ((D : ℝ)*(J : ℝ)^2)^δ*((a.natAbs : ℝ)*K*(2*H*J))^δ*(2+(K : ℝ)*H*J)^δ*
        (1+log D) ≤ E*U^ε ∧
      (1+log C)*(1+log D)*(1+log J) ≤ E*U^ε := by
  let δ := ε/10
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨L,hL,hl⟩ := divisors_completion_loss hδ
  let B := (2*(a.natAbs : ℝ))^δ*(3 : ℝ)^δ*L
  let E := 1+B+L^3
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨δ,hδ,E,hE,fun U hU C D K H J hC hD hJ cU dU kU hU' jU => ?_⟩
  have u1 : 1 ≤ U := by linarith
  have u0 := zero_le_one.trans u1
  let t := U^δ
  have t1 : 1 ≤ t := Real.one_le_rpow u1 hδ.le
  have t0 := zero_le_one.trans t1
  have tp (p : ℕ) : (U^p)^δ=t^p := by
    dsimp [t]
    rw [← Real.rpow_natCast_mul u0,← Real.rpow_mul_natCast u0]
    congr 1
    ring
  have t10 : t^10 = U^ε := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast u0]
    congr 1
    dsimp [δ]
    ring
  have logBd (n : ℕ) (hn : 0 < n) (hnU : (n : ℝ) ≤ U) : 1+log n ≤ L*t := by
    have hlog := log_nonneg (show 1 ≤ (n : ℝ) by exact_mod_cast hn)
    have hcard : (1 : ℝ) ≤ n.divisors.card := by
      exact_mod_cast card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩⟩
    apply (show 1+log n ≤ 3+2*log n by linarith).trans
    apply (le_mul_of_one_le_left (by linarith) hcard).trans ((hl n hn).trans _)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hnU hδ.le) hL.le
  have coef1 : ((H : ℝ)*J)^δ ≤ t^2 := by
    rw [← tp,sq]
    exact Real.rpow_le_rpow (by positivity) (mul_le_mul hU' jU (Nat.cast_nonneg _) u0) hδ.le
  have coef2 : ((D : ℝ)*(J : ℝ)^2)^δ ≤ t^3 := by
    rw [← tp]
    apply Real.rpow_le_rpow (by positivity) _ hδ.le
    calc _ ≤ U*U^2 := by gcongr
         _ = _ := by ring
  have coef3 : ((a.natAbs : ℝ)*K*(2*H*J))^δ ≤ (2*(a.natAbs : ℝ))^δ*t^3 := by
    rw [← tp,← Real.mul_rpow (by positivity) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ hδ.le
    calc _ ≤ (a.natAbs : ℝ)*U*(2*U*U) := by gcongr
         _ = _ := by ring
  have coef4 : (2+(K : ℝ)*H*J)^δ ≤ (3 : ℝ)^δ*t^3 := by
    rw [← tp,← Real.mul_rpow (by norm_num) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ hδ.le
    have hp : 1 ≤ U^3 := one_le_pow₀ u1
    calc _ ≤ 2+U*U*U := by gcongr
         _ ≤ _ := by nlinarith
  rw [← t10]
  constructor
  · apply coef1.trans
    apply (pow_le_pow_right₀ t1 (by decide : 2 ≤ 10)).trans
    exact le_mul_of_one_le_left (by positivity) (by dsimp [E]; linarith [pow_nonneg hL.le 3])
  constructor
  · calc
      _ ≤ t^3*((2*(a.natAbs : ℝ))^δ*t^3)*((3 : ℝ)^δ*t^3)*(L*t) := by
        have hlg := log_nonneg (show 1 ≤ (D : ℝ) by exact_mod_cast hD)
        gcongr
        exact logBd D hD dU
      _ = B*t^10 := by dsimp [B]; ring
      _ ≤ _ := by apply mul_le_mul_of_nonneg_right _ (by positivity); dsimp [E]; linarith [pow_nonneg hL.le 3]
  · calc
      _ ≤ (L*t)*(L*t)*(L*t) := by
        have h1 := log_nonneg (show 1 ≤ (C : ℝ) by exact_mod_cast hC)
        have h2 := log_nonneg (show 1 ≤ (D : ℝ) by exact_mod_cast hD)
        have h3 := log_nonneg (show 1 ≤ (J : ℝ) by exact_mod_cast hJ)
        gcongr <;> apply logBd <;> assumption
      _ = L^3*t^3 := by ring
      _ ≤ _ := mul_le_mul (by dsimp [E]; linarith) (pow_le_pow_right₀ t1 (by decide : 3 ≤ 10))
        (by positivity) hE.le
end TwinH2.BFISection8
end
end
/- H2SplitMassBFIGcd -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.BFISection8
private theorem reduced_determinant_dvd {u v : ℕ} (huv : u.Coprime v) (h l : ℕ) :
    u.gcd (((h : ℤ)*v-l*u).natAbs) ∣ h.gcd u := by
  let d := u.gcd (((h : ℤ)*v-l*u).natAbs)
  have hdu : d ∣ u := Nat.gcd_dvd_left _ _
  have hdu' : (d : ℤ) ∣ u := Int.natCast_dvd_natCast.mpr hdu
  have hdt : (d : ℤ) ∣ (h : ℤ)*v-l*u :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
  have hdph : (d : ℤ) ∣ (h : ℤ)*v := by
    simpa only [sub_add_cancel] using dvd_add hdt (dvd_mul_of_dvd_right hdu' (l : ℤ))
  have hdph' : d ∣ h*v := Int.natCast_dvd_natCast.mp (by exact_mod_cast hdph)
  exact Nat.dvd_gcd ((huv.of_dvd_left hdu).dvd_of_dvd_mul_right hdph') hdu
theorem determinant_sqrt_gcd (a : ℤ) (ha : a ≠ 0) (k h l j b : ℕ)
    (hj : 0 < j) (hb : 0 < b) :
    sqrt ((j*b).gcd ((a*(k : ℤ)*((h : ℤ)*b-l*j)).natAbs) : ℝ) ≤
      (a.natAbs : ℝ)*(j.gcd b : ℝ)*(k.gcd (j*b) : ℝ)*(h.gcd j : ℝ)*(l.gcd b : ℝ) := by
  let g := j.gcd b
  let u := j/g
  let v := b/g
  let t : ℤ := (h : ℤ)*v-l*u
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hj
  have hgu : g*u = j := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hgv : g*v = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have huv : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  have hu : u ∣ j := hgu ▸ dvd_mul_left u g
  have hv : v ∣ b := hgv ▸ dvd_mul_left v g
  have h₁ : u.gcd t.natAbs ∣ h.gcd j :=
    (reduced_determinant_dvd huv h l).trans (Nat.gcd_dvd_gcd_of_dvd_right h hu)
  have h₂ : v.gcd t.natAbs ∣ l.gcd b := by
    have ht : (l : ℤ)*u-h*v = -t := by dsimp only [t]; ring
    simpa only [ht,Int.natAbs_neg] using
      (reduced_determinant_dvd huv.symm l h).trans (Nat.gcd_dvd_gcd_of_dvd_right l hv)
  have hprod : (u*v).gcd t.natAbs ∣ h.gcd j * l.gcd b :=
    (Nat.gcd_mul_left_dvd_mul_gcd _ _ _).trans (Nat.mul_dvd_mul h₁ h₂)
  have hk : (u*v).gcd k ∣ k.gcd (j*b) := by
    rw [Nat.gcd_comm]
    exact Nat.gcd_dvd_gcd_of_dvd_right _ (Nat.mul_dvd_mul hu hv)
  let m := a.natAbs * k.gcd (j*b) * (h.gcd j * l.gcd b)
  have hm : (u*v).gcd (a.natAbs*k*t.natAbs) ∣ m := by
    apply (Nat.gcd_mul_right_dvd_mul_gcd _ _ _).trans
    apply Nat.mul_dvd_mul _ hprod
    exact (Nat.gcd_mul_right_dvd_mul_gcd _ _ _).trans
      (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) hk)
  have hd : (g*(u*v)).gcd (a.natAbs*k*t.natAbs) ∣ g*m :=
    (Nat.gcd_mul_left_dvd_mul_gcd _ _ _).trans (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) hm)
  have hjb : j*b = g*(g*(u*v)) := by rw [← hgu,← hgv]; ring
  have hy : a*(k : ℤ)*((h : ℤ)*b-l*j) = (g : ℤ)*(a*k*t) := by
    rw [← hgu,← hgv]
    push_cast
    dsimp only [t]
    ring
  have hD : (j*b).gcd ((a*(k : ℤ)*((h : ℤ)*b-l*j)).natAbs) ∣ (g*m)^2 := by
    rw [hjb,hy,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_mul,
      Int.natAbs_natCast,Nat.gcd_mul_left]
    exact (Nat.mul_dvd_mul_left g hd).trans ⟨m,by ring⟩
  have hmpos : 0 < m := by
    exact Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr ha)
      (Nat.gcd_pos_of_pos_right _ (Nat.mul_pos hj hb))) (Nat.mul_pos
      (Nat.gcd_pos_of_pos_right _ hj) (Nat.gcd_pos_of_pos_right _ hb))
  have hbound := Nat.le_of_dvd (pow_pos (Nat.mul_pos hg hmpos) 2) hD
  have hr : sqrt ((j*b).gcd ((a*(k : ℤ)*((h : ℤ)*b-l*j)).natAbs) : ℝ) ≤
      ((g*m : ℕ) : ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨Nat.cast_nonneg _,by exact_mod_cast hbound⟩
  simpa only [m,g,Nat.cast_mul,mul_assoc,mul_comm,mul_left_comm] using hr
theorem gcd_row_Icc (N v : ℕ) (hv : 0 < v) :
    (∑ c ∈ Icc 1 N, (c.gcd v : ℝ)) ≤ (N : ℝ)*(v.divisors.card : ℝ) := by
  have h : Icc 1 N = Ioc 0 N := by ext c; simp only [mem_Icc,mem_Ioc]; omega
  rw [h]
  exact TwinH2.ReciprocalWeil.gcd_mean_Ioc hv.ne' N
end TwinH2.BFISection8
end
end
/- H2SplitMassBFIWeights -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.BFISection8
theorem determinant_fiber (a : ℤ) (ha : a ≠ 0) (K H j b : ℕ)
    (hj : 0 < j) (hb : 0 < b) :
    (∑ k ∈ Icc 1 K, ∑ h ∈ Icc 1 H, ∑ l ∈ Icc 1 H,
      sqrt ((j*b).gcd ((a*(k : ℤ)*((h : ℤ)*b-l*j)).natAbs) : ℝ)) ≤
      (a.natAbs : ℝ)*(j.gcd b : ℝ)*((K : ℝ)*((j*b).divisors.card : ℝ))*
        ((H : ℝ)*(j.divisors.card : ℝ))*((H : ℝ)*(b.divisors.card : ℝ)) := by
  calc
    _ ≤ ∑ k ∈ Icc 1 K, ∑ h ∈ Icc 1 H, ∑ l ∈ Icc 1 H,
        (a.natAbs : ℝ)*(j.gcd b : ℝ)*(k.gcd (j*b) : ℝ)*(h.gcd j : ℝ)*(l.gcd b : ℝ) := by
      gcongr with k _ h _ l _
      exact determinant_sqrt_gcd a ha k h l j b hj hb
    _ = (a.natAbs : ℝ)*(j.gcd b : ℝ)*(∑ k ∈ Icc 1 K, (k.gcd (j*b) : ℝ))*
        (∑ h ∈ Icc 1 H, (h.gcd j : ℝ))*(∑ l ∈ Icc 1 H, (l.gcd b : ℝ)) := by
      simp only [← Finset.mul_sum,← Finset.sum_mul]
    _ ≤ _ := by
      gcongr
      · exact gcd_row_Icc K _ (Nat.mul_pos hj hb)
      · exact gcd_row_Icc H _ hj
      · exact gcd_row_Icc H _ hb
private theorem inv_sqrt_product {j b : ℕ} (hj : 0 < j) (hb : 0 < b) :
    1/sqrt ((j*b : ℕ) : ℝ) ≤ 1/(j : ℝ)+1/(b : ℝ) := by
  have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hmin {u v : ℕ} (hu : 0 < (u : ℝ)) (huv : u ≤ v) :
      1/sqrt ((u*v : ℕ) : ℝ) ≤ 1/(u : ℝ) := by
    apply one_div_le_one_div_of_le hu
    rw [Nat.cast_mul]
    calc (u : ℝ) = sqrt ((u : ℝ)*(u : ℝ)) := (Real.sqrt_mul_self hu.le).symm
         _ ≤ _ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr huv) hu.le)
  rcases le_total j b with h | h
  · exact (hmin hj' h).trans (le_add_of_nonneg_right (by positivity))
  · rw [Nat.mul_comm]
    exact (hmin hb' h).trans (le_add_of_nonneg_left (by positivity))
theorem denominator_weight_bounds (J : ℕ) (T : ℝ) (hJ : 0 < J) (hT : 1 ≤ T)
    (hdiv : ∀ j ∈ Icc 1 J, (j.divisors.card : ℝ) ≤ T) (hlog : 1+log J ≤ T) :
    (∑ j ∈ Icc 1 J, ∑ b ∈ Icc 1 J, (j.gcd b : ℝ)*sqrt ((j*b : ℕ) : ℝ)) ≤
        2*T^2*(J : ℝ)^3 ∧
    (∑ j ∈ Icc 1 J, ∑ b ∈ Icc 1 J, (j.gcd b : ℝ)/sqrt ((j*b : ℕ) : ℝ)) ≤
        2*T^2*(J : ℝ) := by
  have hT₀ : 0 ≤ T := by linarith
  have hrow (j : ℕ) (hj : j ∈ Icc 1 J) : (∑ b ∈ Icc 1 J, (j.gcd b : ℝ)) ≤ J*T := by
    have r := (gcd_row_Icc J j (mem_Icc.mp hj).1).trans
      (mul_le_mul_of_nonneg_left (hdiv j hj) (Nat.cast_nonneg _))
    simpa only [Nat.gcd_comm] using r
  have hj' : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
  have hone : T ≤ 2*T^2 := by nlinarith only [mul_nonneg hT₀ (sub_nonneg.mpr hT), hT₀]
  constructor
  · calc
      _ ≤ ∑ j ∈ Icc 1 J, (∑ b ∈ Icc 1 J, (j.gcd b : ℝ))*(J : ℝ) := by
        apply sum_le_sum
        intro j hj
        rw [sum_mul]
        apply sum_le_sum
        intro b hb
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply Real.sqrt_le_iff.mpr
        refine ⟨hj',?_⟩
        rw [Nat.cast_mul,sq]
        exact mul_le_mul (Nat.cast_le.mpr (mem_Icc.mp hj).2)
          (Nat.cast_le.mpr (mem_Icc.mp hb).2) (Nat.cast_nonneg _) hj'
      _ ≤ ∑ _j ∈ Icc 1 J, (J*T)*(J : ℝ) := by
        exact sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right (hrow j hj) hj')
      _ = T*(J : ℝ)^3 := by simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hone (by positivity)
  · have hs : (∑ j ∈ Icc 1 J, ∑ b ∈ Icc 1 J, (1/(j : ℝ))*(j.gcd b : ℝ)) ≤
        J*T*T := by
      calc
        _ ≤ ∑ j ∈ Icc 1 J, (1/(j : ℝ))*(J*T) := by
          apply sum_le_sum
          intro j hj
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hrow j hj) (by positivity)
        _ = (∑ j ∈ Icc 1 J, 1/(j : ℝ))*(J*T) := (sum_mul ..).symm
        _ ≤ T*(J*T) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hj' hT₀)
          apply le_trans _ hlog
          simpa [harmonic_eq_sum_Icc,one_div] using harmonic_le_one_add_log J
        _ = _ := by ring
    have hs' : (∑ j ∈ Icc 1 J, ∑ b ∈ Icc 1 J, (1/(b : ℝ))*(j.gcd b : ℝ)) ≤
        J*T*T := by
      rw [sum_comm]
      simpa only [Nat.gcd_comm] using hs
    calc
      _ ≤ ∑ j ∈ Icc 1 J, ∑ b ∈ Icc 1 J,
          ((1/(j : ℝ))*(j.gcd b : ℝ)+(1/(b : ℝ))*(j.gcd b : ℝ)) := by
        apply sum_le_sum
        intro j hj
        apply sum_le_sum
        intro b hb
        calc _ = (1/sqrt ((j*b : ℕ) : ℝ))*(j.gcd b : ℝ) := by ring
             _ ≤ _ := by
               rw [← add_mul]
               exact mul_le_mul_of_nonneg_right
                 (inv_sqrt_product (mem_Icc.mp hj).1 (mem_Icc.mp hb).1) (Nat.cast_nonneg _)
      _ ≤ J*T*T+J*T*T := by simpa only [sum_add_distrib] using add_le_add hs hs'
      _ = _ := by ring
end TwinH2.BFISection8
end
end
/- H2SplitMassBFIIndex -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.BFISection8
theorem carrier_sum_fibers (K H J : ℕ) (f : Index → ℝ) :
    (∑ i ∈ carrier K H J, f i) =
      ∑ j ∈ Icc 1 J, ∑ b ∈ Icc 1 J, ∑ k ∈ Icc 1 K, ∑ h ∈ Icc 1 H, ∑ l ∈ Icc 1 H,
        f (k,(h,j),(l,b)) := by
  simp only [carrier,Finset.sum_product]
  simp_rw [sum_comm (s:=Icc 1 H) (t:=Icc 1 J)]
  simp_rw [sum_comm (s:=Icc 1 K) (t:=Icc 1 J)]
theorem denominator_divisor_envelope {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ, 0 < J → ∃ T : ℝ, 1 ≤ T ∧
      (∀ n : ℕ, 0 < n → n ≤ J^2 → (n.divisors.card : ℝ) ≤ T) ∧
      1+log J ≤ T ∧ T^5 = C^5*(J : ℝ)^ε := by
  obtain ⟨C,hC,hcompletion⟩ := divisors_completion_loss (ε:=ε/10) (by linarith)
  refine ⟨C,hC,?_⟩
  intro J hJ
  let T := C*(J : ℝ)^(ε/5)
  have hJ' : 1 ≤ (J : ℝ) := by exact_mod_cast hJ
  have hJ₀ : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
  have hJs : J ≤ J^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hJ
  have hbase {n : ℕ} (hn : 0 < n) (hnJ : n ≤ J^2) :
      (n.divisors.card : ℝ)*(3+2*log n) ≤ T := by
    refine (hcompletion n hn).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    calc
      (n : ℝ)^(ε/10) ≤ ((J : ℝ)^2)^(ε/10) :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hnJ) (by linarith)
      _ = (J : ℝ)^(ε/5) := by
        rw [← Real.rpow_natCast_mul hJ₀]
        congr 1
        push_cast
        ring
  have ht (n : ℕ) (hn : 0 < n) (hnJ : n ≤ J^2) : (n.divisors.card : ℝ) ≤ T := by
    have hnlog : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith : 1 ≤ 3+2*log n)).trans
      (hbase hn hnJ)
  have hcard : (1 : ℝ) ≤ J.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd J,hJ.ne'⟩⟩
  have hlog : 1+log J ≤ T := by
    have hl := log_nonneg hJ'
    apply le_trans _ (hbase hJ hJs)
    exact (show 1+log J ≤ 3+2*log J by linarith).trans
      (le_mul_of_one_le_left (by linarith) hcard)
  have hT : 1 ≤ T := hcard.trans (ht _ hJ hJs)
  have hTK : T^5 = C^5*(J : ℝ)^ε := by
    dsimp only [T]
    rw [mul_pow,← Real.rpow_mul_natCast hJ₀]
    congr 2
    push_cast
    ring
  exact ⟨T,hT,ht,hlog,hTK⟩
end TwinH2.BFISection8
end
end
/- H2SplitMassBFIAverage -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.BFISection8
theorem determinant_carrier_weight (a : ℤ) (ha : a ≠ 0) (K H J : ℕ) {T : ℝ}
    (hT : 0 ≤ T) (hJ : 0 < J)
    (ht : ∀ n : ℕ, 0 < n → n ≤ J^2 → (n.divisors.card : ℝ) ≤ T)
    (w : ℕ → ℕ → ℝ) (hw : ∀ j b, 0 ≤ w j b) :
    (∑ i ∈ carrier K H J, sqrt ((indexZ i).gcd (indexY a i).natAbs : ℝ)*
        w i.2.1.2 i.2.2.2) ≤ (a.natAbs : ℝ)*K*(H : ℝ)^2*T^3*
      (∑ j ∈ Icc 1 J, ∑ b ∈ Icc 1 J, (j.gcd b : ℝ)*w j b) := by
  have hJs : J ≤ J^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hJ
  rw [carrier_sum_fibers]
  calc
    _ = ∑ j ∈ Icc 1 J, ∑ b ∈ Icc 1 J, (∑ k ∈ Icc 1 K, ∑ h ∈ Icc 1 H, ∑ l ∈ Icc 1 H,
        sqrt ((j*b).gcd ((a*(k : ℤ)*((h : ℤ)*b-l*j)).natAbs) : ℝ))*w j b := by
      simp only [indexY,indexZ,sum_mul]
    _ ≤ ∑ j ∈ Icc 1 J, ∑ b ∈ Icc 1 J,
        ((a.natAbs : ℝ)*K*(H : ℝ)^2*T^3)*((j.gcd b : ℝ)*w j b) := by
      apply sum_le_sum
      intro j hj
      apply sum_le_sum
      intro b hb
      obtain ⟨hj₀,hj₁⟩ := mem_Icc.mp hj
      obtain ⟨hb₀,hb₁⟩ := mem_Icc.mp hb
      have hJB : j*b ≤ J^2 := (Nat.mul_le_mul hj₁ hb₁).trans_eq (sq J).symm
      have hk := ht _ (Nat.mul_pos hj₀ hb₀) hJB
      have hh := ht j hj₀ (hj₁.trans hJs)
      have hl := ht b hb₀ (hb₁.trans hJs)
      have hw' := hw j b
      calc
        _ ≤ (a.natAbs : ℝ)*(j.gcd b : ℝ)*((K : ℝ)*((j*b).divisors.card : ℝ))*
            ((H : ℝ)*(j.divisors.card : ℝ))*((H : ℝ)*(b.divisors.card : ℝ))*w j b :=
          mul_le_mul_of_nonneg_right (determinant_fiber a ha K H j b hj₀ hb₀) hw'
        _ ≤ (a.natAbs : ℝ)*(j.gcd b : ℝ)*(K*T)*(H*T)*(H*T)*w j b := by gcongr
        _ = _ := by ring
    _ = _ := by simp only [mul_sum]
theorem gcd_weighted_means (a : ℤ) (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ K H J : ℕ, 0 < K → 0 < H → 0 < J →
      (∑ i ∈ carrier K H J, sqrt ((indexZ i).gcd (indexY a i).natAbs : ℝ)*
        sqrt (indexZ i : ℝ)) ≤ A*(2+(K : ℝ)*H*J)^ε*K*(H : ℝ)^2*(J : ℝ)^3 ∧
      (∑ i ∈ carrier K H J, sqrt ((indexZ i).gcd (indexY a i).natAbs : ℝ)/
        sqrt (indexZ i : ℝ)) ≤ A*(2+(K : ℝ)*H*J)^ε*K*(H : ℝ)^2*(J : ℝ) := by
  obtain ⟨C,hC,hscale⟩ := denominator_divisor_envelope hε
  have ha' : 0 < (a.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr ha)
  refine ⟨2*(a.natAbs : ℝ)*C^5,by positivity,?_⟩
  intro K H J hK hH hJ
  obtain ⟨T,hT,ht,hlog,hTK⟩ := hscale J hJ
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  have hJ₀ : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
  have hJs : J ≤ J^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hJ
  have hcoef : 0 ≤ (a.natAbs : ℝ)*K*(H : ℝ)^2*T^3 := by positivity
  obtain ⟨hp,hm⟩ := denominator_weight_bounds J T hJ hT
    (fun n hn => ht n (mem_Icc.mp hn).1 ((mem_Icc.mp hn).2.trans hJs)) hlog
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hKH : (1 : ℝ) ≤ K*(H : ℝ) := hH'.trans (le_mul_of_one_le_left (Nat.cast_nonneg H) hK')
  have hwide : (J : ℝ)^ε ≤ (2+(K : ℝ)*H*J)^ε := by
    apply rpow_le_rpow hJ₀ _ hε.le
    have hm' := le_mul_of_one_le_left hJ₀ hKH
    linarith
  have hfinish (p : ℕ) :
      (a.natAbs : ℝ)*K*(H : ℝ)^2*T^3*(2*T^2*(J : ℝ)^p) ≤
      (2*(a.natAbs : ℝ)*C^5)*(2+(K : ℝ)*H*J)^ε*K*(H : ℝ)^2*(J : ℝ)^p := by
    calc
      _ = 2*(a.natAbs : ℝ)*T^5*K*(H : ℝ)^2*(J : ℝ)^p := by ring
      _ = (2*(a.natAbs : ℝ)*C^5)*(J : ℝ)^ε*K*(H : ℝ)^2*(J : ℝ)^p := by rw [hTK]; ring
      _ ≤ _ := by gcongr
  constructor
  · exact (determinant_carrier_weight a ha K H J hT₀ hJ ht
      (fun j b => sqrt ((j*b : ℕ) : ℝ)) (fun _ _ => sqrt_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left hp hcoef).trans (hfinish 3))
  · have h := (determinant_carrier_weight a ha K H J hT₀ hJ ht
      (fun j b => 1/sqrt ((j*b : ℕ) : ℝ)) (fun _ _ => by positivity))
    simpa only [indexZ,one_div,div_eq_mul_inv,one_mul,pow_one] using
      h.trans ((mul_le_mul_of_nonneg_left (by simpa only [one_div,div_eq_mul_inv,one_mul] using hm)
        hcoef).trans (by simpa only [pow_one] using hfinish 1))
end TwinH2.BFISection8
end
end
/- H2BFISection8Energy -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.BFISection8
private def fourTerms (C D K H J : ℝ) : ℝ :=
  C*D*K*H*J+K*H^2*(D*√D)*J^3+K*H^2*(C*√D)*J+K^2*H^3*J
end TwinH2.BFISection8
end
end
/- H2BFISection80541 -/
section
noncomputable section
open Real Finset
open scoped BigOperators Classical
namespace TwinH2.BFISection8
theorem energy_empty (a : ℤ) (C D K H J : ℕ) (α : ℕ → ℕ → ℂ)
    (he : C=0 ∨ D=0 ∨ K=0 ∨ H=0 ∨ J=0) : energy a C D K H J α = 0 := by
  rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [energy]
end TwinH2.BFISection8
end
end
/- H2SplitBFIOuter -/
section
noncomputable section
open Finset Filter
open scoped BigOperators Classical
namespace TwinH2.BFISection8
private structure ShiftRow where
  p : ℕ
  s : ℕ
  d : ℕ
  r : ℕ
  k : ℕ
deriving DecidableEq

private theorem ShiftRow.ext {x y : ShiftRow} (hp : x.p = y.p) (hs : x.s = y.s)
    (hd : x.d = y.d) (hr : x.r = y.r) (hk : x.k = y.k) : x = y := by
  cases x
  cases y
  simp only [ShiftRow.mk.injEq]
  exact ⟨hp,hs,hd,hr,hk⟩

private def shiftAt (forward : Bool) (t : ℕ) (x : ShiftRow) : Prop :=
  if forward then x.d = x.p+x.r*(t*x.k) else x.p = x.d+x.r*(t*x.k)
private def bfiRowValue (A : ℤ) (H J : ℕ) (α : ℕ → ℕ → ℂ) (c d k : ℕ) : ℂ :=
  ∑ y ∈ Icc 1 H ×ˢ Icc 1 J, α y.1 y.2 * atom A c d k y
theorem shift_rows_card (O : Finset ShiftRow) (t : ℕ) (forward : Bool)
    (P U V B : Finset ℕ) (hO : ∀ x ∈ O, x.p ∈ P ∧ x.s ∈ U ∧ x.r ∈ V ∧ x.k ∈ B ∧
      shiftAt forward t x) :
    O.card ≤ P.card*U.card*(V.card*B.card) := by
  let F := fun x : ShiftRow => ((x.p,x.s),(x.r,x.k))
  have hinj : Set.InjOn F O := by
    intro x hx y hy he
    obtain ⟨hp,hs⟩ := Prod.mk.inj (congrArg Prod.fst he)
    obtain ⟨hr,hk⟩ := Prod.mk.inj (congrArg Prod.snd he)
    change x.p=y.p at hp
    change x.s=y.s at hs
    change x.r=y.r at hr
    change x.k=y.k at hk
    obtain ⟨_,_,_,_,hx'⟩ := hO x hx
    obtain ⟨_,_,_,_,hy'⟩ := hO y hy
    unfold shiftAt at hx' hy'
    rw [← hp,← hr,← hk] at hy'
    have hd : x.d=y.d := by
      cases forward <;> simp only [Bool.false_eq_true,if_false,if_true] at hx' hy' <;> omega
    exact ShiftRow.ext hp hs hd hr hk
  have hsub : O.image F ⊆ (P ×ˢ U) ×ˢ (V ×ˢ B) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hp,hs,hr,hk,_⟩ := hO x hx
    exact mem_product.mpr ⟨mem_product.mpr ⟨hp,hs⟩,mem_product.mpr ⟨hr,hk⟩⟩
  calc
    _ = (O.image F).card := (card_image_of_injOn hinj).symm
    _ ≤ _ := (card_le_card hsub).trans_eq (by simp only [card_product])
end TwinH2.BFISection8
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWPhase -/
section
noncomputable section
open scoped FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
/-- Integer congruences give equal normalized phases, also for modulus one. -/
theorem wPhase_circle_eq_of_modEq {m : ℕ} (hm : 0 < m) {x y : ℤ}
    (h : Int.ModEq m x y) :
    (((x : ℝ) / m : ℝ) : UnitAddCircle) = ((y : ℝ) / m : ℝ) := by
  obtain ⟨z, hz⟩ := h.dvd
  apply sub_eq_zero.mp
  rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨-z, ?_⟩
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hz' : (y : ℝ) - x = m * (z : ℝ) := by exact_mod_cast hz
  simp only [zsmul_eq_mul, Int.cast_neg, mul_one]
  field_simp
  nlinarith
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- H2BFISeparatedFourier -/
section
noncomputable section
open MeasureTheory Real
open scoped BigOperators Classical FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
private theorem integral_affine_div (g : ℝ → ℂ) {D M : ℝ} (hD : 0<D) (hM : 0<M)
    (T : ℝ) :
    (∫ ξ : ℝ, g ((D*ξ+T)/M)) = (M/D) • ∫ x : ℝ, g x := by
  have harg (ξ : ℝ) : (D*ξ+T)/M = (ξ+T/D)/(M/D) := by
    field_simp
  calc
    _ = ∫ ξ : ℝ, g ((ξ+T/D)/(M/D)) := by simp only [harg]
    _ = ∫ ξ : ℝ, g (ξ/(M/D)) := integral_add_right_eq_self (fun x : ℝ => g (x/(M/D))) _
    _ = _ := by simpa only [abs_of_pos (div_pos hM hD)] using
                  Measure.integral_comp_div g (M/D)
theorem dyadicFourier_smallPhase_separated {D j M : ℝ} (hD : 0<D) (hj : 0<j)
    (hM : 0<M) (T : ℝ) (h : ℤ) :
    (M/(D*j)) • (𝓕 dyadicCutoffSchwartz) ((M/(D*j))*(h : ℝ)) *
      fourier h ((T/(D*j) : ℝ) : UnitAddCircle) =
    (1/j : ℝ) • ∫ ξ : ℝ, dyadicCutoffSchwartz ((D*ξ+T)/M) *
      fourier h ((-ξ/j : ℝ) : UnitAddCircle) := by
  let E (x : ℝ) := Real.fourierChar (-(x*((M/(D*j))*(h : ℝ)))) • dyadicCutoffSchwartz x
  let A := fourier h ((T/(D*j) : ℝ) : UnitAddCircle)
  have hphase (ξ : ℝ) :
      (Real.fourierChar (-(((D*ξ+T)/M)*((M/(D*j))*(h : ℝ)))) : ℂ) * A =
        fourier h ((-ξ/j : ℝ) : UnitAddCircle) := by
    dsimp only [A]
    rw [Real.fourierChar_apply,fourier_coe_apply,fourier_coe_apply,← Complex.exp_add]
    congr 1
    push_cast
    have h₁ : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    have h₂ : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    have h₃ : (j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
    field_simp [h₁,h₂,h₃]
    ring
  have hchange : (∫ ξ : ℝ, dyadicCutoffSchwartz ((D*ξ+T)/M) *
      fourier h ((-ξ/j : ℝ) : UnitAddCircle)) = (M/D) • ((∫ x : ℝ, E x)*A) := by
    calc
      _ = ∫ ξ : ℝ, (fun x : ℝ => E x*A) ((D*ξ+T)/M) := by
        apply integral_congr_ae
        filter_upwards with ξ
        rw [← hphase]
        simp only [E,Circle.smul_def,smul_eq_mul]
        ring
      _ = (M/D) • ∫ x : ℝ, E x*A := integral_affine_div (fun x => E x*A) hD hM T
      _ = _ := by rw [integral_mul_const]
  rw [hchange,SchwartzMap.fourier_coe,Real.fourier_real_eq]
  change ((M/(D*j)) • (∫ x : ℝ, E x))*A = (1/j : ℝ) • ((M/D) • ((∫ x : ℝ, E x)*A))
  rw [smul_smul,show (1/j)*(M/D)=M/(D*j) by ring,smul_mul_assoc]
end TwinH2.Linnik
end
end
/- H2BFISeparatedCutoff -/
section
noncomputable section
open Set MeasureTheory Real
open scoped FourierTransform Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
private def separatedCutoff (D M T ξ : ℝ) : ℂ :=
  dyadicCutoffSchwartz ((D*ξ+T)/M)
theorem separatedCutoff_continuous (D M T : ℝ) : Continuous (separatedCutoff D M T) :=
  dyadicCutoffSchwartz.continuous.comp
    (((continuous_const.mul continuous_id).add continuous_const).div_const _)
theorem norm_separatedCutoff_le (D M T ξ : ℝ) : ‖separatedCutoff D M T ξ‖ ≤ 1 := by
  simpa [separatedCutoff,dyadicCutoffSchwartz_apply,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (dyadicCutoff_nonneg _)] using dyadicCutoff_le_one ((D*ξ+T)/M)
theorem separatedCutoff_tsupport_subset {D M : ℝ} (hD : 0<D) (hM : 0<M) (T : ℝ) :
    tsupport (separatedCutoff D M T) ⊆ Icc ((M/2-T)/D) ((5*M/2-T)/D) := by
  apply closure_minimal _ isClosed_Icc
  intro ξ hξ
  change separatedCutoff D M T ξ ≠ 0 at hξ
  have hz : (D*ξ+T)/M ∈ tsupport (dyadicBump : ℝ → ℝ) := by
    apply subset_closure
    change dyadicCutoff ((D*ξ+T)/M) ≠ 0
    intro h
    apply hξ
    simp [separatedCutoff,dyadicCutoffSchwartz_apply,h]
  rw [dyadicBump.tsupport_eq] at hz
  change |(D*ξ+T)/M-3/2| ≤ 1 at hz
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  have hlow := (le_div_iff₀ hM).mp (show 1/2 ≤ (D*ξ+T)/M by linarith)
  have hupp := (div_le_iff₀ hM).mp (show (D*ξ+T)/M ≤ 5/2 by linarith)
  exact ⟨(div_le_iff₀ hD).mpr (by linarith), (le_div_iff₀ hD).mpr (by linarith)⟩
theorem separatedCutoff_mul_integrable {D M : ℝ} (hD : 0<D) (hM : 0<M) (T : ℝ)
    {g : ℝ → ℂ} (hg : Continuous g) :
    Integrable (fun ξ => separatedCutoff D M T ξ*g ξ) := by
  apply ((separatedCutoff_continuous D M T).mul hg).integrable_of_hasCompactSupport
  have hcompact : IsCompact (Icc ((M/2-T)/D) ((5*M/2-T)/D)) := isCompact_Icc
  apply hcompact.of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro ξ hξ
  apply separatedCutoff_tsupport_subset hD hM T
  apply subset_closure
  change separatedCutoff D M T ξ ≠ 0
  intro hz
  exact hξ (by simp [hz])
end TwinH2.Linnik
end
end
/- H2SplitDistributionBFIAtom -/
section
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open TwinH2.PrimeConditions TwinH2.Dispersion TwinH2.BFISection8
namespace TwinH2.Linnik
private def rowSign (forward : Bool) : ℤ := if forward then 1 else -1
private def signedAtomParameter (forward positiveFrequency : Bool) : ℤ :=
  -2*rowSign forward*rowSign positiveFrequency
theorem signedAtomParameter_values (forward positiveFrequency : Bool) :
    signedAtomParameter forward positiveFrequency = -2 ∨
      signedAtomParameter forward positiveFrequency = 2 := by
  cases forward <;> cases positiveFrequency <;> decide
theorem row_shift_difference {r t p d s k : ℕ} (forward : Bool)
    (hm : shiftAt forward t ⟨p,s,d,r,k⟩) :
    (d:ℤ)-p = ((r*t:ℕ):ℤ)*(rowSign forward*(k:ℤ)) := by
  cases forward
  · change p=d+r*(t*k) at hm
    rw [hm]
    simp only [rowSign,Bool.false_eq_true,if_false,Nat.cast_add,Nat.cast_mul]
    ring
  · change d=p+r*(t*k) at hm
    rw [hm]
    simp only [rowSign,if_true,Nat.cast_add,Nat.cast_mul]
    ring
theorem reduced_gcd_eq_iff {t j s : ℕ} (ht : 0<t) :
    (t*j).gcd (t*s)=t ↔ j.Coprime s := by
  rw [Nat.gcd_mul_left]
  change t*(j.gcd s)=t ↔ j.gcd s=1
  exact ⟨fun h => Nat.eq_of_mul_eq_mul_left ht (h.trans (Nat.mul_one t).symm),
    fun h => by rw [h,Nat.mul_one]⟩
end TwinH2.Linnik
end
end
/- H2BFISeparatedGrid -/
section
noncomputable section
open MeasureTheory Real Finset
open scoped BigOperators Classical FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
private def separatedAlpha (f : ℕ → ℂ) (t : ℕ) (Q ξ : ℝ) (h : ℤ) (j : ℕ) : ℂ :=
  f (t*j)*((Q/(j : ℝ) : ℝ) : ℂ)*fourier h ((-ξ/(j : ℝ) : ℝ) : UnitAddCircle)
theorem separatedAlpha_norm (f : ℕ → ℂ) (t : ℕ) {Q : ℝ} (hQ : 0≤Q)
    (ξ : ℝ) (h : ℤ) (j : ℕ) :
    ‖separatedAlpha f t Q ξ h j‖=‖f (t*j)‖*(Q/(j : ℝ)) := by
  simp only [separatedAlpha,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hQ (Nat.cast_nonneg _)),fourier_apply,Circle.norm_coe,mul_one]
theorem separatedAlpha_norm_le_one (f : ℕ → ℂ) (t : ℕ) {Q : ℝ} (hQ : 0<Q)
    (ξ : ℝ) (h : ℤ) (j : ℕ) (hj : Q≤j) (hf : ‖f (t*j)‖≤1) :
    ‖separatedAlpha f t Q ξ h j‖≤1 := by
  rw [separatedAlpha_norm f t hQ.le]
  calc
    _ ≤ 1*(Q/(j : ℝ)) := mul_le_mul_of_nonneg_right hf (by positivity)
    _ ≤ 1 := by simpa using (div_le_one (lt_of_lt_of_le hQ hj)).mpr hj
private theorem separatedAlpha_continuous (f : ℕ → ℂ) (t : ℕ) (Q : ℝ) (h : ℤ) (j : ℕ) :
    Continuous (fun ξ : ℝ => separatedAlpha f t Q ξ h j) := by
  unfold separatedAlpha
  simp_rw [fourier_coe_apply]
  fun_prop
theorem separated_weighted_grid (f : ℕ → ℂ) (t : ℕ) {D M Q : ℝ}
    (hD : 0<D) (hM : 0<M) (hQ : 0<Q) (T : ℝ) (J : Finset ℕ) (H : ℕ → Finset ℤ)
    (hj : ∀ j ∈ J, 0<j) (ρ : ℕ → ℤ → ℂ) :
    (∑ j ∈ J, ∑ h ∈ H j, f (t*j)*
      ((1/(j : ℝ)) • ∫ ξ : ℝ, separatedCutoff D M T ξ *
        fourier h ((-ξ/(j : ℝ) : ℝ) : UnitAddCircle)) * ρ j h) =
    ((1/Q : ℝ) : ℂ) * ∫ ξ : ℝ, separatedCutoff D M T ξ *
      (∑ j ∈ J, ∑ h ∈ H j, separatedAlpha f t Q ξ h j * ρ j h) := by
  let G (j : ℕ) (h : ℤ) (ξ : ℝ) := separatedCutoff D M T ξ *
    (separatedAlpha f t Q ξ h j * ρ j h)
  have hG (j : ℕ) (h : ℤ) : Integrable (G j h) :=
    separatedCutoff_mul_integrable hD hM T
      ((separatedAlpha_continuous f t Q h j).mul continuous_const)
  have hsum : (∫ ξ : ℝ, ∑ j ∈ J, ∑ h ∈ H j, G j h ξ) =
      ∑ j ∈ J, ∑ h ∈ H j, ∫ ξ : ℝ, G j h ξ := by
    rw [integral_finsetSum J (fun j _ => integrable_finsetSum (H j) (fun h _ => hG j h))]
    exact sum_congr rfl (fun j _ => integral_finsetSum (H j) (fun h _ => hG j h))
  calc
    _ = ∑ j ∈ J, ∑ h ∈ H j, ((1/Q : ℝ) : ℂ) * (∫ ξ : ℝ, G j h ξ) := by
      apply sum_congr rfl
      intro j hJ
      apply sum_congr rfl
      intro h _
      have he : (∫ ξ : ℝ, G j h ξ) =
          (∫ ξ : ℝ, separatedCutoff D M T ξ * fourier h ((-ξ/(j : ℝ) : ℝ) : UnitAddCircle)) *
            (f (t*j)*((Q/(j : ℝ) : ℝ) : ℂ)*ρ j h) := by
        rw [← integral_mul_const]
        apply integral_congr_ae
        filter_upwards with ξ
        dsimp only [G,separatedAlpha]
        ring
      rw [he,Complex.real_smul]
      push_cast
      have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
      have hjc : (j : ℂ) ≠ 0 := by exact_mod_cast (hj j hJ).ne'
      field_simp [hQc,hjc]
    _ = ((1/Q : ℝ) : ℂ) * (∑ j ∈ J, ∑ h ∈ H j, ∫ ξ : ℝ, G j h ξ) := by
      simp only [mul_sum]
    _ = _ := by
      rw [← hsum]
      congr 1
      apply integral_congr_ae
      filter_upwards with ξ
      simp only [G,mul_sum]
end TwinH2.Linnik
end
end
/- H2SplitDistributionBFIReindex -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
namespace TwinH2.BFISection8
private abbrev PhysicalRowIndex := (ℕ × ℕ) × (ℕ × ℕ)
private def physicalShiftGuard (forward : Bool) (t r p d : ℕ) : Prop :=
  (if forward then p<d else d<p) ∧ Nat.ModEq (r*t) p d
private def physicalShiftRow (forward : Bool) (t : ℕ) (z : PhysicalRowIndex) : ShiftRow :=
  let r := z.1.1
  let s := z.1.2
  let p := z.2.1
  let d := z.2.2
  ⟨p,s,d,r,(if forward then d-p else p-d)/(r*t)⟩
private def physicalShiftRows (forward : Bool) (t : ℕ) (V U P : Finset ℕ) : Finset ShiftRow :=
  (((V ×ˢ U) ×ˢ (P ×ˢ P)).filter
    (fun z => physicalShiftGuard forward t z.1.1 z.2.1 z.2.2)).image (physicalShiftRow forward t)
private theorem physicalShiftRow_injective (forward : Bool) (t : ℕ) :
    Function.Injective (physicalShiftRow forward t) := by
  intro x y he
  exact Prod.ext (Prod.ext (congrArg ShiftRow.r he) (congrArg ShiftRow.s he))
    (Prod.ext (congrArg ShiftRow.p he) (congrArg ShiftRow.d he))
theorem physical_shift_sum_reindex (forward : Bool) (t : ℕ) (V U P : Finset ℕ)
    (F : ShiftRow → ℂ) :
    (∑ r ∈ V, ∑ s ∈ U, ∑ p ∈ P, ∑ d ∈ P,
      if physicalShiftGuard forward t r p d then F (physicalShiftRow forward t ((r,s),(p,d))) else 0) =
    ∑ x ∈ physicalShiftRows forward t V U P, F x := by
  unfold physicalShiftRows
  rw [sum_image (physicalShiftRow_injective forward t).injOn,sum_filter]
  simp only [sum_product]
private theorem modEq_positive_shift {m p d : ℕ} (hm : 0 < m)
    (hd : p<d) (hmod : Nat.ModEq m p d) :
    0<(d-p)/m ∧ d=p+m*((d-p)/m) := by
  have hdiv := (Nat.modEq_iff_dvd' hd.le).mp hmod
  have he := Nat.mul_div_cancel' hdiv
  exact ⟨Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hd) hdiv) hm,by omega⟩
theorem physical_shift_rows_spec (forward : Bool) (t : ℕ) (ht : 0<t)
    (V U P : Finset ℕ) (hV : ∀ r∈V, 0<r) {x : ShiftRow}
    (hx : x∈physicalShiftRows forward t V U P) :
    x.r∈V ∧ x.s∈U ∧ x.p∈P ∧ x.d∈P ∧ 0<x.k ∧ shiftAt forward t x := by
  obtain ⟨⟨⟨r,s⟩,p,d⟩,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨hprod,hguard⟩ := mem_filter.mp hz
  obtain ⟨h₁,h₂⟩ := mem_product.mp hprod
  obtain ⟨hr,hs⟩ := mem_product.mp h₁
  obtain ⟨hp,hd⟩ := mem_product.mp h₂
  refine ⟨hr,hs,hp,hd,?_⟩
  have hrt := Nat.mul_pos (hV r hr) ht
  obtain ⟨hdir,hm⟩ := hguard
  cases forward
  · change d<p at hdir
    change 0<(p-d)/(r*t) ∧ p=d+r*(t*((p-d)/(r*t)))
    simpa only [Nat.mul_assoc] using modEq_positive_shift hrt hdir hm.symm
  · change p<d at hdir
    change 0<(d-p)/(r*t) ∧ d=p+r*(t*((d-p)/(r*t)))
    simpa only [Nat.mul_assoc] using modEq_positive_shift hrt hdir hm
end TwinH2.BFISection8
end
end
/- H2SplitBFIBoxSum -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.Linnik
private abbrev BoxKernel := ℕ → ℕ → ℕ → ℕ → ℕ → ℂ
private def bfiCellSum (P U V : Finset ℕ) (F : BoxKernel) : ℂ :=
  ∑ r ∈ V, ∑ i ∈ U, ∑ j ∈ U, ∑ p ∈ P, ∑ n ∈ P, F r i j p n
end TwinH2.Linnik
end
end
/- H2SplitDistributionBFIGcdRows -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.BFISection8
namespace TwinH2.Linnik
private def reducedGcdAxis (t : ℕ) (U : Finset ℕ) : Finset ℕ :=
  (U.filter (t ∣ ·)).image (·/t)
theorem mem_reducedGcdAxis {t j : ℕ} (ht : 0<t) (U : Finset ℕ) :
    j∈reducedGcdAxis t U ↔ t*j∈U := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨hm,hd⟩ := mem_filter.mp hi
    rwa [Nat.mul_div_cancel' hd]
  · intro h
    exact mem_image.mpr ⟨t*j,mem_filter.mpr ⟨h,dvd_mul_right ..⟩,Nat.mul_div_cancel_left j ht⟩
private theorem sum_divisible_to_axis (t : ℕ) (_ht : 0<t) (U : Finset ℕ) (f : ℕ → ℂ) :
    (∑ i ∈ U, if t∣i then f i else 0) = ∑ j ∈ reducedGcdAxis t U, f (t*j) := by
  let T := U.filter (t∣·)
  have hinj : Set.InjOn (fun i : ℕ => i/t) T := by
    intro i hi b hb he
    exact (Nat.mul_div_cancel' (mem_filter.mp hi).2).symm.trans
      ((congrArg (t*·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hb).2))
  unfold reducedGcdAxis
  rw [sum_image hinj,← sum_filter]
  apply sum_congr rfl
  intro i hi
  rw [Nat.mul_div_cancel' (mem_filter.mp hi).2]

theorem sum_gcd_fiber_to_axes (t : ℕ) (ht : 0<t) (U : Finset ℕ) (F : ℕ → ℕ → ℂ) :
    (∑ i ∈ U, ∑ b ∈ U, if i.gcd b=t then F i b else 0) =
    ∑ j ∈ reducedGcdAxis t U, ∑ s ∈ reducedGcdAxis t U,
      if j.Coprime s then F (t*j) (t*s) else 0 := by
  calc
    _ = ∑ i ∈ U, if t∣i then
        ∑ b ∈ U, if t∣b then (if i.gcd b=t then F i b else 0) else 0 else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases hi : t∣i
      · rw [if_pos hi]
        apply sum_congr rfl
        intro b _
        by_cases hb : t∣b
        · rw [if_pos hb]
        · have hne : i.gcd b ≠ t := fun he => hb (he ▸ Nat.gcd_dvd_right i b)
          rw [if_neg hb,if_neg hne]
      · rw [if_neg hi]
        apply sum_eq_zero
        intro b _
        have hne : i.gcd b ≠ t := fun he => hi (he ▸ Nat.gcd_dvd_left i b)
        rw [if_neg hne]
    _ = _ := by
      simp_rw [sum_divisible_to_axis t ht U,reduced_gcd_eq_iff ht]
private theorem move_column (U P : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ j ∈ U, ∑ s ∈ U, ∑ p ∈ P, ∑ d ∈ P, F j s p d) =
    ∑ s ∈ U, ∑ p ∈ P, ∑ d ∈ P, ∑ j ∈ U, F j s p d := by
  calc
    _ = ∑ s ∈ U, ∑ j ∈ U, ∑ p ∈ P, ∑ d ∈ P, F j s p d := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro s _
      calc
        _ = ∑ p ∈ P, ∑ j ∈ U, ∑ d ∈ P, F j s p d := sum_comm
        _ = _ := sum_congr rfl (fun _ _ => sum_comm)
theorem bfiCellSum_gcd_shift_reindex (P U V : Finset ℕ) (t : ℕ) (ht : 0<t)
    (forward : Bool) (F : BoxKernel) :
    bfiCellSum P U V (fun r i b p d =>
      if i.gcd b=t ∧ physicalShiftGuard forward t r p d then F r i b p d else 0) =
    ∑ x ∈ physicalShiftRows forward t V (reducedGcdAxis t U) P,
      ∑ j ∈ reducedGcdAxis t U, if j.Coprime x.s then F x.r (t*j) (t*x.s) x.p x.d else 0 := by
  let T := reducedGcdAxis t U
  let G := physicalShiftGuard forward t
  unfold bfiCellSum
  calc
    _ = ∑ r ∈ V, ∑ i ∈ U, ∑ b ∈ U, if i.gcd b=t then
          ∑ p ∈ P, ∑ d ∈ P, if G r p d then F r i b p d else 0 else 0 := by
      apply sum_congr rfl; intro r _
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro b _
      by_cases he : i.gcd b=t <;> simp [he,G]
    _ = ∑ r ∈ V, ∑ j ∈ T, ∑ s ∈ T, if j.Coprime s then
          ∑ p ∈ P, ∑ d ∈ P, if G r p d then F r (t*j) (t*s) p d else 0 else 0 :=
      sum_congr rfl (fun r _ => sum_gcd_fiber_to_axes t ht U (fun i b =>
        ∑ p ∈ P, ∑ d ∈ P, if G r p d then F r i b p d else 0))
    _ = ∑ r ∈ V, ∑ j ∈ T, ∑ s ∈ T, ∑ p ∈ P, ∑ d ∈ P, if G r p d then
          (if j.Coprime s then F r (t*j) (t*s) p d else 0) else 0 := by
      apply sum_congr rfl; intro r _
      apply sum_congr rfl; intro j _
      apply sum_congr rfl; intro s _
      by_cases he : j.Coprime s
      · simp only [if_pos he]
      · simp only [if_neg he,ite_self,sum_const_zero]
    _ = ∑ r ∈ V, ∑ s ∈ T, ∑ p ∈ P, ∑ d ∈ P, ∑ j ∈ T, if G r p d then
          (if j.Coprime s then F r (t*j) (t*s) p d else 0) else 0 :=
      sum_congr rfl (fun r _ => move_column T P (fun j s p d =>
        if G r p d then (if j.Coprime s then F r (t*j) (t*s) p d else 0) else 0))
    _ = ∑ r ∈ V, ∑ s ∈ T, ∑ p ∈ P, ∑ d ∈ P, if G r p d then
          ∑ j ∈ T, if j.Coprime s then F r (t*j) (t*s) p d else 0 else 0 := by
      apply sum_congr rfl; intro r _
      apply sum_congr rfl; intro s _
      apply sum_congr rfl; intro p _
      apply sum_congr rfl; intro d _
      by_cases h : G r p d <;> simp [h]
    _ = _ := physical_shift_sum_reindex forward t V T P (fun x =>
      ∑ j ∈ T, if j.Coprime x.s then F x.r (t*j) (t*x.s) x.p x.d else 0)
end TwinH2.Linnik
end
end
/- H1BTypeIIFullLevelEnergy -/
section
noncomputable section
namespace H1LowTail
open TwinH2.BFISection8
theorem fullLevelMargins {κ e t v r s γ : ℝ}
    (hκ : 0 < κ) (heκ : e ≤ κ/100) (ht : 1/3 ≤ t) (hv : v ≤ 1/2)
    (hr : r ≤ (2-t)/3-κ-v+2*e) (hs : s ≤ v-2*e) (hγ : 0 ≤ γ)
    (hwidth : v ≤ 1-(2-t)/3+γ-2*e)
    (hdisp : 4*((2-t)/3)-2-3*κ+6*e ≤ v/2+3*γ) :
    κ ≤ 1-2*v-(r-γ) ∧
    κ ≤ 2-5*v/2-4*(r-γ)-(s+γ) ∧
    κ ≤ 2-5*v/2-3*(r-γ)-(s+γ) ∧
    κ ≤ 3-3*v-4*(r-γ)-(s+γ) := by
  exact ⟨by linarith only [hr,hwidth], by linarith only [hr,hs,hdisp],
    by linarith only [hκ,heκ,ht,hv,hr,hs,hγ],
    by linarith only [hκ,heκ,ht,hr,hs,hγ]⟩
end H1LowTail
end
end
/- H2QCommonLowPrimitive -/
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.CommonModulusLS
open BombieriVinogradov.LargeSieve
open TwinH2.Linnik
end TwinH2.CommonModulusLS
end
/- H1LowTailRows -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace H1LowTail
open TwinH2.BFISection8
private def lowTailAddress (L : ℕ) (x : ShiftRow) : ℕ × ℕ × ℕ :=
  (x.p*x.s,L*x.d,x.k)
private def lowTailClass (g L : ℕ) (x : ShiftRow) : ℕ :=
  (x.r*g*(x.p*x.s)) % L
private theorem addressFiber_card (O : Finset ShiftRow) {g L : ℕ}
    (hg : 0 < g) (hL : 0 < L) (forward : Bool) (z : ℕ × ℕ × ℕ) (hz : z.1 ≠ 0)
    (hO : ∀ x ∈ O, 0 < x.p ∧ 0 < x.k ∧ shiftAt forward g x) :
    (O.filter (fun x => lowTailAddress L x = z)).card ≤ z.1.divisors.card := by
  classical
  apply card_le_card_of_injOn ShiftRow.p
  · intro x hx
    have hxz : x.p*x.s = z.1 := congrArg Prod.fst (mem_filter.mp hx).2
    exact Nat.mem_divisors.mpr ⟨⟨x.s,hxz.symm⟩,hz⟩
  · intro x hx y hy hp
    have he := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have hc : x.p*x.s = y.p*y.s := congrArg Prod.fst he
    have hdL : L*x.d = L*y.d := congrArg (fun a => a.2.1) he
    have hk : x.k = y.k := congrArg (fun a => a.2.2) he
    change x.p = y.p at hp
    obtain ⟨_,hkp,hsx⟩ := hO x (mem_filter.mp hx).1
    obtain ⟨hyp,_,hsy⟩ := hO y (mem_filter.mp hy).1
    have hd := Nat.eq_of_mul_eq_mul_left hL hdL
    have hs : x.s = y.s := by
      rw [hp] at hc
      exact Nat.eq_of_mul_eq_mul_left hyp hc
    have hr : x.r*(g*x.k) = y.r*(g*x.k) := by
      unfold shiftAt at hsx hsy
      rw [← hp,← hd,← hk] at hsy
      cases forward <;> simp only [Bool.false_eq_true,if_false,if_true] at hsx hsy <;> omega
    exact ShiftRow.ext hp hs hd (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hg hkp) hr) hk
theorem rowSecondMoment (a : ℤ) (O : Finset ShiftRow) {g L : ℕ}
    (hg : 0 < g) (hL : 0 < L) (forward : Bool) (C D K H J mult : ℕ)
    (hO : ∀ x ∈ O, 0 < x.p ∧ shiftAt forward g x ∧
      x.p*x.s ∈ Icc 1 C ∧ L*x.d ∈ Icc 1 D ∧ x.k ∈ Icc 1 K)
    (hDiv : ∀ c ∈ Icc 1 C, c.divisors.card ≤ mult)
    (α : ℕ → ℕ → ℕ → ℂ) :
    (∑ x ∈ O, ‖bfiRowValue a H J (α (lowTailClass g L x)) (x.p*x.s) (L*x.d) x.k‖^2) ≤
      (mult : ℝ)*(∑ i ∈ range L, energy a C D K H J (α i)) := by
  classical
  let box := Icc 1 C ×ˢ (Icc 1 D ×ˢ Icc 1 K)
  let labels := range L ×ˢ box
  let f (x : ShiftRow) := (lowTailClass g L x,lowTailAddress L x)
  let F (i : ℕ × (ℕ × ℕ × ℕ)) :=
    ‖bfiRowValue a H J (α i.1) i.2.1 i.2.2.1 i.2.2.2‖^2
  have hmap : ∀ x ∈ O, f x ∈ labels := by
    intro x hx
    obtain ⟨_,_,hc,hd,hk⟩ := hO x hx
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hL),
      mem_product.mpr ⟨hc,mem_product.mpr ⟨hd,hk⟩⟩⟩
  have hcard (i : ℕ × (ℕ × ℕ × ℕ)) (hi : i ∈ labels) :
      ((O.filter (fun x => f x = i)).card : ℝ) ≤ mult := by
    have hc : i.2.1 ∈ Icc 1 C := (mem_product.mp (mem_product.mp hi).2).1
    have hsub : O.filter (fun x => f x = i) ⊆
        O.filter (fun x => lowTailAddress L x = i.2) := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,congrArg Prod.snd (mem_filter.mp hx).2⟩
    have hbound := addressFiber_card O hg hL forward i.2
      (Nat.ne_of_gt (mem_Icc.mp hc).1) (fun x hx => by
        obtain ⟨hp,hs,_,_,hk⟩ := hO x hx
        exact ⟨hp,(mem_Icc.mp hk).1,hs⟩)
    exact_mod_cast (card_le_card hsub).trans (hbound.trans (hDiv _ hc))
  have hE (i : ℕ) : (∑ z ∈ box, F (i,z)) = energy a C D K H J (α i) := by
    calc
      _ = ∑ c ∈ Icc 1 C, ∑ z ∈ Icc 1 D ×ˢ Icc 1 K, F (i,c,z) :=
        sum_product' _ _ (fun c z => F (i,c,z))
      _ = _ := by
        unfold energy
        apply sum_congr rfl
        intro c _
        exact sum_product' _ _ (fun d k => F (i,c,d,k))
  change (∑ x ∈ O, F (f x)) ≤ _
  calc
    _ = ∑ i ∈ labels, ∑ x ∈ O.filter (fun x => f x = i), F (f x) :=
      (sum_fiberwise_of_maps_to hmap (fun x => F (f x))).symm
    _ ≤ (mult : ℝ)*∑ i ∈ labels, F i := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      calc
        _ = ∑ _x ∈ O.filter (fun x => f x = i), F i := by
          apply sum_congr rfl
          intro x hx
          rw [(mem_filter.mp hx).2]
        _ ≤ _ := by
          simpa only [sum_const,nsmul_eq_mul] using
            mul_le_mul_of_nonneg_right (hcard i hi) (sq_nonneg _)
    _ = _ := by
      congr 1
      calc
        _ = ∑ i ∈ range L, ∑ z ∈ box, F (i,z) :=
          sum_product' _ _ (fun i z => F (i,z))
        _ = _ := sum_congr rfl (fun i _ => hE i)
end H1LowTail
end
end
/- H1BTypeIIFullLevelRows -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace H1LowTail
open TwinH2.BFISection8
end H1LowTail
end
end
/- H1CFourierCarrier -/
section
noncomputable section
open Finset TwinH2.BFISection8
namespace H1LowTail
private theorem card_Icc_one_floor_le {x : ℝ} (hx : 0 ≤ x) :
    ((Icc 1 ⌊x⌋₊).card : ℝ) ≤ x := by
  simpa using Nat.floor_le hx
theorem lowTailCarrier_bounds {N Q R : ℝ} (hN : 0 < N) (hQ : 0 < Q) (hR : 0 < R)
    {g L : ℕ} (hg : 0 < g) (hL : 0 < L) (forward : Bool) (O : Finset ShiftRow)
    (hO : ∀ x ∈ O, N ≤ (L : ℝ)*x.p ∧ (L : ℝ)*x.p ≤ 2*N ∧
      N ≤ (L : ℝ)*x.d ∧ (L : ℝ)*x.d ≤ 2*N ∧
      0 < x.s ∧ (g : ℝ)*x.s ≤ Q ∧ R ≤ (x.r : ℝ) ∧ (x.r : ℝ) ≤ 2*R ∧
      0 < x.k ∧ shiftAt forward g x) :
    (∀ x ∈ O, x.p*x.s ∈ Icc 1 ⌊(2*N/L)*(Q/g)⌋₊ ∧
      L*x.d ∈ Icc 1 ⌊2*N⌋₊ ∧ x.k ∈ Icc 1 ⌊N/(R*g*L)⌋₊) ∧
      (O.card : ℝ) ≤ 4*N^2*Q/((g : ℝ)^2*(L : ℝ)^2) := by
  have hg' : 0 < (g : ℝ) := by exact_mod_cast hg
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hRgL : 0 < R*(g : ℝ)*L := by positivity
  have carrier (x : ShiftRow) (hx : x ∈ O) :
      x.p ∈ Icc 1 ⌊2*N/L⌋₊ ∧ x.s ∈ Icc 1 ⌊Q/g⌋₊ ∧
      x.r ∈ Icc 1 ⌊2*R⌋₊ ∧ x.k ∈ Icc 1 ⌊N/(R*g*L)⌋₊ ∧
      x.p*x.s ∈ Icc 1 ⌊(2*N/L)*(Q/g)⌋₊ ∧ L*x.d ∈ Icc 1 ⌊2*N⌋₊ := by
    obtain ⟨hpL, hpU, hdL, hdU, hs, hsU, hr, hrU, hk, hshift⟩ := hO x hx
    have hp : 0 < x.p := by
      by_contra! hh
      have hz : x.p = 0 := by omega
      simp [hz] at hpL
      linarith
    have hd : 0 < x.d := by
      by_contra! hh
      have hz : x.d = 0 := by omega
      simp [hz] at hdL
      linarith
    have hpU' : (x.p : ℝ) ≤ 2*N/L := (le_div_iff₀ hL').mpr (by simpa [mul_comm] using hpU)
    have hsU' : (x.s : ℝ) ≤ Q/g := (le_div_iff₀ hg').mpr (by simpa [mul_comm] using hsU)
    have hkU : (x.k : ℝ) ≤ N/(R*g*L) := by
      have hshiftR : (L : ℝ)*((x.r : ℝ)*((g : ℝ)*x.k)) ≤ N := by
        cases forward
        · simp only [shiftAt, Bool.false_eq_true, if_false] at hshift
          have he := congrArg (fun i : ℕ => (L : ℝ)*(i : ℝ)) hshift
          push_cast at he
          rw [mul_add] at he
          linarith only [he, hpU, hdL]
        · simp only [shiftAt, if_true] at hshift
          have he := congrArg (fun i : ℕ => (L : ℝ)*(i : ℝ)) hshift
          push_cast at he
          rw [mul_add] at he
          linarith only [he, hdU, hpL]
      apply (le_div_iff₀ hRgL).mpr
      calc
        _ = (L : ℝ)*(R*((g : ℝ)*x.k)) := by ring
        _ ≤ (L : ℝ)*((x.r : ℝ)*((g : ℝ)*x.k)) := by gcongr
        _ ≤ N := hshiftR
    have hprod : ((x.p*x.s : ℕ) : ℝ) ≤ (2*N/L)*(Q/g) := by
      rw [Nat.cast_mul]
      exact mul_le_mul hpU' hsU' (Nat.cast_nonneg _) (by positivity)
    refine ⟨mem_Icc.mpr ⟨hp, Nat.le_floor hpU'⟩, mem_Icc.mpr ⟨hs, Nat.le_floor hsU'⟩,
      mem_Icc.mpr ⟨Nat.cast_pos.mp (hR.trans_le hr), Nat.le_floor hrU⟩,
      mem_Icc.mpr ⟨hk, Nat.le_floor hkU⟩, mem_Icc.mpr ⟨Nat.mul_pos hp hs, Nat.le_floor hprod⟩,
      mem_Icc.mpr ⟨Nat.mul_pos hL hd, Nat.le_floor ?_⟩⟩
    simpa only [Nat.cast_mul] using hdU
  refine ⟨fun x hx => ⟨(carrier x hx).2.2.2.2.1, (carrier x hx).2.2.2.2.2,
    (carrier x hx).2.2.2.1⟩, ?_⟩
  have hcard := shift_rows_card O g forward (Icc 1 ⌊2*N/L⌋₊) (Icc 1 ⌊Q/g⌋₊)
    (Icc 1 ⌊2*R⌋₊) (Icc 1 ⌊N/(R*g*L)⌋₊) (fun x hx => by
      obtain ⟨hp, hs, hr, hk, _, _⟩ := carrier x hx
      obtain ⟨_, _, _, _, _, _, _, _, _, hshift⟩ := hO x hx
      exact ⟨hp, hs, hr, hk, hshift⟩)
  have hc := (Nat.cast_le (α := ℝ)).mpr hcard
  push_cast at hc
  apply hc.trans
  calc
    _ ≤ (2*N/L)*(Q/g)*((2*R)*(N/(R*g*L))) := by
      gcongr <;> exact card_Icc_one_floor_le (by positivity)
    _ = _ := by field_simp <;> ring
theorem lowTailCarrier_weight_square {N Q g L W₀ : ℝ}
    (O : Finset ShiftRow) (W : ShiftRow → ℂ)
    (hcard : (O.card : ℝ) ≤ 4*N^2*Q/(g^2*L^2))
    (hW : ∀ x ∈ O, ‖W x‖ ≤ W₀) :
    (∑ x ∈ O, ‖W x‖^2) ≤ (4*N^2*Q/(g^2*L^2))*W₀^2 := by
  calc
    _ ≤ ∑ _x ∈ O, W₀^2 := sum_le_sum (fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hW x hx) 2)
    _ = (O.card : ℝ)*W₀^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (sq_nonneg W₀)
theorem lowTailCarrier_return_price {M N R Q g L W₀ E : ℝ}
    (hR : 0 < R) (hQ : 0 < Q) (hg : 0 < g) (hL : 0 < L)
    (hW₀ : 0 ≤ W₀) (hE : 0 ≤ E) :
    (12*M*g/(R*Q^2)) *
      Real.sqrt ((4*N^2*Q/(g^2*L^2))*W₀^2 * (E*N^2*(Q/g)^3)) =
      (24*M*N^2/(R*(g*Real.sqrt g)*L))*W₀*Real.sqrt E := by
  have he : (4*N^2*Q/(g^2*L^2))*W₀^2 * (E*N^2*(Q/g)^3) =
      (2*N^2*Q^2*W₀/(g^2*L))^2 * (E/g) := by
    field_simp [hg.ne', hL.ne'] <;> ring
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 2*N^2*Q^2*W₀/(g^2*L)),
    Real.sqrt_div hE]
  have hg' : 0 < Real.sqrt g := Real.sqrt_pos.2 hg
  field_simp [hR.ne', hQ.ne', hg.ne', hL.ne', hg'.ne'] <;> ring
end H1LowTail
end
end
/- H1LowTailPhase -/
section
noncomputable section
namespace H1LowTail
theorem completedNumerator {a m b₁ b₂ k L u₁ u₂ S j₁ j₂ x y : ℤ}
    (hS : S ≠ 0) (hshift : u₁ - u₂ = S*k)
    (hm₁ : L*u₁*m = a+S*j₁*b₁) (hm₂ : L*u₂*m = a+S*j₂*b₂)
    (hx : L ∣ 1-S*j₁*(u₁*j₂)*x) (hy : u₁*j₂ ∣ 1-L*u₂*j₁*y) :
    L*(u₁*j₂) ∣ b₁+a*(u₁*j₂)*x-a*k*L*y := by
  let c := u₁*j₂
  change L ∣ 1-S*j₁*c*x at hx
  change c ∣ 1-L*u₂*j₁*y at hy
  obtain ⟨p, hp⟩ := hx
  obtain ⟨q, hq⟩ := hy
  have hcross : j₁*u₂*b₁ = a*k+c*b₂ := by
    apply mul_left_cancel₀ hS
    dsimp [c]
    linear_combination -u₂*hm₁ + u₁*hm₂ + a*hshift
  let v := b₁+a*c*x-a*k*L*y
  let wL := p*b₁+u₁*m*c*x-a*k*y
  let wC := q*b₁+b₂*L*y+a*x
  have hvL : v = L*wL := by
    dsimp [v, wL]
    linear_combination b₁*hp - (c*x)*hm₁
  have hvC : v = c*wC := by
    dsimp [v, wC]
    linear_combination b₁*hq + (L*y)*hcross
  have hbezout : L*p+c*(S*j₁*x) = 1 := by linear_combination -hp
  change L*c ∣ v
  refine ⟨p*wC+S*j₁*x*wL, ?_⟩
  calc
    v = (L*p+c*(S*j₁*x))*v := by rw [hbezout, one_mul]
    _ = L*c*(p*wC+S*j₁*x*wL) := by
      linear_combination (L*p)*hvC + (c*(S*j₁*x))*hvL
theorem completedPhaseArgument {a m b₁ b₂ k L u₁ u₂ S j₁ j₂ x y : ℤ}
    (hL : L ≠ 0) (hu₁ : u₁ ≠ 0) (hS : S ≠ 0) (hj₁ : j₁ ≠ 0) (hj₂ : j₂ ≠ 0)
    (hshift : u₁-u₂ = S*k)
    (hm₁ : L*u₁*m = a+S*j₁*b₁) (hm₂ : L*u₂*m = a+S*j₂*b₂)
    (hx : L ∣ 1-S*j₁*(u₁*j₂)*x) (hy : u₁*j₂ ∣ 1-L*u₂*j₁*y) :
    ∃ z : ℤ, (m : ℝ)/((S : ℝ)*j₁*j₂) =
      (a : ℝ)/((L : ℝ)*u₁*S*j₁*j₂) - (a : ℝ)*x/L +
      (a : ℝ)*k*y/((u₁ : ℝ)*j₂) + z := by
  obtain ⟨z, hz⟩ := completedNumerator hS hshift hm₁ hm₂ hx hy
  have m₁ : (L : ℝ)*u₁*m = a+(S : ℝ)*j₁*b₁ := by exact_mod_cast hm₁
  have zR : (b₁ : ℝ)+(a : ℝ)*((u₁ : ℝ)*j₂)*x-(a : ℝ)*k*L*y =
      (L : ℝ)*((u₁ : ℝ)*j₂)*z := by exact_mod_cast hz
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL
  have hu₁' : (u₁ : ℝ) ≠ 0 := by exact_mod_cast hu₁
  have hS' : (S : ℝ) ≠ 0 := by exact_mod_cast hS
  have hj₁' : (j₁ : ℝ) ≠ 0 := by exact_mod_cast hj₁
  have hj₂' : (j₂ : ℝ) ≠ 0 := by exact_mod_cast hj₂
  refine ⟨z, ?_⟩
  calc
    (m : ℝ)/((S : ℝ)*j₁*j₂) = (a+(S : ℝ)*j₁*b₁)/((L : ℝ)*u₁*S*j₁*j₂) := by
      rw [← m₁]
      field_simp <;> ring
    _ = (a : ℝ)/((L : ℝ)*u₁*S*j₁*j₂) + (b₁ : ℝ)/((L : ℝ)*u₁*j₂) := by
      field_simp <;> ring
    _ = _ := by
      have hb : (b₁ : ℝ) = (L : ℝ)*((u₁ : ℝ)*j₂)*z -
          (a : ℝ)*((u₁ : ℝ)*j₂)*x + (a : ℝ)*k*L*y := by linear_combination zR
      rw [hb]
      field_simp <;> ring
end H1LowTail
end
end
/- H1LowTailCharacters -/
section
noncomputable section
namespace H1LowTail
open TwinH2.MaynardW4
private def additivePhase (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))
theorem additivePhase_add (x y : ℝ) :
    additivePhase (x+y) = additivePhase x * additivePhase y := by
  simp only [additivePhase, Complex.ofReal_add, mul_add, Complex.exp_add]
theorem additivePhase_int (z : ℤ) : additivePhase (z : ℝ) = 1 := by
  unfold additivePhase
  rw [Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul_two_pi_mul_I]
theorem additivePhase_int_div {n : ℕ} [NeZero n] (z : ℤ) :
    additivePhase ((z : ℝ)/n) = ZMod.stdAddChar (z : ZMod n) := by
  rw [additivePhase, ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring
private theorem dvd_one_sub_gcdB {n b : ℕ} (h : n.Coprime b) :
    (n : ℤ) ∣ 1-(b : ℤ)*n.gcdB b := by
  refine ⟨n.gcdA b, ?_⟩
  have he := Nat.gcd_eq_gcd_ab n b
  rw [h.gcd_eq_one, Nat.cast_one] at he
  linear_combination he
private theorem phase_eq_additivePhase_of_product {n b j : ℕ} [NeZero n]
    (h : n.Coprime (b*j)) (y : ℤ) :
    phase n j y (b : ℤ) =
      additivePhase (((y*n.gcdB (b*j) : ℤ) : ℝ)/n) := by
  obtain ⟨hb, hj⟩ := Nat.coprime_mul_iff_right.mp h
  have hunit : IsUnit ((b : ℤ) : ZMod n) := by
    rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]
    exact hb.symm
  have hmul : ((b : ZMod n)*j)*(n.gcdB (b*j) : ZMod n) = 1 := by
    simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_one, Nat.cast_mul] using
      (ZMod.intCast_eq_intCast_iff_dvd_sub ((b*j : ℕ)* (n.gcdB (b*j) : ℤ)) 1 n).2
        (dvd_one_sub_gcdB h)
  rw [phase_eq_inverse n j y (b : ℤ) hj hunit, Int.cast_natCast,
    ZMod.inv_eq_of_mul_eq_one n _ _ hmul, additivePhase_int_div, Int.cast_mul]
theorem completedProgressionCharacter
    {L S u₁ u₂ j₁ j₂ : ℕ} [NeZero L] [NeZero (u₁*j₂)] [NeZero (S*j₁*j₂)]
    {a m h k b₁ b₂ : ℤ}
    (hshift : (u₁ : ℤ)-u₂ = (S : ℤ)*k)
    (hm₁ : (L : ℤ)*u₁*m = a+(S : ℤ)*j₁*b₁)
    (hm₂ : (L : ℤ)*u₂*m = a+(S : ℤ)*j₂*b₂)
    (hL₁ : L.Coprime u₁) (hu : u₁.Coprime u₂)
    (hn₁ : (L*u₁).Coprime (S*j₁)) (hn₂ : (L*u₂).Coprime (S*j₂))
    (hj : j₁.Coprime j₂) :
    ZMod.stdAddChar ((h*m : ℤ) : ZMod (S*j₁*j₂)) =
      additivePhase (((a*h : ℤ) : ℝ)/((L : ℝ)*u₁*S*j₁*j₂)) *
        phase L j₁ (-a*h) (S*(u₁*j₂) : ℕ) *
        phase (u₁*j₂) j₁ (a*h*k) (L*u₂ : ℕ) := by
  have hC : (u₁*j₂ : ℕ) ≠ 0 := NeZero.ne _
  have hB : (S*j₁*j₂ : ℕ) ≠ 0 := NeZero.ne _
  have hu₁ : u₁ ≠ 0 := fun h₀ => hC (by simp [h₀])
  have hS : S ≠ 0 := fun h₀ => hB (by simp [h₀])
  have hj₁ : j₁ ≠ 0 := fun h₀ => hB (by simp [h₀])
  have hj₂ : j₂ ≠ 0 := fun h₀ => hB (by simp [h₀])
  obtain ⟨h₁S, h₁j⟩ := Nat.coprime_mul_iff_right.mp hn₁
  obtain ⟨_, h₂j⟩ := Nat.coprime_mul_iff_right.mp hn₂
  obtain ⟨hLj, huj⟩ := Nat.coprime_mul_iff_left.mp h₁j
  have hL2 := (Nat.coprime_mul_iff_left.mp h₂j).1
  have hLS := (Nat.coprime_mul_iff_left.mp h₁S).1
  have hcopL : L.Coprime ((S*(u₁*j₂))*j₁) :=
    (hLS.mul_right (hL₁.mul_right hL2)).mul_right hLj
  have hcopC : (u₁*j₂).Coprime ((L*u₂)*j₁) :=
    Nat.coprime_mul_iff_left.mpr
      ⟨(hL₁.symm.mul_right hu).mul_right huj, h₂j.symm.mul_right hj.symm⟩
  let x := L.gcdB ((S*(u₁*j₂))*j₁)
  let y := (u₁*j₂).gcdB ((L*u₂)*j₁)
  have hx : (L : ℤ) ∣ 1-(S : ℤ)*j₁*((u₁ : ℤ)*j₂)*x := by
    simpa only [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm, x] using
      (dvd_one_sub_gcdB hcopL)
  have hy : (u₁ : ℤ)*j₂ ∣ 1-(L : ℤ)*u₂*j₁*y := by
    simpa only [Nat.cast_mul, y] using (dvd_one_sub_gcdB hcopC)
  obtain ⟨z, hz⟩ := completedPhaseArgument
    (by exact_mod_cast (NeZero.ne L)) (by exact_mod_cast hu₁)
    (by exact_mod_cast hS) (by exact_mod_cast hj₁) (by exact_mod_cast hj₂)
    hshift hm₁ hm₂ hx hy
  have hArg : ((h*m : ℤ) : ℝ)/(S*j₁*j₂ : ℕ) =
      ((a*h : ℤ) : ℝ)/((L : ℝ)*u₁*S*j₁*j₂) + ((-a*h*x : ℤ) : ℝ)/L +
        ((a*h*k*y : ℤ) : ℝ)/(u₁*j₂ : ℕ) + (h*z : ℤ) := by
    push_cast
    linear_combination (h : ℝ)*hz
  rw [← additivePhase_int_div, hArg]
  simp only [additivePhase_add, additivePhase_int, mul_one]
  rw [phase_eq_additivePhase_of_product hcopL, phase_eq_additivePhase_of_product hcopC]
end H1LowTail
end
end
/- H1LowTailProgression -/
section
noncomputable section
open scoped FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
open TwinH2.MaynardW4
private theorem phase_congr_argument {c j : ℕ} [NeZero c] (y b b' : ℤ)
    (h : (b : ZMod c) = (b' : ZMod c)) : phase c j y b = phase c j y b' := by
  simp only [phase, dif_neg (NeZero.ne c), h]
private def lowTailProgressionMode (M : ℝ) (L S u₁ u₂ j₁ j₂ : ℕ) (a k h : ℤ) : ℂ :=
  if h = 0 then 0 else
    (M/(S*j₁*j₂ : ℕ)) • (𝓕 dyadicCutoffSchwartz) ((M/(S*j₁*j₂ : ℕ))*h) *
      (additivePhase (((a*h : ℤ) : ℝ)/((L : ℝ)*u₁*S*j₁*j₂)) *
        phase L j₁ (-a*h) ((S*(u₁*j₂)) % L : ℕ) *
        phase (u₁*j₂) j₁ (a*h*k) (L*u₂ : ℕ))
private theorem compatible_of_shift {L S u₁ u₂ j₁ j₂ : ℕ} {k : ℤ}
    (hshift : (u₁ : ℤ)-u₂ = (S : ℤ)*k)
    (hn₁ : (L*u₁).Coprime (S*j₁)) (hn₂ : (L*u₂).Coprime (S*j₂))
    (hj : j₁.Coprime j₂) : WCompatible (S*j₁) (S*j₂) (L*u₁) (L*u₂) := by
  have hGcd : (S*j₁).gcd (S*j₂) = S := by rw [Nat.gcd_mul_left, hj.gcd_eq_one, mul_one]
  refine ⟨hn₁, hn₂, ?_⟩
  rw [hGcd, ← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
  refine ⟨-(L : ℤ)*k, ?_⟩
  push_cast
  linear_combination -(L : ℤ)*hshift
theorem lowTailProgressionMode_eq_wPoissonFrequency
    {M : ℝ} {L S u₁ u₂ j₁ j₂ : ℕ} [NeZero L] [NeZero (u₁*j₂)] [NeZero (S*j₁*j₂)]
    {a k : ℤ} (hshift : (u₁ : ℤ)-u₂ = (S : ℤ)*k)
    (hL₁ : L.Coprime u₁) (hu : u₁.Coprime u₂)
    (hn₁ : (L*u₁).Coprime (S*j₁)) (hn₂ : (L*u₂).Coprime (S*j₂))
    (hj : j₁.Coprime j₂) (h : ℤ) :
    lowTailProgressionMode M L S u₁ u₂ j₁ j₂ a k h =
      wPoissonFrequency M a (S*j₁) (S*j₂) (L*u₁) (L*u₂) h := by
  have hLcm : (S*j₁).lcm (S*j₂) = S*j₁*j₂ := by rw [Nat.lcm_mul_left, hj.lcm_eq_mul, mul_assoc]
  have hc := compatible_of_shift hshift hn₁ hn₂ hj
  let m := productCRTResidue (S*j₁) (S*j₂) (L*u₁) (L*u₂) a
  obtain ⟨hm₁, hm₂, _⟩ := productCRTResidue_spec a hc
  obtain ⟨b₁, hb₁⟩ := Int.modEq_iff_dvd.mp hm₁.symm
  obtain ⟨b₂, hb₂⟩ := Int.modEq_iff_dvd.mp hm₂.symm
  change m*((L*u₁ : ℕ) : ℤ)-a = ((S*j₁ : ℕ) : ℤ)*b₁ at hb₁
  change m*((L*u₂ : ℕ) : ℤ)-a = ((S*j₂ : ℕ) : ℤ)*b₂ at hb₂
  push_cast at hb₁ hb₂
  have hnumer₁ : (L : ℤ)*u₁*m = a+(S : ℤ)*j₁*b₁ := by linear_combination hb₁
  have hnumer₂ : (L : ℤ)*u₂*m = a+(S : ℤ)*j₂*b₂ := by linear_combination hb₂
  have hFourier (h : ℤ) : fourier h (((m : ℝ)/(S*j₁*j₂ : ℕ) : ℝ) : UnitAddCircle) =
      ZMod.stdAddChar ((h*m : ℤ) : ZMod (S*j₁*j₂)) := by
    rw [fourier_coe_apply, ZMod.stdAddChar_coe]
    push_cast
    congr 1
    ring
  unfold wPoissonFrequency dyadicCutoffPoissonRemainder lowTailProgressionMode
  rw [hLcm]
  by_cases hz : h = 0
  · simp only [hz, if_true]
  · simp only [hz, if_false]
    change _ = _ * fourier h (((m : ℝ)/(S*j₁*j₂ : ℕ) : ℝ) : UnitAddCircle)
    rw [hFourier, completedProgressionCharacter hshift hnumer₁ hnumer₂ hL₁ hu hn₁ hn₂ hj]
    rw [phase_congr_argument (-a*h) (S*(u₁*j₂) : ℕ) ((S*(u₁*j₂)) % L : ℕ)
      (by simp only [Int.cast_natCast, ZMod.natCast_mod])]
end H1LowTail
end
end
/- H1CFourierReturn -/
section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators FourierTransform ComplexConjugate
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open TwinH2.Linnik TwinH2.BFISection8 TwinH2.MaynardW4
namespace H1LowTail
private theorem fourier_eq_additivePhase_mul (h : ℤ) (x : ℝ) :
    fourier h (x : UnitAddCircle) = additivePhase ((h : ℝ) * x) := by
  rw [fourier_coe_apply, additivePhase]
  congr 1
  push_cast
  ring
theorem lowTailProgressionMode_eq_affine {M : ℝ} (hM : 0 < M)
    {L S u₁ u₂ j₁ j₂ : ℕ} (hS : 0 < S) (hj₁ : 0 < j₁) (hj₂ : 0 < j₂)
    {a k h : ℤ} (hh : h ≠ 0) :
    lowTailProgressionMode M L S u₁ u₂ j₁ j₂ a k h =
      ((1/(j₁ : ℝ)) • ∫ ξ : ℝ,
        separatedCutoff ((S : ℝ)*j₂) M ((a : ℝ)/((L : ℝ)*u₁)) ξ *
          fourier h ((-ξ/(j₁ : ℝ) : ℝ) : UnitAddCircle)) *
        (phase L j₁ (-a*h) ((S*(u₁*j₂)) % L : ℕ) *
          phase (u₁*j₂) j₁ (a*h*k) (L*u₂ : ℕ)) := by
  let D := (S : ℝ)*j₂
  let T := (a : ℝ)/((L : ℝ)*u₁)
  have hD : 0 < D := mul_pos (by exact_mod_cast hS) (by exact_mod_cast hj₂)
  have hj : 0 < (j₁ : ℝ) := by exact_mod_cast hj₁
  have hB : ((S*j₁*j₂ : ℕ) : ℝ) = D*(j₁ : ℝ) := by push_cast; dsimp [D]; ring
  have hp : additivePhase (((a*h : ℤ) : ℝ)/((L : ℝ)*u₁*S*j₁*j₂)) =
      fourier h ((T/(D*(j₁ : ℝ)) : ℝ) : UnitAddCircle) := by
    rw [fourier_eq_additivePhase_mul]
    congr 1
    push_cast
    dsimp [D, T]
    rw [div_div, show (L : ℝ)*u₁*S*j₁*j₂ = ((L : ℝ)*u₁)*((S : ℝ)*j₂*j₁) by ring]
    simp only [div_eq_mul_inv]
    ring
  have he := dyadicFourier_smallPhase_separated hD hj hM T h
  let A : ℂ := (M/(D*(j₁ : ℝ))) • (𝓕 dyadicCutoffSchwartz) ((M/(D*(j₁ : ℝ)))*h)
  let E := fourier h ((T/(D*(j₁ : ℝ)) : ℝ) : UnitAddCircle)
  let F : ℂ := (1/(j₁ : ℝ)) • ∫ ξ : ℝ,
    dyadicCutoffSchwartz ((D*ξ+T)/M) * fourier h ((-ξ/(j₁ : ℝ) : ℝ) : UnitAddCircle)
  let P := phase L j₁ (-a*h) ((S*(u₁*j₂)) % L : ℕ)
  let Q := phase (u₁*j₂) j₁ (a*h*k) (L*u₂ : ℕ)
  unfold lowTailProgressionMode
  rw [if_neg hh, hB, hp]
  change A*(E*P*Q) = F*(P*Q)
  calc
    _ = (A*E)*(P*Q) := by ring
    _ = _ := congrArg (fun z : ℂ => z*(P*Q)) he
theorem lowTailProgressionMode_zero_of_bad_column (M : ℝ) (L S u₁ u₂ j₁ j₂ : ℕ)
    (a k h : ℤ) (hbad : ¬ ((L*u₁).Coprime j₁ ∧ j₁.Coprime j₂)) :
    lowTailProgressionMode M L S u₁ u₂ j₁ j₂ a k h = 0 := by
  have hphase (c : ℕ) (y b : ℤ) (hc : ¬ c.Coprime j₁) : phase c j₁ y b = 0 := by
    by_cases hz : c = 0 <;> simp [phase, hz, hc]
  by_cases hL : L.Coprime j₁
  · have hu : ¬ (u₁*j₂).Coprime j₁ := by
      intro hu
      obtain ⟨hu₁, hu₂⟩ := Nat.coprime_mul_iff_left.mp hu
      exact hbad ⟨Nat.coprime_mul_iff_left.mpr ⟨hL, hu₁⟩, hu₂.symm⟩
    simp [lowTailProgressionMode, hphase _ _ _ hu]
  · simp [lowTailProgressionMode, hphase _ _ _ hL]
private def lowTailFourierColumn (f : ℕ → ℂ) (g L : ℕ) (U : Finset ℕ) (Q ξ : ℝ)
    (positive : Bool) (i h j : ℕ) : ℂ :=
  if j ∈ U then
    separatedAlpha f g Q ξ (rowSign positive * (h : ℤ)) j *
      phase L j (2 * (rowSign positive * (h : ℤ))) (i : ℤ)
  else 0
theorem lowTailFourierColumn_norm_le_one (f : ℕ → ℂ) (g L : ℕ) (U : Finset ℕ)
    {Q : ℝ} (hQ : 0 < Q) (hU : ∀ j ∈ U, Q ≤ j ∧ ‖f (g*j)‖ ≤ 1)
    (ξ : ℝ) (positive : Bool) (i h j : ℕ) :
    ‖lowTailFourierColumn f g L U Q ξ positive i h j‖ ≤ 1 := by
  by_cases hj : j ∈ U
  · rw [lowTailFourierColumn, if_pos hj, norm_mul]
    exact (mul_le_mul
      (separatedAlpha_norm_le_one f g hQ ξ _ j (hU j hj).1 (hU j hj).2)
      (phase_norm_le _ _ _ _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)
  · simp [lowTailFourierColumn, hj]
theorem lowTailSignedRow_eq_integral (f : ℕ → ℂ) {M Q : ℝ}
    (hM : 0 < M) (hQ : 0 < Q) {g L H J : ℕ} (hg : 0 < g)
    (U : Finset ℕ) (hU : U ⊆ Icc 1 J) (forward positive : Bool)
    (x : ShiftRow) (hr : 0 < x.r) (hs : 0 < x.s) :
    (∑ j ∈ U, ∑ h ∈ Icc 1 H, f (g*j) *
      lowTailProgressionMode M L (x.r*g) x.p x.d j x.s (-2)
        (rowSign (!forward) * (x.k : ℤ)) (rowSign positive * (h : ℤ))) =
      ((1/Q : ℝ) : ℂ) * ∫ ξ : ℝ,
        separatedCutoff (((x.r*g : ℕ) : ℝ)*x.s) M ((-2 : ℝ)/((L : ℝ)*x.p)) ξ *
          bfiRowValue (signedAtomParameter (!forward) positive) H J
            (lowTailFourierColumn f g L U Q ξ positive (lowTailClass g L x))
              (x.p*x.s) (L*x.d) x.k := by
  let D := ((x.r*g : ℕ) : ℝ)*x.s
  let T := (-2 : ℝ)/((L : ℝ)*x.p)
  let η (h : ℕ) := rowSign positive * (h : ℤ)
  let Hs := (Icc 1 H).image η
  let ρ (j : ℕ) (h : ℤ) :=
    phase L j (2*h) (lowTailClass g L x : ℕ) *
      phase (x.p*x.s) j ((-2 : ℤ)*h*(rowSign (!forward)*(x.k : ℤ))) (L*x.d : ℕ)
  have hD : 0 < D := mul_pos (by exact_mod_cast Nat.mul_pos hr hg) (by exact_mod_cast hs)
  have hsign : rowSign positive ≠ 0 := by cases positive <;> decide
  have hinj : Function.Injective η := by
    intro a b he
    change rowSign positive * (a : ℤ) = rowSign positive * (b : ℤ) at he
    exact_mod_cast mul_left_cancel₀ hsign he
  have hj (j : ℕ) (hj : j ∈ U) : 0 < j := (mem_Icc.mp (hU hj)).1
  calc
    _ = ∑ j ∈ U, ∑ h ∈ Hs, f (g*j)*
        ((1/(j : ℝ)) • ∫ ξ : ℝ, separatedCutoff D M T ξ *
          fourier h ((-ξ/(j : ℝ) : ℝ) : UnitAddCircle)) * ρ j h := by
      apply sum_congr rfl
      intro j hj'
      dsimp only [Hs]
      rw [sum_image hinj.injOn]
      apply sum_congr rfl
      intro h hh
      have hh0 : (h : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (mem_Icc.mp hh).1)
      rw [lowTailProgressionMode_eq_affine hM (Nat.mul_pos hr hg) (hj j hj') hs
        (mul_ne_zero hsign hh0)]
      simp only [D, T, η, ρ, lowTailClass, Int.cast_neg, Int.cast_ofNat, neg_neg]
      ring
    _ = _ := by
      rw [separated_weighted_grid f g hD hM hQ T U (fun _ => Hs) hj ρ]
      apply congrArg (fun z : ℂ => ((1/Q : ℝ) : ℂ)*z)
      apply integral_congr_ae
      filter_upwards with ξ
      apply congrArg (fun z : ℂ => separatedCutoff D M T ξ * z)
      rw [bfiRowValue, sum_product]
      conv_rhs => rw [sum_comm]
      calc
        _ = ∑ j ∈ U, ∑ h ∈ Icc 1 H,
            lowTailFourierColumn f g L U Q ξ positive (lowTailClass g L x) h j *
              atom (signedAtomParameter (!forward) positive) (x.p*x.s) (L*x.d) x.k (h,j) := by
          apply sum_congr rfl
          intro j hj'
          dsimp only [Hs]
          rw [sum_image hinj.injOn]
          apply sum_congr rfl
          intro h _
          rw [lowTailFourierColumn, if_pos hj']
          have he : (-2 : ℤ)*(rowSign positive * (h : ℤ))*(rowSign (!forward)*(x.k : ℤ)) =
              signedAtomParameter (!forward) positive*(x.k : ℤ)*h := by
            unfold signedAtomParameter
            ring
          simp only [η, ρ, atom]
          rw [he] <;> ring
        _ = _ := by
          apply sum_subset hU
          intro j _ hj'
          apply sum_eq_zero
          intro h _
          simp [lowTailFourierColumn, hj']
private theorem lowTailColumn_continuous (f : ℕ → ℂ) (g L : ℕ) (U : Finset ℕ)
    (Q : ℝ) (positive : Bool) (i h j : ℕ) :
    Continuous (fun ξ => lowTailFourierColumn f g L U Q ξ positive i h j) := by
  by_cases hj : j ∈ U
  · simp only [lowTailFourierColumn, if_pos hj, separatedAlpha, fourier_coe_apply]
    fun_prop
  · simp only [lowTailFourierColumn, if_neg hj]
    exact continuous_const
private theorem lowTailCutoff_support {M R Q : ℝ} (hM : 4 ≤ M) (hR : 0 < R) (hQ : 0 < Q)
    {g L : ℕ} (hL : 0 < L) (x : ShiftRow) (hp : 0 < x.p)
    (hr : R ≤ (x.r : ℝ)) (hs : Q/2 ≤ ((g*x.s : ℕ) : ℝ)) :
    tsupport (separatedCutoff (((x.r*g : ℕ) : ℝ)*x.s) M ((-2 : ℝ)/((L : ℝ)*x.p))) ⊆
      Set.Icc 0 (6*M/(R*Q)) := by
  let D := ((x.r*g : ℕ) : ℝ)*x.s
  let T := (-2 : ℝ)/((L : ℝ)*x.p)
  have hD0 : 0 < R*Q/2 := by positivity
  have hDlb : R*Q/2 ≤ D := by
    calc
      _ = R*(Q/2) := by ring
      _ ≤ (x.r : ℝ)*((g*x.s : ℕ) : ℝ) := mul_le_mul hr hs (by positivity) (by positivity)
      _ = _ := by simp only [D, Nat.cast_mul, mul_assoc]
  have hD := hD0.trans_le hDlb
  have hN : (1 : ℝ) ≤ (L : ℝ)*x.p := by
    rw [← Nat.cast_mul]
    exact_mod_cast Nat.mul_pos hL hp
  have hT0 : T ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have hT : -T ≤ M/2 := by
    dsimp only [T]
    rw [← neg_div, neg_neg]
    exact (div_le_self (show (0 : ℝ) ≤ 2 by norm_num) hN).trans (by linarith)
  intro ξ hξ
  obtain ⟨hl, hu⟩ := separatedCutoff_tsupport_subset hD (by linarith) T hξ
  refine ⟨(div_nonneg (by linarith) hD.le).trans hl, hu.trans ?_⟩
  calc
    _ ≤ (3*M)/D := (div_le_div_iff_of_pos_right hD).mpr (by linarith)
    _ ≤ (3*M)/(R*Q/2) := div_le_div_of_nonneg_left (by positivity) hD0 hDlb
    _ = _ := by ring
theorem lowTailSignedRows_integral_bound {M R Q B : ℝ}
    (hM : 4 ≤ M) (hR : 0 < R) (hQ : 0 < Q)
    {g L H J : ℕ} (hg : 0 < g) (hL : 0 < L) (U : Finset ℕ) (hU : U ⊆ Icc 1 J)
    (forward positive : Bool) (O : Finset ShiftRow) (f : ℕ → ℂ) (W : ShiftRow → ℂ)
    (hO : ∀ x ∈ O, 0 < x.p ∧ R ≤ (x.r : ℝ) ∧ Q/2 ≤ ((g*x.s : ℕ) : ℝ))
    (hbound : ∀ ξ ∈ Set.Icc 0 (6*M/(R*Q)),
      ‖∑ x ∈ O, W x * separatedCutoff (((x.r*g : ℕ) : ℝ)*x.s) M
          ((-2 : ℝ)/((L : ℝ)*x.p)) ξ *
        bfiRowValue (signedAtomParameter (!forward) positive) H J
          (lowTailFourierColumn f g L U (Q/(2*(g : ℝ))) ξ positive (lowTailClass g L x))
            (x.p*x.s) (L*x.d) x.k‖ ≤ B) :
    ‖∑ x ∈ O, W x * (∑ j ∈ U, ∑ h ∈ Icc 1 H, f (g*j) *
      lowTailProgressionMode M L (x.r*g) x.p x.d j x.s (-2)
        (rowSign (!forward) * (x.k : ℤ)) (rowSign positive * (h : ℤ)))‖ ≤
      (12*M*(g : ℝ)/(R*Q^2))*B := by
  let q := Q/(2*(g : ℝ))
  let K := 6*M/(R*Q)
  let α (ξ : ℝ) (i h j : ℕ) := lowTailFourierColumn f g L U q ξ positive i h j
  let C (x : ShiftRow) (ξ : ℝ) :=
    separatedCutoff (((x.r*g : ℕ) : ℝ)*x.s) M ((-2 : ℝ)/((L : ℝ)*x.p)) ξ
  let F (x : ShiftRow) (ξ : ℝ) := W x*C x ξ*
    bfiRowValue (signedAtomParameter (!forward) positive) H J (α ξ (lowTailClass g L x))
      (x.p*x.s) (L*x.d) x.k
  have hq : 0 < q := by dsimp [q]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hInt (x : ShiftRow) : IntegrableOn (F x) (Set.Icc 0 K) := by
    have hrow : Continuous (fun ξ : ℝ => bfiRowValue (signedAtomParameter (!forward) positive) H J
        (α ξ (lowTailClass g L x)) (x.p*x.s) (L*x.d) x.k) := by
      unfold bfiRowValue
      exact continuous_finsetSum _ (fun y _ =>
        (lowTailColumn_continuous f g L U q positive (lowTailClass g L x) y.1 y.2).mul continuous_const)
    exact ((continuous_const.mul (separatedCutoff_continuous _ _ _)).mul hrow).continuousOn.integrableOn_Icc
  have hreturn : (∑ x ∈ O, W x * (∑ j ∈ U, ∑ h ∈ Icc 1 H, f (g*j) *
      lowTailProgressionMode M L (x.r*g) x.p x.d j x.s (-2)
        (rowSign (!forward) * (x.k : ℤ)) (rowSign positive * (h : ℤ)))) =
      ((1/q : ℝ) : ℂ) * ∫ ξ in Set.Icc 0 K, ∑ x ∈ O, F x ξ := by
    rw [integral_finsetSum O (fun x _ => hInt x), mul_sum]
    apply sum_congr rfl
    intro x hx
    obtain ⟨hp, hr, hs⟩ := hO x hx
    have hr0 : 0 < x.r := by exact_mod_cast hR.trans_le hr
    have hs0 : 0 < x.s := by
      have hm : 0 < g*x.s := by exact_mod_cast (show 0 < Q/2 by positivity).trans_le hs
      by_contra! hz
      have he : x.s = 0 := by omega
      simp [he] at hm
    have hsupport : tsupport (C x) ⊆ Set.Icc 0 K := lowTailCutoff_support hM hR hQ hL x hp hr hs
    have hfixed : (∫ ξ : ℝ, F x ξ) = ∫ ξ in Set.Icc 0 K, F x ξ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro ξ hi
      have hzero : C x ξ = 0 := by
        by_contra hn
        exact hi (hsupport (subset_closure (show ξ ∈ Function.support (C x) from hn)))
      simp [F, hzero]
    rw [lowTailSignedRow_eq_integral f (by linarith) hq hg U hU forward positive x hr0 hs0]
    rw [← hfixed]
    simp only [F, C, α, mul_assoc, integral_const_mul]
    ring
  rw [hreturn, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1/q)]
  have hI := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun ξ => ∑ x ∈ O, F x ξ)
    (s := Set.Icc 0 K) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) hbound
  rw [Real.volume_real_Icc_of_le hK, sub_zero] at hI
  apply (mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq
  dsimp only [q, K]
  rw [one_div, inv_div]
  field_simp
  <;> ring
end H1LowTail
end
end
/- H1CFourierReindex -/
section
noncomputable section
open Finset TwinH2.BFISection8 TwinH2.Linnik
open scoped BigOperators Classical ComplexConjugate
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
private theorem shiftGuard_mul_left_iff {L g r p d : ℕ} (hL : 0 < L)
    (hc : L.Coprime (r*g)) (forward : Bool) :
    physicalShiftGuard forward g r (L*p) (L*d) ↔ physicalShiftGuard forward g r p d := by
  have hm : Nat.ModEq (r*g) (L*p) (L*d) ↔ Nat.ModEq (r*g) p d :=
    ⟨Nat.ModEq.cancel_left_of_coprime hc.symm.gcd_eq_one, fun h => h.mul_left L⟩
  cases forward <;> simp [physicalShiftGuard, hm, Nat.mul_lt_mul_left hL]
theorem lowTailDoubleGcdShiftReindex (P U V : Finset ℕ) {g L : ℕ}
    (hg : 0 < g) (hL : 0 < L) (forward : Bool) (F : BoxKernel) :
    bfiCellSum P U V (fun r i b n₁ n₂ =>
      if n₁.gcd n₂ = L ∧ i.gcd b = g ∧ L.Coprime (r*g) ∧
        physicalShiftGuard forward g r n₁ n₂ then F r i b n₁ n₂ else 0) =
    ∑ x ∈ physicalShiftRows forward g V (reducedGcdAxis g U) (reducedGcdAxis L P),
      ∑ j ∈ reducedGcdAxis g U, if j.Coprime x.s ∧ x.p.Coprime x.d ∧ L.Coprime (x.r*g)
        then F x.r (g*j) (g*x.s) (L*x.p) (L*x.d) else 0 := by
  let K : BoxKernel := fun r i b p d =>
    if p.Coprime d ∧ L.Coprime (r*g) then F r i b (L*p) (L*d) else 0
  calc
    _ = bfiCellSum (reducedGcdAxis L P) U V (fun r i b p d =>
          if i.gcd b = g ∧ physicalShiftGuard forward g r p d then K r i b p d else 0) := by
      unfold bfiCellSum
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro b _
      let G (n₁ n₂ : ℕ) : ℂ := if i.gcd b = g ∧ L.Coprime (r*g) ∧
        physicalShiftGuard forward g r n₁ n₂ then F r i b n₁ n₂ else 0
      calc
        _ = ∑ n₁ ∈ P, ∑ n₂ ∈ P, if n₁.gcd n₂ = L then G n₁ n₂ else 0 := by
          apply sum_congr rfl
          intro n₁ _
          apply sum_congr rfl
          intro n₂ _
          by_cases h : n₁.gcd n₂ = L <;> simp [G, h]
        _ = ∑ p ∈ reducedGcdAxis L P, ∑ d ∈ reducedGcdAxis L P,
            if p.Coprime d then G (L*p) (L*d) else 0 := sum_gcd_fiber_to_axes L hL P G
        _ = _ := by
          apply sum_congr rfl
          intro p _
          apply sum_congr rfl
          intro d _
          by_cases hc : L.Coprime (r*g)
          · rw [show G (L*p) (L*d) = (if i.gcd b = g ∧ physicalShiftGuard forward g r p d
                  then F r i b (L*p) (L*d) else 0) from by
                unfold G
                have hm := shiftGuard_mul_left_iff (p := p) (d := d) hL hc forward
                by_cases htest : i.gcd b = g ∧ physicalShiftGuard forward g r p d
                · have htest' : i.gcd b = g ∧ L.Coprime (r*g) ∧
                      physicalShiftGuard forward g r (L*p) (L*d) := ⟨htest.1, hc, hm.mpr htest.2⟩
                  rw [if_pos htest', if_pos htest]
                · have htest' : ¬ (i.gcd b = g ∧ L.Coprime (r*g) ∧
                      physicalShiftGuard forward g r (L*p) (L*d)) := fun hh => htest ⟨hh.1, hm.mp hh.2.2⟩
                  rw [if_neg htest', if_neg htest]]
            by_cases hpd : p.Coprime d
            · simp only [if_pos hpd, K, if_pos (show p.Coprime d ∧ L.Coprime (r*g) from ⟨hpd, hc⟩)]
            · have hk : ¬ (p.Coprime d ∧ L.Coprime (r*g)) := fun hh => hpd hh.1
              simp only [if_neg hpd, K, if_neg hk, ite_self]
          · have hh : ¬ (i.gcd b = g ∧ L.Coprime (r*g) ∧ physicalShiftGuard forward g r (L*p) (L*d)) :=
              fun hh => hc hh.2.1
            have hk : ¬ (p.Coprime d ∧ L.Coprime (r*g)) := fun h => hc h.2
            simp only [G, if_neg hh, K, if_neg hk, ite_self]
    _ = _ := by
      rw [bfiCellSum_gcd_shift_reindex (reducedGcdAxis L P) U V g hg forward K]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro j _
      by_cases h : j.Coprime x.s
      · rw [if_pos h]
        by_cases hK : x.p.Coprime x.d ∧ L.Coprime (x.r*g)
        · simp only [K, if_pos hK, if_pos (show j.Coprime x.s ∧ x.p.Coprime x.d ∧ L.Coprime (x.r*g) from ⟨h, hK⟩)]
        · have hrow : ¬ (j.Coprime x.s ∧ x.p.Coprime x.d ∧ L.Coprime (x.r*g)) := fun hh => hK hh.2
          simp only [K, if_neg hK, if_neg hrow]
      · have ht : ¬ (j.Coprime x.s ∧ x.p.Coprime x.d ∧ L.Coprime (x.r*g)) := fun hz => h hz.1
        rw [if_neg h, if_neg ht]
private theorem compatible_shift_guard {r i b n₁ n₂ g L : ℕ}
    (hn : n₁.gcd n₂ = L) (hi : i.gcd b = g)
    (hc : WCompatible (r*i) (r*b) n₁ n₂) :
    L.Coprime (r*g) ∧ Nat.ModEq (r*g) n₁ n₂ := by
  have hL : L ∣ n₁ := by rw [← hn]; exact Nat.gcd_dvd_left _ _
  have hg : g ∣ i := by rw [← hi]; exact Nat.gcd_dvd_left _ _
  have hr : r*g ∣ r*i := Nat.mul_dvd_mul_left r hg
  refine ⟨((hc.1.of_dvd_right hr).symm.of_dvd_right hL).symm, ?_⟩
  simpa only [Nat.gcd_mul_left, hi] using hc.2.2
theorem lowTailCompatibleCellReindex (P U V : Finset ℕ) {g L : ℕ}
    (hg : 0 < g) (hL : 0 < L) (forward : Bool) (F : BoxKernel) :
    bfiCellSum P U V (fun r i b n₁ n₂ =>
      if n₁.gcd n₂ = L ∧ i.gcd b = g ∧ (if forward then n₁ < n₂ else n₂ < n₁) ∧
        WCompatible (r*i) (r*b) n₁ n₂ then F r i b n₁ n₂ else 0) =
    ∑ x ∈ physicalShiftRows forward g V (reducedGcdAxis g U) (reducedGcdAxis L P),
      ∑ j ∈ reducedGcdAxis g U, if j.Coprime x.s ∧ x.p.Coprime x.d ∧ L.Coprime (x.r*g) then
        (if WCompatible (x.r*(g*j)) (x.r*(g*x.s)) (L*x.p) (L*x.d)
          then F x.r (g*j) (g*x.s) (L*x.p) (L*x.d) else 0) else 0 := by
  let K : BoxKernel := fun r i b n₁ n₂ =>
    if WCompatible (r*i) (r*b) n₁ n₂ then F r i b n₁ n₂ else 0
  calc
    _ = bfiCellSum P U V (fun r i b n₁ n₂ =>
        if n₁.gcd n₂ = L ∧ i.gcd b = g ∧ L.Coprime (r*g) ∧
          physicalShiftGuard forward g r n₁ n₂ then K r i b n₁ n₂ else 0) := by
      apply congrArg (bfiCellSum P U V)
      funext r i b n₁ n₂
      by_cases hn : n₁.gcd n₂ = L
      · by_cases hi : i.gcd b = g
        · by_cases hc : WCompatible (r*i) (r*b) n₁ n₂
          · obtain ⟨hLr, hm⟩ := compatible_shift_guard hn hi hc
            by_cases ho : if forward then n₁ < n₂ else n₂ < n₁
            · have ht : n₁.gcd n₂ = L ∧ i.gcd b = g ∧ (if forward then n₁ < n₂ else n₂ < n₁) ∧
                  WCompatible (r*i) (r*b) n₁ n₂ := ⟨hn, hi, ho, hc⟩
              have hguard : n₁.gcd n₂ = L ∧ i.gcd b = g ∧ L.Coprime (r*g) ∧
                  physicalShiftGuard forward g r n₁ n₂ := ⟨hn, hi, hLr, ho, hm⟩
              simp only [if_pos ht, if_pos hguard, K, if_pos hc]
            · have ht : ¬ (n₁.gcd n₂ = L ∧ i.gcd b = g ∧ (if forward then n₁ < n₂ else n₂ < n₁) ∧
                  WCompatible (r*i) (r*b) n₁ n₂) := fun h => ho h.2.2.1
              have hguard : ¬ (n₁.gcd n₂ = L ∧ i.gcd b = g ∧ L.Coprime (r*g) ∧
                  physicalShiftGuard forward g r n₁ n₂) := fun h => ho h.2.2.2.1
              rw [if_neg ht, if_neg hguard]
          · simp [K, hc]
        · simp [hi]
      · simp [hn]
    _ = _ := by
      simpa only [K] using lowTailDoubleGcdShiftReindex P U V hg hL forward K
theorem lowTailOriginalColumn_eq_mode (M : ℝ) {g L j : ℕ}
    (hg : 0 < g) (hL : 0 < L) (hj : 0 < j) (forward : Bool) (x : ShiftRow)
    (hr : 0 < x.r) (hs : 0 < x.s) (hp : 0 < x.p) (hshift : shiftAt forward g x)
    (hLp : L.Coprime x.p) (hpd : x.p.Coprime x.d)
    (hcommon : (L*x.p).Coprime (x.r*g)) (hsecond : (L*x.d).Coprime (x.r*(g*x.s)))
    (h : ℤ) :
    (if j.Coprime x.s ∧ WCompatible (x.r*(g*j)) (x.r*(g*x.s)) (L*x.p) (L*x.d)
      then wPoissonFrequency M (-2) (x.r*(g*j)) (x.r*(g*x.s)) (L*x.p) (L*x.d) h else 0) =
      lowTailProgressionMode M L (x.r*g) x.p x.d j x.s (-2)
        (rowSign (!forward)*(x.k : ℤ)) h := by
  let S := x.r*g
  let k := rowSign (!forward)*(x.k : ℤ)
  have hq : x.r*(g*j) = S*j := by simp only [S, mul_assoc]
  have ht : x.r*(g*x.s) = S*x.s := by simp only [S, mul_assoc]
  rw [hq, ht]
  by_cases hc : (L*x.p).Coprime j ∧ j.Coprime x.s
  · have hdiff := row_shift_difference (r := x.r) (t := g) (p := x.p) (d := x.d)
      (s := x.s) (k := x.k) forward hshift
    have he : (x.p : ℤ)-x.d = (S : ℤ)*k := by
      cases forward <;> simp [rowSign, S, k] at hdiff ⊢ <;> linear_combination -hdiff
    have h₁ : (L*x.p).Coprime (S*j) := hcommon.mul_right hc.1
    have h₂ : (L*x.d).Coprime (S*x.s) := ht ▸ hsecond
    have hm : Nat.ModEq S (L*x.p) (L*x.d) := by
      rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
      refine ⟨-(L : ℤ)*k, ?_⟩
      push_cast
      linear_combination -(L : ℤ)*he
    have hw : WCompatible (S*j) (S*x.s) (L*x.p) (L*x.d) := by
      refine ⟨h₁, h₂, ?_⟩
      simpa only [Nat.gcd_mul_left, hc.2.gcd_eq_one, mul_one] using hm
    letI : NeZero L := ⟨Nat.ne_of_gt hL⟩
    letI : NeZero (x.p*x.s) := ⟨Nat.ne_of_gt (Nat.mul_pos hp hs)⟩
    letI : NeZero (S*j*x.s) := ⟨Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hr hg) hj) hs)⟩
    rw [if_pos ⟨hc.2, hw⟩]
    exact (lowTailProgressionMode_eq_wPoissonFrequency (M := M) (a := -2)
      he hLp hpd h₁ h₂ hc.2 h).symm
  · have hz : ¬ (j.Coprime x.s ∧ WCompatible (S*j) (S*x.s) (L*x.p) (L*x.d)) :=
      fun hw => hc ⟨(Nat.coprime_mul_iff_right.mp hw.2.1).2, hw.1⟩
    rw [if_neg hz, lowTailProgressionMode_zero_of_bad_column M L (x.r*g) x.p x.d j x.s (-2)
      (rowSign (!forward)*(x.k : ℤ)) h hc]
private def lowTailOuterRows (P U V : Finset ℕ) (g L : ℕ) (forward : Bool) : Finset ShiftRow :=
  (physicalShiftRows forward g V (reducedGcdAxis g U) (reducedGcdAxis L P)).filter
    (fun x => x.p.Coprime x.d ∧ (L*x.p).Coprime (x.r*g) ∧ (L*x.d).Coprime (x.r*(g*x.s)))
theorem lowTailPhysicalFourierCell (P U V : Finset ℕ) {g L : ℕ}
    (hg : 0 < g) (hL : 0 < L) (hP : ∀ n ∈ P, 0 < n ∧ Squarefree n)
    (hU : ∀ j ∈ U, 0 < j) (hV : ∀ r ∈ V, 0 < r)
    (forward positive : Bool) (M : ℝ) (H : ℕ) (β f : ℕ → ℂ) :
    bfiCellSum P U V (fun r i b n₁ n₂ =>
      if n₁.gcd n₂ = L ∧ i.gcd b = g ∧ (if forward then n₁ < n₂ else n₂ < n₁) ∧
        WCompatible (r*i) (r*b) n₁ n₂ then
        β n₁ * conj (β n₂) * f i * conj (f b) * ∑ h ∈ Icc 1 H,
          wPoissonFrequency M (-2) (r*i) (r*b) n₁ n₂ (rowSign positive*(h : ℤ))
      else 0) =
    ∑ x ∈ lowTailOuterRows P U V g L forward,
      (β (L*x.p)*conj (β (L*x.d))*conj (f (g*x.s))) *
        ∑ j ∈ reducedGcdAxis g U, f (g*j) * ∑ h ∈ Icc 1 H,
          lowTailProgressionMode M L (x.r*g) x.p x.d j x.s (-2)
            (rowSign (!forward)*(x.k : ℤ)) (rowSign positive*(h : ℤ)) := by
  let A := reducedGcdAxis g U
  let B := reducedGcdAxis L P
  let O := physicalShiftRows forward g V A B
  let K : BoxKernel := fun r i b n₁ n₂ => β n₁ * conj (β n₂) * f i * conj (f b) *
    ∑ h ∈ Icc 1 H, wPoissonFrequency M (-2) (r*i) (r*b) n₁ n₂ (rowSign positive*(h : ℤ))
  let good (x : ShiftRow) := x.p.Coprime x.d ∧ (L*x.p).Coprime (x.r*g) ∧
    (L*x.d).Coprime (x.r*(g*x.s))
  let W (x : ShiftRow) := β (L*x.p)*conj (β (L*x.d))*conj (f (g*x.s))
  calc
    _ = ∑ x ∈ O, ∑ j ∈ A, if j.Coprime x.s ∧ x.p.Coprime x.d ∧ L.Coprime (x.r*g) then
        (if WCompatible (x.r*(g*j)) (x.r*(g*x.s)) (L*x.p) (L*x.d)
          then K x.r (g*j) (g*x.s) (L*x.p) (L*x.d) else 0) else 0 :=
      lowTailCompatibleCellReindex P U V hg hL forward K
    _ = _ := by
      change _ = ∑ x ∈ O.filter good, W x * ∑ j ∈ A, f (g*j) * ∑ h ∈ Icc 1 H,
        lowTailProgressionMode M L (x.r*g) x.p x.d j x.s (-2)
          (rowSign (!forward)*(x.k : ℤ)) (rowSign positive*(h : ℤ))
      rw [sum_filter]
      apply sum_congr rfl
      intro x hx
      by_cases hgood : good x
      · obtain ⟨hr, hs, hp, _, _, hshift⟩ := physical_shift_rows_spec forward g hg V A B hV hx
        have hpd := hgood.1
        have hcommon := hgood.2.1
        have hsecond := hgood.2.2
        have hLp : L.Coprime x.p := Nat.coprime_of_squarefree_mul (hP _ ((mem_reducedGcdAxis hL P).mp hp)).2
        have hLc : L.Coprime (x.r*g) := (hcommon.symm.of_dvd_right (dvd_mul_right L x.p)).symm
        have hp₀ : 0 < x.p := Nat.pos_of_mul_pos_left (hP _ ((mem_reducedGcdAxis hL P).mp hp)).1
        have hs₀ : 0 < x.s := Nat.pos_of_mul_pos_left (hU _ ((mem_reducedGcdAxis hg U).mp hs))
        conv_rhs => rw [if_pos hgood, mul_sum]
        apply sum_congr rfl
        intro j hj
        have hj₀ : 0 < j := Nat.pos_of_mul_pos_left (hU _ ((mem_reducedGcdAxis hg U).mp hj))
        let U₁ (h : ℤ) : ℂ :=
          if j.Coprime x.s ∧ WCompatible (x.r*(g*j)) (x.r*(g*x.s)) (L*x.p) (L*x.d)
          then wPoissonFrequency M (-2) (x.r*(g*j)) (x.r*(g*x.s)) (L*x.p) (L*x.d) h else 0
        calc
          _ = W x * (f (g*j) * ∑ h ∈ Icc 1 H, U₁ (rowSign positive*(h : ℤ))) := by
            by_cases hjc : j.Coprime x.s
            · rw [if_pos (show j.Coprime x.s ∧ x.p.Coprime x.d ∧ L.Coprime (x.r*g) from ⟨hjc, hpd, hLc⟩)]
              by_cases hw : WCompatible (x.r*(g*j)) (x.r*(g*x.s)) (L*x.p) (L*x.d)
              · have hcol : j.Coprime x.s ∧ WCompatible (x.r*(g*j)) (x.r*(g*x.s)) (L*x.p) (L*x.d) := ⟨hjc, hw⟩
                simp only [if_pos hw, U₁, if_pos hcol, K, W]
                ring
              · have hcol : ¬ (j.Coprime x.s ∧ WCompatible (x.r*(g*j)) (x.r*(g*x.s)) (L*x.p) (L*x.d)) :=
                  fun hh => hw hh.2
                simp only [if_neg hw, U₁, if_neg hcol, sum_const_zero, mul_zero]
            · have hrow : ¬ (j.Coprime x.s ∧ x.p.Coprime x.d ∧ L.Coprime (x.r*g)) := fun hh => hjc hh.1
              have hcol : ¬ (j.Coprime x.s ∧ WCompatible (x.r*(g*j)) (x.r*(g*x.s)) (L*x.p) (L*x.d)) :=
                fun hh => hjc hh.1
              simp only [if_neg hrow, U₁, if_neg hcol, sum_const_zero, mul_zero]
          _ = _ := by
            apply congrArg (fun z : ℂ => W x * (f (g*j) * z))
            apply sum_congr rfl
            intro h _
            exact lowTailOriginalColumn_eq_mode M hg hL hj₀ forward x (hV _ hr) hs₀ hp₀
              hshift hLp hpd hcommon hsecond (rowSign positive*(h : ℤ))
      · rw [if_neg hgood]
        apply sum_eq_zero
        intro j _
        by_cases htests : j.Coprime x.s ∧ x.p.Coprime x.d ∧ L.Coprime (x.r*g)
        · by_cases hw : WCompatible (x.r*(g*j)) (x.r*(g*x.s)) (L*x.p) (L*x.d)
          · have hd : x.r*g ∣ x.r*(g*j) := ⟨j, by ring⟩
            exact (hgood ⟨htests.2.1, hw.1.of_dvd_right hd, hw.2.1⟩).elim
          · simp only [if_pos htests, if_neg hw]
        · rw [if_neg htests]
end H1LowTail
end
end
/- H1BTypeIIFullLevelPhysical -/
section
noncomputable section
open Finset TwinH2.BFISection8 TwinH2.Linnik TwinH2.MaynardW4
open scoped BigOperators Classical ComplexConjugate
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
private theorem fullLevelPhaseNeg_eq_conj (c j : ℕ) (y b : ℤ) :
    phase c j (-y) b = conj (phase c j y b) := by
  by_cases hc : c = 0
  · simp [phase, hc]
  letI : NeZero c := ⟨hc⟩
  by_cases hb : IsUnit (b : ZMod c)
  · have hzero : phase c 1 0 b = 1 := by
      rw [phase_eq_inverse c 1 0 b (by simp) hb]
      simp
    simpa [hzero] using
      (phase_mul_conj c 1 j b 1 0 y).symm
  · by_cases hj : c.Coprime j
    · simp only [phase, dif_neg hc, if_pos hj, reciprocalPhase, if_neg hb, map_zero]
    · simp only [phase, dif_neg hc, if_neg hj, map_zero]
private theorem fullLevelConjugate_bfiRowValue (A : ℤ) (H J : ℕ) (α : ℕ → ℕ → ℂ) (c d k : ℕ) :
    conj (bfiRowValue A H J α c d k) =
      bfiRowValue (-A) H J (fun h j => conj (α h j)) c d k := by
  unfold bfiRowValue
  rw [map_sum]
  apply sum_congr rfl
  intro y _
  simp only [atom, map_mul, ← fullLevelPhaseNeg_eq_conj, neg_mul]
private theorem fullLevelRowSum_norm_shift_neg (A : ℤ) (H J g L : ℕ) (O : Finset ShiftRow)
    (W : ShiftRow → ℂ) (α : ℕ → ℕ → ℕ → ℂ) :
    ‖∑ x ∈ O, W x*bfiRowValue (-A) H J (α (lowTailClass g L x))
        (x.p*x.s) (L*x.d) x.k‖ =
      ‖∑ x ∈ O, conj (W x)*bfiRowValue A H J (fun h j => conj (α (lowTailClass g L x) h j))
        (x.p*x.s) (L*x.d) x.k‖ := by
  have he : conj (∑ x ∈ O, W x*bfiRowValue (-A) H J (α (lowTailClass g L x))
        (x.p*x.s) (L*x.d) x.k) =
      ∑ x ∈ O, conj (W x)*bfiRowValue A H J (fun h j => conj (α (lowTailClass g L x) h j))
        (x.p*x.s) (L*x.d) x.k := by
    rw [map_sum]
    apply sum_congr rfl
    intro x _
    rw [map_mul, fullLevelConjugate_bfiRowValue, neg_neg]
  rw [← he, Complex.norm_conj]
end H1LowTail
end
end
/- H1CFourierTruncation -/
section
noncomputable section
open Finset TwinH2.BFISection8 TwinH2.Linnik TwinH2.MaynardW4
open scoped BigOperators FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
theorem signedFrequencyWindow (F : ℤ → ℂ) (h₀ : F 0 = 0) (H : ℕ) :
    (∑ h ∈ Icc (-(H : ℤ)) H, F h) =
      (∑ h ∈ Icc 1 H, F (rowSign true*(h : ℤ))) +
        ∑ h ∈ Icc 1 H, F (rowSign false*(h : ℤ)) := by
  simp only [rowSign, if_true, Bool.false_eq_true, if_false, one_mul, neg_one_mul]
  have hi (n : ℕ) : Icc (-(↑(n+1) : ℤ)) ↑(n+1) =
      insert (-(↑(n+1) : ℤ)) (insert (↑(n+1) : ℤ) (Icc (-(n : ℤ)) n)) := by
    ext x
    simp only [mem_Icc, mem_insert, Nat.cast_add, Nat.cast_one]
    omega
  have hn (n : ℕ) : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  induction H with
  | zero => simp [h₀]
  | succ H ih =>
    have hp : (↑(H+1) : ℤ) ∉ Icc (-(H : ℤ)) H := by simp
    have hm : (-(↑(H+1) : ℤ)) ∉ insert (↑(H+1) : ℤ) (Icc (-(H : ℤ)) H) := by
      simp only [mem_insert, mem_Icc, Nat.cast_add, Nat.cast_one]
      omega
    have hk : H+1 ∉ Icc 1 H := by simp
    rw [hi H, hn H]
    simp only [sum_insert hm, sum_insert hp, sum_insert hk, ih]
    ring
end H1LowTail
end
end
/- H1CFourierGcdSum -/
section
noncomputable section
open Finset TwinH2.Linnik
open scoped BigOperators Classical ComplexConjugate
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
private theorem bfiCellSum_sum (P U V : Finset ℕ) {ι : Type*} (T : Finset ι)
    (F : ι → BoxKernel) :
    bfiCellSum P U V (fun s i j n₁ n₂ => ∑ u ∈ T, F u s i j n₁ n₂) =
      ∑ u ∈ T, bfiCellSum P U V (F u) := by
  induction T using Finset.induction_on with
  | empty => simp [bfiCellSum]
  | @insert u T hu ih =>
    simp only [sum_insert hu]
    rw [← ih]
    simp only [bfiCellSum, sum_add_distrib]
private def lowTailTruncatedFourierCell (M : ℝ) (β f : ℕ → ℂ) (H g L : ℕ)
    (forward positive : Bool) : BoxKernel := fun s i j n₁ n₂ =>
  if n₁.gcd n₂ = L ∧ i.gcd j = g ∧ (if forward then n₁ < n₂ else n₂ < n₁) ∧
    WCompatible (s*i) (s*j) n₁ n₂ then
    β n₁*conj (β n₂)*f i*conj (f j) * ∑ h ∈ Icc 1 H,
      wPoissonFrequency M (-2) (s*i) (s*j) n₁ n₂ (rowSign positive*(h : ℤ))
  else 0
private def lowTailTruncatedOffDiagonal (M : ℝ) (β f : ℕ → ℂ) (H : ℕ → ℕ) : BoxKernel :=
  fun s i j n₁ n₂ =>
    if n₁ ≠ n₂ ∧ WCompatible (s*i) (s*j) n₁ n₂ then
      β n₁*conj (β n₂)*f i*conj (f j) *
        ∑ h ∈ Icc (-(H (i.gcd j) : ℤ)) (H (i.gcd j) : ℤ),
          wPoissonFrequency M (-2) (s*i) (s*j) n₁ n₂ h
    else 0
theorem lowTailTruncatedOffDiagonal_eq_gcd_sum (M : ℝ) (P U V G D : Finset ℕ)
    (β f : ℕ → ℂ) (H : ℕ → ℕ)
    (hG : ∀ i ∈ U, ∀ j ∈ U, i.gcd j ∈ G)
    (hD : ∀ n₁ ∈ P, ∀ n₂ ∈ P, n₁.gcd n₂ ∈ D) :
    bfiCellSum P U V (lowTailTruncatedOffDiagonal M β f H) =
      ∑ g ∈ G, ∑ L ∈ D, ∑ forward : Bool, ∑ positive : Bool,
        bfiCellSum P U V (lowTailTruncatedFourierCell M β f (H g) g L forward positive) := by
  simp_rw [← bfiCellSum_sum]
  unfold bfiCellSum
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro n₁ hn₁
  apply sum_congr rfl
  intro n₂ hn₂
  dsimp only
  rw [sum_eq_single_of_mem (i.gcd j) (hG i hi j hj)]
  · rw [sum_eq_single_of_mem (n₁.gcd n₂) (hD n₁ hn₁ n₂ hn₂)]
    · have hzero : wPoissonFrequency M (-2) (s*i) (s*j) n₁ n₂ 0 = 0 := by
        simp [wPoissonFrequency, dyadicCutoffPoissonRemainder]
      have hfreq := signedFrequencyWindow (wPoissonFrequency M (-2) (s*i) (s*j) n₁ n₂)
        hzero (H (i.gcd j))
      have hb : (univ : Finset Bool) = {true, false} := by decide
      simp only [hb, sum_insert (by decide : true ∉ ({false} : Finset Bool)), sum_singleton]
      rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
      · have hnlt := not_lt_of_ge hlt.le
        by_cases hc : WCompatible (s*i) (s*j) n₁ n₂ <;>
          simp [lowTailTruncatedOffDiagonal, lowTailTruncatedFourierCell, hlt, hlt.ne, hnlt, hc,
            hfreq, mul_add]
      · simp [lowTailTruncatedOffDiagonal, lowTailTruncatedFourierCell]
      · have hnlt := not_lt_of_ge hgt.le
        by_cases hc : WCompatible (s*i) (s*j) n₁ n₂ <;>
          simp [lowTailTruncatedOffDiagonal, lowTailTruncatedFourierCell, hgt, hgt.ne', hnlt, hc,
            hfreq, mul_add]
    · intro L _ hL
      simp [lowTailTruncatedFourierCell, Ne.symm hL]
  · intro g _ hg
    simp [lowTailTruncatedFourierCell, Ne.symm hg]
end H1LowTail
end
end
/- H1BTypeIIFullLevelOffDiagonal -/
section
noncomputable section
open Finset TwinH2.Linnik
open scoped BigOperators Classical ComplexConjugate
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
private def fullLevelGcdAllowed (X t v κ : ℝ) (g : ℕ) : Prop :=
  let γ := Real.log (g : ℝ)/Real.log X
  v ≤ 1-(2-t)/3+γ-2*(κ/100) ∧
    4*((2-t)/3)-2-3*κ+6*(κ/100) ≤ v/2+3*γ
end H1LowTail
end
end
/- H1BTypeIIILogAbsorption -/
section
noncomputable section
namespace H1Tail.TypeIII
end H1Tail.TypeIII
end
end
/- H1BTypeIIIDivisorSubpower -/
section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
noncomputable section
namespace H1Tail.TypeIII
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelPrice -/
section
noncomputable section
open Finset TwinH2.CommonModulusLS
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped BigOperators Classical
namespace H1LowTail
section
variable [hInput : TailBalancedBadFourier.Inputs]
include hInput
theorem fullLevelDivisorMultiplicity {κ : ℝ} (hκ : 0 < κ) :
    ∃ B > (0 : ℝ), ∀ (x v r : ℝ), 1 < x → v+r ≤ 1 →
      ∃ m : ℕ, (m : ℝ) ≤ B*x^(κ/100) ∧
        ∀ c ∈ Icc 1 ⌊2*x^v*x^r⌋₊, c.divisors.card ≤ m :=
  hInput.divisors κ hκ
end
end H1LowTail
end
end
/- H1BTypeIIFullLevelZeroSquare -/
section
noncomputable section
open Filter Finset TwinH2.Linnik H1Tail.TypeIII
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped BigOperators Classical Topology
namespace H1LowTail
private def fullLevelBadFourierSum (x t v r s κ M : ℝ) (P U V : Finset ℕ) (β f : ℕ → ℝ) : ℂ :=
  let γ := fun g : ℕ => Real.log (g : ℝ)/Real.log x
  let H := fun g : ℕ => ⌊x^(v+2*(r-γ g)+(s+γ g)-1+κ/100)⌋₊
  bfiCellSum P U V (lowTailTruncatedOffDiagonal M (fun n => (β n : ℂ)) (fun i => (f i : ℂ))
    (fun g => if 4*((2-t)/3)-2-3*κ+6*(κ/100) ≤ v/2+3*γ g then 0 else H g))
end H1LowTail
end
end
/- H1BTypeIIIHardHBWuDyadicReturn -/
section
noncomputable section
open Finset Filter H1ShellCounts TwinH2 TwinH2.Iwaniec H1Transfer
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical BigOperators Topology
namespace H1Tail.TypeIII
private def hardHBWuFirstDyadicRange (x : ℝ) : Finset ℕ :=
  range (Nat.log 2 (⌊2*x+2⌋₊-1)+1)
theorem hardHBWuFirstDyadicRange_card_le {x : ℝ} (hx : 1 ≤ x) (hlog : 1 ≤ Real.log x) :
    ((hardHBWuFirstDyadicRange x).card : ℝ) ≤ (3+1/Real.log 2)*Real.log x := by
  let N := ⌊2*x+2⌋₊-1
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hN : 0 < N := by
    have hfloor : 2 ≤ ⌊2*x+2⌋₊ := Nat.le_floor (by norm_num; linarith only [hx])
    change 0 < ⌊2*x+2⌋₊-1
    omega
  have hUp : (N : ℝ) ≤ 4*x := calc
    _ ≤ (⌊2*x+2⌋₊ : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
    _ ≤ 2*x+2 := Nat.floor_le (by positivity)
    _ ≤ 4*x := by linarith
  have hpow : (2 : ℝ)^(Nat.log 2 N) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hN.ne'
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h := Real.log_le_log (by positivity : 0 < (2 : ℝ)^(Nat.log 2 N)) (hpow.trans hUp)
  have hlog4 : Real.log (4 : ℝ) = 2*Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
  have hLog : (Nat.log 2 N : ℝ)*Real.log 2 ≤ 2*Real.log 2+Real.log x := by
    simpa only [Real.log_pow,Nat.cast_ofNat,Real.log_mul (by norm_num : (4 : ℝ) ≠ 0)
      hx₀.ne',hlog4] using h
  change ((range (Nat.log 2 N+1)).card : ℝ) ≤ _
  rw [card_range,Nat.cast_add,Nat.cast_one]
  have hidx : (Nat.log 2 N : ℝ) ≤ 2+Real.log x/Real.log 2 := calc
    _ ≤ (2*Real.log 2+Real.log x)/Real.log 2 := (le_div_iff₀ hlog2).mpr hLog
    _ = _ := by field_simp [hlog2.ne'] <;> ring
  calc
    _ ≤ 3+Real.log x/Real.log 2 := (add_le_add hidx (le_refl 1)).trans_eq (by ring)
    _ = 3+Real.log x*(Real.log 2)⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ 3*Real.log x+Real.log x*(Real.log 2)⁻¹ := add_le_add (by linarith only [hlog]) (le_refl _)
    _ = _ := by rw [one_div]; ring
end H1Tail.TypeIII
end
end
/- H1WuDyad -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
private def span (x : ℝ) := range (Nat.log 2 ⌊x⌋₊ + 1)
end H1Tail.Flow.PrimeBox
end
end
/- H1WuMerged -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
theorem card_span {x : ℝ} (hx : 1 ≤ x) (hl : 1 ≤ log x) :
    ((span x).card : ℝ) ≤ (3+1/log 2)*log x := by
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans (hardHBWuFirstDyadicRange_card_le hx hl)
  apply range_mono
  apply Nat.add_le_add_right
  apply Nat.log_mono_right
  have h : ⌊x⌋₊+1 ≤ ⌊2*x+2⌋₊ := Nat.le_floor (by push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ x)])
  omega
end H1Tail.Flow.PrimeBox
end
end
/- H1ABackBFISpectrumSquare -/
section
noncomputable section
open Finset TwinH2.BFISection8
open scoped BigOperators
namespace H1Head.BFI
private def bfiSpectrumKey (i : Index) : ℤ × ℕ :=
  (indexY (-2) i, indexZ i)
end H1Head.BFI
end
end
/- H1S1BFISection8Energy -/
section
open Finset TwinH2.BFISection8
open H1Head.BFI H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Transfer
noncomputable section
private def bfiSection8WeightedRect (C D : Finset ℕ) (f : ℕ → ℕ → ℝ) (z : ℕ) (y : ℤ) : ℂ :=
  ∑ c ∈ C, ∑ d ∈ D, (f c d:ℂ)*TwinH2.MaynardW4.phase c z y d
private def bfiSection8WeightedEnergy (C D : Finset ℕ) (f : ℕ → ℕ → ℝ) (K H Q : ℕ)
    (α : ℕ → ℕ → ℂ) : ℝ :=
  ∑ c ∈ C, ∑ d ∈ D, f c d * ∑ k ∈ Icc 1 K,
    ‖∑ x ∈ Icc 1 H ×ˢ Icc 1 Q, α x.1 x.2*atom (-2) c d k x‖^2
theorem bfiSection8_weightedEnergy_eq_signed (C D : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (K H Q : ℕ) (α : ℕ → ℕ → ℂ) :
    (bfiSection8WeightedEnergy C D f K H Q α:ℂ) =
      ∑ i ∈ carrier K H Q, coefficient α i*bfiSection8WeightedRect C D f (indexZ i) (indexY (-2) i) := by
  let G (c d : ℕ) (i : Index) := (f c d:ℂ)*coefficient α i*
    TwinH2.MaynardW4.phase c (indexZ i) (indexY (-2) i) d
  have he (c d : ℕ) : (f c d:ℂ)*∑ k ∈ Icc 1 K,
       ((‖∑ x ∈ Icc 1 H ×ˢ Icc 1 Q, α x.1 x.2*atom (-2) c d k x‖^2:ℝ):ℂ) =
       ∑ i ∈ carrier K H Q,G c d i := by
    simp_rw [joint_square (-2) (Icc 1 H ×ˢ Icc 1 Q) α c d]
    simp only [carrier,sum_product,G,Finset.mul_sum,mul_assoc]
  simp only [bfiSection8WeightedEnergy,Complex.ofReal_sum,Complex.ofReal_mul,he]
  calc
    _ = ∑ c ∈ C, ∑ i ∈ carrier K H Q,∑ d ∈ D,G c d i :=
      sum_congr rfl (fun _ _ => sum_comm)
    _ = ∑ i ∈ carrier K H Q, ∑ c ∈ C, ∑ d ∈ D,G c d i := sum_comm
    _ = _ := by
      simp only [bfiSection8WeightedRect,Finset.mul_sum,G]
      exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring)))
private def bfiSection8NonzeroCoefficient (K H Q : ℕ) (α : ℕ → ℕ → ℂ) (p : ℤ × ℕ) : ℂ :=
  ∑ i ∈ (offDiagonal (-2) K H Q).filter (fun i => bfiSpectrumKey i = p),coefficient α i
theorem bfiSection8_weightedEnergy_eq_diagonal_add_nonzero (C D : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (K H Q : ℕ) (α : ℕ → ℕ → ℂ) :
    (bfiSection8WeightedEnergy C D f K H Q α:ℂ) =
      (∑ i ∈ diagonal (-2) K H Q,coefficient α i*bfiSection8WeightedRect C D f (indexZ i) 0)+
      (∑ p ∈ (offDiagonal (-2) K H Q).image bfiSpectrumKey,
        bfiSection8NonzeroCoefficient K H Q α p*bfiSection8WeightedRect C D f p.2 p.1) := by
  rw [bfiSection8_weightedEnergy_eq_signed,
    ← sum_filter_add_sum_filter_not (s := carrier K H Q) (p := fun i => indexY (-2) i = 0)]
  apply congrArg₂ (·+·)
  · exact sum_congr rfl (fun i hi => by rw [(mem_filter.1 hi).2])
  · let S := offDiagonal (-2) K H Q
    change (∑ i ∈ S,coefficient α i*bfiSection8WeightedRect C D f (indexZ i) (indexY (-2) i)) = _
    rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem bfiSpectrumKey hi)
      (fun i => coefficient α i*bfiSection8WeightedRect C D f (indexZ i) (indexY (-2) i))]
    apply sum_congr rfl
    intro p _
    rw [bfiSection8NonzeroCoefficient,sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [show indexZ i = p.2 from congrArg Prod.snd (mem_filter.1 hi).2,
      show indexY (-2) i = p.1 from congrArg Prod.fst (mem_filter.1 hi).2]
end
end H1Transfer
end
/- H1S1BFISection8Completed -/
section
open Finset H1Spectrum H1.ShortC2 H1Head.BFI H1Head.Pascadi TwinH2.BFISection8
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Transfer
noncomputable section
private def bfiSection8PoissonWeight (w : ℝ → ℝ) (C D : ℝ) (c d : ℕ) : ℝ :=
  w ((c:ℝ)/C)*scaledDyadicCutoff D d
end
end H1Transfer
end
/- H1S1BFICompletedDyadicSum -/
section
open Finset Real H1.ShortC2
open scoped ContDiff
namespace H1Transfer
noncomputable section
open TwinH2.BFISection8 H1Head.BFI in
theorem bfi_completed_index_support {K H N : ℕ} {p : ℤ × ℕ}
    (hp : p ∈ (TwinH2.BFISection8.offDiagonal (-2) K H N).image H1Head.BFI.bfiSpectrumKey) :
    p.1 ≠ 0 ∧ p.1.natAbs ≤ 4*K*H*N ∧ 0 < p.2 ∧ p.2 ≤ N^2 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.1 hp
  have h := mem_filter.1 hi
  have ⟨hr,hr',hn⟩ := index_bounds (-2) h.1
  refine ⟨h.2,?_,hr,hr'⟩
  change (indexY (-2) i).natAbs ≤ 4*K*H*N
  exact hn.trans_eq (by norm_num <;> ring)
end
end H1Transfer
end
/- H1S1BFIPhysicalCosts -/
section
open Real H1.ShortC2
namespace H1Transfer
noncomputable section
private def bfiRegularExponent (c d r ℓ : ℝ) : ℝ := c+max r ℓ+max c (d+r)
private def bfiExceptionalExponent (c d r ℓ : ℝ) : ℝ :=
  2*c+d+(max r ℓ+r)/2+max 0 (d+r-c)/6
private def bfiZeroExponent (d r ℓ : ℝ) : ℝ := d+(r+ℓ)/2
private def bfiRadialExponent (c ℓ : ℝ) : ℝ := (3*c+5*ℓ)/4
end
end H1Transfer
end
/- H1S1BFIPowerBudget -/
section
open Finset Filter Real H1Spectrum
namespace H1Transfer
noncomputable section
private def bfiCompletionExponent (c d r ℓ : ℝ) : ℝ :=
  max (max (bfiRegularExponent c d r ℓ/2) (bfiExceptionalExponent c d r ℓ/2))
    (max (bfiZeroExponent d r ℓ) (bfiRadialExponent c ℓ))
theorem bfi_completion_exponent_le {c d r ℓ u : ℝ}
    (ha : bfiRegularExponent c d r ℓ/2 ≤ u) (he : bfiExceptionalExponent c d r ℓ/2 ≤ u)
    (hz : bfiZeroExponent d r ℓ ≤ u) (ht : bfiRadialExponent c ℓ ≤ u) :
    bfiCompletionExponent c d r ℓ ≤ u := max_le (max_le ha he) (max_le hz ht)
end
end H1Transfer
end
open Filter Finset Real
open scoped Classical Topology BigOperators FourierTransform ComplexConjugate
open scoped ContDiff
open H1LowTail TwinH2.Linnik
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace TailBalancedFourier
private theorem cutoff_eq (x v r s κ : ℝ) (g : ℕ) :
    ⌊x^(v+2*(r-log g/log x)+(s+log g/log x)-1+κ/100)⌋₊ =
      ⌊x^(v+2*r+s-log g/log x-1+κ/100)⌋₊ := by
  rw [show v+2*(r-log g/log x)+(s+log g/log x)-1+κ/100=v+2*r+s-log g/log x-1+κ/100 by ring]

private theorem printed_frequency (M : ℝ) (c : ℕ→ℕ→ℕ→ℕ→ℤ)
    (hc : ∀ d e n k, WCompatible d e n k→
      Int.ModEq d (c d e n k*n) (-2)∧Int.ModEq e (c d e n k*k) (-2))
    {d e n k : ℕ} (hd : 0<d) (he : 0<e) (h : WCompatible d e n k) (j : ℤ) :
    wPoissonFrequency M (-2) d e n k j =
      let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
      let D:ℝ:=d.lcm e;
      if j=0 then 0 else (M/D:ℝ) • (𝓕 (fun u:ℝ=>(b u:ℂ))) (M/D*j)*
        fourier j ((((c d e n k:ℤ):ℝ)/D):UnitAddCircle) := by
  have hb : (⇑dyadicCutoffSchwartz : ℝ→ℂ) =
      fun u => ((⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (3/2:ℝ)) u:ℂ) := by
    funext u
    simp only [dyadicCutoffSchwartz_apply,dyadicCutoff,dyadicBump]
  have hp := wPhase_circle_eq_of_modEq (Nat.lcm_pos hd he)
    (((productCRTResidue_spec (-2) h).2.2 _).mp (hc d e n k h))
  simp only [wPoissonFrequency,dyadicCutoffPoissonRemainder,SchwartzMap.fourier_coe,hb,hp]

private theorem crt_spec (d e n k : ℕ) (h : n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k) :
    Int.ModEq d (productCRTResidue d e n k (-2)*n) (-2) ∧
      Int.ModEq e (productCRTResidue d e n k (-2)*k) (-2) :=
  ⟨(productCRTResidue_spec (-2) h).1,(productCRTResidue_spec (-2) h).2.1⟩

private theorem printed_sum (M : ℝ) (P U V : Finset ℕ) (β f : ℕ→ℂ) (H : ℕ→ℕ)
    (c : ℕ→ℕ→ℕ→ℕ→ℤ)
    (hc : ∀ d e n k, WCompatible d e n k→
      Int.ModEq d (c d e n k*n) (-2)∧Int.ModEq e (c d e n k*k) (-2))
    (hU : ∀ i∈U,0< i) (hV : ∀ q∈V,0<q) :
    let R(d e n k:ℕ):Prop:=n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k
    let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
    let F(d e n k:ℕ)(h:ℤ):ℂ:=
      let D:ℝ:=d.lcm e
      if h=0 then 0 else (M/D:ℝ) • (𝓕 (fun u:ℝ=>(b u:ℂ))) (M/D*h)*
        fourier h ((((c d e n k:ℤ):ℝ)/D):UnitAddCircle)
    let J(i j:ℕ):ℤ:=(H (i.gcd j):ℤ)
    bfiCellSum P U V (lowTailTruncatedOffDiagonal M β f H) = (∑ q∈V,∑ i∈U,∑ j∈U,∑ n∈P,∑ k∈P,if n≠k∧R (q*i) (q*j) n k then
   β n*conj (β k)*f i*conj (f j)*∑ h∈Icc (-J i j) (J i j),F (q*i) (q*j) n k h else 0) := by
  intro R b F J
  unfold bfiCellSum
  refine sum_congr rfl fun q hq=>sum_congr rfl fun i hi=>sum_congr rfl fun j hj=>
    sum_congr rfl fun n _=>sum_congr rfl fun k _=>?_
  change (if n≠k∧R (q*i) (q*j) n k then
    β n*conj (β k)*f i*conj (f j)*∑ a∈Icc (-J i j) (J i j),
      wPoissonFrequency M (-2) (q*i) (q*j) n k a else 0) = _
  split_ifs with h
  · congr 1
    exact sum_congr rfl fun a _=>printed_frequency M c hc
      (Nat.mul_pos (hV q hq) (hU i hi)) (Nat.mul_pos (hV q hq) (hU j hj)) h.2 a
  · rfl

end TailBalancedFourier
/- H1S1BFIOffDiagonalPower -/
section
open Finset Filter Real H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff
namespace H1Transfer
noncomputable section
theorem bfi_mul_le_rpow_add {x a b s t : ℝ} (hx : 0 < x)
    (ha : a ≤ x^s) (hb : b ≤ x^t) (hb₀ : 0 ≤ b) : a*b ≤ x^(s+t) := by
  rw [rpow_add hx]
  exact mul_le_mul ha hb hb₀ (rpow_nonneg hx.le _)
theorem bfi_completion_exponent_add_le {c d r ℓ b t : ℝ}
    (h₁ : b+bfiRegularExponent c d r ℓ/2 ≤ t) (h₂ : b+bfiExceptionalExponent c d r ℓ/2 ≤ t)
    (h₃ : b+bfiZeroExponent d r ℓ ≤ t) (h₄ : b+bfiRadialExponent c ℓ ≤ t) :
    b+bfiCompletionExponent c d r ℓ ≤ t := by
  have hr : bfiRegularExponent c d r ℓ/2 ≤ t-b := by linarith only [h₁]
  have he : bfiExceptionalExponent c d r ℓ/2 ≤ t-b := by linarith only [h₂]
  have hz : bfiZeroExponent d r ℓ ≤ t-b := by linarith only [h₃]
  have ht : bfiRadialExponent c ℓ ≤ t-b := by linarith only [h₄]
  linarith only [bfi_completion_exponent_le hr he hz ht]
section
variable [hInput : TailBalancedBadFourier.Inputs]
include hInput
theorem eventually_norm_bfi_offDiagonal_power_le {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hw₁ : ∀ u ∈ Set.Icc (1/2:ℝ) 3, |w u| ≤ 1) (hws : ∀ u ∉ Set.Icc (1/2:ℝ) 3, w u = 0) (hb : w = dyadicCutoff) :
    ∃ L ≥ 0, ∀ᶠ x : ℝ in atTop, ∀ {C D c d r ℓ : ℝ}, 1 ≤ C → 1 ≤ D →
      c ∈ Set.Icc 0 2 → d ∈ Set.Icc 0 2 → r ∈ Set.Icc 0 2 → ℓ ∈ Set.Icc 0 2 →
      C ≤ x^c → D ≤ x^d → ∀ {R N : ℕ}, 0 < R → 0 < N → (R:ℝ) ≤ x^r → (N:ℝ) ≤ x^ℓ →
      ∀ (T : Finset (ℤ × ℕ)) (a : ℤ × ℕ → ℂ),
      (∀ p ∈ T, p.1 ≠ 0 ∧ p.1.natAbs ≤ N ∧ 0 < p.2 ∧ p.2 ≤ R) →
      let J := ⌈x^4⌉₊
      let K := ⌈8388608*((J:ℝ)+N)^2*C*R⌉₊
      ‖∑ p ∈ T,a p*bfiSection8WeightedRect (Icc 1 K) (dyadicCutoffNatSupport D)
        (bfiSection8PoissonWeight w C D) p.2 p.1‖ ≤
        L*x^(bfiCompletionExponent c d r ℓ+1/5000)*sqrt (∑ p ∈ T,‖a p‖^2) :=
  by
  subst w
  obtain ⟨L,hL,h⟩ := hInput.offDiagonal
  refine ⟨L,hL,h.mono ?_⟩
  intro x hx C D c d r ℓ hC hD hc hd hr hℓ hCx hDx R N hR hN hRx hNx T a hT
  exact hx C D c d r ℓ hC hD hc hd hr hℓ hCx hDx R N hR hN hRx hNx T a hT
end
theorem bfi_completion_exponent_le_of_padding {c d r ℓ c' d' r' ℓ' δ : ℝ} (hδ : 0 ≤ δ)
    (hc₀ : c ≤ c') (hc : c' ≤ c+δ) (hd : d' ≤ d+δ) (hr : r' ≤ r+δ) (hℓ : ℓ' ≤ ℓ+δ) :
    bfiCompletionExponent c' d' r' ℓ' ≤ bfiCompletionExponent c d r ℓ+3*δ := by
  let U := bfiCompletionExponent c d r ℓ
  have hA : bfiRegularExponent c d r ℓ/2 ≤ U := (le_max_left _ _).trans (le_max_left _ _)
  have hE : bfiExceptionalExponent c d r ℓ/2 ≤ U := (le_max_right _ _).trans (le_max_left _ _)
  have hZ : bfiZeroExponent d r ℓ ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have hT : bfiRadialExponent c ℓ ≤ U := (le_max_right _ _).trans (le_max_right _ _)
  have hMax₁ : max r' ℓ' ≤ max r ℓ+δ := max_le
    (by linarith only [hr,le_max_left r ℓ]) (by linarith only [hℓ,le_max_right r ℓ])
  have hMax₂ : max c' (d'+r') ≤ max c (d+r)+2*δ := max_le
    (by linarith only [hc,hδ,le_max_left c (d+r)]) (by linarith only [hd,hr,le_max_right c (d+r)])
  have hMax₃ : max 0 (d'+r'-c') ≤ max 0 (d+r-c)+2*δ := max_le
    (by linarith only [hδ,le_max_left 0 (d+r-c)]) (by linarith only [hd,hr,hc₀,le_max_right 0 (d+r-c)])
  apply bfi_completion_exponent_le
  · unfold bfiRegularExponent at hA ⊢
    linarith only [hc,hMax₁,hMax₂,hA,hδ]
  · unfold bfiExceptionalExponent at hE ⊢
    linarith only [hc,hd,hr,hMax₁,hMax₃,hE,hδ]
  · unfold bfiZeroExponent at hZ ⊢
    linarith only [hd,hr,hℓ,hZ,hδ]
  · unfold bfiRadialExponent at hT ⊢
    linarith only [hc,hℓ,hT,hδ]
end
end H1Transfer
end
/- H1BTypeIIFullLevelFrequency -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
namespace H1LowTail
open TwinH2.BFISection8
private def section8Frequency (a : ℤ) (i : Index) : ℕ × ℤ := (indexZ i, indexY a i)
private def section8FrequencyCoefficient (a : ℤ) (K H J : ℕ) (α : ℕ → ℕ → ℂ) (w : ℕ × ℤ) : ℂ :=
  ∑ i ∈ (offDiagonal a K H J).filter (fun i => section8Frequency a i = w), coefficient α i
theorem section8Frequency_mem {a : ℤ} {K H J : ℕ} {w : ℕ × ℤ}
    (hw : w ∈ (offDiagonal a K H J).image (section8Frequency a)) :
    0 < w.1 ∧ w.1 ≤ J^2 ∧ w.2 ≠ 0 ∧ w.2.natAbs ≤ a.natAbs*K*(2*H*J) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
  obtain ⟨hz,hJ,hy⟩ := index_bounds a (mem_filter.mp hi).1
  exact ⟨hz,hJ,(mem_filter.mp hi).2,hy⟩
end H1LowTail
end
end
/- H1BTypeIIFullLevelCollision -/
section
open Finset
namespace H1LowTail
theorem section8Determinant_fiber_card_le (H j₁ j₂ : ℕ) (hj₁ : 0 < j₁)
    (w : ℤ) :
    (((Icc 1 H ×ˢ Icc 1 H).filter (fun u : ℕ × ℕ =>
      (u.1 : ℤ)*j₂-(u.2 : ℤ)*j₁ = w)).card) ≤ H/(j₁/(j₁.gcd j₂))+1 := by
  let g := j₁.gcd j₂
  let d₁ := j₁/g
  let d₂ := j₂/g
  let S := (Icc 1 H ×ˢ Icc 1 H).filter (fun u : ℕ × ℕ => (u.1 : ℤ)*j₂-(u.2 : ℤ)*j₁ = w)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hj₁
  have h₁ : g*d₁ = j₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have h₂ : g*d₂ = j₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hd₁ : 0 < d₁ := Nat.pos_of_mul_pos_left (show 0 < g*d₁ by rwa [h₁])
  have hcNat : Nat.Coprime d₁ d₂ := Nat.gcd_div_gcd_div_gcd_of_pos_left hj₁
  have hc : IsCoprime (d₁ : ℤ) (d₂ : ℤ) := hcNat.isCoprime
  let e : ℕ × ℕ → ℕ := fun u => u.1/d₁
  have hInj : Set.InjOn e (↑S : Set (ℕ × ℕ)) := by
    intro u hu v hv he
    have hu₀ := (mem_filter.mp hu).2
    have hv₀ := (mem_filter.mp hv).2
    have hEq : ((u.1 : ℤ)-(v.1 : ℤ))*(d₂ : ℤ) = ((u.2 : ℤ)-(v.2 : ℤ))*(d₁ : ℤ) := by
      have h₁' : (g : ℤ)*(d₁ : ℤ) = (j₁ : ℤ) := by exact_mod_cast h₁
      have h₂' : (g : ℤ)*(d₂ : ℤ) = (j₂ : ℤ) := by exact_mod_cast h₂
      rw [← h₁', ← h₂'] at hu₀ hv₀
      have hgZ : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
      apply mul_left_cancel₀ hgZ
      linear_combination hu₀-hv₀
    have hDvd : (d₁ : ℤ) ∣ (u.1 : ℤ)-(v.1 : ℤ) := by
      apply hc.dvd_of_dvd_mul_left
      rw [mul_comm, hEq]
      exact dvd_mul_left _ _
    have hMod : (v.1 : ℤ) ≡ (u.1 : ℤ) [ZMOD (d₁ : ℤ)] := Int.modEq_iff_dvd.mpr hDvd
    have hRem : v.1 % d₁ = u.1 % d₁ := by
      exact_mod_cast (show (v.1 : ℤ) % (d₁ : ℤ) = (u.1 : ℤ) % (d₁ : ℤ) from hMod)
    have hu₁ : u.1 = v.1 := by
      change u.1/d₁ = v.1/d₁ at he
      calc
        u.1 = u.1%d₁+d₁*(u.1/d₁) := (Nat.mod_add_div _ _).symm
        _ = v.1%d₁+d₁*(v.1/d₁) := by rw [hRem,he]
        _ = v.1 := Nat.mod_add_div _ _
    have hu₁' : (u.1 : ℤ) = (v.1 : ℤ) := by exact_mod_cast hu₁
    have hu₂' : (u.2 : ℤ) = (v.2 : ℤ) := by
      have hj : (0 : ℤ) < d₁ := by exact_mod_cast hd₁
      rw [hu₁',sub_self,zero_mul] at hEq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hEq.symm).resolve_right hj.ne')
    exact Prod.ext hu₁ (by exact_mod_cast hu₂')
  have hSub : S.image e ⊆ range (H/d₁+1) := by
    intro n hn
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (mem_product.mp
      (mem_filter.mp hu).1).1).2))
  exact (card_image_of_injOn hInj).symm.le.trans ((card_le_card hSub).trans_eq (card_range _))
end H1LowTail
end
/- H1BTypeIIFullLevelFrequencyNorm -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace H1LowTail
open TwinH2.BFISection8
private def collisionKey (i : Index) : ℕ × ℕ := (i.2.1.2,i.1)
private def collisionWeight (i : Index) : ℕ := 1+2*i.2.1.2.gcd i.2.2.2
private def determinant (i : Index) : ℤ := (i.2.1.1 : ℤ)*i.2.2.2-(i.2.2.1 : ℤ)*i.2.1.2
private theorem collisionKey_mem {a : ℤ} {i : Index} {w : ℕ × ℤ}
    (h : section8Frequency a i = w) (hz : 0 < w.1) (hy : w.2 ≠ 0) :
    collisionKey i ∈ w.1.divisors ×ˢ w.2.natAbs.divisors := by
  have h₁ : indexZ i = w.1 := congrArg Prod.fst h
  have h₂ : indexY a i = w.2 := congrArg Prod.snd h
  refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨?_,hz.ne'⟩,
    Nat.mem_divisors.mpr ⟨?_,Int.natAbs_ne_zero.mpr hy⟩⟩
  · rw [← h₁]
    exact dvd_mul_right _ _
  · rw [← h₂, indexY, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
    exact (dvd_mul_left i.1 a.natAbs).trans (dvd_mul_right _ _)
private theorem collisionFiber_card_le {a : ℤ} {K H J : ℕ} {w : ℕ × ℤ}
    (hHJ : H ≤ J) (hy : w.2 ≠ 0) {F : Finset Index}
    (hF : ∀ i ∈ F, i ∈ carrier K H J ∧ J ≤ 2*i.2.1.2 ∧ section8Frequency a i = w)
    {key : ℕ × ℕ} {r : Index} (hr : r ∈ F.filter (fun i => collisionKey i = key)) :
    (F.filter (fun i => collisionKey i = key)).card ≤ collisionWeight r := by
  let T := F.filter (fun i => collisionKey i = key)
  let hpair (i : Index) := (i.2.1.1,i.2.2.1)
  have hr₀ := hF r (mem_filter.mp hr).1
  have hrj := (carrier_spec hr₀.1).2.2.2.1.1
  have hkey (i : Index) (hi : i ∈ T) : i.2.1.2 = r.2.1.2 ∧ i.1 = r.1 := by
    have e := (mem_filter.mp hi).2.trans (mem_filter.mp hr).2.symm
    exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩
  have hsecond (i : Index) (hi : i ∈ T) : i.2.2.2 = r.2.2.2 := by
    have e : i.2.1.2*i.2.2.2 = r.2.1.2*r.2.2.2 :=
      congrArg Prod.fst ((hF i (mem_filter.mp hi).1).2.2.trans hr₀.2.2.symm)
    rw [(hkey i hi).1] at e
    exact Nat.eq_of_mul_eq_mul_left hrj e
  have hY (i : Index) (hi : i ∈ T) : determinant i = determinant r := by
    have e : a*(i.1 : ℤ)*determinant i = a*(r.1 : ℤ)*determinant r :=
      congrArg Prod.snd ((hF i (mem_filter.mp hi).1).2.2.trans hr₀.2.2.symm)
    rw [(hkey i hi).2] at e
    have hnonzero : a*(r.1 : ℤ) ≠ 0 := by
      intro hz
      have er : a*(r.1 : ℤ)*determinant r = w.2 := congrArg Prod.snd hr₀.2.2
      exact hy (by simpa only [hz,zero_mul] using er.symm)
    exact mul_left_cancel₀ hnonzero e
  have hinj : Set.InjOn hpair (↑T : Set Index) := by
    intro i hi j hj hej
    change (i.2.1.1,i.2.2.1) = (j.2.1.1,j.2.2.1) at hej
    injection hej with h₁ h₂
    exact Prod.ext ((hkey i hi).2.trans (hkey j hj).2.symm)
      (Prod.ext (Prod.ext h₁ ((hkey i hi).1.trans (hkey j hj).1.symm))
        (Prod.ext h₂ ((hsecond i hi).trans (hsecond j hj).symm)))
  have hsub : T.image hpair ⊆ (Icc 1 H ×ˢ Icc 1 H).filter (fun u : ℕ × ℕ =>
      (u.1 : ℤ)*r.2.2.2-(u.2 : ℤ)*r.2.1.2 = determinant r) := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨_,_,h₁,_,h₂,_⟩ := carrier_spec (hF i (mem_filter.mp hi).1).1
    have hdet := hY i hi
    rw [determinant, (hkey i hi).1, hsecond i hi] at hdet
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr h₁,mem_Icc.mpr h₂⟩,hdet⟩
  let g := r.2.1.2.gcd r.2.2.2
  let d := r.2.1.2/g
  have hd : g*d = r.2.1.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hd₀ : 0 < d := Nat.pos_of_mul_pos_left (show 0 < g*d by rwa [hd])
  change T.card ≤ collisionWeight r
  calc
    _ = (T.image hpair).card := (card_image_of_injOn hinj).symm
    _ ≤ _ := card_le_card hsub
    _ ≤ H/d+1 := section8Determinant_fiber_card_le H _ _ hrj _
    _ ≤ collisionWeight r := by
      have hDiv : H/d ≤ 2*g := calc
        _ ≤ ((2*g)*d)/d := Nat.div_le_div_right
          (by rw [mul_assoc,hd]; exact hHJ.trans hr₀.2.1)
        _ = _ := by rw [Nat.mul_comm (2*g) d,Nat.mul_div_cancel_left _ hd₀]
      change H/d+1 ≤ 1+2*g
      omega
private theorem norm_sum_squared_le_card {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ S, f i‖^2 ≤ (S.card : ℝ)*∑ i ∈ S, ‖f i‖^2 := by
  calc
    _ ≤ (∑ i ∈ S, ‖f i‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := by
      simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => ‖f i‖)
private theorem section8Fiber_norm_sq_le {a : ℤ} {K H J : ℕ} {w : ℕ × ℤ}
    (hHJ : H ≤ J) (hz : 0 < w.1) (hy : w.2 ≠ 0) {F : Finset Index}
    (hF : ∀ i ∈ F, i ∈ carrier K H J ∧ J ≤ 2*i.2.1.2 ∧ section8Frequency a i = w)
    (f : Index → ℂ) :
    ‖∑ i ∈ F, f i‖ ^ 2 ≤ ((w.1.divisors.card : ℝ)*w.2.natAbs.divisors.card)*
      ∑ i ∈ F, (collisionWeight i : ℝ)*‖f i‖ ^ 2 := by
  let U := w.1.divisors ×ˢ w.2.natAbs.divisors
  let T (u : ℕ × ℕ) := F.filter (fun i => collisionKey i = u)
  have hU (i : Index) (hi : i ∈ F) : collisionKey i ∈ U := collisionKey_mem (hF i hi).2.2 hz hy
  rw [← sum_fiberwise_of_maps_to hU f]
  calc
    _ ≤ (U.card : ℝ)*∑ u ∈ U, ‖∑ i ∈ T u, f i‖^2 := norm_sum_squared_le_card _ _
    _ ≤ (U.card : ℝ)*∑ u ∈ U, ∑ i ∈ T u, (collisionWeight i : ℝ)*‖f i‖^2 := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro u _
      apply (norm_sum_squared_le_card (T u) f).trans
      rw [mul_sum]
      apply sum_le_sum
      intro r hr
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast collisionFiber_card_le hHJ hy hF hr) (sq_nonneg _)
    _ = _ := by
      rw [sum_fiberwise_of_maps_to hU]
      simp [U]
private theorem collisionWeight_sum_le (K H J : ℕ) (D : ℝ)
    (hD : ∀ j ∈ Icc 1 J, (j.divisors.card : ℝ) ≤ D) :
    ∑ i ∈ carrier K H J, (collisionWeight i : ℝ) ≤
      (K : ℝ)*(H : ℝ)^2*(J : ℝ)^2*(1+2*D) := by
  have hcard (n : ℕ) : ((Icc 1 n).card : ℝ) = n := by simp
  have hinterval : Ioc 0 J = Icc 1 J := by
    ext j
    simp only [mem_Ioc,mem_Icc]
    omega
  have hrow (j : ℕ) (hj : j ∈ Icc 1 J) :
      (∑ l ∈ Icc 1 J, ((1+2*j.gcd l : ℕ) : ℝ)) ≤ (J : ℝ)*(1+2*D) := by
    have hj₀ := (mem_Icc.mp hj).1
    have hg := MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.sum_gcd_le
      (a := j) (by omega) J
    rw [hinterval] at hg
    have hcast : (∑ l ∈ Icc 1 J, (j.gcd l : ℝ)) ≤ (J : ℝ)*j.divisors.card := by
      exact_mod_cast hg
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,sum_add_distrib,
      ← mul_sum,sum_const,nsmul_eq_mul,hcard,mul_one]
    calc
      (J : ℝ)+2*(∑ l ∈ Icc 1 J, (j.gcd l : ℝ)) ≤ (J : ℝ)+2*((J : ℝ)*D) :=
        add_le_add (le_refl (J : ℝ)) (mul_le_mul_of_nonneg_left
          (hcast.trans (mul_le_mul_of_nonneg_left (hD j hj) (Nat.cast_nonneg J)))
          (by norm_num : (0 : ℝ) ≤ 2))
      _ = _ := by ring
  calc
    _ = ∑ _k ∈ Icc 1 K, ∑ _h₁ ∈ Icc 1 H, ∑ j ∈ Icc 1 J, ∑ _h₂ ∈ Icc 1 H,
        ∑ l ∈ Icc 1 J, ((1+2*j.gcd l : ℕ) : ℝ) := by
      simp only [carrier,sum_product,collisionWeight]
    _ ≤ ∑ _k ∈ Icc 1 K, ∑ _h₁ ∈ Icc 1 H, ∑ _j ∈ Icc 1 J, ∑ _h₂ ∈ Icc 1 H,
        (J : ℝ)*(1+2*D) :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun j hj => sum_le_sum fun _ _ => hrow j hj
    _ = _ := by simp only [sum_const,nsmul_eq_mul,hcard]; ring
theorem section8FrequencyCoefficient_norm_sq_sum {ε : ℝ} (hε : 0 < ε) :
    ∃ B > 0, ∀ (a : ℤ) (K H J : ℕ), 0 < K → 0 < H → H ≤ J →
      ∀ α : ℕ → ℕ → ℂ, (∀ h j, ‖α h j‖ ≤ 1) → (∀ h j, 2*j < J → α h j = 0) →
      (∑ w ∈ (offDiagonal a K H J).image (section8Frequency a),
        ‖section8FrequencyCoefficient a K H J α w‖^2) ≤
        B*(2*((a.natAbs : ℝ)+1)*K*H*J)^ε*(K : ℝ)*(H : ℝ)^2*(J : ℝ)^2 := by
  obtain ⟨D₀,hD₀,hDivisor⟩ := TwinH2.MaynardW4.divisor_pointwise (show 0 < ε/6 by positivity)
  refine ⟨3*(1+D₀)^3,by positivity,?_⟩
  intro a K H J hK hH hHJ α hα hSupp
  let X : ℝ := 2*((a.natAbs : ℝ)+1)*K*H*J
  let D : ℝ := (1+D₀)*X^(ε/3)
  let O := offDiagonal a K H J
  let Q := O.image (section8Frequency a)
  let S := O.filter (fun i : Index => J ≤ 2*i.2.1.2)
  let F (w : ℕ × ℤ) := S.filter (fun i => section8Frequency a i = w)
  have hJ : 0 < J := hH.trans_le hHJ
  have hK₁ : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K from hK)
  have hH₁ : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H from hH)
  have hJ₁ : (1 : ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J from hJ)
  have hBase : 1 ≤ 2*((a.natAbs : ℝ)+1)*K*H := by
    have ha : (1 : ℝ) ≤ 2*((a.natAbs : ℝ)+1) := by
      have := Nat.cast_nonneg (α := ℝ) a.natAbs
      linarith
    simpa only [one_mul] using mul_le_mul
      (show (1 : ℝ) ≤ 2*((a.natAbs : ℝ)+1)*K by
        simpa only [one_mul] using mul_le_mul ha hK₁ zero_le_one (by positivity))
      hH₁ zero_le_one (by positivity)
  have hJX : (J : ℝ) ≤ X := le_mul_of_one_le_left (Nat.cast_nonneg _) hBase
  have hX : 1 ≤ X := hJ₁.trans hJX
  have hX₂ : X ≤ X^2 := by simpa only [pow_two] using le_mul_of_one_le_left (zero_le_one.trans hX) hX
  have hD₁ : 1 ≤ D := by
    change 1 ≤ (1+D₀)*X^(ε/3)
    exact (by linarith : (1 : ℝ) ≤ 1+D₀).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hX (by positivity)))
  have hDiv (n : ℕ) (hn : 0 < n) (hnX : (n : ℝ) ≤ X^2) : (n.divisors.card : ℝ) ≤ D := calc
    _ ≤ D₀*(n : ℝ)^(ε/6) := hDivisor n hn
    _ ≤ D₀*(X^2)^(ε/6) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hnX (by positivity)) hD₀.le
    _ = D₀*X^(ε/3) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans hX)]
      congr 2
      ring
    _ ≤ D := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by positivity) _)
  have hEach (w : ℕ × ℤ) (hw : w ∈ Q) :
      ‖section8FrequencyCoefficient a K H J α w‖^2 ≤
        D^2*∑ i ∈ F w, (collisionWeight i : ℝ) := by
    obtain ⟨hz,hzJ,hy,hyHJ⟩ := section8Frequency_mem hw
    have hZ : (w.1 : ℝ) ≤ X^2 := (by exact_mod_cast hzJ : (w.1 : ℝ) ≤ (J : ℝ)^2).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hJX _)
    have hY : (w.2.natAbs : ℝ) ≤ X^2 := calc
      _ ≤ (a.natAbs : ℝ)*K*(2*H*J) := by exact_mod_cast hyHJ
      _ ≤ X := by
        dsimp only [X]
        have hp : 0 ≤ (2 : ℝ)*K*H*J := by positivity
        nlinarith
      _ ≤ _ := hX₂
    have hF₀ (i : Index) (hi : i ∈ F w) :
        i ∈ carrier K H J ∧ J ≤ 2*i.2.1.2 ∧ section8Frequency a i = w := by
      obtain ⟨hiS,he⟩ := mem_filter.mp hi
      obtain ⟨hiO,hiJ⟩ := mem_filter.mp hiS
      exact ⟨(mem_filter.mp hiO).1,hiJ,he⟩
    have hEq : section8FrequencyCoefficient a K H J α w = ∑ i ∈ F w, coefficient α i := by
      unfold section8FrequencyCoefficient
      symm
      apply sum_subset
      · intro i hi
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
      · intro i hi hiF
        have hlt : 2*i.2.1.2 < J := by
          by_contra! hle
          exact hiF (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hi).1,hle⟩,(mem_filter.mp hi).2⟩)
        simp only [coefficient,hSupp _ _ hlt,zero_mul]
    rw [hEq]
    apply (section8Fiber_norm_sq_le hHJ hz hy hF₀ (coefficient α)).trans
    have hDzy : (w.1.divisors.card : ℝ)*w.2.natAbs.divisors.card ≤ D^2 := by
      rw [pow_two]
      exact mul_le_mul (hDiv _ hz hZ) (hDiv _ (Int.natAbs_pos.mpr hy) hY)
        (Nat.cast_nonneg _) (zero_le_one.trans hD₁)
    refine mul_le_mul hDzy (sum_le_sum ?_) (sum_nonneg fun _ _ => by positivity) (by positivity)
    intro i _
    simpa only [one_pow,mul_one] using mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (joint_coefficient_norm α hα i) 2)
      (Nat.cast_nonneg (α := ℝ) (collisionWeight i))
  have hS (i : Index) (hi : i ∈ S) : section8Frequency a i ∈ Q :=
    mem_image_of_mem _ (mem_filter.mp hi).1
  have hDsmall (j : ℕ) (hj : j ∈ Icc 1 J) : (j.divisors.card : ℝ) ≤ D := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
    exact hDiv j h₁ ((by exact_mod_cast h₂ : (j : ℝ) ≤ J).trans (hJX.trans hX₂))
  have hW : (∑ i ∈ S, (collisionWeight i : ℝ)) ≤
      (K : ℝ)*(H : ℝ)^2*(J : ℝ)^2*(1+2*D) :=
    (sum_le_sum_of_subset_of_nonneg
      (show S ⊆ carrier K H J from (filter_subset _ _).trans (filter_subset _ _))
      (fun i _ _ => Nat.cast_nonneg (collisionWeight i))).trans (collisionWeight_sum_le K H J D hDsmall)
  have hPrice : D^2*(1+2*D) ≤ 3*(1+D₀)^3*X^ε := calc
    _ ≤ D^2*(3*D) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = 3*D^3 := by ring
    _ = _ := by
      have he : (X^(ε/3))^3 = X^ε := by
        rw [← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans hX)]
        congr 1
        ring
      rw [show D = (1+D₀)*X^(ε/3) from rfl,mul_pow,he]
      ring
  change (∑ w ∈ Q, ‖section8FrequencyCoefficient a K H J α w‖^2) ≤ _
  calc
    _ ≤ ∑ w ∈ Q, D^2*∑ i ∈ F w, (collisionWeight i : ℝ) := sum_le_sum hEach
    _ = D^2*∑ i ∈ S, (collisionWeight i : ℝ) := by
      rw [← mul_sum,sum_fiberwise_of_maps_to hS]
    _ ≤ D^2*((K : ℝ)*(H : ℝ)^2*(J : ℝ)^2*(1+2*D)) :=
      mul_le_mul_of_nonneg_left hW (sq_nonneg _)
    _ = D^2*(1+2*D)*((K : ℝ)*(H : ℝ)^2*(J : ℝ)^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hPrice (by positivity)).trans_eq (by dsimp only [X]; ring)
end H1LowTail
end
end
/- H1S1BFISection8CoeffBound -/
section
open Finset H1Head.BFI H1LowTail TwinH2.BFISection8
namespace H1Transfer
noncomputable section
theorem bfiSection8NonzeroCoefficient_eq_frequencyCoefficient (K H J : ℕ) (α : ℕ → ℕ → ℂ)
    (p : ℤ × ℕ) :
    bfiSection8NonzeroCoefficient K H J α p = section8FrequencyCoefficient (-2) K H J α p.swap := by
  unfold bfiSection8NonzeroCoefficient section8FrequencyCoefficient
  congr 1
  ext i
  rcases p with ⟨n,r⟩
  simp only [mem_filter,section8Frequency,bfiSpectrumKey,Prod.mk.injEq,Prod.swap_prod_mk]
  tauto
theorem bfiSection8_nonzeroCoefficient_sq_le {ε : ℝ} (hε : 0 < ε) :
    ∃ A > (0:ℝ), ∀ (K H J : ℕ), 0 < K → 0 < H → H ≤ J → ∀ (α : ℕ → ℕ → ℂ),
      (∀ h j, ‖α h j‖ ≤ 1) → (∀ h j, 2*j < J → α h j = 0) →
      (∑ p ∈ (offDiagonal (-2) K H J).image bfiSpectrumKey,‖bfiSection8NonzeroCoefficient K H J α p‖^2) ≤
        A*(6*(K:ℝ)*H*J)^ε*(K:ℝ)*(H:ℝ)^2*(J:ℝ)^2 := by
  obtain ⟨A,hA,hBound⟩ := section8FrequencyCoefficient_norm_sq_sum hε
  refine ⟨A,hA,?_⟩
  intro K H J hK hH hHJ α hα hSupp
  let S := offDiagonal (-2) K H J
  let e := (Equiv.prodComm ℤ ℕ).toEmbedding
  have hE : (S.image bfiSpectrumKey).map e = S.image (section8Frequency (-2)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨a,ha,rfl⟩ := mem_map.1 hp
      obtain ⟨i,hi,rfl⟩ := mem_image.1 ha
      exact mem_image_of_mem (section8Frequency (-2)) hi
    · intro hp
      obtain ⟨i,hi,rfl⟩ := mem_image.1 hp
      exact mem_map.2 ⟨bfiSpectrumKey i,mem_image_of_mem bfiSpectrumKey hi,rfl⟩
  have he (p : ℤ × ℕ) : section8FrequencyCoefficient (-2) K H J α (e p) =
      bfiSection8NonzeroCoefficient K H J α p := (bfiSection8NonzeroCoefficient_eq_frequencyCoefficient K H J α p).symm
  have h := hBound (-2) K H J hK hH hHJ α hα hSupp
  change (∑ p ∈ S.image (section8Frequency (-2)),‖section8FrequencyCoefficient (-2) K H J α p‖^2) ≤ _ at h
  rw [← hE,sum_map] at h
  simp only [he,show (-2:ℤ).natAbs = 2 from rfl,Nat.cast_ofNat] at h
  exact h.trans_eq (by norm_num)
end
end H1Transfer
end
/- H1S1BFISmallBoxes -/
section
open Finset H1Head.BFI H1Spectrum TwinH2.BFISection8
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Transfer
noncomputable section
theorem norm_bfiSection8WeightedRect_le (S T : Finset ℕ) (f : ℕ → ℕ → ℝ) {W : ℝ}
    (hw : ∀ c ∈ S, ∀ d ∈ T, |f c d| ≤ W) (r : ℕ) (n : ℤ) :
    ‖bfiSection8WeightedRect S T f r n‖ ≤ W*((S.card:ℝ)*T.card) := by
  unfold bfiSection8WeightedRect
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ c ∈ S,∑ d ∈ T,W := by
      apply sum_le_sum
      intro c hc
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro d hd
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (TwinH2.MaynardW4.phase_norm_le c r n d)).trans (hw c hc d hd)
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring
theorem norm_bfiSection8_incompleteDyad_le {C D W : ℝ} (hC : 0 < C) (hD : 1 ≤ D) (hW : 0 ≤ W)
    (K r : ℕ) (n : ℤ) (w : ℝ → ℝ) (hw : ∀ t ∈ Set.Icc (1/2:ℝ) 3, |w t| ≤ W)
    (hs : ∀ t ∉ Set.Icc (1/2:ℝ) 3, w t = 0) :
    ‖bfiSection8WeightedRect (Icc 1 K) (dyadicCutoffNatSupport D)
      (bfiSection8PoissonWeight w C D) r n‖ ≤ 15*W*C*D := by
  let S := Icc 1 K
  let T := dyadicCutoffNatSupport D
  let S' := (Icc 1 ⌊3*C⌋₊).filter (· ≤ K)
  have hSub : S' ⊆ S := fun c hc => mem_Icc.2 ⟨(mem_Icc.1 (mem_filter.1 hc).1).1,(mem_filter.1 hc).2⟩
  have he : bfiSection8WeightedRect S' T (bfiSection8PoissonWeight w C D) r n =
      bfiSection8WeightedRect S T (bfiSection8PoissonWeight w C D) r n := by
    unfold bfiSection8WeightedRect
    apply sum_subset hSub
    intro c hc hnc
    have hOut : (c:ℝ)/C ∉ Set.Icc (1/2:ℝ) 3 := by
      intro h
      have h₁ := mem_Icc.1 hc
      have h₂ : (c:ℝ) ≤ 3*C := (div_le_iff₀ hC).1 h.2
      exact hnc (mem_filter.2 ⟨mem_Icc.2 ⟨h₁.1,Nat.le_floor h₂⟩,h₁.2⟩)
    simp only [bfiSection8PoissonWeight,hs _ hOut,zero_mul,Complex.ofReal_zero,sum_const_zero]
  rw [← he]
  have hWeight (c : ℕ) (_ : c ∈ S') (d : ℕ) (_ : d ∈ T) : |bfiSection8PoissonWeight w C D c d| ≤ W := by
    have h₁ : |w ((c:ℝ)/C)| ≤ W := by
      by_cases h : (c:ℝ)/C ∈ Set.Icc (1/2:ℝ) 3
      · exact hw _ h
      · simpa only [hs _ h,abs_zero] using hW
    rw [bfiSection8PoissonWeight,abs_mul,abs_of_nonneg (scaledDyadicCutoff_nonneg _ _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (scaledDyadicCutoff_le_one _ _)).trans h₁
  have hCardS : (S'.card:ℝ) ≤ 3*C := by
    refine (show (S'.card:ℝ) ≤ (⌊3*C⌋₊:ℕ) by
      exact_mod_cast (show S'.card ≤ ⌊3*C⌋₊ from (card_le_card (filter_subset _ _)).trans_eq (by simp))).trans ?_
    exact Nat.floor_le (by positivity)
  have hCardT : (T.card:ℝ) ≤ 5*D := by
    simp only [T,dyadicCutoffNatSupport,Nat.card_Icc,Nat.sub_zero,Nat.cast_add,Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ 3*D by positivity),hD]
  calc
    _ ≤ W*((S'.card:ℝ)*T.card) := norm_bfiSection8WeightedRect_le S' T _ hWeight r n
    _ ≤ W*((3*C)*(5*D)) := mul_le_mul_of_nonneg_left
      (mul_le_mul hCardS hCardT (Nat.cast_nonneg _) (by positivity)) hW
    _ = _ := by ring
theorem norm_bfiSection8_diagonal_weighted_le {ε : ℝ} (hε : 0 < ε) :
    ∃ A > (0:ℝ), ∀ (S T : Finset ℕ) (f : ℕ → ℕ → ℝ) (K H J : ℕ) (α : ℕ → ℕ → ℂ)
      (U : ℝ), 0 ≤ U → (∀ h j, ‖α h j‖ ≤ 1) →
      (∀ i ∈ diagonal (-2) K H J, ‖bfiSection8WeightedRect S T f (indexZ i) 0‖ ≤ U) →
      ‖∑ i ∈ diagonal (-2) K H J, coefficient α i*bfiSection8WeightedRect S T f (indexZ i) 0‖ ≤
        A*((H:ℝ)*J)^ε*U*K*H*J := by
  obtain ⟨A,hA,hd⟩ := diagonal_mass hε
  refine ⟨A,hA,?_⟩
  intro S T f K H J α U hU hα hf
  have h := hd (-2) K H J (by norm_num)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ diagonal (-2) K H J,U := by
      apply sum_le_sum
      intro i hi
      rw [norm_mul]
      exact (mul_le_mul (joint_coefficient_norm α hα i) (hf i hi) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right h hU).trans_eq (by ring)
end
end H1Transfer
end
/- H1WuSharpEnergy -/
section
open Finset Filter Real H1Spectrum H1Head.BFI TwinH2.BFISection8
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff
open H1Transfer
namespace H1WuSharp
noncomputable section
private theorem sqrt_rpow_twice {x u : ℝ} (hx : 0 ≤ x) : sqrt (x^(2*u)) = x^u := by
  rw [sqrt_eq_rpow,← rpow_mul hx,show 2*u*(1/2:ℝ) = u by ring]
section
variable [hInput : TailBalancedBadFourier.Inputs]
include hInput
theorem eventually_precise_energy {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hw₁ : ∀ u ∈ Set.Icc (1/2:ℝ) 3, |w u| ≤ 1) (hws : ∀ u ∉ Set.Icc (1/2:ℝ) 3, w u = 0) (hb : w = dyadicCutoff) :
    ∃ L ≥ 0, ∀ᶠ x : ℝ in atTop, ∀ {C D c d q h k : ℝ}, 1 ≤ C → 1 ≤ D →
      c ∈ Set.Icc 0 1 → d ∈ Set.Icc 0 1 → q ∈ Set.Icc 0 (1/2) → h ≤ 1/2 → k ∈ Set.Icc 0 (1/2) →
      C ≤ x^(c+1/1000000000) → D ≤ x^(d+1/1000000000) → ∀ {K H Q : ℕ},
      0 < K → 0 < H → H ≤ Q → (K:ℝ) ≤ x^(k+1/1000000000) → (H:ℝ) ≤ x^(h+1/1000000000) →
      (Q:ℝ) ≤ x^(q+1/1000000000) → ∀ α : ℕ → ℕ → ℂ,
      (∀ a n, ‖α a n‖ ≤ 1) → (∀ a n, 2*n < Q → α a n = 0) →
      let J := ⌈x^4⌉₊
      let K₀ := ⌈8388608*((J:ℝ)+(4*K*H*Q:ℕ))^2*C*(Q^2:ℕ)⌉₊
      bfiSection8WeightedEnergy (Icc 1 K₀) (dyadicCutoffNatSupport D) (bfiSection8PoissonWeight w C D) K H Q α ≤
        L*(x^(c+d+k+h+q+1/100000000)+x^(h+q+k/2+bfiCompletionExponent c d (2*q) (h+k+q)+1/1000)) := by
  let δ : ℝ := 1/1000000000
  let ε : ℝ := 1/10000000000
  have hε : 0 < ε := by norm_num [ε]
  have hδ : 0 < δ := by norm_num [δ]
  obtain ⟨L,hL,hOff⟩ := eventually_norm_bfi_offDiagonal_power_le hw hw₁ hws hb
  obtain ⟨A,hA,hDiag⟩ := norm_bfiSection8_diagonal_weighted_le hε
  obtain ⟨B,hB,hCoeff⟩ := bfiSection8_nonzeroCoefficient_sq_le hε
  refine ⟨15*A+L*sqrt B,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),hOff,(tendsto_rpow_atTop hδ).eventually_ge_atTop (6:ℝ)]
    with x hx hOff' hSix C D c d q h k hC hD hc hd hq hh hk hCx hDx K H Q hK hH hHQ hKx hHx hQx α hα hSupp J K₀
  change C ≤ x^(c+δ) at hCx
  change D ≤ x^(d+δ) at hDx
  change (H:ℝ) ≤ x^(h+δ) at hHx
  change (Q:ℝ) ≤ x^(q+δ) at hQx
  change (K:ℝ) ≤ x^(k+δ) at hKx
  have hx₁ : 1 ≤ x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans_le hx₁
  have hQ : 0 < Q := hH.trans_le hHQ
  let T := (offDiagonal (-2) K H Q).image bfiSpectrumKey
  let a := bfiSection8NonzeroCoefficient K H Q α
  let f := bfiSection8PoissonWeight w C D
  let V := Icc 1 K₀
  let W := dyadicCutoffNatSupport D
  let u := h+q+k/2
  let ν := bfiCompletionExponent c d (2*q) (h+k+q)
  have hKH := bfi_mul_le_rpow_add hx₀ hKx hHx (Nat.cast_nonneg H)
  have hKHQ := bfi_mul_le_rpow_add hx₀ hKH hQx (Nat.cast_nonneg Q)
  have hHQx := bfi_mul_le_rpow_add hx₀ hHx hQx (Nat.cast_nonneg Q)
  have hDQ : (Q^2:ℕ) ≤ x^(2*q+2*δ) := by
    rw [Nat.cast_pow,pow_two]
    exact (bfi_mul_le_rpow_add hx₀ hQx hQx (Nat.cast_nonneg Q)).trans_eq (by congr 1; ring)
  have hM (b : ℕ) (hb : b ≤ 6) : ((b*K*H*Q:ℕ):ℝ) ≤ x^(h+k+q+4*δ) := by
    have hb' : (b:ℝ) ≤ x^δ := (Nat.cast_le.2 hb : (b:ℝ) ≤ (6:ℝ)).trans hSix
    push_cast
    rw [show (b:ℝ)*K*H*Q = b*((K:ℝ)*H*Q) by ring]
    exact (bfi_mul_le_rpow_add hx₀ hb' hKHQ (by positivity)).trans_eq (by congr 1; ring)
  have hM₂ : 6*(K:ℝ)*H*Q ≤ x^2 := by
    have h' := (hM 6 le_rfl).trans (rpow_le_rpow_of_exponent_le hx₁
      (by dsimp only [δ]; linarith only [hq.2,hh,hk.2] : h+k+q+4*δ ≤ 2))
    simpa only [Nat.cast_mul,Nat.cast_ofNat,rpow_two] using h'
  have hHQ₂ : (H:ℝ)*Q ≤ x^2 := hHQx.trans (by
    rw [← rpow_two]
    exact rpow_le_rpow_of_exponent_le hx₁ (by dsimp only [δ]; linarith only [hh,hq.2]))
  have hDiagPow : ((H:ℝ)*Q)^ε*(C*D*K*H*Q) ≤ x^(c+d+k+h+q+1/100000000) := by
    have hCD := bfi_mul_le_rpow_add hx₀ hCx hDx (zero_le_one.trans hD)
    have hCDKHQ := bfi_mul_le_rpow_add hx₀ hCD hKHQ (by positivity : 0 ≤ (K:ℝ)*H*Q)
    have hFrac : ((H:ℝ)*Q)^ε ≤ x^(2*ε) := by
      refine (rpow_le_rpow (by positivity) hHQ₂ hε.le).trans_eq ?_
      rw [← rpow_two,← rpow_mul hx₀.le]
    calc
      _ = ((H:ℝ)*Q)^ε*((C*D)*((K:ℝ)*H*Q)) := by ring
      _ ≤ _ := (bfi_mul_le_rpow_add hx₀ hFrac hCDKHQ (by positivity)).trans
        (rpow_le_rpow_of_exponent_le hx₁ (by dsimp only [δ,ε]; linarith))
  have hCoeffPow : sqrt (∑ p ∈ T, ‖a p‖^2) ≤ sqrt B*x^(u+3*δ+ε) := by
    have hSixPow : (6*(K:ℝ)*H*Q)^ε ≤ x^(2*ε) := by
      refine (rpow_le_rpow (by positivity) hM₂ hε.le).trans_eq ?_
      rw [← rpow_two,← rpow_mul hx₀.le]
    have hH2Q2 : (H:ℝ)^2*(Q:ℝ)^2 ≤ x^(2*((h+δ)+(q+δ))) := by
      rw [← mul_pow, mul_comm (2:ℝ), rpow_mul hx₀.le,rpow_two]
      exact pow_le_pow_left₀ (by positivity) hHQx _
    have hBound : (6*(K:ℝ)*H*Q)^ε*(K:ℝ)*(H:ℝ)^2*Q^2 ≤ x^(2*(u+3*δ+ε)) := calc
      _ = (6*(K:ℝ)*H*Q)^ε*((K:ℝ)*((H:ℝ)^2*Q^2)) := by ring
      _ ≤ x^(2*ε+((k+δ)+2*((h+δ)+(q+δ)))) :=
        bfi_mul_le_rpow_add hx₀ hSixPow (bfi_mul_le_rpow_add hx₀ hKx hH2Q2 (by positivity)) (by positivity)
      _ ≤ _ := rpow_le_rpow_of_exponent_le hx₁ (by dsimp only [u]; linarith only [hδ.le])
    have h' := hCoeff K H Q hK hH hHQ α hα hSupp
    change (∑ p ∈ T,‖a p‖^2) ≤ _ at h'
    rw [show B*(6*(K:ℝ)*H*Q)^ε*(K:ℝ)*(H:ℝ)^2*Q^2 = B*((6*(K:ℝ)*H*Q)^ε*(K:ℝ)*(H:ℝ)^2*Q^2) by ring] at h'
    refine (sqrt_le_sqrt (h'.trans (mul_le_mul_of_nonneg_left hBound hB.le))).trans_eq ?_
    rw [sqrt_mul hB.le,sqrt_rpow_twice hx₀.le]
  have hHδ : 0 ≤ h+δ := by
    by_contra! hz
    have hp := rpow_lt_rpow_of_exponent_lt (show 1 < x from by linarith only [hx]) hz
    rw [rpow_zero] at hp
    exact (not_lt_of_ge (by exact_mod_cast hH : (1:ℝ) ≤ H)) (hHx.trans_lt hp)
  have hℓ : h+k+q+4*δ ∈ Set.Icc (0:ℝ) 2 :=
    ⟨by linarith only [hHδ,hq.1,hk.1,hδ.le],by dsimp only [δ]; linarith only [hh,hq.2,hk.2]⟩
  have hC' : c+δ ∈ Set.Icc (0:ℝ) 2 :=
    ⟨by linarith only [hc.1,hδ.le],by dsimp only [δ]; linarith only [hc.2]⟩
  have hD' : d+δ ∈ Set.Icc (0:ℝ) 2 :=
    ⟨by linarith only [hd.1,hδ.le],by dsimp only [δ]; linarith only [hd.2]⟩
  have hR' : 2*q+2*δ ∈ Set.Icc (0:ℝ) 2 :=
    ⟨by linarith only [hq.1,hδ.le],by dsimp only [δ]; linarith only [hq.2]⟩
  have hν : bfiCompletionExponent (c+δ) (d+δ) (2*q+2*δ) (h+k+q+4*δ) ≤ ν+12*δ := by
    have h' := bfi_completion_exponent_le_of_padding (δ := 4*δ) (by positivity)
      (show c ≤ c+δ by linarith only [hδ.le]) (show c+δ ≤ c+4*δ by linarith only [hδ.le])
      (show d+δ ≤ d+4*δ by linarith only [hδ.le])
      (show 2*q+2*δ ≤ 2*q+4*δ by linarith only [hδ.le]) (le_refl (h+k+q+4*δ))
    exact h'.trans_eq (by dsimp only [ν]; ring)
  let diag := ∑ i ∈ diagonal (-2) K H Q,coefficient α i*bfiSection8WeightedRect V W f (indexZ i) 0
  let off := ∑ p ∈ T,a p*bfiSection8WeightedRect V W f p.2 p.1
  have hDiag' : ‖diag‖ ≤ (15*A)*x^(c+d+k+h+q+1/100000000) := by
    have h := hDiag V W f K H Q α (15*C*D) (by positivity) hα (fun i _ => by
      simpa only [mul_one] using norm_bfiSection8_incompleteDyad_le (zero_lt_one.trans_le hC) hD zero_le_one
        K₀ (indexZ i) 0 w hw₁ hws)
    have he : A*((H:ℝ)*Q)^ε*(15*C*D)*K*H*Q = (15*A)*(((H:ℝ)*Q)^ε*(C*D*K*H*Q)) := by ring
    change ‖diag‖ ≤ _ at h
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_left hDiagPow (by positivity))
  have hOff'' : ‖off‖ ≤ (L*sqrt B)*x^(u+ν+1/1000) := by
    have hOffBox := hOff' hC hD hC' hD' hR' hℓ hCx hDx (pow_pos hQ 2) (by positivity : 0 < 4*K*H*Q)
      hDQ (hM 4 (by decide)) T a (fun p hp => bfi_completed_index_support hp)
    let v := bfiCompletionExponent (c+δ) (d+δ) (2*q+2*δ) (h+k+q+4*δ)
    change ‖off‖ ≤ L*x^(v+1/5000)*sqrt (∑ p ∈ T,‖a p‖^2) at hOffBox
    have hExp : v+1/5000+(u+3*δ+ε) ≤ u+ν+1/1000 := calc
      _ = v+u+(1/5000+3*δ+ε) := by ring
      _ ≤ (ν+12*δ)+u+(1/5000+3*δ+ε) := by
        dsimp only [v]
        calc
          _ = bfiCompletionExponent (c+δ) (d+δ) (2*q+2*δ)
              (h+k+q+4*δ) + (u + (1/5000+3*δ+ε)) := by ring
          _ ≤ (ν+12*δ) + (u + (1/5000+3*δ+ε)) := by
            exact add_le_add hν le_rfl
          _ = _ := by ring
      _ = u+ν+(12*δ+1/5000+3*δ+ε) := by ring
      _ ≤ _ := by
        linarith only [show 12*δ+1/5000+3*δ+ε ≤ 1/1000 by norm_num [δ,ε]]
    refine hOffBox.trans ((mul_le_mul_of_nonneg_left hCoeffPow (by positivity)).trans ?_)
    calc
      _ = (L*sqrt B)*x^(v+1/5000+(u+3*δ+ε)) := by rw [rpow_add hx₀ (v+1/5000) (u+3*δ+ε)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx₁ hExp) (by positivity)
  have hs := bfiSection8_weightedEnergy_eq_diagonal_add_nonzero V W f K H Q α
  change (bfiSection8WeightedEnergy V W f K H Q α:ℂ) = diag+off at hs
  have hReal : bfiSection8WeightedEnergy V W f K H Q α ≤ ‖diag+off‖ := by
    rw [← hs,Complex.norm_real,Real.norm_eq_abs]
    exact le_abs_self _
  refine hReal.trans ((norm_add_le _ _).trans ((add_le_add hDiag' hOff'').trans ?_))
  have h₁ : 0 ≤ (L*sqrt B)*x^(c+d+k+h+q+1/100000000) := by positivity
  have h₂ : 0 ≤ (15*A)*x^(u+ν+1/1000) := by positivity
  change 15*A*x^(c+d+k+h+q+1/100000000)+L*sqrt B*x^(u+ν+1/1000) ≤ _
  nlinarith only [h₁,h₂]
end
end
end H1WuSharp
end
/- H1WuSharpPowers -/
section
noncomputable section
open H1Transfer Real
namespace H1WuSharp
private def height (n q r : ℝ) := 2*q+r+n-1+1/2000000000
private def target (n q ℓ : ℝ) := 2*n+3*q-ℓ-1/10000000
private structure Scales (n q r ℓ : ℝ) : Prop where
  short : 1/3 ≤ n
  wide : n ≤ 4/9-1/4000000
  inner : 0 ≤ q
  budget : q ≤ 5/9-n
  outer : 0 ≤ r
  common : 0 ≤ ℓ
  shift : ℓ ≤ n-r
variable {n q r ℓ : ℝ}
theorem Scales.window (a : Scales n q r ℓ) : height n q r + (n-r) ≤ q := by
  unfold height
  linarith only [a.budget,a.wide]
theorem Scales.diagonal (a : Scales n q r ℓ) :
    n+q-ℓ+n+(n-r-ℓ)+height n q r+q+1/100000000 ≤ target n q ℓ := by
  unfold height target
  linarith only [a.budget,a.wide,a.common]
theorem Scales.completed (a : Scales n q r ℓ) :
    let h := height n q r
    let k := n-r-ℓ
    let c := n+q-ℓ
    h+q+k/2+bfiCompletionExponent c n (2*q) (h+k+q)+1/1000 ≤ target n q ℓ := by
  intro h k c
  rw [← le_sub_iff_add_le]
  apply bfi_completion_exponent_add_le
  all_goals
    dsimp only [h,k,c,height,target]
  · unfold bfiRegularExponent
    rw [max_eq_left (by linarith only [a.budget,a.wide,a.common] :
          2*q+r+n-1+1/2000000000+(n-r-ℓ)+q ≤ 2*q),
        max_eq_right (by linarith only [a.inner,a.common] : n+q-ℓ ≤ n+2*q)]
    linarith only [a.budget,a.short,a.shift,a.common]
  · unfold bfiExceptionalExponent
    rw [max_eq_left (by linarith only [a.budget,a.wide,a.common] :
          2*q+r+n-1+1/2000000000+(n-r-ℓ)+q ≤ 2*q),
        max_eq_right (by linarith only [a.inner,a.common] : 0 ≤ n+2*q-(n+q-ℓ))]
    linarith only [a.budget,a.short,a.shift,a.common]
  · unfold bfiZeroExponent
    linarith only [a.budget,a.short,a.shift,a.common]
  · unfold bfiRadialExponent
    linarith only [a.budget,a.short,a.shift,a.common]
end H1WuSharp
end
end
/- H1WuSharpSmooth -/
section
noncomputable section
open Finset Filter Real H1Transfer TwinH2.BFISection8
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff
namespace H1WuSharp
section
variable [hInput : TailBalancedBadFourier.Inputs]
include hInput
theorem eventually_smooth :
    ∃ A > (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ {n q r ℓ : ℝ}, Scales n q r ℓ →
      ∀ {C D : ℝ}, 1 ≤ C → 1 ≤ D → C ≤ 4*x^(n+q-ℓ) → D ≤ 2*x^n →
      ∀ {K H Q : ℕ}, 0 < K → 0 < H → H ≤ Q →
      (K:ℝ) ≤ 2*x^(n-r-ℓ) → (H:ℝ) ≤ x^(height n q r) → (Q:ℝ) ≤ 2*x^q →
      ∀ α : ℕ → ℕ → ℂ, (∀ a j, ‖α a j‖ ≤ 1) → (∀ a j, 2*j < Q → α a j = 0) →
      let J := ⌈x^4⌉₊
      let K₀ := ⌈8388608*((J:ℝ)+(4*K*H*Q:ℕ))^2*C*(Q^2:ℕ)⌉₊
      bfiSection8WeightedEnergy (Icc 1 K₀) (dyadicCutoffNatSupport D)
        (bfiSection8PoissonWeight dyadicCutoff C D) K H Q α ≤ A*x^(target n q ℓ) := by
  obtain ⟨L,hL,h⟩ := eventually_precise_energy dyadicCutoff_contDiff
    (fun z _ => by rw [abs_of_nonneg (dyadicCutoff_nonneg z)]; exact dyadicCutoff_le_one z)
    (fun z hz => by by_contra hz'; exact hz (dyadicCutoff_tsupport_subset (subset_closure hz'))) rfl
  refine ⟨2*L+1,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/1000000000)).eventually_ge_atTop 4]
    with x hBox hx h4 n q r ℓ a C D hC hD hCx hDx K H Q hK hH hHQ hKx hHx hQx α hα hSupp J K₀
  have hx₀ := zero_lt_one.trans_le hx
  have hc : n+q-ℓ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by linarith only [a.shift,a.outer,a.inner],by linarith only [a.budget,a.common]⟩
  have hd : n ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith only [a.short],by linarith only [a.wide]⟩
  have hq : q ∈ Set.Icc (0:ℝ) (1/2) :=
    ⟨a.inner,by linarith only [a.short,a.budget]⟩
  have hh : height n q r ≤ 1/2 := by linarith only [a.window,hq.2,a.shift,a.common]
  have hk : n-r-ℓ ∈ Set.Icc (0:ℝ) (1/2) :=
    ⟨by linarith only [a.shift],by linarith only [a.outer,a.wide,a.common]⟩
  have pad (b : ℝ) : 4*x^b ≤ x^(b+1/1000000000) := by
    rw [rpow_add hx₀,mul_comm]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  have pad' (b : ℝ) : 2*x^b ≤ x^(b+1/1000000000) :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) (by positivity)).trans (pad b)
  have hh' : (H:ℝ) ≤ x^(height n q r+1/1000000000) :=
    hHx.trans (rpow_le_rpow_of_exponent_le hx (by linarith only))
  have hB := hBox hC hD hc hd hq hh hk (hCx.trans (pad _)) (hDx.trans (pad' _)) hK hH hHQ
    (hKx.trans (pad' _)) hh' (hQx.trans (pad' _)) α hα hSupp
  refine hB.trans ((mul_le_mul_of_nonneg_left (add_le_add (rpow_le_rpow_of_exponent_le hx a.diagonal)
    (rpow_le_rpow_of_exponent_le hx a.completed)) hL).trans ?_)
  linarith only [rpow_pos_of_pos hx₀ (target n q ℓ)]
end
end H1WuSharp
end
end
/- H1WuSharpCover -/
section
noncomputable section
open Finset Filter Real H1Transfer TwinH2.BFISection8 H1Tail.Flow.PrimeBox
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
namespace H1WuSharp
theorem dyadic_sum {x : ℝ} {Y B : ℝ} {C : ℕ}
    (hC : (C:ℝ) ≤ Y) (hc : (C:ℝ) ≤ x) (hB : 0 ≤ B)
    (F : ℕ → ℝ)
    (h : ∀ A : Finset ℕ, ∀ y : ℝ, 1 ≤ y → y ≤ Y →
      (∀ i ∈ A, (i:ℝ) ∈ Set.Icc y (2*y)) → ∑ i ∈ A, F i ≤ B) :
    ∑ i ∈ Icc 1 C, F i ≤ ((span x).card:ℝ)*B := by
  let U := Icc 1 C
  let key (i : ℕ) := Nat.log 2 i
  have hm (i : ℕ) (hi : i ∈ U) : key i ∈ span x :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right
      ((mem_Icc.mp hi).2.trans (Nat.le_floor hc))))
  rw [← sum_fiberwise_of_maps_to hm F]
  apply le_trans (b := ∑ _ ∈ span x, B) _ (by rw [sum_const,nsmul_eq_mul])
  apply sum_le_sum
  intro j _
  let V := U.filter (fun i => key i = j)
  change ∑ i ∈ V, F i ≤ B
  rcases V.eq_empty_or_nonempty with he | hne
  · rw [he,sum_empty]; exact hB
  have hbounds (i : ℕ) (hi : i ∈ V) : (i:ℝ) ∈ Set.Icc ((2:ℝ)^j) (2*2^j) := by
    obtain ⟨hu,he⟩ := mem_filter.mp hi
    have hp : 0 < i := (mem_Icc.mp hu).1
    change Nat.log 2 i = j at he
    have hl : 2^j ≤ i := he ▸ Nat.pow_log_le_self 2 hp.ne'
    have hr : i ≤ 2*2^j := by
      simpa only [he,pow_succ,Nat.mul_comm] using
        (Nat.lt_pow_succ_log_self (x := i) (b := 2) (by decide)).le
    exact ⟨by exact_mod_cast hl,by exact_mod_cast hr⟩
  obtain ⟨i,hi⟩ := hne
  have hY := (hbounds i hi).1.trans ((Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hi).1).2).trans hC)
  exact h V _ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) hY hbounds
theorem cap {x C : ℝ} (hx : 1 ≤ x) (hC : 1 ≤ C) {K H R : ℕ}
    (hR : 0 < R) :
    2*C ≤ (⌈8388608*((⌈x^4⌉₊:ℝ)+(4*K*H*R:ℕ))^2*C*(R^2:ℕ)⌉₊:ℝ) := by
  have hC₀ := zero_lt_one.trans_le hC
  have hJ₁ : (1:ℝ) ≤ ⌈x^4⌉₊ := (one_le_pow₀ hx).trans (Nat.le_ceil _)
  have hj : 1 ≤ (⌈x^4⌉₊:ℝ)+(4*K*H*R:ℕ) := hJ₁.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hR₁ : (1:ℝ) ≤ (R^2:ℕ) := by exact_mod_cast (show 1 ≤ R^2 from pow_pos hR 2)
  have hP : (2:ℝ)*1*C*1 ≤ 8388608*((⌈x^4⌉₊:ℝ)+(4*K*H*R:ℕ))^2*C*(R^2:ℕ) :=
    mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul (by norm_num : (2:ℝ) ≤ 8388608) (one_le_pow₀ hj) zero_le_one (by norm_num))
      hC₀.le) hR₁ zero_le_one (by positivity)
  exact (by simpa only [mul_one] using hP : 2*C ≤ _).trans (Nat.le_ceil _)
theorem dominated {x C D : ℝ} (hx : 1 ≤ x) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (S T : Finset ℕ) (hS : ∀ i ∈ S, (i:ℝ) ∈ Set.Icc C (2*C))
    (hT : ∀ i ∈ T, (i:ℝ) ∈ Set.Icc D (2*D))
    (K H Q : ℕ) (hQ : 0 < Q) (α : ℕ → ℕ → ℂ) :
    let J := ⌈x^4⌉₊
    let K₀ := ⌈8388608*((J:ℝ)+(4*K*H*Q:ℕ))^2*C*(Q^2:ℕ)⌉₊
    (∑ c ∈ S, ∑ d ∈ T, ∑ k ∈ Icc 1 K, ‖bfiRowValue (-2) H Q α c d k‖^2) ≤
      bfiSection8WeightedEnergy (Icc 1 K₀) (dyadicCutoffNatSupport D)
        (bfiSection8PoissonWeight dyadicCutoff C D) K H Q α := by
  intro J K₀
  let f := bfiSection8PoissonWeight dyadicCutoff C D
  let G (c d : ℕ) := ∑ k ∈ Icc 1 K, ‖bfiRowValue (-2) H Q α c d k‖^2
  have hC₀ := zero_lt_one.trans_le hC
  have hD₀ := zero_lt_one.trans_le hD
  have hS' : S ⊆ Icc 1 K₀ := fun c hc =>
    mem_Icc.mpr ⟨Nat.cast_pos.mp (hC₀.trans_le (hS c hc).1),
      Nat.cast_le.mp ((hS c hc).2.trans (cap (K := K) (H := H) hx hC hQ))⟩
  have hT' : T ⊆ dyadicCutoffNatSupport D := by
    intro d hd
    apply scaledDyadicCutoff_mem_natSupport hD₀
    rw [scaledDyadicCutoff_eq_one hD₀ (hT d hd)]
    exact one_ne_zero
  have hpos (c d : ℕ) : 0 ≤ f c d*G c d :=
    mul_nonneg (mul_nonneg (dyadicCutoff_nonneg _) (scaledDyadicCutoff_nonneg _ _))
      (sum_nonneg (fun _ _ => sq_nonneg _))
  have hOne (c : ℕ) (hc : c ∈ S) (d : ℕ) (hd : d ∈ T) : f c d = 1 := by
    change scaledDyadicCutoff C c * scaledDyadicCutoff D d = 1
    rw [scaledDyadicCutoff_eq_one hC₀ (hS c hc),scaledDyadicCutoff_eq_one hD₀ (hT d hd),one_mul]
  change (∑ c ∈ S, ∑ d ∈ T, G c d) ≤
    ∑ c ∈ Icc 1 K₀, ∑ d ∈ dyadicCutoffNatSupport D, f c d*G c d
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hS'
    (fun c _ _ => sum_nonneg (fun d _ => hpos c d)))
  apply sum_le_sum
  intro c hc
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hT' (fun d _ _ => hpos c d))
  exact sum_le_sum fun d hd => by rw [hOne c hc d hd,one_mul]
end H1WuSharp
end
end
/- H1WuSharpBox -/
section
noncomputable section
open Finset Filter Real H1Transfer TwinH2.BFISection8 H1Tail.Flow.PrimeBox
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology
namespace H1WuSharp
theorem eventually_card :
    ∀ᶠ x : ℝ in atTop, ((span x).card:ℝ)^2 ≤ x^(3/40000000 : ℝ) := by
  let B := (3:ℝ)+1/log 2
  have hB : 0 < B := by have := log_pos (by norm_num : (1:ℝ)<2); unfold B; positivity
  have h := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<3/40000000)).bound
    (by positivity : (0:ℝ)<(B^2)⁻¹)
  filter_upwards [h,eventually_gt_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop 1]
    with x hp hx hl
  have hx₀ := zero_lt_one.trans hx
  have hs : (log x)^2 ≤ (B^2)⁻¹*x^(3/40000000:ℝ) := by
    simpa only [Real.norm_eq_abs,rpow_two,abs_of_nonneg (sq_nonneg (log x)),
      abs_of_nonneg (rpow_nonneg hx₀.le _)] using hp
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (card_span hx.le hl) 2).trans ?_
  rw [mul_pow]
  exact (le_inv_mul_iff₀ (sq_pos_of_pos hB)).mp hs
section
variable [hInput : TailBalancedBadFourier.Inputs]
include hInput
theorem eventually_box :
    ∃ A > (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ {n q r ℓ : ℝ}, Scales n q r ℓ →
      ∀ {C D K H Q : ℕ}, (C:ℝ) ≤ 4*x^(n+q-ℓ) → (D:ℝ) ≤ 2*x^n →
      H ≤ Q → (K:ℝ) ≤ 2*x^(n-r-ℓ) → (H:ℝ) ≤ x^(height n q r) → (Q:ℝ) ≤ 2*x^q →
      ∀ α : ℕ → ℕ → ℂ, (∀ a j, ‖α a j‖ ≤ 1) → (∀ a j, 2*j < Q → α a j = 0) →
      energy (-2) C D K H Q α ≤ A*x^(2*n+3*q-ℓ-1/40000000) := by
  obtain ⟨A,hA,h⟩ := eventually_smooth
  refine ⟨A,hA,?_⟩
  filter_upwards [h,eventually_card,eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (show (0:ℝ) < 1/4 by norm_num)).eventually_ge_atTop 4]
    with x hb hcard hx h4 n q r ℓ a C D K H Q hC hD hHQ hKx hHx hQx α hα hα'
  have hx₀ := zero_lt_one.trans hx
  have hz : Icc (1:ℕ) 0 = ∅ := by decide
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp only [energy,hz,sum_empty,sum_const_zero]; positivity
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp only [energy,hz,empty_product,sum_empty,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
      sum_const_zero]; positivity
  have hQ : 0 < Q := hH.trans_le hHQ
  have hxbound (b : ℝ) (hu : b ≤ 3/4) : 4*x^b ≤ x := by
    refine (mul_le_mul_of_nonneg_right h4 (rpow_nonneg hx₀.le b)).trans ?_
    rw [← rpow_add hx₀]
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx.le (show 1/4+b ≤ 1 by linarith only [hu])
  have hc : (C:ℝ) ≤ x := hC.trans (hxbound _ (by linarith only [a.budget,a.common]))
  have hd : (D:ℝ) ≤ x := hD.trans ((mul_le_mul_of_nonneg_right
    (show (2:ℝ) ≤ 4 by norm_num) (by positivity)).trans (hxbound _ (by linarith only [a.wide])))
  let G (c d : ℕ) := ∑ k ∈ Icc 1 K, ‖bfiRowValue (-2) H Q α c d k‖^2
  let B := A*x^(target n q ℓ)
  let J := ((span x).card:ℝ)
  have hB : 0 ≤ B := by unfold B; positivity
  have hj : 0 ≤ J := Nat.cast_nonneg _
  have h₁ (S : Finset ℕ) (c : ℝ) (hc₀ : 1 ≤ c) (hc' : c ≤ 4*x^(n+q-ℓ))
      (hS : ∀ i ∈ S, (i:ℝ) ∈ Set.Icc c (2*c)) :
      ∑ i ∈ S, ∑ d ∈ Icc 1 D, G i d ≤ J*B := by
    rw [sum_comm]
    apply dyadic_sum hD hd hB
    intro T d hd₀ hd' hT
    rw [sum_comm]
    exact (dominated hx.le hc₀ hd₀ S T hS hT K H Q hQ α).trans
      (hb a hc₀ hd₀ hc' hd' hK hH hHQ hKx hHx hQx α hα hα')
  refine (dyadic_sum hC hc (mul_nonneg hj hB) _ h₁).trans ?_
  change J*(J*B) ≤ _
  rw [← mul_assoc,← sq]
  refine (mul_le_mul_of_nonneg_right hcard hB).trans_eq ?_
  unfold B target
  rw [mul_left_comm,← rpow_add hx₀]
  congr 2
  ring
end
end H1WuSharp
end
end
/- H1WuSharpRows -/
section
noncomputable section
open Finset Filter Real H1WuSharp
open scoped BigOperators
namespace H1LowTail.Sharp
open TwinH2.BFISection8
section
variable [hInput : TailBalancedBadFourier.Inputs]
include hInput
theorem eventually_class {κ : ℝ} (hκ : κ = 1/20000000) :
    ∃ A > (0:ℝ), ∀ᶠ X : ℝ in atTop, ∀ (t v r s γ : ℝ), 1/3 ≤ t → t ≤ v →
      v ≤ 4/9-1/4000000 → 0 ≤ s → 0 ≤ γ → γ ≤ r →
      r ≤ (2-t)/3-κ-v+2*(κ/100) →
      ∀ (L C D K H J : ℕ), 0 < L →
      (C : ℝ) ≤ 4*X^(v+(r-γ))/L → (D : ℝ) ≤ 2*X^v →
      (K : ℝ) ≤ X^(v-(s+γ))/L →
      (H : ℝ) ≤ X^(v+2*(r-γ)+(s+γ)-1+κ/100) → (J : ℝ) ≤ 2*X^(r-γ) → H ≤ J →
      ∀ α : ℕ → ℕ → ℂ, (∀ h j, ‖α h j‖ ≤ 1) → (∀ h j, 2*j < J → α h j = 0) →
      energy (-2) C D K H J α ≤ A*X^(2*v+3*(r-γ)-κ/2)/L := by
  obtain ⟨A,hA,h⟩ := eventually_box
  refine ⟨A,hA,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with X hX hx
  intro t v r s γ ht htv hv hs hγ hγr hr L C D K H J hL hC hD hK hH hJ hHJ α hα hz
  have hx₀ := zero_lt_one.trans hx
  have hL₁ : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hL₀ := zero_lt_one.trans_le hL₁
  rcases Nat.eq_zero_or_pos K with rfl | hK₀
  · simp only [energy,show Icc (1:ℕ) 0 = ∅ by decide,sum_empty,sum_const_zero]
    positivity
  let ℓ := log (L:ℝ)/log X
  have hℓ : (L:ℝ) = X^ℓ := by
    rw [rpow_def_of_pos hx₀,show log X*ℓ = log (L:ℝ) by unfold ℓ; field_simp [(log_pos hx).ne'],
      exp_log hL₀]
  have hK' : (K:ℝ) ≤ X^(v-(s+γ)-ℓ) := by rw [rpow_sub hx₀,← hℓ]; exact hK
  have hshift : ℓ ≤ v-(s+γ) := by
    have hw : X^(0:ℝ) ≤ X^(v-(s+γ)-ℓ) := by
      rw [rpow_zero]
      exact (show (1:ℝ) ≤ K by exact_mod_cast hK₀).trans hK'
    exact sub_nonneg.mp ((rpow_le_rpow_left_iff hx).mp hw)
  have ha : Scales v (r-γ) (s+γ) ℓ :=
    ⟨ht.trans htv,hv,sub_nonneg.mpr hγr,by linarith only [ht,hr,hκ,hγ],add_nonneg hs hγ,
      div_nonneg (log_nonneg hL₁) (log_pos hx).le,hshift⟩
  have hC' : (C:ℝ) ≤ 4*X^(v+(r-γ)-ℓ) := by rw [rpow_sub hx₀,← hℓ,← mul_div_assoc]; exact hC
  have hH' : (H:ℝ) ≤ X^(height v (r-γ) (s+γ)) := by
    rw [show height v (r-γ) (s+γ) = v+2*(r-γ)+(s+γ)-1+κ/100 by unfold height; rw [hκ]; ring]
    exact hH
  have hk := hK'.trans (le_mul_of_one_le_left (rpow_nonneg hx₀.le _) (by norm_num : (1:ℝ) ≤ 2))
  refine (hX ha hC' hD hHJ hk hH' hJ α hα hz).trans_eq ?_
  rw [hℓ,mul_div_assoc,← rpow_sub hx₀,hκ]
  congr 2
  ring
end
section
variable [hInput : TailBalancedBadFourier.Inputs]
include hInput
theorem eventually_rows {κ : ℝ} (hκ : κ = 1/20000000) :
    ∃ A > (0:ℝ), ∀ᶠ X : ℝ in atTop, ∀ (t v r s γ : ℝ), 1/3 ≤ t → t ≤ v → v ≤ 4/9-1/4000000 →
      0 ≤ s → 0 ≤ γ → γ ≤ r →
      r ≤ (2-t)/3-κ-v+2*(κ/100) →
      ∀ (g L C D K H J mult : ℕ), 0 < g → 0 < L →
      (C : ℝ) ≤ 4*X^(v+(r-γ))/L → (D : ℝ) ≤ 2*X^v →
      (K : ℝ) ≤ X^(v-(s+γ))/L →
      (H : ℝ) ≤ X^(v+2*(r-γ)+(s+γ)-1+κ/100) → (J : ℝ) ≤ 2*X^(r-γ) → H ≤ J →
      ∀ (O : Finset ShiftRow) (forward : Bool) (W : ShiftRow → ℂ) (α : ℕ → ℕ → ℕ → ℂ),
      (∀ x ∈ O, 0 < x.p ∧ shiftAt forward g x ∧
        x.p*x.s ∈ Icc 1 C ∧ L*x.d ∈ Icc 1 D ∧ x.k ∈ Icc 1 K) →
      (∀ c ∈ Icc 1 C, c.divisors.card ≤ mult) → (∀ i h j, ‖α i h j‖ ≤ 1) →
      (∀ i h j, 2*j < J → α i h j = 0) →
      ‖∑ x ∈ O, W x*bfiRowValue (-2) H J (α (lowTailClass g L x))
        (x.p*x.s) (L*x.d) x.k‖^2 ≤
      (∑ x ∈ O, ‖W x‖^2)*((mult : ℝ)*A*X^(2*v+3*(r-γ)-κ/2)) := by
  obtain ⟨A,hA,hE⟩ := eventually_class hκ
  refine ⟨A,hA,?_⟩
  filter_upwards [hE] with X hEnergy
  intro t v r s γ ht htv hv hs₀ hγ hγr hr g L C D K H J mult hg hL
    hC hD hK hH hJ hHJ O forward W α hO hDiv hα hZ
  let Q := A*X^(2*v+3*(r-γ)-κ/2)
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hsum : (∑ i ∈ range L, energy (-2) C D K H J (α i)) ≤ Q := by
    calc
      _ ≤ ∑ _i ∈ range L, Q/L := sum_le_sum (fun i _ =>
        hEnergy t v r s γ ht htv hv hs₀ hγ hγr hr L C D K H J hL
          hC hD hK hH hJ hHJ (α i) (hα i) (hZ i))
      _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]; field_simp
  have hrows := rowSecondMoment (-2) O hg hL forward C D K H J mult hO hDiv α
  have hbound := hrows.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg mult))
  let F (x : ShiftRow) := bfiRowValue (-2) H J (α (lowTailClass g L x)) (x.p*x.s) (L*x.d) x.k
  have hnorm := norm_sum_le O (fun x => W x*F x)
  simp only [norm_mul] at hnorm
  have hCauchy := ((pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    (sum_mul_sq_le_sq_mul_sq O (fun x => ‖W x‖) (fun x => ‖F x‖))).trans
      (mul_le_mul_of_nonneg_left hbound (sum_nonneg (fun _ _ => sq_nonneg _)))
  simpa only [F,Q,mul_assoc] using hCauchy
end
end H1LowTail.Sharp
end
end
/- H1WuSharpSigned -/
section
noncomputable section
open Finset TwinH2.BFISection8 TwinH2.Linnik TwinH2.MaynardW4
open scoped BigOperators Classical ComplexConjugate
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Filter
namespace H1LowTail.Sharp
private theorem fullLevelPhaseNeg_eq_conj (c j : ℕ) (y b : ℤ) :
    phase c j (-y) b = conj (phase c j y b) := by
  by_cases hc : c = 0
  · simp [phase, hc]
  letI : NeZero c := ⟨hc⟩
  by_cases hb : IsUnit (b : ZMod c)
  · have hzero : phase c 1 0 b = 1 := by
      rw [phase_eq_inverse c 1 0 b (by simp) hb]
      simp
    simpa [hzero] using
      (phase_mul_conj c 1 j b 1 0 y).symm
  · by_cases hj : c.Coprime j
    · simp only [phase, dif_neg hc, if_pos hj, reciprocalPhase, if_neg hb, map_zero]
    · simp only [phase, dif_neg hc, if_neg hj, map_zero]
private theorem fullLevelConjugate_bfiRowValue (A : ℤ) (H J : ℕ) (α : ℕ → ℕ → ℂ) (c d k : ℕ) :
    conj (bfiRowValue A H J α c d k) =
      bfiRowValue (-A) H J (fun h j => conj (α h j)) c d k := by
  unfold bfiRowValue
  rw [map_sum]
  apply sum_congr rfl
  intro y _
  simp only [atom, map_mul, ← fullLevelPhaseNeg_eq_conj, neg_mul]
private theorem fullLevelRowSum_norm_shift_neg (A : ℤ) (H J g L : ℕ) (O : Finset ShiftRow)
    (W : ShiftRow → ℂ) (α : ℕ → ℕ → ℕ → ℂ) :
    ‖∑ x ∈ O, W x*bfiRowValue (-A) H J (α (lowTailClass g L x))
        (x.p*x.s) (L*x.d) x.k‖ =
      ‖∑ x ∈ O, conj (W x)*bfiRowValue A H J (fun h j => conj (α (lowTailClass g L x) h j))
        (x.p*x.s) (L*x.d) x.k‖ := by
  have he : conj (∑ x ∈ O, W x*bfiRowValue (-A) H J (α (lowTailClass g L x))
        (x.p*x.s) (L*x.d) x.k) =
      ∑ x ∈ O, conj (W x)*bfiRowValue A H J (fun h j => conj (α (lowTailClass g L x) h j))
        (x.p*x.s) (L*x.d) x.k := by
    rw [map_sum]
    apply sum_congr rfl
    intro x _
    rw [map_mul, fullLevelConjugate_bfiRowValue, neg_neg]
  rw [← he, Complex.norm_conj]
section
variable [hInput : TailBalancedBadFourier.Inputs]
include hInput
theorem eventually_signed_rows {κ : ℝ} (hκ : κ = 1/20000000) :
    ∃ A : ℝ, 0 < A ∧
      ∀ᶠ X : ℝ in atTop, ∀ (t v r s γ : ℝ), 1/3 ≤ t → t ≤ v → v ≤ 4/9-1/4000000 →
      0 ≤ s → 0 ≤ γ → γ ≤ r →
      r ≤ (2-t)/3-κ-v+2*(κ/100) →
      ∀ (g L C D K H J mult : ℕ), 0 < g → 0 < L →
      (C : ℝ) ≤ 4*X^(v+(r-γ))/L → (D : ℝ) ≤ 2*X^v →
      (K : ℝ) ≤ X^(v-(s+γ))/L →
      (H : ℝ) ≤ X^(v+2*(r-γ)+(s+γ)-1+κ/100) → (J : ℝ) ≤ 2*X^(r-γ) → H ≤ J →
      ∀ (M R Q : ℝ), 4 ≤ M → 0 < R → 0 < Q →
      ∀ (U : Finset ℕ) (f : ℕ → ℂ), U ⊆ Icc 1 J → (∀ j ∈ U, J ≤ 2*j) →
      (∀ j ∈ U, Q/(2*(g : ℝ)) ≤ j ∧ ‖f (g*j)‖ ≤ 1) →
      ∀ (forward positive : Bool) (O : Finset ShiftRow) (W : ShiftRow → ℂ),
      (∀ x ∈ O, 0 < x.p ∧ R ≤ (x.r : ℝ) ∧ Q/2 ≤ ((g*x.s : ℕ) : ℝ)) →
      (∀ x ∈ O, shiftAt forward g x ∧ x.p*x.s ∈ Icc 1 C ∧
        L*x.d ∈ Icc 1 D ∧ x.k ∈ Icc 1 K) →
      (∀ c ∈ Icc 1 C, c.divisors.card ≤ mult) →
      ‖∑ x ∈ O, W x * (∑ j ∈ U, ∑ h ∈ Icc 1 H, f (g*j) *
        lowTailProgressionMode M L (x.r*g) x.p x.d j x.s (-2)
          (rowSign (!forward) * (x.k : ℤ)) (rowSign positive * (h : ℤ)))‖ ≤
        (12*M*(g : ℝ)/(R*Q^2)) *
          Real.sqrt ((∑ x ∈ O, ‖W x‖^2)*((mult : ℝ)*A*X^(2*v+3*(r-γ)-κ/2))) := by
  obtain ⟨A, hA, hrows⟩ := eventually_rows hκ
  refine ⟨A, hA, ?_⟩
  filter_upwards [hrows,eventually_gt_atTop (0:ℝ)] with X hprice hx
  intro t v r s γ ht htv hv hs₀ hγ hγr hr g L C D K H J mult hg hL
    hC hD hK hH hJ hHJ M R Q hM hR hQ U f hU hJlo hfu forward positive O W hO hcell hDiv
  apply lowTailSignedRows_integral_bound hM hR hQ hg hL U hU forward positive O f W hO
  intro ξ _
  let V (x : ShiftRow) := W x * separatedCutoff (((x.r*g : ℕ) : ℝ)*x.s) M
    ((-2 : ℝ)/((L : ℝ)*x.p)) ξ
  let α := lowTailFourierColumn f g L U (Q/(2*(g : ℝ))) ξ positive
  have hα : ∀ i h j, ‖α i h j‖ ≤ 1 := lowTailFourierColumn_norm_le_one f g L U (by positivity) hfu ξ positive
  have hZ (i h j : ℕ) (hj : 2*j < J) : α i h j = 0 := by
    have hnot : j ∉ U := fun hmem => hj.not_ge (hJlo j hmem)
    simp only [α,lowTailFourierColumn,if_neg hnot]
  have hVc : (∑ x ∈ O, ‖V x‖^2) ≤ ∑ x ∈ O, ‖W x‖^2 := by
    apply sum_le_sum
    intro x _
    apply pow_le_pow_left₀ (norm_nonneg _)
    change ‖W x * separatedCutoff _ _ _ ξ‖ ≤ _
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_separatedCutoff_le _ _ _ _)
  have hcell' (x) (hx : x ∈ O) : 0 < x.p ∧ shiftAt forward g x ∧
      x.p*x.s ∈ Icc 1 C ∧ L*x.d ∈ Icc 1 D ∧ x.k ∈ Icc 1 K := ⟨(hO x hx).1, hcell x hx⟩
  have hscale : 0 ≤ (mult : ℝ)*A*X^(2*v+3*(r-γ)-κ/2) := by positivity
  have hneg := hprice t v r s γ ht htv hv hs₀ hγ hγr hr g L C D K H J mult hg hL
    hC hD hK hH hJ hHJ O forward
  change ‖∑ x ∈ O, V x * bfiRowValue (signedAtomParameter (!forward) positive) H J
       (α (lowTailClass g L x)) (x.p*x.s) (L*x.d) x.k‖ ≤ _
  apply (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
  apply Real.sqrt_le_sqrt
  apply le_trans _ (mul_le_mul_of_nonneg_right hVc hscale)
  obtain h | h := signedAtomParameter_values (!forward) positive
  · rw [h]
    exact hneg V α hcell' hDiv hα hZ
  · rw [h, show (2 : ℤ) = -(-2) by norm_num, fullLevelRowSum_norm_shift_neg]
    simpa only [Complex.norm_conj] using
      hneg (fun x => conj (V x)) (fun i h j => conj (α i h j)) hcell' hDiv
        (fun i h j => by simpa only [Complex.norm_conj] using hα i h j)
        (fun i h j hj => by rw [hZ i h j hj,map_zero])
end
end H1LowTail.Sharp
end
end
/- H1WuSharpPhysical -/
section
noncomputable section
open Finset TwinH2.BFISection8 TwinH2.Linnik TwinH2.MaynardW4
open scoped BigOperators Classical ComplexConjugate
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Filter
namespace H1LowTail.Sharp
section
variable [hInput : TailBalancedBadFourier.Inputs]
include hInput
theorem eventually_physical {κ : ℝ} (hκ : κ = 1/20000000) :
    ∃ A : ℝ, 0 < A ∧
      ∀ᶠ X : ℝ in atTop, ∀ (t v r s γ : ℝ), 1/3 ≤ t → t ≤ v → v ≤ 4/9-1/4000000 →
      0 ≤ s → 0 ≤ γ → γ ≤ r →
      r ≤ (2-t)/3-κ-v+2*(κ/100) → s ≤ v-2*(κ/100) →
      ∀ (g L : ℕ), 0 < g → 0 < L → (g : ℝ) = X^γ →
      ∀ (M : ℝ), 4 ≤ M → ∀ (P U V : Finset ℕ),
      (∀ n ∈ P, X^v ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*X^v ∧ Squarefree n) →
      (∀ j ∈ U, X^r/2 ≤ (j : ℝ) ∧ (j : ℝ) ≤ X^r) →
      (∀ q ∈ V, X^s ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2*X^s) →
      ∀ (W₀ : ℝ), 0 ≤ W₀ → ∀ (β f : ℕ → ℂ),
      (∀ n ∈ P, ‖β n‖ ≤ W₀) → (∀ j ∈ U, ‖f j‖ ≤ 1) → ∀ mult : ℕ,
      (∀ c ∈ Icc 1 ⌊(2*X^v/(L : ℝ))*(X^r/(g : ℝ))⌋₊, c.divisors.card ≤ mult) →
      ∀ (forward positive : Bool), let H := ⌊X^(v+2*(r-γ)+(s+γ)-1+κ/100)⌋₊
      ‖bfiCellSum P U V (fun q i b n₁ n₂ =>
        if n₁.gcd n₂ = L ∧ i.gcd b = g ∧ (if forward then n₁ < n₂ else n₂ < n₁) ∧
          WCompatible (q*i) (q*b) n₁ n₂ then
          β n₁ * conj (β n₂) * f i * conj (f b) * ∑ h ∈ Icc 1 H,
            wPoissonFrequency M (-2) (q*i) (q*b) n₁ n₂ (rowSign positive*(h : ℤ))
        else 0)‖ ≤
        (24*M*(X^v)^2/(X^s*((g : ℝ)*Real.sqrt g)*L))*W₀^2*
          Real.sqrt ((mult : ℝ)*A*X^(-κ/2)) := by
  obtain ⟨A, hA, hc⟩ := eventually_signed_rows hκ
  refine ⟨A, hA, ?_⟩
  filter_upwards [hc,eventually_ge_atTop (1:ℝ)] with X hcap hX
  intro t v r s γ ht htv hv hs₀ hγ hγr hr hs g L hg hL hgX M hM
    P U V hP hU hV W₀ hW₀ β f hβ hf mult hDiv forward positive
  let N := X^v
  let R := X^s
  let Q := X^r
  let C := ⌊(2*N/(L : ℝ))*(Q/(g : ℝ))⌋₊
  let D := ⌊2*N⌋₊
  let K := ⌊N/(R*(g : ℝ)*L)⌋₊
  let H := ⌊X^(v+2*(r-γ)+(s+γ)-1+κ/100)⌋₊
  let J := ⌊Q/(g : ℝ)⌋₊
  let O := lowTailOuterRows P U V g L forward
  let U₁ := reducedGcdAxis g U
  let P₁ := reducedGcdAxis L P
  let W (x : ShiftRow) := β (L*x.p)*conj (β (L*x.d))*conj (f (g*x.s))
  have hX' : 0 < X := zero_lt_one.trans_le hX
  have hM₀ : 0 ≤ M := by linarith
  have hN : 0 < N := Real.rpow_pos_of_pos hX' _
  have hR : 0 < R := Real.rpow_pos_of_pos hX' _
  have hQ : 0 < Q := Real.rpow_pos_of_pos hX' _
  have hg' : 0 < (g : ℝ) := Nat.cast_pos.mpr hg
  have hL' : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hRg : R*(g : ℝ) = X^(s+γ) := by dsimp [R]; rw [hgX, Real.rpow_add hX']
  have hQg : Q/(g : ℝ) = X^(r-γ) := by dsimp [Q]; rw [hgX, Real.rpow_sub hX']
  have hC : (C : ℝ) ≤ 4*X^(v+(r-γ))/L := by
    calc
      _ ≤ (2*N/L)*(Q/g) := Nat.floor_le (by positivity)
      _ = 2*X^(v+(r-γ))/L := by rw [hQg,Real.rpow_add hX']; dsimp [N]; ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hX'.le _)) hL'.le
  have hD : (D : ℝ) ≤ 2*X^v := Nat.floor_le (by positivity)
  have hK : (K : ℝ) ≤ X^(v-(s+γ))/L := by
    calc
      _ ≤ N/(R*g*L) := Nat.floor_le (by positivity)
      _ = X^(v-(s+γ))/L := by rw [hRg, Real.rpow_sub hX', div_div] <;> rfl
  have hH : (H : ℝ) ≤ X^(v+2*(r-γ)+(s+γ)-1+κ/100) := Nat.floor_le (by positivity)
  have hJ : (J : ℝ) ≤ 2*X^(r-γ) := by
    exact (Nat.floor_le (show 0 ≤ Q/g by positivity)).trans
      (hQg.le.trans (le_mul_of_one_le_left (Real.rpow_nonneg hX'.le _) (by norm_num)))
  have hHJ : H ≤ J := by
    apply Nat.floor_mono
    rw [hQg]
    apply Real.rpow_le_rpow_of_exponent_le hX
    linarith only [hr,ht,hs,hκ,hv,hγ]
  have hu (j : ℕ) (hj : j ∈ U₁) : g*j ∈ U := (mem_reducedGcdAxis hg U).mp hj
  have huv (j : ℕ) (hj : j ∈ U₁) : Q/2 ≤ (g : ℝ)*j ∧ (g : ℝ)*j ≤ Q := by
    simpa only [Nat.cast_mul, Q] using hU _ (hu j hj)
  have hU₁ : U₁ ⊆ Icc 1 J := by
    intro j hj
    have hpos : 0 < g*j := Nat.cast_pos.mp (by simpa only [Nat.cast_mul] using
      (div_pos hQ (show (0 : ℝ) < 2 by norm_num)).trans_le (huv j hj).1)
    exact mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hpos,
      Nat.le_floor ((le_div_iff₀ hg').mpr (by simpa only [mul_comm] using (huv j hj).2))⟩
  have hfu ⦃j : ℕ⦄ (hj : j ∈ U₁) : Q/(2*(g : ℝ)) ≤ j ∧ ‖f (g*j)‖ ≤ 1 := by
    refine ⟨?_, hf _ (hu j hj)⟩
    rw [← div_div]
    exact (div_le_iff₀ hg').mpr (by simpa only [mul_comm] using (huv j hj).1)
  have hJlo (j : ℕ) (hj : j ∈ U₁) : J ≤ 2*j := by
    have hlow := (hfu hj).1
    have hle : (J:ℝ) ≤ Q/(g:ℝ) := Nat.floor_le (by positivity)
    rw [mul_comm (2:ℝ),← div_div] at hlow
    have hb : (J:ℝ) ≤ 2*(j:ℝ) := by linarith only [hle,hlow]
    exact_mod_cast hb
  have hxData (x : ShiftRow) (hx : x ∈ O) : x.r ∈ V ∧ g*x.s ∈ U ∧ L*x.p ∈ P ∧ L*x.d ∈ P ∧
      0 < x.k ∧ shiftAt forward g x := by
    have hx' : x ∈ physicalShiftRows forward g V U₁ P₁ := (mem_filter.mp hx).1
    have hV' (q : ℕ) (hq : q ∈ V) : 0 < q := Nat.cast_pos.mp (hR.trans_le (hV q hq).1)
    obtain ⟨hq, hj, hp, hd, hk, hshift⟩ := physical_shift_rows_spec forward g hg V U₁ P₁ hV' hx'
    exact ⟨hq, hu _ hj, (mem_reducedGcdAxis hL P).mp hp, (mem_reducedGcdAxis hL P).mp hd, hk, hshift⟩
  have hxCarrier (x : ShiftRow) (hx : x ∈ O) :
      N ≤ (L : ℝ)*x.p ∧ (L : ℝ)*x.p ≤ 2*N ∧ N ≤ (L : ℝ)*x.d ∧ (L : ℝ)*x.d ≤ 2*N ∧
      0 < x.s ∧ (g : ℝ)*x.s ≤ Q ∧ R ≤ (x.r : ℝ) ∧ (x.r : ℝ) ≤ 2*R ∧
      0 < x.k ∧ shiftAt forward g x := by
    obtain ⟨hq, hj, hp, hd, hk, hshift⟩ := hxData x hx
    obtain ⟨hpL, hpU, _⟩ := hP _ hp
    obtain ⟨hdL, hdU, _⟩ := hP _ hd
    obtain ⟨hjL, hjU⟩ := hU _ hj
    obtain ⟨hqL, hqU⟩ := hV _ hq
    have hj' : 0 < g*x.s := Nat.cast_pos.mp ((div_pos hQ (by norm_num)).trans_le hjL)
    push_cast at hpL hpU hdL hdU hjU
    exact ⟨hpL, hpU, hdL, hdU, Nat.pos_of_mul_pos_left hj', hjU, hqL, hqU, hk, hshift⟩
  obtain ⟨hAddr, hcard⟩ := lowTailCarrier_bounds hN hQ hR hg hL forward O hxCarrier
  have hxSupport (x : ShiftRow) (hx : x ∈ O) :
      0 < x.p ∧ R ≤ (x.r : ℝ) ∧ Q/2 ≤ ((g*x.s : ℕ) : ℝ) := by
    obtain ⟨hr, hs, hp, _, _, _⟩ := hxData x hx
    exact ⟨Nat.pos_of_mul_pos_left (Nat.cast_pos.mp (hN.trans_le (hP _ hp).1)), (hV _ hr).1, (hU _ hs).1⟩
  have hxCell (x : ShiftRow) (hx : x ∈ O) : shiftAt forward g x ∧
      x.p*x.s ∈ Icc 1 C ∧ L*x.d ∈ Icc 1 D ∧ x.k ∈ Icc 1 K := by
    obtain ⟨_, _, _, _, _, hshift⟩ := hxData x hx
    exact ⟨hshift, hAddr x hx⟩
  have hW (x : ShiftRow) (hx : x ∈ O) : ‖W x‖ ≤ W₀^2 := by
    obtain ⟨_, hs, hp, hd, _, _⟩ := hxData x hx
    simp only [W, norm_mul, Complex.norm_conj]
    calc
      _ ≤ (W₀*W₀)*1 := mul_le_mul
        (mul_le_mul (hβ _ hp) (hβ _ hd) (norm_nonneg _) hW₀) (hf _ hs) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  let E := (mult : ℝ)*A*X^(-κ/2)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hEsc : (mult : ℝ)*A*X^(2*v+3*(r-γ)-κ/2) = E*N^2*(Q/g)^3 := by
    have hnv : N^2 = X^(2*v) := by
      dsimp [N]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX'.le]
      congr 1 <;> ring
    have hqv : (Q/(g : ℝ))^3 = X^(3*(r-γ)) := by
      rw [hQg, ← Real.rpow_natCast, ← Real.rpow_mul hX'.le]
      congr 1 <;> ring
    rw [hnv, hqv]
    dsimp only [E]
    rw [Real.rpow_sub hX', Real.rpow_add hX', neg_div, Real.rpow_neg hX'.le]
    ring
  let S₁ := ∑ x ∈ O, W x * ∑ j ∈ U₁, f (g*j) * ∑ h ∈ Icc 1 H,
    lowTailProgressionMode M L (x.r*g) x.p x.d j x.s (-2)
      (rowSign (!forward)*(x.k : ℤ)) (rowSign positive*(h : ℤ))
  have hcapCell : ‖S₁‖ ≤ (12*M*(g : ℝ)/(R*Q^2))*
      Real.sqrt ((∑ x ∈ O, ‖W x‖^2)*((mult : ℝ)*A*X^(2*v+3*(r-γ)-κ/2))) := by
    simpa only [S₁, mul_sum] using
      hcap t v r s γ ht htv hv hs₀ hγ hγr hr g L C D K H J mult hg hL
        hC hD hK hH hJ hHJ M R Q hM hR hQ U₁ f hU₁ hJlo (fun j hj => hfu hj)
        forward positive O W hxSupport hxCell hDiv
  dsimp only
  rw [lowTailPhysicalFourierCell P U V hg hL
    (fun n hn => ⟨Nat.cast_pos.mp (hN.trans_le (hP n hn).1), (hP n hn).2.2⟩)
    (fun j hj => Nat.cast_pos.mp ((div_pos hQ (by norm_num)).trans_le (hU j hj).1))
    (fun q hq => Nat.cast_pos.mp (hR.trans_le (hV q hq).1)) forward positive M H β f]
  change ‖S₁‖ ≤ _
  apply hcapCell.trans
  rw [hEsc]
  have hS := lowTailCarrier_weight_square O W hcard hW
  calc
    _ ≤ (12*M*(g : ℝ)/(R*Q^2))*
        Real.sqrt ((4*N^2*Q/((g : ℝ)^2*(L : ℝ)^2))*(W₀^2)^2 * (E*N^2*(Q/g)^3)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hS (by positivity))
    _ = _ := lowTailCarrier_return_price hR hQ hg' hL' (by positivity) hE
end
end H1LowTail.Sharp
end
end
/- H1WuSharpBad -/
section
noncomputable section
open Finset Filter TwinH2.Linnik
open scoped BigOperators Classical ComplexConjugate Topology
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail.Sharp
section
variable [hInput : TailBalancedBadFourier.Inputs]
include hInput
theorem eventually_one_gcd {κ : ℝ} (hκ : κ = 1/20000000) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop, ∀ (t v r s : ℝ), 1/3 ≤ t → t ≤ v → v ≤ 4/9-1/4000000 → 0 ≤ s →
      r ≤ (2-t)/3-κ-v+2*(κ/100) → s ≤ v-2*(κ/100) →
      ∀ (M : ℝ), 4 ≤ M → ∀ (P U V : Finset ℕ),
      (∀ n ∈ P, X^v ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*X^v ∧ Squarefree n) →
      (∀ j ∈ U, X^r/2 ≤ (j : ℝ) ∧ (j : ℝ) ≤ X^r) →
      (∀ q ∈ V, X^s ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2*X^s) →
      ∀ (W₀ : ℝ), 0 ≤ W₀ → ∀ (β f : ℕ → ℂ),
      (∀ n ∈ P, ‖β n‖ ≤ W₀) → (∀ j ∈ U, ‖f j‖ ≤ 1) → ∀ mult : ℕ,
      (∀ c ∈ Icc 1 ⌊2*X^v*X^r⌋₊, c.divisors.card ≤ mult) →
      ∀ g₀ ∈ Icc 1 ⌊X^r⌋₊,
      let skip := fun g : ℕ => g ≠ g₀
      let γ := fun g : ℕ => Real.log (g : ℝ)/Real.log X
      let H := fun g : ℕ => ⌊X^(v+2*(r-γ g)+(s+γ g)-1+κ/100)⌋₊
      let Hgood := fun g : ℕ => if skip g then 0 else H g
      ‖bfiCellSum P U V (lowTailTruncatedOffDiagonal M β f Hgood)‖ ≤
        ∑ L ∈ Icc 1 ⌊2*X^v⌋₊,
          4*((24*M*(X^v)^2/(X^s*((g₀ : ℝ)*Real.sqrt g₀)*L))*W₀^2*
            Real.sqrt ((mult : ℝ)*A*X^(-κ/2))) := by
  obtain ⟨A,hA,hphys⟩ := eventually_physical hκ
  refine ⟨A,hA,?_⟩
  filter_upwards [hphys,eventually_gt_atTop (1:ℝ)] with X hcap hX
  intro t v r s ht htv hv hs₀ hr hs M hM P U V hP hU hV W₀ hW₀ β f hβ hf mult hDiv g hg
  let skip := fun u : ℕ => u ≠ g
  let γ (g : ℕ) := Real.log (g : ℝ)/Real.log X
  let H (g : ℕ) := ⌊X^(v+2*(r-γ g)+(s+γ g)-1+κ/100)⌋₊
  let Hgood (g : ℕ) := if skip g then 0 else H g
  let G := Icc 1 ⌊X^r⌋₊
  let D := Icc 1 ⌊2*X^v⌋₊
  have hX' : 0 < X := zero_lt_one.trans hX
  have hLog := Real.log_pos hX
  have hG (i : ℕ) (hi : i ∈ U) (j : ℕ) (_ : j ∈ U) : i.gcd j ∈ G := by
    have hip : 0 < i := Nat.cast_pos.mp ((by positivity : 0 < X^r/2).trans_le (hU i hi).1)
    exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left j hip,
      (Nat.le_of_dvd hip (Nat.gcd_dvd_left i j)).trans (Nat.le_floor (hU i hi).2)⟩
  have hD (n₁ : ℕ) (hn₁ : n₁ ∈ P) (n₂ : ℕ) (_ : n₂ ∈ P) : n₁.gcd n₂ ∈ D := by
    have hnp : 0 < n₁ := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hX' _).trans_le (hP n₁ hn₁).1)
    exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left n₂ hnp,
      (Nat.le_of_dvd hnp (Nat.gcd_dvd_left n₁ n₂)).trans (Nat.le_floor (hP n₁ hn₁).2.1)⟩
  change ‖bfiCellSum P U V (lowTailTruncatedOffDiagonal M β f Hgood)‖ ≤ _
  rw [lowTailTruncatedOffDiagonal_eq_gcd_sum M P U V G D β f Hgood hG hD]
  have hz (a : ℕ) (ha : a ≠ g) :
      (∑ L ∈ D, ∑ fw : Bool, ∑ pos : Bool,
        bfiCellSum P U V (lowTailTruncatedFourierCell M β f (Hgood a) a L fw pos)) = 0 := by
    have hh : Hgood a = 0 := if_pos ha
    have he : Icc (1:ℕ) 0 = ∅ := by decide
    simp [hh,lowTailTruncatedFourierCell,bfiCellSum,he]
  rw [sum_eq_single_of_mem g hg (fun a _ ha => hz a ha)]
  apply (norm_sum_le D _).trans
  apply sum_le_sum
  intro L hL
  have hg' : 0 < g := (mem_Icc.mp hg).1
  have hL' : 0 < L := (mem_Icc.mp hL).1
  have hgR : 0 < (g : ℝ) := Nat.cast_pos.mpr hg'
  have hg₁ : 1 ≤ (g : ℝ) := by exact_mod_cast hg'
  have hL₁ : 1 ≤ (L : ℝ) := by exact_mod_cast hL'
  have hγ₀ : 0 ≤ γ g := div_nonneg (Real.log_nonneg hg₁) hLog.le
  have hγr : γ g ≤ r := by
    apply (div_le_iff₀ hLog).mpr
    have hgQ := (Nat.cast_le.mpr (mem_Icc.mp hg).2).trans (Nat.floor_le (Real.rpow_nonneg hX'.le _))
    simpa only [Real.log_rpow hX'] using Real.log_le_log hgR hgQ
  have hgX : (g : ℝ) = X^(γ g) := by
    rw [Real.rpow_def_of_pos hX', show Real.log X*γ g = Real.log (g : ℝ) by
      dsimp [γ]; field_simp [hLog.ne'], Real.exp_log hgR]
  have hDiv' (c : ℕ) (hc : c ∈ Icc 1 ⌊(2*X^v/(L : ℝ))*(X^r/(g : ℝ))⌋₊) :
      c.divisors.card ≤ mult := by
    have hc' : (2*X^v/(L : ℝ))*(X^r/(g : ℝ)) ≤ 2*X^v*X^r :=
      mul_le_mul (div_le_self (by positivity) hL₁) (div_le_self (by positivity) hg₁)
        (by positivity) (by positivity)
    exact hDiv c (mem_Icc.mpr ⟨(mem_Icc.mp hc).1, (mem_Icc.mp hc).2.trans (Nat.floor_mono hc')⟩)
  let B := (24*M*(X^v)^2/(X^s*((g : ℝ)*Real.sqrt g)*L))*W₀^2*
    Real.sqrt ((mult : ℝ)*A*X^(-κ/2))
  by_cases hSkip : skip g
  · have hz : Icc (1:ℕ) 0 = ∅ := by decide
    have hM₀ : 0 ≤ M := by linarith only [hM]
    simp only [Hgood,if_pos hSkip,lowTailTruncatedFourierCell,hz,sum_empty,mul_zero,ite_self,
      bfiCellSum,sum_const_zero,norm_zero]
    positivity
  rw [show Hgood g = H g from if_neg hSkip]
  have hbool : (univ : Finset Bool) = {true, false} := by decide
  have hsum (forward : Bool) :
      ‖∑ positive : Bool,
        bfiCellSum P U V (lowTailTruncatedFourierCell M β f (H g) g L forward positive)‖ ≤ 2*B := by
    apply (norm_sum_le univ _).trans
    calc
      _ ≤ ∑ _ : Bool, B := by
        apply sum_le_sum
        intro positive _
        exact hcap t v r s (γ g) ht htv hv hs₀ hγ₀ hγr hr hs g L hg' hL' hgX
          M hM P U V hP hU hV W₀ hW₀ β f hβ hf mult hDiv' forward positive
      _ = _ := by
        simp only [hbool, sum_insert (by decide : true ∉ ({false} : Finset Bool)), sum_singleton, two_mul]
  apply (norm_sum_le univ _).trans
  calc
    _ ≤ ∑ _ : Bool, 2*B := sum_le_sum (fun forward _ => hsum forward)
    _ = 4*B := by
      simp only [hbool, sum_insert (by decide : true ∉ ({false} : Finset Bool)), sum_singleton] <;> ring
end
end H1LowTail.Sharp
end
end
open Filter Finset Real
open scoped Classical Topology BigOperators FourierTransform ComplexConjugate ContDiff
open H1LowTail TwinH2.Linnik
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem oneGcdPrinted202 :
  let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
(∃ L≥0,∀ᶠ x:ℝ in atTop,∀ C D c d r ℓ:ℝ,1≤C→1≤D→
(c∈Set.Icc 0 2)→(d∈Set.Icc 0 2)→(r∈Set.Icc 0 2)→(ℓ∈Set.Icc 0 2)→
C≤x^c→D≤x^d→∀ R N:ℕ,0<R→0<N→(R:ℝ)≤x^r→(N:ℝ)≤x^ℓ→
∀ (T:Finset (ℤ×ℕ))(a:ℤ×ℕ→ℂ),
(∀ p∈T,p.1≠0∧p.1.natAbs≤N∧0<p.2∧p.2≤R)→
let J:=⌈x^4⌉₊;
let K:=⌈8388608*((J:ℝ)+N)^2*C*R⌉₊;
let F(i j z:ℕ)(y:ℤ):ℂ:=(
if hi:i=0 then 0 else (letI : NeZero i := ⟨hi⟩;
if i.Coprime z then (if IsUnit ((j:ℤ):ZMod i) then
ZMod.stdAddChar (((y*i.gcdB z:ℤ):ZMod i)*(((j:ℤ):ZMod i)⁻¹)) else 0)
else 0));
let ν:=max (max ((c+max r ℓ+max c (d+r))/2)
((2*c+d+(max r ℓ+r)/2+max 0 (d+r-c)/6)/2)) (max (d+(r+ℓ)/2) ((3*c+5*ℓ)/4));
‖∑ p∈T,a p*(∑ i∈Icc 1 K,∑ j∈Icc 0 ⌈3*D⌉₊,
((b ((i:ℝ)/C)*(b ((j:ℝ)/D):ℝ):ℝ):ℂ)*F i j p.2 p.1)‖≤
L*x^(ν+1/5000)*sqrt (∑ p∈T,‖a p‖^2))→
∃ K>0,∀ᶠ x:ℝ in atTop,
let κ:ℝ:=1/20000000;
∀ t v r s:ℝ,1/3≤t→t≤v→v≤4/9-1/4000000→0 ≤ s→
r≤(2-t)/3-κ-v+2*(κ/100)→s≤v-2*(κ/100)→
∀ (P U V:Finset ℕ),
(∀ n∈P,x^v≤(n:ℝ)∧(n:ℝ)≤2*x^v∧Squarefree n)→
(∀ j∈U,x^r/2≤(j:ℝ)∧(j:ℝ)≤x^r)→(∀ q∈V,x^s≤(q:ℝ)∧(q:ℝ)≤2*x^s)→
∀ (w:ℝ)(β f:ℕ→ℝ),0≤w→(∀ n∈P,|β n|≤w)→(∀ j∈U,|f j|≤1)→
∀ m:ℕ,(∀ c∈Icc 1 ⌊2*x^v*x^r⌋₊,c.divisors.card ≤ m)→
let M:=x^(1-v);
let γ(g:ℕ):ℝ:=log g/log x;
let H(g:ℕ):ℕ:=⌊x^(v+2*r+s-γ g-1+κ/100)⌋₊;
let R(d e n k:ℕ):Prop:=n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k;
∀ c:ℕ→ℕ→ℕ→ℕ→ℤ,(∀ d e n k,R d e n k→Int.ModEq d (c d e n k*n) (-2)∧Int.ModEq e (c d e n k*k) (-2))→
let F(d e n k:ℕ)(h:ℤ):ℂ:=(
let D:ℝ:=d.lcm e;
if h=0 then 0 else (M/D:ℝ) • (𝓕 (fun u:ℝ=>(b u:ℂ))) (M/D*h)*
fourier h ((((c d e n k:ℤ):ℝ)/D):UnitAddCircle));
∀ g∈Icc 1 ⌊x^r⌋₊,let z:ℤ:=H g;
‖∑ q∈V,∑ i∈U,∑ j∈U,if i.gcd j=g then
(∑ n∈P,∑ k∈P,if n≠k∧R (q*i) (q*j) n k then
(β n:ℂ)*conj (β k:ℂ)*(f i:ℂ)*conj (f j:ℂ)*∑ h∈Icc (-z) z,F (q*i) (q*j) n k h else 0) else 0‖≤
∑ L∈Icc 1 ⌊2*x^v⌋₊,4*((24*M*(x^v)^2/(x^s*((g:ℝ)*sqrt g)*L))*w^2*sqrt ((m:ℝ)*K*x^(-κ/2))) := by
  classical
  intro b hwin
  letI : TailBalancedBadFourier.Inputs := ⟨hwin,CoveredDivisorSupportA3.multiplicityA3⟩
  obtain ⟨A,hA,h⟩ := H1LowTail.Sharp.eventually_one_gcd (κ:=1/20000000) rfl
  refine ⟨A,hA,?_⟩
  filter_upwards [h,eventually_ge_atTop (16:ℝ)] with x hx hx₁₆
  intro κ t v r s ht htv hv hs hr hsep P U V hP hU hV w β f hw hβ hf m hm M γ H R c hc F g hg z
  have hx₁ : 1 < x := by linarith only [hx₁₆]
  have hM : 4 ≤ M := by
    dsimp only [M]
    calc
      _ = (16:ℝ)^(1/2:ℝ) := by norm_num [← sqrt_eq_rpow]
      _ ≤ x^(1/2:ℝ) := Real.rpow_le_rpow (by norm_num) hx₁₆ (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx₁.le (by linarith only [hv])
  let β' (n:ℕ) : ℂ := β n
  let f' (j:ℕ) : ℂ := f j
  have hc₀ := hx t v r s ht htv hv hs hr hsep M hM P U V hP hU hV w hw β' f'
    (fun n hn=>by simpa only [β',Complex.norm_real,Real.norm_eq_abs] using hβ n hn)
    (fun j hj=>by simpa only [f',Complex.norm_real,Real.norm_eq_abs] using hf j hj) m hm g hg
  let Hd (u:ℕ) := if u≠g then 0 else ⌊x^(v+2*(r-γ u)+(s+γ u)-1+κ/100)⌋₊
  let cost := ∑ L∈Icc 1 ⌊2*x^v⌋₊,4*((24*M*(x^v)^2/(x^s*((g:ℝ)*sqrt g)*L))*w^2*sqrt ((m:ℝ)*A*x^(-κ/2)))
  change ‖bfiCellSum P U V (lowTailTruncatedOffDiagonal M β' f' Hd)‖ ≤ cost at hc₀
  have hV₀ (q:ℕ) (hq:q∈V) : 0<q :=
    Nat.cast_pos.mp ((rpow_pos_of_pos (zero_lt_one.trans hx₁) s).trans_le (hV q hq).1)
  have hU₀ (i:ℕ) (hi:i∈U) : 0 < i :=
    Nat.cast_pos.mp ((by positivity : 0 < x^r/2).trans_le (hU i hi).1)
  have hp := TailBalancedFourier.printed_sum M P U V β' f' Hd c hc hU₀ hV₀
  change bfiCellSum P U V (lowTailTruncatedOffDiagonal M β' f' Hd) =
    (∑ q∈V,∑ i∈U,∑ j∈U,∑ n∈P,∑ k∈P,if n≠k∧R (q*i) (q*j) n k then
      β' n*conj (β' k)*f' i*conj (f' j)*
        ∑ a∈Icc (-(Hd (i.gcd j):ℤ)) (Hd (i.gcd j):ℤ),F (q*i) (q*j) n k a else 0) at hp
  rw [hp] at hc₀
  refine (le_of_eq (congrArg (fun u:ℂ => ‖u‖) ?_)).trans hc₀
  refine sum_congr rfl fun q _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases he : i.gcd j=g
  · have hg' : (Hd (i.gcd j):ℤ) = z := by
      rw [he]
      have hc' : Hd g = H g := by
        dsimp only [Hd,H,γ]
        rw [if_neg (fun h : g ≠ g => h rfl)]
        exact TailBalancedFourier.cutoff_eq x v r s κ g
      exact congrArg (fun u:ℕ => (u:ℤ)) hc'
    simp only [if_pos he,hg',β',f']
  · have hz : Hd (i.gcd j)=0 := if_pos he
    simp [he,hz,F]
end TailBalancedBadLibrary
end

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := TailBalancedBadLibrary.oneGcdPrinted202
