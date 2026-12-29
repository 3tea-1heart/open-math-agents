import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1

-- Step Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1: hypothesis H1 of reduction Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1
-- Credit: @MonMothma1ABY

/-!
# Upper bound for the archimedean phase

We use the Euler limit for log Γ on the open right half-plane. In the
difference of the two Euler approximants at 1/4 ± it the real constants
cancel. The remaining sum consists of angles arctan(t/(m+1/4)).
Since these decrease in m, summing the increments of a primitive bounds
the sum from below. The omitted interval from 0 to 1/4 costs at most π/8.
Thus the difference after incorporating the factor π^(-s/2) is at most

    2 t (log(t/π) - 1) + π/4.

Here t = 1500087666400. A lower Taylor polynomial for the exponential at
a scaled argument and a rational lower bound for π give the required
accuracy. All comparisons use real inequalities, with no rounding oracle.
-/

namespace GammaPhase
open Complex Filter Set
open scoped Topology Classical
noncomputable section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4addeb240d04c14ba087a3ae2a019ce762e00e04/proofs/oeis-a263979.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @studer
-- Adapted and shortened to retain just the continuous logarithm and its Euler limit.
/- Licensed PrimeNumberTheoremAnd sources from commit 3853b4ba456ebf0d441e46c68df49231b5ec0d8a.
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
/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robby Sneiderman
-/

/- PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Gamma.DigammaSeries -/
open Filter Topology Finset Nat
/-- The norm of `(n : ℂ) + 1` is `n + 1`. -/
lemma norm_natCast_add_one (n : ℕ) : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
  rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, norm_natCast]
  push_cast
  ring

/-- The partial sums of the series `∑ 1 / (m + 1)` are the harmonic numbers. -/
lemma sum_inv_natCast_add_one (n : ℕ) :
    ∑ m ∈ Finset.range n, ((m : ℂ) + 1)⁻¹ = ((harmonic n : ℚ) : ℂ) := by
  rw [harmonic]
  push_cast
  rfl

/-- The summand of the digamma series, in closed form. -/
lemma inv_add_one_sub_inv_eq {z : ℂ} {m : ℕ} (hzm : z + m ≠ 0) :
    ((m : ℂ) + 1)⁻¹ - (z + m)⁻¹ = (z - 1) * (((m : ℂ) + 1) * (z + m))⁻¹ := by
  have hm : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
  field_simp
  ring

/-- The Weierstrass bound for the digamma series summand on a bounded substrip of the
right half-plane. -/
lemma norm_inv_add_one_sub_inv_le {a R : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {z : ℂ}
    (hza : a ≤ z.re) (hzR : ‖z‖ ≤ R) (m : ℕ) :
    ‖((m : ℂ) + 1)⁻¹ - (z + m)⁻¹‖ ≤ (R + 1) / (a * ((m : ℝ) + 1) ^ 2) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hR0 : (0 : ℝ) ≤ R := le_trans (norm_nonneg z) hzR
  have hrepos : 0 < (z + m).re := by
    rw [add_re, natCast_re]
    linarith
  have hzm : z + m ≠ 0 := fun h => by simp [h] at hrepos
  have hnorm_zm : a * ((m : ℝ) + 1) ≤ ‖z + m‖ := by
    have h1 : (z + m).re ≤ ‖z + m‖ := re_le_norm _
    rw [add_re, natCast_re] at h1
    nlinarith
  have hz1 : ‖z - 1‖ ≤ R + 1 := le_trans (norm_sub_le z 1) (by rw [norm_one]; linarith)
  rw [inv_add_one_sub_inv_eq hzm, norm_mul, norm_inv, norm_mul, norm_natCast_add_one,
    ← div_eq_mul_inv]
  calc ‖z - 1‖ / (((m : ℝ) + 1) * ‖z + m‖)
      ≤ (R + 1) / (((m : ℝ) + 1) * (a * ((m : ℝ) + 1))) := by
        gcongr
    _ = (R + 1) / (a * ((m : ℝ) + 1) ^ 2) := by ring_nf

/-- Summability of the comparison series `∑ 1 / (m + 1) ^ 2`. -/
lemma summable_one_div_natCast_add_one_sq :
    Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2) := by
  have h := Real.summable_one_div_nat_pow.mpr (one_lt_two : (1 : ℕ) < 2)
  exact ((summable_nat_add_iff 1).mpr h).congr fun n => by push_cast; ring


/-- The sequence of approximations to a logarithm of `Gamma z`, the complex analogue of
`Real.BohrMollerup.logGammaSeq`. For `0 < z.re` it converges to a logarithm of `Gamma z`,
and its derivative sequence converges, uniformly on bounded substrips of the half-plane,
to `digamma z`. -/
noncomputable def logGammaSeq (z : ℂ) (n : ℕ) : ℂ :=
  z * (Real.log n : ℂ) + (Real.log (n !) : ℂ) - ∑ m ∈ Finset.range (n + 1), log (z + m)

/-- The increment of `logGammaSeq` in closed form. -/
lemma logGammaSeq_succ_sub {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    logGammaSeq z (n + 1) - logGammaSeq z n
      = z * ((Real.log ((n : ℝ) + 1) - Real.log n : ℝ) : ℂ) - log (1 + z / ((n : ℂ) + 1)) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnC : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hx : 1 + z / ((n : ℂ) + 1) ≠ 0 := by
    intro h
    have hzval : z = -((n : ℂ) + 1) := by
      field_simp at h
      linear_combination h
    rw [hzval] at hz
    simp only [neg_re, add_re, natCast_re, one_re] at hz
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hfacC : (Real.log ((n + 1)!) : ℂ)
      = (Real.log ((n : ℝ) + 1) : ℂ) + (Real.log (n !) : ℂ) := by
    have hfac : Real.log (((n + 1)! : ℕ) : ℝ)
        = Real.log ((n : ℝ) + 1) + Real.log ((n ! : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      rw [Real.log_mul (by positivity) (by exact_mod_cast n.factorial_ne_zero)]
    rw [← ofReal_add]
    exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) hfac
  have hlog : log (z + ((n + 1 : ℕ) : ℂ))
      = (Real.log ((n : ℝ) + 1) : ℂ) + log (1 + z / ((n : ℂ) + 1)) := by
    have hxx : ((((n : ℝ) + 1) : ℝ) : ℂ) * (1 + z / ((n : ℂ) + 1)) = z + ((n + 1 : ℕ) : ℂ) := by
      push_cast
      field_simp
      ring
    rw [← hxx, log_ofReal_mul hn1 hx]
  unfold logGammaSeq
  rw [Finset.sum_range_succ, hfacC, hlog]
  push_cast
  ring

/-- For `0 < z.re`, the sequence `logGammaSeq z` is Cauchy. -/
lemma cauchySeq_logGammaSeq {z : ℂ} (hz : 0 < z.re) : CauchySeq (logGammaSeq z) := by
  apply cauchySeq_of_summable_dist
  apply Summable.of_norm_bounded_eventually_nat
    (g := fun n => (2 * ‖z‖ + ‖z‖ ^ 2) * (1 / ((n : ℝ) + 1) ^ 2))
    (summable_one_div_natCast_add_one_sq.mul_left _)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈2 * ‖z‖⌉₊] with n hn1 hn2
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn2R : 2 * ‖z‖ ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn2)
  have hw : ‖z / ((n : ℂ) + 1)‖ = ‖z‖ / ((n : ℝ) + 1) := by
    rw [norm_div, norm_natCast_add_one]
  have hw2 : ‖z / ((n : ℂ) + 1)‖ ≤ 1 / 2 := by
    rw [hw, div_le_iff₀ (by positivity)]
    linarith
  simp only [Nat.succ_eq_add_one]
  rw [Real.norm_of_nonneg dist_nonneg, dist_eq_norm, ← norm_neg, neg_sub,
    logGammaSeq_succ_sub hz n]
  have key : z * ((Real.log ((n : ℝ) + 1) - Real.log n : ℝ) : ℂ) - log (1 + z / ((n : ℂ) + 1))
      = z * ((Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
        + (z / ((n : ℂ) + 1) - log (1 + z / ((n : ℂ) + 1))) := by
    push_cast
    ring
  rw [key]
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog_est : |Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹|
      ≤ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
    have hdiv : Real.log ((n : ℝ) + 1) - Real.log n = Real.log (((n : ℝ) + 1) / n) :=
      (Real.log_div (by positivity) (by positivity)).symm
    have l1 : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / n := by
      rw [hdiv]
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / n by positivity)
      have he : ((n : ℝ) + 1) / n - 1 = 1 / n := by
        field_simp
        ring
      linarith
    have l2 : ((n : ℝ) + 1)⁻¹ ≤ Real.log ((n : ℝ) + 1) - Real.log n := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) / ((n : ℝ) + 1) by positivity)
      rw [Real.log_div hn0.ne' (by positivity)] at h
      have he : (n : ℝ) / ((n : ℝ) + 1) - 1 = -((n : ℝ) + 1)⁻¹ := by
        field_simp
        ring
      rw [he] at h
      linarith
    have hcomp : 1 / (n : ℝ) - ((n : ℝ) + 1)⁻¹ ≤ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
      have he : 1 / (n : ℝ) - ((n : ℝ) + 1)⁻¹ = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
        field_simp
        ring
      rw [he, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [abs_le]
    constructor
    · have : (0 : ℝ) ≤ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by positivity
      linarith
    · linarith
  calc ‖z * ((Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
        + (z / ((n : ℂ) + 1) - log (1 + z / ((n : ℂ) + 1)))‖
      ≤ ‖z * ((Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)‖
        + ‖z / ((n : ℂ) + 1) - log (1 + z / ((n : ℂ) + 1))‖ := norm_add_le _ _
    _ ≤ ‖z‖ * (2 * (1 / ((n : ℝ) + 1) ^ 2)) + ‖z‖ ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
        apply _root_.add_le_add
        · rw [norm_mul, norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hlog_est (norm_nonneg z)
        · have hlt : ‖z / ((n : ℂ) + 1)‖ < 1 := lt_of_le_of_lt hw2 (by norm_num)
          have hb := norm_log_one_add_sub_self_le hlt
          rw [← norm_neg, neg_sub]
          calc ‖log (1 + z / ((n : ℂ) + 1)) - z / ((n : ℂ) + 1)‖
              ≤ ‖z / ((n : ℂ) + 1)‖ ^ 2 * (1 - ‖z / ((n : ℂ) + 1)‖)⁻¹ / 2 := hb
            _ ≤ ‖z / ((n : ℂ) + 1)‖ ^ 2 * 2 / 2 := by
                have h2 : (1 - ‖z / ((n : ℂ) + 1)‖)⁻¹ ≤ 2 := by
                  rw [← one_div]
                  have h3 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2)
                    (by linarith : (1 : ℝ) / 2 ≤ 1 - ‖z / ((n : ℂ) + 1)‖)
                  simpa using h3
                gcongr
            _ = ‖z / ((n : ℂ) + 1)‖ ^ 2 := by ring
            _ = ‖z‖ ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
                rw [hw, div_pow]
                ring
    _ = (2 * ‖z‖ + ‖z‖ ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) := by ring

/-- On the right half-plane, `exp (logGammaSeq z n) = GammaSeq z n` for `n ≠ 0`. -/
lemma exp_logGammaSeq {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : n ≠ 0) :
    exp (logGammaSeq z n) = GammaSeq z n := by
  have hne : ∀ m : ℕ, z + (m : ℂ) ≠ 0 := by
    intro m h
    have hpos : 0 < (z + (m : ℂ)).re := by
      rw [add_re, natCast_re]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    simp [h] at hpos
  unfold logGammaSeq GammaSeq
  rw [exp_sub, exp_add, exp_sum]
  congr 1
  · congr 1
    · rw [natCast_log, cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), mul_comm z (log (n : ℂ))]
    · rw [natCast_log, exp_log (by exact_mod_cast n.factorial_ne_zero)]
  · exact Finset.prod_congr rfl fun m _ => exp_log (hne m)

lemma branch {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    ContinuousAt (fun w => limUnder atTop (logGammaSeq w)) z₀ ∧
    exp (limUnder atTop (logGammaSeq z₀)) = Gamma z₀ := by
  set a : ℝ := min (z₀.re / 2) 1 with ha_def
  set R : ℝ := ‖z₀‖ + 1 with hR_def
  have ha : 0 < a := lt_min (by linarith) one_pos
  have ha1 : a ≤ 1 := min_le_right _ _
  set s : Set ℂ := {w : ℂ | a < w.re} ∩ {w : ℂ | ‖w‖ < R} with hs_def
  have hs_open : IsOpen s :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have haz : a < z₀.re := by
    rw [ha_def]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hz₀R : ‖z₀‖ < R := by rw [hR_def]; linarith
  have hz₀s : z₀ ∈ s := ⟨haz, hz₀R⟩
  have hmem : ∀ w ∈ s, a ≤ w.re ∧ ‖w‖ ≤ R := fun w hw => ⟨le_of_lt hw.1, le_of_lt hw.2⟩
  have hre_pos : ∀ w ∈ s, 0 < w.re := fun w hw => lt_trans ha hw.1
  -- the Weierstrass majorant
  have hu : Summable (fun m : ℕ => (R + 1) / (a * ((m : ℝ) + 1) ^ 2)) := by
    refine (summable_one_div_natCast_add_one_sq.mul_left ((R + 1) / a)).congr fun m => ?_
    rw [mul_one_div, div_div]
  -- uniform convergence of the partial sums of the packet series
  have hM : TendstoUniformlyOn
      (fun (N : ℕ) (w : ℂ) => ∑ m ∈ Finset.range N, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹))
      (fun (w : ℂ) => ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹)) atTop s :=
    tendstoUniformlyOn_tsum_nat hu fun m w hw =>
      norm_inv_add_one_sub_inv_le ha ha1 (hmem w hw).1 (hmem w hw).2 m
  have hM1 : TendstoUniformlyOn
      (fun (n : ℕ) (w : ℂ) => ∑ m ∈ Finset.range (n + 1), (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹))
      (fun (w : ℂ) => ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹)) atTop s := by
    intro u hu'
    exact (tendsto_add_atTop_nat 1).eventually (hM u hu')
  -- the constant part tends to `-γ`
  have hcR : Tendsto (fun n : ℕ => Real.log n - (harmonic n : ℝ) - ((n : ℝ) + 1)⁻¹) atTop
      (𝓝 (-Real.eulerMascheroniConstant)) := by
    have h1 : Tendsto (fun n : ℕ => Real.log n - (harmonic n : ℝ)) atTop
        (𝓝 (-Real.eulerMascheroniConstant)) :=
      Real.tendsto_harmonic_sub_log.neg.congr fun n => by ring
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      apply Filter.Tendsto.inv_tendsto_atTop
      exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa using h1.sub h2
  have hcC : Tendsto (fun n : ℕ => ((Real.log n - (harmonic n : ℝ) - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ))
      atTop (𝓝 (-(Real.eulerMascheroniConstant : ℂ))) := by
    have h := (continuous_ofReal.tendsto (-Real.eulerMascheroniConstant)).comp hcR
    have hval : ((-Real.eulerMascheroniConstant : ℝ) : ℂ) = -(Real.eulerMascheroniConstant : ℂ) := by
      push_cast
      ring
    rw [← hval]
    exact h
  have hcU := hcC.tendstoUniformlyOn_const s
  -- assemble: the derivative sequence converges uniformly on `s`
  have hF' : TendstoUniformlyOn
      (fun (n : ℕ) (w : ℂ) => (Real.log n : ℂ) - ∑ m ∈ Finset.range (n + 1), (w + m)⁻¹)
      (fun (w : ℂ) => -(Real.eulerMascheroniConstant : ℂ)
        + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹)) atTop s := by
    have hadd := hcU.add hM1
    refine hadd.congr ?_
    filter_upwards with n
    intro w hw
    simp only [Pi.add_apply]
    rw [Finset.sum_sub_distrib, sum_inv_natCast_add_one (n + 1)]
    push_cast [harmonic_succ]
    ring
  -- the derivatives of `logGammaSeq`
  have hderiv : ∀ n : ℕ, ∀ x : ℂ, x ∈ s →
      HasDerivAt (fun w => logGammaSeq w n)
        ((Real.log n : ℂ) - ∑ m ∈ Finset.range (n + 1), (x + m)⁻¹) x := by
    intro n x hx
    have hre : 0 < x.re := hre_pos x hx
    have h1 : HasDerivAt (fun w : ℂ => w * (Real.log n : ℂ) + (Real.log (n !) : ℂ))
        ((Real.log n : ℂ)) x := (hasDerivAt_mul_const _).add_const _
    have h2 : HasDerivAt (fun w : ℂ => ∑ m ∈ Finset.range (n + 1), log (w + m))
        (∑ m ∈ Finset.range (n + 1), (x + m)⁻¹) x := by
      apply HasDerivAt.fun_sum
        (A := fun (m : ℕ) (w : ℂ) => log (w + m)) (A' := fun m : ℕ => (x + m)⁻¹)
      intro m _
      have hmem : x + (m : ℂ) ∈ slitPlane := by
        rw [mem_slitPlane_iff]
        left
        rw [add_re, natCast_re]
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      have hinner : HasDerivAt (fun w : ℂ => w + (m : ℂ)) 1 x := (hasDerivAt_id x).add_const _
      simpa using! (hasDerivAt_log hmem).comp x hinner
    simpa only [logGammaSeq] using! h1.sub h2
  -- pointwise convergence to the limit function
  have hptw : ∀ x : ℂ, x ∈ s →
      Tendsto (fun n => logGammaSeq x n) atTop (𝓝 (limUnder atTop (logGammaSeq x))) :=
    fun x hx => (cauchySeq_logGammaSeq (hre_pos x hx)).tendsto_limUnder
  -- differentiate the limit
  have hkey : HasDerivAt (fun w => limUnder atTop (logGammaSeq w))
      (-(Real.eulerMascheroniConstant : ℂ)
        + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹)) z₀ :=
    hasDerivAt_of_tendstoUniformlyOn hs_open hF'
      (Filter.Eventually.of_forall fun n x hx => hderiv n x hx) hptw hz₀s
  -- identify the exponential of the limit with `Gamma`
  have hEq : ∀ w ∈ s, exp (limUnder atTop (logGammaSeq w)) = Gamma w := by
    intro w hw
    have h2 := (continuous_exp.tendsto _).comp (hptw w hw)
    have h3 : Tendsto (fun n => GammaSeq w n) atTop
        (𝓝 (exp (limUnder atTop (logGammaSeq w)))) := by
      apply h2.congr'
      filter_upwards [eventually_ne_atTop 0] with n hn
      exact exp_logGammaSeq (hre_pos w hw) hn
    exact tendsto_nhds_unique h3 (GammaSeq_tendsto_Gamma w)
  exact ⟨hkey.continuousAt,hEq z₀ hz₀s⟩

lemma phasePi : (3.141592653589793 : ℝ) < Real.pi := by
  linarith [Real.pi_gt_d20]

set_option maxHeartbeats 700000 in
lemma number_bound : Real.log (1500087666400 / Real.pi) ≤ 26.89181478074620 := by
  let x : ℝ := 0.2100923029745796875
  have h : 1.2337919373668819 ≤ Real.exp x := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (show 0 ≤ x by unfold x; norm_num) 13)
    norm_num [Finset.sum_range_succ, Nat.factorial,x]
  rw [Real.log_le_iff_le_exp (by positivity),
    show (26.89181478074620:ℝ) = (128:ℕ) * x by unfold x;norm_num,Real.exp_nat_mul]
  apply le_trans _ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.2337919373668819) h 128)
  refine le_trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) phasePi.le) ?_
  norm_num


def turn (t x : ℝ) := Real.pi / 2 - Real.arctan (x/t)

def primitive (t x : ℝ) := x * turn t x + (t/2) * Real.log (x^2+t^2)

lemma turn_atan {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    turn t x = Real.arctan (t/x) := by
  rw [turn, ← Real.arctan_inv_of_pos (div_pos hx ht),inv_div]

lemma deriv_primitive {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (primitive t) (turn t x) x := by
  have h := (hasDerivAt_id' x).div_const t |>.arctan
  have g := (hasDerivAt_id' x).mul (h.const_sub (Real.pi/2))
  have l := (((hasDerivAt_id' x).pow 2).add_const (t^2)).log (show x^2 + t^2 ≠ 0 by positivity)
  convert g.add (l.const_mul (t/2)) using 1
  all_goals first | rfl | (simp only [turn, Pi.pow_apply];field_simp;ring)

lemma primitive_diff {x y t : ℝ} (ht : 0 < t) (h : x < y) :
    primitive t y - primitive t x ≤ (y-x)*turn t x := by
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (primitive t) (turn t) h
    (fun u _ => (deriv_primitive ht u).continuousAt.continuousWithinAt)
    (fun u _ => deriv_primitive ht u)
  have hu : turn t s ≤ turn t x := sub_le_sub_left
    (Real.arctan_strictMono.monotone (div_le_div_of_nonneg_right hs.1.le ht.le)) _
  rw [mul_comm,← div_le_iff₀ (sub_pos.mpr h),← he]
  exact hu

lemma atan_lower {v : ℝ} (hv : 0 < v) :
    v / (1 + v^2) ≤ Real.arctan v := by
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun x => 1/(1+x^2))
    hv Real.continuous_arctan.continuousOn (fun u _ => Real.hasDerivAt_arctan u)
  rw [Real.arctan_zero,sub_zero,sub_zero] at he
  have up : 1/(1+v^2) ≤ 1/(1+s^2) := by
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
    · exact hs.1.le
    · exact hs.2.le
  rw [he,le_div_iff₀ hv] at up
  simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm] using up

lemma primitive_sum {t : ℝ} (ht : 0 < t) (n : ℕ) :
    primitive t ((n:ℝ)+1+1/4) - (t*Real.log t + Real.pi/8) ≤
      ∑ m ∈ Finset.range (n+1), turn t (1/4+m) := by
  let f : ℕ → ℝ := fun i => primitive t (1/4+i)
  have p : f 0 ≤ t * Real.log t + Real.pi/8 := by
    have b := primitive_diff ht (by norm_num : (0:ℝ) < 1/4)
    have h0 : primitive t 0 = t * Real.log t := by
      rw [primitive, zero_mul,zero_add,zero_pow (by decide : 2 ≠ 0),zero_add,Real.log_pow]
      push_cast;ring
    simp only [turn,zero_div,Real.arctan_zero,sub_zero] at b
    rw [h0] at b
    simp only [f,Nat.cast_zero, add_zero]
    linarith
  have h := Finset.sum_le_sum (s:=Finset.range (n+1))
    (f:=fun i => f (i+1) - f i) (g:=fun i => turn t (1/4+i))
    (by
      intro i _
      have a := primitive_diff ht (show (1/4:ℝ) + i < 1/4 + (↑(i+1:ℕ):ℝ) by push_cast; linarith)
      rw [show (1/4:ℝ) + (↑(i+1:ℕ):ℝ) - (1/4 + i) = 1 by push_cast;ring,one_mul] at a
      exact a)
  rw [Finset.sum_range_sub] at h
  have e : f (n+1) = primitive t ((n:ℝ)+1+1/4) := by unfold f;push_cast;rw [add_comm]
  rw [e] at h
  linarith only [h,p]


lemma phase_of_pos {z : ℂ} (hz : 0 < z.re) :
    (Complex.log z).im = Real.arctan (z.im / z.re) := by
  have p := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  rw [Complex.log_im,← Complex.tan_arg,Real.arctan_tan p.1 p.2]

lemma primitive_lower {x t n : ℝ} (ht : 0 < t) (hn : 0 < n) (hx : n ≤ x) :
    t / (1+(t/x)^2) + t * Real.log n ≤ primitive t x := by
  have hp := hn.trans_le hx
  rw [primitive,turn_atan hp ht]
  apply _root_.add_le_add
  · have h := mul_le_mul_of_nonneg_left (atan_lower (div_pos ht hp)) hp.le
    rwa [← mul_div_assoc,mul_div_cancel₀ _ hp.ne'] at h
  · have h := Real.log_le_log (by positivity : 0 < n^2) (show n^2 ≤ x^2+t^2 by nlinarith)
    rw [Real.log_pow] at h
    push_cast at h
    linarith only [mul_le_mul_of_nonneg_left h ht.le]

lemma turn_limit (t : ℝ) :
    Tendsto (fun n : ℕ => t / (1+(t/((n:ℝ)+1+1/4))^2)) atTop (𝓝 t) := by
  have lim : Tendsto (fun n : ℕ => (n:ℝ)+1+1/4) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have a := (tendsto_const_nhds (x:=t)).div_atTop lim
  have b := (tendsto_const_nhds (x:=(1:ℝ))).add (a.pow 2)
  simpa using! (tendsto_const_nhds (x:=t)).div b (by norm_num)


/-- The phases of both Euler approximants are computed before taking the limit.
In particular no multiple of 2π can enter the difference. -/
lemma seq_im {z : ℂ} (hz : z.re = 1/4) (n : ℕ) :
    (logGammaSeq z n).im = z.im * Real.log n -
      ∑ m ∈ Finset.range (n+1), Real.arctan (z.im / (1/4+m)) := by
  rw [logGammaSeq,sub_im,add_im,im_mul_ofReal,ofReal_im,add_zero,im_sum]
  congr 1
  exact Finset.sum_congr rfl fun m _ => by
    rw [phase_of_pos (by rw [add_re,hz,natCast_re];positivity),add_im,natCast_im,
      add_zero,add_re,hz,natCast_re]

lemma difference {z w : ℂ} {t : ℝ} (ht : 0 < t)
    (za : z.re = 1/4) (wa : w.re = 1/4) (zi : z.im = t) (wi : w.im = -t) :
    (limUnder atTop (logGammaSeq z)).im - (limUnder atTop (logGammaSeq w)).im ≤
      2 * (t * Real.log t + Real.pi/8 - t) := by
  have lz := (Complex.continuous_im.tendsto _).comp
    (cauchySeq_logGammaSeq (z:=z) (by rw [za]; norm_num)).tendsto_limUnder
  have lw := (Complex.continuous_im.tendsto _).comp
    (cauchySeq_logGammaSeq (z:=w) (by rw [wa]; norm_num)).tendsto_limUnder
  have h := (tendsto_const_nhds (x:=(2:ℝ))).mul ((tendsto_const_nhds
    (x:=t * Real.log t + Real.pi/8)).sub (turn_limit t))
  apply le_of_tendsto_of_tendsto (lz.sub lw) h
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have a := primitive_sum ht n
  have b := primitive_lower ht (by exact_mod_cast hn : 0 < (n:ℝ))
    (show (n:ℝ) ≤ n+1+1/4 by linarith)
  have et (m : ℕ) : turn t (1/4 + m) = Real.arctan (t/(1/4+m)) := turn_atan (by positivity) ht
  simp_rw [et] at a
  dsimp only [Function.comp_apply,Pi.sub_apply,Pi.mul_apply]
  rw [seq_im za,seq_im wa,zi,wi]
  simp only [neg_div,Real.arctan_neg,Finset.sum_neg_distrib,neg_mul]
  linarith only [a,b]


def arch (s : ℂ) :=
  (Real.log Real.pi : ℂ) * (-s / 2) + limUnder atTop (logGammaSeq (s/2))

lemma arch_cont {s : ℂ} (hs : 0 < s.re) : ContinuousAt arch s := by
  have h : 0 < (s/2).re := by simp; positivity
  exact (show ContinuousAt (fun z : ℂ => (Real.log Real.pi : ℂ) * (-z / 2)) s by
    fun_prop).add ((branch h).1.comp (f:=fun z : ℂ => z/2) (by fun_prop : ContinuousAt (fun z : ℂ => z/2) s))

lemma arch_exp {s : ℂ} (hs : 0 < s.re) : Complex.exp (arch s) = Gammaℝ s := by
  have h : 0 < (s/2).re := by simp; positivity
  rw [arch,Complex.exp_add,(branch h).2, Gammaℝ_def,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
    ← Complex.ofReal_log Real.pi_pos.le]

lemma arch_im (s : ℂ) : (arch s).im =
    (limUnder atTop (logGammaSeq (s/2))).im - s.im/2 * Real.log Real.pi := by
  rw [arch,Complex.add_im,Complex.im_ofReal_mul]
  simp
  ring

lemma phaseHeight : (0:ℝ) < 3000175332800 := by norm_num

lemma result :
    let u : ℂ := 1/2 + 3000175332800 * I
    ∃ G : ℂ → ℂ, ContinuousOn G {s | 0 < s.re} ∧
      (∀ s : ℂ, 0 < s.re → Complex.exp (G s) = Gammaℝ s) ∧
      (G u).im - (G (1-u)).im ≤ 24726306874273 * Real.pi := by
  intro u
  refine ⟨arch,fun _ hs => (arch_cont hs).continuousWithinAt, fun _ hs => arch_exp hs,?_⟩
  have hu : u.im = 3000175332800 := by norm_num [u]
  have hv : (1-u).im = -3000175332800 := by rw [sub_im,one_im,hu,zero_sub]
  have a := difference (z:=u/2) (w:=(1-u)/2) (t:=1500087666400)
    (by linarith [phaseHeight]) (by norm_num [u]) (by norm_num [u])
    (by norm_num [u]) (by norm_num [u])
  rw [arch_im,arch_im,hu,hv]
  have b := number_bound
  rw [Real.log_div (by norm_num) Real.pi_ne_zero] at b
  linarith only [a,b,phasePi]
end
end GammaPhase


theorem OMA.solution : OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  exact GammaPhase.result
