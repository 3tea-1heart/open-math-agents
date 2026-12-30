import OMAReductions.R_Constant7b_c7b_upper_bound_R2
import Mathlib
/-!
本步证明两个周期格的 Weierstrass 不变量与扭点值，进而得到格点平移
公式和 sigma 函数的统一增长界。周期采用完整周期。

改编自 Prajay Basu, github.com/prajaybasu/gamma-measure, 8ffad043。
适配 Lean 4.33.1 并重新选取估计常数。
Gamma irrationality measures
Copyright (c) 2026 Prajay Basu

Original contributions are supplied under the MIT License in LICENSE.
The following adaptations retain the Apache License, Version 2.0. Its
full text is included in Constant7b.c7b_upper_bound.R2.H1.lean.

Shawn Krisman and contributors, telaviv/waldschmidt-subgroup-theorem
https://github.com/telaviv/waldschmidt-subgroup-theorem
Revision e116a28c34810a802868965d00d2ae986fa627e7
The files under lean/LSG/ and the adaptations in GammaCMPeriods.lean
and GammaAnalyticRows.lean use this work. Changes include module and
Mathlib API updates and normalization to full periods.

Bastiaan J Braams, lean-DLMF
https://github.com/bjbraams/lean-DLMF
Revision 1585f72ef686b908561923261945614cd174d852
GammaHexIntegral.lean, GammaHexLattice.lean and GammaHexPeriod.lean
adapt the equianharmonic period calculation to the full-period API.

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

MIT License

Copyright (c) 2026 Prajay Basu

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
noncomputable section
-- LSG.LemniscateIndep.Integral
section
noncomputable section
open MeasureTheory Set Real
namespace LSG.LemniscateIndep
noncomputable def varpi : ℝ := Real.Gamma (1 / 4) ^ 2 / (2 * Real.sqrt (2 * π))
def lemInt (t : ℝ) : ℝ := 1 / Real.sqrt (1 - t ^ 4)
def betaInt (u : ℝ) : ℝ := u ^ (-(3 / 4 : ℝ)) * (1 - u) ^ (-(1 / 2 : ℝ))
lemma image_pow_four_Ioo : (fun t : ℝ => t ^ 4) '' Ioo 0 1 = Ioo 0 1 := by
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨pow_pos ht.1 4, pow_lt_one₀ ht.1.le ht.2 (by norm_num)⟩
  · intro hu
    refine ⟨u ^ (1 / 4 : ℝ), ⟨Real.rpow_pos_of_pos hu.1 _,
      Real.rpow_lt_one hu.1.le hu.2 (by norm_num)⟩, ?_⟩
    dsimp only
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.1.le]
    norm_num
lemma setIntegral_betaInt :
    ∫ u in Ioo (0 : ℝ) 1, betaInt u = 4 * ∫ t in Ioo (0 : ℝ) 1, lemInt t := by
  have hinj : InjOn (fun t : ℝ => t ^ 4) (Ioo 0 1) := fun a ha b hb h =>
    (pow_left_inj₀ ha.1.le hb.1.le (by norm_num)).mp h
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t _ => (hasDerivAt_pow 4 t).hasDerivWithinAt) hinj betaInt
  rw [image_pow_four_Ioo] at h
  rw [h, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
  have ht0 : 0 < t := ht.1
  have h1 : 0 < 1 - t ^ 4 := sub_pos.2 (pow_lt_one₀ ht.1.le ht.2 (by norm_num))
  have hpow : (t ^ 4) ^ (-(3 / 4 : ℝ)) = (t ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast t 4, ← Real.rpow_mul ht0.le,
      show ((4 : ℕ) : ℝ) * (-(3 / 4 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg ht0.le, Real.rpow_natCast]
  have hsq : (1 - t ^ 4) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 - t ^ 4))⁻¹ := by
    rw [Real.rpow_neg h1.le, Real.sqrt_eq_rpow]
  simp only [betaInt, smul_eq_mul, hpow, hsq, lemInt]
  rw [abs_of_pos (by positivity)]
  have : (t ^ 3) ≠ 0 := by positivity
  field_simp
  ring
lemma betaIntegral_quarter_half' :
    Complex.betaIntegral (1 / 4) (1 / 2) = ((∫ u in Ioo (0 : ℝ) 1, betaInt u : ℝ) : ℂ) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_ofReal, Complex.betaIntegral]
  refine intervalIntegral.integral_congr (fun x hx => ?_)
  rw [uIcc_of_le zero_le_one] at hx
  simp only [betaInt, Complex.ofReal_mul]
  rw [Complex.ofReal_cpow hx.1, Complex.ofReal_cpow (sub_nonneg.2 hx.2)]
  push_cast
  norm_num
theorem varpi_eq_integral : varpi = 2 * ∫ t in (0 : ℝ)..1, lemInt t := by
  have hBG := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s := 1 / 4) (t := 1 / 2) (by norm_num) (by norm_num)
  rw [betaIntegral_quarter_half', setIntegral_betaInt] at hBG
  have hc : ∀ x : ℝ, Complex.Gamma (x : ℂ) = (Real.Gamma x : ℂ) := Complex.Gamma_ofReal
  have hBG' : Real.Gamma (1 / 4) * Real.Gamma (1 / 2) =
      Real.Gamma (3 / 4) * (4 * ∫ t in Ioo (0 : ℝ) 1, lemInt t) := by
    have e1 : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
    have e2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    have e3 : (1 / 4 + 1 / 2 : ℂ) = ((3 / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [e3, e1, e2, hc, hc, hc] at hBG
    exact_mod_cast hBG
  have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 4)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, show π * (1 / 4) = π / 4 by ring,
    Real.sin_pi_div_four] at hrefl
  rw [Real.Gamma_one_half_eq] at hBG'
  have hI : ∫ t in (0 : ℝ)..1, lemInt t = ∫ t in Ioo (0 : ℝ) 1, lemInt t := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  set J := ∫ t in Ioo (0 : ℝ) 1, lemInt t
  set g1 := Real.Gamma (1 / 4)
  set g3 := Real.Gamma (3 / 4)
  have hs : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hq : 0 < √2 := by positivity
  have hq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  have h2π : √(2 * π) = √2 * √π := Real.sqrt_mul (by norm_num) π
  have hg3 : 0 < g3 := Real.Gamma_pos_of_pos (by norm_num)
  unfold varpi
  rw [hI, h2π]
  have hrefl' : g1 * g3 * √2 = 2 * π := by
    rw [hrefl]; field_simp
  rw [← hs2] at hrefl'
  have key : 2 * J * (2 * √2 * √π) * g3 = g1 ^ 2 * g3 := by
    have h4 : 4 * g3 * J = g1 * √π := by linarith [hBG']
    have hL : 2 * J * (2 * √2 * √π) * g3 * √2 = 2 * g1 * √π ^ 2 := by
      calc _ = (4 * g3 * J) * √π * √2 ^ 2 := by ring
        _ = _ := by rw [h4, hq2]; ring
    have hR : g1 ^ 2 * g3 * √2 = 2 * g1 * √π ^ 2 := by
      calc _ = g1 * (g1 * g3 * √2) := by ring
        _ = _ := by rw [hrefl']; ring
    exact mul_right_cancel₀ hq.ne' (hL.trans hR.symm)
  have hJ : 2 * J * (2 * √2 * √π) = g1 ^ 2 := mul_right_cancel₀ hg3.ne' key
  field_simp
  linarith [hJ]
lemma varpi_pos : 0 < varpi := by
  unfold varpi
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)
  positivity
lemma intervalIntegrable_lemInt : IntervalIntegrable lemInt volume 0 1 := by
  by_contra h
  have h0 := intervalIntegral.integral_undef h
  have := varpi_eq_integral
  rw [h0] at this
  linarith [varpi_pos]
def lemF (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, lemInt t
lemma lemF_zero : lemF 0 = 0 := by simp [lemF]
lemma lemF_one : lemF 1 = varpi / 2 := by
  rw [lemF, varpi_eq_integral]; ring
lemma continuousOn_lemF : ContinuousOn lemF (Icc 0 1) := by
  have := intervalIntegral.continuousOn_primitive_interval' intervalIntegrable_lemInt
    (left_mem_uIcc (a := (0 : ℝ)) (b := 1))
  rwa [uIcc_of_le zero_le_one] at this
lemma continuousOn_lemInt : ContinuousOn lemInt (Ioo 0 1) := by
  refine continuousOn_const.div (by fun_prop) (fun t ht => ?_)
  have : t ^ 4 < 1 := pow_lt_one₀ ht.1.le ht.2 (by norm_num)
  exact (Real.sqrt_pos.2 (by linarith)).ne'
lemma hasDerivAt_lemF {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt lemF (lemInt x) x := by
  have hint : IntervalIntegrable lemInt volume 0 x :=
    intervalIntegrable_lemInt.mono_set (by
      rw [uIcc_of_le hx.1.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl hx.2.le)
  exact intervalIntegral.integral_hasDerivAt_right hint
    (continuousOn_lemInt.stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (continuousOn_lemInt.continuousAt (isOpen_Ioo.mem_nhds hx))
end LSG.LemniscateIndep
end
end
-- LSG.Weierstrass.ZetaDef
section
open Module Filter
open scoped Topology
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
variable (L : PeriodPair)
def zetaSummand (l z : ℂ) : ℂ := 1 / (z - l) + 1 / l + z / l ^ 2
lemma zetaSummand_eq (l z : ℂ) (hl : l ≠ 0) (hz : z ≠ l) :
    zetaSummand l z = z ^ 2 / (l ^ 2 * (z - l)) := by
  have : z - l ≠ 0 := sub_ne_zero.mpr hz
  unfold zetaSummand
  field_simp
  ring
lemma zetaSummand_bound (r : ℝ) (hr : 0 < r) (z : ℂ) (hz : ‖z‖ < r) (l : ℂ)
    (h : 2 * r ≤ ‖l‖) : ‖zetaSummand l z‖ ≤ 2 * r ^ 2 * ‖l‖ ^ (-3 : ℝ) := by
  have hl0 : 0 < ‖l‖ := by linarith
  have hl : l ≠ 0 := norm_pos_iff.mp hl0
  have hzl : z ≠ l := by rintro rfl; linarith
  have hzl' : ‖l‖ / 2 ≤ ‖z - l‖ := by
    rw [norm_sub_rev]
    have := norm_sub_norm_le l z
    linarith
  rw [zetaSummand_eq l z hl hzl, Real.rpow_neg hl0.le, norm_div, norm_mul, norm_pow, norm_pow]
  have h3 : ‖l‖ ^ (3 : ℝ) = ‖l‖ ^ 3 := by norm_cast
  rw [h3, div_le_iff₀ (mul_pos (by positivity) (by linarith))]
  have hz2 : ‖z‖ ^ 2 ≤ r ^ 2 := by gcongr
  calc ‖z‖ ^ 2 ≤ r ^ 2 := hz2
    _ = 2 * r ^ 2 * (‖l‖ ^ 3)⁻¹ * (‖l‖ ^ 2 * (‖l‖ / 2)) := by field_simp
    _ ≤ 2 * r ^ 2 * (‖l‖ ^ 3)⁻¹ * (‖l‖ ^ 2 * ‖z - l‖) := by gcongr
def zeta (z : ℂ) : ℂ := ∑' l : L.lattice, zetaSummand l z
lemma hasSumLocallyUniformly_zeta :
    HasSumLocallyUniformly (fun (l : L.lattice) (z : ℂ) ↦ zetaSummand l z) (zeta L) := by
  refine PeriodPair.hasSumLocallyUniformly_aux L (u := fun r l ↦ 2 * r ^ 2 * ‖(l : ℂ)‖ ^ (-3 : ℝ)) _
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, ?_⟩
  rintro _ h s hs l rfl
  exact zetaSummand_bound r hr s hs l h
lemma hasSum_zeta (z : ℂ) : HasSum (fun l : L.lattice ↦ zetaSummand l z) (zeta L z) :=
  (hasSumLocallyUniformly_zeta L).hasSum
lemma summable_zetaSummand (z : ℂ) : Summable (fun l : L.lattice ↦ zetaSummand l z) :=
  (hasSum_zeta L z).summable
lemma isOpen_compl_coe_lattice : IsOpen (L.latticeᶜ : Set ℂ) :=
  L.isClosed_lattice.isOpen_compl
lemma hasDerivAt_zetaSummand (l x : ℂ) (hxl : x - l ≠ 0) :
    HasDerivAt (zetaSummand l) (-(1 / (x - l) ^ 2 - 1 / l ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℂ ↦ y - l) 1 x := (hasDerivAt_id x).sub_const _
  have h2 : HasDerivAt (fun y : ℂ ↦ 1 / (y - l)) (-(1 : ℂ) / (x - l) ^ 2) x := by
    have := h1.inv hxl
    simp only [one_div]
    exact this
  have h3 : HasDerivAt (fun y : ℂ ↦ y / l ^ 2) (1 / l ^ 2) x :=
    (hasDerivAt_id x).div_const _
  have h4 : HasDerivAt (fun y ↦ 1 / (y - l) + 1 / l + y / l ^ 2)
      (-(1 : ℂ) / (x - l) ^ 2 + 0 + 1 / l ^ 2) x :=
    (h2.add (hasDerivAt_const x (1 / l))).add h3
  have : zetaSummand l = fun y ↦ 1 / (y - l) + 1 / l + y / l ^ 2 := rfl
  rw [this]
  convert h4 using 1
  ring
lemma sub_coe_ne_zero {x : ℂ} (hx : x ∉ L.lattice) (l : L.lattice) : x - l ≠ 0 :=
  fun e ↦ hx (by rw [sub_eq_zero.mp e]; exact l.property)
lemma differentiableOn_zetaSummand (l : L.lattice) :
    DifferentiableOn ℂ (zetaSummand l) L.latticeᶜ := fun x hx ↦
  (hasDerivAt_zetaSummand l x (sub_coe_ne_zero L hx l)).differentiableAt.differentiableWithinAt
lemma deriv_zetaSummand (l : L.lattice) (x : ℂ) (hx : x ∉ L.lattice) :
    deriv (zetaSummand l) x = -(1 / (x - l) ^ 2 - 1 / (l : ℂ) ^ 2) :=
  (hasDerivAt_zetaSummand l x (sub_coe_ne_zero L hx l)).deriv
lemma differentiableOn_zeta : DifferentiableOn ℂ (zeta L) L.latticeᶜ := by
  refine (hasSumLocallyUniformly_zeta L).hasSumLocallyUniformlyOn.differentiableOn
    (.of_forall fun s ↦ .fun_sum fun i _ ↦ differentiableOn_zetaSummand L i)
    (isOpen_compl_coe_lattice L)
lemma hasSumLocallyUniformly_neg_weierstrassP :
    HasSumLocallyUniformly (fun (l : L.lattice) (z : ℂ) ↦ -(1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2))
      (fun z ↦ -℘[L] z) := by
  have := PeriodPair.hasSumLocallyUniformly_aux L
    (fun (l : L.lattice) (z : ℂ) ↦ -(1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2))
    (u := fun r l ↦ 10 * r * ‖(l : ℂ)‖ ^ (-3 : ℝ))
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, by
      rintro _ h s hs l rfl
      rw [norm_neg]
      exact PeriodPair.weierstrassP_bound r hr s hs l h⟩
  convert this using 2 with z
  rw [tsum_neg, PeriodPair.weierstrassP]
lemma eqOn_deriv_zeta : Set.EqOn (deriv (zeta L)) (fun z ↦ -℘[L] z) L.latticeᶜ := by
  refine ((hasSumLocallyUniformly_zeta L).tendstoLocallyUniformlyOn.deriv
    (.of_forall fun s ↦ ?_) (isOpen_compl_coe_lattice L)).unique ?_
  · exact .fun_sum fun i _ ↦ differentiableOn_zetaSummand L i
  · have := (hasSumLocallyUniformly_neg_weierstrassP L).tendstoLocallyUniformlyOn
      (s := L.latticeᶜ)
    refine this.congr ?_
    intro s x hx
    simp only [Function.comp_apply]
    rw [deriv_fun_sum (fun i _ ↦ (differentiableOn_zetaSummand L i x hx).differentiableAt
      ((isOpen_compl_coe_lattice L).mem_nhds hx))]
    exact Finset.sum_congr rfl fun i _ ↦ (deriv_zetaSummand L i x hx).symm
lemma hasDerivAt_zeta {z : ℂ} (hz : z ∉ L.lattice) : HasDerivAt (zeta L) (-℘[L] z) z := by
  have hd : DifferentiableAt ℂ (zeta L) z :=
    (differentiableOn_zeta L z hz).differentiableAt ((isOpen_compl_coe_lattice L).mem_nhds hz)
  have := hd.hasDerivAt
  rwa [eqOn_deriv_zeta L hz] at this
lemma zetaSummand_neg (l z : ℂ) : zetaSummand (-l) (-z) = -zetaSummand l z := by
  unfold zetaSummand
  have h1 : -z - -l = -(z - l) := by ring
  rw [h1]
  simp only [one_div, inv_neg, neg_sq, neg_div]
  ring
lemma zeta_neg (z : ℂ) : zeta L (-z) = -zeta L z := by
  calc zeta L (-z) = ∑' l : L.lattice, zetaSummand ((Equiv.neg L.lattice l : L.lattice) : ℂ) (-z) :=
        ((Equiv.neg L.lattice).tsum_eq (fun l : L.lattice ↦ zetaSummand (l : ℂ) (-z))).symm
    _ = ∑' l : L.lattice, -zetaSummand (l : ℂ) z := by
        congr 1 with l
        simp only [Equiv.neg_apply, NegMemClass.coe_neg, zetaSummand_neg]
    _ = -zeta L z := tsum_neg
end LSG.Weierstrass
end
end
-- LSG.Weierstrass.SigmaDef
section
open Module Filter Complex
open scoped Topology
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
def weierstrassFactor (u : ℂ) : ℂ := (1 - u) * exp (u + u ^ 2 / 2)
@[simp] lemma weierstrassFactor_zero : weierstrassFactor 0 = 1 := by
  simp [weierstrassFactor]
@[simp] lemma weierstrassFactor_one : weierstrassFactor 1 = 0 := by
  simp [weierstrassFactor]
lemma weierstrassFactor_eq_zero_iff {u : ℂ} : weierstrassFactor u = 0 ↔ u = 1 := by
  rw [weierstrassFactor, mul_eq_zero, sub_eq_zero, or_iff_left (exp_ne_zero _), eq_comm]
lemma differentiable_weierstrassFactor : Differentiable ℂ weierstrassFactor := by
  unfold weierstrassFactor; fun_prop
lemma hasDerivAt_weierstrassFactor (u : ℂ) :
    HasDerivAt weierstrassFactor (-u ^ 2 * exp (u + u ^ 2 / 2)) u := by
  have h1 : HasDerivAt (fun v : ℂ ↦ v + v ^ 2 / 2) (1 + u) u :=
    ((hasDerivAt_id' u).add ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun v : ℂ ↦ (1 - v) * exp (v + v ^ 2 / 2))
      ((0 - 1) * exp (u + u ^ 2 / 2) + (1 - u) * (exp (u + u ^ 2 / 2) * (1 + u))) u :=
    ((hasDerivAt_const u (1 : ℂ)).sub (hasDerivAt_id' u)).mul h1.cexp
  exact h2.congr_deriv (by ring)
lemma logTaylor_three (z : ℂ) : logTaylor 3 z = z - z ^ 2 / 2 := by
  simp [logTaylor, Finset.sum_range_succ]
  ring
lemma norm_weierstrassFactor_sub_one_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖weierstrassFactor u - 1‖ ≤ 2 * ‖u‖ ^ 3 := by
  have hu1 : ‖-u‖ < 1 := by rw [norm_neg]; linarith
  have hne : (1 : ℂ) - u ≠ 0 := by
    intro h
    have : u = 1 := by linear_combination -h
    rw [this] at hu; norm_num at hu
  set w := log (1 + -u) - logTaylor (2 + 1) (-u) with hw
  have hwb := norm_log_sub_logTaylor_le 2 hu1
  rw [← hw, norm_neg] at hwb
  have hw' : w = log (1 - u) + (u + u ^ 2 / 2) := by
    rw [hw, show (2 + 1 : ℕ) = 3 from rfl, logTaylor_three, ← sub_eq_add_neg]; ring
  have hinv : (1 - ‖u‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hwle : ‖w‖ ≤ ‖u‖ ^ 3 := by
    calc ‖w‖ ≤ ‖u‖ ^ (2 + 1) * (1 - ‖u‖)⁻¹ / (2 + 1) := by exact_mod_cast hwb
      _ ≤ ‖u‖ ^ 3 * 2 / 3 := by
          norm_num
          gcongr
      _ ≤ ‖u‖ ^ 3 := by nlinarith [pow_nonneg (norm_nonneg u) 3]
  have hu3 : ‖u‖ ^ 3 ≤ 1 := by
    calc ‖u‖ ^ 3 ≤ (1 / 2) ^ 3 := by gcongr
      _ ≤ 1 := by norm_num
  have hexp : weierstrassFactor u = exp w := by
    rw [hw', exp_add, exp_log hne, weierstrassFactor]
  rw [hexp]
  calc ‖exp w - 1‖ ≤ 2 * ‖w‖ := norm_exp_sub_one_le (hwle.trans hu3)
    _ ≤ 2 * ‖u‖ ^ 3 := by gcongr
variable (L : PeriodPair)
lemma eventually_le_norm (R : ℝ) : ∀ᶠ l : L.lattice in cofinite, R ≤ ‖(l : ℂ)‖ := by
  rw [Filter.eventually_cofinite]
  refine (isCompact_iff_finite.mp (isCompact_closedBall (0 : L.lattice) R)).subset ?_
  intro l hl
  simp only [Set.mem_ofPred_eq, not_le] at hl
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact hl.le
lemma summable_norm_rpow_neg_three :
    Summable (fun l : L.lattice ↦ ‖(l : ℂ)‖ ^ (-3 : ℝ)) :=
  ZLattice.summable_norm_rpow _ _ (by simp; norm_num)
lemma norm_weierstrassFactor_div_sub_one_le {r : ℝ} (hr : 0 < r) {z l : ℂ} (hz : ‖z‖ ≤ r)
    (hl : 2 * r ≤ ‖l‖) : ‖weierstrassFactor (z / l) - 1‖ ≤ 2 * r ^ 3 * ‖l‖ ^ (-3 : ℝ) := by
  have hl0 : 0 < ‖l‖ := by linarith
  have hzl : ‖z / l‖ ≤ r / ‖l‖ := by rw [norm_div]; gcongr
  have hrl : r / ‖l‖ ≤ 1 / 2 := by rw [div_le_iff₀ hl0]; linarith
  refine (norm_weierstrassFactor_sub_one_le (hzl.trans hrl)).trans ?_
  rw [Real.rpow_neg hl0.le, show ‖l‖ ^ (3 : ℝ) = ‖l‖ ^ 3 by norm_cast]
  calc 2 * ‖z / l‖ ^ 3 ≤ 2 * (r / ‖l‖) ^ 3 := by gcongr
    _ = 2 * r ^ 3 * (‖l‖ ^ 3)⁻¹ := by field_simp
lemma summable_norm_weierstrassFactor_div_sub_one (z : ℂ) :
    Summable (fun l : L.lattice ↦ ‖weierstrassFactor (z / l) - 1‖) := by
  set r := ‖z‖ + 1
  have hr : 0 < r := by positivity
  refine ((summable_norm_rpow_neg_three L).mul_left (2 * r ^ 3)).of_norm_bounded_eventually ?_
  filter_upwards [eventually_le_norm L (2 * r)] with l hl
  rw [norm_norm]
  exact norm_weierstrassFactor_div_sub_one_le hr (by simp [r]) hl
def sigmaProd (z : ℂ) : ℂ := ∏' l : L.lattice, weierstrassFactor (z / l)
def sigma (z : ℂ) : ℂ := z * sigmaProd L z
lemma hasProdLocallyUniformlyOn_sigmaProd :
    HasProdLocallyUniformlyOn (fun (l : L.lattice) (z : ℂ) ↦ weierstrassFactor (z / l))
      (sigmaProd L) Set.univ := by
  have key : HasProdLocallyUniformlyOn
      (fun (l : L.lattice) (z : ℂ) ↦ 1 + (weierstrassFactor (z / l) - 1))
      (fun z ↦ ∏' l : L.lattice, (1 + (weierstrassFactor (z / l) - 1))) Set.univ := by
    refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK ↦ ?_
    obtain ⟨r₀, hr₀⟩ := hK.isBounded.subset_closedBall 0
    set r := max r₀ 1
    have hr : 0 < r := lt_of_lt_of_le one_pos (le_max_right _ _)
    refine Summable.hasProdUniformlyOn_one_add hK
      ((summable_norm_rpow_neg_three L).mul_left (2 * r ^ 3)) ?_ fun l ↦ ?_
    · filter_upwards [eventually_le_norm L (2 * r)] with l hl x hx
      refine norm_weierstrassFactor_div_sub_one_le hr ?_ hl
      have := hr₀ hx
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    · exact ((differentiable_weierstrassFactor.comp (differentiable_id.div_const _)).sub_const
        _).continuous.continuousOn
  rw [show sigmaProd L = fun z ↦ ∏' l : L.lattice, weierstrassFactor (z / l) from rfl]
  simpa only [add_sub_cancel] using key
lemma differentiable_sigmaProd : Differentiable ℂ (sigmaProd L) := by
  have := (hasProdLocallyUniformlyOn_sigmaProd L).differentiableOn
    (.of_forall fun s ↦ ?_) isOpen_univ
  · exact fun x ↦ (this x (Set.mem_univ x)).differentiableAt (isOpen_univ.mem_nhds trivial)
  · simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (fun i _ ↦
      (differentiable_weierstrassFactor.comp (differentiable_id.div_const _)).differentiableOn)
lemma differentiable_sigma : Differentiable ℂ (sigma L) :=
  differentiable_id.mul (differentiable_sigmaProd L)
lemma weierstrassFactor_div_ne_zero {z : ℂ} (hz : z ∉ L.lattice) (l : L.lattice) :
    weierstrassFactor (z / l) ≠ 0 := by
  rw [Ne, weierstrassFactor_eq_zero_iff]
  intro h
  have hl : (l : ℂ) ≠ 0 := by rintro h'; rw [h', div_zero] at h; exact zero_ne_one h
  rw [div_eq_one_iff_eq hl] at h
  exact hz (h ▸ l.property)
lemma sigmaProd_ne_zero {z : ℂ} (hz : z ∉ L.lattice) : sigmaProd L z ≠ 0 := by
  have := tprod_one_add_ne_zero_of_summable
    (f := fun l : L.lattice ↦ weierstrassFactor (z / l) - 1)
    (fun l ↦ by simpa using weierstrassFactor_div_ne_zero L hz l)
    (summable_norm_weierstrassFactor_div_sub_one L z)
  simpa only [add_sub_cancel, sigmaProd] using this
lemma sigmaProd_coe (l : L.lattice) (hl : (l : ℂ) ≠ 0) : sigmaProd L l = 0 :=
  tprod_of_exists_eq_zero ⟨l, by simp [div_self hl]⟩
@[simp] lemma sigmaProd_zero : sigmaProd L 0 = 1 := by
  simp [sigmaProd]
lemma sigma_eq_zero_iff {z : ℂ} : sigma L z = 0 ↔ z ∈ L.lattice := by
  constructor
  · intro h
    by_contra hz
    have hz0 : z ≠ 0 := fun h0 ↦ hz (h0 ▸ L.lattice.zero_mem)
    exact mul_ne_zero hz0 (sigmaProd_ne_zero L hz) h
  · intro hz
    by_cases hz0 : z = 0
    · simp [sigma, hz0]
    · simp [sigma, sigmaProd_coe L ⟨z, hz⟩ hz0]
lemma sigma_ne_zero {z : ℂ} (hz : z ∉ L.lattice) : sigma L z ≠ 0 :=
  fun h ↦ hz ((sigma_eq_zero_iff L).mp h)
@[simp] lemma sigma_zero : sigma L 0 = 0 := by simp [sigma]
lemma sigma_coe (l : L.lattice) : sigma L l = 0 := (sigma_eq_zero_iff L).mpr l.property
lemma sigmaProd_neg (z : ℂ) : sigmaProd L (-z) = sigmaProd L z := by
  unfold sigmaProd
  rw [← (Equiv.neg L.lattice).tprod_eq (fun l : L.lattice ↦ weierstrassFactor (z / (l : ℂ)))]
  apply tprod_congr
  intro l
  simp only [Equiv.neg_apply, Submodule.coe_neg, div_neg, neg_div]
lemma sigma_neg (z : ℂ) : sigma L (-z) = -sigma L z := by
  simp [sigma, sigmaProd_neg]
lemma hasDerivAt_sigma_zero : HasDerivAt (sigma L) 1 0 := by
  have := (hasDerivAt_id' (0 : ℂ)).mul (differentiable_sigmaProd L 0).hasDerivAt
  simp only [one_mul, zero_mul, add_zero, sigmaProd_zero] at this
  exact this
lemma deriv_sigma_zero : deriv (sigma L) 0 = 1 := (hasDerivAt_sigma_zero L).deriv
lemma hasDerivAt_weierstrassFactor_div (l x : ℂ) :
    HasDerivAt (fun z ↦ weierstrassFactor (z / l))
      (-(x / l) ^ 2 * exp (x / l + (x / l) ^ 2 / 2) * (1 / l)) x := by
  have h := (hasDerivAt_weierstrassFactor (x / l)).comp x ((hasDerivAt_id' x).div_const l)
  exact h
lemma logDeriv_weierstrassFactor_div (l x : ℂ) (hx : x ≠ l) :
    logDeriv (fun z ↦ weierstrassFactor (z / l)) x = if l = 0 then 0 else zetaSummand l x := by
  rw [logDeriv_apply, (hasDerivAt_weierstrassFactor_div l x).deriv]
  split_ifs with hl
  · simp [hl]
  · rw [zetaSummand_eq l x hl hx, weierstrassFactor]
    have h1 : (1 : ℂ) - x / l ≠ 0 := by
      rw [sub_ne_zero, ne_eq, eq_div_iff hl, one_mul]; exact fun h ↦ hx h.symm
    have h2 : x - l ≠ 0 := sub_ne_zero.mpr hx
    have h3 : (1 : ℂ) - x / l = -(x - l) / l := by field_simp; ring
    rw [h3]
    field_simp
lemma summable_logDeriv_weierstrassFactor_div {x : ℂ} (hx : x ∉ L.lattice) :
    Summable fun l : L.lattice ↦ logDeriv (fun z ↦ weierstrassFactor (z / l)) x := by
  have hxl : ∀ l : L.lattice, x ≠ l := fun l h ↦ hx (h ▸ l.property)
  simp_rw [logDeriv_weierstrassFactor_div _ _ (hxl _)]
  refine (summable_zetaSummand L x).congr_cofinite ?_
  filter_upwards [eventually_le_norm L 1] with l hl
  have : (l : ℂ) ≠ 0 := by rintro h; rw [h, norm_zero] at hl; norm_num at hl
  simp [this]
lemma tsum_logDeriv_weierstrassFactor_div {x : ℂ} (hx : x ∉ L.lattice) :
    ∑' l : L.lattice, logDeriv (fun z ↦ weierstrassFactor (z / l)) x = zeta L x - 1 / x := by
  have hxl : ∀ l : L.lattice, x ≠ l := fun l h ↦ hx (h ▸ l.property)
  simp_rw [logDeriv_weierstrassFactor_div _ _ (hxl _)]
  have hs := summable_zetaSummand L x
  have e : ∀ l : L.lattice, (if (l : ℂ) = 0 then 0 else zetaSummand l x) =
      zetaSummand l x - if l = 0 then 1 / x else 0 := by
    intro l
    by_cases hl : l = 0
    · simp [hl, zetaSummand]
    · have : (l : ℂ) ≠ 0 := fun h ↦ hl (Subtype.ext h)
      simp [hl, this]
  simp_rw [e]
  rw [hs.tsum_sub (summable_of_hasFiniteSupport ((Set.finite_singleton 0).subset (by
    intro l hl; by_contra h; simp_all))), tsum_ite_eq]
  rfl
lemma logDeriv_sigmaProd {x : ℂ} (hx : x ∉ L.lattice) :
    logDeriv (sigmaProd L) x = zeta L x - 1 / x := by
  have h := logDeriv_tprod_eq_tsum (isOpen_compl_coe_lattice L) hx
    (f := fun (l : L.lattice) (z : ℂ) ↦ weierstrassFactor (z / l))
    (weierstrassFactor_div_ne_zero L hx)
    (fun l ↦
      (differentiable_weierstrassFactor.comp (differentiable_id.div_const _)).differentiableOn)
    (summable_logDeriv_weierstrassFactor_div L hx)
    ((hasProdLocallyUniformlyOn_sigmaProd L).multipliableLocallyUniformlyOn.mono
      (Set.subset_univ _))
    (sigmaProd_ne_zero L hx)
  rw [← tsum_logDeriv_weierstrassFactor_div L hx, ← h]
  rfl
lemma logDeriv_sigma {x : ℂ} (hx : x ∉ L.lattice) : logDeriv (sigma L) x = zeta L x := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ L.lattice.zero_mem)
  have := logDeriv_mul (f := id) (g := sigmaProd L) x hx0 (sigmaProd_ne_zero L hx)
    differentiableAt_id (differentiable_sigmaProd L x)
  rw [show sigma L = (fun z => id z * sigmaProd L z) from rfl, this, logDeriv_id, logDeriv_sigmaProd L hx]
  ring
lemma deriv_sigma {x : ℂ} (hx : x ∉ L.lattice) : deriv (sigma L) x = zeta L x * sigma L x := by
  have := logDeriv_sigma L hx
  rw [logDeriv_apply, div_eq_iff (sigma_ne_zero L hx)] at this
  exact this
end LSG.Weierstrass
end
end
-- LSG.Weierstrass.SigmaQuasiPeriod
section
open Module Filter Complex
open scoped Topology
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
variable (L : PeriodPair)
lemma countable_lattice : (L.lattice : Set ℂ).Countable := by
  have : Countable L.lattice := L.latticeEquivProd.injective.countable
  exact Set.countable_coe_iff.mp this
lemma isConnected_compl_lattice : IsConnected (L.lattice : Set ℂ)ᶜ :=
  Set.Countable.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
    (countable_lattice L)
lemma add_notMem_lattice {z ω : ℂ} (hz : z ∉ L.lattice) (hω : ω ∈ L.lattice) :
    z + ω ∉ L.lattice := fun h ↦ hz ((Submodule.add_mem_iff_left _ hω).mp h)
lemma zero_mem_lattice : (0 : ℂ) ∈ L.lattice := L.lattice.zero_mem
lemma ne_zero_of_notMem_lattice {z : ℂ} (hz : z ∉ L.lattice) : z ≠ 0 :=
  fun h ↦ hz (h ▸ zero_mem_lattice L)
lemma eq_of_hasDerivAt_zero {g : ℂ → ℂ} (hg : ∀ z ∉ L.lattice, HasDerivAt g 0 z) {z w : ℂ}
    (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) : g z = g w :=
  (isOpen_compl_coe_lattice L).is_const_of_deriv_eq_zero
    (isConnected_compl_lattice L).isPreconnected
    (fun x hx ↦ (hg x hx).differentiableAt.differentiableWithinAt) (fun x hx ↦ (hg x hx).deriv)
    hz hw
def eta (ω : ℂ) : ℂ := zeta L (L.ω₁ / 2 + ω) - zeta L (L.ω₁ / 2)
lemma hasDerivAt_zeta_add_sub {ω : ℂ} (hω : ω ∈ L.lattice) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (fun z ↦ zeta L (z + ω) - zeta L z) 0 z := by
  have h1 := (hasDerivAt_zeta L (add_notMem_lattice L hz hω)).comp_add_const z ω
  have h2 : HasDerivAt (fun z ↦ zeta L (z + ω) - zeta L z) (-℘[L] (z + ω) - -℘[L] z) z :=
    h1.sub (hasDerivAt_zeta L hz)
  have hp : ℘[L] (z + ω) = ℘[L] z := L.weierstrassP_add_coe z ⟨ω, hω⟩
  rwa [hp, sub_self] at h2
lemma zeta_add_eta {ω : ℂ} (hω : ω ∈ L.lattice) {z : ℂ} (hz : z ∉ L.lattice) :
    zeta L (z + ω) = zeta L z + eta L ω := by
  have : zeta L (z + ω) - zeta L z = zeta L (L.ω₁ / 2 + ω) - zeta L (L.ω₁ / 2) :=
    eq_of_hasDerivAt_zero L (g := fun z ↦ zeta L (z + ω) - zeta L z)
      (fun x hx ↦ hasDerivAt_zeta_add_sub L hω hx) hz L.ω₁_div_two_notMem_lattice
  rw [eta]
  linear_combination this
@[simp] lemma eta_zero : eta L 0 = 0 := by simp [eta]
lemma eta_add {ω ω' : ℂ} (hω : ω ∈ L.lattice) (hω' : ω' ∈ L.lattice) :
    eta L (ω + ω') = eta L ω + eta L ω' := by
  have h0 := L.ω₁_div_two_notMem_lattice
  have h1 := zeta_add_eta L (add_mem hω hω') h0
  have h2 := zeta_add_eta L hω' (add_notMem_lattice L h0 hω)
  have h3 := zeta_add_eta L hω h0
  rw [← add_assoc, h2, h3] at h1
  linear_combination -h1
lemma eta_neg {ω : ℂ} (hω : ω ∈ L.lattice) : eta L (-ω) = -eta L ω := by
  have := eta_add L hω (neg_mem hω)
  rw [add_neg_cancel, eta_zero] at this
  linear_combination -this
lemma eta_sub {ω ω' : ℂ} (hω : ω ∈ L.lattice) (hω' : ω' ∈ L.lattice) :
    eta L (ω - ω') = eta L ω - eta L ω' := by
  rw [sub_eq_add_neg, eta_add L hω (neg_mem hω'), eta_neg L hω', sub_eq_add_neg]
lemma eta_zsmul {ω : ℂ} (hω : ω ∈ L.lattice) (n : ℤ) : eta L (n * ω) = n * eta L ω := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hn : (n : ℂ) * ω ∈ L.lattice := by
      simpa [zsmul_eq_mul] using L.lattice.smul_mem (n : ℤ) hω
    push_cast at ih ⊢
    rw [add_mul, one_mul, eta_add L hn hω, ih]; ring
  | pred n ih =>
    have hn : (-(n : ℂ)) * ω ∈ L.lattice := by
      simpa [zsmul_eq_mul] using L.lattice.smul_mem (-(n : ℤ)) hω
    push_cast at ih ⊢
    rw [sub_mul, one_mul, eta_sub L hn hω, ih]; ring
lemma eta_eq_two_mul_zeta_half {ω : ℂ} (hω : ω ∈ L.lattice) (hω2 : ω / 2 ∉ L.lattice) :
    eta L ω = 2 * zeta L (ω / 2) := by
  have hm : -(ω / 2) ∉ L.lattice := fun h ↦ hω2 (by simpa using neg_mem h)
  have := zeta_add_eta L hω hm
  rw [show -(ω / 2) + ω = ω / 2 by ring, zeta_neg] at this
  linear_combination -this
lemma hasDerivAt_sigma (z : ℂ) : HasDerivAt (sigma L) (deriv (sigma L) z) z :=
  (differentiable_sigma L z).hasDerivAt
lemma exists_sigma_add {ω : ℂ} (hω : ω ∈ L.lattice) :
    ∃ c : ℂ, ∀ z, sigma L (z + ω) = c * exp (eta L ω * z) * sigma L z := by
  let G : ℂ → ℂ := fun z ↦ sigma L (z + ω) * exp (-(eta L ω * z)) / sigma L z
  have hG : ∀ z ∉ L.lattice, HasDerivAt G 0 z := by
    intro z hz
    have hz' := add_notMem_lattice L hz hω
    have h1 := (hasDerivAt_sigma L (z + ω)).comp_add_const z ω
    have h2 : HasDerivAt (fun z ↦ exp (-(eta L ω * z))) (exp (-(eta L ω * z)) * -(eta L ω * 1))
        z := ((hasDerivAt_id' z).const_mul (eta L ω)).neg.cexp
    have h3 := (h1.mul h2).div (hasDerivAt_sigma L z) (sigma_ne_zero L hz)
    refine h3.congr_deriv ?_
    rw [deriv_sigma L hz', deriv_sigma L hz, zeta_add_eta L hω hz]
    simp only [Pi.mul_apply]
    ring
  refine ⟨G (L.ω₁ / 2), fun z ↦ ?_⟩
  by_cases hz : z ∈ L.lattice
  · rw [sigma_coe L ⟨z, hz⟩, sigma_coe L ⟨z + ω, add_mem hz hω⟩, mul_zero]
  · have := eq_of_hasDerivAt_zero L hG hz L.ω₁_div_two_notMem_lattice
    have h1 := sigma_ne_zero L hz
    have h2 : exp (-(eta L ω * z)) * exp (eta L ω * z) = 1 := by rw [← exp_add]; simp
    have h3 : sigma L (z + ω) * exp (-(eta L ω * z)) = G (L.ω₁ / 2) * sigma L z := by
      rw [← this]; simp only [G]; rw [div_mul_cancel₀ _ h1]
    calc sigma L (z + ω) = sigma L (z + ω) * (exp (-(eta L ω * z)) * exp (eta L ω * z)) := by
          rw [h2, mul_one]
      _ = (sigma L (z + ω) * exp (-(eta L ω * z))) * exp (eta L ω * z) := by ring
      _ = _ := by rw [h3]; ring
lemma sigma_add_of_half_notMem {ω : ℂ} (hω : ω ∈ L.lattice) (hω2 : ω / 2 ∉ L.lattice) (z : ℂ) :
    sigma L (z + ω) = -exp (eta L ω * (z + ω / 2)) * sigma L z := by
  obtain ⟨c, hc⟩ := exists_sigma_add L hω
  set e := eta L ω
  have hs := sigma_ne_zero L hω2
  have h := hc (-(ω / 2))
  rw [show -(ω / 2) + ω = ω / 2 by ring, sigma_neg] at h
  have he : exp (e * -(ω / 2)) * exp (e * (ω / 2)) = 1 := by rw [← exp_add]; ring_nf; simp
  have hce : c * exp (e * -(ω / 2)) = -1 := by
    have : sigma L (ω / 2) * (c * exp (e * -(ω / 2)) + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hs
    · linear_combination h'
  have hc' : c = -exp (e * (ω / 2)) := by linear_combination exp (e * (ω / 2)) * hce - c * he
  rw [hc z, hc', mul_add, exp_add]
  ring
lemma sigma_add_ω₁ (z : ℂ) :
    sigma L (z + L.ω₁) = -exp (eta L L.ω₁ * (z + L.ω₁ / 2)) * sigma L z :=
  sigma_add_of_half_notMem L L.ω₁_mem_lattice L.ω₁_div_two_notMem_lattice z
lemma sigma_add_ω₂ (z : ℂ) :
    sigma L (z + L.ω₂) = -exp (eta L L.ω₂ * (z + L.ω₂ / 2)) * sigma L z :=
  sigma_add_of_half_notMem L L.ω₂_mem_lattice L.ω₂_div_two_notMem_lattice z
lemma sigma_sub_of_half_notMem {ω : ℂ} (hω : ω ∈ L.lattice) (hω2 : ω / 2 ∉ L.lattice) (z : ℂ) :
    sigma L (z - ω) = -exp (-(eta L ω * (z - ω / 2))) * sigma L z := by
  have h := sigma_add_of_half_notMem L hω hω2 (z - ω)
  rw [sub_add_cancel, show z - ω + ω / 2 = z - ω / 2 by ring] at h
  have : exp (-(eta L ω * (z - ω / 2))) * exp (eta L ω * (z - ω / 2)) = 1 := by
    rw [← exp_add]; simp
  linear_combination exp (-(eta L ω * (z - ω / 2))) * h - sigma L (z - ω) * this
end LSG.Weierstrass
end
end
-- LSG.Weierstrass.ZetaQuasiPeriod
section
open Module Filter Complex
open scoped Topology
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
variable (L : PeriodPair)
def zetaExcept (l₀ : L.lattice) (z : ℂ) : ℂ :=
  ∑' l : L.lattice, if l = l₀ then 0 else zetaSummand l z
lemma hasSumLocallyUniformly_zetaExcept (l₀ : L.lattice) :
    HasSumLocallyUniformly (fun (l : L.lattice) (z : ℂ) ↦ if l = l₀ then 0 else zetaSummand l z)
      (zetaExcept L l₀) := by
  refine PeriodPair.hasSumLocallyUniformly_aux L (u := fun r l ↦ 2 * r ^ 2 * ‖(l : ℂ)‖ ^ (-3 : ℝ))
    _ (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, ?_⟩
  rintro _ h s hs l rfl
  split_ifs
  · rw [norm_zero]; positivity
  · exact zetaSummand_bound r hr s hs l h
lemma zeta_eq_zetaExcept_add (l₀ : L.lattice) (z : ℂ) :
    zeta L z = zetaExcept L l₀ z + zetaSummand l₀ z := by
  have h := ((hasSumLocallyUniformly_zetaExcept L l₀).hasSum (x := z)).add
    (hasSum_ite_eq l₀ (zetaSummand l₀ z))
  refine (hasSum_zeta L z).unique ?_
  convert h using 1
  funext l
  by_cases hl : l = l₀
  · simp [hl]
  · simp [hl]
lemma continuousAt_zetaExcept (l₀ : L.lattice) : ContinuousAt (zetaExcept L l₀) l₀ := by
  have hU : IsOpen (L.lattice \ {(l₀ : ℂ)} : Set ℂ)ᶜ := L.isOpen_compl_lattice_sdiff
  have hd : DifferentiableOn ℂ (zetaExcept L l₀) (L.lattice \ {(l₀ : ℂ)} : Set ℂ)ᶜ := by
    refine (hasSumLocallyUniformly_zetaExcept L l₀).tendstoLocallyUniformlyOn.differentiableOn
      (.of_forall fun s ↦ .fun_sum fun l _ ↦ ?_) hU
    intro x hx
    split_ifs with hl
    · exact differentiableWithinAt_const _
    · have hxl : x - l ≠ 0 := by
        intro e
        have hxe : x = l := sub_eq_zero.mp e
        apply hx
        refine ⟨hxe ▸ l.property, ?_⟩
        rw [Set.mem_singleton_iff, hxe]
        exact fun h' ↦ hl (Subtype.ext h')
      exact (hasDerivAt_zetaSummand l x hxl).differentiableAt.differentiableWithinAt
  exact ((hd _ (by simp)).differentiableAt (hU.mem_nhds (by simp))).continuousAt
theorem zeta_add {ω : ℂ} (hω : ω ∈ L.lattice) (z : ℂ) :
    zeta L (z + ω) = zeta L z + eta L ω := by
  by_cases hz : z ∉ L.lattice
  · exact zeta_add_eta L hω hz
  replace hz := not_not.mp hz
  set l₀ : L.lattice := ⟨z, hz⟩
  set l₁ : L.lattice := ⟨z + ω, add_mem hz hω⟩
  let G : ℂ → ℂ := fun w ↦ zetaExcept L l₁ (w + ω) - zetaExcept L l₀ w +
    (1 / (z + ω) + (w + ω) / (z + ω) ^ 2 - 1 / z - w / z ^ 2) - eta L ω
  have hG : ∀ w, zeta L (w + ω) - zeta L w - eta L ω = G w := by
    intro w
    rw [zeta_eq_zetaExcept_add L l₁ (w + ω), zeta_eq_zetaExcept_add L l₀ w]
    simp only [G, zetaSummand, l₀, l₁]
    rw [show w + ω - (z + ω) = w - z by ring]
    ring
  have hc : ContinuousAt G z := by
    have h1 : ContinuousAt (fun w ↦ zetaExcept L l₁ (w + ω)) z :=
      (continuousAt_zetaExcept L l₁).comp (f := fun w ↦ w + ω) (continuousAt_id.add_const ω)
    have h2 : ContinuousAt (zetaExcept L l₀) z := continuousAt_zetaExcept L l₀
    exact ((h1.sub h2).add (by fun_prop)).sub continuousAt_const
  have hev : G =ᶠ[𝓝[≠] z] fun _ ↦ 0 := by
    have := L.compl_lattice_sdiff_singleton_mem_nhds z
    filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with w hw hwz
    have hw' : w ∉ L.lattice := fun h ↦ hw ⟨h, hwz⟩
    rw [← hG, zeta_add_eta L hω hw']
    ring
  have hlim : Tendsto G (𝓝[≠] z) (𝓝 (G z)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : G z = 0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
  have := hG z
  rw [h0] at this
  linear_combination this
end LSG.Weierstrass
end
end
-- LSG.Weierstrass.RectInv
section
open Complex MeasureTheory intervalIntegral Set
open scoped Real ComplexConjugate Interval
noncomputable section
namespace LSG.Weierstrass
def rectIntegral (F : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, F (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, F (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, F (w.re + y * I)) - I • (∫ y : ℝ in z.im..w.im, F (z.re + y * I))
lemma rectIntegral_eq_zero {F : ℂ → ℂ} {z w : ℂ}
    (H : DifferentiableOn ℂ F ([[z.re, w.re]] ×ℂ [[z.im, w.im]])) : rectIntegral F z w = 0 :=
  Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w H
lemma intervalIntegrable_comp {F : ℂ → ℂ} {s t : ℝ} {g : ℝ → ℂ} (hg : Continuous g)
    (hF : ∀ x ∈ [[s, t]], ContinuousAt F (g x)) :
    IntervalIntegrable (fun x => F (g x)) volume s t :=
  ContinuousOn.intervalIntegrable fun x hx => ((hF x hx).comp hg.continuousAt).continuousWithinAt
lemma rectIntegral_add {F₁ F₂ : ℂ → ℂ} {z w : ℂ}
    (h₁ : ∀ p ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]],
      (p.re = z.re ∨ p.re = w.re ∨ p.im = z.im ∨ p.im = w.im) → ContinuousAt F₁ p)
    (h₂ : ∀ p ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]],
      (p.re = z.re ∨ p.re = w.re ∨ p.im = z.im ∨ p.im = w.im) → ContinuousAt F₂ p) :
    rectIntegral (fun p => F₁ p + F₂ p) z w = rectIntegral F₁ z w + rectIntegral F₂ z w := by
  have hz : z.im ∈ [[z.im, w.im]] := left_mem_uIcc
  have hw : w.im ∈ [[z.im, w.im]] := right_mem_uIcc
  have hz' : z.re ∈ [[z.re, w.re]] := left_mem_uIcc
  have hw' : w.re ∈ [[z.re, w.re]] := right_mem_uIcc
  have hor : ∀ (F : ℂ → ℂ), (∀ p ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]],
      (p.re = z.re ∨ p.re = w.re ∨ p.im = z.im ∨ p.im = w.im) → ContinuousAt F p) →
      ∀ c ∈ ({z.im, w.im} : Set ℝ),
      IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume z.re w.re := by
    intro F hF c hc
    refine intervalIntegrable_comp (g := fun x : ℝ => (x : ℂ) + c * I) (by fun_prop) ?_
    intro x hx
    rcases hc with rfl | rfl
    · exact hF _ (by simp [mem_reProdIm, hx, hz]) (by simp)
    · exact hF _ (by simp [mem_reProdIm, hx, hw]) (by simp)
  have ver : ∀ (F : ℂ → ℂ), (∀ p ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]],
      (p.re = z.re ∨ p.re = w.re ∨ p.im = z.im ∨ p.im = w.im) → ContinuousAt F p) →
      ∀ c ∈ ({z.re, w.re} : Set ℝ),
      IntervalIntegrable (fun y : ℝ => F (c + y * I)) volume z.im w.im := by
    intro F hF c hc
    refine intervalIntegrable_comp (g := fun y : ℝ => (c : ℂ) + y * I) (by fun_prop) ?_
    intro y hy
    rcases hc with rfl | rfl
    · exact hF _ (by simp [mem_reProdIm, hy, hz']) (by simp)
    · exact hF _ (by simp [mem_reProdIm, hy, hw']) (by simp)
  unfold rectIntegral
  rw [integral_add (hor F₁ h₁ _ (by simp)) (hor F₂ h₂ _ (by simp)),
    integral_add (hor F₁ h₁ _ (by simp)) (hor F₂ h₂ _ (by simp)),
    integral_add (ver F₁ h₁ _ (by simp)) (ver F₂ h₂ _ (by simp)),
    integral_add (ver F₁ h₁ _ (by simp)) (ver F₂ h₂ _ (by simp))]
  simp only [smul_add]
  ring
lemma hasDerivAt_log_line {c d : ℂ} {x : ℝ} (h : c + x * d ∈ slitPlane) :
    HasDerivAt (fun t : ℝ => log (c + t * d)) ((c + x * d)⁻¹ * d) x := by
  have h1 : HasDerivAt (fun w : ℂ => log (c + w * d)) ((c + x * d)⁻¹ * d) (x : ℂ) := by
    have := (hasDerivAt_log h).comp (x : ℂ) (((hasDerivAt_id (x : ℂ)).mul_const d).const_add c)
    simpa [Function.comp_def] using this
  exact h1.comp_ofReal
lemma integral_inv_line {c d : ℂ} {s t : ℝ} (hd : d ≠ 0)
    (h : ∀ x ∈ [[s, t]], c + x * d ∈ slitPlane) :
    ∫ x : ℝ in s..t, (c + x * d)⁻¹ = d⁻¹ * (log (c + t * d) - log (c + s * d)) := by
  have hcont : ∀ x ∈ [[s, t]], c + x * d ≠ 0 := fun x hx => slitPlane_ne_zero (h x hx)
  have := integral_eq_sub_of_hasDerivAt (fun x hx => hasDerivAt_log_line (h x hx))
    (ContinuousOn.intervalIntegrable (u := fun x : ℝ => (c + x * d)⁻¹ * d) (by
      refine ContinuousOn.mul ?_ continuousOn_const
      exact ContinuousOn.inv₀ (by fun_prop) hcont))
  rw [intervalIntegral.integral_mul_const] at this
  rw [← this, mul_comm _ d, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
theorem rectIntegral_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rectIntegral (fun z => z⁻¹) ⟨-a, -b⟩ ⟨a, b⟩ = 2 * π * I := by
  unfold rectIntegral
  simp only
  have hB : ∫ x : ℝ in (-a)..a, ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹ =
      log (((-b : ℝ) : ℂ) * I + a) - log (((-b : ℝ) : ℂ) * I + (-a : ℝ)) := by
    have := integral_inv_line (c := ((-b : ℝ) : ℂ) * I) (d := 1) (s := -a) (t := a) one_ne_zero
      (fun x _ => by rw [mem_slitPlane_iff]; right; simp; linarith)
    simpa [add_comm] using this
  have hT : ∫ x : ℝ in (-a)..a, ((x : ℂ) + (b : ℂ) * I)⁻¹ =
      log ((b : ℂ) * I + a) - log ((b : ℂ) * I + (-a : ℝ)) := by
    have := integral_inv_line (c := (b : ℂ) * I) (d := 1) (s := -a) (t := a) one_ne_zero
      (fun x _ => by rw [mem_slitPlane_iff]; right; simp; linarith)
    simpa [add_comm] using this
  have hR : ∫ y : ℝ in (-b)..b, ((a : ℂ) + y * I)⁻¹ =
      I⁻¹ * (log ((a : ℂ) + b * I) - log ((a : ℂ) + (-b : ℝ) * I)) :=
    integral_inv_line I_ne_zero (fun x _ => by rw [mem_slitPlane_iff]; left; simpa using ha)
  have hL : ∫ y : ℝ in (-b)..b, (((-a : ℝ) : ℂ) + y * I)⁻¹ =
      I⁻¹ * (log ((a : ℂ) + (-b : ℝ) * I) - log ((a : ℂ) + b * I)) := by
    have := integral_inv_line (c := (a : ℂ)) (d := -I) (s := -b) (t :=
      b) (neg_ne_zero.mpr I_ne_zero)
      (fun x _ => by rw [mem_slitPlane_iff]; left; simpa using ha)
    have e : ∀ y : ℝ, (((-a : ℝ) : ℂ) + y * I)⁻¹ = -((a : ℂ) + y * -I)⁻¹ := by
      intro y; rw [← inv_neg]; congr 1; push_cast; ring
    simp_rw [e, intervalIntegral.integral_neg, this]
    push_cast
    rw [inv_neg]
    ring_nf
  rw [hB, hT, hR, hL]
  set p : ℂ := (a : ℂ) + b * I with hp
  have hpre : p.re = a := by simp [hp]
  have hpim : p.im = b := by simp [hp]
  have e1 : ((-b : ℝ) : ℂ) * I + a = conj p := by
    apply Complex.ext <;> simp [hp]
  have e2 : ((-b : ℝ) : ℂ) * I + (-a : ℝ) = -p := by
    apply Complex.ext <;> simp [hp]
  have e3 : (b : ℂ) * I + a = p := by rw [hp]; ring
  have e4 : (b : ℂ) * I + (-a : ℝ) = -conj p := by
    apply Complex.ext <;> simp [hp]
  have e5 : (a : ℂ) + (-b : ℝ) * I = conj p := by
    apply Complex.ext <;> simp [hp]
  rw [e1, e2, e3, e4, e5]
  have hargp : arg p ≠ π := by
    intro h
    have := Complex.arg_eq_pi_iff.mp h
    linarith [this.2, hpim]
  have harg1 : arg (conj p) = -arg p := by rw [arg_conj, ite_eq_right_iff.mpr (fun h =>
    absurd h hargp)]
  have harg2 : arg (-p) = arg p - π := arg_neg_eq_arg_sub_pi_of_im_pos (by rw [hpim]; exact hb)
  have harg3 : arg (-conj p) = -arg p + π := by
    rw [arg_neg_eq_arg_add_pi_of_im_neg (by simp [hpim, hb]), harg1]
  have hn1 : ‖conj p‖ = ‖p‖ := Complex.norm_conj p
  have hn2 : ‖-p‖ = ‖p‖ := norm_neg p
  have hn3 : ‖-conj p‖ = ‖p‖ := by rw [norm_neg, hn1]
  have key : log (-conj p) - log (-p) + log p - log (conj p) = 2 * π * I := by
    apply Complex.ext
    · simp only [sub_re, add_re, log_re, hn1, hn2, hn3]
      simp
    · simp only [sub_im, add_im, log_im, harg1, harg2, harg3]
      simp
      ring
  simp only [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ I_ne_zero, one_mul]
  linear_combination key
end LSG.Weierstrass
end
end
-- LSG.Weierstrass.Basic
section
open Complex Filter Topology PeriodPair Real
namespace LSG.Weierstrass
variable (L : PeriodPair)
lemma intCast_mul_mem {ω : ℂ} (hω : ω ∈ L.lattice) (k : ℤ) : (k : ℂ) * ω ∈ L.lattice := by
  simpa [zsmul_eq_mul] using L.lattice.smul_mem k hω
lemma natCast_mul_mem {ω : ℂ} (hω : ω ∈ L.lattice) (k : ℕ) : (k : ℂ) * ω ∈ L.lattice := by
  simpa using (intCast_mul_mem L) hω k
lemma ω₁_ne_zero : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero 0
lemma ω₂_ne_zero : L.ω₂ ≠ 0 := by simpa using L.indep.ne_zero 1
lemma int_coords_eq {a b c d : ℤ} (h : (a : ℂ) * L.ω₁ + b * L.ω₂ = c * L.ω₁ + d * L.ω₂) :
    a = c ∧ b = d := by
  have := LinearIndependent.pair_iff.mp L.indep ((a : ℝ) - c) ((b : ℝ) - d)
    (by simp only [Complex.real_smul]; push_cast; linear_combination h)
  constructor
  · have h1 := this.1; rw [sub_eq_zero] at h1; exact_mod_cast h1
  · have h2 := this.2; rw [sub_eq_zero] at h2; exact_mod_cast h2
lemma lattice_countable : (L.lattice : Set ℂ).Countable := by
  have : (L.lattice : Set ℂ) ⊆ Set.range (fun p : ℤ × ℤ => (p.1 : ℂ) * L.ω₁ + p.2 * L.ω₂) := by
    intro x hx
    obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.mp hx
    exact ⟨(m, n), h⟩
  exact (Set.countable_range _).mono this
lemma isPreconnected_compl_lattice : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
  ((lattice_countable L).isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
lemma isOpen_compl_lattice : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
lemma add_mem_lattice_iff {z ω : ℂ} (hω : ω ∈ L.lattice) : z + ω ∈ L.lattice ↔ z ∈ L.lattice :=
  L.lattice.add_mem_iff_left hω
lemma exists_norm_weierstrassP_gt (M : ℝ) : ∃ z, z ∉ L.lattice ∧ M < ‖℘[L] z‖ := by
  have hc : ContinuousAt (L.weierstrassPExcept 0) 0 :=
    (L.analyticAt_weierstrassPExcept 0).continuousAt
  obtain ⟨δ₁, hδ₁, hb⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.mem_nhds_iff.mp (L.compl_lattice_sdiff_singleton_mem_nhds 0)
  set B := ‖(L.weierstrassPExcept 0) 0‖ + 1
  have hB : 0 ≤ B := by positivity
  set A := |M| + B + 2
  have hA : 2 ≤ A := by have := abs_nonneg M; linarith
  set t : ℝ := min (min δ₁ δ₂ / 2) (1 / A)
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have ht0 : 0 < t := lt_min (by positivity) (by positivity)
  have htδ : t < min δ₁ δ₂ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htA : t ≤ 1 / A := min_le_right _ _
  have htn : ‖(t : ℂ)‖ = t := by simp [abs_of_pos ht0]
  have ht1 : ‖(t : ℂ)‖ < δ₁ := by rw [htn]; exact lt_of_lt_of_le htδ (min_le_left _ _)
  have ht2 : ‖(t : ℂ)‖ < δ₂ := by rw [htn]; exact lt_of_lt_of_le htδ (min_le_right _ _)
  have hnot : (t : ℂ) ∉ L.lattice := by
    have := hball (show (t : ℂ) ∈ Metric.ball 0 δ₂ by
      rw [Metric.mem_ball, dist_zero_right]; exact ht2)
    simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not] at this
    intro hm
    have := this hm
    exact (ne_of_gt ht0) (by exact_mod_cast this)
  refine ⟨t, hnot, ?_⟩
  have hbd : ‖(L.weierstrassPExcept 0) t‖ ≤ B := by
    have := hb (x := (t : ℂ)) (by rw [dist_zero_right]; exact ht1)
    rw [dist_eq_norm] at this
    have := norm_le_norm_add_norm_sub' (L.weierstrassPExcept 0 t) (L.weierstrassPExcept 0 0)
    simp only [B]
    linarith
  have hdecomp : ℘[L] t = (L.weierstrassPExcept 0) t + 1 / (t : ℂ) ^ 2 := by
    rw [← L.weierstrassPExcept_add ⟨0, L.lattice.zero_mem⟩]; simp
  have hinv : A ≤ 1 / t ^ 2 := by
    have h1 : A * t ≤ 1 := by rw [le_div_iff₀ (by linarith)] at htA; linarith
    have ht1' : t ≤ 1 := by
      have : 1 / A ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hnorm : ‖1 / (t : ℂ) ^ 2‖ = 1 / t ^ 2 := by
    simp [norm_pow, abs_of_pos ht0]
  rw [hdecomp]
  have := norm_sub_norm_le (1 / (t : ℂ) ^ 2) (-(L.weierstrassPExcept 0) t)
  rw [sub_neg_eq_add, norm_neg, hnorm, add_comm] at this
  have hM := le_abs_self M
  linarith
lemma infinite_image_weierstrassP : (℘[L] '' (L.lattice : Set ℂ)ᶜ).Infinite := by
  intro hfin
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hfin.isBounded
  obtain ⟨z, hz, hM⟩ := (exists_norm_weierstrassP_gt L) R
  exact absurd (hR _ ⟨z, hz, rfl⟩) (not_le.mpr hM)
lemma hasDerivAt_weierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt ℘[L] (℘'[L] z) z := by
  have := (L.differentiableOn_weierstrassP.differentiableAt
    ((isOpen_compl_lattice L).mem_nhds hz)).hasDerivAt
  rwa [L.deriv_weierstrassP] at this
lemma differentiableAt_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    DifferentiableAt ℂ ℘'[L] z :=
  L.differentiableOn_derivWeierstrassP.differentiableAt ((isOpen_compl_lattice L).mem_nhds hz)
lemma derivWeierstrassP_not_eventually_zero {z₀ : ℂ} (hz₀ : z₀ ∉ L.lattice) :
    ¬ (℘'[L] =ᶠ[𝓝 z₀] 0) := by
  intro h
  have hEq := L.analyticOnNhd_derivWeierstrassP.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_compl_lattice L) hz₀ h
  have hconst : ∀ x ∈ (L.lattice : Set ℂ)ᶜ, ℘[L] x = ℘[L] z₀ := fun x hx =>
    (isOpen_compl_lattice L).is_const_of_deriv_eq_zero (isPreconnected_compl_lattice L)
      L.differentiableOn_weierstrassP (by intro y hy; simp [hEq hy]) hx hz₀
  obtain ⟨z, hz, hM⟩ := (exists_norm_weierstrassP_gt L) ‖℘[L] z₀‖
  rw [hconst z hz] at hM
  exact lt_irrefl _ hM
theorem hasDerivAt_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt ℘'[L] (6 * ℘[L] z ^ 2 - L.g₂ / 2) z := by
  have key : ∀ w, w ∉ L.lattice →
      ℘'[L] w * (deriv ℘'[L] w - (6 * ℘[L] w ^ 2 - L.g₂ / 2)) = 0 := by
    intro w hw
    have h1 : HasDerivAt (fun x => ℘'[L] x ^ 2) (↑2 * ℘'[L] w ^ (2 - 1) * deriv ℘'[L] w) w :=
      ((differentiableAt_derivWeierstrassP L) hw).hasDerivAt.pow 2
    have hP := (hasDerivAt_weierstrassP L) hw
    have h2 : HasDerivAt (fun x => 4 * ℘[L] x ^ 3 - L.g₂ * ℘[L] x - L.g₃)
        (4 * (↑3 * ℘[L] w ^ (3 - 1) * ℘'[L] w) - L.g₂ * ℘'[L] w) w :=
      (((hP.pow 3).const_mul 4).sub (hP.const_mul L.g₂)).sub_const L.g₃
    have hev : (fun x => ℘'[L] x ^ 2) =ᶠ[𝓝 w] (fun x => 4 * ℘[L] x ^ 3 - L.g₂ * ℘[L] x - L.g₃) := by
      filter_upwards [(isOpen_compl_lattice L).mem_nhds hw] with x hx
      exact L.derivWeierstrassP_sq x hx
    have := h1.unique (h2.congr_of_eventuallyEq hev)
    norm_num at this
    linear_combination this / 2
  set F : ℂ → ℂ := fun w => deriv ℘'[L] w - (6 * ℘[L] w ^ 2 - L.g₂ / 2) with hF
  have hFa : AnalyticAt ℂ F z := by
    have h1 := (L.analyticOnNhd_derivWeierstrassP z hz).deriv
    have h2 := L.analyticOnNhd_weierstrassP z hz
    exact h1.sub ((analyticAt_const.mul (h2.pow 2)).sub analyticAt_const)
  have hne : ∀ᶠ w in 𝓝[≠] z, ℘'[L] w ≠ 0 :=
    (L.analyticOnNhd_derivWeierstrassP z hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      ((derivWeierstrassP_not_eventually_zero L) hz)
  have hU : ∀ᶠ w in 𝓝[≠] z, w ∉ L.lattice :=
    nhdsWithin_le_nhds ((isOpen_compl_lattice L).mem_nhds hz)
  have hfreq : ∃ᶠ w in 𝓝[≠] z, F w = 0 := by
    refine (hne.and hU).mono ?_ |>.frequently
    rintro w ⟨h1, h2⟩
    exact (mul_eq_zero.mp (key w h2)).resolve_left h1
  have hFz : F z = 0 := (hFa.frequently_zero_iff_eventually_zero.mp hfreq).self_of_nhds
  have hd := ((differentiableAt_derivWeierstrassP L) hz).hasDerivAt
  rwa [sub_eq_zero.mp hFz] at hd
lemma derivWeierstrassP_half {ω : ℂ} (hω : ω ∈ L.lattice) : ℘'[L] (ω / 2) = 0 := by
  have h1 : ℘'[L] (ω / 2) = ℘'[L] (-(ω / 2)) := by
    rw [← L.derivWeierstrassP_sub_coe (ω / 2) ⟨ω, hω⟩]
    congr 1; ring
  rw [L.derivWeierstrassP_neg] at h1
  linear_combination h1 / 2
lemma weierstrassP_half_cubic {ω : ℂ} (hω : ω ∈ L.lattice) (h2 : ω / 2 ∉ L.lattice) :
    4 * ℘[L] (ω / 2) ^ 3 - L.g₂ * ℘[L] (ω / 2) - L.g₃ = 0 := by
  have := L.derivWeierstrassP_sq (ω / 2) h2
  rw [(derivWeierstrassP_half L) hω] at this
  linear_combination -this
end LSG.Weierstrass
end
-- LSG.Weierstrass.Legendre
section
open Module Filter Complex MeasureTheory intervalIntegral Set
open scoped Topology Real Interval
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
variable (L : PeriodPair)
lemma differentiableOn_zetaExcept (l₀ : L.lattice) :
    DifferentiableOn ℂ (zetaExcept L l₀) (L.lattice \ {(l₀ : ℂ)} : Set ℂ)ᶜ := by
  refine (hasSumLocallyUniformly_zetaExcept L l₀).tendstoLocallyUniformlyOn.differentiableOn
    (.of_forall fun s ↦ .fun_sum fun l _ ↦ ?_) L.isOpen_compl_lattice_sdiff
  intro x hx
  split_ifs with hl
  · exact differentiableWithinAt_const _
  · have hxl : x - l ≠ 0 := by
      intro e
      have hxe : x = l := sub_eq_zero.mp e
      apply hx
      refine ⟨hxe ▸ l.property, ?_⟩
      rw [Set.mem_singleton_iff, hxe]
      exact fun h' ↦ hl (Subtype.ext h')
    exact (hasDerivAt_zetaSummand l x hxl).differentiableAt.differentiableWithinAt
lemma differentiableAt_zetaExcept_zero {w : ℂ} (hw : w ∉ L.lattice ∨ w = 0) :
    DifferentiableAt ℂ (zetaExcept L 0) w := by
  refine (differentiableOn_zetaExcept L 0 w ?_).differentiableAt
    (L.isOpen_compl_lattice_sdiff.mem_nhds ?_) <;>
  · rintro ⟨h1, h2⟩
    rcases hw with hw | hw
    · exact hw h1
    · exact h2 (by simp [hw])
lemma zeta_eq_zetaExcept_zero_add (w : ℂ) : zeta L w = zetaExcept L 0 w + w⁻¹ := by
  rw [zeta_eq_zetaExcept_add L 0 w]
  simp [zetaSummand]
theorem legendre_of_basis {α β : ℂ} (hα : α ∈ L.lattice) (hβ : β ∈ L.lattice)
    (hspan : ∀ l ∈ L.lattice, ∃ m n : ℤ, l = m * α + n * β) (him : 0 < (β / α).im) :
    eta L α * β - eta L β * α = 2 * π * I := by
  have hα0 : α ≠ 0 := by rintro rfl; simp at him
  set τ := β / α with hτ
  set b := τ.im / 2 with hb_def
  have hb : 0 < b := by positivity
  have hατ : α * τ = β := by rw [hτ]; field_simp
  set c := α * eta L β - eta L α * β with hc
  set f : ℂ → ℂ := fun z => α * zeta L (α * z) - α * eta L α * z with hf
  set G : ℂ → ℂ := fun z => α * zetaExcept L 0 (α * z) - α * eta L α * z with hG
  have hfG : f = fun z => G z + z⁻¹ := by
    funext z
    simp only [hf, hG]
    rw [zeta_eq_zetaExcept_zero_add, mul_inv, mul_add, mul_inv_cancel_left₀ hα0]
    ring
  have hf1 : ∀ z, f (z + 1) = f z := by
    intro z
    simp only [hf]
    rw [mul_add, mul_one, zeta_add L hα]
    ring
  have hfτ : ∀ z, f (z + τ) = f z + c := by
    intro z
    simp only [hf, hc]
    rw [mul_add, hατ, zeta_add L hβ, mul_add (α * eta L α), ← hατ]
    ring
  have hmem : ∀ z : ℂ, α * z ∈ L.lattice → ∃ m n : ℤ, z = m + n * τ := by
    intro z hz
    obtain ⟨m, n, hmn⟩ := hspan _ hz
    refine ⟨m, n, ?_⟩
    rw [hτ]
    field_simp
    linear_combination hmn
  have hpole : ∀ z : ℂ, z.re ∈ Icc (-1/2 : ℝ) (1/2) → z.im ∈ Icc (-b) b →
      α * z ∈ L.lattice → z = 0 := by
    intro z hre him' hz
    obtain ⟨m, n, rfl⟩ := hmem z hz
    have hi : ((m : ℂ) + n * τ).im = n * (2 * b) := by
      simp only [add_im, intCast_im, mul_im, intCast_re, zero_mul, add_zero, zero_add]
      rw [hb_def]; ring
    rw [hi] at him'
    have hn : n = 0 := by
      have h1 : (n : ℝ) * (2 * b) ≤ b := him'.2
      have h2 : -b ≤ (n : ℝ) * (2 * b) := him'.1
      have h3 : (n : ℝ) < 1 := by nlinarith
      have h4 : (-1 : ℝ) < n := by nlinarith
      have : n < 1 := by exact_mod_cast h3
      have : -1 < n := by exact_mod_cast h4
      omega
    subst hn
    have hr : ((m : ℂ) + ((0 : ℤ) : ℂ) * τ).re = m := by simp
    rw [hr] at hre
    have hm : m = 0 := by
      have h3 : (m : ℝ) < 1 := by linarith [hre.2]
      have h4 : (-1 : ℝ) < m := by linarith [hre.1]
      have : m < 1 := by exact_mod_cast h3
      have : -1 < m := by exact_mod_cast h4
      omega
    subst hm
    simp
  have hline : ∀ z : ℂ, (z.im = -b ∨ z.im = b) → α * z ∉ L.lattice := by
    intro z hz hzm
    obtain ⟨m, n, rfl⟩ := hmem z hzm
    have hi : ((m : ℂ) + n * τ).im = n * (2 * b) := by
      simp only [add_im, intCast_im, mul_im, intCast_re, zero_mul, add_zero, zero_add]
      rw [hb_def]; ring
    rw [hi] at hz
    rcases hz with hz | hz
    · have : (n : ℝ) * 2 = -1 := by nlinarith
      have : n * 2 = -1 := by exact_mod_cast this
      omega
    · have : (n : ℝ) * 2 = 1 := by nlinarith
      have : n * 2 = 1 := by exact_mod_cast this
      omega
  have hfcont : ∀ z : ℂ, α * z ∉ L.lattice → ContinuousAt f z := by
    intro z hz
    have h1 : DifferentiableAt ℂ (zeta L) (α * z) :=
      (differentiableOn_zeta L _ hz).differentiableAt ((isOpen_compl_coe_lattice L).mem_nhds hz)
    have : DifferentiableAt ℂ f z := by
      simp only [hf]
      fun_prop
    exact this.continuousAt
  set z₀ : ℂ := ⟨-1/2, -b⟩
  set w₀ : ℂ := ⟨1/2, b⟩
  have hrect : ∀ p ∈ [[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]],
      p.re ∈ Icc (-1/2 : ℝ) (1/2) ∧ p.im ∈ Icc (-b) b := by
    intro p hp
    rw [mem_reProdIm] at hp
    simp only [z₀, w₀] at hp
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by linarith)] at hp
    exact hp
  have hGd : ∀ p ∈ [[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]], DifferentiableAt ℂ G p := by
    intro p hp
    obtain ⟨h1, h2⟩ := hrect p hp
    have hz : α * p ∉ L.lattice ∨ α * p = 0 := by
      by_cases h : α * p ∈ L.lattice
      · right; rw [hpole p h1 h2 h, mul_zero]
      · left; exact h
    have := differentiableAt_zetaExcept_zero L hz
    simp only [hG]
    fun_prop
  have hGzero : rectIntegral G z₀ w₀ = 0 :=
    rectIntegral_eq_zero fun p hp => (hGd p hp).differentiableWithinAt
  have hinv : rectIntegral (fun z => z⁻¹) z₀ w₀ = 2 * π * I := by
    have := rectIntegral_inv (a := 1/2) (b := b) (by norm_num) hb
    convert this using 2
    simp [z₀]
    norm_num
  have hbd_ne : ∀ p ∈ [[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]],
      (p.re = z₀.re ∨ p.re = w₀.re ∨ p.im = z₀.im ∨ p.im = w₀.im) → p ≠ 0 := by
    rintro p - h rfl
    simp only [zero_re, zero_im, z₀, w₀] at h
    rcases h with h | h | h | h <;> linarith
  have hsplit : rectIntegral f z₀ w₀ = 2 * π * I := by
    rw [hfG, rectIntegral_add (fun p hp _ => (hGd p hp).continuousAt)
      (fun p hp hb' => continuousAt_inv₀ (hbd_ne p hp hb')), hGzero, hinv, zero_add]
  have hver : (∫ y : ℝ in z₀.im..w₀.im, f (w₀.re + y * I)) =
      ∫ y : ℝ in z₀.im..w₀.im, f (z₀.re + y * I) := by
    refine integral_congr fun y _ => ?_
    rw [← hf1 ((z₀.re : ℂ) + y * I)]
    congr 1
    simp only [z₀, w₀]
    push_cast
    ring
  set g : ℝ → ℂ := fun x => f (x + z₀.im * I) with hg
  have hgper : Function.Periodic g 1 := by
    intro x
    simp only [hg]
    rw [← hf1 ((x : ℂ) + z₀.im * I)]
    congr 1
    push_cast
    ring
  have hgcont : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have : ContinuousAt f ((x : ℂ) + z₀.im * I) :=
      hfcont _ (hline _ (Or.inl (by simp [z₀])))
    exact this.comp (g := f) (f := fun x : ℝ => (x : ℂ) + z₀.im * I) (by fun_prop)
  have htop : (∫ x : ℝ in z₀.re..w₀.re, f (x + w₀.im * I)) =
      (∫ x : ℝ in z₀.re..w₀.re, f (x + z₀.im * I)) + c := by
    have e : ∀ x : ℝ, f (x + w₀.im * I) = g (x - τ.re) + c := by
      intro x
      simp only [hg]
      rw [← hfτ]
      congr 1
      apply Complex.ext
      · simp [z₀, w₀, hb_def]
      · simp [z₀, w₀, hb_def]
        ring
    simp_rw [e]
    have hint : IntervalIntegrable (fun x => g (x - τ.re)) volume z₀.re w₀.re :=
      (hgcont.comp (continuous_sub_right τ.re)).intervalIntegrable _ _
    rw [integral_add hint _root_.intervalIntegrable_const, integral_comp_sub_right,
        intervalIntegral.integral_const]
    have hw : w₀.re - τ.re = (z₀.re - τ.re) + 1 := by simp [z₀, w₀]; ring
    have hw' : w₀.re = z₀.re + 1 := by simp [z₀, w₀]; norm_num
    rw [hw, hgper.intervalIntegral_add_eq (z₀.re - τ.re) z₀.re, ← hw']
    have h1 : w₀.re - z₀.re = 1 := by simp [z₀, w₀]; norm_num
    rw [h1, one_smul]
  have hper : rectIntegral f z₀ w₀ = -c := by
    unfold rectIntegral
    rw [hver, htop]
    ring
  rw [hper] at hsplit
  rw [hc] at hsplit
  linear_combination hsplit
lemma im_div_ne_zero : (L.ω₂ / L.ω₁).im ≠ 0 := by
  intro h
  have h1 := ω₁_ne_zero L
  set t := (L.ω₂ / L.ω₁).re
  have ht : L.ω₂ / L.ω₁ = (t : ℂ) := Complex.ext (by simp [t]) (by simp [h])
  have hω : L.ω₂ = t * L.ω₁ := by rw [← ht]; field_simp
  have := LinearIndependent.pair_iff.mp L.indep t (-1) (by
    simp only [Complex.real_smul, hω]; push_cast; ring)
  norm_num at this
theorem legendre_of_im_pos (h : 0 < (L.ω₂ / L.ω₁).im) :
    eta L L.ω₁ * L.ω₂ - eta L L.ω₂ * L.ω₁ = 2 * π * I :=
  legendre_of_basis L L.ω₁_mem_lattice L.ω₂_mem_lattice
    (fun l hl => by obtain ⟨m, n, h⟩ := mem_lattice.mp hl; exact ⟨m, n, h.symm⟩) h
theorem legendre_of_im_neg (h : (L.ω₂ / L.ω₁).im < 0) :
    eta L L.ω₁ * L.ω₂ - eta L L.ω₂ * L.ω₁ = -(2 * π * I) := by
  have h' : 0 < (L.ω₁ / L.ω₂).im := by
    have : L.ω₁ / L.ω₂ = (L.ω₂ / L.ω₁)⁻¹ := by rw [inv_div]
    rw [this, inv_im, neg_div]
    apply neg_pos.mpr
    apply div_neg_of_neg_of_pos h
    rw [normSq_pos]
    intro h0
    rw [h0] at h
    simp at h
  have := legendre_of_basis L L.ω₂_mem_lattice L.ω₁_mem_lattice
    (fun l hl => by
      obtain ⟨m, n, h⟩ := mem_lattice.mp hl
      exact ⟨n, m, by rw [← h]; ring⟩) h'
  linear_combination -this
theorem legendre :
    eta L L.ω₁ * L.ω₂ - eta L L.ω₂ * L.ω₁ =
      2 * π * I * (if 0 < (L.ω₂ / L.ω₁).im then 1 else -1) := by
  split_ifs with h
  · rw [mul_one]; exact legendre_of_im_pos L h
  · rw [legendre_of_im_neg L (lt_of_le_of_ne (not_lt.mp h) (im_div_ne_zero L))]
    ring
lemma legendre_ne_zero : eta L L.ω₁ * L.ω₂ - eta L L.ω₂ * L.ω₁ ≠ 0 := by
  rw [legendre]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  split_ifs <;> simp [hπ, I_ne_zero]
end LSG.Weierstrass
end
end
-- LSG.Weierstrass.Residue
section
open Module Filter Complex Set
open scoped Topology
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
def LocBdd (f : ℂ → ℂ) (s : ℂ) : Prop := ∃ M : ℝ, ∀ᶠ u in 𝓝[≠] s, ‖f u‖ ≤ M
def Discr (S : Set ℂ) : Prop := ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∉ S
section LocBdd
variable {f g : ℂ → ℂ} {s : ℂ}
lemma LocBdd.of_continuousAt (h : ContinuousAt f s) : LocBdd f s := by
  refine ⟨‖f s‖ + 1, nhdsWithin_le_nhds ?_⟩
  exact (h.norm.eventually (Iio_mem_nhds (lt_add_one _))).mono fun u hu => le_of_lt hu
lemma LocBdd.congr (h : LocBdd f s) (hfg : ∀ᶠ u in 𝓝[≠] s, f u = g u) : LocBdd g s := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, (hM.and hfg).mono fun u hu => hu.2 ▸ hu.1⟩
lemma LocBdd.add (hf : LocBdd f s) (hg : LocBdd g s) : LocBdd (fun u => f u + g u) s := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨N, hN⟩ := hg
  exact ⟨M + N, (hM.and hN).mono fun u hu => (norm_add_le _ _).trans (add_le_add hu.1 hu.2)⟩
lemma LocBdd.sub (hf : LocBdd f s) (hg : LocBdd g s) : LocBdd (fun u => f u - g u) s := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨N, hN⟩ := hg
  exact ⟨M + N, (hM.and hN).mono fun u hu => (norm_sub_le _ _).trans (add_le_add hu.1 hu.2)⟩
lemma LocBdd.mul (hf : LocBdd f s) (hg : LocBdd g s) : LocBdd (fun u => f u * g u) s := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨N, hN⟩ := hg
  refine ⟨max M 0 * max N 0, (hM.and hN).mono fun u hu => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hu.1.trans (le_max_left _ _)) (hu.2.trans (le_max_left _ _)) (norm_nonneg _)
    (le_max_right _ _)
lemma tendsto_sub_nhdsNE (s ω : ℂ) : Tendsto (fun u => u - ω) (𝓝[≠] (s + ω)) (𝓝[≠] s) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have := (continuous_sub_right ω).tendsto (s + ω)
    simp only [add_sub_cancel_right] at this
    exact this.mono_left nhdsWithin_le_nhds
  · refine eventually_nhdsWithin_of_forall fun u hu => ?_
    simp only [mem_compl_iff, mem_singleton_iff] at hu ⊢
    intro h
    exact hu (by rw [← h]; ring)
lemma tendsto_neg_nhdsNE (s : ℂ) : Tendsto (fun u => -u) (𝓝[≠] (-s)) (𝓝[≠] s) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have := continuous_neg.tendsto (-s)
    simp only [neg_neg] at this
    exact this.mono_left nhdsWithin_le_nhds
  · refine eventually_nhdsWithin_of_forall fun u hu => ?_
    simp only [mem_compl_iff, mem_singleton_iff] at hu ⊢
    intro h
    exact hu (by rw [← h]; ring)
lemma LocBdd.of_periodic {ω : ℂ} (hper : ∀ u, f (u + ω) = f u) (h : LocBdd f s) :
    LocBdd f (s + ω) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M, ((tendsto_sub_nhdsNE s ω).eventually hM).mono fun u hu => ?_⟩
  have := hper (u - ω)
  rw [sub_add_cancel] at this
  rw [this]; exact hu
lemma LocBdd.of_even (heven : ∀ u, f (-u) = f u) (h : LocBdd f s) : LocBdd f (-s) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M, ((tendsto_neg_nhdsNE s).eventually hM).mono fun u hu => ?_⟩
  have := heven u
  rwa [this] at hu
end LocBdd
lemma eq_of_eventuallyEq_nhdsNE {F₁ F₂ : ℂ → ℂ} {u : ℂ} (h₁ : ContinuousAt F₁ u)
    (h₂ : ContinuousAt F₂ u) (h : ∀ᶠ v in 𝓝[≠] u, F₁ v = F₂ v) : F₁ u = F₂ u :=
  tendsto_nhds_unique ((h₁.tendsto.mono_left nhdsWithin_le_nhds).congr' h)
    (h₂.tendsto.mono_left nhdsWithin_le_nhds)
section Discr
variable (L : PeriodPair)
lemma Discr.union {S T : Set ℂ} (hS : Discr S) (hT : Discr T) : Discr (S ∪ T) := fun x =>
  ((hS x).and (hT x)).mono fun _ hy h => h.elim hy.1 hy.2
lemma Discr.eventually_nhds {S : Set ℂ} (hS : Discr S) {x : ℂ} (hx : x ∉ S) :
    ∀ᶠ y in 𝓝 x, y ∉ S := by
  have := hS x
  rw [eventually_nhdsWithin_iff] at this
  filter_upwards [this] with y hy
  by_cases h : y = x
  · rw [h]; exact hx
  · exact hy h
lemma Discr.exists_notMem {S : Set ℂ} (hS : Discr S) : ∃ u, u ∉ S := (hS 0).exists
lemma discr_affine {c : ℂ} (hc : c ≠ 0) (d : ℂ) : Discr {u | c * u + d ∈ L.lattice} := by
  intro x
  have h1 := L.compl_lattice_sdiff_singleton_mem_nhds (c * x + d)
  have h2 : Tendsto (fun u => c * u + d) (𝓝 x) (𝓝 (c * x + d)) :=
    ((continuous_const.mul continuous_id).add continuous_const).tendsto x
  filter_upwards [nhdsWithin_le_nhds (h2.eventually h1), self_mem_nhdsWithin] with u hu hux
  intro hmem
  apply hu
  refine ⟨hmem, fun h => hux ?_⟩
  simp only [mem_singleton_iff, add_left_inj] at h ⊢
  exact mul_left_cancel₀ hc h
lemma discr_sub (a : ℂ) : Discr {u | u - a ∈ L.lattice} := by
  have := discr_affine L one_ne_zero (-a)
  simpa [sub_eq_add_neg] using this
lemma discr_add (a : ℂ) : Discr {u | u + a ∈ L.lattice} := by
  have := discr_affine L one_ne_zero a
  simpa using this
end Discr
theorem exists_differentiable_extension {f : ℂ → ℂ} {S : Set ℂ} (hS : Discr S)
    (hd : ∀ x ∉ S, DifferentiableAt ℂ f x) (hb : ∀ s ∈ S, LocBdd f s) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ x ∉ S, F x = f x := by
  classical
  set F : ℂ → ℂ := fun x => if x ∈ S then limUnder (𝓝[≠] x) f else f x with hF
  refine ⟨F, fun x => ?_, fun x hx => by simp [hF, hx]⟩
  by_cases hx : x ∈ S
  · obtain ⟨M, hM⟩ := hb x hx
    have h := (hS x).and hM
    rw [eventually_nhdsWithin_iff] at h
    set U := {y | y ≠ x → y ∉ S ∧ ‖f y‖ ≤ M}
    have hU : U ∈ 𝓝 x := h
    have hdU : DifferentiableOn ℂ f (U \ {x}) := fun y hy =>
      (hd y (hy.1 hy.2).1).differentiableWithinAt
    have hbU : BddAbove (norm ∘ f '' (U \ {x})) :=
      ⟨M, by rintro _ ⟨y, hy, rfl⟩; exact (hy.1 hy.2).2⟩
    have hD := (Complex.differentiableOn_update_limUnder_of_bddAbove hU hdU hbU).differentiableAt hU
    refine hD.congr_of_eventuallyEq ?_
    filter_upwards [hU] with y hy
    by_cases hyx : y = x
    · subst hyx; simp [hF, hx]
    · simp [hF, (hy hyx).1, Function.update_of_ne hyx]
  · refine (hd x hx).congr_of_eventuallyEq ?_
    filter_upwards [hS.eventually_nhds hx] with y hy
    simp [hF, hy]
variable (L : PeriodPair)
theorem eq_linear_of_add_sub_const {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (h : ∀ ω ∈ L.lattice, ∃ c, ∀ u, F (u + ω) = F u + c) :
    ∃ α β : ℂ, ∀ u, F u = α * u + β := by
  have hd : Differentiable ℂ (deriv F) := hF.deriv
  have hper : ∀ u ω, ω ∈ L.lattice → deriv F (u + ω) = deriv F u := by
    intro u ω hω
    obtain ⟨c, hc⟩ := h ω hω
    have e : (fun v => F (v + ω)) = fun v => F v + c := funext hc
    have h1 : deriv (fun v => F (v + ω)) u = deriv F (u + ω) := deriv_comp_add_const F ω u
    rw [← h1, e, deriv_add_const]
  have hc := IsZLattice.isCompact_range_of_periodic L.lattice _ hd.continuous
    (fun z w hw => hper z w hw)
  set α := deriv F 0
  have hconst : ∀ u, deriv F u = α := fun u => hd.apply_eq_apply_of_bounded hc.isBounded u 0
  refine ⟨α, F 0, fun u => ?_⟩
  have hG : Differentiable ℂ (fun v => F v - α * v) := hF.sub (differentiable_id.const_mul α)
  have hG' : ∀ v, deriv (fun v => F v - α * v) v = 0 := by
    intro v
    have : HasDerivAt (fun v => F v - α * v) (deriv F v - α * 1) v :=
      (hF v).hasDerivAt.sub ((hasDerivAt_id' v).const_mul α)
    rw [this.deriv, hconst v]
    ring
  have := is_const_of_deriv_eq_zero hG hG' u 0
  simp only [mul_zero, sub_zero] at this
  linear_combination this
theorem eq_const_of_simple_pole {f : ℂ → ℂ} {S : Set ℂ} (a : ℂ) (hS : Discr S)
    (hSinv : ∀ u ∈ S, ∀ ω ∈ L.lattice, u + ω ∈ S)
    (hper : ∀ u ∉ S, ∀ ω ∈ L.lattice, f (u + ω) = f u)
    (hd : ∀ x ∉ S, DifferentiableAt ℂ f x)
    (hb : ∀ s ∈ S, s - a ∉ L.lattice → LocBdd f s)
    (ha : LocBdd (fun u => (u - a) * f u) a) :
    ∃ C, ∀ u ∉ S, f u = C := by
  set A : Set ℂ := {u | u - a ∈ L.lattice} with hA_def
  set S' := S ∪ A with hS'_def
  have hS' : Discr S' := hS.union (discr_sub L a)
  have hS'inv : ∀ u ∉ S', ∀ ω ∈ L.lattice, u + ω ∉ S' := by
    intro u hu ω hω h
    apply hu
    rcases h with h | h
    · left
      have := hSinv _ h (-ω) (neg_mem hω)
      rwa [add_neg_cancel_right] at this
    · right
      change u + ω - a ∈ L.lattice at h
      change u - a ∈ L.lattice
      have := sub_mem h hω
      rwa [show u + ω - a - ω = u - a by ring] at this
  set h : ℂ → ℂ := fun u => (u - a) * f u with hh_def
  obtain ⟨M, hM⟩ := ha
  have hh := (hS a).and hM
  rw [eventually_nhdsWithin_iff] at hh
  set U := {y | y ≠ a → y ∉ S ∧ ‖h y‖ ≤ M}
  have hU : U ∈ 𝓝 a := hh
  have hdU : DifferentiableOn ℂ h (U \ {a}) := fun y hy =>
    ((differentiableAt_id.sub_const a).mul (hd y (hy.1 hy.2).1)).differentiableWithinAt
  have hbU : BddAbove (norm ∘ h '' (U \ {a})) :=
    ⟨M, by rintro _ ⟨y, hy, rfl⟩; exact (hy.1 hy.2).2⟩
  set r := limUnder (𝓝[≠] a) h
  set H := Function.update h a r with hH_def
  have hH : DifferentiableAt ℂ H a :=
    (Complex.differentiableOn_update_limUnder_of_bddAbove hU hdU hbU).differentiableAt hU
  have hdsl : ContinuousAt (dslope H a) a := continuousAt_dslope_same.mpr hH
  have hloc : ∀ u, u ≠ a → f u - r * (u - a)⁻¹ = dslope H a u := by
    intro u hu
    have hu' : u - a ≠ 0 := sub_ne_zero.mpr hu
    rw [dslope_of_ne _ hu, slope_def_field]
    simp only [hH_def, Function.update_of_ne hu, Function.update_self, hh_def]
    field_simp
  set g : ℂ → ℂ := fun u => f u - r * zeta L (u - a) with hg_def
  have hzc : ∀ x, x - a ∉ L.lattice → DifferentiableAt ℂ (fun u => zeta L (u - a)) x := by
    intro x hx
    have := (differentiableOn_zeta L _ hx).differentiableAt
      ((isOpen_compl_coe_lattice L).mem_nhds hx)
    exact this.comp x (differentiableAt_id.sub_const a)
  have hgd : ∀ x ∉ S', DifferentiableAt ℂ g x := by
    intro x hx
    have h1 : x ∉ S := fun h => hx (Or.inl h)
    have h2 : x - a ∉ L.lattice := fun h => hx (Or.inr h)
    exact (hd x h1).sub ((hzc x h2).const_mul r)
  have hgper : ∀ u ∉ S', ∀ ω ∈ L.lattice, g (u + ω) = g u + -(r * eta L ω) := by
    intro u hu ω hω
    have h1 : u ∉ S := fun h => hu (Or.inl h)
    simp only [hg_def]
    rw [hper u h1 ω hω, show u + ω - a = (u - a) + ω by ring, zeta_add L hω]
    ring
  have hga : LocBdd g a := by
    have hc : ContinuousAt (fun u => dslope H a u - r * zetaExcept L 0 (u - a)) a := by
      have h1 : ContinuousAt (fun u => zetaExcept L 0 (u - a)) a := by
        have := (differentiableAt_zetaExcept_zero L (w := a - a) (Or.inr (sub_self a))).continuousAt
        exact this.comp (f := fun u => u - a) (continuousAt_id.sub continuousAt_const)
      exact hdsl.sub (continuousAt_const.mul h1)
    refine (LocBdd.of_continuousAt hc).congr ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [← hloc u hu]
    simp only [hg_def]
    rw [zeta_eq_zetaExcept_zero_add]
    ring
  have hgb : ∀ s ∈ S', LocBdd g s := by
    intro s hs
    by_cases hsa : s - a ∈ L.lattice
    · obtain ⟨M', hM'⟩ := hga
      refine ⟨M' + ‖r * eta L (s - a)‖, ?_⟩
      have h1 := (tendsto_sub_nhdsNE a (s - a)).eventually (hM'.and (hS' a))
      rw [show a + (s - a) = s by ring] at h1
      filter_upwards [h1] with u hu
      have := hgper (u - (s - a)) hu.2 (s - a) hsa
      rw [sub_add_cancel] at this
      rw [this]
      exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith [hu.1])
    · have hsS : s ∈ S := hs.resolve_right hsa
      exact (hb s hsS hsa).sub
        (LocBdd.of_continuousAt (continuousAt_const.mul (hzc s hsa).continuousAt))
  obtain ⟨G, hGd, hGg⟩ := exists_differentiable_extension hS' hgd hgb
  have hGper : ∀ ω ∈ L.lattice, ∃ c, ∀ u, G (u + ω) = G u + c := by
    intro ω hω
    refine ⟨-(r * eta L ω), fun u => ?_⟩
    refine eq_of_eventuallyEq_nhdsNE (F₁ := fun u => G (u + ω)) (F₂ := fun u =>
      G u + -(r * eta L ω))
      ((hGd _).continuousAt.comp (continuousAt_id.add continuousAt_const))
      ((hGd u).continuousAt.add continuousAt_const) ?_
    filter_upwards [hS' u] with v hv
    rw [hGg _ (hS'inv v hv ω hω), hGg v hv, hgper v hv ω hω]
  obtain ⟨α, β, hαβ⟩ := eq_linear_of_add_sub_const L hGd hGper
  obtain ⟨u₀, hu₀⟩ := hS'.exists_notMem
  have hαω : ∀ ω ∈ L.lattice, α * ω = -(r * eta L ω) := by
    intro ω hω
    have h1 := hgper u₀ hu₀ ω hω
    rw [← hGg _ (hS'inv u₀ hu₀ ω hω), ← hGg u₀ hu₀, hαβ, hαβ] at h1
    linear_combination h1
  have hr : r = 0 := by
    have h1 := hαω _ L.ω₁_mem_lattice
    have h2 := hαω _ L.ω₂_mem_lattice
    have hl := legendre_ne_zero L
    have : r * (eta L L.ω₁ * L.ω₂ - eta L L.ω₂ * L.ω₁) = 0 := by
      linear_combination L.ω₂ * h1 - L.ω₁ * h2
    exact (mul_eq_zero.mp this).resolve_right hl
  have hα : α = 0 := by
    have h1 := hαω _ L.ω₁_mem_lattice
    rw [hr, zero_mul, neg_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right (ω₁_ne_zero L)
  have hfG : ∀ v ∉ S', f v = β := by
    intro v hv
    have := hGg v hv
    rw [hαβ, hα, zero_mul, zero_add] at this
    simp only [hg_def, hr, zero_mul, sub_zero] at this
    exact this.symm
  refine ⟨β, fun u hu => ?_⟩
  by_cases hua : u - a ∈ L.lattice
  · refine eq_of_eventuallyEq_nhdsNE (F₂ := fun _ => β) (hd u hu).continuousAt continuousAt_const ?_
    filter_upwards [hS' u] with v hv
    exact hfG v hv
  · exact hfG u (fun h => h.elim hu hua)
theorem eq_const_of_locBdd {f : ℂ → ℂ} {S : Set ℂ} (hS : Discr S)
    (hSinv : ∀ u ∈ S, ∀ ω ∈ L.lattice, u + ω ∈ S)
    (hper : ∀ u ∉ S, ∀ ω ∈ L.lattice, f (u + ω) = f u)
    (hd : ∀ x ∉ S, DifferentiableAt ℂ f x) (hb : ∀ s ∈ S, LocBdd f s) :
    ∃ C, ∀ u ∉ S, f u = C := by
  by_cases h0 : (0 : ℂ) ∈ S
  · exact eq_const_of_simple_pole L 0 hS hSinv hper hd (fun s hs _ => hb s hs)
      ((LocBdd.of_continuousAt (f := fun u => u - 0) (by fun_prop)).mul (hb 0 h0))
  · exact eq_const_of_simple_pole L 0 hS hSinv hper hd (fun s hs _ => hb s hs)
      (LocBdd.of_continuousAt (((continuous_id.sub continuous_const).continuousAt).mul
        (hd 0 h0).continuousAt))
end LSG.Weierstrass
end
end
-- LSG.Weierstrass.SigmaSign
section
open Module Filter Complex
open scoped Topology
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
variable (L : PeriodPair)
open scoped Classical in
def sigmaSign (ω : ℂ) : ℂ := if ω / 2 ∈ L.lattice then 1 else -1
lemma sigmaSign_sq (ω : ℂ) : sigmaSign L ω ^ 2 = 1 := by
  unfold sigmaSign; split_ifs <;> norm_num
lemma sigmaSign_ne_zero (ω : ℂ) : sigmaSign L ω ≠ 0 := by
  unfold sigmaSign; split_ifs <;> norm_num
lemma sigmaSign_of_half_notMem {ω : ℂ} (h : ω / 2 ∉ L.lattice) : sigmaSign L ω = -1 := by
  simp [sigmaSign, h]
lemma sigmaSign_of_half_mem {ω : ℂ} (h : ω / 2 ∈ L.lattice) : sigmaSign L ω = 1 := by
  simp [sigmaSign, h]
lemma sigma_add_two_mul {ω' : ℂ} (hω' : ω' ∈ L.lattice)
    (ih : ∀ z, sigma L (z + ω') = sigmaSign L ω' * exp (eta L ω' * (z + ω' / 2)) * sigma L z)
    (z : ℂ) :
    sigma L (z + 2 * ω') = sigmaSign L (2 * ω') * exp (eta L (2 * ω') * (z + 2 * ω' / 2)) *
      sigma L z := by
  have h2 : (2 * ω') / 2 ∈ L.lattice := by simpa using hω'
  rw [sigmaSign_of_half_mem L h2, two_mul ω', eta_add L hω' hω',
    show z + (ω' + ω') = (z + ω') + ω' by ring, ih, ih]
  have hs := sigmaSign_sq L ω'
  have e : exp (eta L ω' * (z + ω' + ω' / 2)) * exp (eta L ω' * (z + ω' / 2)) =
      exp ((eta L ω' + eta L ω') * (z + (ω' + ω') / 2)) := by
    rw [← exp_add]; ring_nf
  linear_combination (exp (eta L ω' * (z + ω' + ω' / 2)) * exp (eta L ω' * (z + ω' / 2)) *
    sigma L z) * hs + sigma L z * e
theorem sigma_add {ω : ℂ} (hω : ω ∈ L.lattice) (z : ℂ) :
    sigma L (z + ω) = sigmaSign L ω * exp (eta L ω * (z + ω / 2)) * sigma L z := by
  obtain ⟨m, n, rfl⟩ := mem_lattice.mp hω
  revert z
  induction h : m.natAbs + n.natAbs using Nat.strong_induction_on generalizing m n with
  | _ N ih =>
  intro z
  by_cases h2 : ((m : ℂ) * L.ω₁ + n * L.ω₂) / 2 ∈ L.lattice
  · obtain ⟨m', n', hmn⟩ := mem_lattice.mp h2
    have hind := LinearIndependent.pair_iff.mp L.indep ((2 * m' - m : ℤ) : ℝ)
      ((2 * n' - n : ℤ) : ℝ) (by
        simp only [Complex.real_smul]
        push_cast
        linear_combination 2 * hmn)
    have hm : 2 * m' = m := by have := Int.cast_eq_zero.mp hind.1; omega
    have hn : 2 * n' = n := by have := Int.cast_eq_zero.mp hind.2; omega
    by_cases h0 : N = 0
    · have hm0 : m = 0 := by omega
      have hn0 : n = 0 := by omega
      subst hm0 hn0
      simp [sigmaSign]
    · have hlt : m'.natAbs + n'.natAbs < N := by omega
      have ih' := ih _ hlt m' n' (by rw [hmn]; exact h2) rfl
      have e : (m : ℂ) * L.ω₁ + n * L.ω₂ = 2 * ((m' : ℂ) * L.ω₁ + n' * L.ω₂) := by
        rw [← hm, ← hn]; push_cast; ring
      rw [e]
      exact sigma_add_two_mul L (by rw [hmn]; exact h2) ih' z
  · rw [sigmaSign_of_half_notMem L h2, sigma_add_of_half_notMem L hω h2 z]
    ring
lemma deriv_sigma_of_mem {ω : ℂ} (hω : ω ∈ L.lattice) :
    deriv (sigma L) ω = sigmaSign L ω * exp (eta L ω * (ω / 2)) := by
  have h1 : HasDerivAt (fun z ↦ sigma L (z + ω)) (deriv (sigma L) (0 + ω)) 0 :=
    (differentiable_sigma L (0 + ω)).hasDerivAt.comp_add_const 0 ω
  have hE : HasDerivAt (fun z ↦ exp (eta L ω * (z + ω / 2)))
      (exp (eta L ω * (0 + ω / 2)) * (eta L ω * 1)) 0 :=
    (((hasDerivAt_id' (0 : ℂ)).add_const (ω / 2)).const_mul (eta L ω)).cexp
  have h2 := ((hasDerivAt_const (0 : ℂ) (sigmaSign L ω)).mul hE).mul (hasDerivAt_sigma_zero L)
  have h3 : HasDerivAt (fun z ↦ sigma L (z + ω)) (((0 * exp (eta L ω * (0 + ω / 2)) +
      sigmaSign L ω * (exp (eta L ω * (0 + ω / 2)) * (eta L ω * 1))) * sigma L 0 +
      sigmaSign L ω * exp (eta L ω * (0 + ω / 2)) * 1)) 0 := by
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    exact sigma_add L hω z
  have := h1.unique h3
  rw [zero_add] at this
  rw [this, sigma_zero, zero_add]
  ring
lemma deriv_sigma_ne_zero_of_mem {ω : ℂ} (hω : ω ∈ L.lattice) : deriv (sigma L) ω ≠ 0 := by
  rw [deriv_sigma_of_mem L hω]
  exact mul_ne_zero (sigmaSign_ne_zero L ω) (exp_ne_zero _)
end LSG.Weierstrass
end
end
-- LSG.Weierstrass.Degree
section
open Module Filter Complex Set
open scoped Topology
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
variable (L : PeriodPair)
lemma sigma_eq_mul_sigmaProd (u : ℂ) : sigma L u = u * sigmaProd L u := rfl
lemma continuous_sigma : Continuous (sigma L) := (differentiable_sigma L).continuous
lemma continuous_sigmaProd : Continuous (sigmaProd L) := (differentiable_sigmaProd L).continuous
lemma differentiableAt_weierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    DifferentiableAt ℂ ℘[L] z :=
  L.differentiableOn_weierstrassP.differentiableAt ((isOpen_compl_lattice L).mem_nhds hz)
lemma continuousAt_weierstrassP {z : ℂ} (hz : z ∉ L.lattice) : ContinuousAt ℘[L] z :=
  (differentiableAt_weierstrassP L hz).continuousAt
lemma continuousAt_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) : ContinuousAt ℘'[L] z :=
  (differentiableAt_derivWeierstrassP L hz).continuousAt
lemma weierstrassP_add_mem (u : ℂ) {ω : ℂ} (hω : ω ∈ L.lattice) : ℘[L] (u + ω) = ℘[L] u :=
  L.weierstrassP_add_coe u ⟨ω, hω⟩
lemma derivWeierstrassP_add_mem (u : ℂ) {ω : ℂ} (hω : ω ∈ L.lattice) :
    ℘'[L] (u + ω) = ℘'[L] u :=
  L.derivWeierstrassP_add_coe u ⟨ω, hω⟩
lemma weierstrassP_eq_except_zero (u : ℂ) : ℘[L] u = L.weierstrassPExcept 0 u + 1 / u ^ 2 := by
  have := L.weierstrassPExcept_add ⟨0, L.lattice.zero_mem⟩ u
  simp only [sub_zero, div_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at this
  rw [← this]
lemma derivWeierstrassP_eq_except_zero (u : ℂ) : ℘'[L] u = L.derivWeierstrassPExcept 0 u - 2 / u
    ^ 3 := by
  have := L.derivWeierstrassPExcept_def ⟨0, L.lattice.zero_mem⟩ u
  simp only [sub_zero] at this
  rw [this]
  ring
lemma continuousAt_weierstrassPExcept_zero : ContinuousAt (L.weierstrassPExcept 0) 0 :=
  (L.analyticAt_weierstrassPExcept 0).continuousAt
lemma continuousAt_derivWeierstrassPExcept_zero : ContinuousAt (L.derivWeierstrassPExcept 0) 0 :=
  (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
lemma sigma_add' {ω : ℂ} (hω : ω ∈ L.lattice) (u : ℂ) :
    sigma L (u + ω) = (sigmaSign L ω * exp (eta L ω * (u + ω / 2))) * sigma L u :=
  sigma_add L hω u
lemma sigmaSign_mul_exp_ne_zero (ω v : ℂ) : sigmaSign L ω * exp v ≠ 0 :=
  mul_ne_zero (sigmaSign_ne_zero L ω) (exp_ne_zero v)
lemma exp_mul_exp_eq {e a b c : ℂ} (h : a + b = 2 * c) :
    exp (e * a) * exp (e * b) = exp (e * c) * exp (e * c) := by
  rw [← exp_add, ← exp_add]
  congr 1
  linear_combination e * h
lemma dslope_eq_div {f : ℂ → ℂ} {a u : ℂ} (hu : u ≠ a) :
    dslope f a u = (f u - f a) / (u - a) := by
  rw [dslope_of_ne _ hu, slope_def_field]
def degF (z u : ℂ) : ℂ :=
  (℘[L] u - ℘[L] z) * sigma L u ^ 2 / (sigma L (u - z) * sigma L (u + z))
lemma degF_add (z : ℂ) {ω : ℂ} (hω : ω ∈ L.lattice) (u : ℂ) :
    degF L z (u + ω) = degF L z u := by
  unfold degF
  rw [weierstrassP_add_mem L u hω, sigma_add' L hω u, show u + ω - z = (u - z) + ω by ring,
    sigma_add' L hω (u - z), show u + ω + z = (u + z) + ω by ring, sigma_add' L hω (u + z)]
  set s := sigmaSign L ω
  set e := eta L ω
  have hE := exp_mul_exp_eq (e := e) (a := u - z + ω / 2) (b := u + z + ω / 2) (c := u + ω / 2)
    (by ring)
  have hK : s * s * (exp (e * (u + ω / 2)) * exp (e * (u + ω / 2))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sigmaSign_ne_zero L ω) (sigmaSign_ne_zero L ω))
      (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _))
  rw [show s * exp (e * (u - z + ω / 2)) * sigma L (u - z) *
      (s * exp (e * (u + z + ω / 2)) * sigma L (u + z)) =
      sigma L (u - z) * sigma L (u + z) *
        (s * s * (exp (e * (u - z + ω / 2)) * exp (e * (u + z + ω / 2)))) by ring, hE,
    show (℘[L] u - ℘[L] z) * (s * exp (e * (u + ω / 2)) * sigma L u) ^ 2 =
      (℘[L] u - ℘[L] z) * sigma L u ^ 2 *
        (s * s * (exp (e * (u + ω / 2)) * exp (e * (u + ω / 2)))) by ring,
    mul_div_mul_right _ _ hK]
lemma degF_neg (z u : ℂ) : degF L z (-u) = degF L z u := by
  unfold degF
  rw [weierstrassP_neg, sigma_neg, show -u - z = -(u + z) by ring, sigma_neg,
    show -u + z = -(u - z) by ring, sigma_neg]
  ring
def degS (z : ℂ) : Set ℂ := {u | u ∈ L.lattice ∨ u - z ∈ L.lattice ∨ u + z ∈ L.lattice}
lemma discr_degS (z : ℂ) : Discr (degS L z) := by
  have h := ((discr_add L 0).union (discr_sub L z)).union (discr_add L z)
  convert h using 1
  ext u
  simp [degS, or_assoc]
lemma degS_add {z u ω : ℂ} (hu : u ∈ degS L z) (hω : ω ∈ L.lattice) : u + ω ∈ degS L z := by
  rcases hu with h | h | h
  · exact Or.inl (add_mem h hω)
  · right; left
    rw [show u + ω - z = (u - z) + ω by ring]; exact add_mem h hω
  · right; right
    rw [show u + ω + z = (u + z) + ω by ring]; exact add_mem h hω
lemma differentiableAt_degF {z x : ℂ} (hx : x ∉ degS L z) : DifferentiableAt ℂ (degF L z) x := by
  have h0 : x ∉ L.lattice := fun h => hx (Or.inl h)
  have h1 : x - z ∉ L.lattice := fun h => hx (Or.inr (Or.inl h))
  have h2 : x + z ∉ L.lattice := fun h => hx (Or.inr (Or.inr h))
  have hP := differentiableAt_weierstrassP L h0
  have hs := differentiable_sigma L
  unfold degF
  refine DifferentiableAt.div ?_ ?_ (mul_ne_zero (sigma_ne_zero L h1) (sigma_ne_zero L h2))
  · exact (hP.sub_const _).mul ((hs x).pow 2)
  · exact ((hs _).comp x (differentiableAt_id.sub_const z)).mul
      ((hs _).comp x (differentiableAt_id.add_const z))
lemma locBdd_degF_zero {z : ℂ} (hz : z ∉ L.lattice) : LocBdd (degF L z) 0 := by
  have hz' : -z ∉ L.lattice := fun h => hz (by simpa using neg_mem h)
  set g : ℂ → ℂ := fun u => (1 + u ^ 2 * L.weierstrassPExcept 0 u - u ^ 2 * ℘[L] z) * sigmaProd
      L u ^ 2 /
    (sigma L (u - z) * sigma L (u + z))
  have hc : ContinuousAt g 0 := by
    refine ContinuousAt.div ?_ ?_ ?_
    · exact ((continuousAt_const.add ((continuousAt_id.pow 2).mul
        (continuousAt_weierstrassPExcept_zero L))).sub ((continuousAt_id.pow 2).mul
        continuousAt_const)).mul ((continuous_sigmaProd L).continuousAt.pow 2)
    · exact ((continuous_sigma L).continuousAt.comp (continuousAt_id.sub continuousAt_const)).mul
        ((continuous_sigma L).continuousAt.comp (continuousAt_id.add continuousAt_const))
    · simp only [zero_sub, zero_add]
      exact mul_ne_zero (sigma_ne_zero L hz') (sigma_ne_zero L hz)
  refine (LocBdd.of_continuousAt hc).congr ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : u ≠ 0 := hu
  simp only [g, degF, sigma_eq_mul_sigmaProd L u, weierstrassP_eq_except_zero L u]
  congr 1
  field_simp
  ring
lemma locBdd_degF_self {z : ℂ} (hz : z ∉ L.lattice) (h2 : 2 * z ∉ L.lattice) :
    LocBdd (degF L z) z := by
  set g : ℂ → ℂ := fun u => dslope ℘[L] z u * sigma L u ^ 2 /
    (sigmaProd L (u - z) * sigma L (u + z))
  have hc : ContinuousAt g z := by
    refine ContinuousAt.div ?_ ?_ ?_
    · exact (continuousAt_dslope_same.mpr (differentiableAt_weierstrassP L hz)).mul
        ((continuous_sigma L).continuousAt.pow 2)
    · exact ((continuous_sigmaProd L).continuousAt.comp (continuousAt_id.sub
        continuousAt_const)).mul
        ((continuous_sigma L).continuousAt.comp (continuousAt_id.add continuousAt_const))
    · simp only [sub_self, sigmaProd_zero, one_mul]
      exact sigma_ne_zero L (by rwa [← two_mul])
  refine (LocBdd.of_continuousAt hc).congr ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : u - z ≠ 0 := sub_ne_zero.mpr hu
  simp only [g, degF, dslope_eq_div hu, sigma_eq_mul_sigmaProd L (u - z)]
  field_simp
lemma locBdd_mul_degF_self_of_two_mul_mem {z : ℂ} (hz : z ∉ L.lattice) (h2 : 2 * z ∈ L.lattice) :
    LocBdd (fun u => (u - z) * degF L z u) z := by
  set s := sigmaSign L (2 * z)
  set e := eta L (2 * z)
  set g : ℂ → ℂ := fun u => dslope ℘[L] z u * sigma L u ^ 2 /
    (sigmaProd L (u - z) ^ 2 * (s * exp (e * u)))
  have hc : ContinuousAt g z := by
    refine ContinuousAt.div ?_ ?_ ?_
    · exact (continuousAt_dslope_same.mpr (differentiableAt_weierstrassP L hz)).mul
        ((continuous_sigma L).continuousAt.pow 2)
    · exact (((continuous_sigmaProd L).continuousAt.comp
        (continuousAt_id.sub continuousAt_const)).pow 2).mul (by fun_prop)
    · simp only [sub_self, sigmaProd_zero, one_pow, one_mul]
      exact sigmaSign_mul_exp_ne_zero L _ _
  refine (LocBdd.of_continuousAt hc).congr ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : u - z ≠ 0 := sub_ne_zero.mpr hu
  have hσ : sigma L (u + z) = s * exp (e * u) * sigma L (u - z) := by
    have := sigma_add L h2 (u - z)
    rw [show u - z + 2 * z = u + z by ring, show u - z + 2 * z / 2 = u by ring] at this
    exact this
  have hne := sigmaSign_mul_exp_ne_zero L (2 * z) (e * u)
  simp only [g, degF, dslope_eq_div hu, hσ, sigma_eq_mul_sigmaProd L (u - z)]
  field_simp
theorem sigma_identity {z : ℂ} (hz : z ∉ L.lattice) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ u ∉ L.lattice,
      (℘[L] u - ℘[L] z) * sigma L u ^ 2 = C * (sigma L (u - z) * sigma L (u + z)) := by
  have hb : ∀ s ∈ degS L z, s - z ∉ L.lattice → LocBdd (degF L z) s := by
    intro s hs hsz
    rcases hs with h | h | h
    · have := (locBdd_degF_zero L hz).of_periodic (ω := s) (fun u => degF_add L z h u)
      rwa [zero_add] at this
    · exact absurd h hsz
    · have h2 : 2 * z ∉ L.lattice := by
        intro h2
        apply hsz
        have := sub_mem h h2
        rwa [show s + z - 2 * z = s - z by ring] at this
      have h1 := ((locBdd_degF_self L hz h2).of_even (degF_neg L z)).of_periodic (ω := s + z)
        (fun u => degF_add L z h u)
      rwa [show -z + (s + z) = s by ring] at h1
  have ha : LocBdd (fun u => (u - z) * degF L z u) z := by
    by_cases h2 : 2 * z ∈ L.lattice
    · exact locBdd_mul_degF_self_of_two_mul_mem L hz h2
    · exact (LocBdd.of_continuousAt (f := fun u => u - z) (by fun_prop)).mul
        (locBdd_degF_self L hz h2)
  obtain ⟨C, hC⟩ := eq_const_of_simple_pole L z (discr_degS L z)
    (fun u hu ω hω => degS_add L hu hω) (fun u _ ω hω => degF_add L z hω u)
    (fun x hx => differentiableAt_degF L hx) hb ha
  have key : ∀ u ∉ L.lattice,
      (℘[L] u - ℘[L] z) * sigma L u ^ 2 = C * (sigma L (u - z) * sigma L (u + z)) := by
    intro u hu
    by_cases hS : u ∈ degS L z
    · rcases hS with h | h | h
      · exact absurd h hu
      · have hP : ℘[L] u = ℘[L] z := by
          have := weierstrassP_add_mem L z h
          rwa [show z + (u - z) = u by ring] at this
        rw [hP, (sigma_eq_zero_iff L).mpr h]
        ring
      · have hP : ℘[L] u = ℘[L] z := by
          have := weierstrassP_add_mem L (-z) h
          rwa [show -z + (u + z) = u by ring, weierstrassP_neg] at this
        rw [hP, (sigma_eq_zero_iff L).mpr h]
        ring
    · have h1 : u - z ∉ L.lattice := fun h => hS (Or.inr (Or.inl h))
      have h2 : u + z ∉ L.lattice := fun h => hS (Or.inr (Or.inr h))
      have := hC u hS
      unfold degF at this
      rw [div_eq_iff (mul_ne_zero (sigma_ne_zero L h1) (sigma_ne_zero L h2))] at this
      exact this
  refine ⟨C, fun hC0 => ?_, key⟩
  obtain ⟨u, hu, hM⟩ := exists_norm_weierstrassP_gt L ‖℘[L] z‖
  have := key u hu
  rw [hC0, zero_mul, mul_eq_zero] at this
  rcases this with h | h
  · rw [sub_eq_zero.mp h] at hM
    exact lt_irrefl _ hM
  · exact sigma_ne_zero L hu (pow_eq_zero_iff (by norm_num) |>.mp h)
theorem weierstrassP_eq_iff {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) :
    ℘[L] w = ℘[L] z ↔ w - z ∈ L.lattice ∨ w + z ∈ L.lattice := by
  constructor
  · intro h
    obtain ⟨C, hC, key⟩ := sigma_identity L hz
    have := key w hw
    rw [h, sub_self, zero_mul, eq_comm, mul_eq_zero, mul_eq_zero] at this
    rcases this with h0 | h0 | h0
    · exact absurd h0 hC
    · exact Or.inl ((sigma_eq_zero_iff L).mp h0)
    · exact Or.inr ((sigma_eq_zero_iff L).mp h0)
  · rintro (h | h)
    · have := weierstrassP_add_mem L z h
      rwa [show z + (w - z) = w by ring] at this
    · have := weierstrassP_add_mem L (-z) h
      rwa [show -z + (w + z) = w by ring, weierstrassP_neg] at this
theorem derivWeierstrassP_eq_zero_iff {z : ℂ} (hz : z ∉ L.lattice) :
    ℘'[L] z = 0 ↔ 2 * z ∈ L.lattice := by
  constructor
  · intro h
    obtain ⟨C, hC, key⟩ := sigma_identity L hz
    have hs := differentiable_sigma L
    have hL : HasDerivAt (fun u => (℘[L] u - ℘[L] z) * sigma L u ^ 2)
        (℘'[L] z * sigma L z ^ 2 + (℘[L] z - ℘[L] z) * (2 * sigma L z ^ 1 * deriv (sigma L) z))
        z := by
      have := ((hasDerivAt_weierstrassP L hz).sub_const (℘[L] z)).mul ((hs z).hasDerivAt.pow 2)
      exact this
    have hR : HasDerivAt (fun u => C * (sigma L (u - z) * sigma L (u + z)))
        (C * (deriv (sigma L) (z - z) * 1 * sigma L (z + z) +
          sigma L (z - z) * (deriv (sigma L) (z + z) * 1))) z := by
      have h1 : HasDerivAt (fun u => sigma L (u - z)) (deriv (sigma L) (z - z) * 1) z :=
        (hs (z - z)).hasDerivAt.comp (h := fun u => u - z) z ((hasDerivAt_id' z).sub_const z)
      have h2 : HasDerivAt (fun u => sigma L (u + z)) (deriv (sigma L) (z + z) * 1) z :=
        (hs (z + z)).hasDerivAt.comp (h := fun u => u + z) z ((hasDerivAt_id' z).add_const z)
      exact (h1.mul h2).const_mul C
    have heq : (fun u => (℘[L] u - ℘[L] z) * sigma L u ^ 2) =ᶠ[𝓝 z]
        fun u => C * (sigma L (u - z) * sigma L (u + z)) := by
      filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with u hu
      exact key u hu
    have := hL.unique (hR.congr_of_eventuallyEq heq)
    rw [h, sub_self, sub_self, deriv_sigma_zero, sigma_zero] at this
    simp only [zero_mul, add_zero, mul_one, one_mul] at this
    have h0 : sigma L (z + z) = 0 := by
      rcases mul_eq_zero.mp this.symm with h' | h'
      · exact absurd h' hC
      · exact h'
    rw [← two_mul] at h0
    exact (sigma_eq_zero_iff L).mp h0
  · intro h
    have := derivWeierstrassP_half L h
    rwa [mul_div_cancel_left₀ _ two_ne_zero] at this
end LSG.Weierstrass
end
end
-- LSG.Weierstrass.Addition
section
open Module Filter Complex Set
open scoped Topology
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
variable (L : PeriodPair)
lemma notMem_of_two_mul_notMem {z : ℂ} (h2 : 2 * z ∉ L.lattice) : z ∉ L.lattice :=
  fun h => h2 (by simpa [two_mul] using add_mem h h)
lemma derivWeierstrassP_ne_zero {z : ℂ} (h2 : 2 * z ∉ L.lattice) : ℘'[L] z ≠ 0 := by
  rw [Ne, derivWeierstrassP_eq_zero_iff L (notMem_of_two_mul_notMem L h2)]
  exact h2
end LSG.Weierstrass
end
end
-- LSG.LemniscateIndep.Symm
section
noncomputable section
open Complex PeriodPair
namespace LSG.LemniscateIndep
variable {L : PeriodPair} {a : ℝ}
lemma mem_lattice_sq (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) {z : ℂ} :
    z ∈ L.lattice ↔ ∃ m n : ℤ, (m : ℂ) * a + n * (I * a) = z := by
  rw [PeriodPair.mem_lattice, h₁, h₂]
lemma I_mul_mem (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) {z : ℂ} (hz : z ∈ L.lattice) :
    I * z ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := (mem_lattice_sq h₁ h₂).1 hz
  refine (mem_lattice_sq h₁ h₂).2 ⟨-n, m, ?_⟩
  push_cast
  linear_combination (-(n : ℂ) * a) * I_sq
lemma conj_mem (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) {z : ℂ} (hz : z ∈ L.lattice) :
    (starRingEnd ℂ) z ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := (mem_lattice_sq h₁ h₂).1 hz
  refine (mem_lattice_sq h₁ h₂).2 ⟨m, -n, ?_⟩
  simp only [map_add, map_mul, map_intCast, conj_ofReal, conj_I]
  push_cast
  ring
def mulIEquiv (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) : L.lattice ≃ L.lattice where
  toFun l := ⟨I * l, I_mul_mem h₁ h₂ l.property⟩
  invFun l := ⟨I * (I * (I * l)), I_mul_mem h₁ h₂ (I_mul_mem h₁ h₂ (I_mul_mem h₁ h₂ l.property))⟩
  left_inv l := by
    ext; simp only
    linear_combination (I ^ 2 - 1) * (l : ℂ) * I_sq
  right_inv l := by
    ext; simp only
    linear_combination (I ^ 2 - 1) * (l : ℂ) * I_sq
def conjEquiv (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) : L.lattice ≃ L.lattice where
  toFun l := ⟨(starRingEnd ℂ) l, conj_mem h₁ h₂ l.property⟩
  invFun l := ⟨(starRingEnd ℂ) l, conj_mem h₁ h₂ l.property⟩
  left_inv l := by ext; simp
  right_inv l := by ext; simp
lemma tsum_mulI (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) (f : ℂ → ℂ) :
    ∑' l : L.lattice, f (I * l) = ∑' l : L.lattice, f l :=
  (mulIEquiv h₁ h₂).tsum_eq (fun l => f l)
lemma tsum_conj (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) (f : ℂ → ℂ) :
    ∑' l : L.lattice, f ((starRingEnd ℂ) l) = ∑' l : L.lattice, f l :=
  (conjEquiv h₁ h₂).tsum_eq (fun l => f l)
lemma G_six_eq_zero (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) : L.G 6 = 0 := by
  have h := tsum_mulI h₁ h₂ (fun z => (z ^ 6)⁻¹)
  have hI6 : I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, I_sq]; norm_num
  simp only [mul_pow, hI6, neg_one_mul, inv_neg, tsum_neg] at h
  have : L.G 6 = -L.G 6 := by rw [PeriodPair.G]; exact h.symm
  linear_combination this / 2
theorem g₃_eq_zero_of_square (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) : L.g₃ = 0 := by
  rw [PeriodPair.g₃, G_six_eq_zero h₁ h₂, mul_zero]
lemma weierstrassP_I_mul (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) (z : ℂ) :
    ℘[L] (I * z) = -℘[L] z := by
  have h := tsum_mulI h₁ h₂ (fun w => 1 / (I * z - w) ^ 2 - 1 / w ^ 2)
  have hpt : ∀ w : ℂ, 1 / (I * z - I * w) ^ 2 - 1 / (I * w) ^ 2 =
      -(1 / (z - w) ^ 2 - 1 / w ^ 2) := by
    intro w
    rw [← mul_sub, mul_pow, mul_pow, I_sq]
    simp only [neg_one_mul, one_div, inv_neg]
    ring
  simp only [hpt, tsum_neg] at h
  change ℘[L] (I * z) = -(∑' l : L.lattice, (1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2))
  rw [h]
  rfl
lemma weierstrassP_conj (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) (z : ℂ) :
    ℘[L] ((starRingEnd ℂ) z) = (starRingEnd ℂ) (℘[L] z) := by
  have h := tsum_conj h₁ h₂ (fun w => 1 / ((starRingEnd ℂ) z - w) ^ 2 - 1 / w ^ 2)
  change _ = (starRingEnd ℂ) (∑' l : L.lattice, (1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2))
  rw [Complex.conj_tsum]
  simp only [map_sub, map_div₀, map_one, map_pow] at h ⊢
  rw [h]
  rfl
lemma derivWeierstrassP_conj (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) (z : ℂ) :
    ℘'[L] ((starRingEnd ℂ) z) = (starRingEnd ℂ) (℘'[L] z) := by
  have h := tsum_conj h₁ h₂ (fun w => 2 / ((starRingEnd ℂ) z - w) ^ 3)
  change _ = (starRingEnd ℂ) (-∑' l : L.lattice, 2 / (z - l) ^ 3)
  rw [map_neg, Complex.conj_tsum]
  simp only [map_sub, map_div₀, map_ofNat, map_pow] at h ⊢
  rw [h]
  rfl
lemma weierstrassP_ofReal (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) (t : ℝ) :
    ℘[L] (t : ℂ) = ((℘[L] (t : ℂ)).re : ℂ) := by
  have h := weierstrassP_conj h₁ h₂ (t : ℂ)
  rw [conj_ofReal] at h
  exact (Complex.conj_eq_iff_re.1 h.symm).symm
lemma derivWeierstrassP_ofReal (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) (t : ℝ) :
    ℘'[L] (t : ℂ) = ((℘'[L] (t : ℂ)).re : ℂ) := by
  have h := derivWeierstrassP_conj h₁ h₂ (t : ℂ)
  rw [conj_ofReal] at h
  exact (Complex.conj_eq_iff_re.1 h.symm).symm
lemma ofReal_notMem (ha : 0 < a) (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) {t : ℝ} (ht0 : 0 < t)
    (hta : t < a) : (t : ℂ) ∉ L.lattice := by
  intro hm
  obtain ⟨m, n, h⟩ := (mem_lattice_sq h₁ h₂).1 hm
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [add_re, mul_re, intCast_re, ofReal_re, intCast_im, ofReal_im, mul_zero, sub_zero,
    I_re, zero_mul, I_im, sub_self, mul_im, one_mul, zero_add, add_zero, add_im, mul_eq_zero,
    Int.cast_eq_zero] at hre him
  rcases him with hn | hn
  · subst hn
    have h1 : (0 : ℝ) < m := by
      by_contra hc; rw [not_lt] at hc; nlinarith
    have h2 : (m : ℝ) < 1 := by
      by_contra hc; rw [not_lt] at hc; nlinarith
    have h1' : (0 : ℤ) < m := by exact_mod_cast h1
    have h2' : m < (1 : ℤ) := by exact_mod_cast h2
    omega
  · exact absurd hn ha.ne'
end LSG.LemniscateIndep
end
end
-- LSG.LemniscateIndep.RealLine
section
noncomputable section
open Complex PeriodPair Filter Topology Set LSG.Weierstrass
namespace LSG.LemniscateIndep
structure Sq (L : PeriodPair) (a : ℝ) : Prop where
  pos : 0 < a
  h₁ : L.ω₁ = a
  h₂ : L.ω₂ = I * a
def rP (L : PeriodPair) (t : ℝ) : ℝ := (℘[L] (t : ℂ)).re
def rQ (L : PeriodPair) (t : ℝ) : ℝ := (℘'[L] (t : ℂ)).re
def rPhi (L : PeriodPair) (t : ℝ) : ℝ := t ^ 2 * (L.weierstrassPExcept 0 (t : ℂ)).re + 1
def tau (L : PeriodPair) (a t : ℝ) : ℝ := Real.sqrt (rP L (a / 2)) * t / Real.sqrt (rPhi L t)
variable {L : PeriodPair} {a : ℝ}
namespace Sq
variable (S : Sq L a)
include S
lemma notMem {t : ℝ} (ht0 : 0 < t) (hta : t < a) : (t : ℂ) ∉ L.lattice :=
  ofReal_notMem S.pos S.h₁ S.h₂ ht0 hta
lemma P_ofReal (t : ℝ) : ℘[L] (t : ℂ) = (rP L t : ℂ) := weierstrassP_ofReal S.h₁ S.h₂ t
lemma Q_ofReal (t : ℝ) : ℘'[L] (t : ℂ) = (rQ L t : ℂ) := derivWeierstrassP_ofReal S.h₁ S.h₂ t
lemma hasDerivAt_rP {t : ℝ} (ht0 : 0 < t) (hta : t < a) : HasDerivAt (rP L) (rQ L t) t :=
  (hasDerivAt_weierstrassP L (S.notMem ht0 hta)).real_of_complex
lemma half_eq : L.ω₁ / 2 = ((a / 2 : ℝ) : ℂ) := by rw [S.h₁]; push_cast; ring
lemma rP_half_ne_zero : rP L (a / 2) ≠ 0 := by
  intro he
  have hP : ℘[L] (L.ω₁ / 2) = 0 := by rw [S.half_eq, S.P_ofReal, he, ofReal_zero]
  have hI : ℘[L] (L.ω₂ / 2) = 0 := by
    rw [show L.ω₂ / 2 = I * (L.ω₁ / 2) by rw [S.h₁, S.h₂]; ring, weierstrassP_I_mul S.h₁ S.h₂,
      hP, neg_zero]
  rcases (weierstrassP_eq_iff L L.ω₁_div_two_notMem_lattice L.ω₂_div_two_notMem_lattice).1
    (hI.trans hP.symm) with h | h
  · have := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := -1 / 2) (β := 1 / 2)).1
      (by convert h using 1; push_cast; ring)
    exact absurd this.1 (by norm_num)
  · have := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := 1 / 2)).1
      (by convert h using 1; push_cast; ring)
    exact absurd this.1 (by norm_num)
lemma g₂_eq : L.g₂ = 4 * (rP L (a / 2) : ℂ) ^ 2 := by
  have hc := weierstrassP_half_cubic L L.ω₁_mem_lattice L.ω₁_div_two_notMem_lattice
  rw [g₃_eq_zero_of_square S.h₁ S.h₂, S.half_eq, S.P_ofReal] at hc
  have h0 : (rP L (a / 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 S.rP_half_ne_zero
  have : (rP L (a / 2) : ℂ) * (4 * (rP L (a / 2) : ℂ) ^ 2 - L.g₂) = 0 := by
    linear_combination hc
  exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h0)).symm
lemma relation {t : ℝ} (ht0 : 0 < t) (hta : t < a) :
    rQ L t ^ 2 = 4 * rP L t ^ 3 - 4 * rP L (a / 2) ^ 2 * rP L t := by
  have h := L.derivWeierstrassP_sq (t : ℂ) (S.notMem ht0 hta)
  rw [S.P_ofReal, S.Q_ofReal, S.g₂_eq, g₃_eq_zero_of_square S.h₁ S.h₂, sub_zero] at h
  exact_mod_cast h
lemma rQ_ne_zero {t : ℝ} (ht0 : 0 < t) (hta : t < a / 2) : rQ L t ≠ 0 := by
  have h := derivWeierstrassP_ne_zero L (z := (t : ℂ)) (by
    rw [show (2 : ℂ) * t = ((2 * t : ℝ) : ℂ) by push_cast; ring]
    exact S.notMem (by linarith) (by linarith))
  rw [S.Q_ofReal] at h
  exact_mod_cast h
end Sq
lemma rPhi_eq {t : ℝ} (ht : t ≠ 0) : rPhi L t = t ^ 2 * rP L t := by
  have h := congrArg Complex.re (weierstrassP_eq_except_zero L (t : ℂ))
  rw [show (1 : ℂ) / (t : ℂ) ^ 2 = ((1 / t ^ 2 : ℝ) : ℂ) by push_cast; ring, add_re,
    ofReal_re] at h
  rw [rPhi, rP, h]
  field_simp
lemma continuousAt_rPhi {t : ℝ} (h : (t : ℂ) ∉ (L.lattice : Set ℂ) \ {0}) :
    ContinuousAt (rPhi L) t := by
  have hw : ContinuousAt (fun s : ℝ => L.weierstrassPExcept 0 (s : ℂ)) t :=
    (L.analyticOnNhd_weierstrassPExcept 0 _ h).continuousAt.comp continuous_ofReal.continuousAt
  exact ((continuousAt_id.pow 2).mul (continuous_re.continuousAt.comp hw)).add continuousAt_const
namespace Sq
variable (S : Sq L a)
include S
lemma exists_large : ∃ t₀ ∈ Ioo 0 (a / 2), |rP L (a / 2)| < rP L t₀ := by
  have h0 : rPhi L 0 = 1 := by simp [rPhi]
  have hφ : Tendsto (rPhi L) (𝓝[>] 0) (𝓝 1) := by
    have := (continuousAt_rPhi (L := L) (t := 0) (by simp)).tendsto
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun t : ℝ => (t⁻¹) ^ 2) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_inv_nhdsGT_zero
  have hprod := hφ.pos_mul_atTop one_pos hinv
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (a / 2) := Ioo_mem_nhdsGT (half_pos S.pos)
  obtain ⟨t, ht, hgt⟩ := (hev1.and (hprod.eventually_gt_atTop |rP L (a / 2)|)).exists
  refine ⟨t, ht, ?_⟩
  rw [rPhi_eq ht.1.ne'] at hgt
  have : t ^ 2 * rP L t * (t⁻¹) ^ 2 = rP L t := by
    have := ht.1.ne'; field_simp
  linarith
lemma abs_lt_rP {t : ℝ} (ht : t ∈ Ioo 0 (a / 2)) : |rP L (a / 2)| < rP L t := by
  obtain ⟨t₀, ht₀, hgt⟩ := S.exists_large
  by_contra hle
  rw [not_lt] at hle
  have hsub : uIcc t t₀ ⊆ Ioo 0 (a / 2) := ordConnected_Ioo.uIcc_subset ht ht₀
  have hcont : ContinuousOn (rP L) (uIcc t t₀) := fun x hx =>
    (S.hasDerivAt_rP (hsub hx).1 (by linarith [(hsub hx).2, S.pos])).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hPc⟩ := intermediate_value_uIcc hcont (mem_uIcc.2 (Or.inl ⟨hle, hgt.le⟩))
  have hrel := S.relation (hsub hc).1 (by linarith [(hsub hc).2, S.pos])
  rw [hPc] at hrel
  have h3 : |rP L (a / 2)| ^ 3 = |rP L (a / 2)| ^ 2 * |rP L (a / 2)| := pow_succ _ 2
  have : rQ L c ^ 2 = 0 := by rw [hrel, h3, sq_abs]; ring
  exact S.rQ_ne_zero (hsub hc).1 (hsub hc).2 (pow_eq_zero_iff two_ne_zero |>.1 this)
lemma rP_half_pos : 0 < rP L (a / 2) := by
  have hcont : ContinuousAt (rP L) (a / 2) :=
    (S.hasDerivAt_rP (half_pos S.pos) (half_lt_self S.pos)).continuousAt
  have hle : |rP L (a / 2)| ≤ rP L (a / 2) := by
    refine ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (a / 2)))) ?_
    filter_upwards [Ioo_mem_nhdsLT (half_pos S.pos)] with t ht using (S.abs_lt_rP ht).le
  exact lt_of_le_of_ne ((abs_nonneg _).trans hle) (Ne.symm S.rP_half_ne_zero)
lemma lt_rP {t : ℝ} (ht : t ∈ Ioo 0 (a / 2)) : rP L (a / 2) < rP L t :=
  (le_abs_self _).trans_lt (S.abs_lt_rP ht)
lemma le_rP {t : ℝ} (ht : t ∈ Ioc 0 (a / 2)) : rP L (a / 2) ≤ rP L t := by
  rcases eq_or_lt_of_le ht.2 with h | h
  · rw [h]
  · exact (S.lt_rP ⟨ht.1, h⟩).le
lemma rPhi_pos {t : ℝ} (ht : t ∈ Icc 0 (a / 2)) : 0 < rPhi L t := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h; simp [rPhi]
  · rw [rPhi_eq h.ne']
    exact mul_pos (pow_pos h 2) (S.rP_half_pos.trans_le (S.le_rP ⟨h, ht.2⟩))
lemma tau_eq {t : ℝ} (ht : t ∈ Ioc 0 (a / 2)) :
    tau L a t = Real.sqrt (rP L (a / 2)) / Real.sqrt (rP L t) := by
  have hP : 0 < rP L t := S.rP_half_pos.trans_le (S.le_rP ht)
  rw [tau, rPhi_eq ht.1.ne', Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.1.le]
  have := Real.sqrt_pos.2 hP
  have := ht.1.ne'
  field_simp
omit S in
lemma tau_zero : tau L a 0 = 0 := by simp [tau]
lemma tau_half : tau L a (a / 2) = 1 := by
  rw [S.tau_eq ⟨half_pos S.pos, le_rfl⟩]
  exact div_self (Real.sqrt_pos.2 S.rP_half_pos).ne'
lemma tau_mem_Icc {t : ℝ} (ht : t ∈ Icc 0 (a / 2)) : tau L a t ∈ Icc 0 1 := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h; rw [tau_zero]; exact ⟨le_rfl, zero_le_one⟩
  · rw [S.tau_eq ⟨h, ht.2⟩]
    have hP : 0 < rP L t := S.rP_half_pos.trans_le (S.le_rP ⟨h, ht.2⟩)
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (Real.sqrt_pos.2 hP)]
    exact Real.sqrt_le_sqrt (S.le_rP ⟨h, ht.2⟩)
lemma tau_mem_Ioo {t : ℝ} (ht : t ∈ Ioo 0 (a / 2)) : tau L a t ∈ Ioo 0 1 := by
  rw [S.tau_eq ⟨ht.1, ht.2.le⟩]
  have hP : 0 < rP L t := S.rP_half_pos.trans (S.lt_rP ht)
  refine ⟨div_pos (Real.sqrt_pos.2 S.rP_half_pos) (Real.sqrt_pos.2 hP), ?_⟩
  rw [div_lt_one (Real.sqrt_pos.2 hP)]
  exact Real.sqrt_lt_sqrt S.rP_half_pos.le (S.lt_rP ht)
lemma continuousOn_tau : ContinuousOn (tau L a) (Icc 0 (a / 2)) := by
  have hφ : ContinuousOn (rPhi L) (Icc 0 (a / 2)) := by
    intro t ht
    refine (continuousAt_rPhi ?_).continuousWithinAt
    rintro ⟨hm, hne⟩
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; exact hne (by simp)
    · exact S.notMem h (by linarith [ht.2, S.pos]) hm
  exact (continuousOn_const.mul continuousOn_id).div hφ.sqrt
    (fun t ht => (Real.sqrt_pos.2 (S.rPhi_pos ht)).ne')
def dtau (L : PeriodPair) (a t : ℝ) : ℝ :=
  (0 * Real.sqrt (rP L t) - Real.sqrt (rP L (a / 2)) * (rQ L t / (2 * Real.sqrt (rP L t)))) /
    Real.sqrt (rP L t) ^ 2
lemma hasDerivAt_tau {t : ℝ} (ht : t ∈ Ioo 0 (a / 2)) : HasDerivAt (tau L a) (dtau L a t) t := by
  have hP : 0 < rP L t := S.rP_half_pos.trans (S.lt_rP ht)
  have hs := (S.hasDerivAt_rP ht.1 (by linarith [ht.2, S.pos])).sqrt hP.ne'
  have hd := (hasDerivAt_const t (Real.sqrt (rP L (a / 2)))).div hs (Real.sqrt_pos.2 hP).ne'
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using S.tau_eq ⟨hs.1, hs.2.le⟩
lemma deriv_sq {t : ℝ} (ht : t ∈ Ioo 0 (a / 2)) :
    (lemInt (tau L a t) * dtau L a t) ^ 2 = rP L (a / 2) := by
  have hP : 0 < rP L t := S.rP_half_pos.trans (S.lt_rP ht)
  have hτ := S.tau_mem_Ioo ht
  have hrel := S.relation ht.1 (by linarith [ht.2, S.pos])
  rw [S.tau_eq ⟨ht.1, ht.2.le⟩] at hτ ⊢
  set r := Real.sqrt (rP L (a / 2)) with hr
  set s := Real.sqrt (rP L t) with hs
  have hr0 : 0 < r := Real.sqrt_pos.2 S.rP_half_pos
  have hs0 : 0 < s := Real.sqrt_pos.2 hP
  have hr2 : r ^ 2 = rP L (a / 2) := Real.sq_sqrt S.rP_half_pos.le
  have hs2 : s ^ 2 = rP L t := Real.sq_sqrt hP.le
  have h4 : (r / s) ^ 4 < 1 := pow_lt_one₀ hτ.1.le hτ.2 (by norm_num)
  set u := Real.sqrt (1 - (r / s) ^ 4) with hu
  have hu0 : 0 < u := Real.sqrt_pos.2 (by linarith)
  have hu2 : u ^ 2 = 1 - (r / s) ^ 4 := Real.sq_sqrt (by linarith)
  have hQ : rQ L t ^ 2 = 4 * s ^ 6 - 4 * r ^ 4 * s ^ 2 := by
    rw [hrel, ← hs2, ← hr2]; ring
  have hX : (dtau L a t) ^ 2 = r ^ 2 * u ^ 2 := by
    rw [dtau, ← hr, ← hs, hu2, div_pow]
    field_simp
    linear_combination r ^ 2 * hQ
  rw [lemInt, ← hu, mul_pow, hX, ← hr2]
  field_simp
theorem rP_half_eq : rP L (a / 2) = (varpi / a) ^ 2 := by
  have ha := S.pos
  have hGc : ContinuousOn (fun t => lemF (tau L a t)) (Icc 0 (a / 2)) :=
    continuousOn_lemF.comp S.continuousOn_tau (fun t ht => S.tau_mem_Icc ht)
  have hGd : ∀ x ∈ Ioo 0 (a / 2),
      HasDerivAt (fun t => lemF (tau L a t)) (lemInt (tau L a x) * dtau L a x) x :=
    fun x hx => (hasDerivAt_lemF (S.tau_mem_Ioo hx)).comp x (S.hasDerivAt_tau hx)
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope _ _ (half_pos ha) hGc hGd
  rw [S.tau_half, tau_zero, lemF_one, lemF_zero] at hcd
  have hsl : (varpi / 2 - 0) / (a / 2 - 0) = varpi / a := by
    rw [sub_zero, sub_zero]; field_simp
  rw [← S.deriv_sq hc, hcd, hsl]
theorem g₂_eq_of_square : L.g₂ = 4 * ((varpi / a : ℝ) : ℂ) ^ 4 := by
  rw [S.g₂_eq, S.rP_half_eq]; push_cast; ring
end Sq
end LSG.LemniscateIndep
end
end
-- LSG.LemniscateIndep.Main
section
noncomputable section
open Complex
namespace LSG.LemniscateIndep
theorem g₂_eq_four_of (L : PeriodPair) (h₁ : L.ω₁ = (varpi : ℂ))
    (h₂ : L.ω₂ = Complex.I * varpi) : L.g₂ = 4 := by
  rw [Sq.g₂_eq_of_square ⟨varpi_pos, h₁, h₂⟩, div_self varpi_pos.ne']
  norm_num
theorem g₃_eq_zero_of (L : PeriodPair) (h₁ : L.ω₁ = (varpi : ℂ))
    (h₂ : L.ω₂ = Complex.I * varpi) : L.g₃ = 0 :=
  g₃_eq_zero_of_square h₁ h₂
theorem g₂_isAlgebraic_of (L : PeriodPair) (h₁ : L.ω₁ = (varpi : ℂ))
    (h₂ : L.ω₂ = Complex.I * varpi) : IsAlgebraic ℚ L.g₂ := by
  rw [g₂_eq_four_of L h₁ h₂]
  simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (4 : ℚ)
end LSG.LemniscateIndep
end
end
-- GammaCMPeriods
section
open Complex PeriodPair LSG.Weierstrass
namespace LSG.CM
variable (L : PeriodPair) {α : ℂ}
structure IsLatUnit (L : PeriodPair) (α : ℂ) : Prop where
  ne : α ≠ 0
  mul_mem : ∀ x ∈ L.lattice, α * x ∈ L.lattice
  inv_mul_mem : ∀ x ∈ L.lattice, α⁻¹ * x ∈ L.lattice
noncomputable def latEquiv (h : IsLatUnit L α) : L.lattice ≃ L.lattice where
  toFun l := ⟨α * l, h.mul_mem _ l.property⟩
  invFun l := ⟨α⁻¹ * l, h.inv_mul_mem _ l.property⟩
  left_inv l := by ext; simp [← mul_assoc, inv_mul_cancel₀ h.ne]
  right_inv l := by ext; simp [← mul_assoc, mul_inv_cancel₀ h.ne]
lemma zetaSummand_mul (hα : α ≠ 0) (l z : ℂ) :
    zetaSummand (α * l) (α * z) = α⁻¹ * zetaSummand l z := by
  unfold zetaSummand
  rw [← mul_sub, mul_pow]
  simp only [mul_inv, div_eq_mul_inv]
  have : (α ^ 2)⁻¹ = α⁻¹ * α⁻¹ := by rw [sq, mul_inv]
  rw [this]
  field_simp
theorem zeta_mul (h : IsLatUnit L α) (z : ℂ) : zeta L (α * z) = α⁻¹ * zeta L z := by
  calc zeta L (α * z) = ∑' l : L.lattice, zetaSummand ((latEquiv L h l : L.lattice) : ℂ) (α * z) :=
        ((latEquiv L h).tsum_eq (fun l : L.lattice => zetaSummand (l : ℂ) (α * z))).symm
    _ = ∑' l : L.lattice, α⁻¹ * zetaSummand (l : ℂ) z := by
        congr 1 with l
        exact zetaSummand_mul h.ne _ _
    _ = α⁻¹ * zeta L z := tsum_mul_left
theorem weierstrassP_mul (h : IsLatUnit L α) (z : ℂ) :
    L.weierstrassP (α * z) = (α ^ 2)⁻¹ * L.weierstrassP z := by
  unfold PeriodPair.weierstrassP
  calc ∑' l : L.lattice, (1 / (α * z - l) ^ 2 - 1 / (l : ℂ) ^ 2)
      = ∑' l : L.lattice, (1 / (α * z - ((latEquiv L h l : L.lattice) : ℂ)) ^ 2 -
          1 / ((latEquiv L h l : L.lattice) : ℂ) ^ 2) :=
        ((latEquiv L h).tsum_eq (fun l : L.lattice => 1 / (α * z - l) ^ 2 - 1 / (l : ℂ) ^ 2)).symm
    _ = ∑' l : L.lattice, (α ^ 2)⁻¹ * (1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2) := by
        congr 1 with l
        change 1 / (α * z - α * l) ^ 2 - 1 / (α * l) ^ 2 = _
        rw [← mul_sub, mul_pow, mul_pow]
        simp only [one_div, mul_inv]
        ring
    _ = _ := tsum_mul_left
theorem eta_mul (h : IsLatUnit L α) {ω : ℂ} (hω : ω ∈ L.lattice) :
    eta L (α * ω) = α⁻¹ * eta L ω := by
  have ht (u : ℂ) (hu : u ∈ L.lattice) : zeta L u = eta L u := by
    have hz := zeta_add L hu 0
    have h0 := zeta_neg L 0
    rw [neg_zero] at h0
    rw [zero_add] at hz
    linear_combination hz + h0 / 2
  rw [← ht _ (h.mul_mem _ hω), ← ht ω hω, zeta_mul L h]
structure CMData (L : PeriodPair) (α : ℂ) : Prop where
  unit : IsLatUnit L α
  hω : L.ω₂ = α * L.ω₁
  conj_eq : starRingEnd ℂ α = α⁻¹
  im_pos : 0 < α.im
  alg : IsAlgebraic ℚ α
namespace CMData
variable {L} (hd : CMData L α)
include hd
lemma ω₁_ne : L.ω₁ ≠ 0 := by
  intro h
  exact ω₂_ne_zero L (by rw [hd.hω, h, mul_zero])
lemma ne_inv : α - α⁻¹ ≠ 0 := by
  rw [← hd.conj_eq, sub_ne_zero]
  intro h
  have := congrArg Complex.im h
  rw [Complex.conj_im] at this
  linarith [hd.im_pos]
lemma mem_lattice_iff {x : ℂ} : x ∈ L.lattice ↔ ∃ m n : ℤ, x = (m + n * α) * L.ω₁ := by
  rw [PeriodPair.mem_lattice, hd.hω]
  constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by ring⟩
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by ring⟩
lemma div_eq {x : ℂ} (hx : x ∈ L.lattice) : ∃ m n : ℤ, x / L.ω₁ = m + n * α := by
  obtain ⟨m, n, rfl⟩ := hd.mem_lattice_iff.mp hx
  exact ⟨m, n, by field_simp [hd.ω₁_ne]⟩
lemma isAlgebraic_div {x : ℂ} (hx : x ∈ L.lattice) : IsAlgebraic ℚ (x / L.ω₁) := by
  obtain ⟨m, n, h⟩ := hd.div_eq hx
  rw [h]
  exact (isAlgebraic_intCast m).add ((isAlgebraic_intCast n).mul hd.alg)
theorem eta_eq_conj {x : ℂ} (hx : x ∈ L.lattice) :
    eta L x = starRingEnd ℂ (x / L.ω₁) * eta L L.ω₁ := by
  obtain ⟨m, n, hmn⟩ := hd.mem_lattice_iff.mp hx
  have h1 : x / L.ω₁ = m + n * α := by rw [hmn]; field_simp [hd.ω₁_ne]
  have hx' : x = (m : ℂ) * L.ω₁ + (n : ℂ) * (α * L.ω₁) := by rw [hmn]; ring
  have hm : (m : ℂ) * L.ω₁ ∈ L.lattice := intCast_mul_mem L L.ω₁_mem_lattice m
  have hαω : α * L.ω₁ ∈ L.lattice := hd.unit.mul_mem _ L.ω₁_mem_lattice
  have hn : (n : ℂ) * (α * L.ω₁) ∈ L.lattice := intCast_mul_mem L hαω n
  rw [h1, hx', eta_add L hm hn, eta_zsmul L L.ω₁_mem_lattice, eta_zsmul L hαω,
    eta_mul L hd.unit L.ω₁_mem_lattice, map_add, map_mul, map_intCast, map_intCast,
    hd.conj_eq]
  ring
theorem eta_one_mul : eta L L.ω₁ * L.ω₁ * (α - α⁻¹) = 2 * Real.pi * I := by
  have hpos : 0 < (L.ω₂ / L.ω₁).im := by
    rw [hd.hω, mul_div_cancel_right₀ _ hd.ω₁_ne]; exact hd.im_pos
  have h := legendre_of_im_pos L hpos
  rw [hd.hω, eta_mul L hd.unit L.ω₁_mem_lattice] at h
  linear_combination h
lemma eta_one_ne : eta L L.ω₁ ≠ 0 := by
  intro h0
  have := hd.eta_one_mul
  rw [h0, zero_mul, zero_mul] at this
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  exact (mul_ne_zero (mul_ne_zero two_ne_zero hπ) I_ne_zero) this.symm
lemma lattice_smul_mem {x : ℂ} (hx : x ∈ L.lattice) : α * x ∈ L.lattice := hd.unit.mul_mem x hx
end CMData
end LSG.CM
open Complex Module Real PeriodPair LSG.Weierstrass LSG.CM
namespace GammaMeasure.CM
abbrev varpi := LSG.LemniscateIndep.varpi
theorem varpi_pos : 0 < varpi := LSG.LemniscateIndep.varpi_pos
noncomputable def omegaRho : ℝ := Real.Gamma (1 / 3) ^ 3 / (2 * π)
lemma varpi_ne_zero : varpi ≠ 0 := varpi_pos.ne'
noncomputable def etaLem (m n : ℤ) : ℂ := ((m : ℂ) - n * I) * (Real.pi / varpi)
lemma linearIndependent_varpi : LinearIndependent ℝ ![(varpi : ℂ), I * varpi] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [real_smul, add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, I_re,
        zero_mul, I_im, sub_self, mul_im, one_mul, zero_add, add_zero, zero_re,
        mul_eq_zero] at hre
  simp only [real_smul, add_im, mul_im, ofReal_re, ofReal_im, mul_zero, zero_mul,
        add_zero, I_re, I_im, one_mul, zero_add, mul_re, sub_self, zero_im, mul_eq_zero]
        at him
  exact ⟨by simpa [varpi_ne_zero] using hre, by simpa [varpi_ne_zero] using him⟩
noncomputable def lemniscatic : PeriodPair where
  ω₁ := varpi
  ω₂ := I * varpi
  indep := linearIndependent_varpi
lemma omegaRho_pos : 0 < omegaRho := by
  unfold omegaRho
  have h1 : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have h2 : (0 : ℝ) < 2 ^ ((4 : ℝ) / 3) := by positivity
  have h3 := Real.pi_pos
  positivity
noncomputable def r3 : ℂ := (Real.sqrt 3 : ℂ)
noncomputable def rho : ℂ := (-1 + I * r3) / 2
noncomputable def rhoBar : ℂ := (-1 - I * r3) / 2
lemma linearIndependent_rho : LinearIndependent ℝ ![(omegaRho : ℂ), rho * omegaRho] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have hO := omegaRho_pos
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  have e1 : (s • (omegaRho : ℂ) + t • (rho * omegaRho)).im = t * (Real.sqrt 3 / 2 * omegaRho) := by
    simp [rho, r3]
  have e2 : (s • (omegaRho : ℂ) + t • (rho * omegaRho)).re = s * omegaRho - t * (omegaRho / 2) := by
    simp [rho, r3]; ring
  rw [e1] at him; rw [e2] at hre
  simp only [Complex.zero_im, Complex.zero_re] at him hre
  have ht : t = 0 := by
    rcases mul_eq_zero.mp him with h1 | h1
    · exact h1
    · exfalso; have : 0 < Real.sqrt 3 / 2 * omegaRho := by positivity
      linarith
  subst ht
  refine ⟨?_, rfl⟩
  rcases mul_eq_zero.mp (by linarith : s * omegaRho = 0) with h1 | h1
  · exact h1
  · linarith
noncomputable def equianharmonic : PeriodPair where
  ω₁ := omegaRho
  ω₂ := rho * omegaRho
  indep := linearIndependent_rho
noncomputable def etaRho : ℂ := 2 * Real.pi / (r3 * omegaRho)
noncomputable def etaR (m n : ℤ) : ℂ := ((m : ℂ) + n * rhoBar) * etaRho
lemma varpi_ne_zero' : (varpi : ℂ) ≠ 0 := by exact_mod_cast varpi_ne_zero
lemma I_mul_mem_lem {x : ℂ} (hx : x ∈ lemniscatic.lattice) : I * x ∈ lemniscatic.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hx
  refine PeriodPair.mem_lattice.mpr ⟨-n, m, ?_⟩
  simp only [lemniscatic]; push_cast; ring_nf; rw [Complex.I_sq]; ring
lemma isAlgebraic_I : IsAlgebraic ℚ I :=
  ⟨Polynomial.X ^ 2 + Polynomial.C 1, (Polynomial.monic_X_pow_add_C 1 two_ne_zero).ne_zero,
    by simp⟩
lemma cmLem : CMData lemniscatic I where
  unit := ⟨I_ne_zero, fun x hx => I_mul_mem_lem hx, fun x hx => by
    rw [Complex.inv_I, neg_mul]; exact neg_mem (I_mul_mem_lem hx)⟩
  hω := rfl
  conj_eq := by rw [Complex.conj_I, Complex.inv_I]
  im_pos := by simp
  alg := isAlgebraic_I
theorem eta_varpi : eta lemniscatic lemniscatic.ω₁ = (Real.pi / varpi : ℝ) := by
  have h := cmLem.eta_one_mul
  rw [Complex.inv_I] at h
  have hv := varpi_ne_zero'
  change eta lemniscatic (varpi : ℂ) * (varpi : ℂ) * (I - -I) = _ at h
  change eta lemniscatic (varpi : ℂ) = _
  push_cast
  rw [eq_div_iff hv]
  linear_combination (-I / 2) * h + (eta lemniscatic (varpi : ℂ) * varpi - Real.pi) * I_sq
theorem eta_lem (m n : ℤ) :
    eta lemniscatic (m * lemniscatic.ω₁ + n * lemniscatic.ω₂) = etaLem m n := by
  have hx : (m : ℂ) * lemniscatic.ω₁ + n * lemniscatic.ω₂ ∈ lemniscatic.lattice :=
    PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩
  rw [cmLem.eta_eq_conj hx, eta_varpi]
  have hv := varpi_ne_zero'
  have : ((m : ℂ) * lemniscatic.ω₁ + n * lemniscatic.ω₂) / lemniscatic.ω₁ = m + n * I := by
    change ((m : ℂ) * varpi + n * (I * varpi)) / varpi = _
    field_simp
  rw [this, etaLem, map_add, map_mul, map_intCast, map_intCast, Complex.conj_I]
  push_cast
  ring
lemma omegaRho_ne_zero' : (omegaRho : ℂ) ≠ 0 := by exact_mod_cast omegaRho_pos.ne'
lemma r3_sq : r3 ^ 2 = 3 := by
  simp [r3, ← Complex.ofReal_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
lemma r3_ne_zero : r3 ≠ 0 := by
  intro h; have := r3_sq; rw [h] at this; norm_num at this
lemma rho_sq : rho ^ 2 = -1 - rho := by simp only [rho]; ring_nf; rw [Complex.I_sq, r3_sq]; ring
lemma rho_mul_mem {x : ℂ} (hx : x ∈ equianharmonic.lattice) : rho * x ∈ equianharmonic.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hx
  refine PeriodPair.mem_lattice.mpr ⟨-n, m - n, ?_⟩
  simp only [equianharmonic]; push_cast
  linear_combination (-(n : ℂ) * omegaRho) * rho_sq
lemma rho_ne_zero : rho ≠ 0 := by
  intro h; have := rho_sq; rw [h] at this; norm_num at this
lemma conj_r3 : starRingEnd ℂ r3 = r3 := by simp [r3, Complex.conj_ofReal]
lemma conj_rho : starRingEnd ℂ rho = rhoBar := by
  simp only [rho, rhoBar, map_div₀, map_add, map_neg, map_one, map_mul, Complex.conj_I,
    Complex.conj_ofNat, conj_r3]
  ring
lemma rho_inv : rho⁻¹ = rhoBar := by
  apply inv_eq_of_mul_eq_one_right
  simp only [rho, rhoBar]
  linear_combination (-(r3 ^ 2) / 4) * Complex.I_sq + (1 / 4 : ℂ) * r3_sq
lemma rhoBar_eq : rhoBar = -1 - rho := by simp only [rho, rhoBar]; ring
lemma cmRho : CMData equianharmonic rho where
  unit := ⟨rho_ne_zero, fun x hx => rho_mul_mem hx, fun x hx => by
    rw [rho_inv, rhoBar_eq, sub_mul, neg_mul, one_mul]
    exact sub_mem (neg_mem hx) (rho_mul_mem hx)⟩
  hω := rfl
  conj_eq := by rw [conj_rho, rho_inv]
  im_pos := by
    simp [rho, r3]
  alg := by
    refine ⟨Polynomial.X ^ 2 + Polynomial.X + Polynomial.C 1, ?_, ?_⟩
    · intro h
      have := congrArg (Polynomial.eval 0) h
      simp at this
    · simp only [map_add, map_pow, Polynomial.aeval_X, map_one]
      linear_combination rho_sq
theorem eta_omegaRho : eta equianharmonic equianharmonic.ω₁ = etaRho := by
  have h := cmRho.eta_one_mul
  rw [rho_inv] at h
  have hO := omegaRho_ne_zero'
  have hr := r3_ne_zero
  change eta equianharmonic (omegaRho : ℂ) * (omegaRho : ℂ) * (rho - rhoBar) = _ at h
  change eta equianharmonic (omegaRho : ℂ) = _
  have hd : rho - rhoBar = I * r3 := by simp only [rho, rhoBar]; ring
  rw [hd] at h
  rw [etaRho, eq_div_iff (mul_ne_zero hr hO)]
  linear_combination (-I) * h +
    (eta equianharmonic (omegaRho : ℂ) * (r3 * omegaRho) - 2 * Real.pi) * I_sq
theorem eta_rho (m n : ℤ) :
    eta equianharmonic (m * equianharmonic.ω₁ + n * equianharmonic.ω₂) = etaR m n := by
  have hx : (m : ℂ) * equianharmonic.ω₁ + n * equianharmonic.ω₂ ∈ equianharmonic.lattice :=
    PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩
  rw [cmRho.eta_eq_conj hx, eta_omegaRho]
  have hO := omegaRho_ne_zero'
  have : ((m : ℂ) * equianharmonic.ω₁ + n * equianharmonic.ω₂) / equianharmonic.ω₁ =
      m + n * rho := by
    change ((m : ℂ) * omegaRho + n * (rho * omegaRho)) / omegaRho = _
    field_simp
  rw [this, etaR, map_add, map_mul, map_intCast, map_intCast, conj_rho]
end GammaMeasure.CM
end
-- GammaHexIntegral
section
open Complex MeasureTheory Set Filter Topology
open scoped Real
namespace GammaMeasure.HexPeriod
open intervalIntegral in
private theorem integral_cpow_div_one_add_cpow (a b : ℂ) :
    ∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (a - 1) / (1 + (t : ℂ)) ^ (a + b) =
      betaIntegral a b := by
  set f : ℝ → ℝ := fun t => t / (1 + t) with hf
  set f' : ℝ → ℝ := fun t => 1 / (1 + t) ^ 2 with hf'
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f (f' t) (Set.Ioi 0) t := by
    intro t ht
    have h1 : 1 + t ≠ 0 := ne_of_gt (by linarith [Set.mem_Ioi.mp ht])
    have hd : HasDerivAt f (f' t) t := by
      have derivQ := (hasDerivAt_id t).div ((hasDerivAt_id t).const_add 1) h1
      convert! derivQ using 1 <;> first | rfl | (simp only [hf',id]; ring)
    exact hd.hasDerivWithinAt
  have hinj : Set.InjOn f (Set.Ioi 0) := by
    intro x hx y hy hxy
    have hx' : 1 + x ≠ 0 := ne_of_gt (by linarith [Set.mem_Ioi.mp hx])
    have hy' : 1 + y ≠ 0 := ne_of_gt (by linarith [Set.mem_Ioi.mp hy])
    simp only [hf] at hxy
    field_simp at hxy
    linarith
  have himage : f '' Set.Ioi 0 = Set.Ioo 0 1 := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht' : 0 < t := ht
      refine ⟨by positivity, ?_⟩
      rw [hf, div_lt_one (by linarith)]
      linarith
    · rintro ⟨h0, h1⟩
      refine ⟨u / (1 - u), div_pos h0 (by linarith), ?_⟩
      have : 1 - u ≠ 0 := ne_of_gt (by linarith)
      simp only [hf]
      field_simp
      ring
  have key := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun u : ℝ => (u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (b - 1))
  rw [himage] at key
  rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    key]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := ht
  have ht1 : 0 < 1 + t := by linarith
  have hft : 0 < f t := by simp only [hf]; positivity
  have hcpow (x : ℝ) (hx : 0 < x) (s : ℂ) :
      (x : ℂ) ^ s = Complex.exp (Real.log x * s) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ofReal_log hx.le]
  have hlogf : Real.log (f t) = Real.log t - Real.log (1 + t) := by
    simp only [hf]
    exact Real.log_div ht0.ne' ht1.ne'
  have h1f : 1 - f t = (1 + t)⁻¹ := by
    simp only [hf]
    field_simp
    ring
  have habs : |f' t| = Real.exp (-2 * Real.log (1 + t)) := by
    rw [abs_of_pos (by simp only [hf']; positivity),
      show -2 * Real.log (1 + t) = -(Real.log (1 + t) + Real.log (1 + t)) by ring,
      Real.exp_neg, Real.exp_add, Real.exp_log ht1]
    simp only [hf']
    ring
  have e2 : (1 + (t : ℂ)) ^ (a + b) = Complex.exp (Real.log (1 + t) * (a + b)) := by
    rw [← hcpow _ ht1]
    push_cast
    rfl
  have e4 : (1 - ((f t : ℝ) : ℂ)) ^ (b - 1) = Complex.exp (-Real.log (1 + t) * (b - 1)) := by
    rw [show (1 - ((f t : ℝ) : ℂ)) = ((1 - f t : ℝ) : ℂ) by push_cast; rfl,
      hcpow _ (by rw [h1f]; positivity), h1f, Real.log_inv]
    push_cast
    rfl
  rw [hcpow _ ht0, e2, hcpow _ hft, e4, habs, Complex.real_smul, Complex.ofReal_exp, hlogf,
    ← Complex.exp_sub, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring
private lemma gamma_half_sixth_div :
    Real.Gamma (1 / 2) * Real.Gamma (1 / 6) / Real.Gamma (2 / 3) =
      3 * (2 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (1 / 3) ^ 3 / (4 * π) := by
  have hdup := Real.Gamma_mul_Gamma_add_half (1 / 6)
  have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 3)
  rw [show (1 : ℝ) / 6 + 1 / 2 = 2 / 3 by norm_num, show (2 : ℝ) * (1 / 6) = 1 / 3 by norm_num,
    show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at hdup
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, show π * (1 / 3) = π / 3 by ring,
    Real.sin_pi_div_three] at hrefl
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqπ : Real.sqrt π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  have hg23 : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hg13 : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  rw [Real.Gamma_one_half_eq, div_eq_div_iff hg23.ne' (by positivity)]
  have hπ := Real.pi_pos
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have hG : Real.Gamma (2 / 3) * (Real.sqrt 3 * Real.Gamma (1 / 3)) = 2 * π := by
    field_simp at hrefl
    linear_combination hrefl
  have h6 : Real.Gamma (1 / 6) * Real.Gamma (2 / 3) =
      Real.Gamma (1 / 3) * 2 ^ (2 / 3 : ℝ) * Real.sqrt π := hdup
  apply mul_right_cancel₀ hg23.ne'
  linear_combination 4 * π * Real.sqrt π * h6 +
    4 * π * Real.Gamma (1 / 3) * (2 : ℝ) ^ (2 / 3 : ℝ) * hsqπ -
    (2 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (1 / 3) *
      (Real.Gamma (2 / 3) * (Real.sqrt 3 * Real.Gamma (1 / 3)) + 2 * π) * hG +
    (2 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (1 / 3) ^ 3 * Real.Gamma (2 / 3) ^ 2 * hsq3
private lemma integral_Ioi_rpow_mul_one_add_rpow :
    ∫ y in Ioi (0 : ℝ), y ^ (-(1 / 2) : ℝ) * (1 + y) ^ (-(2 / 3) : ℝ) =
      Real.Gamma (1 / 2) * Real.Gamma (1 / 6) / Real.Gamma (2 / 3) := by
  have h := integral_cpow_div_one_add_cpow (1 / 2) (1 / 6)
  have hB := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := 1 / 2) (t := 1 / 6) (by norm_num)
    (by norm_num)
  have hcongr :
      ∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((1 / 2 : ℂ) - 1) / (1 + (t : ℂ)) ^ ((1 / 2 : ℂ) + 1 / 6)
      = ∫ t : ℝ in Ioi 0, ((t ^ (-(1 / 2) : ℝ) * (1 + t) ^ (-(2 / 3) : ℝ) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : (0 : ℝ) ≤ t := le_of_lt ht
    have h1 : (0 : ℝ) ≤ 1 + t := by linarith
    rw [show (1 / 2 : ℂ) - 1 = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) + 1 / 6 = ((2 / 3 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow ht', show (1 : ℂ) + t = ((1 + t : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow h1, Real.rpow_neg h1, ← div_eq_mul_inv]
    push_cast; ring
  rw [hcongr, integral_complex_ofReal] at h
  have hG : betaIntegral (1 / 2) (1 / 6) =
      ((Real.Gamma (1 / 2) * Real.Gamma (1 / 6) / Real.Gamma (2 / 3) : ℝ) : ℂ) := by
    have hg : Complex.Gamma (1 / 2 + 1 / 6) ≠ 0 := by
      rw [show (1 / 2 + 1 / 6 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
      exact_mod_cast (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)).ne'
    have hB' : betaIntegral (1 / 2) (1 / 6) =
        Complex.Gamma (1 / 2) * Complex.Gamma (1 / 6) / Complex.Gamma (1 / 2 + 1 / 6) := by
      rw [eq_div_iff hg, mul_comm]; exact hB.symm
    rw [hB']
    rw [show (1 / 2 + 1 / 6 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      show (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) by push_cast; ring]
    simp only [Complex.Gamma_ofReal]
    push_cast; ring
  rw [hG] at h
  exact_mod_cast h
private lemma integral_Ioi_one_div_sqrt_cube_sub {c : ℝ} (hc : 0 < c) :
    ∫ u in Ioi c, 1 / Real.sqrt (u ^ 3 - c ^ 3) =
      1 / (3 * Real.sqrt c) * (Real.Gamma (1 / 2) * Real.Gamma (1 / 6) / Real.Gamma (2 / 3)) := by
  set φ : ℝ → ℝ := fun y => c * (1 + y) ^ ((3 : ℝ)⁻¹) with hφ
  set φ' : ℝ → ℝ := fun y => c * (1 * (3 : ℝ)⁻¹ * (1 + y) ^ ((3 : ℝ)⁻¹ - 1)) with hφ'
  have hcube : ∀ y : ℝ, 0 ≤ 1 + y → ((1 + y) ^ ((3 : ℝ)⁻¹)) ^ 3 = 1 + y := fun y hy => by
    simpa using Real.rpow_inv_natCast_pow hy (n := 3) (by norm_num)
  have hderiv : ∀ y ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' y) (Ioi 0) y := by
    intro y hy
    have hy' : (0 : ℝ) < 1 + y := by have := mem_Ioi.mp hy; linarith
    exact ((((hasDerivAt_id y).const_add 1).rpow_const (Or.inl hy'.ne')).const_mul c)
      |>.hasDerivWithinAt
  have hinj : InjOn φ (Ioi 0) := by
    intro x hx y hy hxy
    have h1 := congrArg (fun w => (w / c) ^ 3) hxy
    simp only [hφ, mul_div_cancel_left₀ _ hc.ne'] at h1
    rw [hcube x (by have := mem_Ioi.mp hx; linarith),
      hcube y (by have := mem_Ioi.mp hy; linarith)] at h1
    linarith
  have himg : φ '' Ioi 0 = Ioi c := by
    ext u
    constructor
    · rintro ⟨y, hy, rfl⟩
      have : 1 < (1 + y) ^ ((3 : ℝ)⁻¹) :=
        Real.one_lt_rpow (by have := mem_Ioi.mp hy; linarith) (by norm_num)
      change c < c * (1 + y) ^ ((3 : ℝ)⁻¹)
      nlinarith
    · intro hu
      have hu' : c < u := hu
      refine ⟨(u / c) ^ 3 - 1, ?_, ?_⟩
      · have : 1 < u / c := (one_lt_div hc).mpr hu'
        change 0 < (u / c) ^ 3 - 1
        nlinarith [one_lt_pow₀ this (by norm_num : (3 : ℕ) ≠ 0)]
      · change c * (1 + ((u / c) ^ 3 - 1)) ^ ((3 : ℝ)⁻¹) = u
        rw [show 1 + ((u / c) ^ 3 - 1) = (u / c) ^ 3 by ring]
        have := Real.pow_rpow_inv_natCast (x := u / c) (n := 3) (div_pos (hc.trans hu') hc).le
          (by norm_num)
        simp only [Nat.cast_ofNat] at this
        rw [this]; field_simp
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  rw [← integral_Ioi_rpow_mul_one_add_rpow, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy0 : (0 : ℝ) < y := hy
  have hy1 : (0 : ℝ) < 1 + y := by linarith
  have h3 : φ y ^ 3 - c ^ 3 = c ^ 3 * y := by
    simp only [hφ]; rw [mul_pow, hcube y hy1.le]; ring
  simp only [smul_eq_mul]
  rw [h3, Real.sqrt_mul (by positivity), show c ^ 3 = c ^ 2 * c by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]
  simp only [hφ']
  rw [show (3 : ℝ)⁻¹ - 1 = -(2 / 3) by norm_num, Real.rpow_neg hy1.le,
    abs_of_pos (by positivity), Real.rpow_neg hy0.le, ← Real.sqrt_eq_rpow]
  have := Real.sqrt_pos.mpr hc
  have := Real.sqrt_pos.mpr hy0
  field_simp
theorem integral_Ioi_one_div_sqrt_cube_sub_eq {c : ℝ} (hc : 0 < c) :
    ∫ u in Ioi c, 1 / Real.sqrt (u ^ 3 - c ^ 3) =
      (2 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (1 / 3) ^ 3 / (4 * π * Real.sqrt c) := by
  rw [integral_Ioi_one_div_sqrt_cube_sub hc, gamma_half_sixth_div]
  have := Real.sqrt_pos.mpr hc
  field_simp
end GammaMeasure.HexPeriod
end
-- GammaHexLattice
section
open Complex PeriodPair MeasureTheory Set Filter Topology LSG.Weierstrass
open scoped Real ComplexConjugate
namespace GammaMeasure.HexPeriod
structure HalfPeriods where
  ω₁ : ℂ
  ω₃ : ℂ
  ω₁_ne_zero : ω₁ ≠ 0
  im_div_pos : 0 < (ω₃ / ω₁).im
namespace HalfPeriods
variable (H : HalfPeriods)
def ω₂ : ℂ := -H.ω₁ - H.ω₃
theorem linearIndependent_two_mul :
    LinearIndependent ℝ ![2 * H.ω₁, 2 * H.ω₃] := by
  refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
  have h1 := H.ω₁_ne_zero
  have key : (s : ℂ) + t * (H.ω₃ / H.ω₁) = 0 := by
    have : (2 * H.ω₁) * ((s : ℂ) + t * (H.ω₃ / H.ω₁)) = 0 := by
      rw [← hst]; simp only [Complex.real_smul]; field_simp
    simpa [h1] using this
  have hi := congrArg Complex.im key
  simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add,
    Complex.zero_im] at hi
  have ht : t = 0 := by
    rcases mul_eq_zero.mp hi with h | h
    · exact h
    · exact absurd h (ne_of_gt H.im_div_pos)
  subst ht
  simpa using key
def periodPair : PeriodPair := ⟨2 * H.ω₁, 2 * H.ω₃, H.linearIndependent_two_mul⟩
@[simp] theorem periodPair_ω₁ : H.periodPair.ω₁ = 2 * H.ω₁ := rfl
@[simp] theorem periodPair_ω₂ : H.periodPair.ω₂ = 2 * H.ω₃ := rfl
abbrev lattice : Submodule ℤ ℂ := H.periodPair.lattice
def halfPeriod : ℕ → ℂ
  | 1 => H.ω₁
  | 2 => H.ω₂
  | 3 => H.ω₃
  | _ => 0
@[simp] theorem halfPeriod_one : H.halfPeriod 1 = H.ω₁ := rfl
@[simp] theorem halfPeriod_two : H.halfPeriod 2 = H.ω₂ := rfl
@[simp] theorem halfPeriod_three : H.halfPeriod 3 = H.ω₃ := rfl
abbrev weierstrassP (z : ℂ) : ℂ := ℘[H.periodPair] z
abbrev derivWeierstrassP (z : ℂ) : ℂ := ℘'[H.periodPair] z
abbrev g₂ : ℂ := H.periodPair.g₂
abbrev g₃ : ℂ := H.periodPair.g₃
def e (j : ℕ) : ℂ := H.weierstrassP (H.halfPeriod j)
theorem mem_lattice_iff {z : ℂ} : z ∈ H.lattice ↔ ∃ m n : ℤ, z = 2 * m * H.ω₁ + 2 * n * H.ω₃ := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by simp; ring⟩
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by simp; ring⟩
theorem two_mul_ω₁_mem : 2 * H.ω₁ ∈ H.lattice := H.periodPair.ω₁_mem_lattice
theorem two_mul_ω₃_mem : 2 * H.ω₃ ∈ H.lattice := H.periodPair.ω₂_mem_lattice
theorem two_mul_ω₂_mem : 2 * H.ω₂ ∈ H.lattice := by
  have : 2 * H.ω₂ = -(2 * H.ω₁) - 2 * H.ω₃ := by simp [ω₂]; ring
  rw [this]
  exact sub_mem (neg_mem H.two_mul_ω₁_mem) H.two_mul_ω₃_mem
theorem two_mul_halfPeriod_mem {j : ℕ} (hj : j ∈ ({1, 2, 3} : Finset ℕ)) :
    2 * H.halfPeriod j ∈ H.lattice := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl
  exacts [H.two_mul_ω₁_mem, H.two_mul_ω₂_mem, H.two_mul_ω₃_mem]
theorem halfPeriod_notMem {j : ℕ} (hj : j ∈ ({1, 2, 3} : Finset ℕ)) :
    H.halfPeriod j ∉ H.lattice := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl
  · simpa using H.periodPair.ω₁_div_two_notMem_lattice
  · intro h
    have h' : ((-1 / 2 : ℚ) : ℂ) * H.periodPair.ω₁ + ((-1 / 2 : ℚ) : ℂ) * H.periodPair.ω₂ ∈
        H.periodPair.lattice := by
      convert h using 1; simp [ω₂]; ring
    have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice).mp h'
    norm_num at this
  · simpa using H.periodPair.ω₂_div_two_notMem_lattice
theorem weierstrassP_add_two_mul_halfPeriod (z : ℂ) {j : ℕ}
    (hj : j ∈ ({1, 2, 3} : Finset ℕ)) :
    H.weierstrassP (z + 2 * H.halfPeriod j) = H.weierstrassP z :=
  H.periodPair.weierstrassP_add_coe z ⟨_, H.two_mul_halfPeriod_mem hj⟩
theorem derivWeierstrassP_halfPeriod {j : ℕ} (hj : j ∈ ({1, 2, 3} : Finset ℕ)) :
    H.derivWeierstrassP (H.halfPeriod j) = 0 := by
  have h1 := H.periodPair.derivWeierstrassP_add_coe (-H.halfPeriod j)
    ⟨_, H.two_mul_halfPeriod_mem hj⟩
  have h2 := H.periodPair.derivWeierstrassP_neg (H.halfPeriod j)
  simp only at h1
  rw [show -H.halfPeriod j + 2 * H.halfPeriod j = H.halfPeriod j by ring, h2] at h1
  exact CharZero.eq_neg_self_iff.mp h1
theorem e_root_cubic {j : ℕ} (hj : j ∈ ({1, 2, 3} : Finset ℕ)) :
    4 * H.e j ^ 3 - H.g₂ * H.e j - H.g₃ = 0 := by
  have h := H.periodPair.derivWeierstrassP_sq (H.halfPeriod j) (H.halfPeriod_notMem hj)
  have h0 := H.derivWeierstrassP_halfPeriod hj
  simp only [HalfPeriods.derivWeierstrassP] at h0
  rw [h0] at h
  simp only [e, HalfPeriods.weierstrassP]
  linear_combination -h
private lemma e_ne_of_halfPeriod_add_not_mem {j k : ℕ} (hj : j ∈ ({1, 2, 3} : Finset ℕ))
    (hk : k ∈ ({1, 2, 3} : Finset ℕ))
    (hjk : H.halfPeriod k + H.halfPeriod j ∉ H.lattice) : H.e k ≠ H.e j :=
  by
    intro he
    rcases (weierstrassP_eq_iff H.periodPair (H.halfPeriod_notMem hj)
      (H.halfPeriod_notMem hk)).mp he with hm | hm
    · have := add_mem hm (H.two_mul_halfPeriod_mem hj)
      exact hjk (by convert this using 1; ring)
    · exact hjk hm
theorem e_distinct : H.e 1 ≠ H.e 2 ∧ H.e 2 ≠ H.e 3 ∧ H.e 1 ≠ H.e 3 := by
  have hneg : ∀ j ∈ ({1, 2, 3} : Finset ℕ), -H.halfPeriod j ∉ H.lattice := fun j hj h =>
    H.halfPeriod_notMem hj (by simpa using neg_mem h)
  refine ⟨H.e_ne_of_halfPeriod_add_not_mem (j := 2) (k := 1) (by simp) (by simp) ?_,
    H.e_ne_of_halfPeriod_add_not_mem (j := 3) (k := 2) (by simp) (by simp) ?_,
    H.e_ne_of_halfPeriod_add_not_mem (j := 3) (k := 1) (by simp) (by simp) ?_⟩
  · rw [show H.halfPeriod 1 + H.halfPeriod 2 = -H.halfPeriod 3 by simp [ω₂]; ring]
    exact hneg 3 (by simp)
  · rw [show H.halfPeriod 2 + H.halfPeriod 3 = -H.halfPeriod 1 by simp [ω₂]]
    exact hneg 1 (by simp)
  · rw [show H.halfPeriod 1 + H.halfPeriod 3 = -H.halfPeriod 2 by simp [ω₂]; ring]
    exact hneg 2 (by simp)
theorem e_sum : H.e 1 + H.e 2 + H.e 3 = 0 := by
  obtain ⟨h12, h23, h13⟩ := H.e_distinct
  have r1 := H.e_root_cubic (j := 1) (by simp)
  have r2 := H.e_root_cubic (j := 2) (by simp)
  have r3 := H.e_root_cubic (j := 3) (by simp)
  have a12 : 4 * (H.e 1 ^ 2 + H.e 1 * H.e 2 + H.e 2 ^ 2) = H.g₂ := by
    have : (H.e 1 - H.e 2) * (4 * (H.e 1 ^ 2 + H.e 1 * H.e 2 + H.e 2 ^ 2) - H.g₂) = 0 := by
      linear_combination r1 - r2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) h12
    · linear_combination h
  have a13 : 4 * (H.e 1 ^ 2 + H.e 1 * H.e 3 + H.e 3 ^ 2) = H.g₂ := by
    have : (H.e 1 - H.e 3) * (4 * (H.e 1 ^ 2 + H.e 1 * H.e 3 + H.e 3 ^ 2) - H.g₂) = 0 := by
      linear_combination r1 - r3
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) h13
    · linear_combination h
  have : (H.e 2 - H.e 3) * (4 * (H.e 1 + H.e 2 + H.e 3)) = 0 := by
    linear_combination a12 - a13
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (sub_eq_zero.mp h) h23
  · linear_combination h / 4
private lemma four_mul_e_sq_add_eq_g₂ : 4 * (H.e 1 ^ 2 + H.e 1 * H.e 2 + H.e 2 ^ 2) = H.g₂ := by
  obtain ⟨h12, -, -⟩ := H.e_distinct
  have r1 := H.e_root_cubic (j := 1) (by simp)
  have r2 := H.e_root_cubic (j := 2) (by simp)
  have : (H.e 1 - H.e 2) * (4 * (H.e 1 ^ 2 + H.e 1 * H.e 2 + H.e 2 ^ 2) - H.g₂) = 0 := by
    linear_combination r1 - r2
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (sub_eq_zero.mp h) h12
  · linear_combination h
theorem g₂_eq_e : H.g₂ = 2 * (H.e 1 ^ 2 + H.e 2 ^ 2 + H.e 3 ^ 2) ∧
    H.g₂ = -4 * (H.e 2 * H.e 3 + H.e 3 * H.e 1 + H.e 1 * H.e 2) := by
  have hs := H.e_sum
  have hg := H.four_mul_e_sq_add_eq_g₂
  have h3 : H.e 3 = -H.e 1 - H.e 2 := by linear_combination hs
  rw [h3] at ⊢
  constructor <;> linear_combination -hg
theorem g₃_eq_e : H.g₃ = 4 * H.e 1 * H.e 2 * H.e 3 ∧
    H.g₃ = 4 / 3 * (H.e 1 ^ 3 + H.e 2 ^ 3 + H.e 3 ^ 3) := by
  have hs := H.e_sum
  have hg := H.four_mul_e_sq_add_eq_g₂
  have r1 := H.e_root_cubic (j := 1) (by simp)
  have h3 : H.e 3 = -H.e 1 - H.e 2 := by linear_combination hs
  rw [h3]
  constructor
  · linear_combination -r1 + H.e 1 * hg
  · linear_combination -r1 + H.e 1 * hg
theorem cubic_eq_mul (x : ℂ) :
    4 * x ^ 3 - H.g₂ * x - H.g₃ = 4 * (x - H.e 1) * (x - H.e 2) * (x - H.e 3) := by
  have hs := H.e_sum
  have h2 := (H.g₂_eq_e).2
  have h3 := (H.g₃_eq_e).1
  rw [h2, h3]
  linear_combination (4 * x ^ 2) * hs
theorem derivWeierstrassP_sq_eq_prod {z : ℂ} (hz : z ∉ H.lattice) :
    H.derivWeierstrassP z ^ 2 = 4 * (H.weierstrassP z - H.e 1) *
      (H.weierstrassP z - H.e 2) * (H.weierstrassP z - H.e 3) := by
  rw [H.periodPair.derivWeierstrassP_sq z hz, H.cubic_eq_mul]
def IsEquianharmonic : Prop :=
  H.ω₁.im = 0 ∧ 0 < H.ω₁.re ∧ H.ω₃ = cexp (π * I / 3) * H.ω₁
theorem exp_pi_I_div_three_eq : cexp (π * I / 3) = (1 + Real.sqrt 3 * I) / 2 := by
  rw [show (π : ℂ) * I / 3 = ((π / 3 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring
theorem weierstrassP_mul_of_lattice_invariant (c : ℂ) (hc : c ≠ 0)
    (hinv : ∀ z, z ∈ H.lattice ↔ z / c ∈ H.lattice) (z : ℂ) :
    H.weierstrassP (c * z) = c⁻¹ ^ 2 * H.weierstrassP z := by
  have h : LSG.CM.IsLatUnit H.periodPair c := ⟨hc,
    fun w hw ↦ (hinv _).2 (by simpa [hc] using hw),
    fun w hw ↦ by simpa [div_eq_inv_mul] using (hinv w).1 hw⟩
  simpa [inv_pow] using LSG.CM.weierstrassP_mul _ h z
theorem weierstrassP_real (hinv : ∀ z, z ∈ H.lattice → conj z ∈ H.lattice) (t : ℝ) :
    (H.weierstrassP t).im = 0 := by
  let e : H.lattice ≃ H.lattice := {
    toFun := fun z ↦ ⟨conj z, hinv z z.property⟩
    invFun := fun z ↦ ⟨conj z, hinv z z.property⟩
    left_inv := fun z ↦ Subtype.ext (by simp)
    right_inv := fun z ↦ Subtype.ext (by simp) }
  apply Complex.conj_eq_iff_im.mp
  change conj (∑' w : H.lattice, (1 / ((t : ℂ) - w) ^ 2 - 1 / (w : ℂ) ^ 2)) = _
  rw [Complex.conj_tsum]
  simp only [map_sub, map_div₀, map_one, map_pow, conj_ofReal]
  exact e.tsum_eq (fun w : H.lattice ↦ 1 / ((t : ℂ) - w) ^ 2 - 1 / (w : ℂ) ^ 2)
theorem hasDerivAt_re_weierstrassP_comp {γ : ℝ → ℂ} {v : ℂ} (hv : ‖v‖ = 1)
    (hγ : ∀ t, HasDerivAt γ v t) {α β : ℝ}
    (hL : ∀ t ∈ Ioo α β, γ t ∉ H.lattice ∧ 2 * γ t ∉ H.lattice)
    (hR : ∀ t ∈ Ioo α β, (H.weierstrassP (γ t)).im = 0) {t : ℝ} (ht : t ∈ Ioo α β) :
    HasDerivAt (fun s => (H.weierstrassP (γ s)).re) (H.derivWeierstrassP (γ t) * v).re t ∧
      (H.derivWeierstrassP (γ t) * v).re ≠ 0 ∧
      |(H.derivWeierstrassP (γ t) * v).re| = 2 * Real.sqrt
        ‖(H.weierstrassP (γ t) - H.e 1) * (H.weierstrassP (γ t) - H.e 2) *
          (H.weierstrassP (γ t) - H.e 3)‖ := by
  obtain ⟨h1, h2⟩ := hL t ht
  have hF : HasDerivAt (fun s => H.weierstrassP (γ s)) (H.derivWeierstrassP (γ t) * v) t :=
    (hasDerivAt_weierstrassP H.periodPair h1).comp t (hγ t)
  set D := H.derivWeierstrassP (γ t) * v with hD
  have hre : HasDerivAt (fun s => (H.weierstrassP (γ s)).re) D.re t := by
    exact (Complex.reCLM.hasFDerivAt).comp_hasDerivAt t hF
  have him : HasDerivAt (fun s => (H.weierstrassP (γ s)).im) D.im t := by
    exact (Complex.imCLM.hasFDerivAt).comp_hasDerivAt t hF
  have him0 : D.im = 0 := by
    have hc : HasDerivAt (fun s => (H.weierstrassP (γ s)).im) 0 t := by
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using hR s hs
    exact him.unique hc
  have hnorm : ‖D‖ = |D.re| := (Complex.abs_re_eq_norm.mpr him0).symm
  have hP : H.derivWeierstrassP (γ t) ≠ 0 :=
    derivWeierstrassP_ne_zero H.periodPair h2
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have hD0 : D ≠ 0 := mul_ne_zero hP hv0
  refine ⟨hre, ?_, ?_⟩
  · intro h0; apply hD0; rw [← norm_eq_zero, hnorm, h0, abs_zero]
  · have hsq := H.derivWeierstrassP_sq_eq_prod h1
    have hn : |D.re| ^ 2 = 4 * ‖(H.weierstrassP (γ t) - H.e 1) *
        (H.weierstrassP (γ t) - H.e 2) * (H.weierstrassP (γ t) - H.e 3)‖ := by
      rw [← hnorm, hD, norm_mul, hv, mul_one, ← norm_pow, hsq,
        show ∀ x y z : ℂ, 4 * x * y * z = 4 * (x * y * z) by intros; ring, norm_mul]
      norm_num
    rw [← Real.sqrt_sq (abs_nonneg D.re), hn, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
theorem continuousAt_re_weierstrassP_comp {γ : ℝ → ℂ} {v : ℂ} (hγ : ∀ t, HasDerivAt γ v t)
    {t : ℝ} (ht : γ t ∉ H.lattice) : ContinuousAt (fun s => (H.weierstrassP (γ s)).re) t :=
  Complex.continuous_re.continuousAt.comp
    ((hasDerivAt_weierstrassP H.periodPair ht).comp t (hγ t)).continuousAt
end HalfPeriods
theorem tendsto_re_weierstrassP_ofReal_nhdsGT_zero (L : PeriodPair) :
    Tendsto (fun t : ℝ => (℘[L] (t : ℂ)).re) (𝓝[>] 0) atTop := by
  have hg : ContinuousAt (fun x : ℂ ↦ ℘[L] x - 1 / (x - 0) ^ 2) 0 := by
    simp_rw [sub_zero, weierstrassP_eq_except_zero L, add_sub_cancel_right]
    exact continuousAt_weierstrassPExcept_zero L
  have h1 : ContinuousAt (fun t : ℝ => ℘[L] t - 1 / ((t : ℂ) - 0) ^ 2) 0 :=
    hg.comp_of_eq Complex.continuous_ofReal.continuousAt (by simp)
  obtain ⟨C, hgc⟩ : ∃ C, Tendsto (fun t : ℝ => (℘[L] t - 1 / ((t : ℂ) - 0) ^ 2).re)
      (𝓝[>] 0) (𝓝 C) :=
    ⟨_, (Complex.continuous_re.continuousAt.comp h1).tendsto.mono_left nhdsWithin_le_nhds⟩
  have hinf : Tendsto (fun t : ℝ => (t ^ 2)⁻¹) (𝓝[>] 0) atTop := by
    have := (tendsto_pow_atTop (two_ne_zero)).comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
    simpa [Function.comp_def, inv_pow] using this
  refine (hinf.atTop_add hgc).congr' ?_
  filter_upwards with t
  have : (1 / ((t : ℂ) - 0) ^ 2) = (((t ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  simp only [this, sub_re, ofReal_re]
  ring
end GammaMeasure.HexPeriod
end
-- GammaHexPeriod
section
namespace GammaMeasure.HexPeriod
open Set Filter Topology
theorem injOn_Icc_of_hasDerivAt_ne_zero {f f' : ℝ → ℝ} {α β : ℝ} (hc : ContinuousOn f (Icc α β))
    (hd : ∀ t ∈ Ioo α β, HasDerivAt f (f' t) t) (hne : ∀ t ∈ Ioo α β, f' t ≠ 0) :
    InjOn f (Icc α β) := by
  have key : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, x < y → f x ≠ f y := by
    intro x hx y hy hxy hfxy
    obtain ⟨c, hc', hc0⟩ := exists_hasDerivAt_eq_zero hxy (hc.mono (Icc_subset_Icc hx.1 hy.2))
      hfxy (fun t ht => hd t ⟨hx.1.trans_lt ht.1, ht.2.trans_le hy.2⟩)
    exact hne c ⟨hx.1.trans_lt hc'.1, hc'.2.trans_le hy.2⟩ hc0
  intro x hx y hy hxy
  by_contra hne'
  rcases lt_or_gt_of_ne hne' with h | h
  · exact key x hx y hy h hxy
  · exact key y hy x hx h hxy.symm
theorem image_Ioo_of_strictAntiOn_Icc {f : ℝ → ℝ} {lo hi y : ℝ}
    (hc : ContinuousOn f (Icc lo hi)) (ha : StrictAntiOn f (Icc lo hi)) (hy : y ∈ Icc lo hi) :
    f '' Ioo lo y = Ioo (f y) (f lo) := by
  have hlo : lo ∈ Icc lo hi := ⟨le_rfl, hy.1.trans hy.2⟩
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    have htI : t ∈ Icc lo hi := ⟨ht.1.le, ht.2.le.trans hy.2⟩
    exact ⟨ha htI hy ht.2, ha hlo htI ht.1⟩
  · intro hu
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc' hy.1 (hc.mono (Icc_subset_Icc le_rfl hy.2))
      ⟨hu.1.le, hu.2.le⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
    · rintro rfl; exact hu.2.ne rfl
    · rintro rfl; exact hu.1.ne' rfl
theorem image_Ioo_of_strictMonoOn_Icc {f : ℝ → ℝ} {lo hi y : ℝ}
    (hc : ContinuousOn f (Icc lo hi)) (ha : StrictMonoOn f (Icc lo hi)) (hy : y ∈ Icc lo hi) :
    f '' Ioo lo y = Ioo (f lo) (f y) := by
  have hlo : lo ∈ Icc lo hi := ⟨le_rfl, hy.1.trans hy.2⟩
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    have htI : t ∈ Icc lo hi := ⟨ht.1.le, ht.2.le.trans hy.2⟩
    exact ⟨ha hlo htI ht.1, ha htI hy ht.2⟩
  · intro hu
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hy.1 (hc.mono (Icc_subset_Icc le_rfl hy.2))
      ⟨hu.1.le, hu.2.le⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
    · rintro rfl; exact hu.1.ne rfl
    · rintro rfl; exact hu.2.ne rfl
theorem strictAntiOn_Ioc_of_tendsto_atTop {f f' : ℝ → ℝ} {c : ℝ}
    (hcont : ∀ t ∈ Ioc 0 c, ContinuousAt f t) (hd : ∀ t ∈ Ioo 0 c, HasDerivAt f (f' t) t)
    (hne : ∀ t ∈ Ioo 0 c, f' t ≠ 0) (hlim : Tendsto f (𝓝[>] 0) atTop) :
    StrictAntiOn f (Ioc 0 c) ∧ ∀ x ∈ Ioc 0 c, f '' Ioo 0 x = Ioi (f x) := by
  have hanti : ∀ ε ∈ Ioo 0 c, f c ≤ f ε → StrictAntiOn f (Icc ε c) := by
    intro ε hε hfε
    have hcI : ContinuousOn f (Icc ε c) := fun t ht =>
      (hcont t ⟨hε.1.trans_le ht.1, ht.2⟩).continuousWithinAt
    exact hcI.strictAntiOn_of_injOn_Icc hε.2.le hfε (injOn_Icc_of_hasDerivAt_ne_zero hcI
      (fun t ht => hd t ⟨hε.1.trans ht.1, ht.2⟩) (fun t ht => hne t ⟨hε.1.trans ht.1, ht.2⟩))
  have hsmall : ∀ M : ℝ, ∀ s > 0, ∃ ε ∈ Ioo 0 s, M < f ε := by
    intro M s hs
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), M < f t := hlim.eventually (eventually_gt_atTop M)
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 s := Ioo_mem_nhdsGT hs
    obtain ⟨ε, h1, h2⟩ := (h1.and h2).exists
    exact ⟨ε, h2, h1⟩
  have hSA : StrictAntiOn f (Ioc 0 c) := by
    intro s hs t ht hst
    obtain ⟨ε, hε, hfε⟩ := hsmall (f c) s hs.1
    have hεc : ε ∈ Ioo 0 c := ⟨hε.1, hε.2.trans_le hs.2⟩
    exact hanti ε hεc hfε.le ⟨hε.2.le, hs.2⟩ ⟨hε.2.le.trans hst.le, ht.2⟩ hst
  refine ⟨hSA, fun x hx => ?_⟩
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact hSA ⟨ht.1, ht.2.le.trans hx.2⟩ hx ht.2
  · intro hu
    obtain ⟨ε, hε, hfε⟩ := hsmall u x hx.1
    have hcI : ContinuousOn f (Icc ε x) := fun t ht =>
      (hcont t ⟨hε.1.trans_le ht.1, ht.2.trans hx.2⟩).continuousWithinAt
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc' hε.2.le hcI ⟨(mem_Ioi.mp hu).le, hfε.le⟩
    refine ⟨t, ⟨hε.1.trans_le ht.1, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
    rintro rfl; exact (mem_Ioi.mp hu).ne rfl
open Set
open MeasureTheory
theorem integral_image_one_div_sqrt {s : Set ℝ} (hs : MeasurableSet s) {f f' Q : ℝ → ℝ}
    (hf : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x) (hinj : InjOn f s)
    (hQ : ∀ x ∈ s, 0 < Q (f x)) (hd : ∀ x ∈ s, |f' x| = 2 * Real.sqrt (Q (f x))) :
    ∫ u in f '' s, 1 / Real.sqrt (Q u) = 2 * volume.real s := by
  rw [integral_image_eq_integral_abs_deriv_smul hs hf hinj]
  rw [setIntegral_congr_fun hs (g := fun _ => (2 : ℝ)) (fun x hx => ?_)]
  · rw [setIntegral_const, smul_eq_mul, mul_comm]
  · have := Real.sqrt_pos.mpr (hQ x hx)
    simp only [smul_eq_mul]
    rw [hd x hx]
    field_simp
open Complex PeriodPair MeasureTheory Set Filter Topology LSG.Weierstrass
open scoped Real
namespace HalfPeriods
private lemma false_of_eq_int_mul_of_lt {c t : ℝ} (hc : 0 < c) {m : ℤ} (h : t = m * c)
    (h0 : 0 < t) (h1 : t < c) : False := by
  subst h
  have hm0 : (0 : ℝ) < m := by
    by_contra hh; rw [not_lt] at hh; nlinarith
  have hm1 : (m : ℝ) < 1 := by
    by_contra hh; rw [not_lt] at hh; nlinarith
  have : (0 : ℤ) < m := by exact_mod_cast hm0
  have : m < 1 := by exact_mod_cast hm1
  omega
private lemma mem_lattice_iff_div_rho {H : HalfPeriods} (h3 : H.ω₃ = cexp (π * I / 3) * H.ω₁) :
    ∀ z, z ∈ H.lattice ↔ z / cexp (π * I / 3) ∈ H.lattice := by
  set ρ := cexp (π * I / 3) with hρ
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  have hρ2 : ρ ^ 2 = ρ - 1 := by
    rw [hρ, exp_pi_I_div_three_eq]; ring_nf; rw [I_sq, hs]; ring
  have hρ0 : ρ ≠ 0 := Complex.exp_ne_zero _
  have hρi : ρ⁻¹ = 1 - ρ := by
    apply inv_eq_of_mul_eq_one_right; linear_combination -hρ2
  intro z
  simp only [H.mem_lattice_iff, h3]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨m + n, -m, ?_⟩
    rw [div_eq_mul_inv, hρi]; push_cast; linear_combination (-2 * n * H.ω₁) * hρ2
  · rintro ⟨m, n, hmn⟩
    refine ⟨-n, m + n, ?_⟩
    have : z = ρ * (2 * m * H.ω₁ + 2 * n * (ρ * H.ω₁)) := by rw [← hmn]; field_simp
    rw [this]; push_cast; linear_combination (2 * n * H.ω₁) * hρ2
private lemma equianharmonic_e {H : HalfPeriods} (h3 : H.ω₃ = cexp (π * I / 3) * H.ω₁) :
    H.e 3 = -cexp (π * I / 3) * H.e 1 ∧ H.e 2 = (cexp (π * I / 3) - 1) * H.e 1 := by
  set ρ := cexp (π * I / 3) with hρ
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  have hρ2 : ρ ^ 2 = ρ - 1 := by
    rw [hρ, exp_pi_I_div_three_eq]; ring_nf; rw [I_sq, hs]; ring
  have hρ0 : ρ ≠ 0 := Complex.exp_ne_zero _
  have hρi : ρ⁻¹ = 1 - ρ := by
    apply inv_eq_of_mul_eq_one_right; linear_combination -hρ2
  have hp := H.weierstrassP_mul_of_lattice_invariant ρ hρ0 (mem_lattice_iff_div_rho h3)
  have e3 : H.e 3 = ρ⁻¹ ^ 2 * H.e 1 := by
    rw [HalfPeriods.e, HalfPeriods.e, HalfPeriods.halfPeriod_three, HalfPeriods.halfPeriod_one,
      h3, hp]
  have e2 : H.e 2 = ρ⁻¹ ^ 2 * H.e 3 := by
    have h1 := hp (ρ * H.ω₁)
    have hper : H.weierstrassP (ρ * (ρ * H.ω₁)) = H.weierstrassP H.ω₂ := by
      have hz : ρ * (ρ * H.ω₁) = -H.ω₂ - 2 * H.halfPeriod 1 := by
        rw [HalfPeriods.halfPeriod_one, HalfPeriods.ω₂, h3]; linear_combination H.ω₁ * hρ2
      have := H.weierstrassP_add_two_mul_halfPeriod (-H.ω₂ - 2 * H.halfPeriod 1) (j := 1)
        (by simp)
      rw [hz, ← this, show -H.ω₂ - 2 * H.halfPeriod 1 + 2 * H.halfPeriod 1 = -H.ω₂ by ring]
      exact H.periodPair.weierstrassP_neg H.ω₂
    have : H.e 3 = H.weierstrassP (ρ * H.ω₁) := by
      rw [HalfPeriods.e, HalfPeriods.halfPeriod_three, h3]
    rw [this, ← h1, hper]; rfl
  have hsq : ρ⁻¹ ^ 2 = -ρ := by rw [hρi]; linear_combination hρ2
  rw [hsq] at e2 e3
  refine ⟨e3, ?_⟩
  rw [e2, e3]; linear_combination (H.e 1) * hρ2
theorem IsEquianharmonic.roots {H : HalfPeriods} (h : H.IsEquianharmonic) :
    H.e 1 = cexp (2 * π * I / 3) * H.e 3 ∧ H.e 1 = cexp (-(2 * π * I / 3)) * H.e 2 ∧
      H.e 1 = (Real.Gamma (1 / 3) : ℂ) ^ 6 / ((2 : ℂ) ^ (14 / 3 : ℂ) * π ^ 2 * H.ω₁ ^ 2) := by
  obtain ⟨h1im, h1re, h3⟩ := h
  obtain ⟨e3, e2⟩ := equianharmonic_e h3
  set ρ := cexp (π * I / 3) with hρ
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  have hρ2 : ρ ^ 2 = ρ - 1 := by
    rw [hρ, exp_pi_I_div_three_eq]; ring_nf; rw [I_sq, hs]; ring
  have hρ0 : ρ ≠ 0 := Complex.exp_ne_zero _
  have hA : cexp (2 * π * I / 3) = ρ ^ 2 := by
    rw [hρ, ← Complex.exp_nat_mul]; push_cast; ring_nf
  have hB : cexp (-(2 * π * I / 3)) = -ρ := by
    have h1 : cexp (-(2 * π * I / 3)) * ρ ^ 2 = 1 := by
      rw [← hA, ← Complex.exp_add]; simp
    have h2 : ρ ^ 2 * (-ρ) = 1 := by linear_combination (-(ρ + 1)) * hρ2
    exact mul_right_cancel₀ (pow_ne_zero 2 hρ0) (by rw [h1]; linear_combination -h2)
  refine ⟨by rw [hA, e3]; linear_combination (H.e 1 * (ρ + 1)) * hρ2,
    by rw [hB, e2]; linear_combination (H.e 1) * hρ2, ?_⟩
  set a := H.ω₁.re with ha_def
  have ha : 0 < a := h1re
  have hω₁ : H.ω₁ = (a : ℂ) := Complex.ext rfl (by simp [h1im])
  have hρv : ρ = (1 + Real.sqrt 3 * I) / 2 := by rw [hρ]; exact exp_pi_I_div_three_eq
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have hcoord : ∀ z ∈ H.lattice, ∃ n : ℤ, z.im = n * (a * Real.sqrt 3) ∧
      (z.im = 0 → ∃ m : ℤ, z.re = m * (2 * a)) := by
    intro z hz
    obtain ⟨m, n, rfl⟩ := H.mem_lattice_iff.mp hz
    rw [h3, hω₁, hρv]
    refine ⟨n, by simp; ring, fun h0 => ⟨m, ?_⟩⟩
    have hn0 : (n : ℝ) = 0 := by
      simp only [add_im, mul_im, mul_re, re_ofNat, intCast_re, im_ofNat, intCast_im, mul_zero,
          sub_zero, ofReal_im, zero_mul, add_zero, ofReal_re, div_ofNat_re, add_re, one_re,
          I_re, I_im, mul_one, sub_self, one_div, div_ofNat_im, one_im, zero_add, mul_eq_zero,
          OfNat.ofNat_ne_zero, Int.cast_eq_zero, false_or, div_eq_zero_iff, Nat.ofNat_nonneg,
          Real.sqrt_eq_zero, or_self] at h0
      rcases h0 with h | h
      · simp [h]
      · exact absurd h ha.ne'
    simp [hn0]; ring
  have hinv : ∀ z, z ∈ H.periodPair.lattice → (starRingEnd ℂ) z ∈ H.periodPair.lattice := by
    intro z hz
    obtain ⟨m, n, rfl⟩ := H.mem_lattice_iff.mp hz
    refine H.mem_lattice_iff.mpr ⟨m + n, -n, ?_⟩
    have hcρ : (starRingEnd ℂ) ρ = 1 - ρ := by
      rw [hρv, map_div₀, map_add, map_one, map_mul, conj_ofReal, conj_I, map_ofNat]; ring
    rw [h3, hω₁]
    simp only [map_add, map_mul, conj_ofReal, map_intCast, map_ofNat, hcρ]
    push_cast; ring
  have hR : ∀ t : ℝ, (H.weierstrassP (t : ℂ)).im = 0 := fun t =>
    H.weierstrassP_real hinv t
  have hnotR : ∀ t : ℝ, 0 < t → t < 2 * a → (t : ℂ) ∉ H.lattice := by
    intro t ht0 ht1 hm
    obtain ⟨-, -, hm⟩ := hcoord _ hm
    obtain ⟨m, hm⟩ := hm (by simp)
    have hm' : t = m * (2 * a) := by simpa using hm
    exact false_of_eq_int_mul_of_lt (by linarith) hm' ht0 ht1
  set f : ℝ → ℝ := fun s => (H.weierstrassP (s : ℂ)).re with hf
  have hL : ∀ t ∈ Ioo 0 a, (t : ℂ) ∉ H.lattice ∧ 2 * (t : ℂ) ∉ H.lattice := fun t ht =>
    ⟨hnotR t ht.1 (by linarith [ht.2]), by
      have := hnotR (2 * t) (by linarith [ht.1]) (by linarith [ht.2])
      push_cast at this; exact this⟩
  have hγ : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := fun t => by
    simpa using (hasDerivAt_id t).ofReal_comp
  have hPF : ∀ t ∈ Ioo 0 a, HasDerivAt f (H.derivWeierstrassP (t : ℂ) * 1).re t ∧
      (H.derivWeierstrassP (t : ℂ) * 1).re ≠ 0 ∧
      |(H.derivWeierstrassP (t : ℂ) * 1).re| = 2 * Real.sqrt
        ‖(H.weierstrassP (t : ℂ) - H.e 1) * (H.weierstrassP (t : ℂ) - H.e 2) *
          (H.weierstrassP (t : ℂ) - H.e 3)‖ :=
    fun t ht => H.hasDerivAt_re_weierstrassP_comp (by simp) hγ hL (fun t _ => hR t) ht
  have hcont : ∀ t ∈ Ioc 0 a, ContinuousAt f t := fun t ht =>
    H.continuousAt_re_weierstrassP_comp hγ (hnotR t ht.1 (by linarith [ht.2]))
  obtain ⟨hSA, himg⟩ := strictAntiOn_Ioc_of_tendsto_atTop (c := a) hcont
    (fun t ht => (hPF t ht).1) (fun t ht => (hPF t ht).2.1)
    (tendsto_re_weierstrassP_ofReal_nhdsGT_zero H.periodPair)
  set c := (H.e 1).re with hc_def
  have he1 : H.e 1 = (c : ℂ) := by
    refine Complex.ext rfl ?_
    have := hR a
    simpa [HalfPeriods.e, hω₁] using this
  have hfa : f a = c := by simp [hf, hc_def, HalfPeriods.e, hω₁]
  have hc0 : c ≠ 0 := by
    intro h0
    obtain ⟨-, -, d13⟩ := H.e_distinct
    apply d13; rw [e3, he1, h0]; simp
  have himρ : ∀ t : ℝ, (ρ * (t : ℂ)).im = Real.sqrt 3 / 2 * t := fun t => by
    rw [hρv]; simp
  have hcpos : 0 < c := by
    by_contra hneg
    have hneg' : c < 0 := lt_of_le_of_ne (not_lt.mp hneg) hc0
    have h0 : (0 : ℝ) ∈ f '' Ioo 0 a := by rw [himg a ⟨ha, le_rfl⟩, hfa]; exact hneg'
    obtain ⟨t0, ht0, hft0⟩ := h0
    have hP0 : H.weierstrassP (t0 : ℂ) = 0 := Complex.ext hft0 (hR t0)
    have hnt0 : (t0 : ℂ) ∉ H.lattice := (hL t0 ht0).1
    have himpos : ∀ z ∈ H.lattice, z.im = Real.sqrt 3 / 2 * t0 ∨
        z.im = -(Real.sqrt 3 / 2 * t0) → False := by
      intro z hz hzim
      obtain ⟨n, hn, -⟩ := hcoord z hz
      rcases hzim with h | h
      · have : Real.sqrt 3 * t0 = Real.sqrt 3 * (n * (2 * a)) := by linarith
        exact false_of_eq_int_mul_of_lt (by linarith) (mul_left_cancel₀ hs3.ne' this) ht0.1
          (by linarith [ht0.2])
      · have : Real.sqrt 3 * t0 = Real.sqrt 3 * (((-n : ℤ) : ℝ) * (2 * a)) := by
          push_cast; linarith
        exact false_of_eq_int_mul_of_lt (by linarith) (mul_left_cancel₀ hs3.ne' this) ht0.1
          (by linarith [ht0.2])
    have hnρ : ρ * (t0 : ℂ) ∉ H.lattice := fun hm => himpos _ hm (Or.inl (himρ t0))
    have hp := H.weierstrassP_mul_of_lattice_invariant ρ hρ0 (mem_lattice_iff_div_rho h3) t0
    rw [hP0, mul_zero] at hp
    rcases (weierstrassP_eq_iff H.periodPair hnρ hnt0).mp (hP0.trans hp.symm) with hm | hm
    · exact himpos _ hm (Or.inr (by rw [sub_im, himρ]; simp))
    · exact himpos _ hm (Or.inl (by rw [add_im, himρ]; simp))
  have hlt : ∀ t ∈ Ioo 0 a, c < f t := fun t ht => by
    have := hSA ⟨ht.1, ht.2.le⟩ ⟨ha, le_rfl⟩ ht.2
    rwa [hfa] at this
  have key := integral_image_one_div_sqrt (s := Ioo 0 a) measurableSet_Ioo (f := f)
    (f' := fun t => (H.derivWeierstrassP (t : ℂ) * 1).re) (Q := fun u => u ^ 3 - c ^ 3)
    (fun t (ht : t ∈ Ioo 0 a) => (hPF t ht).1.hasDerivWithinAt)
    (hSA.injOn.mono Ioo_subset_Ioc_self)
    (fun t (ht : t ∈ Ioo 0 a) =>
      sub_pos.mpr (pow_lt_pow_left₀ (hlt t ht) hcpos.le (by norm_num)))
    (fun t (ht : t ∈ Ioo 0 a) => by
      rw [(hPF t ht).2.2]
      have hPr : H.weierstrassP (t : ℂ) = (f t : ℂ) := Complex.ext rfl (by simp [hR t])
      rw [hPr, e2, e3, he1,
        show ((f t : ℂ) - c) * (f t - (ρ - 1) * c) * (f t - -ρ * c) = ((f t ^ 3 - c ^ 3 : ℝ) : ℂ) by
          push_cast; linear_combination (-((f t : ℂ) - c) * (c : ℂ) ^ 2) * hρ2,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr (pow_lt_pow_left₀ (hlt t ht) hcpos.le (by norm_num)))])
  rw [himg a ⟨ha, le_rfl⟩, hfa, Real.volume_real_Ioo_of_le ha.le,
    integral_Ioi_one_div_sqrt_cube_sub_eq hcpos] at key
  set p : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) with hp
  have hp3 : p ^ 3 = 4 := by
    rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hppos : 0 < p := by positivity
  have h214 : (2 : ℂ) ^ (14 / 3 : ℂ) = ((16 * p : ℝ) : ℂ) := by
    rw [show (14 / 3 : ℂ) = ((14 / 3 : ℝ) : ℂ) by push_cast; ring,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2),
      show (14 / 3 : ℝ) = 4 + 2 / 3 by norm_num,
      Real.rpow_add (by norm_num), hp]
    norm_num
  rw [he1, hω₁, h214]
  have hsc := Real.sq_sqrt hcpos.le
  have hsc0 := Real.sqrt_pos.mpr hcpos
  have hG := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)
  have hreal : c = Real.Gamma (1 / 3) ^ 6 / (16 * p * π ^ 2 * a ^ 2) := by
    rw [eq_div_iff (by positivity)]
    have k2 : p * Real.Gamma (1 / 3) ^ 3 = 8 * π * a * Real.sqrt c := by
      field_simp at key; linarith
    apply mul_left_cancel₀ (pow_ne_zero 2 hppos.ne')
    linear_combination (16 * π ^ 2 * a ^ 2 * c) * hp3 - (64 * π ^ 2 * a ^ 2) * hsc -
      (p * Real.Gamma (1 / 3) ^ 3 + 8 * π * a * Real.sqrt c) * k2
  rw [hreal]
  push_cast
  ring
theorem IsEquianharmonic.invariants {H : HalfPeriods} (h : H.IsEquianharmonic) :
    H.g₂ = 0 ∧ H.g₃ = (Real.Gamma (1 / 3) : ℂ) ^ 18 / (4 * π * H.ω₁) ^ 6 := by
  obtain ⟨-, -, hv⟩ := h.roots
  obtain ⟨e3, e2⟩ := equianharmonic_e h.2.2
  set ρ := cexp (π * I / 3) with hρ
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  have hρ2 : ρ ^ 2 = ρ - 1 := by
    rw [hρ, exp_pi_I_div_three_eq]; ring_nf; rw [I_sq, hs]; ring
  refine ⟨by rw [H.g₂_eq_e.2, e2, e3]; linear_combination (4 * H.e 1 ^ 2) * hρ2, ?_⟩
  have h2 : ((2 : ℂ) ^ (14 / 3 : ℂ)) ^ 3 = 2 ^ 14 := by
    rw [← Complex.cpow_nat_mul, show ((3 : ℕ) : ℂ) * (14 / 3) = ((14 : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_natCast]
  have h4 : 4 * H.e 1 * ((ρ - 1) * H.e 1) * (-ρ * H.e 1) = 4 * H.e 1 ^ 3 := by
    linear_combination (-4 * H.e 1 ^ 3) * hρ2
  have hω := H.ω₁_ne_zero
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [H.g₃_eq_e.1, e2, e3, h4, hv, div_pow, mul_pow, mul_pow, h2]
  field_simp
  ring
end HalfPeriods
end GammaMeasure.HexPeriod
end
-- GammaTorsionValues
section
open Complex PeriodPair LSG.Weierstrass LSG.LemniscateIndep
open scoped Real
namespace GammaMeasure.CM
theorem square_invariants : lemniscatic.g₂ = 4 ∧ lemniscatic.g₃ = 0 :=
  ⟨g₂_eq_four_of _ rfl rfl, g₃_eq_zero_of _ rfl rfl⟩
theorem square_torsion :
    lemniscatic.weierstrassP (lemniscatic.ω₁ / 2) = 1 ∧
    lemniscatic.derivWeierstrassP (lemniscatic.ω₁ / 2) = 0 := by
  let S : Sq lemniscatic varpi := ⟨varpi_pos, rfl, rfl⟩
  constructor
  · rw [S.half_eq, S.P_ofReal, S.rP_half_eq, div_self varpi_ne_zero]
    norm_num
  · exact (derivWeierstrassP_eq_zero_iff _ lemniscatic.ω₁_div_two_notMem_lattice).2
      (by rw [show 2 * (lemniscatic.ω₁ / 2) = lemniscatic.ω₁ by
        ring]; exact lemniscatic.ω₁_mem_lattice)
def hexHalf : HexPeriod.HalfPeriods where
  ω₁ := (omegaRho : ℂ) / 2
  ω₃ := (1 + rho) * ((omegaRho : ℂ) / 2)
  ω₁_ne_zero := div_ne_zero omegaRho_ne_zero' two_ne_zero
  im_div_pos := by
    rw [mul_div_cancel_right₀ _ (div_ne_zero omegaRho_ne_zero' two_ne_zero)]
    simp [rho,r3]
theorem hex_shape : hexHalf.IsEquianharmonic := by
  refine ⟨by simp [hexHalf], by simpa [hexHalf] using half_pos omegaRho_pos, ?_⟩
  change (1 + rho) * _ = _ * _
  rw [HexPeriod.HalfPeriods.exp_pi_I_div_three_eq]
  simp only [rho,r3,hexHalf]
  ring
theorem hex_lattice : hexHalf.periodPair.lattice = equianharmonic.lattice := by
  ext z
  rw [hexHalf.mem_lattice_iff, PeriodPair.mem_lattice]
  change (∃ m n : ℤ, z = 2 * m * ((omegaRho : ℂ) / 2) +
      2 * n * ((1 + rho) * ((omegaRho : ℂ) / 2))) ↔
    ∃ m n : ℤ, m * (omegaRho : ℂ) + n * (rho * omegaRho) = z
  constructor
  · rintro ⟨m,n,rfl⟩
    exact ⟨m+n,n,by push_cast; ring⟩
  · rintro ⟨m,n,rfl⟩
    exact ⟨m-n,n,by push_cast; ring⟩
theorem hex_invariants : equianharmonic.g₂ = 0 ∧ equianharmonic.g₃ = 1 := by
  have hG (n : ℕ) : hexHalf.periodPair.G n = equianharmonic.G n := by
    unfold PeriodPair.G
    rw [hex_lattice]
  obtain ⟨h₂,h₃⟩ := hex_shape.invariants
  change 60 * hexHalf.periodPair.G 4 = 0 at h₂
  change 140 * hexHalf.periodPair.G 6 = _ at h₃
  rw [hG] at h₂ h₃
  refine ⟨h₂, h₃.trans ?_⟩
  change _ / (4 * (Real.pi : ℂ) * ((omegaRho : ℂ) / 2)) ^ 6 = 1
  have hπ := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hΓ := ofReal_ne_zero.mpr
    (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1/3)).ne'
  simp only [omegaRho,ofReal_div,ofReal_mul,ofReal_pow,ofReal_ofNat]
  field_simp
  ; ring
def hexNode : ℂ := (2 * equianharmonic.ω₁ + equianharmonic.ω₂) / 3
theorem hex_rotation : rho * hexNode = hexNode - equianharmonic.ω₁ := by
  change rho * ((2 * (omegaRho : ℂ) + rho * omegaRho) / 3) = _
  unfold hexNode equianharmonic
  linear_combination (omegaRho : ℂ) / 3 * rho_sq
theorem hex_node_regular : hexNode ∉ equianharmonic.lattice := by
  intro hm
  have h : ((2 / 3 : ℚ) : ℂ) * equianharmonic.ω₁ +
      ((1 / 3 : ℚ) : ℂ) * equianharmonic.ω₂ ∈ equianharmonic.lattice := by
    convert hm using 1 ; unfold hexNode ; push_cast ; ring
  have := equianharmonic.mul_ω₁_add_mul_ω₂_mem_lattice.mp h
  norm_num at this
theorem hex_torsion :
    equianharmonic.weierstrassP hexNode = 0 ∧
    (equianharmonic.derivWeierstrassP hexNode = I ∨
     equianharmonic.derivWeierstrassP hexNode = -I) := by
  have h := LSG.CM.weierstrassP_mul equianharmonic cmRho.unit hexNode
  rw [hex_rotation, sub_eq_add_neg, equianharmonic.weierstrassP_add_coe hexNode
    ⟨-equianharmonic.ω₁, neg_mem equianharmonic.ω₁_mem_lattice⟩] at h
  have hn : rho ^ 2 ≠ 1 := by
    intro he
    have hr : rho = -2 := by linear_combination rho_sq - he
    rw [hr] at he
    norm_num at he
  have hz : equianharmonic.weierstrassP hexNode = 0 := by
    field_simp [rho_ne_zero] at h
    apply (mul_eq_zero.mp (show (rho ^ 2 - 1) * equianharmonic.weierstrassP hexNode = 0 by
      linear_combination h)).resolve_left (sub_ne_zero.mpr hn)
  refine ⟨hz, ?_⟩
  have he := equianharmonic.derivWeierstrassP_sq hexNode hex_node_regular
  rw [hz, hex_invariants.2] at he
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa [I_sq] using he :
    equianharmonic.derivWeierstrassP hexNode ^ 2 = I ^ 2))
end GammaMeasure.CM
end
-- GammaAnalyticRows
section
open Filter Complex PeriodPair LSG.Weierstrass
open scoped Topology
namespace GammaMeasure
theorem sigma_times_wp (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    sigma L z ^ 2 * ℘[L] z =
      deriv (sigma L) z ^ 2 - sigma L z * deriv (deriv (sigma L)) z := by
  have hs := sigma_ne_zero L hz
  have h0 := (differentiable_sigma L z).hasDerivAt
  have h1 := ((differentiable_sigma L).deriv z).hasDerivAt
  have heq : zeta L =ᶠ[𝓝 z] fun w => deriv (sigma L) w / sigma L w := by
    filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with w hw
    rw [deriv_sigma L hw, mul_div_cancel_right₀ _ (sigma_ne_zero L hw)]
  have h := (hasDerivAt_zeta L hz).unique ((h1.div h0 hs).congr_of_eventuallyEq heq)
  field_simp at h
  linear_combination -h
def entireMonomial (L : PeriodPair) (θ : ℂ) (a b i j : ℕ) (z : ℂ) : ℂ :=
  sigma L z^(2*a+b-2*i-j) * (deriv (sigma L) z^2 - sigma L z * deriv (deriv (sigma L)) z)^i *
    ((deriv (sigma L) z-θ*z*sigma L z)/I)^j
theorem differentiable_entireMonomial (L : PeriodPair) (θ : ℂ) (a b i j : ℕ) :
    Differentiable ℂ (entireMonomial L θ a b i j) := by
  unfold entireMonomial
  have h := differentiable_sigma L
  have h' := h.deriv
  have h'' := h'.deriv
  fun_prop
theorem entireMonomial_eq (L : PeriodPair) (θ : ℂ) {a b i j : ℕ} (hi : i ≤ a)
    (hj : j ≤ b) {z : ℂ} (hz : z ∉ L.lattice) :
    entireMonomial L θ a b i j z =
    sigma L z^(2*a+b) * (℘[L] z)^i * ((zeta L z-θ*z)/I)^j := by
  unfold entireMonomial
  rw [← sigma_times_wp L hz, deriv_sigma L hz, ← sub_mul,
    show (zeta L z - θ*z)*sigma L z/I = sigma L z*((zeta L z-θ*z)/I) by ring]
  rw [mul_pow,mul_pow,← pow_mul]
  have hn : 2*a+b = (2*a+b-2*i-j) + 2*i + j := by omega
  conv_rhs => rw [hn,pow_add,pow_add]
  ring
namespace CM
open LSG.LemniscateIndep
theorem square_row_value (m n : ℤ) :
    let L := lemniscatic
    let z := L.ω₁/2 + (m*L.ω₁+n*L.ω₂)
    (zeta L z - (Real.pi : ℂ)/(varpi:ℂ)^2*z)/I =
      -2*(n:ℂ)*((Real.pi : ℂ)/varpi) := by
  dsimp only
  have hΛ : (m:ℂ)*lemniscatic.ω₁+n*lemniscatic.ω₂ ∈ lemniscatic.lattice :=
    PeriodPair.mem_lattice.mpr ⟨m,n,rfl⟩
  have h := eta_eq_two_mul_zeta_half lemniscatic lemniscatic.ω₁_mem_lattice
    lemniscatic.ω₁_div_two_notMem_lattice
  rw [eta_varpi] at h
  rw [zeta_add lemniscatic hΛ,eta_lem,etaLem]
  rw [show zeta lemniscatic (lemniscatic.ω₁ / 2) = ((Real.pi / varpi : ℝ):ℂ)/2 by
    linear_combination -h/2]
  simp only [lemniscatic,ofReal_div]
  field_simp [varpi_ne_zero',I_ne_zero]
  ; ring
theorem hex_zeta_node :
    3 * zeta equianharmonic hexNode = (2 + rhoBar) * etaRho := by
  have h := LSG.CM.zeta_mul equianharmonic cmRho.unit hexNode
  rw [hex_rotation,sub_eq_add_neg,zeta_add equianharmonic (neg_mem equianharmonic.ω₁_mem_lattice),
    eta_neg equianharmonic equianharmonic.ω₁_mem_lattice,eta_omegaRho,rho_inv] at h
  have H : (2 + rhoBar)*(1-rhoBar) = 3 := by rw [rhoBar_eq]; linear_combination -rho_sq
  linear_combination (2 + rhoBar)*h - zeta equianharmonic hexNode * H
theorem hex_row_value (m n : ℤ) :
    let L := equianharmonic
    let z := hexNode + (m*L.ω₁+n*L.ω₂)
    (zeta L z - etaRho/(omegaRho : ℂ)*z)/I =
      -2*((n:ℂ)+1/3)*((Real.pi : ℂ)/omegaRho) := by
  dsimp only
  have hΛ : (m:ℂ)*equianharmonic.ω₁+n*equianharmonic.ω₂ ∈ equianharmonic.lattice :=
    PeriodPair.mem_lattice.mpr ⟨m,n,rfl⟩
  rw [zeta_add equianharmonic hΛ,eta_rho,etaR]
  rw [show zeta equianharmonic hexNode = (2+rhoBar)*etaRho/3 by
    linear_combination hex_zeta_node/3]
  simp only [hexNode,equianharmonic,etaRho,rho,rhoBar]
  field_simp [r3_ne_zero,omegaRho_ne_zero',I_ne_zero]
  ; ring
end CM
end GammaMeasure
end
-- GammaMeasure
section
namespace GammaMeasure
open Finset
theorem consecutive_nonneg (j : ℤ) : 0 ≤ j * (j + 1) := by
  rcases le_or_gt 0 j with hj | hj
  · exact mul_nonneg hj (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
theorem square_shift (j n : ℤ) : 0 ≤ j^2 + j + n^2 := by
  nlinarith [consecutive_nonneg j, sq_nonneg n]
theorem hex_shift (j n : ℤ) : 0 ≤ j^2 - j*n + n^2 + j := by
  nlinarith [consecutive_nonneg j, consecutive_nonneg (j-n), consecutive_nonneg n]
end GammaMeasure
end
-- GammaSigmaDuplication
section
open Filter Complex PeriodPair LSG.Weierstrass
open scoped Topology Real
namespace GammaMeasure
variable (L : PeriodPair)
theorem sigma_double {z : ℂ} (hz : z ∉ L.lattice) :
    sigma L (2*z) = -(℘'[L] z) * sigma L z ^ 4 := by
  obtain ⟨C, _, key⟩ := sigma_identity L hz
  have atZero := eq_of_eventuallyEq_nhdsNE (u := 0)
    (F₁ := fun u ↦ ((L.weierstrassPExcept 0 u - ℘[L] z)*u^2+1) * sigmaProd L u ^ 2)
    (F₂ := fun u ↦ C * (sigma L (u-z) * sigma L (u+z)))
    (((((continuousAt_weierstrassPExcept_zero L).sub continuousAt_const).mul
        (continuousAt_id.pow 2)).add continuousAt_const).mul
        ((differentiable_sigmaProd L).continuous.continuousAt.pow 2))
    (by have hs := continuous_sigma L; fun_prop) (by
      filter_upwards [discr_add L 0 0, self_mem_nhdsWithin] with u hu hne
      have hu' : u ∉ L.lattice := by simpa using hu
      have hn : u ≠ 0 := hne
      rw [← key u hu', weierstrassP_eq_except_zero L u, sigma_eq_mul_sigmaProd L u]
      field_simp
      ; ring)
  simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    mul_zero, zero_add, sigmaProd_zero, one_pow, mul_one, zero_sub, sigma_neg] at atZero
  have hs := differentiable_sigma L
  have hL : HasDerivAt (fun u => (℘[L] u - ℘[L] z) * sigma L u ^ 2)
      (℘'[L] z * sigma L z ^ 2 + (℘[L] z - ℘[L] z) * (2 * sigma L z ^ 1 * deriv (sigma L) z))
      z := by
    have := ((hasDerivAt_weierstrassP L hz).sub_const (℘[L] z)).mul ((hs z).hasDerivAt.pow 2)
    exact this
  have hR : HasDerivAt (fun u => C * (sigma L (u - z) * sigma L (u + z)))
      (C * (deriv (sigma L) (z - z) * 1 * sigma L (z + z) +
        sigma L (z - z) * (deriv (sigma L) (z + z) * 1))) z := by
    have h1 : HasDerivAt (fun u => sigma L (u - z)) (deriv (sigma L) (z - z) * 1) z :=
      (hs (z - z)).hasDerivAt.comp (h := fun u => u - z) z ((hasDerivAt_id' z).sub_const z)
    have h2 : HasDerivAt (fun u => sigma L (u + z)) (deriv (sigma L) (z + z) * 1) z :=
      (hs (z + z)).hasDerivAt.comp (h := fun u => u + z) z ((hasDerivAt_id' z).add_const z)
    exact (h1.mul h2).const_mul C
  have heq : (fun u => (℘[L] u - ℘[L] z) * sigma L u ^ 2) =ᶠ[𝓝 z]
      fun u => C * (sigma L (u - z) * sigma L (u + z)) := by
    filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with u hu
    exact key u hu
  have := hL.unique (hR.congr_of_eventuallyEq heq)
  simp only [sub_self, zero_mul, add_zero, deriv_sigma_zero, sigma_zero,
    one_mul, mul_one] at this
  rw [two_mul]
  linear_combination (sigma L (z + z)) * atZero + (sigma L z)^2 * this
end GammaMeasure
namespace GammaMeasure.CM
open LSG.LemniscateIndep
theorem square_sigma_fourth :
    sigma lemniscatic (lemniscatic.ω₁ / 2) ^ 4 = Complex.exp (Real.pi / 2) / 2 := by
  let L := lemniscatic
  let z := L.ω₁ / 2
  have hz : z ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have hL := ((differentiable_sigma L (2*z)).hasDerivAt).comp z
    (h := fun w : ℂ => 2*w) ((hasDerivAt_id' z).const_mul 2)
  have hR := (hasDerivAt_derivWeierstrassP L hz).neg.mul
    (((differentiable_sigma L z).hasDerivAt).pow 4)
  have eqn : (fun u : ℂ => sigma L (2*u)) =ᶠ[𝓝 z] fun u =>
      -℘'[L] u * sigma L u ^ 4 := by
    filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with u hu
    exact GammaMeasure.sigma_double L hu
  have h := hL.unique (hR.congr_of_eventuallyEq eqn)
  have hd : 2*z = L.ω₁ := by dsimp [z]; ring
  simp only [Pi.neg_apply,Pi.pow_apply] at h
  rw [hd, deriv_sigma_of_mem L L.ω₁_mem_lattice,
    sigmaSign_of_half_notMem L L.ω₁_div_two_notMem_lattice,
    square_torsion.1, square_torsion.2, square_invariants.1, eta_varpi] at h
  have he : (((Real.pi / varpi : ℝ) : ℂ) * (L.ω₁ / 2)) = (Real.pi : ℂ) / 2 := by
    change _ * ((varpi : ℂ) / 2) = _
    push_cast
    field_simp [varpi_ne_zero'] ; exact div_self (ofReal_ne_zero.mpr varpi_pos.ne')
  rw [he] at h
  change sigma L z ^ 4 = _
  linear_combination h / 4
theorem square_sigma_gt_one : 1 < ‖sigma lemniscatic (lemniscatic.ω₁ / 2)‖ := by
  have h := congrArg norm square_sigma_fourth
  rw [norm_pow,norm_div,Complex.norm_exp] at h
  norm_num at h
  have he := Real.add_one_le_exp (Real.pi / 2)
  have hp := Real.pi_gt_three
  by_contra! hn
  have hpw := pow_le_pow_left₀ (norm_nonneg _) hn 4
  norm_num at hpw
  linarith
theorem hex_sigma_cube :
    ‖sigma equianharmonic hexNode‖ ^ 3 = Real.exp (Real.pi / Real.sqrt 3) := by
  let L := equianharmonic
  let w := 2 * L.ω₁ + L.ω₂
  have hw : w ∈ L.lattice := PeriodPair.mem_lattice.mpr ⟨2,1,by simp [w]⟩
  have hη : eta L w = (2 + rhoBar) * etaRho := by
    simpa [etaR,w,L] using eta_rho 2 1
  have h : 2 * hexNode = -hexNode + w := by unfold hexNode w L; ring
  have harg : eta L w * (-hexNode + w / 2) = ((Real.pi / Real.sqrt 3 : ℝ) : ℂ) := by
    rw [hη,etaRho]
    change (2 + rhoBar) * _ * (-((2 * (omegaRho : ℂ) + rho * omegaRho) / 3) +
      (2 * (omegaRho : ℂ) + rho * omegaRho) / 2) = _
    have hprod : (2 + rhoBar) * (2 + rho) = 3 := by rw [rhoBar_eq]; linear_combination -rho_sq
    rw [ofReal_div]
    change _ = (Real.pi : ℂ) / r3
    calc
      _ = ((2+rhoBar)*(2+rho)) * ((Real.pi : ℂ) / r3) / 3 := by
        field_simp [r3_ne_zero,omegaRho_ne_zero']
        have hi := mul_inv_cancel₀ omegaRho_ne_zero'
        grind
      _ = _ := by rw [hprod]; ring
  have hd := GammaMeasure.sigma_double L hex_node_regular
  rw [h,sigma_add L hw,harg,sigma_neg] at hd
  have hn := congrArg norm hd
  have hs : ‖sigmaSign L w‖ = 1 := by unfold sigmaSign; split <;> simp
  have hp : ‖℘'[L] hexNode‖ = 1 := by rcases hex_torsion.2 with h|h <;> simp [L,h]
  simp only [norm_mul,norm_pow,norm_neg,Complex.norm_exp,Complex.ofReal_re,hs,hp,one_mul] at hn
  apply mul_right_cancel₀ (norm_ne_zero_iff.mpr (sigma_ne_zero L hex_node_regular))
  rw [← pow_succ]
  exact hn.symm
theorem hex_sigma_gt_one : 1 < ‖sigma equianharmonic hexNode‖ := by
  have h := hex_sigma_cube
  have hpos : 0 < Real.pi / Real.sqrt 3 := by positivity
  by_contra! hn
  have hpw := pow_le_pow_left₀ (norm_nonneg _) hn 3
  norm_num at hpw
  linarith [Real.one_lt_exp_iff.mpr hpos]
end GammaMeasure.CM
end
-- GammaShiftedSigma
section
open Complex PeriodPair LSG.Weierstrass
open scoped Real
namespace GammaMeasure.CM
theorem sigma_le_shift (L : PeriodPair) (z : ℂ) {s : ℂ} (hΛ : s ∈ L.lattice)
    (he : 0 ≤ (eta L s * (z + s / 2)).re) : ‖sigma L z‖ ≤ ‖sigma L (z + s)‖ := by
  rw [sigma_add L hΛ,norm_mul,norm_mul,Complex.norm_exp,
    show ‖sigmaSign L s‖ = 1 by unfold sigmaSign; split <;> simp,one_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp he)
theorem square_sigma_rows (m n : ℤ) :
    1 < ‖sigma lemniscatic (lemniscatic.ω₁/2 + (m*lemniscatic.ω₁+n*lemniscatic.ω₂))‖ := by
  apply square_sigma_gt_one.trans_le (sigma_le_shift _ _ (PeriodPair.mem_lattice.mpr ⟨m,n,rfl⟩) ?_)
  rw [eta_lem]
  have hK : 0 ≤ (m:ℝ)^2 + m + (n:ℝ)^2 := by exact_mod_cast GammaMeasure.square_shift m n
  have hId : (etaLem m n * (lemniscatic.ω₁/2 + (m*lemniscatic.ω₁+n*lemniscatic.ω₂)/2)).re =
      Real.pi / 2 * ((m:ℝ)^2 + m + (n:ℝ)^2) := by
    simp [etaLem,lemniscatic,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im]
    field_simp [varpi_pos.ne'] ; ring
  rw [hId]
  positivity
theorem hex_sigma_rows (m n : ℤ) :
    1 < ‖sigma equianharmonic (hexNode + (m*equianharmonic.ω₁+n*equianharmonic.ω₂))‖ := by
  apply hex_sigma_gt_one.trans_le (sigma_le_shift _ _ (PeriodPair.mem_lattice.mpr ⟨m,n,rfl⟩) ?_)
  rw [eta_rho]
  have hK : 0 ≤ (m:ℝ)^2 - m*n + (n:ℝ)^2 + m := by exact_mod_cast GammaMeasure.hex_shift m n
  have hId : (etaR m n * (hexNode + (m*equianharmonic.ω₁+n*equianharmonic.ω₂)/2)).re =
      Real.pi / Real.sqrt 3 * ((m:ℝ)^2 - m*n + (n:ℝ)^2 + m) := by
    have hη : etaRho = ((2*Real.pi / (Real.sqrt 3*omegaRho):ℝ):ℂ) := by
      simp [etaRho,r3]
    rw [etaR,mul_comm _ etaRho,mul_assoc,hη,Complex.re_ofReal_mul]
    have hpoly : (((m:ℂ)+n*rhoBar) * (hexNode +
        (m*equianharmonic.ω₁+n*equianharmonic.ω₂)/2)).re =
        omegaRho/2*((m:ℝ)^2-m*n+(n:ℝ)^2+m) := by
      simp [hexNode,equianharmonic,rho,rhoBar,r3,Complex.mul_re,Complex.mul_im,
        Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
      ring_nf
      rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      ring
    rw [hpoly]
    field_simp [omegaRho_pos.ne']
  rw [hId]
  exact mul_nonneg (by positivity) hK
end GammaMeasure.CM
end
-- GammaChartScalars
section
namespace GammaMeasure
open Real
def chartPeriods (hex : Bool) : PeriodPair := if hex then CM.equianharmonic else CM.lemniscatic
def chartOmega (hex : Bool) : ℝ := if hex then CM.omegaRho else CM.varpi
def latticeSpacing (hex : Bool) : ℝ := if hex then Real.sqrt 3/2 else 1
theorem spacing_pos (hex : Bool) : 0 < latticeSpacing hex := by cases hex <;> simp [latticeSpacing]
private theorem gamma_chord (x y a b : ℝ) (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 1) :
    Gamma (a * x + b * y) ≤ a * Gamma x + b * Gamma y :=
  convexOn_Gamma.2 (x := x) (y := y) hx hy ha hb hs
private theorem gamma_lower_chord {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    1 ≤ (1 + x * (1 - x)) * x * Gamma x := by
  have h := gamma_chord (x + 1) (x + 1 + 1) x (1 - x)
    (by linarith) (by linarith) hx.le (by linarith) (by ring)
  rw [show x * (x + 1) + (1 - x) * (x + 1 + 1) = 2 by ring,
    show Gamma 2 = 1 by simp,
    Gamma_add_one (by linarith : x + 1 ≠ 0), Gamma_add_one hx.ne'] at h
  linarith only [h]
private theorem gamma_upper_chord {x : ℝ} (hx : 0 < x) (hu : x ≤ 1 / 2) :
    x * Gamma x ≤ 1 - 2 * x + x * sqrt π := by
  have h := gamma_chord 1 (1 / 2 + 1) (1 - 2 * x) (2 * x)
    (by norm_num) (by norm_num) (by linarith) (by linarith) (by ring)
  rw [show (1 - 2 * x) * 1 + 2 * x * (1 / 2 + 1) = x + 1 by ring,
    Gamma_add_one hx.ne', Gamma_one, Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Gamma_one_half_eq] at h
  linarith only [h]
theorem chart_period_bounds (hex : Bool) :
    2 ≤ chartOmega hex ∧ 6 * chartOmega hex / π < 8 := by
  have sp := Real.sq_sqrt Real.pi_pos.le
  have s2 := Real.sq_sqrt (show 0 ≤ 2 * π by positivity)
  have upper : sqrt π < 9 / 5 := by nlinarith [pi_lt_d4, sqrt_nonneg π]
  cases hex
  · change 2 ≤ Gamma (1 / 4) ^ 2 / (2 * sqrt (2 * π)) ∧ _
    change _ ∧ 6 * (Gamma (1 / 4) ^ 2 / (2 * sqrt (2 * π))) / π < 8
    have lo := gamma_lower_chord (x := 1 / 4) (by norm_num) (by norm_num)
    have hi := gamma_upper_chord (x := 1 / 4) (by norm_num) (by norm_num)
    have g1 : (33 / 10 : ℝ) ≤ Gamma (1 / 4) := by linarith
    have g2 : Gamma (1 / 4) ≤ 4 := by linarith
    have z1 : 2 < sqrt (2 * π) := by nlinarith [sqrt_nonneg (2 * π), pi_gt_three]
    have z2 : sqrt (2 * π) < 13 / 5 := by nlinarith [pi_lt_d4]
    constructor
    · apply (le_div_iff₀ (by positivity)).2
      nlinarith [pow_le_pow_left₀ (by norm_num) g1 2]
    · rw [div_lt_iff₀ pi_pos, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ (Gamma_pos_of_pos (by norm_num)).le g2 2,
        mul_lt_mul_of_pos_left z1 pi_pos, pi_gt_three]
  · change 2 ≤ Gamma (1 / 3) ^ 3 / (2 * π) ∧ _
    change _ ∧ 6 * (Gamma (1 / 3) ^ 3 / (2 * π)) / π < 8
    have lo := gamma_lower_chord (x := 1 / 3) (by norm_num) (by norm_num)
    have hi := gamma_upper_chord (x := 1 / 3) (by norm_num) (by norm_num)
    have g1 : (12 / 5 : ℝ) ≤ Gamma (1 / 3) := by linarith
    have g2 : Gamma (1 / 3) ≤ 14 / 5 := by linarith
    constructor
    · apply (le_div_iff₀ (by positivity)).2
      nlinarith [pow_le_pow_left₀ (by norm_num) g1 3, pi_lt_d4]
    · rw [div_lt_iff₀ pi_pos, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ (Gamma_pos_of_pos (by norm_num)).le g2 3,
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) pi_gt_three.le 2]
end GammaMeasure
end
-- GammaSigmaOrbit
section
open Complex LSG.Weierstrass Filter
open scoped Topology
namespace GammaSigmaOrbit
theorem pair (u : ℂ) :
    weierstrassFactor u * weierstrassFactor (-u) = (1-u^2)*Complex.exp (u^2) := by
  unfold weierstrassFactor
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 1
  · ring
  · congr 1
    ring
theorem square_orbit (u : ℂ) :
    (weierstrassFactor u * weierstrassFactor (-u)) *
      (weierstrassFactor (I*u) * weierstrassFactor (-(I*u))) = 1-u^4 := by
  rw [pair, pair, mul_pow, Complex.I_sq, neg_one_mul, mul_mul_mul_comm, ← Complex.exp_add,
    add_neg_cancel, Complex.exp_zero, mul_one]
  ring
theorem hex_orbit (r u : ℂ) (hr : r ^ 2 + r + 1 = 0) :
    (weierstrassFactor u * weierstrassFactor (-u)) *
      (weierstrassFactor (r*u) * weierstrassFactor (-(r*u))) *
      (weierstrassFactor (r^2*u) * weierstrassFactor (-(r^2*u))) = 1-u^6 := by
  have cube : r^3=1 := by linear_combination (r-1)*hr
  have four : r^4=r := by linear_combination r*cube
  have six : r^6=1 := by linear_combination (r^3+1)*cube
  rw [pair, pair, pair]
  have rearr (a b c d e f : ℂ) : a*b*(c*d)*(e*f) = a*c*e*(b*d*f) := by ring
  rw [rearr, ← Complex.exp_add, ← Complex.exp_add]
  have hz : u^2+(r*u)^2+(r^2*u)^2=0 := by
    linear_combination u^2*(hr+four)
  rw [hz, Complex.exp_zero, mul_one]
  linear_combination (-u^2+u^4)*hr + (-u^2+u^4)*four + (u^4-u^6)*six
theorem orbit_product_le {ι : Type*} (S : Finset ι) (u : ι → ℂ) (d : ℕ) :
    ‖∏ i ∈ S, (1-u i^d)‖ ≤ Real.exp (∑ i ∈ S, ‖u i‖^d) := by
  rw [norm_prod, Real.exp_sum]
  apply Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _)
  intro i _
  calc
    ‖1-u i^d‖ ≤ ‖(1:ℂ)‖+‖u i^d‖ := norm_sub_le ..
    _ = 1+‖u i‖^d := by simp
    _ ≤ Real.exp _ := by linarith [Real.add_one_le_exp (‖u i‖^d)]
theorem square_scalar (r : ℝ) (hr : r ^ 2 ≤ 1 / 2) : 3 * r^4 ≤ Real.pi / 2 * r^2 := by
  nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr),
    mul_nonneg (sq_nonneg r) (sub_nonneg.mpr Real.pi_gt_three.le)]
theorem hex_scalar (r : ℝ) (hr : r ^ 2 ≤ 3 / 4) :
    (64/27)*(5/4)*r^6 ≤ Real.pi/Real.sqrt 3*r^2 := by
  have h₄ : r^4≤(3/4:ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0≤3/4+r^2 by positivity)]
  have hs : Real.sqrt 3 ≤ 9/5 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hπ : (5/3:ℝ) ≤ Real.pi / Real.sqrt 3 := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith [Real.pi_gt_three]
  nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr h₄),
    mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hπ)]
theorem radial_shell_budgets (N : ℕ) :
    (∑ i ∈ Finset.range (N+1), 1/((i:ℝ)+1)^3) + 1/(2*((N:ℝ)+1)^2) ≤ 3/2 ∧
    (∑ i ∈ Finset.range (N+1), 1/((i:ℝ)+1)^5) + 1/(4*((N:ℝ)+1)^4) ≤ 5/4 := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    rcases ih with ⟨ih3, ih5⟩
    have step3 : 1/((n:ℝ)+2)^3 + 1/(2*((n:ℝ)+2)^2) ≤ 1/(2*((n:ℝ)+1)^2) := by
      field_simp
      ring_nf
      nlinarith [sq_nonneg (n:ℝ), pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3,
        pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 4, pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 5,
        pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 6, pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 7]
    have step5 : 1/((n:ℝ)+2)^5 + 1/(4*((n:ℝ)+2)^4) ≤ 1/(4*((n:ℝ)+1)^4) := by
      field_simp
      ring_nf
      nlinarith [sq_nonneg (n:ℝ), pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3,
        pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 4, pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 5,
        pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 6, pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 7]
    rw [Finset.sum_range_succ _ (n+1), Finset.sum_range_succ _ (n+1)]
    push_cast
    simp only [show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
    constructor <;> linarith
theorem hex_squared_length (m n : ℝ) :
    3*m^2 ≤ 4*(m^2-m*n+n^2) ∧ 3*n^2 ≤ 4*(m^2-m*n+n^2) ∧
      3*(m-n)^2 ≤ 4*(m^2-m*n+n^2) := by
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (m-2*n), sq_nonneg (2*m-n), sq_nonneg (m+n)]
def squareFace (N u : ℤ) : Fin 8 → ℤ × ℤ
  | 0 => (N, u)
  | 1 => (N-u, N)
  | 2 => (-u, N)
  | 3 => (-N, N-u)
  | 4 => (-N, -u)
  | 5 => (u-N, -N)
  | 6 => (u, -N)
  | 7 => (N, u-N)
theorem square_shell_cover (N m n : ℤ) (hN : 0 < N)
    (hm : -N ≤ m ∧ m ≤ N) (hn : -N ≤ n ∧ n ≤ N)
    (boundary : m = N ∨ n = N ∨ m = -N ∨ n = -N) :
    ∃ i : Fin 8, ∃ u : ℤ, 0 ≤ u ∧ u < N ∧ squareFace N u i = (m,n) := by
  have faces : (m = N ∧ 0 ≤ n ∧ n < N) ∨
      (n = N ∧ 0 < m ∧ m ≤ N) ∨
      (n = N ∧ -N < m ∧ m ≤ 0) ∨
      (m = -N ∧ 0 < n ∧ n ≤ N) ∨
      (m = -N ∧ -N < n ∧ n ≤ 0) ∨
      (n = -N ∧ -N ≤ m ∧ m < 0) ∨
      (n = -N ∧ 0 ≤ m ∧ m < N) ∨
      (m = N ∧ -N ≤ n ∧ n < 0) := by omega
  rcases faces with h | h | h | h | h | h | h | h
  · refine ⟨0, n, by omega, by omega, ?_⟩
    change (N, n) = (m,n)
    congr 1
    omega
  · refine ⟨1, N-m, by omega, by omega, ?_⟩
    change (N-(N-m), N) = (m,n)
    congr 1 <;> omega
  · refine ⟨2, -m, by omega, by omega, ?_⟩
    change (-(-m), N) = (m,n)
    congr 1 <;> omega
  · refine ⟨3, N-n, by omega, by omega, ?_⟩
    change (-N, N-(N-n)) = (m,n)
    congr 1 <;> omega
  · refine ⟨4, -n, by omega, by omega, ?_⟩
    change (-N, -(-n)) = (m,n)
    congr 1 <;> omega
  · refine ⟨5, m+N, by omega, by omega, ?_⟩
    change (m+N-N, -N) = (m,n)
    congr 1 <;> omega
  · refine ⟨6, m, by omega, by omega, ?_⟩
    change (m, -N) = (m,n)
    congr 1
    omega
  · refine ⟨7, n+N, by omega, by omega, ?_⟩
    change (N, n+N-N) = (m,n)
    congr 1 <;> omega
def hexFace (N u : ℤ) : Fin 6 → ℤ × ℤ
  | 0 => (N, u)
  | 1 => (N-u, N)
  | 2 => (-u, N-u)
  | 3 => (-N, -u)
  | 4 => (u-N, -N)
  | 5 => (u, u-N)
theorem hex_shell_cover (N m n : ℤ) (hN : 0 < N)
    (hm : -N ≤ m ∧ m ≤ N) (hn : -N ≤ n ∧ n ≤ N)
    (hmn : -N ≤ m - n ∧ m - n ≤ N)
    (boundary : m = N ∨ n = N ∨ m = -N ∨ n = -N ∨ m - n = N ∨ m - n = -N) :
    ∃ i : Fin 6, ∃ u : ℤ, 0 ≤ u ∧ u < N ∧ hexFace N u i = (m,n) := by
  have faces : (m = N ∧ 0 ≤ n ∧ n < N) ∨
      (n = N ∧ 0 < m ∧ m ≤ N) ∨
      (m-n = -N ∧ -N < m ∧ m ≤ 0) ∨
      (m = -N ∧ -N < n ∧ n ≤ 0) ∨
      (n = -N ∧ -N ≤ m ∧ m < 0) ∨
      (m-n = N ∧ 0 ≤ m ∧ m < N) := by omega
  rcases faces with h | h | h | h | h | h
  · refine ⟨0, n, by omega, by omega, ?_⟩
    change (N, n) = (m,n)
    congr 1
    omega
  · refine ⟨1, N-m, by omega, by omega, ?_⟩
    change (N-(N-m), N) = (m,n)
    congr 1 <;> omega
  · refine ⟨2, -m, by omega, by omega, ?_⟩
    change (-(-m), N-(-m)) = (m,n)
    congr 1 <;> omega
  · refine ⟨3, -n, by omega, by omega, ?_⟩
    change (-N, -(-n)) = (m,n)
    congr 1 <;> omega
  · refine ⟨4, m+N, by omega, by omega, ?_⟩
    change (m+N-N, -N) = (m,n)
    congr 1 <;> omega
  · refine ⟨5, m, by omega, by omega, ?_⟩
    change (m, m-N) = (m,n)
    congr 1
    omega
end GammaSigmaOrbit
namespace GammaMeasure
open CM
theorem exists_centered_period (L : PeriodPair) (z : ℂ) :
    ∃ a b : ℝ, ∃ s ∈ L.lattice, |a| ≤ 1/2 ∧ |b| ≤ 1/2 ∧
      z = (a * L.ω₁ + b * L.ω₂) + s := by
  let x := L.basis.repr z 0
  let y := L.basis.repr z 1
  refine ⟨x - round x, y - round y, (round x : ℂ)*L.ω₁ + (round y : ℂ)*L.ω₂,
    PeriodPair.mem_lattice.mpr ⟨_, _, rfl⟩, abs_sub_round x, abs_sub_round y, ?_⟩
  have h := L.basis.sum_repr z
  rw [Fin.sum_univ_two, PeriodPair.basis_zero, PeriodPair.basis_one] at h
  change (x : ℂ)*L.ω₁ + (y : ℂ)*L.ω₂ = z at h
  push_cast
  linear_combination -h
def sigmaGaussian (hex : Bool) : ℝ :=
  Real.pi / (2 * latticeSpacing hex * chartOmega hex ^ 2)
theorem chart_eta_conj (hex : Bool) {s : ℂ} (hs : s ∈ (chartPeriods hex).lattice) :
    eta (chartPeriods hex) s = (2 * sigmaGaussian hex : ℝ) * (starRingEnd ℂ) s := by
  cases hex
  · change eta lemniscatic s = _
    rw [cmLem.eta_eq_conj hs, eta_varpi, map_div₀]
    simp [sigmaGaussian, latticeSpacing, chartOmega, lemniscatic]
    field_simp [varpi_ne_zero']
  · change eta equianharmonic s = _
    rw [cmRho.eta_eq_conj hs, eta_omegaRho, map_div₀]
    simp [sigmaGaussian, latticeSpacing, chartOmega, equianharmonic, etaRho, r3]
    field_simp [omegaRho_ne_zero', Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ) < 3)]
theorem chart_sigma_translate (hex : Bool) (z : ℂ) {s : ℂ}
    (hs : s ∈ (chartPeriods hex).lattice) :
    ‖sigma (chartPeriods hex) (z+s)‖ * Real.exp (-sigmaGaussian hex * ‖z+s‖^2) =
    ‖sigma (chartPeriods hex) z‖ * Real.exp (-sigmaGaussian hex * ‖z‖^2) := by
  rw [sigma_add _ hs, norm_mul, norm_mul, Complex.norm_exp,
    show ‖sigmaSign (chartPeriods hex) s‖ = 1 by unfold sigmaSign; split <;> simp, one_mul,
    mul_comm (Real.exp _), mul_assoc, ← Real.exp_add, chart_eta_conj hex hs]
  congr 2
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring
private theorem rotated_factor (L : PeriodPair) {c : ℂ} (hc : LSG.CM.IsLatUnit L c) (z : ℂ) :
    HasProd (fun l : L.lattice ↦ weierstrassFactor (c * (z / l))) (sigmaProd L z) := by
  have h := (hasProdLocallyUniformlyOn_sigmaProd L).hasProd (Set.mem_univ z)
  have g := (LSG.CM.latEquiv L hc).symm.hasProd_iff.mpr h
  convert g using 1
  funext l
  change weierstrassFactor _ = weierstrassFactor (z / (c⁻¹ * (l : ℂ)))
  congr 1
  simp [div_eq_mul_inv, mul_comm, mul_left_comm]
private theorem neg_factor {L : PeriodPair} {c : ℂ} {P : ℂ} {z : ℂ}
    (h : HasProd (fun l : L.lattice ↦ weierstrassFactor (c * (z / l))) P) :
    HasProd (fun l : L.lattice ↦ weierstrassFactor (-(c * (z / l)))) P := by
  simpa [Function.comp_def, div_neg] using (Equiv.neg L.lattice).hasProd_iff.mpr h
theorem square_rotated_product (z : ℂ) :
    HasProd (fun l : lemniscatic.lattice ↦ 1 - (z / (l : ℂ)) ^ 4)
      (sigmaProd lemniscatic z ^ 4) := by
  have h := (hasProdLocallyUniformlyOn_sigmaProd lemniscatic).hasProd (Set.mem_univ z)
  have hn := (Equiv.neg lemniscatic.lattice).hasProd_iff.mpr h
  have hi := rotated_factor _ cmLem.unit z
  have hn' : HasProd (fun l : lemniscatic.lattice ↦ weierstrassFactor (-(z / l)))
      (sigmaProd lemniscatic z) := by simpa [Function.comp_def, div_neg] using hn
  rw [show sigmaProd lemniscatic z ^ 4 = (sigmaProd lemniscatic z ^ 2)^2 by ring]
  simpa only [GammaSigmaOrbit.square_orbit, ← pow_two] using
    (h.mul hn').mul (hi.mul (neg_factor hi))
theorem hex_rotated_product (z : ℂ) :
    HasProd (fun l : equianharmonic.lattice ↦ 1 - (z / (l : ℂ)) ^ 6)
      (sigmaProd equianharmonic z ^ 6) := by
  have h := (hasProdLocallyUniformlyOn_sigmaProd equianharmonic).hasProd (Set.mem_univ z)
  have hn' : HasProd (fun l : equianharmonic.lattice ↦ weierstrassFactor (-(z / l)))
      (sigmaProd equianharmonic z) := by
    simpa [Function.comp_def, div_neg] using (Equiv.neg equianharmonic.lattice).hasProd_iff.mpr h
  have hr := rotated_factor _ cmRho.unit z
  have hr₂ : LSG.CM.IsLatUnit equianharmonic (rho^2) := by
    refine ⟨pow_ne_zero _ rho_ne_zero, ?_, ?_⟩
    · intro x hx
      simpa [sq, mul_assoc] using cmRho.unit.mul_mem _ (cmRho.unit.mul_mem _ hx)
    · intro x hx
      simpa [sq, mul_assoc] using cmRho.unit.inv_mul_mem _ (cmRho.unit.inv_mul_mem _ hx)
  have h₂ := rotated_factor _ hr₂ z
  have v := ((h.mul hn').mul (hr.mul (neg_factor hr))).mul (h₂.mul (neg_factor h₂))
  have cyc : rho^2+rho+1=0 := by rw [rho_sq]; ring
  convert v using 1
  · funext l
    exact (GammaSigmaOrbit.hex_orbit _ _ cyc).symm
  · ring
end GammaMeasure
namespace GammaMeasure
open CM Finset
open scoped BigOperators
private def latticePoint (L : PeriodPair) (mn : ℤ × ℤ) : L.lattice :=
  ⟨mn.1 * L.ω₁ + mn.2 * L.ω₂, PeriodPair.mem_lattice.mpr ⟨_, _, rfl⟩⟩
private def coords {L : PeriodPair} (l : L.lattice) : ℤ × ℤ :=
  (L.latticeBasis.repr l 0, L.latticeBasis.repr l 1)
private theorem coords_spec {L : PeriodPair} (l : L.lattice) : latticePoint L (coords l) = l := by
  apply Subtype.ext
  have h := L.latticeBasis.sum_repr l
  rw [Fin.sum_univ_two] at h
  simpa [latticePoint, coords, zsmul_eq_mul] using congrArg (fun v : L.lattice ↦ (v : ℂ)) h
private def radius (hex : Bool) (mn : ℤ × ℤ) : ℕ :=
  max (max mn.1.natAbs mn.2.natAbs) (if hex then (mn.1-mn.2).natAbs else 0)
private theorem radius_zero {hex : Bool} {L : PeriodPair} {l : L.lattice}
    (h : radius hex (coords l) = 0) : (l : ℂ) = 0 := by
  obtain ⟨hm, hn⟩ : (coords l).1 = 0 ∧ (coords l).2 = 0 := by
    have z : max (coords l).1.natAbs (coords l).2.natAbs ≤ 0 :=
      (le_max_left _ _).trans (Nat.le_of_eq h)
    simpa using z
  rw [← coords_spec l]
  simp [latticePoint, hm, hn]
private theorem face_cover (hex : Bool) (m n : ℤ) {N : ℕ}
    (eqN : radius hex (m, n) = N) (hN : 0 < N) :
    ∃ i : Fin (if hex then 6 else 8), ∃ u : ℕ, u < N ∧
      (if h : hex then GammaSigmaOrbit.hexFace N u (Fin.cast (by simp [h]) i)
        else GammaSigmaOrbit.squareFace N u (Fin.cast (by simp [h]) i)) = (m,n) := by
  have h := congrArg (fun j : ℕ ↦ (j : ℤ)) eqN
  cases hex
  · have eqMax : max |m| |n| = (N : ℤ) := by simpa [radius] using h
    obtain ⟨i,u,hu,hu',he⟩ := GammaSigmaOrbit.square_shell_cover N m n (by omega)
      (by rw [← eqMax]; grind [abs_le]) (by rw [← eqMax]; grind [abs_le])
      (by simp [abs, max_def] at eqMax; split_ifs at eqMax <;> omega)
    exact ⟨i,u.toNat,by omega,by simpa [Int.toNat_of_nonneg hu] using he⟩
  · have eqMax : max |m| (max |n| |m-n|) = (N : ℤ) := by simpa [radius] using h
    obtain ⟨i,u,hu,hu',he⟩ := GammaSigmaOrbit.hex_shell_cover N m n (by omega)
      (by rw [← eqMax]; grind [abs_le]) (by rw [← eqMax]; grind [abs_le])
      (by rw [← eqMax]; grind [abs_le])
      (by simp [abs, max_def] at eqMax; split_ifs at eqMax <;> omega)
    exact ⟨i,u.toNat,by omega,by simpa [Int.toNat_of_nonneg hu] using he⟩
private theorem shell_card (hex : Bool) (L : PeriodPair) (S : Finset L.lattice)
    {N : ℕ} (hN : 0 < N) :
    (S.filter (fun l ↦ radius hex (coords l) = N)).card ≤ (if hex then 6 else 8) * N := by
  classical
  let face (v : Fin (if hex then 6 else 8) × Fin N) : L.lattice := latticePoint L
    (if h : hex then GammaSigmaOrbit.hexFace N v.2 (Fin.cast (by simp [h]) v.1)
      else GammaSigmaOrbit.squareFace N v.2 (Fin.cast (by simp [h]) v.1))
  have covers : Set.SurjOn face (Finset.univ : Finset (Fin (if hex then 6 else 8) × Fin N))
      (↑(S.filter (fun l ↦ radius hex (coords l) = N))) := by
    intro l hl
    have eqN := (Finset.mem_filter.mp hl).2
    obtain ⟨i,u,hu,he⟩ := face_cover hex (coords l).1 (coords l).2 eqN hN
    refine ⟨(i, ⟨u, hu⟩), Finset.mem_univ _, ?_⟩
    exact (congrArg (latticePoint L) he).trans (coords_spec l)
  simpa using Finset.card_le_card_of_surjOn face covers
private theorem shells_sum {L : PeriodPair} (hex : Bool) (S : Finset L.lattice)
    (f : L.lattice → ℝ) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (hzero : ∀ l : L.lattice, (l : ℂ) = 0 → f l = 0)
    (hbound : ∀ l i, radius hex (coords l) = i+1 → f l ≤ w i) :
    ∑ l ∈ S, f l ≤ ∑ i ∈ range (S.sup fun l ↦ radius hex (coords l)),
      ((if hex then 6 else 8 : ℕ) * (i+1) : ℕ) * w i := by
  classical
  let rad (l : L.lattice) := radius hex (coords l)
  let K := S.sup rad
  have h := sum_fiberwise_of_maps_to (t := range (K+1)) (g := rad)
    (fun l hl ↦ mem_range.mpr (Nat.lt_succ_of_le (le_sup hl))) f
  rw [← h, sum_range_succ', show (∑ l ∈ S with rad l = 0, f l) = 0 from
    sum_eq_zero fun l hl ↦ hzero l (radius_zero (mem_filter.mp hl).2), add_zero]
  apply sum_le_sum
  intro i _
  calc
    _ ≤ ∑ _l ∈ S.filter (fun l ↦ rad l = i+1), w i :=
      sum_le_sum fun l hl ↦ hbound l i (mem_filter.mp hl).2
    _ = ((S.filter (fun l ↦ rad l = i+1)).card : ℝ) * w i := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast shell_card hex L S (Nat.succ_pos i))
      (hw i)
end GammaMeasure
namespace GammaMeasure
open CM Finset
private theorem length_formula (hex : Bool) (a b : ℝ) :
    ‖(a : ℂ)*(chartPeriods hex).ω₁ + (b : ℂ)*(chartPeriods hex).ω₂‖^2 =
      (chartOmega hex)^2 * (if hex then a^2-a*b+b^2 else a^2+b^2) := by
  cases hex <;> simp [Complex.sq_norm, Complex.normSq_apply, chartPeriods, chartOmega,
    lemniscatic, equianharmonic, rho, r3, Complex.mul_re, Complex.mul_im] <;> ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring
private theorem radial_lower (hex : Bool) (l : (chartPeriods hex).lattice) (i : ℕ)
    (hi : radius hex (coords l) = i + 1) :
    (chartOmega hex)^2 * ((i : ℝ)+1)^2 ≤ (if hex then 4/3 else 1 : ℝ) * ‖(l : ℂ)‖^2 := by
  let m := (coords l).1
  let n := (coords l).2
  have v : (l : ℂ) = (m:ℂ)*(chartPeriods hex).ω₁ + (n:ℂ)*(chartPeriods hex).ω₂ :=
    (congrArg (fun t : (chartPeriods hex).lattice ↦ (t:ℂ)) (coords_spec l)).symm
  have v' := length_formula hex (m:ℝ) (n:ℝ)
  push_cast at v'
  rw [v, v', mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have e := congrArg (fun j : ℕ ↦ (j:ℝ)) hi
  change ((max (max m.natAbs n.natAbs) (if hex then (m-n).natAbs else 0) : ℕ):ℝ) = _ at e
  cases hex
  · have eqMax : max |(m:ℝ)| |(n:ℝ)| = i+1 := by simpa [Nat.cast_natAbs] using e
    rw [← eqMax]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [max_def]; split <;> rw [sq_abs] <;> nlinarith [sq_nonneg (m:ℝ), sq_nonneg (n:ℝ)]
  · have eqMax : max |(m:ℝ)| (max |(n:ℝ)| |(m:ℝ)-n|) = i+1 := by
      simpa [Nat.cast_natAbs] using e
    rw [← eqMax]
    simp only [↓reduceIte]
    have h := GammaSigmaOrbit.hex_squared_length (m:ℝ) (n:ℝ)
    simp only [max_def]
    split_ifs <;> rw [sq_abs] <;> linarith [h.1, h.2.1, h.2.2]
private theorem ratio_sq (hex : Bool) (z : ℂ) (l : (chartPeriods hex).lattice) (i : ℕ)
    (hi : radius hex (coords l) = i + 1) :
    ‖z / l‖^2 ≤ (if hex then 4/3 else 1 : ℝ) * (‖z‖ / chartOmega hex)^2 / ((i:ℝ)+1)^2 := by
  have low := radial_lower hex l i hi
  have hw : 0 < chartOmega hex := by linarith [(chart_period_bounds hex).1]
  have hK : 0 < (if hex then 4/3 else 1 : ℝ) := by split <;> norm_num
  have pos : 0 < ‖(l : ℂ)‖^2 := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) low) hK.le
  rw [norm_div, div_pow, div_pow, div_le_div_iff₀ pos (by positivity),
    mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc
    _ = ‖z‖^2 * ((chartOmega hex)^2 * ((i:ℝ)+1)^2) := by ring
    _ ≤ ‖z‖^2 * ((if hex then 4/3 else 1 : ℝ) * ‖(l:ℂ)‖^2) :=
      mul_le_mul_of_nonneg_left low (sq_nonneg _)
    _ = _ := by ring
end GammaMeasure
namespace GammaMeasure
open CM Finset GammaSigmaOrbit
private theorem finite_square (S : Finset lemniscatic.lattice) (z : ℂ) :
    ∑ l ∈ S, ‖z / (l:ℂ)‖^4 ≤ 12 * (‖z‖ / chartOmega false)^4 := by
  let r := ‖z‖ / chartOmega false
  let K := S.sup fun l ↦ radius false (coords l)
  let w (i : ℕ) := r^4 / ((i:ℝ)+1)^4
  have h := shells_sum false S (fun l ↦ ‖z/(l:ℂ)‖^4) w (fun _ ↦ by dsimp [w]; positivity)
    (by intro l hl; simp [hl]) (by
      intro l i hi
      have low := ratio_sq false z l i hi
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at low
      have up := pow_le_pow_left₀ (sq_nonneg _) low 2
      simpa [w, r, div_pow, ← pow_mul] using up)
  apply h.trans
  change (∑ i ∈ range K, ((8 * (i+1) : ℕ) : ℝ) * w i) ≤ 12*r^4
  have cost (i : ℕ) : ((8*(i+1):ℕ):ℝ) * w i = (8*r^4)*(1/((i:ℝ)+1)^3) := by
    dsimp [w]; push_cast; field_simp
  simp_rw [cost]
  rw [← mul_sum]
  have h₃ := (radial_shell_budgets K).1
  rw [sum_range_succ] at h₃
  have hpos : 0 ≤ 1/((K:ℝ)+1)^3 := by positivity
  have hpos' : 0 ≤ 1/(2*((K:ℝ)+1)^2) := by positivity
  nlinarith only [mul_nonneg (show 0 ≤ 8*r^4 by positivity)
    (show 0 ≤ 3/2 - ∑ i ∈ range K, 1/((i:ℝ)+1)^3 by linarith)]
private theorem finite_hex (S : Finset equianharmonic.lattice) (z : ℂ) :
    ∑ l ∈ S, ‖z / (l:ℂ)‖^6 ≤ 6 * (64/27 * (5/4) * (‖z‖ / chartOmega true)^6) := by
  let r := ‖z‖ / chartOmega true
  let K := S.sup fun l ↦ radius true (coords l)
  let w (i : ℕ) := (64/27)*r^6 / ((i:ℝ)+1)^6
  have h := shells_sum true S (fun l ↦ ‖z/(l:ℂ)‖^6) w (fun _ ↦ by dsimp [w]; positivity)
    (by intro l hl; simp [hl]) (by
      intro l i hi
      have low := ratio_sq true z l i hi
      have up := pow_le_pow_left₀ (sq_nonneg _) low 3
      change _ ≤ ((4/3:ℝ)*r^2/((i:ℝ)+1)^2)^3 at up
      norm_num [w, div_pow, mul_pow, ← pow_mul] at up ⊢
      exact up)
  apply h.trans
  change (∑ i ∈ range K, ((6 * (i+1) : ℕ) : ℝ) * w i) ≤ 6*(64/27*(5/4)*r^6)
  have cost (i : ℕ) : ((6*(i+1):ℕ):ℝ) * w i = (6*(64/27)*r^6)*(1/((i:ℝ)+1)^5) := by
    dsimp [w]; push_cast; field_simp
  simp_rw [cost]
  rw [← mul_sum]
  have h₅ := (radial_shell_budgets K).2
  rw [sum_range_succ] at h₅
  have hpos : 0 ≤ 1/((K:ℝ)+1)^5 := by positivity
  have hpos' : 0 ≤ 1/(4*((K:ℝ)+1)^4) := by positivity
  nlinarith only [mul_nonneg (show 0 ≤ 6*(64/27:ℝ)*r^6 by positivity)
    (show 0 ≤ 5/4 - ∑ i ∈ range K, 1/((i:ℝ)+1)^5 by linarith)]
private theorem prod_limit {L : PeriodPair} {z : ℂ} {d : ℕ} {B : ℝ} (hd : 0 < d)
    (hp : HasProd (fun l : L.lattice ↦ 1 - (z / (l:ℂ))^d) (sigmaProd L z ^ d))
    (bound : ∀ S : Finset L.lattice, ∑ l ∈ S, ‖z / (l:ℂ)‖^d ≤ d * B) :
    ‖sigmaProd L z‖ ≤ Real.exp B := by
  have top : ‖sigmaProd L z ^ d‖ ≤ Real.exp ((d:ℝ)*B) :=
    le_of_tendsto' hp.norm fun S ↦ by
      simpa only [norm_prod] using (orbit_product_le S _ d).trans (Real.exp_le_exp.mpr (bound S))
  rw [norm_pow, Real.exp_nat_mul] at top
  exact le_of_not_gt fun bad ↦ (pow_lt_pow_left₀ bad (Real.exp_pos _).le hd.ne').not_ge top
private theorem chart_sigma_centered (hex : Bool) (a b : ℝ) (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) :
    let z := (a : ℂ)*(chartPeriods hex).ω₁ + (b:ℂ)*(chartPeriods hex).ω₂
    ‖sigma (chartPeriods hex) z‖ * Real.exp (-sigmaGaussian hex * ‖z‖^2) ≤ chartOmega hex := by
  intro z
  let r := ‖z‖ / chartOmega hex
  have hw : 0 < chartOmega hex := by linarith [(chart_period_bounds hex).1]
  have form : r^2 = (if hex then a^2-a*b+b^2 else a^2+b^2) := by
    dsimp only [r, z]; rw [div_pow, length_formula, mul_div_cancel_left₀ _ (pow_ne_zero _ hw.ne')]
  have aa := sq_le_sq' (abs_le.mp ha).1 (abs_le.mp ha).2
  have bb := sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2
  have ab : -(a*b) ≤ 1/4 := by
    have := mul_le_mul ha hb (abs_nonneg b) (by norm_num)
    rw [← abs_mul] at this
    linarith [neg_le_abs (a*b)]
  have localR : r^2 ≤ (if hex then 3/4 else 1/2 : ℝ) := by
    rw [form]; split <;> nlinarith
  have zr : ‖z‖ ≤ chartOmega hex := by
    have h1 : r ≤ 1 := by
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) zero_le_one
      split at localR <;> linarith
    exact (div_le_one hw).mp h1
  have bound : ‖sigmaProd (chartPeriods hex) z‖ ≤ Real.exp (sigmaGaussian hex * ‖z‖^2) := by
    cases hex
    · apply (prod_limit (by decide : 0 < 4) (square_rotated_product z)
        (B := 3*r^4) (fun S ↦ by
          change _ ≤ 4*(3*(‖z‖/chartOmega false)^4)
          linarith only [finite_square S z])).trans
      apply Real.exp_le_exp.mpr
      convert square_scalar r localR using 1
      dsimp [r, sigmaGaussian, latticeSpacing]; ring
    · apply (prod_limit (by decide : 0 < 6) (hex_rotated_product z)
        (B := 64/27*(5/4)*r^6) (finite_hex · z)).trans
      apply Real.exp_le_exp.mpr
      convert hex_scalar r localR using 1
      dsimp [r, sigmaGaussian, latticeSpacing]; ring
  rw [sigma, norm_mul, mul_assoc]
  apply le_trans _ zr
  apply mul_le_of_le_one_right (norm_nonneg _)
  calc
    _ ≤ Real.exp (sigmaGaussian hex * ‖z‖^2) * Real.exp (-sigmaGaussian hex * ‖z‖^2) :=
      mul_le_mul_of_nonneg_right bound (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, ← add_mul, add_neg_cancel, zero_mul, Real.exp_zero]
theorem chart_sigma_global (hex : Bool) (z : ℂ) :
    ‖sigma (chartPeriods hex) z‖ ≤ chartOmega hex * Real.exp (sigmaGaussian hex * ‖z‖^2) := by
  obtain ⟨a,b,s,hs,ha,hb,hz⟩ := exists_centered_period (chartPeriods hex) z
  have h := chart_sigma_centered hex a b ha hb
  rw [hz, ← div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg, ← neg_mul,
    chart_sigma_translate hex _ hs]
  exact h
end GammaMeasure
end
open scoped Real
open Complex GammaMeasure
theorem analytic_input : ∀ (b : Bool) (L : PeriodPair),
    let w : ℝ := if b then Real.Gamma (1/3)^3/(2*π) else Real.Gamma (1/4)^2/(2*√(2*π))
    let v : ℂ := √(3:ℝ)
    L.ω₁ = w → L.ω₂ = (if b then (-1+I*v)/2 else I)*w →
    let u := if b then (2*L.ω₁+L.ω₂)/3 else L.ω₁/2
    let θ := if b then 2*π/(v*w)/(w:ℂ) else (π:ℂ)/(w:ℂ)^2
    let S := fun z : ℂ => z * ∏' l : L.lattice,
      (1-z/l)*Complex.exp (z/l+(z/l)^2/2)
    let Z := fun z : ℂ => ∑' l : L.lattice, (1/(z-l)+1/(l:ℂ)+z/(l:ℂ)^2)
    (L.g₂ = (if b then 0 else 4) ∧ L.g₃ = (if b then 1 else 0)) ∧
    (L.weierstrassP u = (if b then 0 else 1) ∧
      (if b then L.derivWeierstrassP u = I ∨ L.derivWeierstrassP u = -I
       else L.derivWeierstrassP u = 0)) ∧
    (∀ m n : ℤ, let z := u+(m*L.ω₁+n*L.ω₂);
                (Z z-θ*z)/I = -2*(if b then (n:ℂ)+1/3 else n)*((π:ℂ)/w) ∧ 1 < ‖S z‖) ∧
    ∀ z : ℂ, ‖S z‖ ≤ w * Real.exp (π/(2*(if b then √3/2 else 1)*w^2)*‖z‖^2) := by
  intro b L w v h1 h2
  have e : L = chartPeriods b := by
    have ext (P Q : PeriodPair) (hx : P.ω₁ = Q.ω₁) (hy : P.ω₂ = Q.ω₂) : P = Q := by
      cases P; cases Q
      simp only at hx hy
      congr
    apply ext <;> cases b
    · exact h1
    · exact h1
    · exact h2
    · exact h2
  subst L
  cases b
  · exact ⟨CM.square_invariants, CM.square_torsion,
      fun m n => ⟨CM.square_row_value m n, CM.square_sigma_rows m n⟩, chart_sigma_global false⟩
  · exact ⟨CM.hex_invariants, CM.hex_torsion,
      fun m n => ⟨CM.hex_row_value m n, CM.hex_sigma_rows m n⟩, chart_sigma_global true⟩

theorem OMA.solution : OMA.R_Constant7b_c7b_upper_bound_R2.H1 := analytic_input
